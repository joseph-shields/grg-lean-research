#!/usr/bin/env python3
"""Run the paper's hidden-state contrast and exact fifteen-mean inverse."""
from __future__ import annotations
import json
import numpy as np
from two_spin import (density_from_coefficients, measurement_matrix, recover,
                      consistency_operator, bloch_readout, rotations)

def main() -> None:
    v = np.zeros(15)
    v[6], v[10], v[14] = 0.2, 0.2, -0.2
    rho = density_from_coefficients(v, physical=True)
    rs = rotations()
    contrasts = {key: bloch_readout(v, R, np.pi / 2).tolist()
                 for key, R in rs.items()}
    matrix = measurement_matrix()
    readings = matrix @ v
    restored = recover(readings)
    if not np.allclose(restored, v, atol=2e-14, rtol=0):
        raise RuntimeError("Exact-model reconstruction did not meet its tolerance")
    extended = measurement_matrix(extended=True) @ v
    residual = consistency_operator() @ extended
    print(json.dumps({
        "scope": "Calculated ensemble means; no measured data",
        "input_density_eigenvalues": np.linalg.eigvalsh(rho).tolist(),
        "quarter_phase_readouts": contrasts,
        "fifteen_means": readings.tolist(),
        "recovered_coefficients": restored.tolist(),
        "max_coefficient_residual": float(np.max(np.abs(restored-v))),
        "three_redundant_residuals": residual.tolist(),
    }, indent=2))

if __name__ == "__main__":
    main()

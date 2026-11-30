#!/usr/bin/env python3
"""A complete ideal quadrupole example; no observations or external services."""
from __future__ import annotations
import json
import numpy as np
from orbital import icosahedron, tensor, coefficients, design, fit

def main() -> None:
    normals = icosahedron()
    state = np.array([0.2, -0.1, 0.07, 0.12, -0.06])
    output = {"input_coefficients": state.tolist(), "tensor": tensor(state).tolist(), "cases": []}
    for indices in ([0,1,2,3,4,5], [0,1,2], [0,1]):
        d = design(normals[indices])
        readings = d @ state
        case = {"zero_based_orbit_indices": indices, "readings": readings.tolist(), "rank": int(np.linalg.matrix_rank(d))}
        try:
            result = fit(d, readings)
            case.update(status="unique", recovered=result.coefficients.tolist())
        except ValueError as error:
            case.update(status="not_identifiable", reason=str(error))
        output["cases"].append(case)
    print(json.dumps(output, indent=2))

if __name__ == "__main__":
    main()

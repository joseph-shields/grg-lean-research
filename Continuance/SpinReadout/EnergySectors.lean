import Continuance.SpinReadout.SwapHamiltonian

/-!
# PUB05: exchange energies of the two swap sectors

The source Hamiltonian is (A S/2-A I/4). Its two possible swap
eigenvalues give the printed singlet and triplet energies. These are
model eigenvalues, not a determination of the physical coupling (A).
-/

namespace Continuance.SpinReadout

/-- Every symmetric swap-sector vector has the triplet energy (A/4). -/
theorem exchange_hamiltonian_triplet_energy
    (A : ℝ) (ψ : PairIndex → ℂ)
    (hψ : slotSwap.mulVec ψ = ψ) :
    (exchangeHamiltonian A).mulVec ψ = ((A : ℂ) / 4) • ψ := by
  rw [exchange_hamiltonian_eq_swap, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hψ]
  ext i
  simp [Pi.smul_apply]
  ring

/-- Every antisymmetric swap-sector vector has the singlet energy (-3A/4). -/
theorem exchange_hamiltonian_singlet_energy
    (A : ℝ) (ψ : PairIndex → ℂ)
    (hψ : slotSwap.mulVec ψ = -ψ) :
    (exchangeHamiltonian A).mulVec ψ = (-3 * (A : ℂ) / 4) • ψ := by
  rw [exchange_hamiltonian_eq_swap, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hψ]
  ext i
  simp [Pi.smul_apply]
  ring

end Continuance.SpinReadout

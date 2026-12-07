module

public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Loewner Monotonicity of Sorted Eigenvalues

For finite Hermitian matrices `A, B : Matrix ι ι 𝕜` over `[RCLike 𝕜]` (in particular, real
symmetric matrices when `𝕜 = ℝ`), if `B - A` is positive semidefinite (`A ≤ B` in the Loewner
partial order), then every nonincreasingly sorted eigenvalue of `A` is bounded above by the
corresponding sorted eigenvalue of `B`: `hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k`.

## Main declarations

- `Matrix.IsHermitian.eigenvalues₀_mono_of_sub_posSemidef`: Loewner monotonicity of sorted
  eigenvalues for Hermitian matrices `A` and `B` with `(B - A).PosSemidef`.
- `Matrix.PosSemidef.eigenvalues₀_mono_of_sub_posSemidef`: specialization to positive-semidefinite
  matrices `A` and `B` with `(B - A).PosSemidef`.
- `Matrix.IsHermitian.eigenvalues₀_le_add_of_posSemidef`: additive form stating that adding a
  positive-semidefinite matrix `C` cannot decrease any sorted eigenvalue of a Hermitian matrix `A`.
-/

public section

namespace Matrix

open scoped ComplexOrder

/-- **Loewner monotonicity of sorted eigenvalues**: if `A` and `B` are Hermitian matrices over
`𝕜` (`[RCLike 𝕜]`) with `(B - A).PosSemidef`, then `hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k` for
every index `k`. -/
theorem IsHermitian.eigenvalues₀_mono_of_sub_posSemidef
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hsub : (B - A).PosSemidef) (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ hB.eigenvalues₀ k := by
  have hC : (B - A).IsHermitian := hsub.isHermitian
  let lastIdx : Fin (Fintype.card ι) := ⟨Fintype.card ι - 1, Nat.sub_lt k.pos Nat.one_pos⟩
  have hk : (k : ℕ) + Fintype.card ι ≤ (k : ℕ) + (lastIdx : ℕ) + 1 := by
    dsimp [lastIdx]
    omega
  have hweyl := hA.le_eigenvalues₀_add hC hk
  have hnn : 0 ≤ hC.eigenvalues₀ lastIdx := hsub.eigenvalues₀_nonneg lastIdx
  have hsum : A + (B - A) = B := add_sub_cancel A B
  have hcongr : (hA.add hC).eigenvalues₀ k = hB.eigenvalues₀ k := by
    congr 2
  linarith

/-- **Loewner monotonicity for positive-semidefinite matrices**: if `A` and `B` are positive
semidefinite and `B - A` is positive semidefinite, then `hA.isHermitian.eigenvalues₀ k ≤
hB.isHermitian.eigenvalues₀ k` for every index `k`. -/
theorem PosSemidef.eigenvalues₀_mono_of_sub_posSemidef
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hsub : (B - A).PosSemidef) (k : Fin (Fintype.card ι)) :
    hA.isHermitian.eigenvalues₀ k ≤ hB.isHermitian.eigenvalues₀ k :=
  hA.isHermitian.eigenvalues₀_mono_of_sub_posSemidef hB.isHermitian hsub k

/-- Adding a positive-semidefinite matrix `C` to a Hermitian matrix `A` cannot decrease any
nonincreasingly sorted eigenvalue: `hA.eigenvalues₀ k ≤ (hA.add hC.isHermitian).eigenvalues₀ k`. -/
theorem IsHermitian.eigenvalues₀_le_add_of_posSemidef
    {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] [DecidableEq ι]
    {A C : Matrix ι ι 𝕜} (hA : A.IsHermitian) (hC : C.PosSemidef)
    (k : Fin (Fintype.card ι)) :
    hA.eigenvalues₀ k ≤ (hA.add hC.isHermitian).eigenvalues₀ k :=
  hA.eigenvalues₀_mono_of_sub_posSemidef (hA.add hC.isHermitian) (by simpa using hC) k

end Matrix

end

module

public import PaperLib.Analysis.Matrix.Interlacing
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.Analysis.Matrix.Loewner.Kantorovich
import PaperLib.Analysis.Matrix.Loewner.PowerConvexity
import PaperLib.Analysis.Matrix.WeightedGeometricMean
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.OperatorJensen
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Loewner–Bendat–Sherman `[0, 1]` Power Concavity, Hansen's Jensen Inequality, and Weyl Order

For Hermitian, positive semidefinite, and positive definite matrices over an `RCLike` scalar field
`𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module establishes under standard Lean axioms:

1. **Loewner–Bendat–Sherman `[0, 1]` power concavity**: concavity of `A ↦ A ^ p` on the positive
   semidefinite cone `{A | A.PosSemidef}` for every `p ∈ [0, 1]` via the Bochner integral
   representation `rpowIntegrand₀₁` and Loewner convexity of shifted matrix inversion.
2. **Hansen's operator Jensen inequalities for isometries**: for any isometric matrix
   `V : Matrix n k 𝕜` (`Vᴴ * V = 1`), submultiplicative power compression
   `Vᴴ * A ^ p * V ≤ (Vᴴ * A * V) ^ p` on `[0, 1]`, inverse-power bounds
   `(Vᴴ * A * V)⁻¹ ^ p ≤ (Vᴴ * A ^ p * V)⁻¹` and `(Vᴴ * A * V) ^ (-p) ≤ (Vᴴ * A ^ p * V)⁻¹` for
   positive definite `A`, and reversed convex Jensen bounds `(Vᴴ * A * V) ^ p ≤ Vᴴ * A ^ p * V`
   on `[1, 2]` and `[-1, 0]`.
3. **Weyl Loewner monotonicity and fractional-power eigenvalues**: monotonicity of descending
   (`eigenvalues₀`) and ascending (`eigenvaluesInc`) eigenvalues with respect to the Loewner order
   `A ≤ B`, exact evaluation of `eigenvalues₀` and `eigenvaluesInc` on `A ^ p` for `0 ≤ p`, and
   the resulting eigenvalue inequality for isometric compressions of fractional powers.
4. **Sharp `Fin 2` counterexamples outside `[0, 1]`**: concrete `2 × 2` positive definite witnesses
   violating `(0, 1)` power concavity and Hansen's `[0, 1]` compression direction at `p = 2`.

## Main declarations

- `Matrix.concaveOn_posSemidef_rpow`, `Matrix.PosSemidef.le_rpow_one_sub_smul_add_smul`.
- `Matrix.PosSemidef.conjTranspose_mul_rpow_mul_le`,
  `Matrix.PosDef.inv_rpow_conjTranspose_mul_mul_le`,
  `Matrix.PosDef.rpow_neg_conjTranspose_mul_mul_le`,
  `Matrix.PosSemidef.rpow_conjTranspose_mul_mul_le`,
  `Matrix.PosDef.rpow_conjTranspose_mul_mul_le_of_mem_Icc_neg_one_zero`.
- `PaperLib.Analysis.eigenvalues₀_le_eigenvalues₀_of_le`,
  `Matrix.IsHermitian.eigenvaluesInc_le_eigenvaluesInc_of_le`,
  `Matrix.PosSemidef.eigenvalues₀_rpow_of_nonneg`, `Matrix.PosSemidef.eigenvaluesInc_rpow`,
  `Matrix.PosSemidef.eigenvaluesInc_conjTranspose_mul_rpow_mul_le`.
- `Matrix.exists_not_conjTranspose_mul_sq_mul_le_fin_two`,
  `Matrix.exists_not_concaveOn_posSemidef_sq_fin_two`.

## References

* Brodie A. J. Lawson, Kevin Burrage, Kerrie Mengersen, Rodrigo Weber dos Santos, *The Fisher
  Geometry and Geodesics of the Multivariate Normals, without Differential Geometry*,
  arXiv:2306.01278 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Set MeasureTheory Real
open scoped BigOperators MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal

namespace Matrix

/-! ### Loewner–Bendat–Sherman Power Concavity on `[0, 1]` -/

section PowerConcavityZeroOne

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

private lemma cfc_inv_of_spectrum_ne_zero {A : Matrix n n 𝕜} (hA : A.IsHermitian)
    {g : ℝ → ℝ} (hg : ∀ r ∈ spectrum ℝ A, g r ≠ 0) :
    (cfc g A)⁻¹ = cfc (fun r ↦ (g r)⁻¹) A := by
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  apply Matrix.inv_eq_right_inv
  rw [← cfc_mul g (fun r ↦ (g r)⁻¹) A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_congr (g := fun _ : ℝ ↦ (1 : ℝ)) fun r hr ↦ mul_inv_cancel₀ (hg r hr),
    cfc_const (1 : ℝ) A, Algebra.algebraMap_eq_smul_one, one_smul]

private lemma cfc_inv_add_const {A : Matrix n n 𝕜} (hA : A.PosSemidef) {t : ℝ} (ht : 0 < t) :
    cfc (fun r : ℝ ↦ (t + r)⁻¹) A = (t • (1 : Matrix n n 𝕜) + A)⁻¹ := by
  have h1 : t • (1 : Matrix n n 𝕜) + A = cfc (fun r : ℝ ↦ t + r) A := by
    rw [cfc_const_add (R := ℝ) t (fun r : ℝ ↦ r) A, cfc_id' ℝ A hA.isHermitian.isSelfAdjoint,
      Algebra.algebraMap_eq_smul_one]
  rw [h1, cfc_inv_of_spectrum_ne_zero hA.isHermitian]
  exact fun r hr ↦ by linarith [spectrum_nonneg_of_nonneg hA.nonneg hr]

private lemma cfcₙ_rpowIntegrand₀₁_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {p t : ℝ} (hp : p ∈ Ioo 0 1) (ht : 0 < t) :
    cfcₙ (rpowIntegrand₀₁ p t) A =
      t ^ (p - 1) • (1 : Matrix n n 𝕜) - t ^ p • (t • (1 : Matrix n n 𝕜) + A)⁻¹ := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  have hqfin : (quasispectrum ℝ A).Finite :=
    quasispectrum_eq_spectrum_union_zero ℝ A ▸ hfin.union (finite_singleton 0)
  rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := rpowIntegrand₀₁_zero_right),
    rpowIntegrand₀₁_eq_sub hp.2.ne ht, cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const (t ^ (p - 1)) A, cfc_const_mul (t ^ p) _ A (hfin.continuousOn _),
    Algebra.algebraMap_eq_smul_one, cfc_inv_add_const hA ht]

private lemma shift_inv_comb_le {t : ℝ} (ht : 0 < t) {A B : Matrix n n 𝕜}
    (hA : 0 ≤ A) (hB : 0 ≤ B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (t • (1 : Matrix n n 𝕜) + (a • A + b • B))⁻¹ ≤
      a • (t • (1 : Matrix n n 𝕜) + A)⁻¹ + b • (t • (1 : Matrix n n 𝕜) + B)⁻¹ := by
  have hAt := (Matrix.PosDef.one.smul ht).add_posSemidef (nonneg_iff_posSemidef.mp hA)
  have hBt := (Matrix.PosDef.one.smul ht).add_posSemidef (nonneg_iff_posSemidef.mp hB)
  have hcomb : t • (1 : Matrix n n 𝕜) + (a • A + b • B) =
      a • (t • (1 : Matrix n n 𝕜) + A) + b • (t • (1 : Matrix n n 𝕜) + B) := by
    rw [smul_add, smul_add, add_add_add_comm, ← add_smul, hab, one_smul]
  exact hcomb ▸ convexOn_posDef_inv.2 hAt hBt ha hb hab

/-- **Loewner–Bendat–Sherman power concavity on `[0, 1]`**: for every `p ∈ [0, 1]`, the map
`A ↦ A ^ p` is Loewner concave on the positive semidefinite cone `{A | A.PosSemidef}`. -/
theorem concaveOn_posSemidef_rpow {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    ConcaveOn ℝ {A : Matrix n n 𝕜 | A.PosSemidef} (fun A ↦ A ^ p) := by
  have hset : {A : Matrix n n 𝕜 | A.PosSemidef} = Ici (0 : Matrix n n 𝕜) := by
    ext A; exact nonneg_iff_posSemidef.symm
  rw [hset]
  rcases eq_or_lt_of_le hp.1 with rfl | hp0
  · exact (concaveOn_const 1 (convex_Ici (0 : Matrix n n 𝕜))).congr
      fun A hA ↦ (CFC.rpow_zero A hA).symm
  rcases eq_or_lt_of_le hp.2 with rfl | hp1
  · exact (concaveOn_id (convex_Ici (0 : Matrix n n 𝕜))).congr
      fun A hA ↦ (CFC.rpow_one A hA).symm
  · let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
    let pnn : ℝ≥0 := ⟨p, hp0.le⟩
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ (Matrix n n 𝕜)
      (⟨hp0, hp1⟩ : pnn ∈ Ioo (0 : ℝ≥0) 1)
    refine ⟨convex_Ici 0, fun A hA B hB a b ha hb hab ↦ ?_⟩
    dsimp only
    have hcomb : 0 ≤ a • A + b • B := add_nonneg (smul_nonneg ha hA) (smul_nonneg hb hB)
    have hrep : ∀ {M : Matrix n n 𝕜}, 0 ≤ M →
        M ^ p = ∫ t in Ioi 0, cfcₙ (rpowIntegrand₀₁ (pnn : ℝ) t) M ∂μ := fun {M} hM ↦ by
      change M ^ (pnn : ℝ) = _
      rw [← CFC.nnrpow_eq_rpow (hp0 : 0 < pnn)]; exact (hμ M hM).2
    have hintA : IntegrableOn (fun t ↦ a • cfcₙ (rpowIntegrand₀₁ (pnn : ℝ) t) A) (Ioi 0) μ :=
      (hμ A hA).1.smul a
    have hintB : IntegrableOn (fun t ↦ b • cfcₙ (rpowIntegrand₀₁ (pnn : ℝ) t) B) (Ioi 0) μ :=
      (hμ B hB).1.smul b
    rw [hrep hA, hrep hB, hrep hcomb, ← integral_smul, ← integral_smul, ← integral_add hintA hintB]
    refine integral_mono_ae (hintA.add hintB) (hμ _ hcomb).1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hc : ∀ {M : Matrix n n 𝕜}, 0 ≤ M → cfcₙ (rpowIntegrand₀₁ (pnn : ℝ) t) M =
        t ^ (p - 1) • (1 : Matrix n n 𝕜) - t ^ p • (t • (1 : Matrix n n 𝕜) + M)⁻¹ :=
      fun {M} hM ↦ cfcₙ_rpowIntegrand₀₁_eq (nonneg_iff_posSemidef.mp hM) ⟨hp0, hp1⟩ ht_pos
    rw [hc hA, hc hB, hc hcomb]
    have hstep := smul_le_smul_of_nonneg_left
      (shift_inv_comb_le ht_pos hA hB ha hb hab) (Real.rpow_nonneg ht_pos.le p)
    have hlhs_eq : a • (t ^ (p - 1) • (1 : Matrix n n 𝕜) - t ^ p • (t • 1 + A)⁻¹) +
          b • (t ^ (p - 1) • (1 : Matrix n n 𝕜) - t ^ p • (t • 1 + B)⁻¹) =
        (a + b) • t ^ (p - 1) • (1 : Matrix n n 𝕜) -
          t ^ p • (a • (t • 1 + A)⁻¹ + b • (t • 1 + B)⁻¹) := by module
    rw [hlhs_eq, hab, one_smul]
    exact sub_le_sub_left hstep _

/-- Explicit Loewner concavity inequality for `A ↦ A ^ p` on positive semidefinite matrices when
`p ∈ [0, 1]`. -/
theorem PosSemidef.le_rpow_one_sub_smul_add_smul {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (1 - t) • A ^ p + t • B ^ p ≤ ((1 - t) • A + t • B) ^ p :=
  (concaveOn_posSemidef_rpow hp).2 hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end PowerConcavityZeroOne

/-! ### Hansen's Operator Jensen Inequalities for Isometries -/

section HansenOperatorJensen

variable {𝕜 n k : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

/-- **Hansen's operator Jensen inequality on `[0, 1]`**: for any `p ∈ [0, 1]`, positive
semidefinite `A : Matrix n n 𝕜`, and isometric `V : Matrix n k 𝕜` (`Vᴴ * V = 1`),
`Vᴴ * A ^ p * V ≤ (Vᴴ * A * V) ^ p`. -/
theorem PosSemidef.conjTranspose_mul_rpow_mul_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {V : Matrix n k 𝕜} (hV : Vᴴ * V = 1) :
    Vᴴ * A ^ p * V ≤ (Vᴴ * A * V) ^ p := by
  have hconc : ConcaveOn ℝ {M : Matrix n n 𝕜 | M.PosSemidef} (cfc (fun x : ℝ ↦ x ^ p)) :=
    (concaveOn_posSemidef_rpow hp).congr fun M hM ↦ CFC.rpow_eq_cfc_real hM.nonneg
  have hstep := conjTranspose_mul_cfc_mul_le_cfc_conjTranspose_mul_mul hconc
    (fun M hM U _ ↦ by
      simpa only [Set.mem_ofPred_eq, star_eq_conjTranspose] using hM.mul_mul_conjTranspose_same U)
    hA hA.isHermitian hV
  rwa [← CFC.rpow_eq_cfc_real hA.nonneg,
    ← CFC.rpow_eq_cfc_real (hA.conjTranspose_mul_mul_same V).nonneg] at hstep

/-- Inverse-power compression bound for positive definite matrices: for `p ∈ [0, 1]`, positive
definite `A`, and isometric `V` (`Vᴴ * V = 1`), `(Vᴴ * A * V)⁻¹ ^ p ≤ (Vᴴ * A ^ p * V)⁻¹`. -/
theorem PosDef.inv_rpow_conjTranspose_mul_mul_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {A : Matrix n n 𝕜} (hA : A.PosDef) {V : Matrix n k 𝕜} (hV : Vᴴ * V = 1) :
    (Vᴴ * A * V)⁻¹ ^ p ≤ (Vᴴ * A ^ p * V)⁻¹ := by
  have hB : (Vᴴ * A * V).PosDef := posDef_conjTranspose_mul_mul_of_isometry hA hV
  have hC : (Vᴴ * A ^ p * V).PosDef :=
    posDef_conjTranspose_mul_mul_of_isometry (hA.rpow_posDef p) hV
  have hinv := hC.inv_le_inv (hA.posSemidef.conjTranspose_mul_rpow_mul_le hp hV)
  have hlhs : ((Vᴴ * A * V) ^ p)⁻¹ = (Vᴴ * A * V)⁻¹ ^ p := by
    rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow _ p hB.isStrictlyPositive, hB.rpow_neg]
  rwa [hlhs] at hinv

/-- Negative-power compression bound against `(Vᴴ * A ^ p * V)⁻¹`: for `p ∈ [0, 1]`, positive
definite `A`, and isometric `V` (`Vᴴ * V = 1`), `(Vᴴ * A * V) ^ (-p) ≤ (Vᴴ * A ^ p * V)⁻¹`. -/
theorem PosDef.rpow_neg_conjTranspose_mul_mul_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {A : Matrix n n 𝕜} (hA : A.PosDef) {V : Matrix n k 𝕜} (hV : Vᴴ * V = 1) :
    (Vᴴ * A * V) ^ (-p) ≤ (Vᴴ * A ^ p * V)⁻¹ := by
  rw [(posDef_conjTranspose_mul_mul_of_isometry hA hV).rpow_neg]
  exact hA.inv_rpow_conjTranspose_mul_mul_le hp hV

/-- **Hansen's convex operator Jensen inequality on `[1, 2]`**: for any `p ∈ [1, 2]`, positive
semidefinite `A : Matrix n n 𝕜`, and isometric `V : Matrix n k 𝕜` (`Vᴴ * V = 1`),
`(Vᴴ * A * V) ^ p ≤ Vᴴ * A ^ p * V`. -/
theorem PosSemidef.rpow_conjTranspose_mul_mul_le {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {V : Matrix n k 𝕜} (hV : Vᴴ * V = 1) :
    (Vᴴ * A * V) ^ p ≤ Vᴴ * A ^ p * V := by
  have hconc : ConcaveOn ℝ {M : Matrix n n 𝕜 | M.PosSemidef} (cfc (fun x : ℝ ↦ -(x ^ p))) := by
    refine (convexOn_posSemidef_rpow hp).neg.congr fun M hM ↦ ?_
    rw [Pi.neg_apply, CFC.rpow_eq_cfc_real hM.nonneg, ← cfc_neg (fun x : ℝ ↦ x ^ p) M]
  have hstep := conjTranspose_mul_cfc_mul_le_cfc_conjTranspose_mul_mul hconc
    (fun M hM U _ ↦ by
      simpa only [Set.mem_ofPred_eq, star_eq_conjTranspose] using hM.mul_mul_conjTranspose_same U)
    hA hA.isHermitian hV
  rwa [cfc_neg (fun x : ℝ ↦ x ^ p) A, cfc_neg (fun x : ℝ ↦ x ^ p) (Vᴴ * A * V),
    ← CFC.rpow_eq_cfc_real hA.nonneg,
    ← CFC.rpow_eq_cfc_real (hA.conjTranspose_mul_mul_same V).nonneg,
    Matrix.mul_neg, Matrix.neg_mul, neg_le_neg_iff] at hstep

/-- **Hansen's convex operator Jensen inequality on `[-1, 0]`**: for any `p ∈ [-1, 0]`, positive
definite `A : Matrix n n 𝕜`, and isometric `V : Matrix n k 𝕜` (`Vᴴ * V = 1`),
`(Vᴴ * A * V) ^ p ≤ Vᴴ * A ^ p * V`. -/
theorem PosDef.rpow_conjTranspose_mul_mul_le_of_mem_Icc_neg_one_zero
    {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0)
    {A : Matrix n n 𝕜} (hA : A.PosDef) {V : Matrix n k 𝕜} (hV : Vᴴ * V = 1) :
    (Vᴴ * A * V) ^ p ≤ Vᴴ * A ^ p * V := by
  have hq : -p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have h1 : (Vᴴ * A * V) ^ p ≤ (Vᴴ * A ^ (-p) * V)⁻¹ := by
    simpa only [neg_neg] using hA.rpow_neg_conjTranspose_mul_mul_le hq hV
  have h2 : (Vᴴ * A ^ (-p) * V)⁻¹ ≤ Vᴴ * (A ^ (-p))⁻¹ * V :=
    conjTranspose_mul_mul_inv_le (hA.rpow_posDef (-p)) hV
  have hinv : (A ^ (-p))⁻¹ = A ^ p := by
    rw [Matrix.nonsing_inv_eq_ringInverse, CFC.inverse_rpow A (-p) hA.isStrictlyPositive, neg_neg]
  exact h1.trans (hinv ▸ h2)

end HansenOperatorJensen

/-! ### Weyl Loewner Monotonicity and Fractional-Power Eigenvalues -/

section WeylAndRpowEigenvalues

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- **Weyl Loewner monotonicity of descending eigenvalues**: if `A` and `B` are Hermitian matrices
with `A ≤ B` in the Loewner order, then `hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i` for all `i`. -/
theorem _root_.PaperLib.Analysis.eigenvalues₀_le_eigenvalues₀_of_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hab : A ≤ B) (i : Fin (Fintype.card n)) :
    hA.eigenvalues₀ i ≤ hB.eigenvalues₀ i := by
  have hBA : (B - A).PosSemidef := Matrix.le_iff.mp hab
  have hC : (B - A).IsHermitian := hBA.isHermitian
  let lastIdx : Fin (Fintype.card n) := ⟨Fintype.card n - 1, Nat.sub_lt i.pos Nat.one_pos⟩
  have hweyl := hA.le_eigenvalues₀_add hC (i := i) (j := lastIdx) (k := i)
    (by dsimp [lastIdx]; omega)
  have hnn : 0 ≤ hC.eigenvalues₀ lastIdx := hBA.eigenvalues₀_nonneg lastIdx
  have hcongr : ∀ {M₁ M₂ : Matrix n n 𝕜} (h₁ : M₁.IsHermitian) (h₂ : M₂.IsHermitian),
      M₁ = M₂ → h₁.eigenvalues₀ i = h₂.eigenvalues₀ i := by
    rintro M _ h₁ h₂ rfl; rfl
  have heq : (hA.add hC).eigenvalues₀ i = hB.eigenvalues₀ i :=
    hcongr (hA.add hC) hB (add_sub_cancel A B)
  linarith

/-- **Weyl Loewner monotonicity of ascending eigenvalues**: if `A` and `B` are Hermitian matrices
with `A ≤ B` in the Loewner order, then `hA.eigenvaluesInc i ≤ hB.eigenvaluesInc i` for all `i`. -/
theorem IsHermitian.eigenvaluesInc_le_eigenvaluesInc_of_le {A B : Matrix n n 𝕜}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (hab : A ≤ B) (i : Fin (Fintype.card n)) :
    hA.eigenvaluesInc i ≤ hB.eigenvaluesInc i := by
  rw [hA.eigenvaluesInc_def, hB.eigenvaluesInc_def]
  exact (PaperLib.Analysis.eigenvalues₀_le_eigenvalues₀_of_le hA) hB hab i.rev

private lemma spectral_rpow_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef) (p : ℝ) :
    A ^ p = (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜) *
      diagonal (fun i ↦ ((hA.isHermitian.eigenvalues i ^ p : ℝ) : 𝕜)) *
      (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ := by
  rw [CFC.rpow_eq_cfc_real hA.nonneg, hA.isHermitian.cfc_eq, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply]; rfl

private lemma eigenvalues₀_eq_of_charpoly_prod {M : Matrix n n 𝕜} (hM : M.IsHermitian)
    {μ : Fin (Fintype.card n) → ℝ} (hanti : Antitone μ)
    (hchar : M.charpoly = ∏ i : Fin (Fintype.card n), (Polynomial.X - Polynomial.C (μ i : 𝕜))) :
    hM.eigenvalues₀ = μ := by
  have hroots : M.charpoly.roots.map RCLike.re = Multiset.map μ Finset.univ.val := by
    rw [hchar, Polynomial.roots_prod]
    · simp [Function.comp_def]
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  apply List.ofFn_injective
  rw [← hM.sort_roots_charpoly_eq_eigenvalues₀]
  simp only [hroots, Fin.univ_val_map, Multiset.coe_sort]
  apply List.mergeSort_of_pairwise
  simp_rw [decide_eq_true_eq, ← List.sortedGE_iff_pairwise]; exact hanti.sortedGE_ofFn

/-- For positive semidefinite `A` and `0 ≤ p`, the `i`-th descending eigenvalue of `A ^ p` equals
`(hA.isHermitian.eigenvalues₀ i) ^ p` (including `p = 0`, where both sides equal `1`). -/
theorem PosSemidef.eigenvalues₀_rpow_of_nonneg {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {p : ℝ} (hp : 0 ≤ p) (i : Fin (Fintype.card n))
    (hAp : (A ^ p).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := p))).isHermitian) :
    hAp.eigenvalues₀ i = (hA.isHermitian.eigenvalues₀ i) ^ p := by
  refine congrFun (eigenvalues₀_eq_of_charpoly_prod hAp
    (fun _ j hij ↦ Real.rpow_le_rpow (hA.eigenvalues₀_nonneg j)
      (hA.isHermitian.eigenvalues₀_antitone hij) hp) ?_) i
  rw [spectral_rpow_eq hA p, charpoly_mul_comm, ← Matrix.mul_assoc,
    show (hA.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)ᴴ *
      hA.isHermitian.eigenvectorUnitary = 1 by
        simpa [star_eq_conjTranspose] using
          Unitary.coe_star_mul_self hA.isHermitian.eigenvectorUnitary,
    Matrix.one_mul, charpoly_diagonal]
  exact (Fintype.prod_equiv (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))) _ _
    fun j ↦ by rw [hA.isHermitian.eigenvalues_apply_equivOfCardEq]).symm

/-- For positive semidefinite `A` and `0 ≤ p`, the `i`-th ascending eigenvalue of `A ^ p` equals
`(hA.isHermitian.eigenvaluesInc i) ^ p` (including `p = 0`, where both sides equal `1`). -/
theorem PosSemidef.eigenvaluesInc_rpow {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {p : ℝ} (hp : 0 ≤ p) (i : Fin (Fintype.card n))
    (hAp : (A ^ p).IsHermitian :=
      (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := p))).isHermitian) :
    hAp.eigenvaluesInc i = (hA.isHermitian.eigenvaluesInc i) ^ p := by
  rw [hAp.eigenvaluesInc_def, hA.isHermitian.eigenvaluesInc_def]
  exact hA.eigenvalues₀_rpow_of_nonneg hp i.rev hAp

variable {k : Type*} [Fintype k] [DecidableEq k] in
/-- Eigenvalue consequence of Hansen's operator Jensen inequality and Weyl monotonicity: for
`p ∈ [0, 1]`, positive semidefinite `A`, and isometric `V` (`Vᴴ * V = 1`), the `i`-th ascending
eigenvalue of `Vᴴ * A ^ p * V` is at most the `p`-th power of the `i`-th ascending eigenvalue of
`Vᴴ * A * V`. -/
theorem PosSemidef.eigenvaluesInc_conjTranspose_mul_rpow_mul_le {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1)
    {A : Matrix n n 𝕜} (hA : A.PosSemidef) {V : Matrix n k 𝕜} (hV : Vᴴ * V = 1)
    (i : Fin (Fintype.card k))
    (hL : (Vᴴ * A ^ p * V).IsHermitian := isHermitian_conjTranspose_mul_mul V
      (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := A) (y := p))).isHermitian) :
    hL.eigenvaluesInc i ≤
      ((isHermitian_conjTranspose_mul_mul V hA.isHermitian).eigenvaluesInc i) ^ p := by
  have hB : (Vᴴ * A * V).PosSemidef := hA.conjTranspose_mul_mul_same V
  have hBp : ((Vᴴ * A * V) ^ p).IsHermitian :=
    (nonneg_iff_posSemidef.mp (CFC.rpow_nonneg (a := Vᴴ * A * V) (y := p))).isHermitian
  calc hL.eigenvaluesInc i
      ≤ hBp.eigenvaluesInc i :=
          hL.eigenvaluesInc_le_eigenvaluesInc_of_le hBp
            (hA.conjTranspose_mul_rpow_mul_le hp hV) i
    _ = ((isHermitian_conjTranspose_mul_mul V hA.isHermitian).eigenvaluesInc i) ^ p :=
          hB.eigenvaluesInc_rpow hp.1 i hBp

end WeylAndRpowEigenvalues

/-! ### Sharp `Fin 2` Counterexamples Outside `[0, 1]` -/

section CounterexamplesFinTwo

/-- Sharp `Fin 2` failure of `[0, 1]` isometric submultiplicativity at `p = 2`: there exist a
positive definite matrix `A : Matrix (Fin 2) (Fin 2) ℝ` and a unit column isometry
`V : Matrix (Fin 2) (Fin 1) ℝ` (`Vᵀ * V = 1`) such that
`(Vᵀ * A * V) ^ (2 : ℝ) < Vᵀ * A ^ (2 : ℝ) * V`, hence
`¬ (Vᵀ * A ^ (2 : ℝ) * V ≤ (Vᵀ * A * V) ^ (2 : ℝ))`. -/
theorem exists_not_conjTranspose_mul_sq_mul_le_fin_two :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ) (V : Matrix (Fin 2) (Fin 1) ℝ),
      A.PosDef ∧ Vᵀ * V = 1 ∧
        (Vᵀ * A * V) ^ (2 : ℝ) < Vᵀ * A ^ (2 : ℝ) * V ∧
        ¬ (Vᵀ * A ^ (2 : ℝ) * V ≤ (Vᵀ * A * V) ^ (2 : ℝ)) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![1, 2]]
  let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
  have hA : A.PosDef := by
    have hdecomp : A = (1 : Matrix (Fin 2) (Fin 2) ℝ) + vecMulVec ![1, 1] (star ![1, (1 : ℝ)]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A] <;> norm_num
    exact hdecomp ▸ Matrix.PosDef.one.add_posSemidef (posSemidef_vecMulVec_self_star _)
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]
  have hVAV : Vᵀ * A * V = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j
    simp [A, V, Matrix.mul_apply, Fin.sum_univ_two]
  have hA2 : A ^ (2 : ℝ) = A * A := by
    simpa [sq] using (CFC.rpow_natCast A 2 hA.posSemidef.nonneg : A ^ ((2 : ℕ) : ℝ) = A ^ (2 : ℕ))
  have hVAV_psd : (Vᵀ * A * V).PosSemidef := by
    have hVT : Vᵀ = Vᴴ := by ext i j; rfl
    rw [hVT]; exact hA.posSemidef.conjTranspose_mul_mul_same V
  have hVAV2 : (Vᵀ * A * V) ^ (2 : ℝ) = (4 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hsq : (Vᵀ * A * V) ^ (2 : ℝ) = (Vᵀ * A * V) * (Vᵀ * A * V) := by
      simpa [sq] using (CFC.rpow_natCast (Vᵀ * A * V) 2 hVAV_psd.nonneg :
        (Vᵀ * A * V) ^ ((2 : ℕ) : ℝ) = (Vᵀ * A * V) ^ (2 : ℕ))
    rw [hsq, hVAV]; ext i j; fin_cases i; fin_cases j; simp; norm_num
  have hVA2V : Vᵀ * A ^ (2 : ℝ) * V = (5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [hA2]; ext i j; fin_cases i; fin_cases j
    simp [A, V, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hlt : (Vᵀ * A * V) ^ (2 : ℝ) < Vᵀ * A ^ (2 : ℝ) * V := by
    rw [lt_iff_le_and_ne]
    refine ⟨?_, ?_⟩
    · rw [Matrix.le_iff, hVA2V, hVAV2, show (5 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) -
        (4 : ℝ) • 1 = 1 by ext i j; fin_cases i; fin_cases j; simp; norm_num]
      exact PosSemidef.one
    · intro heq
      have h00 := congrArg (fun M : Matrix (Fin 1) (Fin 1) ℝ ↦ M 0 0) heq
      rw [hVAV2, hVA2V] at h00; simp at h00
  exact ⟨A, V, hA, hV, hlt, not_le_of_gt hlt⟩

/-- Sharp `Fin 2` failure of Loewner power concavity at `p = 2`: there exist positive definite
matrices `A, B : Matrix (Fin 2) (Fin 2) 𝕜` violating midpoint concavity
`(1 / 2) • A ^ 2 + (1 / 2) • B ^ 2 ≤ ((1 / 2) • A + (1 / 2) • B) ^ 2`. -/
theorem exists_not_concaveOn_posSemidef_sq_fin_two {𝕜 : Type*} [RCLike 𝕜] :
    ∃ A B : Matrix (Fin 2) (Fin 2) 𝕜,
      A.PosDef ∧ B.PosDef ∧
        ¬ ((1 / 2 : ℝ) • A ^ (2 : ℝ) + (1 / 2 : ℝ) • B ^ (2 : ℝ) ≤
          ((1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B) ^ (2 : ℝ)) := by
  let A : Matrix (Fin 2) (Fin 2) 𝕜 := 1
  let B : Matrix (Fin 2) (Fin 2) 𝕜 := (3 : ℝ) • 1
  have hA : A.PosDef := Matrix.PosDef.one
  have hB : B.PosDef := Matrix.PosDef.one.smul (by positivity)
  refine ⟨A, B, hA, hB, fun hle ↦ ?_⟩
  have hmid : (1 / 2 : ℝ) • A + (1 / 2 : ℝ) • B = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    dsimp [A, B]; module
  have hA2 : A ^ (2 : ℝ) = 1 := by simp [A]
  have hB2 : B ^ (2 : ℝ) = (9 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    dsimp [B]; rw [Matrix.PosDef.one.smul_rpow (by positivity : (0 : ℝ) < 3) 2, CFC.one_rpow]
    norm_num
  have hM2 : ((2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜)) ^ (2 : ℝ) = (4 : ℝ) • 1 := by
    rw [Matrix.PosDef.one.smul_rpow (by positivity : (0 : ℝ) < 2) 2, CFC.one_rpow]; norm_num
  rw [hmid, hA2, hB2, hM2] at hle
  have hv := (Matrix.le_iff.mp hle).re_dotProduct_nonneg ![(1 : 𝕜), 0]
  have hdiff : (4 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) 𝕜) -
      ((1 / 2 : ℝ) • 1 + (1 / 2 : ℝ) • (9 : ℝ) • 1) = (-1 : ℝ) • 1 := by module
  rw [hdiff] at hv
  simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply,
    RCLike.real_smul_eq_coe_smul (K := 𝕜), smul_eq_mul, Pi.star_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one, star_one, star_zero] at hv
  norm_num at hv

end CounterexamplesFinTwo

end Matrix

module

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.Loewner.Basic
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.PosDef

/-!
# Extended Loewner–Bendat–Sherman Power Convexity and Sharp `2 × 2` Counterexamples

For Hermitian positive semidefinite and positive definite matrices over an `RCLike` scalar field
`𝕜` ($\mathbb{R}$ or $\mathbb{C}$), this module proves the extended Loewner–Bendat–Sherman operator
power laws beyond the concave $[0, 1]$ regime:

1. Convexity of `A ↦ A ^ p` on `{A | A.PosSemidef}` for `p ∈ [1, 2]` via the Bochner integral
   representation of fractional powers (`rpowIntegrand₁₂`).
2. Antitonicity and convexity of `A ↦ A ^ p` on `{A | A.PosDef}` for `p ∈ [-1, 0]` via inversion
   and the `[0, 1]` integral representation (`rpowIntegrand₀₁`).
3. Sharp `2 × 2` positive definite counterexamples showing failure of Loewner monotonicity at
   `p = 2` and failure of midpoint convexity at `p = 3`.

## Main declarations

- `Matrix.convexOn_posSemidef_rpow`, `Matrix.PosSemidef.rpow_one_sub_smul_add_smul_le`.
- `Matrix.antitoneOn_posDef_rpow`, `Matrix.PosDef.rpow_le_rpow_of_mem_Icc_neg_one_zero`,
  `Matrix.convexOn_posDef_rpow_neg_one_zero`,
  `Matrix.PosDef.rpow_one_sub_smul_add_smul_le_of_mem_Icc_neg_one_zero`.
- `Matrix.not_sq_le_sq_fin_two`, `Matrix.not_midpoint_cube_le_fin_two`.

## Source correspondence

- `Matrix.convexOn_posSemidef_rpow`,
  `Matrix.PosSemidef.rpow_one_sub_smul_add_smul_le`, `Matrix.antitoneOn_posDef_rpow`,
  `Matrix.PosDef.rpow_le_rpow_of_mem_Icc_neg_one_zero`,
  `Matrix.convexOn_posDef_rpow_neg_one_zero`,
  `Matrix.PosDef.rpow_one_sub_smul_add_smul_le_of_mem_Icc_neg_one_zero`,
  `Matrix.not_sq_le_sq_fin_two`, `Matrix.not_midpoint_cube_le_fin_two`.
-/

public section

noncomputable section

open Set MeasureTheory Real
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator NNReal

namespace Matrix

/-! ### Extended Loewner–Bendat–Sherman Power Convexity and Sharp `2 × 2` Counterexamples -/

section LoewnerRpow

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

private lemma cfcₙ_rpowIntegrand₁₂_eq {A : Matrix n n 𝕜} (hA : A.PosSemidef)
    {p t : ℝ} (hp : p ∈ Ioo 1 2) (ht : 0 < t) :
    cfcₙ (rpowIntegrand₁₂ p t) A =
      t ^ (p - 1) • (t⁻¹ • A + t • (t • (1 : Matrix n n 𝕜) + A)⁻¹ - 1) := by
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  have hfin : (spectrum ℝ A).Finite := A.finite_real_spectrum
  have hqfin : (quasispectrum ℝ A).Finite :=
    quasispectrum_eq_spectrum_union_zero ℝ A ▸ hfin.union (finite_singleton 0)
  rw [cfcₙ_eq_cfc (hf := hqfin.continuousOn _) (hf0 := rpowIntegrand₁₂_zero ht),
    cfc_congr (g := fun x : ℝ ↦ t ^ (p - 1) * (t⁻¹ * x + t * (t + x)⁻¹ - 1)) fun x hx ↦ by
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
      have htr : t + x ≠ 0 := by linarith
      rw [rpowIntegrand₁₂_eq_mul_rpowIntegrand₀₁ hx0 ht,
        rpowIntegrand₀₁_eq_sub (by linarith [hp.2]) ht,
        Real.rpow_sub ht (p - 1) 1, Real.rpow_one]
      field_simp [ht.ne', htr]
      ring,
    cfc_const_mul (t ^ (p - 1)) _ A (hfin.continuousOn _)]
  congr 1
  rw [cfc_sub _ _ A (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_add (f := fun x : ℝ ↦ t⁻¹ * x) (g := fun x : ℝ ↦ t * (t + x)⁻¹) (a := A)
      (hfin.continuousOn _) (hfin.continuousOn _),
    cfc_const_mul t⁻¹ (fun x : ℝ ↦ x) A (hfin.continuousOn _),
    cfc_id' ℝ A hA.isHermitian.isSelfAdjoint, cfc_const_mul t _ A (hfin.continuousOn _),
    cfc_const (1 : ℝ) A, Algebra.algebraMap_eq_smul_one, one_smul, cfc_inv_add_const hA ht]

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

private lemma rpow_le_rpow_zero_one {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hab : A ≤ B) : A ^ q ≤ B ^ q := by
  have hA0 : 0 ≤ A := hA.nonneg
  have hB0 : 0 ≤ B := hA0.trans hab
  rcases eq_or_lt_of_le hq.1 with rfl | hq0; · rw [CFC.rpow_zero A hA0, CFC.rpow_zero B hB0]
  rcases eq_or_lt_of_le hq.2 with rfl | hq1; · rwa [CFC.rpow_one A hA0, CFC.rpow_one B hB0]
  let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
  let qnn : ℝ≥0 := ⟨q, hq0.le⟩
  obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ (Matrix n n 𝕜)
    (⟨hq0, hq1⟩ : qnn ∈ Ioo (0 : ℝ≥0) 1)
  have hrep : ∀ {M : Matrix n n 𝕜}, 0 ≤ M →
      M ^ q = ∫ t in Ioi 0, cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) M ∂μ := fun {M} hM ↦ by
    change M ^ (qnn : ℝ) = _
    rw [← CFC.nnrpow_eq_rpow (hq0 : 0 < qnn)]; exact (hμ M hM).2
  rw [hrep hA0, hrep hB0]
  refine integral_mono_ae (hμ A hA0).1 (hμ B hB0).1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := ht
  have h1 : cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) A =
      t ^ (q - 1) • (1 : Matrix n n 𝕜) - t ^ q • (t • (1 : Matrix n n 𝕜) + A)⁻¹ :=
    cfcₙ_rpowIntegrand₀₁_eq hA ⟨hq0, hq1⟩ ht_pos
  have h2 : cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) B =
      t ^ (q - 1) • (1 : Matrix n n 𝕜) - t ^ q • (t • (1 : Matrix n n 𝕜) + B)⁻¹ :=
    cfcₙ_rpowIntegrand₀₁_eq (nonneg_iff_posSemidef.mp hB0) ⟨hq0, hq1⟩ ht_pos
  rw [h1, h2]
  have hAt := (Matrix.PosDef.one.smul ht_pos).add_posSemidef hA
  exact sub_le_sub_left (smul_le_smul_of_nonneg_left
    (hAt.inv_le_inv (add_le_add_right hab (t • (1 : Matrix n n 𝕜))))
    (Real.rpow_nonneg ht_pos.le q)) _

private lemma posDef_rpow_neg {A : Matrix n n 𝕜} (hA : A.PosDef) (q : ℝ) : A ^ (-q) = A⁻¹ ^ q := by
  let u : (Matrix n n 𝕜)ˣ := hA.isUnit.unit
  have hu : (u : Matrix n n 𝕜) = A := IsUnit.unit_spec hA.isUnit
  have hu_inv : (↑u⁻¹ : Matrix n n 𝕜) = A⁻¹ :=
    (Matrix.inv_eq_right_inv (by rw [← hu, Units.mul_inv])).symm
  simpa [hu, hu_inv] using CFC.rpow_neg u q (by rw [hu]; exact hA.posSemidef.nonneg)

/-- Loewner–Bendat–Sherman power convexity on `[1, 2]`: for every `p ∈ [1, 2]`, `A ↦ A ^ p` is
Loewner convex on the positive semidefinite cone `{A | A.PosSemidef}`. -/
theorem convexOn_posSemidef_rpow {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosSemidef} (fun A ↦ A ^ p) := by
  have hset : {A : Matrix n n 𝕜 | A.PosSemidef} = Ici (0 : Matrix n n 𝕜) := by
    ext A; exact nonneg_iff_posSemidef.symm
  rw [hset]
  rcases eq_or_lt_of_le hp.1 with rfl | hp1
  · exact (convexOn_id (convex_Ici (0 : Matrix n n 𝕜))).congr fun A hA ↦ (CFC.rpow_one A hA).symm
  rcases eq_or_lt_of_le hp.2 with rfl | hp2
  · refine ⟨convex_Ici 0, fun A hA B hB a b ha hb hab ↦ ?_⟩
    dsimp only
    have hcomb : 0 ≤ a • A + b • B := add_nonneg (smul_nonneg ha hA) (smul_nonneg hb hB)
    have hsq : ∀ {M : Matrix n n 𝕜}, 0 ≤ M → M ^ (2 : ℝ) = M * M := fun {M} hM ↦ by
      simpa [sq] using (CFC.rpow_natCast M 2 hM : M ^ ((2 : ℕ) : ℝ) = M ^ (2 : ℕ))
    rw [hsq hA, hsq hB, hsq hcomb, Matrix.le_iff]
    obtain rfl : a = 1 - b := by linarith
    have hexpand : (1 - b) • (A * A) + b • (B * B) - ((1 - b) • A + b • B) * ((1 - b) • A + b • B) =
        ((1 - b) * b) • ((A - B)ᴴ * (A - B)) := by
      rw [conjTranspose_sub, (nonneg_iff_posSemidef.mp hA).isHermitian.eq,
        (nonneg_iff_posSemidef.mp hB).isHermitian.eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub,
        Matrix.smul_mul, Matrix.mul_smul]
      module
    exact hexpand ▸ (posSemidef_conjTranspose_mul_self (A - B)).smul (mul_nonneg ha hb)
  · let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
    let pnn : ℝ≥0 := ⟨p, by linarith⟩
    have hpnn_pos : 0 < pnn := by exact_mod_cast (by linarith : (0 : ℝ) < p)
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₁₂ (Matrix n n 𝕜)
      (⟨hp1, hp2⟩ : pnn ∈ Ioo (1 : ℝ≥0) 2)
    refine ⟨convex_Ici 0, fun A hA B hB a b ha hb hab ↦ ?_⟩
    dsimp only
    have hcomb : 0 ≤ a • A + b • B := add_nonneg (smul_nonneg ha hA) (smul_nonneg hb hB)
    have hrep : ∀ {M : Matrix n n 𝕜}, 0 ≤ M →
        M ^ p = ∫ t in Ioi 0, cfcₙ (rpowIntegrand₁₂ (pnn : ℝ) t) M ∂μ := fun {M} hM ↦ by
      change M ^ (pnn : ℝ) = _; rw [← CFC.nnrpow_eq_rpow hpnn_pos]; exact (hμ M hM).2
    have hintA : IntegrableOn (fun t ↦ a • cfcₙ (rpowIntegrand₁₂ (pnn : ℝ) t) A) (Ioi 0) μ :=
      (hμ A hA).1.smul a
    have hintB : IntegrableOn (fun t ↦ b • cfcₙ (rpowIntegrand₁₂ (pnn : ℝ) t) B) (Ioi 0) μ :=
      (hμ B hB).1.smul b
    rw [hrep hcomb, hrep hA, hrep hB, ← integral_smul, ← integral_smul, ← integral_add hintA hintB]
    refine integral_mono_ae (hμ _ hcomb).1 (hintA.add hintB) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    have hc : ∀ {M : Matrix n n 𝕜}, 0 ≤ M → cfcₙ (rpowIntegrand₁₂ (pnn : ℝ) t) M =
        t ^ (p - 1) • (t⁻¹ • M + t • (t • (1 : Matrix n n 𝕜) + M)⁻¹ - 1) :=
      fun {M} hM ↦ cfcₙ_rpowIntegrand₁₂_eq (nonneg_iff_posSemidef.mp hM) ⟨hp1, hp2⟩ ht_pos
    rw [hc hcomb, hc hA, hc hB]
    have hstep := shift_inv_comb_le ht_pos hA hB ha hb hab
    have hlin : a • (t⁻¹ • A + t • (t • (1 : Matrix n n 𝕜) + A)⁻¹ - 1) +
          b • (t⁻¹ • B + t • (t • (1 : Matrix n n 𝕜) + B)⁻¹ - 1) =
        t⁻¹ • (a • A + b • B) +
          t • (a • (t • (1 : Matrix n n 𝕜) + A)⁻¹ + b • (t • (1 : Matrix n n 𝕜) + B)⁻¹) -
          (a + b) • (1 : Matrix n n 𝕜) := by module
    have hinner : t⁻¹ • (a • A + b • B) + t • (t • (1 : Matrix n n 𝕜) + (a • A + b • B))⁻¹ - 1 ≤
        a • (t⁻¹ • A + t • (t • (1 : Matrix n n 𝕜) + A)⁻¹ - 1) +
          b • (t⁻¹ • B + t • (t • (1 : Matrix n n 𝕜) + B)⁻¹ - 1) := by
      rw [hlin, hab, one_smul]
      exact sub_le_sub_right (add_le_add_right (smul_le_smul_of_nonneg_left hstep ht_pos.le) _) _
    have hscaled := smul_le_smul_of_nonneg_left hinner (Real.rpow_nonneg ht_pos.le (p - 1))
    have hrhs_eq : t ^ (p - 1) • (a • (t⁻¹ • A + t • (t • (1 : Matrix n n 𝕜) + A)⁻¹ - 1) +
          b • (t⁻¹ • B + t • (t • (1 : Matrix n n 𝕜) + B)⁻¹ - 1)) =
        a • t ^ (p - 1) • (t⁻¹ • A + t • (t • (1 : Matrix n n 𝕜) + A)⁻¹ - 1) +
          b • t ^ (p - 1) • (t⁻¹ • B + t • (t • (1 : Matrix n n 𝕜) + B)⁻¹ - 1) := by module
    rwa [hrhs_eq] at hscaled

/-- Explicit Loewner convexity inequality for `A ↦ A ^ p` on positive semidefinite matrices when
`p ∈ [1, 2]`. -/
theorem PosSemidef.rpow_one_sub_smul_add_smul_le {p : ℝ} (hp : p ∈ Icc (1 : ℝ) 2)
    {A B : Matrix n n 𝕜} (hA : A.PosSemidef) (hB : B.PosSemidef) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B) ^ p ≤ (1 - t) • A ^ p + t • B ^ p :=
  (convexOn_posSemidef_rpow hp).2 hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

/-- Loewner antitonicity of negative fractional powers: for every `p ∈ [-1, 0]`, `A ↦ A ^ p` is
`AntitoneOn` the positive definite cone `{A | A.PosDef}`. -/
theorem antitoneOn_posDef_rpow {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0) :
    AntitoneOn (fun A : Matrix n n 𝕜 ↦ A ^ p) {A | A.PosDef} := by
  intro A hA B hB hab
  dsimp only
  have hAp : A ^ p = A⁻¹ ^ (-p) := by simpa only [neg_neg] using posDef_rpow_neg hA (-p)
  have hBp : B ^ p = B⁻¹ ^ (-p) := by simpa only [neg_neg] using posDef_rpow_neg hB (-p)
  rw [hAp, hBp]
  exact rpow_le_rpow_zero_one ⟨by linarith [hp.2], by linarith [hp.1]⟩
    hB.inv.posSemidef (hA.inv_le_inv hab)

/-- Explicit Loewner antitonicity of `A ↦ A ^ p` for `p ∈ [-1, 0]` and `0 < A ≤ B`. -/
theorem PosDef.rpow_le_rpow_of_mem_Icc_neg_one_zero {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0)
    {A B : Matrix n n 𝕜} (hA : A.PosDef) (hab : A ≤ B) : B ^ p ≤ A ^ p := by
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hab)
  exact antitoneOn_posDef_rpow hp hA hB hab

/-- Loewner convexity of negative fractional powers on `[-1, 0]`: for every `p ∈ [-1, 0]`, the map
`A ↦ A ^ p` is Loewner convex on the positive definite cone `{A | A.PosDef}`. -/
theorem convexOn_posDef_rpow_neg_one_zero {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0) :
    ConvexOn ℝ {A : Matrix n n 𝕜 | A.PosDef} (fun A ↦ A ^ p) := by
  have hq : -p ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hp.2], by linarith [hp.1]⟩
  rcases eq_or_lt_of_le hq.1 with hq0 | hq0
  · obtain rfl : p = 0 := by linarith
    exact (convexOn_const 1 TauCeti.convex_setOfPred_posDef).congr
      fun A hA ↦ (CFC.rpow_zero A hA.posSemidef.nonneg).symm
  rcases eq_or_lt_of_le hq.2 with hq1 | hq1
  · obtain rfl : p = -1 := by linarith
    exact convexOn_posDef_inv.congr fun A hA ↦ by
      rw [posDef_rpow_neg hA 1, CFC.rpow_one A⁻¹ hA.inv.posSemidef.nonneg]
  · let _ : NormedAlgebra ℝ (Matrix n n 𝕜) := Matrix.l2OpNormedAlgebraReal (n := n) (𝕜 := 𝕜)
    set q := -p
    let qnn : ℝ≥0 := ⟨q, hq0.le⟩
    obtain ⟨μ, hμ⟩ := CFC.exists_measure_nnrpow_eq_integral_cfcₙ_rpowIntegrand₀₁ (Matrix n n 𝕜)
      (⟨hq0, hq1⟩ : qnn ∈ Ioo (0 : ℝ≥0) 1)
    have hterm_eq : ∀ {t : ℝ}, 0 < t → ∀ {M : Matrix n n 𝕜}, M.PosDef →
        cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) M⁻¹ =
          t ^ (q - 2) • (t⁻¹ • (1 : Matrix n n 𝕜) + M)⁻¹ := by
      intro t ht M hM
      have hc : cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) M⁻¹ =
          t ^ (q - 1) • (1 : Matrix n n 𝕜) - t ^ q • (t • (1 : Matrix n n 𝕜) + M⁻¹)⁻¹ :=
        cfcₙ_rpowIntegrand₀₁_eq hM.inv.posSemidef ⟨hq0, hq1⟩ ht
      rw [hc]
      let _ : Invertible M := hM.isUnit.invertible
      let _ : Invertible (t⁻¹ • (1 : Matrix n n 𝕜) + M) :=
        ((Matrix.PosDef.one.smul (inv_pos.mpr ht)).add hM).isUnit.invertible
      have hinv1 : (t • (1 : Matrix n n 𝕜) + M⁻¹)⁻¹ =
          t⁻¹ • M * (t⁻¹ • (1 : Matrix n n 𝕜) + M)⁻¹ := by
        apply Matrix.inv_eq_right_inv
        calc (t • (1 : Matrix n n 𝕜) + M⁻¹) * (t⁻¹ • M * (t⁻¹ • 1 + M)⁻¹)
            = ((t • 1 + M⁻¹) * (t⁻¹ • M)) * (t⁻¹ • 1 + M)⁻¹ := by rw [Matrix.mul_assoc]
          _ = (M + t⁻¹ • 1) * (t⁻¹ • 1 + M)⁻¹ := by
              rw [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
                mul_inv_cancel₀ ht.ne', one_smul, Matrix.one_mul, Matrix.mul_smul,
                Matrix.inv_mul_of_invertible]
          _ = 1 := by rw [add_comm M, Matrix.mul_inv_of_invertible]
      have hsplit : t⁻¹ • M = t⁻¹ • (t⁻¹ • (1 : Matrix n n 𝕜) + M) - (t ^ 2)⁻¹ • 1 := by
        rw [smul_add, smul_smul, ← sq, ← inv_pow, add_sub_cancel_left]
      have halg : (t • (1 : Matrix n n 𝕜) + M⁻¹)⁻¹ =
          t⁻¹ • (1 : Matrix n n 𝕜) - (t ^ 2)⁻¹ • (t⁻¹ • (1 : Matrix n n 𝕜) + M)⁻¹ := by
        rw [hinv1, hsplit, Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_inv_of_invertible,
          Matrix.smul_mul, Matrix.one_mul]
      have hpow1 : t ^ q * t⁻¹ = t ^ (q - 1) := by
        rw [← Real.rpow_neg_one t, ← Real.rpow_add ht, sub_eq_add_neg]
      have hpow2 : t ^ q * (t ^ 2)⁻¹ = t ^ (q - 2) := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_neg ht.le, ← Real.rpow_add ht]; norm_num; ring_nf
      rw [halg, smul_sub, smul_smul, smul_smul, hpow1, hpow2]; abel
    refine ⟨TauCeti.convex_setOfPred_posDef, fun A hA B hB a b ha hb hab ↦ ?_⟩
    dsimp only
    have hcomb : (a • A + b • B).PosDef := TauCeti.convex_setOfPred_posDef hA hB ha hb hab
    have hrep : ∀ {M : Matrix n n 𝕜}, M.PosDef →
        M ^ p = ∫ t in Ioi 0, cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) M⁻¹ ∂μ := fun {M} hM ↦ by
      have hMp : M ^ p = M⁻¹ ^ q := by simpa only [q, neg_neg] using posDef_rpow_neg hM (-p)
      rw [hMp]; change M⁻¹ ^ (qnn : ℝ) = _
      rw [← CFC.nnrpow_eq_rpow (hq0 : 0 < qnn)]; exact (hμ M⁻¹ hM.inv.posSemidef.nonneg).2
    have hintA : IntegrableOn (fun t ↦ a • cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) A⁻¹) (Ioi 0) μ :=
      (hμ A⁻¹ hA.inv.posSemidef.nonneg).1.smul a
    have hintB : IntegrableOn (fun t ↦ b • cfcₙ (rpowIntegrand₀₁ (qnn : ℝ) t) B⁻¹) (Ioi 0) μ :=
      (hμ B⁻¹ hB.inv.posSemidef.nonneg).1.smul b
    rw [hrep hcomb, hrep hA, hrep hB, ← integral_smul, ← integral_smul, ← integral_add hintA hintB]
    refine integral_mono_ae (hμ (a • A + b • B)⁻¹ hcomb.inv.posSemidef.nonneg).1
      (hintA.add hintB) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht_pos : 0 < t := ht
    rw [hterm_eq ht_pos hcomb, hterm_eq ht_pos hA, hterm_eq ht_pos hB]
    have hstep := shift_inv_comb_le (inv_pos.mpr ht_pos) hA.posSemidef.nonneg
      hB.posSemidef.nonneg ha hb hab
    have hscaled := smul_le_smul_of_nonneg_left hstep (Real.rpow_nonneg ht_pos.le (q - 2))
    have hrhs_eq : t ^ (q - 2) • (a • (t⁻¹ • (1 : Matrix n n 𝕜) + A)⁻¹ +
          b • (t⁻¹ • (1 : Matrix n n 𝕜) + B)⁻¹) =
        a • t ^ (q - 2) • (t⁻¹ • (1 : Matrix n n 𝕜) + A)⁻¹ +
          b • t ^ (q - 2) • (t⁻¹ • (1 : Matrix n n 𝕜) + B)⁻¹ := by module
    rwa [hrhs_eq] at hscaled

/-- Explicit Loewner convexity inequality for `A ↦ A ^ p` on positive definite matrices when
`p ∈ [-1, 0]`. -/
theorem PosDef.rpow_one_sub_smul_add_smul_le_of_mem_Icc_neg_one_zero
    {p : ℝ} (hp : p ∈ Icc (-1 : ℝ) 0) {A B : Matrix n n 𝕜} (hA : A.PosDef) (hB : B.PosDef)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((1 - t) • A + t • B) ^ p ≤ (1 - t) • A ^ p + t • B ^ p :=
  (convexOn_posDef_rpow_neg_one_zero hp).2 hA hB (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

end LoewnerRpow

section CounterexamplesFinTwo

variable {𝕜 : Type*} [RCLike 𝕜]

private lemma posDef_fin_two_of_cholesky (a b c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    ((Matrix.of ![![(a : 𝕜), (b : 𝕜)], ![0, (c : 𝕜)]])ᴴ *
      Matrix.of ![![(a : 𝕜), (b : 𝕜)], ![0, (c : 𝕜)]]).PosDef := by
  let L : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![(a : 𝕜), (b : 𝕜)], ![0, (c : 𝕜)]]
  have hunit : IsUnit L := by
    rw [Matrix.isUnit_iff_isUnit_det, show L.det = (a : 𝕜) * (c : 𝕜) by simp [L, det_fin_two],
      IsUnit.mul_iff]
    exact ⟨(RCLike.ofReal_ne_zero.mpr ha.ne').isUnit, (RCLike.ofReal_ne_zero.mpr hc.ne').isUnit⟩
  exact Matrix.PosDef.conjTranspose_mul_self L (Matrix.mulVec_injective_of_isUnit hunit)

/-- Sharp `2 × 2` failure of Loewner monotonicity at `p = 2`: the positive definite matrices
`A = [[1, 1], [1, 2]]` and `B = [[2, 1], [1, 2]]` satisfy `A ≤ B`, whereas neither
`A ^ (2 : ℕ) ≤ B ^ (2 : ℕ)` nor `A ^ (2 : ℝ) ≤ B ^ (2 : ℝ)` holds. -/
theorem not_sq_le_sq_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, 1], ![1, 2]]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![2, 1], ![1, 2]]
    A.PosDef ∧ B.PosDef ∧ A ≤ B ∧ ¬ (A ^ (2 : ℕ) ≤ B ^ (2 : ℕ)) ∧
      ¬ (A ^ (2 : ℝ) ≤ B ^ (2 : ℝ)) := by
  intro A B
  have hA : A.PosDef := by
    convert posDef_fin_two_of_cholesky (𝕜 := 𝕜) 1 1 1 zero_lt_one zero_lt_one using 1
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hle : A ≤ B := by
    rw [Matrix.le_iff]
    have hsub : B - A = Matrix.vecMulVec ![1, 0] (star ![1, (0 : 𝕜)]) := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [A, B, Matrix.vecMulVec_apply]; norm_num
      all_goals simp [A, B, Matrix.vecMulVec_apply]
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hB : B.PosDef := by
    simpa only [add_sub_cancel] using hA.add_posSemidef (Matrix.le_iff.mp hle)
  have hnot : ¬ (A ^ (2 : ℕ) ≤ B ^ (2 : ℕ)) := by
    intro h2
    have hv := (Matrix.le_iff.mp h2).re_dotProduct_nonneg ![(1 : 𝕜), -2]
    have hdiff : B ^ (2 : ℕ) - A ^ (2 : ℕ) = Matrix.of ![![(3 : 𝕜), 1], ![1, 0]] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [A, B, sq]; norm_num
      · simp [A, B, sq]; norm_num
      · simp [A, B, sq]; norm_num
      · simp [A, B, sq]
    have hval : star ![(1 : 𝕜), -2] ⬝ᵥ ((B ^ (2 : ℕ) - A ^ (2 : ℕ)) *ᵥ ![(1 : 𝕜), -2]) =
        (-1 : 𝕜) := by
      rw [hdiff]
      simp only [dotProduct, mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, star_one, star_neg,
        star_ofNat]
      norm_num
    rw [hval] at hv; norm_num at hv
  have hnot_real : ¬ (A ^ (2 : ℝ) ≤ B ^ (2 : ℝ)) := by
    have hA2 : A ^ (2 : ℝ) = A ^ (2 : ℕ) := by simpa using CFC.rpow_natCast A 2 hA.posSemidef.nonneg
    have hB2 : B ^ (2 : ℝ) = B ^ (2 : ℕ) := by simpa using CFC.rpow_natCast B 2 hB.posSemidef.nonneg
    rwa [hA2, hB2]
  exact ⟨hA, hB, hle, hnot, hnot_real⟩

/-- Sharp `2 × 2` failure of Loewner midpoint convexity at `p = 3`: the positive definite matrices
`A = [[1, -1], [-1, 30]]` and `B = [[5, 1], [1, 30]]` violate both
`((1 / 2) • (A + B)) ^ (3 : ℕ) ≤ (1 / 2) • (A ^ (3 : ℕ) + B ^ (3 : ℕ))` and
`((1 / 2) • (A + B)) ^ (3 : ℝ) ≤ (1 / 2) • (A ^ (3 : ℝ) + B ^ (3 : ℝ))`. -/
theorem not_midpoint_cube_le_fin_two :
    let A : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![1, -1], ![-1, 30]]
    let B : Matrix (Fin 2) (Fin 2) 𝕜 := Matrix.of ![![5, 1], ![1, 30]]
    A.PosDef ∧ B.PosDef ∧
      ¬ (((1 / 2 : ℝ) • (A + B)) ^ (3 : ℕ) ≤ (1 / 2 : ℝ) • (A ^ (3 : ℕ) + B ^ (3 : ℕ))) ∧
      ¬ (((1 / 2 : ℝ) • (A + B)) ^ (3 : ℝ) ≤ (1 / 2 : ℝ) • (A ^ (3 : ℝ) + B ^ (3 : ℝ))) := by
  intro A B
  have hA : A.PosDef := by
    convert posDef_fin_two_of_cholesky (𝕜 := 𝕜) 1 (-1) (Real.sqrt 29) zero_lt_one
      (by positivity) using 1
    ext i j; fin_cases i <;> fin_cases j
    · simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, Matrix.mul_apply, Fin.sum_univ_two]
    · simp [A, Matrix.mul_apply, Fin.sum_univ_two, ← RCLike.ofReal_mul]; norm_cast
  have hB : B.PosDef := by
    have hP : (diagonal ![((4 : ℕ) : 𝕜), ((28 : ℕ) : 𝕜)]).PosSemidef :=
      Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> exact Nat.cast_nonneg _
    have hsum : B = Matrix.of ![![(1 : 𝕜), 1], ![1, 2]] +
        diagonal ![((4 : ℕ) : 𝕜), ((28 : ℕ) : 𝕜)] := by
      ext i j; fin_cases i <;> fin_cases j
      · simp [B]; norm_num
      · simp [B]
      · simp [B]
      · simp [B]; norm_num
    exact hsum ▸ not_sq_le_sq_fin_two.1.add_posSemidef hP
  have hnot :
      ¬ (((1 / 2 : ℝ) • (A + B)) ^ (3 : ℕ) ≤ (1 / 2 : ℝ) • (A ^ (3 : ℕ) + B ^ (3 : ℕ))) := by
    intro h3
    have hv := (Matrix.le_iff.mp h3).re_dotProduct_nonneg ![(1 : 𝕜), -1]
    have hdiff : (1 / 2 : ℝ) • (A ^ (3 : ℕ) + B ^ (3 : ℕ)) - ((1 / 2 : ℝ) • (A + B)) ^ (3 : ℕ) =
        Matrix.of ![![(72 : 𝕜), 72], ![72, 63]] := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [A, B, pow_three, RCLike.real_smul_eq_coe_smul (K := 𝕜)]; norm_cast; norm_num)
    have hval : star ![(1 : 𝕜), -1] ⬝ᵥ
        ((((1 / 2 : ℝ) • (A ^ (3 : ℕ) + B ^ (3 : ℕ)) - ((1 / 2 : ℝ) • (A + B)) ^ (3 : ℕ))) *ᵥ
          ![(1 : 𝕜), -1]) = (-9 : 𝕜) := by
      rw [hdiff]; simp [dotProduct, mulVec, Fin.sum_univ_two]; norm_num
    rw [hval] at hv; norm_num at hv
  have hnot_real :
      ¬ (((1 / 2 : ℝ) • (A + B)) ^ (3 : ℝ) ≤ (1 / 2 : ℝ) • (A ^ (3 : ℝ) + B ^ (3 : ℝ))) := by
    have hM := ((hA.add hB).smul (by positivity : (0 : ℝ) < 1 / 2)).posSemidef
    have hA3 : A ^ (3 : ℝ) = A ^ (3 : ℕ) := by simpa using CFC.rpow_natCast A 3 hA.posSemidef.nonneg
    have hB3 : B ^ (3 : ℝ) = B ^ (3 : ℕ) := by simpa using CFC.rpow_natCast B 3 hB.posSemidef.nonneg
    have hM3 : ((1 / 2 : ℝ) • (A + B)) ^ (3 : ℝ) = ((1 / 2 : ℝ) • (A + B)) ^ (3 : ℕ) := by
      simpa using CFC.rpow_natCast _ 3 hM.nonneg
    rwa [hA3, hB3, hM3]
  exact ⟨hA, hB, hnot, hnot_real⟩

end CounterexamplesFinTwo

end Matrix

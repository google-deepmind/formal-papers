module

public import PaperLib.Analysis.PDE.PeriodicGrating.GratingTopTrace
public import PaperLib.Analysis.PlanarElasticScattering.AnalyticRegularity.Helmholtz

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Global Quasi-Periodic Gluing and Interior Real-Analyticity for Grating Solutions

Given an interior solution component `w ∈ ComplexW12(Ω_h)` and an exterior top-boundary trace
`γ ∈ H^{1/2}(ℝ / Λℤ)` solving the coupled variational problem `gratingCellFullForm w γ v = 0`
together with the `y = h` trace Green identity, this module extends `w` `α`-quasi-periodically to
the strip `{f(x) < y < h}`, glues it across `y = h` with `rayleighExpansion Λ α κ h γ`, verifies
the weak Helmholtz equation on `gratingUpperStrip f = {(x, y) : f(x) < y}`, and extracts the
canonical real-analytic `α`-quasi-periodic representative via Petrowsky regularity.

- `PeriodicGrating.exists_analytic_glued_of_traceIBP`: general gluing theorem for `(w, γ)`.
- `PeriodicGrating.exists_analytic_glued_of_gratingSesqForm_eq_zero`: homogeneous `H^1_{qp}`
  solution corollary.
- `PeriodicGrating.exists_analytic_glued_sub_of_gratingCellFullForm_eq_zero`: scattered-field
  corollary obtained by subtracting a `C²` quasi-periodic field `u₀` defined near `{y ≤ h}`.

Foundational results proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## References

* Jue Wang, Yujie Wang, Lei Zhang, Enxi Zheng, *Near-field reconstruction of periodic structures
  with superimposed illumination*, arXiv:2404.07763 (2024) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicGrating

open Bornology Complex Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set
  TopologicalSpace
open scoped ContDiff Distributions ENNReal InnerProductSpace Topology

private abbrev E₂ := EuclideanSpace ℝ (Fin 2)

private lemma continuous_coord_gag (j : Fin 2) : Continuous (fun p : E₂ ↦ p j) :=
  PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) j

private lemma planarRealVecMk_eq_linComb_gag (x y : ℝ) :
    Elasticity.planarRealVecMk x y =
      x • Elasticity.planarBasis 0 + y • Elasticity.planarBasis 1 := by
  ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]

private lemma continuous_planarSlice_horiz_gag (y : ℝ) :
    Continuous (fun x : ℝ ↦ Elasticity.planarRealVecMk x y) := by
  have heq : (fun x : ℝ ↦ Elasticity.planarRealVecMk x y) =
      fun x : ℝ ↦ Elasticity.planarRealVecMk 0 y + x • Elasticity.planarBasis 0 := by
    ext x i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
  rw [heq]; fun_prop

private lemma continuous_planarRealVecMk_prod_gag :
    Continuous (fun p : ℝ × ℝ ↦ Elasticity.planarRealVecMk p.1 p.2) := by
  refine Continuous.comp (PiLp.continuousLinearEquiv 2 ℝ _).symm.continuous ?_
  exact continuous_pi fun i ↦ by fin_cases i <;> fun_prop

private lemma contDiff_planarPartial_gag {k : ℕ} {φ : E₂ → ℂ}
    (hφ : ContDiff ℝ (k + 1 : ℕ) φ) (j : Fin 2) :
    ContDiff ℝ (k : ℕ) (Elasticity.planarPartial j φ) := by
  rw [← contDiffOn_univ] at hφ ⊢
  intro p _
  have hfd := (hφ.contDiffAt (isOpen_univ.mem_nhds (mem_univ p))).fderiv_right
    (m := (k : ℕ∞ω)) (by norm_cast)
  exact ((ContinuousLinearMap.apply ℝ ℂ (Elasticity.planarBasis j)).contDiff.contDiffAt.comp p
    hfd).contDiffWithinAt

/-! ### 1. Global Quasi-Periodic Gluing and Strip Integrability -/

private def shiftToCell (Λ : ℝ) (p : E₂) : E₂ :=
  Elasticity.planarRealVecMk (p 0 - (Int.floor (p 0 / Λ) : ℝ) * Λ) (p 1)

private def quasiPeriodicLift (Λ α : ℝ) (w₀ : E₂ → ℂ) (p : E₂) : ℂ :=
  Complex.exp (Complex.I * ((α * ((Int.floor (p 0 / Λ) : ℝ) * Λ) : ℝ) : ℂ)) *
    w₀ (shiftToCell Λ p)

private def gluedField (Λ α κ h : ℝ) (w₀ : E₂ → ℂ) (γ : TauCeti.CircleSobolev (1 / 2) ℂ)
    (p : E₂) : ℂ :=
  if p 1 < h then quasiPeriodicLift Λ α w₀ p else rayleighExpansion Λ α κ h γ p

private lemma periodic_intCast {f : ℝ → ℝ} {Λ : ℝ} (hf_per : f.Periodic Λ) (k : ℤ) (x : ℝ) :
    f (x + (k : ℝ) * Λ) = f x := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, ← add_assoc, hf_per, ih]
  | pred k ih =>
      have hsub : x + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Λ = (x - Λ) + ((-(k : ℤ) : ℤ) : ℝ) * Λ := by
        push_cast; ring
      rw [hsub, ih (x - Λ)]
      simpa [sub_add_cancel] using (hf_per (x - Λ)).symm

private lemma rayleighExpansion_quasiPeriodic_int {Λ α κ h : ℝ} (hΛ : 0 < Λ)
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) (k : ℤ) (p : E₂) :
    rayleighExpansion Λ α κ h γ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
        rayleighExpansion Λ α κ h γ p := by
  induction k using Int.induction_on generalizing p with
  | zero => simp [Elasticity.planarRealVecMk_eta]
  | succ k ih =>
      let q : E₂ := Elasticity.planarRealVecMk (p 0 + ((k : ℤ) : ℝ) * Λ) (p 1)
      have hpt : Elasticity.planarRealVecMk (p 0 + (((k : ℤ) + 1 : ℤ) : ℝ) * Λ) (p 1) =
          Elasticity.planarRealVecMk (q 0 + Λ) (q 1) := by
        apply Elasticity.euclideanRealFinTwo_ext <;> simp [q]
        ring
      have hq := rayleighExpansion_quasiPeriodic hΛ.ne' γ q (α := α) (κ := κ) (h := h)
      have hih : rayleighExpansion Λ α κ h γ q =
          Complex.exp (Complex.I * ((α * (((k : ℤ) : ℝ) * Λ) : ℝ) : ℂ)) *
            rayleighExpansion Λ α κ h γ p := ih p
      rw [hpt, hq, hih, ← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
  | pred k ih =>
      let q : E₂ := Elasticity.planarRealVecMk (p 0 + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Λ) (p 1)
      have h1 := rayleighExpansion_quasiPeriodic hΛ.ne' γ q (α := α) (κ := κ) (h := h)
      have hq : Elasticity.planarRealVecMk (q 0 + Λ) (q 1) =
          Elasticity.planarRealVecMk (p 0 + ((-(k : ℤ) : ℤ) : ℝ) * Λ) (p 1) := by
        apply Elasticity.euclideanRealFinTwo_ext <;> simp [q]
        ring
      have hih : rayleighExpansion Λ α κ h γ
            (Elasticity.planarRealVecMk (p 0 + ((-(k : ℤ) : ℤ) : ℝ) * Λ) (p 1)) =
          Complex.exp (Complex.I * ((α * (((-(k : ℤ) : ℤ) : ℝ) * Λ) : ℝ) : ℂ)) *
            rayleighExpansion Λ α κ h γ p := ih p
      rw [hq, hih] at h1
      have hunit : Complex.exp (-Complex.I * ((α * Λ : ℝ) : ℂ)) *
          Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) = 1 := by
        rw [← Complex.exp_add]; simp
      have h2 := congrArg (Complex.exp (-Complex.I * ((α * Λ : ℝ) : ℂ)) * ·) h1
      simp only [← mul_assoc] at h2
      rw [hunit, one_mul, ← Complex.exp_add] at h2
      change rayleighExpansion Λ α κ h γ q = _
      rw [← h2]; congr 2; push_cast; ring

private lemma shiftToCell_add_int {Λ : ℝ} (hΛ : 0 < Λ) (k : ℤ) (p : E₂) :
    shiftToCell Λ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) =
      shiftToCell Λ p := by
  have hdiv : (p 0 + (k : ℝ) * Λ) / Λ = p 0 / Λ + (k : ℝ) := by field_simp [hΛ.ne']
  simp only [shiftToCell, Elasticity.planarRealVecMk_zero_apply,
    Elasticity.planarRealVecMk_one_apply, hdiv, Int.floor_add_intCast, Int.cast_add]
  congr 1; ring

private lemma shiftToCell_eq_self {Λ : ℝ} (hΛ : 0 < Λ) {p : E₂} (h0 : 0 < p 0) (h1 : p 0 < Λ) :
    shiftToCell Λ p = p := by
  have hfl : Int.floor (p 0 / Λ) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg h0.le hΛ.le, (div_lt_one hΛ).mpr h1⟩
  simp [shiftToCell, hfl, Elasticity.planarRealVecMk_eta]

private lemma gluedField_eq_on_gratingCell {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (α κ : ℝ)
    (w₀ : E₂ → ℂ) (γ : TauCeti.CircleSobolev (1 / 2) ℂ) {p : E₂}
    (hp : p ∈ gratingCell f Λ h) :
    gluedField Λ α κ h w₀ γ p = w₀ p := by
  have hpm := mem_gratingCell_iff.mp hp
  have hfl : Int.floor (p 0 / Λ) = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hpm.1.le hΛ.le, (div_lt_one hΛ).mpr hpm.2.1⟩
  simp [gluedField, hpm.2.2.2, quasiPeriodicLift, hfl, shiftToCell_eq_self hΛ hpm.1 hpm.2.1]

private lemma gluedField_quasiPeriodic_int {Λ α κ h : ℝ} (hΛ : 0 < Λ) (w₀ : E₂ → ℂ)
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) (k : ℤ) (p : E₂) :
    gluedField Λ α κ h w₀ γ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) =
      Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) * gluedField Λ α κ h w₀ γ p := by
  by_cases hp : p 1 < h
  · have hp1 : (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) 1 < h := by simpa using hp
    simp only [gluedField, hp, hp1, ite_true, quasiPeriodicLift]
    have hdiv : (p 0 + (k : ℝ) * Λ) / Λ = p 0 / Λ + (k : ℝ) := by field_simp [hΛ.ne']
    rw [Elasticity.planarRealVecMk_zero_apply, hdiv, Int.floor_add_intCast, Int.cast_add,
      shiftToCell_add_int hΛ k p, ← mul_assoc (Complex.exp _), ← Complex.exp_add]
    congr 2; push_cast; ring
  · have hp1 : ¬ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) 1 < h := by
      simpa using hp
    simp only [gluedField, hp, hp1, ite_false]
    exact rayleighExpansion_quasiPeriodic_int hΛ γ k p

private lemma measure_coord_eq_zero_gag (j : Fin 2) (c : ℝ) :
    volume {p : E₂ | p j = c} = 0 := by
  let ker : Submodule ℝ E₂ := LinearMap.ker (EuclideanSpace.proj (𝕜 := ℝ) j : E₂ →ₗ[ℝ] ℝ)
  have hne : ker ≠ ⊤ := fun h ↦ by
    have hmem : Elasticity.planarBasis j ∈ ker := h ▸ trivial
    have h0 : Elasticity.planarBasis j j = 0 := hmem
    simp [Elasticity.planarBasis_apply] at h0
  have hker0 : volume (ker : Set E₂) = 0 := Measure.addHaar_submodule volume ker hne
  let T : E₂ → E₂ := fun p ↦ p - c • Elasticity.planarBasis j
  have hpre : T ⁻¹' (ker : Set E₂) = {p : E₂ | p j = c} := by
    ext p
    simp only [Set.mem_preimage, SetLike.mem_coe, ker, LinearMap.mem_ker,
      ContinuousLinearMap.coe_coe, T, Set.mem_ofPred_eq]
    change (p - c • Elasticity.planarBasis j) j = 0 ↔ p j = c
    simp [Elasticity.planarBasis_apply, sub_eq_zero]
  have hmp : MeasurePreserving T volume volume := measurePreserving_sub_right volume _
  have hker_meas : MeasurableSet (ker : Set E₂) :=
    (isClosed_eq (continuous_coord_gag j) continuous_const).measurableSet
  rw [← hpre, hmp.measure_preimage hker_meas.nullMeasurableSet, hker0]

private def stripK {f : ℝ → ℝ} (Λ R : ℝ) (k : ℤ) : Set E₂ :=
  {p | (k : ℝ) * Λ < p 0 ∧ p 0 < ((k + 1 : ℤ) : ℝ) * Λ ∧ f (p 0) < p 1 ∧ p 1 < R}

private lemma isOpen_stripK {f : ℝ → ℝ} (hf : Continuous f) (Λ R : ℝ) (k : ℤ) :
    IsOpen (stripK (f := f) Λ R k) := by
  have h1 : IsOpen {p : E₂ | (k : ℝ) * Λ < p 0} :=
    isOpen_lt continuous_const (continuous_coord_gag 0)
  have h2 : IsOpen {p : E₂ | p 0 < ((k + 1 : ℤ) : ℝ) * Λ} :=
    isOpen_lt (continuous_coord_gag 0) continuous_const
  have h3 : IsOpen {p : E₂ | f (p 0) < p 1} :=
    isOpen_lt (hf.comp (continuous_coord_gag 0)) (continuous_coord_gag 1)
  have h4 : IsOpen {p : E₂ | p 1 < R} := isOpen_lt (continuous_coord_gag 1) continuous_const
  convert (h1.inter h2).inter (h3.inter h4) using 1
  ext p; simp [stripK, and_assoc]

private lemma disjoint_stripK {f : ℝ → ℝ} {Λ R : ℝ} (hΛ : 0 < Λ) :
    Pairwise (Disjoint on stripK (f := f) Λ R) := fun k₁ k₂ hne ↦ by
  change Disjoint (stripK (f := f) Λ R k₁) (stripK (f := f) Λ R k₂)
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ((k₁ + 1 : ℤ) : ℝ) * Λ ≤ (k₂ : ℝ) * Λ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k₁ + 1 ≤ k₂)) hΛ.le
    linarith [hp₁.2.1, hp₂.1]
  · have hle : ((k₂ + 1 : ℤ) : ℝ) * Λ ≤ (k₁ : ℝ) * Λ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k₂ + 1 ≤ k₁)) hΛ.le
    linarith [hp₂.2.1, hp₁.1]

private lemma stripK_image {f : ℝ → ℝ} {Λ : ℝ} (hf_per : f.Periodic Λ) (R : ℝ) (k : ℤ) :
    (fun p : E₂ ↦ p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0) '' stripK (f := f) Λ R 0 =
      stripK (f := f) Λ R k := by
  ext q
  simp only [Set.mem_image, stripK, Set.mem_ofPred_eq, Int.cast_zero, zero_mul, zero_add,
    Int.cast_one, one_mul]
  refine ⟨?_, ?_⟩
  · rintro ⟨p, hp, rfl⟩
    have h0 : (p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0) 0 = p 0 + (k : ℝ) * Λ := by
      simp [Elasticity.planarBasis_apply]
    have h1 : (p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0) 1 = p 1 := by
      simp [Elasticity.planarBasis_apply]
    rw [h0, h1, periodic_intCast hf_per k (p 0)]
    push_cast
    exact ⟨by linarith [hp.1], by linarith [hp.2.1], hp.2.2.1, hp.2.2.2⟩
  · intro hq
    refine ⟨q - ((k : ℝ) * Λ) • Elasticity.planarBasis 0, ?_, sub_add_cancel _ _⟩
    have h0 : (q - ((k : ℝ) * Λ) • Elasticity.planarBasis 0) 0 = q 0 - (k : ℝ) * Λ := by
      simp [Elasticity.planarBasis_apply]
    have h1 : (q - ((k : ℝ) * Λ) • Elasticity.planarBasis 0) 1 = q 1 := by
      simp [Elasticity.planarBasis_apply]
    have hper : f (q 0 - (k : ℝ) * Λ) = f (q 0) := by
      have := periodic_intCast hf_per k (q 0 - (k : ℝ) * Λ)
      simpa [sub_add_cancel] using this.symm
    rw [h0, h1, hper]; push_cast at hq
    exact ⟨by linarith [hq.1], by linarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩

private lemma coordEquiv_measurePreserving :
    let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    (∀ z : ℝ × ℝ, e.symm z = Elasticity.planarRealVecMk z.1 z.2) ∧
      MeasurePreserving e.symm (volume.prod volume) (volume : Measure E₂) := by
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  refine ⟨fun z ↦ by apply Elasticity.euclideanRealFinTwo_ext <;> rfl, ?_⟩
  have h1 : MeasurePreserving e (volume : Measure E₂) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact (volume_preserving_finTwoArrow ℝ).comp
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))
  exact h1.symm e

private def stripKTop (Λ h R : ℝ) : Set E₂ :=
  {p | 0 < p 0 ∧ p 0 < Λ ∧ h < p 1 ∧ p 1 < R}

private lemma isOpen_stripKTop (Λ h R : ℝ) : IsOpen (stripKTop Λ h R) := by
  have h1 : IsOpen {p : E₂ | 0 < p 0} := isOpen_lt continuous_const (continuous_coord_gag 0)
  have h2 : IsOpen {p : E₂ | p 0 < Λ} := isOpen_lt (continuous_coord_gag 0) continuous_const
  have h3 : IsOpen {p : E₂ | h < p 1} := isOpen_lt continuous_const (continuous_coord_gag 1)
  have h4 : IsOpen {p : E₂ | p 1 < R} := isOpen_lt (continuous_coord_gag 1) continuous_const
  convert (h1.inter h2).inter (h3.inter h4) using 1
  ext p; simp [stripKTop, and_assoc]

private lemma integrableOn_rayleighExpansion_box {Λ α κ h R : ℝ} (hΛ : 0 < Λ) (hR : h < R)
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) :
    IntegrableOn (rayleighExpansion Λ α κ h γ) (stripKTop Λ h R) volume := by
  let S := stripKTop Λ h R
  let B : Set (ℝ × ℝ) := Ioo 0 Λ ×ˢ Ioo h R
  let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
  obtain ⟨he_symm_apply, he_mp⟩ := coordEquiv_measurePreserving
  have he_symm' : ∀ z : ℝ × ℝ, e.symm z = Elasticity.planarRealVecMk z.1 z.2 := he_symm_apply
  have hpre : e.symm ⁻¹' S = B := by
    ext z
    simp only [S, stripKTop, B, Set.mem_preimage, Set.mem_ofPred_eq, mem_prod, mem_Ioo,
      he_symm', Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply,
      and_assoc]
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦ rayleighExpansion Λ α κ h γ (e.symm z)) B := by
    have hre := (rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ γ).continuousOn
    exact hre.comp (continuous_planarRealVecMk_prod_gag.congr
      (fun z ↦ (he_symm' z).symm)).continuousOn fun z hz ↦ by
        simpa only [Set.mem_preimage, Set.mem_ofPred_eq, he_symm',
          Elasticity.planarRealVecMk_one_apply] using hz.2.1
  have haesm : AEStronglyMeasurable (fun z : ℝ × ℝ ↦ rayleighExpansion Λ α κ h γ (e.symm z))
      ((volume.restrict (Ioo 0 Λ)).prod (volume.restrict (Ioo h R))) := by
    rw [Measure.prod_restrict]
    exact hcont.aestronglyMeasurable (measurableSet_Ioo.prod measurableSet_Ioo)
  have hlin : ∫⁻ z : ℝ × ℝ, ‖rayleighExpansion Λ α κ h γ (e.symm z)‖ₑ ^ (2 : ℝ)
      ∂((volume.restrict (Ioo 0 Λ)).prod (volume.restrict (Ioo h R))) ≤
      ENNReal.ofReal ((R - h) * (Λ * ‖γ‖ ^ 2)) := by
    rw [lintegral_prod_symm _ (haesm.eNorm.pow_const 2)]
    have hinner : ∀ y ∈ Ioo h R,
        ∫⁻ x in Ioo 0 Λ, ‖rayleighExpansion Λ α κ h γ (e.symm (x, y))‖ₑ ^ (2 : ℝ) ≤
          ENNReal.ofReal (Λ * ‖γ‖ ^ 2) := fun y hy ↦ by
      have hslice_cont : Continuous (fun x : ℝ ↦
          ‖rayleighExpansion Λ α κ h γ (Elasticity.planarRealVecMk x y)‖ ^ 2) :=
        (((rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h)
            hΛ γ).continuousOn.comp_continuous
          (continuous_planarSlice_horiz_gag y) fun _ ↦ by simp [hy.1]).norm).pow 2
      have hslice_int : IntegrableOn (fun x : ℝ ↦
          ‖rayleighExpansion Λ α κ h γ (Elasticity.planarRealVecMk x y)‖ ^ 2) (Ioo 0 Λ) volume :=
        hslice_cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      have hconv : ∫⁻ x in Ioo 0 Λ, ‖rayleighExpansion Λ α κ h γ (e.symm (x, y))‖ₑ ^ (2 : ℝ) =
          ENNReal.ofReal (∫ x in Ioo 0 Λ,
            ‖rayleighExpansion Λ α κ h γ (Elasticity.planarRealVecMk x y)‖ ^ 2) := by
        rw [ofReal_integral_eq_lintegral_ofReal hslice_int (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun x ↦ ?_
        rw [he_symm', ENNReal.rpow_two, ← ofReal_norm,
          ← ENNReal.ofReal_pow (norm_nonneg _)]
      rw [hconv, ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hΛ.le]
      exact ENNReal.ofReal_le_ofReal (rayleighExpansion_l2_slice_bound hΛ hy.1 γ)
    calc ∫⁻ y in Ioo h R, ∫⁻ x in Ioo 0 Λ,
            ‖rayleighExpansion Λ α κ h γ (e.symm (x, y))‖ₑ ^ (2 : ℝ)
        ≤ ∫⁻ _ in Ioo h R, ENNReal.ofReal (Λ * ‖γ‖ ^ 2) :=
          setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ hinner)
      _ = ENNReal.ofReal (Λ * ‖γ‖ ^ 2) * ENNReal.ofReal (R - h) := by
          rw [setLIntegral_const, Real.volume_Ioo]
      _ = ENNReal.ofReal ((R - h) * (Λ * ‖γ‖ ^ 2)) := by
          rw [mul_comm, ← ENNReal.ofReal_mul (sub_nonneg.mpr hR.le)]
  have hmemLp : MemLp (fun z : ℝ × ℝ ↦ rayleighExpansion Λ α κ h γ (e.symm z)) 2
      ((volume.restrict (Ioo 0 Λ)).prod (volume.restrict (Ioo h R))) :=
    (memLp_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by norm_num) haesm).mpr
      (by simpa only [ENNReal.toReal_ofNat] using hlin.trans_lt ENNReal.ofReal_lt_top)
  have hfin : IsFiniteMeasure ((volume.restrict (Ioo 0 Λ)).prod (volume.restrict (Ioo h R))) := by
    have _ : IsFiniteMeasure (volume.restrict (Ioo 0 Λ)) := ⟨by simp⟩
    have _ : IsFiniteMeasure (volume.restrict (Ioo h R)) := ⟨by simp⟩
    infer_instance
  have hint_prod : IntegrableOn (fun z : ℝ × ℝ ↦ rayleighExpansion Λ α κ h γ (e.symm z)) B
      (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]; exact hmemLp.integrable one_le_two
  rw [← he_mp.integrableOn_comp_preimage e.symm.measurableEmbedding, hpre]
  exact hint_prod

private lemma stripK_zero_eq_union {f : ℝ → ℝ} (Λ h R : ℝ) (hfh : ∀ x, f x < h) (hR : h < R) :
    stripK (f := f) Λ R 0 =
      gratingCell f Λ h ∪ ({p : E₂ | 0 < p 0 ∧ p 0 < Λ ∧ p 1 = h} ∪ stripKTop Λ h R) := by
  ext p
  simp only [stripK, stripKTop, mem_gratingCell_iff, Set.mem_union, Set.mem_ofPred_eq,
    Int.cast_zero, zero_mul, Int.cast_one, one_mul, zero_add]
  constructor
  · rintro ⟨hp0, hpΛ, hfp, hpR⟩
    rcases lt_trichotomy (p 1) h with hlt | heq | hgt
    · exact Or.inl ⟨hp0, hpΛ, hfp, hlt⟩
    · exact Or.inr (Or.inl ⟨hp0, hpΛ, heq⟩)
    · exact Or.inr (Or.inr ⟨hp0, hpΛ, hgt, hpR⟩)
  · rintro (⟨hp0, hpΛ, hfp, hlt⟩ | ⟨hp0, hpΛ, heq⟩ | ⟨hp0, hpΛ, hgt, hpR⟩)
    · exact ⟨hp0, hpΛ, hfp, hlt.trans hR⟩
    · exact ⟨hp0, hpΛ, heq ▸ hfh (p 0), heq ▸ hR⟩
    · exact ⟨hp0, hpΛ, (hfh (p 0)).trans hgt, hpR⟩

private lemma integrableOn_gluedField_strip0 {f : ℝ → ℝ} {Λ h R : ℝ} (hΛ : 0 < Λ)
    (hf : Continuous f) (hfh : ∀ x, f x < h) (hR : h < R) (α κ : ℝ)
    (w : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h))
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) :
    IntegrableOn (gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ)
      (stripK (f := f) Λ R 0) volume := by
  have hcell_int : IntegrableOn (gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ)
      (gratingCell f Λ h) volume := by
    have _ : IsFiniteMeasure (volume.restrict (gratingCellOpens hf Λ h : Set E₂)) :=
      ⟨by simpa only [coe_gratingCellOpens, Measure.restrict_apply_univ] using
        (isBounded_gratingCell hf Λ h).measure_lt_top (μ := volume)⟩
    have hw_int : IntegrableOn (MagneticSchrodinger.ComplexW12.toLp w) (gratingCell f Λ h)
        volume := by
      rw [IntegrableOn, ← coe_gratingCellOpens hf Λ h]
      exact (Lp.memLp (MagneticSchrodinger.ComplexW12.toLp w)).integrable one_le_two
    exact hw_int.congr_fun (fun p hp ↦ (gluedField_eq_on_gratingCell hΛ α κ _ γ hp).symm)
      (isOpen_gratingCell hf Λ h).measurableSet
  have hmid_zero : volume {p : E₂ | 0 < p 0 ∧ p 0 < Λ ∧ p 1 = h} = 0 :=
    measure_mono_null (fun _ hp ↦ hp.2.2) (measure_coord_eq_zero_gag 1 h)
  have hmid_int : IntegrableOn (gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ)
      {p : E₂ | 0 < p 0 ∧ p 0 < Λ ∧ p 1 = h} volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hmid_zero]; exact integrable_zero_measure
  have htop_int : IntegrableOn (gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ)
      (stripKTop Λ h R) volume := by
    refine (integrableOn_rayleighExpansion_box (α := α) (κ := κ) hΛ hR γ).congr_fun
      (fun p hp ↦ ?_) (isOpen_stripKTop Λ h R).measurableSet
    simp [gluedField, not_lt.mpr hp.2.2.1.le]
  rw [stripK_zero_eq_union Λ h R hfh hR]
  exact hcell_int.union (hmid_int.union htop_int)

private lemma integrableOn_gluedField_stripK {f : ℝ → ℝ} {Λ h R : ℝ} (hΛ : 0 < Λ)
    (hf : Continuous f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) (hR : h < R) (α κ : ℝ)
    (w : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h))
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) (k : ℤ) :
    IntegrableOn (gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ)
      (stripK (f := f) Λ R k) volume := by
  let a : E₂ := ((k : ℝ) * Λ) • Elasticity.planarBasis 0
  let T : E₂ → E₂ := fun p ↦ p + a
  have hmp : MeasurePreserving T volume volume := measurePreserving_add_right volume a
  have hemb : MeasurableEmbedding T := (Homeomorph.addRight a).toMeasurableEquiv.measurableEmbedding
  have him : T '' stripK (f := f) Λ R 0 = stripK (f := f) Λ R k := stripK_image hf_per R k
  have hpre : T ⁻¹' stripK (f := f) Λ R k = stripK (f := f) Λ R 0 := by
    rw [← him]; exact Set.preimage_image_eq _ (add_left_injective a)
  have h0 : IntegrableOn
      (fun p ↦ Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
        gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ p)
      (stripK (f := f) Λ R 0) volume :=
    (integrableOn_gluedField_strip0 hΛ hf hfh hR α κ w γ).const_mul
      (Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)))
  have hcomp : IntegrableOn
      (fun p ↦ gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ (T p))
      (T ⁻¹' stripK (f := f) Λ R k) volume := by
    rw [hpre]
    refine h0.congr_fun (fun p _ ↦ ?_) (isOpen_stripK hf Λ R 0).measurableSet
    have hT : T p = Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1) := by
      ext i; fin_cases i <;> simp [T, a, Elasticity.planarBasis_apply]
    rw [hT, gluedField_quasiPeriodic_int hΛ _ γ k p]
  exact (hmp.integrableOn_comp_preimage hemb).mp hcomp

private lemma locallyIntegrableOn_gluedField {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : Continuous f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) (α κ : ℝ)
    (w : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h))
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ) :
    LocallyIntegrableOn (gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ)
      (gratingUpperStrip f) volume := by
  intro x hx
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (|x 0| / Λ)
  let R : ℝ := max h (x 1) + 1
  have hR : h < R := by dsimp [R]; linarith [le_max_left h (x 1)]
  let B : Set E₂ := {p | -(K₀ : ℝ) * Λ < p 0 ∧ p 0 < (K₀ : ℝ) * Λ ∧ f (p 0) < p 1 ∧ p 1 < R}
  have hB_open : IsOpen B := by
    have h1 : IsOpen {p : E₂ | -(K₀ : ℝ) * Λ < p 0} :=
      isOpen_lt continuous_const (continuous_coord_gag 0)
    have h2 : IsOpen {p : E₂ | p 0 < (K₀ : ℝ) * Λ} :=
      isOpen_lt (continuous_coord_gag 0) continuous_const
    have h3 : IsOpen {p : E₂ | f (p 0) < p 1} :=
      isOpen_lt (hf.comp (continuous_coord_gag 0)) (continuous_coord_gag 1)
    have h4 : IsOpen {p : E₂ | p 1 < R} := isOpen_lt (continuous_coord_gag 1) continuous_const
    convert (h1.inter h2).inter (h3.inter h4) using 1
    ext p; simp [B, and_assoc]
  have hxB : x ∈ B := by
    have hKx := abs_lt.mp ((div_lt_iff₀ hΛ).mp hK₀)
    exact ⟨by linarith [hKx.1], hKx.2, mem_gratingUpperStrip_iff.mp hx,
      by dsimp [R]; linarith [le_max_right h (x 1)]⟩
  let S₀ : Finset ℤ := Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)
  have hB_sub : B ⊆ (⋃ k ∈ S₀, stripK (f := f) Λ R k) ∪
      (⋃ k ∈ S₀, {p : E₂ | p 0 = (k : ℝ) * Λ}) := by
    intro p hp
    let k : ℤ := Int.floor (p 0 / Λ)
    have hk_le : (k : ℝ) ≤ p 0 / Λ := Int.floor_le (p 0 / Λ)
    have hk_lt : p 0 / Λ < (k : ℝ) + 1 := Int.lt_floor_add_one (p 0 / Λ)
    have hk_lo : -(K₀ : ℝ) < p 0 / Λ := (lt_div_iff₀ hΛ).mpr (by linarith [hp.1])
    have hk_hi : p 0 / Λ < (K₀ : ℝ) := (div_lt_iff₀ hΛ).mpr hp.2.1
    have hk_mem : k ∈ S₀ := by
      simp only [S₀, Finset.mem_Icc]
      refine ⟨?_, ?_⟩
      · have h1 : (-(K₀ : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
        have h2 : -(K₀ : ℤ) < k + 1 := by exact_mod_cast h1
        omega
      · exact_mod_cast (hk_le.trans hk_hi.le)
    by_cases hpeq : p 0 = (k : ℝ) * Λ
    · exact Or.inr (Set.mem_biUnion hk_mem hpeq)
    · have hlo : (k : ℝ) * Λ < p 0 :=
        lt_of_le_of_ne ((le_div_iff₀ hΛ).mp hk_le) (Ne.symm hpeq)
      have hhi : p 0 < ((k + 1 : ℤ) : ℝ) * Λ := by
        simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hΛ).mp hk_lt
      exact Or.inl (Set.mem_biUnion hk_mem ⟨hlo, hhi, hp.2.2.1, hp.2.2.2⟩)
  have hU_int : IntegrableOn (gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ)
      (⋃ k ∈ S₀, stripK (f := f) Λ R k) volume :=
    integrableOn_finset_iUnion.mpr fun k _ ↦
      integrableOn_gluedField_stripK hΛ hf hf_per hfh hR α κ w γ k
  have hZ0 : volume (⋃ k ∈ S₀, {p : E₂ | p 0 = (k : ℝ) * Λ}) = 0 :=
    (MeasureTheory.measure_biUnion_null_iff S₀.countable_toSet).mpr fun k _ ↦
      measure_coord_eq_zero_gag 0 ((k : ℝ) * Λ)
  have hZ_int : IntegrableOn (gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ)
      (⋃ k ∈ S₀, {p : E₂ | p 0 = (k : ℝ) * Λ}) volume := by
    rw [IntegrableOn, Measure.restrict_eq_zero.mpr hZ0]; exact integrable_zero_measure
  exact ⟨B, mem_nhdsWithin_of_mem_nhds (hB_open.mem_nhds hxB),
    (hU_int.union hZ_int).mono_set hB_sub⟩

private lemma isBounded_stripK {f : ℝ → ℝ} (hf : Continuous f) (Λ R : ℝ) (k : ℤ) :
    IsBounded (stripK (f := f) Λ R k) := by
  by_cases hne : (stripK (f := f) Λ R k).Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hne]; exact isBounded_empty
  obtain ⟨p₀, hp₀⟩ := hne
  have hle_x : (k : ℝ) * Λ ≤ ((k + 1 : ℤ) : ℝ) * Λ := (hp₀.1.trans hp₀.2.1).le
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc ((k : ℝ) * Λ) (((k + 1 : ℤ) : ℝ) * Λ)) hf.continuousOn
  set B : ℝ := |(k : ℝ) * Λ| + |((k + 1 : ℤ) : ℝ) * Λ| + |R| + max M 0 + 1
  have hB : 0 ≤ B := by positivity
  refine isBounded_iff_forall_norm_le.mpr ⟨B, fun p hp ↦ ?_⟩
  have hfp : |f (p 0)| ≤ M := by
    simpa [Real.norm_eq_abs] using hM (p 0) ⟨hp.1.le, hp.2.1.le⟩
  have hp0_abs : |p 0| ≤ |(k : ℝ) * Λ| + |((k + 1 : ℤ) : ℝ) * Λ| := abs_le.mpr
    ⟨by linarith [hp.1, neg_abs_le ((k : ℝ) * Λ), abs_nonneg (((k + 1 : ℤ) : ℝ) * Λ)],
      by linarith [hp.2.1, le_abs_self (((k + 1 : ℤ) : ℝ) * Λ), abs_nonneg ((k : ℝ) * Λ)]⟩
  have hp1_abs : |p 1| ≤ max M 0 + |R| := abs_le.mpr
    ⟨by linarith [neg_le_of_abs_le hfp, hp.2.2.1, le_max_left M 0, abs_nonneg R],
      by linarith [hp.2.2.2, le_abs_self R, le_max_right M 0]⟩
  rw [← Elasticity.planarRealVecMk_eta p]
  refine (sq_le_sq₀ (norm_nonneg _) hB).mp ?_
  rw [Elasticity.norm_sq_planarRealVecMk, ← sq_abs (p 0), ← sq_abs (p 1)]
  nlinarith [abs_nonneg (p 0), abs_nonneg (p 1), abs_nonneg ((k : ℝ) * Λ),
    abs_nonneg (((k + 1 : ℤ) : ℝ) * Λ), abs_nonneg R, le_max_right M 0]

/-! ### 2. Quasi-Periodic Poisson Summation -/

private def poissonSum (Λ α : ℝ) (φ : E₂ → ℝ) (p : E₂) : ℂ :=
  ∑' k : ℤ, Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
    ((φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) : ℝ) : ℂ)

private lemma exists_poissonSum_cutoff {Ω : Opens E₂} (φ : 𝓓(Ω, ℝ)) {Λ : ℝ} (hΛ : 0 < Λ)
    (A : ℝ) :
    ∃ K : ℕ, ∀ (p : E₂), |p 0| ≤ A → ∀ (k : ℤ), (K : ℤ) < |k| →
      φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) = 0 := by
  have hcpt : IsCompact (tsupport (φ : E₂ → ℝ)) := φ.hasCompactSupport
  obtain ⟨M, hM⟩ := hcpt.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨K, hK⟩ := exists_nat_gt ((max A 0 + max M 0 + 1) / Λ)
  refine ⟨K, fun p hp k hk ↦ ?_⟩
  by_contra hnz
  have hmem : Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1) ∈ tsupport (φ : E₂ → ℝ) :=
    subset_tsupport _ hnz
  have hbd : ‖Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)‖ ≤ M := hM _ hmem
  have hcoord : |p 0 + (k : ℝ) * Λ| ≤ M := by
    have hle := PiLp.norm_apply_le (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) 0
    simpa [Real.norm_eq_abs] using hle.trans hbd
  have hkl : (K : ℝ) + 1 ≤ |(k : ℝ)| := by exact_mod_cast (hk : (K + 1 : ℤ) ≤ |k|)
  have hmul : (K : ℝ) * Λ ≤ |(k : ℝ)| * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ.le
  have h1 : (K : ℝ) * Λ > max A 0 + max M 0 + 1 := (div_lt_iff₀ hΛ).mp hK
  have h2 : |(k : ℝ) * Λ| ≤ |p 0 + (k : ℝ) * Λ| + |p 0| := by
    have hsub : (k : ℝ) * Λ = (p 0 + (k : ℝ) * Λ) + (-p 0) := by ring
    simpa only [← hsub, abs_neg] using abs_add_le (p 0 + (k : ℝ) * Λ) (-p 0)
  rw [abs_mul, abs_of_pos hΛ] at h2
  linarith [le_max_left A 0, le_max_left M 0]

private lemma poissonSum_eq_finset_sum_of_cutoff {Ω : Opens E₂} (φ : 𝓓(Ω, ℝ)) {Λ : ℝ}
    (α A : ℝ) {K : ℕ}
    (hcut : ∀ p : E₂, |p 0| ≤ A → ∀ k : ℤ, (K : ℤ) < |k| →
      φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) = 0)
    {p : E₂} (hp : |p 0| ≤ A) :
    poissonSum Λ α φ p =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
          ((φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) : ℝ) : ℂ) := by
  refine tsum_eq_sum fun k hk ↦ ?_
  simp only [Finset.mem_Icc, not_and, not_le] at hk
  have hk_abs : (K : ℤ) < |k| := by
    by_cases hk0 : -(K : ℤ) ≤ k
    · exact lt_of_lt_of_le (hk hk0) (le_abs_self k)
    · push Not at hk0; exact lt_of_lt_of_le (by omega) (neg_le_abs k)
  simp [hcut p hp k hk_abs]

private lemma isGratingSmoothCore_poissonSum {f : ℝ → ℝ} (hf : Continuous f) {Λ : ℝ}
    (hf_per : f.Periodic Λ) (hΛ : 0 < Λ) (α : ℝ) (φ : 𝓓(gratingUpperStripOpens hf, ℝ)) :
    IsGratingSmoothCore f Λ α (poissonSum Λ α φ) := by
  rw [isGratingSmoothCore_iff]
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (poissonSum Λ α φ) := by
    rw [contDiff_iff_contDiffAt]
    intro p
    obtain ⟨K, hcut⟩ := exists_poissonSum_cutoff φ hΛ (|p 0| + 1)
    let U : Set E₂ := {q | |q 0| < |p 0| + 1}
    have hU : IsOpen U := isOpen_lt (continuous_coord_gag 0).abs continuous_const
    have hpU : p ∈ U := by change |p 0| < |p 0| + 1; linarith
    have hev : poissonSum Λ α φ =ᶠ[𝓝 p] fun q ↦
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
            ((φ (Elasticity.planarRealVecMk (q 0 + (k : ℝ) * Λ) (q 1)) : ℝ) : ℂ) :=
      Filter.eventually_of_mem (hU.mem_nhds hpU) fun q hq ↦
        poissonSum_eq_finset_sum_of_cutoff φ α (|p 0| + 1) hcut (le_of_lt hq)
    have hfin_cd : ContDiff ℝ (⊤ : ℕ∞) (fun q : E₂ ↦
        ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
            ((φ (Elasticity.planarRealVecMk (q 0 + (k : ℝ) * Λ) (q 1)) : ℝ) : ℂ)) := by
      refine ContDiff.sum fun k _ ↦ ContDiff.mul contDiff_const ?_
      have haff : ContDiff ℝ (⊤ : ℕ∞) (fun q : E₂ ↦
          Elasticity.planarRealVecMk (q 0 + (k : ℝ) * Λ) (q 1)) := by
        have hlin : (fun q : E₂ ↦ Elasticity.planarRealVecMk (q 0 + (k : ℝ) * Λ) (q 1)) =
            fun q ↦ q + ((k : ℝ) * Λ) • Elasticity.planarBasis 0 := by
          ext q i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
        rw [hlin]; exact contDiff_id.add contDiff_const
      exact Complex.ofRealCLM.contDiff.comp (φ.contDiff.comp haff)
    exact (hfin_cd.contDiffAt).congr_of_eventuallyEq hev
  have hqp : ∀ p : E₂,
      poissonSum Λ α φ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * poissonSum Λ α φ p := by
    intro p
    dsimp only [poissonSum]
    simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply]
    have hsh : (fun k : ℤ ↦
        Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
          ((φ (Elasticity.planarRealVecMk (p 0 + Λ + (k : ℝ) * Λ) (p 1)) : ℝ) : ℂ)) =
        fun k : ℤ ↦ Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
          (Complex.exp (-Complex.I * ((α * (((k + 1 : ℤ) : ℝ) * Λ) : ℝ) : ℂ)) *
            ((φ (Elasticity.planarRealVecMk (p 0 + ((k + 1 : ℤ) : ℝ) * Λ) (p 1)) : ℝ) : ℂ)) := by
      ext k
      have h1 : p 0 + Λ + (k : ℝ) * Λ = p 0 + ((k + 1 : ℤ) : ℝ) * Λ := by push_cast; ring
      have hexp : Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) =
          Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) *
            Complex.exp (-Complex.I * ((α * (((k + 1 : ℤ) : ℝ) * Λ) : ℝ) : ℂ)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [h1, hexp, mul_assoc]
    have hidx := (Equiv.addRight (1 : ℤ)).tsum_eq
      (fun k : ℤ ↦ Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
        ((φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) : ℝ) : ℂ))
    rw [hsh, tsum_mul_left]
    simpa [Equiv.coe_addRight] using
      congrArg (Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * ·) hidx
  have hcol : ∃ δ > 0, ∀ p : E₂, p 1 ≤ f (p 0) + δ → poissonSum Λ α φ p = 0 := by
    let S := tsupport (φ : E₂ → ℝ)
    by_cases hS : S.Nonempty
    · have hS_cpt : IsCompact S := φ.hasCompactSupport
      obtain ⟨p₀, hp₀, hp₀_min⟩ := hS_cpt.exists_isMinOn hS
        ((continuous_coord_gag 1).sub (hf.comp (continuous_coord_gag 0))).continuousOn
      have hmem0 : p₀ ∈ gratingUpperStrip f := by
        simpa only [coe_gratingUpperStripOpens] using φ.tsupport_subset hp₀
      have hpos : 0 < p₀ 1 - f (p₀ 0) :=
        sub_pos.mpr (mem_gratingUpperStrip_iff.mp hmem0)
      refine ⟨(p₀ 1 - f (p₀ 0)) / 2, by positivity, fun p hp ↦ ?_⟩
      dsimp only [poissonSum]
      have hzero : ∀ k : ℤ, φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) = 0 := by
        intro k
        refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
        have hle := hp₀_min hmem
        dsimp only [Set.mem_ofPred_eq, Pi.sub_apply, Function.comp_apply] at hle
        simp only [Elasticity.planarRealVecMk_zero_apply, Elasticity.planarRealVecMk_one_apply,
          periodic_intCast hf_per k (p 0)] at hle
        linarith
      simp [hzero]
    · refine ⟨1, zero_lt_one, fun p _ ↦ ?_⟩
      dsimp only [poissonSum]
      have hzero : ∀ k : ℤ, φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) = 0 :=
        fun k ↦ image_eq_zero_of_notMem_tsupport fun hmem ↦ hS ⟨_, hmem⟩
      simp [hzero]
  exact ⟨hsm, hqp, hcol⟩

private lemma exists_poissonSum_above {Ω : Opens E₂} (φ : 𝓓(Ω, ℝ)) (h : ℝ) :
    ∃ R > h,
      (∀ p ∈ tsupport (φ : E₂ → ℝ), p 1 < R) ∧
      (∀ (Λ α : ℝ) (p : E₂), R ≤ p 1 → poissonSum Λ α φ p = 0) := by
  let S := tsupport (φ : E₂ → ℝ)
  have hS_cpt : IsCompact S := φ.hasCompactSupport
  obtain ⟨M, hM⟩ := hS_cpt.exists_bound_of_continuousOn continuous_id.continuousOn
  refine ⟨max h (max M 0) + 1, by linarith [le_max_left h (max M 0)], fun p hp ↦ ?_,
    fun Λ α p hp ↦ ?_⟩
  · have hbd : |p 1| ≤ M := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p 1).trans (hM p hp)
    linarith [le_abs_self (p 1), le_max_left M 0, le_max_right h (max M 0)]
  · dsimp only [poissonSum]
    have hzero : ∀ k : ℤ, φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) = 0 := by
      intro k
      refine image_eq_zero_of_notMem_tsupport fun hmem ↦ ?_
      have hbd : |p 1| ≤ M := by
        simpa [Real.norm_eq_abs] using
          (PiLp.norm_apply_le (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) 1).trans
            (hM _ hmem)
      linarith [le_abs_self (p 1), le_max_left M 0, le_max_right h (max M 0)]
    simp [hzero]

private lemma poissonSum_helmholtz_finset {Ω : Opens E₂} (φ : 𝓓(Ω, ℝ)) {Λ : ℝ} (_hΛ : 0 < Λ)
    (α κ A : ℝ) {K : ℕ}
    (hcut : ∀ p : E₂, |p 0| ≤ A → ∀ k : ℤ, (K : ℤ) < |k| →
      φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) = 0)
    {p : E₂} (hp : |p 0| < A) :
    Elasticity.planarScalarLaplacian (poissonSum Λ α φ) p +
        ((κ ^ 2 : ℝ) : ℂ) * poissonSum Λ α φ p =
      ∑ k ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
        Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
          ((Δ (φ : E₂ → ℝ) (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) +
            κ ^ 2 * φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) : ℝ) : ℂ) := by
  let S := Finset.Icc (-(K : ℤ)) (K : ℤ)
  let U : Set E₂ := {q | |q 0| < A}
  have hU : IsOpen U := isOpen_lt (continuous_coord_gag 0).abs continuous_const
  let term : ℤ → E₂ → ℂ := fun k q ↦
    Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
      ((φ (Elasticity.planarRealVecMk (q 0 + (k : ℝ) * Λ) (q 1)) : ℝ) : ℂ)
  have hev : poissonSum Λ α φ =ᶠ[𝓝 p] fun q ↦ ∑ k ∈ S, term k q :=
    Filter.eventually_of_mem (hU.mem_nhds hp) fun q hq ↦
      poissonSum_eq_finset_sum_of_cutoff φ α A hcut (le_of_lt hq)
  have hterm_cd : ∀ k : ℤ, ContDiff ℝ 3 (term k) := fun k ↦ by
    refine ContDiff.mul contDiff_const ?_
    have hlin : (fun q : E₂ ↦ Elasticity.planarRealVecMk (q 0 + (k : ℝ) * Λ) (q 1)) =
        fun q ↦ q + ((k : ℝ) * Λ) • Elasticity.planarBasis 0 := by
      ext q i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
    have haff : ContDiff ℝ 3
        (fun q : E₂ ↦ Elasticity.planarRealVecMk (q 0 + (k : ℝ) * Λ) (q 1)) := by
      rw [hlin]; exact contDiff_id.add contDiff_const
    exact Complex.ofRealCLM.contDiff.comp ((φ.contDiff.of_le (by simp)).comp haff)
  have hsum_cd : ContDiff ℝ 3 (fun q ↦ ∑ k ∈ S, term k q) := ContDiff.sum fun k _ ↦ hterm_cd k
  have hpoisson_cd : ContDiffAt ℝ 2 (poissonSum Λ α φ) p :=
    ((hsum_cd.of_le (by norm_num)).contDiffAt).congr_of_eventuallyEq hev
  rw [← Elasticity.laplacian_eq_planarScalarLaplacian hpoisson_cd,
    (InnerProductSpace.laplacian_congr_nhds hev).eq_of_nhds]
  have hsum_lap : Δ (fun q ↦ ∑ k ∈ S, term k q) p = ∑ k ∈ S, Δ (term k) p := by
    rw [Elasticity.laplacian_eq_planarScalarLaplacian (hsum_cd.of_le (by norm_num)).contDiffAt]
    simp_rw [Elasticity.laplacian_eq_planarScalarLaplacian
        ((hterm_cd _).of_le (by norm_num)).contDiffAt,
      Elasticity.planarScalarLaplacian_def]
    have hp0 : ∀ g : ℤ → E₂ → ℂ, (∀ k ∈ S, ContDiff ℝ 2 (g k)) → ∀ j : Fin 2,
        Elasticity.planarPartial j (fun q ↦ ∑ k ∈ S, g k q) p =
          ∑ k ∈ S, Elasticity.planarPartial j (g k) p := fun g hg j ↦ by
      rw [Elasticity.planarPartial_def]
      have hfd := HasFDerivAt.fun_sum (u := S) (A := g) fun k hk ↦
        ((hg k hk).differentiable (by norm_num) p).hasFDerivAt
      rw [hfd.fderiv, sum_apply]
      rfl
    have hpx (j : Fin 2) :
        Elasticity.planarPartial j (Elasticity.planarPartial j (fun q ↦ ∑ k ∈ S, term k q)) p =
          ∑ k ∈ S, Elasticity.planarPartial j (Elasticity.planarPartial j (term k)) p := by
      have hev_j : Elasticity.planarPartial j (fun q ↦ ∑ k ∈ S, term k q) =
          fun q ↦ ∑ k ∈ S, Elasticity.planarPartial j (term k) q := by
        ext q
        rw [Elasticity.planarPartial_def]
        have hfd := HasFDerivAt.fun_sum (u := S) (A := term) fun k _ ↦
          ((hterm_cd k).differentiable (by norm_num) q).hasFDerivAt
        rw [hfd.fderiv, sum_apply]
        rfl
      rw [hev_j]
      exact hp0 (fun k ↦ Elasticity.planarPartial j (term k))
        (fun k _ ↦ contDiff_planarPartial_gag (k := 2) (hterm_cd k) j) j
    rw [hpx 0, hpx 1, ← Finset.sum_add_distrib]
  rw [hsum_lap, hev.eq_of_nhds, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let τ : E₂ → E₂ := fun q ↦ q + ((k : ℝ) * Λ) • Elasticity.planarBasis 0
  have hτ_eq : ∀ q : E₂, Elasticity.planarRealVecMk (q 0 + (k : ℝ) * Λ) (q 1) = τ q := fun q ↦ by
    apply Elasticity.euclideanRealFinTwo_ext <;> simp [τ, Elasticity.planarBasis_apply]
  let c_k : ℂ := Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ))
  have hterm_eq : term k = fun q ↦ c_k * ((φ (τ q) : ℝ) : ℂ) := by
    ext q; dsimp only [term, c_k]; rw [hτ_eq q]
  have hcd_re : ContDiff ℝ 2 (fun q ↦ (φ (τ q) : ℝ)) :=
    (φ.contDiff.of_le (by simp)).comp (contDiff_id.add contDiff_const)
  have hcd_c : ContDiff ℝ 2 (fun q ↦ ((φ (τ q) : ℝ) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hcd_re
  have hτ_lap : Δ (fun q ↦ ((φ (τ q) : ℝ) : ℂ)) p = ((Δ (φ : E₂ → ℝ) (τ p) : ℝ) : ℂ) := by
    rw [Elasticity.laplacian_eq_planarScalarLaplacian hcd_c.contDiffAt,
      Elasticity.planarScalarLaplacian_ofReal_eq_laplacian hcd_re.contDiffAt]
    congr 1
    have hshift : (fun q ↦ φ (τ q)) = fun q ↦ φ (q + ((k : ℝ) * Λ) • Elasticity.planarBasis 0) :=
      rfl
    rw [hshift, TauCeti.laplacian_comp_add_right]
  have hmul_lap : Δ (fun q ↦ c_k * ((φ (τ q) : ℝ) : ℂ)) p =
      c_k * Δ (fun q ↦ ((φ (τ q) : ℝ) : ℂ)) p := by
    rw [Elasticity.laplacian_eq_planarScalarLaplacian ((contDiff_const.mul hcd_c).contDiffAt),
      Elasticity.laplacian_eq_planarScalarLaplacian hcd_c.contDiffAt,
      Elasticity.planarScalarLaplacian_def, Elasticity.planarScalarLaplacian_def]
    have hp_mul (j : Fin 2) :
        Elasticity.planarPartial j (fun q ↦ c_k * ((φ (τ q) : ℝ) : ℂ)) =
          fun q ↦ c_k * Elasticity.planarPartial j (fun r ↦ ((φ (τ r) : ℝ) : ℂ)) q := by
      ext q; exact Elasticity.planarPartial_const_mul j c_k _ q
    simp_rw [hp_mul, Elasticity.planarPartial_const_mul]
    ring
  rw [hterm_eq, hmul_lap, hτ_lap]
  simp_rw [← hτ_eq p]
  dsimp only [c_k]
  push_cast
  ring

/-! ### 3. Weak Helmholtz Verification and Analytic Representative -/

private lemma inner_planarVecMk_re_im_gag (vr vi ur ui : EuclideanSpace ℝ (Fin 2)) :
    (⟪Elasticity.planarVecMk ((vr 0 : ℂ) + Complex.I * (vi 0 : ℂ))
        ((vr 1 : ℂ) + Complex.I * (vi 1 : ℂ)),
      Elasticity.planarVecMk ((ur 0 : ℂ) + Complex.I * (ui 0 : ℂ))
        ((ur 1 : ℂ) + Complex.I * (ui 1 : ℂ))⟫_ℂ).re = ⟪vr, ur⟫_ℝ + ⟪vi, ui⟫_ℝ ∧
    (⟪Elasticity.planarVecMk ((vr 0 : ℂ) + Complex.I * (vi 0 : ℂ))
        ((vr 1 : ℂ) + Complex.I * (vi 1 : ℂ)),
      Elasticity.planarVecMk ((ur 0 : ℂ) + Complex.I * (ui 0 : ℂ))
        ((ur 1 : ℂ) + Complex.I * (ui 1 : ℂ))⟫_ℂ).im = ⟪vr, ui⟫_ℝ - ⟪vi, ur⟫_ℝ := by
  have hir (x y : EuclideanSpace ℝ (Fin 2)) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp only [RCLike.inner_apply, conj_trivial]; ring
  rw [Elasticity.inner_planarVecMk, hir, hir, hir, hir]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]
  exact ⟨by ring, by ring⟩

private lemma integrable_inner_weakPlanarGrad_gag {Ω : Opens (EuclideanSpace ℝ (Fin 2))}
    (v u : MagneticSchrodinger.ComplexW12 volume Ω) :
    Integrable (fun p ↦ ⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ) (volume.restrict Ω) := by
  have hre_im (p : E₂) :
      (⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ).re =
        ⟪MagneticSchrodinger.ComplexW12.reGrad v p,
          MagneticSchrodinger.ComplexW12.reGrad u p⟫_ℝ +
        ⟪MagneticSchrodinger.ComplexW12.imGrad v p,
          MagneticSchrodinger.ComplexW12.imGrad u p⟫_ℝ ∧
      (⟪weakPlanarGrad v p, weakPlanarGrad u p⟫_ℂ).im =
        ⟪MagneticSchrodinger.ComplexW12.reGrad v p,
          MagneticSchrodinger.ComplexW12.imGrad u p⟫_ℝ -
        ⟪MagneticSchrodinger.ComplexW12.imGrad v p,
          MagneticSchrodinger.ComplexW12.reGrad u p⟫_ℝ := by
    rw [weakPlanarGrad_def, weakPlanarGrad_def]
    exact inner_planarVecMk_re_im_gag _ _ _ _
  have h1 := (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.reGrad v)
    (MagneticSchrodinger.ComplexW12.reGrad u)).add
    (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.imGrad v)
      (MagneticSchrodinger.ComplexW12.imGrad u))
  have h2 := (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.reGrad v)
    (MagneticSchrodinger.ComplexW12.imGrad u)).sub
    (L2.integrable_inner (𝕜 := ℝ) (MagneticSchrodinger.ComplexW12.imGrad v)
      (MagneticSchrodinger.ComplexW12.reGrad u))
  refine ((Complex.ofRealCLM.integrable_comp h1).add
    ((Complex.ofRealCLM.integrable_comp h2).const_mul Complex.I)).congr
    (Eventually.of_forall fun p ↦ ?_)
  exact Complex.ext
    (by simp only [Pi.add_apply, Pi.sub_apply, Complex.ofRealCLM_apply,
      Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, (hre_im p).1]; ring)
    (by simp only [Pi.add_apply, Pi.sub_apply, Complex.ofRealCLM_apply,
      Complex.add_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, (hre_im p).2]; ring)

private lemma isWeakHelmholtzOn_gluedField {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ) (hf : Continuous f)
    (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) (α κ : ℝ)
    (w : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h))
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ)
    (h_full : ∀ v : QuasiPeriodicGratingH1 hf Λ h α, gratingCellFullForm hf hΛ h α κ w γ v = 0)
    (h_ibp : ∀ ψ : E₂ → ℂ, IsGratingSmoothCore f Λ α ψ →
      ∫ p in gratingCell f Λ h,
        (MagneticSchrodinger.ComplexW12.toLp w p * star (Elasticity.planarScalarLaplacian ψ p) +
          ⟪Elasticity.planarGrad ψ p, weakPlanarGrad w p⟫_ℂ) =
        (Λ : ℂ) * ∑' n : ℤ, γ.coeff n *
          star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n)) :
    Elasticity.IsWeakHelmholtzOn (κ ^ 2) (gratingUpperStripOpens hf)
      (gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ) := by
  let w₀ : E₂ → ℂ := MagneticSchrodinger.ComplexW12.toLp w
  let W : E₂ → ℂ := gluedField Λ α κ h w₀ γ
  have hloc : LocallyIntegrableOn W (gratingUpperStrip f) volume :=
    locallyIntegrableOn_gluedField hΛ hf hf_per hfh α κ w γ
  refine ⟨by simpa only [coe_gratingUpperStripOpens] using hloc, fun φ ↦ ?_⟩
  let ψ : E₂ → ℂ := poissonSum Λ α φ
  have hψ_core : IsGratingSmoothCore f Λ α ψ := isGratingSmoothCore_poissonSum hf hf_per hΛ α φ
  obtain ⟨R, hR, hsupp_y, hψ_above⟩ := exists_poissonSum_above φ h
  obtain ⟨K_cut, hcut⟩ := exists_poissonSum_cutoff φ hΛ Λ
  obtain ⟨M, hM⟩ := φ.hasCompactSupport.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨N, hN⟩ := exists_nat_gt (M / Λ)
  let K₀ : ℕ := max K_cut N
  let S₀ : Finset ℤ := Finset.Icc (-(K₀ : ℤ)) (K₀ : ℤ)
  have hcut' : ∀ p : E₂, |p 0| ≤ Λ → ∀ k : ℤ, (K₀ : ℤ) < |k| →
      φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) = 0 :=
    fun p hp k hk ↦ hcut p hp k ((Nat.cast_le.mpr (le_max_left K_cut N)).trans_lt hk)
  have hM_lt : ∀ p ∈ tsupport (φ : E₂ → ℝ), |p 0| < (K₀ : ℝ) * Λ := fun p hp ↦ by
    have hbd : |p 0| ≤ M := by
      simpa [Real.norm_eq_abs] using (PiLp.norm_apply_le p 0).trans (hM p hp)
    have hN_lt : M < (N : ℝ) * Λ := (div_lt_iff₀ hΛ).mp hN
    have hNK : (N : ℝ) * Λ ≤ (K₀ : ℝ) * Λ :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right K_cut N)) hΛ.le
    linarith
  let g : E₂ → ℂ := fun p ↦ ((Δ (φ : E₂ → ℝ) p + κ ^ 2 * φ p : ℝ) : ℂ)
  let G : E₂ → ℂ := fun p ↦ g p * W p
  have hg_cont : Continuous g := by
    refine Complex.continuous_ofReal.comp ?_
    exact ((φ.contDiff.laplacian (m := 0) (by simp)).continuous).add
      (continuous_const.mul φ.continuous)
  have hG_eq : ∀ p, (Δ (φ : E₂ → ℝ) p + κ ^ 2 * φ p) •
      gluedField Λ α κ h (MagneticSchrodinger.ComplexW12.toLp w) γ p = G p := fun p ↦ by
    rw [Complex.real_smul]
  simp_rw [hG_eq]
  have hG_zero_out : ∀ p, p ∉ tsupport (φ : E₂ → ℝ) → G p = 0 := fun p hp ↦ by
    have h1 : φ p = 0 := image_eq_zero_of_notMem_tsupport hp
    have h2 : Δ (φ : E₂ → ℝ) p = 0 :=
      image_eq_zero_of_notMem_tsupport fun hmem ↦ hp (TauCeti.tsupport_laplacian_subset _ hmem)
    simp [G, g, h1, h2]
  have hG_int_strip : ∀ k : ℤ, IntegrableOn G (stripK (f := f) Λ R k) volume := fun k ↦ by
    have hbdd : ∃ C, ∀ p ∈ closure (stripK (f := f) Λ R k), ‖g p‖ ≤ C :=
      (isBounded_stripK hf Λ R k).isCompact_closure.exists_bound_of_continuousOn
        hg_cont.continuousOn
    obtain ⟨C, hC⟩ := hbdd
    exact (integrableOn_gluedField_stripK hΛ hf hf_per hfh hR α κ w γ k).bdd_mul
      hg_cont.aestronglyMeasurable.restrict
      (ae_restrict_of_forall_mem (isOpen_stripK hf Λ R k).measurableSet fun p hp ↦
        hC p (subset_closure hp))
  let U_S : Set E₂ := ⋃ k ∈ S₀, stripK (f := f) Λ R k
  let Z : Set E₂ := ⋃ k ∈ S₀, {p : E₂ | p 0 = (k : ℝ) * Λ}
  have hZ0 : volume Z = 0 :=
    (MeasureTheory.measure_biUnion_null_iff S₀.countable_toSet).mpr fun k _ ↦
      measure_coord_eq_zero_gag 0 ((k : ℝ) * Λ)
  have hG_ae : G =ᵐ[volume] U_S.indicator G := by
    filter_upwards [compl_mem_ae_iff.mpr hZ0] with p hpZ
    by_cases hpU : p ∈ U_S
    · exact (indicator_of_mem hpU G).symm
    · rw [indicator_of_notMem hpU]
      refine hG_zero_out p fun hp_supp ↦ hpU ?_
      have hp_strip : p ∈ gratingUpperStrip f :=
        coe_gratingUpperStripOpens hf ▸ φ.tsupport_subset hp_supp
      have hp_y : p 1 < R := hsupp_y p hp_supp
      have hp_x : |p 0| < (K₀ : ℝ) * Λ := hM_lt p hp_supp
      let k : ℤ := Int.floor (p 0 / Λ)
      have hk_le : (k : ℝ) ≤ p 0 / Λ := Int.floor_le (p 0 / Λ)
      have hk_lt : p 0 / Λ < (k : ℝ) + 1 := Int.lt_floor_add_one (p 0 / Λ)
      have hk_lo : -(K₀ : ℝ) < p 0 / Λ := (lt_div_iff₀ hΛ).mpr (by linarith [(abs_lt.mp hp_x).1])
      have hk_hi : p 0 / Λ < (K₀ : ℝ) := (div_lt_iff₀ hΛ).mpr (abs_lt.mp hp_x).2
      have hk_mem : k ∈ S₀ := by
        simp only [S₀, Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · have h1 : (-(K₀ : ℤ) : ℝ) < ((k + 1 : ℤ) : ℝ) := by push_cast; linarith
          have h2 : -(K₀ : ℤ) < k + 1 := by exact_mod_cast h1
          omega
        · exact_mod_cast (hk_le.trans hk_hi.le)
      have hne : p 0 ≠ (k : ℝ) * Λ := fun heq ↦ hpZ (Set.mem_biUnion hk_mem heq)
      have hlo : (k : ℝ) * Λ < p 0 := lt_of_le_of_ne ((le_div_iff₀ hΛ).mp hk_le) (Ne.symm hne)
      have hhi : p 0 < ((k + 1 : ℤ) : ℝ) * Λ := by
        simpa [Int.cast_add, Int.cast_one] using (div_lt_iff₀ hΛ).mp hk_lt
      exact Set.mem_biUnion hk_mem ⟨hlo, hhi, mem_gratingUpperStrip_iff.mp hp_strip, hp_y⟩
  have hUS_meas : MeasurableSet U_S :=
    S₀.measurableSet_biUnion fun k _ ↦ (isOpen_stripK hf Λ R k).measurableSet
  have hsplit : ∫ p, G p = ∑ k ∈ S₀, ∫ p in stripK (f := f) Λ R k, G p := by
    rw [integral_congr_ae hG_ae, integral_indicator hUS_meas]
    exact MeasureTheory.integral_biUnion_finset S₀
      (fun k _ ↦ (isOpen_stripK hf Λ R k).measurableSet)
      (fun k₁ _ k₂ _ hne ↦ disjoint_stripK hΛ hne) (fun k _ ↦ hG_int_strip k)
  let H : E₂ → ℂ := fun p ↦
    W p * star (Elasticity.planarScalarLaplacian ψ p + ((κ ^ 2 : ℝ) : ℂ) * ψ p)
  have hshift_eq : ∀ k : ℤ,
      (∫ p in stripK (f := f) Λ R k, G p) =
        ∫ p in stripK (f := f) Λ R 0, G (p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0) := by
    intro k
    let a : E₂ := ((k : ℝ) * Λ) • Elasticity.planarBasis 0
    have hmp : MeasurePreserving (fun p ↦ p + a) volume volume :=
      measurePreserving_add_right volume a
    have hemb : MeasurableEmbedding (fun p ↦ p + a) :=
      (Homeomorph.addRight a).toMeasurableEquiv.measurableEmbedding
    rw [← stripK_image hf_per R k]
    exact hmp.setIntegral_image_emb hemb G (stripK (f := f) Λ R 0)
  have hshift_int : ∀ k : ℤ,
      IntegrableOn (fun p ↦ G (p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0))
        (stripK (f := f) Λ R 0) volume := fun k ↦ by
    let a : E₂ := ((k : ℝ) * Λ) • Elasticity.planarBasis 0
    have hmp : MeasurePreserving (fun p ↦ p + a) volume volume :=
      measurePreserving_add_right volume a
    have hemb : MeasurableEmbedding (fun p ↦ p + a) :=
      (Homeomorph.addRight a).toMeasurableEquiv.measurableEmbedding
    have hpre : (fun p ↦ p + a) ⁻¹' stripK (f := f) Λ R k = stripK (f := f) Λ R 0 := by
      rw [← stripK_image hf_per R k, Set.preimage_image_eq _ (add_left_injective a)]
    exact show IntegrableOn (fun p ↦ G (p + a)) (stripK (f := f) Λ R 0) volume by
      simpa only [hpre, Function.comp_def] using
        (hmp.integrableOn_comp_preimage hemb).mpr (hG_int_strip k)
  have hcollapse : ∀ p ∈ stripK (f := f) Λ R 0,
      (∑ k ∈ S₀, G (p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0)) = H p := by
    intro p hp
    have hp0 : 0 < p 0 := by simpa using hp.1
    have hpΛ : p 0 < Λ := by simpa using hp.2.1
    have hp_abs : |p 0| < Λ := abs_lt.mpr ⟨by linarith, hpΛ⟩
    have hhelm := congrArg star (poissonSum_helmholtz_finset φ hΛ α κ Λ hcut' hp_abs)
    simp only [star_sum, star_mul'] at hhelm
    dsimp only [H]
    rw [hhelm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hT : p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0 =
        Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1) := by
      ext i; fin_cases i <;> simp [Elasticity.planarBasis_apply]
    have hst_exp : star (Complex.exp (-Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ))) =
        Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp
    have hst_real : star (g (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1))) =
        g (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) := by
      dsimp only [g]; rw [Complex.star_def, Complex.conj_ofReal]
    dsimp only [G, W]
    rw [hT, gluedField_quasiPeriodic_int hΛ w₀ γ k p, hst_exp]
    change g (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) *
        (Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) * W p) =
      W p * (Complex.exp (Complex.I * ((α * ((k : ℝ) * Λ) : ℝ) : ℂ)) *
        star (((Δ (φ : E₂ → ℝ) (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) +
          κ ^ 2 * φ (Elasticity.planarRealVecMk (p 0 + (k : ℝ) * Λ) (p 1)) : ℝ) : ℂ)))
    rw [hst_real]; ring
  have hsum_int_aux : ∀ s : Finset ℤ,
      IntegrableOn (fun p ↦ ∑ k ∈ s, G (p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0))
        (stripK (f := f) Λ R 0) volume := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
        refine ((hshift_int k).add ih).congr_fun ?_ (isOpen_stripK hf Λ R 0).measurableSet
        intro p _; simp only [Finset.sum_insert hk, Pi.add_apply]
  have hsum_int : IntegrableOn H (stripK (f := f) Λ R 0) volume :=
    (hsum_int_aux S₀).congr_fun hcollapse (isOpen_stripK hf Λ R 0).measurableSet
  have hint_sum_eq : ∀ s : Finset ℤ,
      (∫ p in stripK (f := f) Λ R 0,
        ∑ k ∈ s, G (p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0)) =
        ∑ k ∈ s, ∫ p in stripK (f := f) Λ R 0,
          G (p + ((k : ℝ) * Λ) • Elasticity.planarBasis 0) := fun s ↦ by
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | insert k s hk ih =>
        simp_rw [Finset.sum_insert hk]
        rw [integral_add (hshift_int k) (hsum_int_aux s), ih]
  have hint_strip0 : ∫ p, G p = ∫ p in stripK (f := f) Λ R 0, H p := by
    rw [hsplit]
    simp_rw [hshift_eq]
    rw [← hint_sum_eq S₀]
    exact setIntegral_congr_fun (isOpen_stripK hf Λ R 0).measurableSet hcollapse
  let M_h : Set E₂ := {p : E₂ | 0 < p 0 ∧ p 0 < Λ ∧ p 1 = h}
  have hMh_zero : volume M_h = 0 :=
    measure_mono_null (fun _ hp ↦ hp.2.2) (measure_coord_eq_zero_gag 1 h)
  have hMh_meas : MeasurableSet M_h := by
    have h1 : MeasurableSet {p : E₂ | 0 < p 0} :=
      measurableSet_lt measurable_const (continuous_coord_gag 0).measurable
    have h2 : MeasurableSet {p : E₂ | p 0 < Λ} :=
      measurableSet_lt (continuous_coord_gag 0).measurable measurable_const
    have h3 : MeasurableSet {p : E₂ | p 1 = h} :=
      (isClosed_eq (continuous_coord_gag 1) continuous_const).measurableSet
    simpa only [M_h, Set.ofPred_and] using h1.inter (h2.inter h3)
  have hcell_sub : gratingCell f Λ h ⊆ stripK (f := f) Λ R 0 := fun p hp ↦
    (stripK_zero_eq_union Λ h R hfh hR).symm ▸ Or.inl hp
  have htop_sub : stripKTop Λ h R ⊆ stripK (f := f) Λ R 0 := fun p hp ↦
    (stripK_zero_eq_union Λ h R hfh hR).symm ▸ Or.inr (Or.inr hp)
  have hMh_sub : M_h ⊆ stripK (f := f) Λ R 0 := fun p hp ↦
    (stripK_zero_eq_union Λ h R hfh hR).symm ▸ Or.inr (Or.inl hp)
  have hsplit_y : ∫ p in stripK (f := f) Λ R 0, H p =
      (∫ p in gratingCell f Λ h, H p) + ∫ p in stripKTop Λ h R, H p := by
    rw [stripK_zero_eq_union Λ h R hfh hR]
    have hd1 : Disjoint (gratingCell f Λ h) (M_h ∪ stripKTop Λ h R) :=
      Set.disjoint_left.mpr fun p hp1 hp2 ↦ by
        have hp1' := mem_gratingCell_iff.mp hp1
        rcases hp2 with hpm | hpt
        · exact hp1'.2.2.2.ne hpm.2.2
        · exact (hp1'.2.2.2.trans hpt.2.2.1).false
    have hd2 : Disjoint M_h (stripKTop Λ h R) :=
      Set.disjoint_left.mpr fun p hpm hpt ↦ (hpm.2.2 ▸ hpt.2.2.1).false
    rw [setIntegral_union hd1 (hMh_meas.union (isOpen_stripKTop Λ h R).measurableSet)
        (hsum_int.mono_set hcell_sub) (hsum_int.mono_set (Set.union_subset hMh_sub htop_sub)),
      setIntegral_union hd2 (isOpen_stripKTop Λ h R).measurableSet
        (hsum_int.mono_set hMh_sub) (hsum_int.mono_set htop_sub),
      show ∫ p in M_h, H p = 0 by rw [Measure.restrict_eq_zero.mpr hMh_zero, integral_zero_measure],
      zero_add]
  have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ := (isGratingSmoothCore_iff.mp hψ_core).1
  have hψ_qp := (isGratingSmoothCore_iff.mp hψ_core).2.1
  have hψ2 : ContDiff ℝ 2 ψ := hψ_sm.of_le (by simp)
  let v := ofSmoothCoreGrating hf Λ h α hψ_core
  have hcell_eval : ∫ p in gratingCell f Λ h, H p =
      (Λ : ℂ) * ∑' n : ℤ, γ.coeff n *
        star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n) +
      gratingDtNForm (α := α) (κ := κ) hΛ γ (gratingTopTrace hf hΛ h α v) := by
    have hW_cell : ∀ p ∈ gratingCell f Λ h, W p = w₀ p :=
      fun p hp ↦ gluedField_eq_on_gratingCell hΛ α κ w₀ γ hp
    have hH_cell : ∫ p in gratingCell f Λ h, H p =
        ∫ p in gratingCell f Λ h,
          (w₀ p * star (Elasticity.planarScalarLaplacian ψ p) +
            ((κ ^ 2 : ℝ) : ℂ) * w₀ p * star (ψ p)) := by
      refine setIntegral_congr_fun (isOpen_gratingCell hf Λ h).measurableSet fun p hp ↦ ?_
      dsimp only [H]
      rw [hW_cell p hp, star_add, star_mul', Complex.star_def, Complex.conj_ofReal]
      ring
    have hw_int : IntegrableOn w₀ (gratingCell f Λ h) volume := by
      have _ : IsFiniteMeasure (volume.restrict (gratingCellOpens hf Λ h : Set E₂)) :=
        ⟨by simpa only [coe_gratingCellOpens, Measure.restrict_apply_univ] using
          (isBounded_gratingCell hf Λ h).measure_lt_top (μ := volume)⟩
      rw [IntegrableOn, ← coe_gratingCellOpens hf Λ h]
      exact (Lp.memLp (MagneticSchrodinger.ComplexW12.toLp w)).integrable one_le_two
    have hcpt_cell : IsCompact (closure (gratingCell f Λ h)) :=
      (isBounded_gratingCell hf Λ h).isCompact_closure
    have hΔψ_cont : Continuous (fun p ↦ star (Elasticity.planarScalarLaplacian ψ p)) := by
      have h0 := contDiff_planarPartial_gag (k := 0) (contDiff_planarPartial_gag (k := 1) hψ2 0) 0
      have h1 := contDiff_planarPartial_gag (k := 0) (contDiff_planarPartial_gag (k := 1) hψ2 1) 1
      have hΔ : Elasticity.planarScalarLaplacian ψ =
          fun p ↦ Elasticity.planarPartial 0 (Elasticity.planarPartial 0 ψ) p +
            Elasticity.planarPartial 1 (Elasticity.planarPartial 1 ψ) p :=
        funext fun p ↦ Elasticity.planarScalarLaplacian_def ψ p
      rw [hΔ]
      exact Complex.conjCLE.continuous.comp (h0.continuous.add h1.continuous)
    have hi_lap : IntegrableOn (fun p ↦ w₀ p * star (Elasticity.planarScalarLaplacian ψ p))
        (gratingCell f Λ h) volume := by
      obtain ⟨C, hC⟩ := hcpt_cell.exists_bound_of_continuousOn hΔψ_cont.continuousOn
      have hi_aux : IntegrableOn (fun p ↦ star (Elasticity.planarScalarLaplacian ψ p) * w₀ p)
          (gratingCell f Λ h) volume :=
        hw_int.bdd_mul hΔψ_cont.aestronglyMeasurable.restrict
          (ae_restrict_of_forall_mem (isOpen_gratingCell hf Λ h).measurableSet fun p hp ↦
            hC p (subset_closure hp))
      exact hi_aux.congr_fun (fun p _ ↦ mul_comm _ _) (isOpen_gratingCell hf Λ h).measurableSet
    have hi_val : IntegrableOn (fun p ↦ ((κ ^ 2 : ℝ) : ℂ) * w₀ p * star (ψ p))
        (gratingCell f Λ h) volume := by
      have hsc : Continuous (fun p ↦ ((κ ^ 2 : ℝ) : ℂ) * star (ψ p)) :=
        continuous_const.mul (Complex.conjCLE.continuous.comp hψ2.continuous)
      obtain ⟨C, hC⟩ := hcpt_cell.exists_bound_of_continuousOn hsc.continuousOn
      have hi_aux : IntegrableOn (fun p ↦ ((κ ^ 2 : ℝ) : ℂ) * star (ψ p) * w₀ p)
          (gratingCell f Λ h) volume :=
        hw_int.bdd_mul hsc.aestronglyMeasurable.restrict
          (ae_restrict_of_forall_mem (isOpen_gratingCell hf Λ h).measurableSet fun p hp ↦
            hC p (subset_closure hp))
      exact hi_aux.congr_fun (fun p _ ↦ by ring) (isOpen_gratingCell hf Λ h).measurableSet
    have hi_grad : IntegrableOn (fun p ↦ ⟪Elasticity.planarGrad ψ p, weakPlanarGrad w p⟫_ℂ)
        (gratingCell f Λ h) volume := by
      rw [IntegrableOn, ← coe_gratingCellOpens hf Λ h]
      refine (integrable_inner_weakPlanarGrad_gag v.val w).congr ?_
      filter_upwards [weakPlanarGrad_ofSmoothCoreGrating_ae hf Λ h α hψ_core] with p hp
      rw [hp]
    have h_ibp' := h_ibp ψ hψ_core
    rw [integral_add hi_lap hi_grad] at h_ibp'
    have h_full' := h_full v
    rw [gratingCellFullForm_apply] at h_full'
    have h_form_eq :
        ∫ p in gratingCell f Λ h,
          (⟪weakPlanarGrad v.val p, weakPlanarGrad w p⟫_ℂ -
            (κ : ℂ) ^ 2 * w₀ p * star (MagneticSchrodinger.ComplexW12.toLp v.val p)) =
        (∫ p in gratingCell f Λ h, ⟪Elasticity.planarGrad ψ p, weakPlanarGrad w p⟫_ℂ) -
          ∫ p in gratingCell f Λ h, ((κ ^ 2 : ℝ) : ℂ) * w₀ p * star (ψ p) := by
      rw [← integral_sub hi_grad hi_val, ← coe_gratingCellOpens hf Λ h]
      refine integral_congr_ae ?_
      filter_upwards [toLp_ofSmoothCoreGrating_ae hf Λ h α hψ_core,
        weakPlanarGrad_ofSmoothCoreGrating_ae hf Λ h α hψ_core] with p hpv hpg
      have hpv' : (MagneticSchrodinger.ComplexW12.toLp v.val : E₂ → ℂ) p = ψ p := by
        simpa only [gratingValL_apply] using hpv
      rw [hpv', hpg]; push_cast; rfl
    rw [h_form_eq] at h_full'
    rw [hH_cell, integral_add hi_lap hi_val]
    linear_combination h_ibp' - h_full'
  have htop_eval : ∫ p in stripKTop Λ h R, H p =
      -gratingDtNForm (α := α) (κ := κ) hΛ γ (gratingTopTrace hf hΛ h α v) -
        (Λ : ℂ) * ∑' n : ℤ, γ.coeff n *
          star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n) := by
    let e := (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow
    obtain ⟨he_symm_apply, he_mp⟩ := coordEquiv_measurePreserving
    let H_ray : E₂ → ℂ := fun p ↦
      rayleighExpansion Λ α κ h γ p *
        star (Elasticity.planarScalarLaplacian ψ p + ((κ ^ 2 : ℝ) : ℂ) * ψ p)
    have hpre : e.symm ⁻¹' stripKTop Λ h R = Ioo 0 Λ ×ˢ Ioo h R := by
      ext z; dsimp only [e]; rw [Set.mem_preimage, he_symm_apply]
      simp [stripKTop, mem_prod, mem_Ioo, and_assoc]
    have hH_top_eq : ∫ p in stripKTop Λ h R, H p = ∫ p in stripKTop Λ h R, H_ray p :=
      setIntegral_congr_fun (isOpen_stripKTop Λ h R).measurableSet fun p hp ↦ by
        dsimp only [H, H_ray, W, gluedField]
        simp only [not_lt.mpr hp.2.2.1.le, ite_false]
    have hH_ray_int : IntegrableOn H_ray (stripKTop Λ h R) volume :=
      (hsum_int.mono_set htop_sub).congr_fun (fun p hp ↦ by
        dsimp only [H, H_ray, W, gluedField]
        simp only [not_lt.mpr hp.2.2.1.le, ite_false])
        (isOpen_stripKTop Λ h R).measurableSet
    have hH_prod_int : IntegrableOn (fun z : ℝ × ℝ ↦ H_ray (e.symm z))
        (Ioo 0 Λ ×ˢ Ioo h R) (volume.prod volume) := by
      rw [← hpre]
      exact (he_mp.integrableOn_comp_preimage e.symm.measurableEmbedding).mpr hH_ray_int
    have hH_prod : ∫ p in stripKTop Λ h R, H_ray p =
        ∫ x in Ioo 0 Λ, ∫ y in Ioo h R, H_ray (Elasticity.planarRealVecMk x y) := by
      rw [← he_mp.setIntegral_preimage_emb e.symm.measurableEmbedding H_ray (stripKTop Λ h R), hpre,
        setIntegral_prod _ (by simpa only [Measure.prod_restrict] using hH_prod_int)]
      refine setIntegral_congr_fun measurableSet_Ioo fun x _ ↦
        setIntegral_congr_fun measurableSet_Ioo fun y _ ↦ ?_
      rw [he_symm_apply]
    have htr_eq : sliceFourierAt (y := h) hΛ hψ2 hψ_qp = gratingTopTrace hf hΛ h α v :=
      TauCeti.CircleSobolev.coeff_injective (funext fun n ↦ by
        rw [coeff_sliceFourierAt, coeff_gratingTopTrace_ofSmoothCoreGrating hf hΛ hfh α hψ_core n,
          sliceFourierCoeff_apply, smoothTopCoeff_apply])
    rw [hH_top_eq, hH_prod]
    simpa only [H_ray, htr_eq] using
      integral_rayleighExpansion_mul_laplacian_add_sq hΛ hR γ hψ2 hψ_qp (hψ_above Λ α)
  rw [hint_strip0, hsplit_y, hcell_eval, htop_eval]
  ring

/-- **Global quasi-periodic gluing and real-analytic representative**:
given `w ∈ ComplexW12(Ω_h)` and `γ ∈ H^{1/2}` satisfying `gratingCellFullForm w γ v = 0` and the
top-trace Green identity `h_ibp`, extending `w` `α`-quasi-periodically on `{f(x) < y < h}` and
gluing with `rayleighExpansion Λ α κ h γ` on `{h ≤ y}` yields a real-analytic
`α`-quasi-periodic Helmholtz solution `U` on `gratingUpperStrip f` matching `w` a.e. on `Ω_h` and
`rayleighExpansion Λ α κ h γ` everywhere on `{h < y}`. -/
theorem exists_analytic_glued_of_traceIBP {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : Continuous f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) (α κ : ℝ)
    (w : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h))
    (γ : TauCeti.CircleSobolev (1 / 2) ℂ)
    (h_full : ∀ v : QuasiPeriodicGratingH1 hf Λ h α,
      gratingCellFullForm hf hΛ h α κ w γ v = 0)
    (h_ibp : ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℂ, IsGratingSmoothCore f Λ α ψ →
      ∫ p in gratingCell f Λ h,
        (MagneticSchrodinger.ComplexW12.toLp w p *
            star (Elasticity.planarScalarLaplacian ψ p) +
          ⟪Elasticity.planarGrad ψ p, weakPlanarGrad w p⟫_ℂ) =
        (Λ : ℂ) * ∑' n : ℤ, γ.coeff n *
          star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n)) :
    ∃ U : EuclideanSpace ℝ (Fin 2) → ℂ,
      AnalyticOnNhd ℝ U (gratingUpperStrip f) ∧
      (∀ p ∈ gratingUpperStrip f,
        Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0) ∧
      (∀ p ∈ gratingUpperStrip f,
        U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
          Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p) ∧
      (∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
        U p = MagneticSchrodinger.ComplexW12.toLp w p) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), h < p 1 →
        U p = rayleighExpansion Λ α κ h γ p) := by
  let w₀ : E₂ → ℂ := MagneticSchrodinger.ComplexW12.toLp w
  let W : E₂ → ℂ := gluedField Λ α κ h w₀ γ
  have hW_helm : Elasticity.IsWeakHelmholtzOn (κ ^ 2) (gratingUpperStripOpens hf) W :=
    isWeakHelmholtzOn_gluedField hΛ hf hf_per hfh α κ w γ h_full h_ibp
  obtain ⟨U, hU_an₀, hWU_ae₀⟩ := hW_helm.exists_analyticOnNhd_ae_eq
  have hU_an : AnalyticOnNhd ℝ U (gratingUpperStrip f) := coe_gratingUpperStripOpens hf ▸ hU_an₀
  have hWU_ae : W =ᵐ[volume.restrict (gratingUpperStrip f)] U :=
    coe_gratingUpperStripOpens hf ▸ hWU_ae₀
  have hU_weak : Elasticity.IsWeakHelmholtzOn (κ ^ 2) (gratingUpperStripOpens hf) U :=
    hW_helm.congr_ae hWU_ae₀
  have hU_cd : ContDiffOn ℝ 2 U (gratingUpperStrip f) :=
    hU_an.contDiffOn_of_completeSpace
  refine ⟨U, hU_an, ?_, ?_, ?_, ?_⟩
  · have h_eq_rhs : Set.EqOn (Δ U) (fun p ↦ -((κ ^ 2 : ℝ) • U p))
        (gratingUpperStripOpens hf) := by
      have hU_cd' : ContDiffOn ℝ 2 U (gratingUpperStripOpens hf) :=
        (coe_gratingUpperStripOpens hf).symm ▸ hU_cd
      have hcont_rhs : ContinuousOn (fun p ↦ -((κ ^ 2 : ℝ) • U p)) (gratingUpperStripOpens hf) :=
        (coe_gratingUpperStripOpens hf).symm ▸ (hU_an.continuousOn.const_smul (κ ^ 2)).neg
      refine hU_cd'.eqOn_laplacian_of_forall_integral_laplacian_smul_eq (μ := volume) hcont_rhs
        fun φ ↦ ?_
      have h1 : Integrable (fun p : E₂ ↦ Δ (φ : E₂ → ℝ) p • U p) volume := by
        simpa only [TestFunction.laplacianCLM_apply] using TestFunction.integrable_smul
          (LineDeriv.laplacianCLM ℝ E₂ _ φ) hU_weak.locallyIntegrableOn
      have h2 : Integrable (fun p : E₂ ↦ (κ ^ 2 * (φ : E₂ → ℝ) p) • U p) volume :=
        ((TestFunction.integrable_smul φ hU_weak.locallyIntegrableOn).smul (κ ^ 2)).congr
          (ae_of_all _ fun _ ↦ by simp only [Pi.smul_apply, mul_smul])
      have hsum : (∫ p : E₂, Δ (φ : E₂ → ℝ) p • U p) +
          ∫ p : E₂, (κ ^ 2 * (φ : E₂ → ℝ) p) • U p = 0 := by
        rw [← integral_add h1 h2]; simpa only [add_smul] using hU_weak.integral_eq_zero φ
      have hneg : ∫ p : E₂, (φ : E₂ → ℝ) p • (-((κ ^ 2 : ℝ) • U p)) =
          -∫ p : E₂, (κ ^ 2 * (φ : E₂ → ℝ) p) • U p := by
        rw [← integral_neg]; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
        simp only [smul_neg, Complex.real_smul]; push_cast; ring
      rw [hneg]; exact eq_neg_of_add_eq_zero_left hsum
    intro p hp
    have hpt := add_eq_zero_iff_eq_neg.mpr (h_eq_rhs ((coe_gratingUpperStripOpens hf).symm ▸ hp))
    rw [← Elasticity.laplacian_eq_planarScalarLaplacian
      (hU_cd.contDiffAt ((isOpen_gratingUpperStrip hf).mem_nhds hp)), ← Complex.real_smul]
    exact hpt
  · let a : E₂ := Λ • Elasticity.planarBasis 0
    let T : E₂ → E₂ := fun p ↦ p + a
    have hT_apply : ∀ p : E₂, T p = Elasticity.planarRealVecMk (p 0 + Λ) (p 1) := fun p ↦ by
      ext i; fin_cases i <;> simp [T, a, Elasticity.planarBasis_apply]
    have hpre : T ⁻¹' gratingUpperStrip f = gratingUpperStrip f := by
      ext p; simp [hT_apply, mem_gratingUpperStrip_iff, hf_per (p 0)]
    have hmp : MeasurePreserving T (volume.restrict (gratingUpperStrip f))
        (volume.restrict (gratingUpperStrip f)) := by
      have h := (measurePreserving_add_right volume a).restrict_preimage
        (isOpen_gratingUpperStrip hf).measurableSet
      rwa [hpre] at h
    have hqp_ae : (fun p ↦ U (T p)) =ᵐ[volume.restrict (gratingUpperStrip f)]
        (fun p ↦ Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p) := by
      have h1 : (fun p ↦ W (T p)) =ᵐ[volume.restrict (gratingUpperStrip f)] (fun p ↦ U (T p)) :=
        hmp.quasiMeasurePreserving.ae hWU_ae
      filter_upwards [h1, hWU_ae] with p hp1 hp2
      dsimp only [W] at hp1 hp2
      have h1_qp := gluedField_quasiPeriodic_int (α := α) (κ := κ) (h := h) hΛ w₀ γ 1 p
      simp only [Int.cast_one, one_mul] at h1_qp
      rw [← hp1, hT_apply, h1_qp, hp2]
    have hT_cont : Continuous T := continuous_id.add continuous_const
    have hmaps : Set.MapsTo T (gratingUpperStrip f) (gratingUpperStrip f) :=
      fun p hp ↦ show p ∈ T ⁻¹' gratingUpperStrip f from hpre.symm ▸ hp
    have h_eq := Measure.eqOn_open_of_ae_eq hqp_ae (isOpen_gratingUpperStrip hf)
      (hU_an.continuousOn.comp hT_cont.continuousOn hmaps)
      (continuousOn_const.mul hU_an.continuousOn)
    intro p hp; simpa only [hT_apply p] using h_eq hp
  · have hcell_sub : gratingCell f Λ h ⊆ gratingUpperStrip f :=
      fun p hp ↦ mem_gratingUpperStrip_iff.mpr (mem_gratingCell_iff.mp hp).2.2.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset hcell_sub hWU_ae,
      ae_restrict_mem (isOpen_gratingCell hf Λ h).measurableSet] with p hpU hpcell
    rw [← hpU]; exact gluedField_eq_on_gratingCell hΛ α κ w₀ γ hpcell
  · let S_top : Set E₂ := {p : E₂ | h < p 1}
    have hStop_open : IsOpen S_top := isOpen_lt continuous_const (continuous_coord_gag 1)
    have hStop_sub : S_top ⊆ gratingUpperStrip f :=
      fun p hp ↦ mem_gratingUpperStrip_iff.mpr ((hfh (p 0)).trans hp)
    have hae_top : U =ᵐ[volume.restrict S_top] rayleighExpansion Λ α κ h γ := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset hStop_sub hWU_ae,
        ae_restrict_mem hStop_open.measurableSet] with p hpU hptop
      have hptop' : h < p 1 := hptop
      rw [← hpU]
      exact show gluedField Λ α κ h w₀ γ p = rayleighExpansion Λ α κ h γ p by
        simp [gluedField, not_lt.mpr hptop'.le]
    have heq_top := Measure.eqOn_open_of_ae_eq hae_top hStop_open
      (hU_an.continuousOn.mono hStop_sub)
      (rayleighExpansion_contDiffOn (α := α) (κ := κ) (h := h) hΛ γ).continuousOn
    exact fun p hp ↦ heq_top hp

/-- **Homogeneous analytic gluing corollary**: if `u : QuasiPeriodicGratingH1` satisfies
`gratingSesqForm u v = 0` for all `v`, then extending `u` `α`-quasi-periodically on
`{f(x) < y < h}` and gluing with `rayleighExpansion Λ α κ h (gratingTopTrace u)` on `{h ≤ y}`
yields a real-analytic `α`-quasi-periodic Helmholtz solution on `gratingUpperStrip f`. -/
theorem exists_analytic_glued_of_gratingSesqForm_eq_zero {f : ℝ → ℝ} {Λ h : ℝ} (hΛ : 0 < Λ)
    (hf : Continuous f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) (α κ : ℝ)
    (u : QuasiPeriodicGratingH1 hf Λ h α)
    (h_sesq : ∀ v : QuasiPeriodicGratingH1 hf Λ h α,
      gratingSesqForm hf hΛ h α κ u v = 0) :
    ∃ U : EuclideanSpace ℝ (Fin 2) → ℂ,
      AnalyticOnNhd ℝ U (gratingUpperStrip f) ∧
      (∀ p ∈ gratingUpperStrip f,
        Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0) ∧
      (∀ p ∈ gratingUpperStrip f,
        U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
          Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p) ∧
      (∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
        U p = MagneticSchrodinger.ComplexW12.toLp u.val p) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), h < p 1 →
        U p = rayleighExpansion Λ α κ h (gratingTopTrace hf hΛ h α u) p) :=
  exists_analytic_glued_of_traceIBP hΛ hf hf_per hfh α κ u.val (gratingTopTrace hf hΛ h α u)
    (fun v ↦ (gratingSesqForm_eq_gratingCellFullForm hf hΛ h α κ u v).symm.trans (h_sesq v))
    (fun _ hψ ↦ topTraceIBP_of_quasiPeriodicGratingH1 hf hΛ hfh α u hψ)

/-- **Scattered-field analytic gluing corollary**: given `u : QuasiPeriodicGratingH1` and a `C¹`
`α`-quasi-periodic field `u₀` near `{y ≤ h}` such that `(u - u₀, γ_h u - γ_h u₀)` solves
`gratingCellFullForm = 0`, subtracting `u₀` yields a real-analytic `α`-quasi-periodic Helmholtz
solution on `gratingUpperStrip f`. -/
theorem exists_analytic_glued_sub_of_gratingCellFullForm_eq_zero {f : ℝ → ℝ} {Λ h : ℝ}
    (hΛ : 0 < Λ) (hf : Continuous f) (hf_per : f.Periodic Λ) (hfh : ∀ x, f x < h) (α κ : ℝ)
    (u : QuasiPeriodicGratingH1 hf Λ h α)
    {U₀ : Set (EuclideanSpace ℝ (Fin 2))} (hU₀ : IsOpen U₀)
    (hhU₀ : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h → p ∈ U₀)
    {u₀ : EuclideanSpace ℝ (Fin 2) → ℂ} (hu₀ : ContDiffOn ℝ 1 u₀ U₀)
    (hu₀_qp : ∀ p : EuclideanSpace ℝ (Fin 2), p 1 ≤ h →
      u₀ (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
        Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * u₀ p)
    (h_sub : ∀ v : QuasiPeriodicGratingH1 hf Λ h α,
      gratingCellFullForm hf hΛ h α κ
        (u.val - ofContDiffQuasiPeriodicCell hf Λ h α hU₀ hhU₀ hu₀)
        (gratingTopTrace hf hΛ h α u -
          smoothTopTrace hΛ α h hU₀ (fun x ↦ hhU₀ _ (by simp)) hu₀
            (by intro x; simpa using hu₀_qp (Elasticity.planarRealVecMk x h) (by simp)))
        v = 0) :
    ∃ U : EuclideanSpace ℝ (Fin 2) → ℂ,
      AnalyticOnNhd ℝ U (gratingUpperStrip f) ∧
      (∀ p ∈ gratingUpperStrip f,
        Elasticity.planarScalarLaplacian U p + ((κ ^ 2 : ℝ) : ℂ) * U p = 0) ∧
      (∀ p ∈ gratingUpperStrip f,
        U (Elasticity.planarRealVecMk (p 0 + Λ) (p 1)) =
          Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * U p) ∧
      (∀ᵐ p ∂volume.restrict (gratingCell f Λ h),
        U p = MagneticSchrodinger.ComplexW12.toLp
          (u.val - ofContDiffQuasiPeriodicCell hf Λ h α hU₀ hhU₀ hu₀) p) ∧
      (∀ p : EuclideanSpace ℝ (Fin 2), h < p 1 →
        U p = rayleighExpansion Λ α κ h
          (gratingTopTrace hf hΛ h α u -
            smoothTopTrace hΛ α h hU₀ (fun x ↦ hhU₀ _ (by simp)) hu₀
              (by intro x; simpa using hu₀_qp (Elasticity.planarRealVecMk x h) (by simp))) p) := by
  let w₀ := ofContDiffQuasiPeriodicCell hf Λ h α hU₀ hhU₀ hu₀
  let γ₀ := smoothTopTrace hΛ α h hU₀ (fun x ↦ hhU₀ _ (by simp)) hu₀
    (by intro x; simpa using hu₀_qp (Elasticity.planarRealVecMk x h) (by simp))
  refine exists_analytic_glued_of_traceIBP hΛ hf hf_per hfh α κ (u.val - w₀)
    (gratingTopTrace hf hΛ h α u - γ₀) h_sub fun ψ hψ ↦ ?_
  have h1 := topTraceIBP_of_quasiPeriodicGratingH1 hf hΛ hfh α u hψ
  have h2 := topTraceIBP_of_contDiffQuasiPeriodicCell hf hΛ hfh α hU₀ hhU₀ hu₀ hu₀_qp hψ
  have hψ_sm : ContDiff ℝ (⊤ : ℕ∞) ψ := (isGratingSmoothCore_iff.mp hψ).1
  have hψ_qp := (isGratingSmoothCore_iff.mp hψ).2.1
  let ψ_y := smoothTopTrace hΛ α h isOpen_univ (fun _ ↦ mem_univ _)
    ((contDiff_planarPartial_gag (k := 1) (hψ_sm.of_le (by simp)) 1).of_le
      (by simp)).contDiffOn
    (fun x ↦ by
      let a : E₂ := Λ • Elasticity.planarBasis 0
      have hsh : (fun q : E₂ ↦ ψ (q + a)) =
          fun q ↦ Complex.exp (Complex.I * ((α * Λ : ℝ) : ℂ)) * ψ q := by
        ext q
        have hqa : q + a = Elasticity.planarRealVecMk (q 0 + Λ) (q 1) := by
          ext i; fin_cases i <;> simp [a, Elasticity.planarBasis_apply]
        rw [hqa, hψ_qp q]
      have h1d : fderiv ℝ (fun q : E₂ ↦ ψ (q + a)) (Elasticity.planarRealVecMk x h) =
          fderiv ℝ ψ (Elasticity.planarRealVecMk x h + a) := fderiv_comp_add_right a
      have h2d : Elasticity.planarPartial 1 (fun q ↦ ψ (q + a))
          (Elasticity.planarRealVecMk x h) =
          Elasticity.planarPartial 1 ψ (Elasticity.planarRealVecMk x h + a) := by
        rw [Elasticity.planarPartial_def, Elasticity.planarPartial_def, h1d]
      have hpa : Elasticity.planarRealVecMk x h + a =
          Elasticity.planarRealVecMk (x + Λ) h := by
        ext i; fin_cases i <;> simp [a, Elasticity.planarBasis_apply]
      rw [← hpa, ← h2d, hsh, Elasticity.planarPartial_const_mul])
  have hs_l2 : ∀ a : TauCeti.CircleSobolev (1 / 2) ℂ,
      Summable (fun n : ℤ ↦ ‖a.coeff n‖ ^ 2) := fun a ↦ by
    have hmem := (TauCeti.CircleSobolev.memℓp_weight_smul_iff (s := 1 / 2) a.coeff).mp
      a.memℓp_weight_smul_coeff
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ ?_) hmem
    have hw1 : 1 ≤ TauCeti.CircleSobolev.weight (1 / 2) n := by
      rw [TauCeti.CircleSobolev.weight_def]
      exact Real.one_le_rpow (le_add_of_nonneg_right (abs_nonneg _)) (by norm_num)
    nlinarith [norm_nonneg (a.coeff n),
      mul_le_mul_of_nonneg_right hw1 (norm_nonneg (a.coeff n))]
  have hs_pair : ∀ a : TauCeti.CircleSobolev (1 / 2) ℂ,
      Summable (fun n : ℤ ↦ a.coeff n *
        star (sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n)) := fun a ↦ by
    refine Summable.of_norm_bounded (((hs_l2 a).add (hs_l2 ψ_y)).div_const 2) fun n ↦ ?_
    have hψc : ψ_y.coeff n = sliceFourierCoeff Λ α h (Elasticity.planarPartial 1 ψ) n := by
      dsimp only [ψ_y]
      rw [coeff_smoothTopTrace, smoothTopCoeff_apply, sliceFourierCoeff_apply]
    rw [← hψc, norm_mul, norm_star]
    nlinarith [sq_nonneg (‖a.coeff n‖ - ‖ψ_y.coeff n‖)]
  have hlhs_sub :
      ∫ p in gratingCell f Λ h,
        (MagneticSchrodinger.ComplexW12.toLp (u.val - w₀) p *
            star (Elasticity.planarScalarLaplacian ψ p) +
          ⟪Elasticity.planarGrad ψ p, weakPlanarGrad (u.val - w₀) p⟫_ℂ) =
      (∫ p in gratingCell f Λ h,
          (MagneticSchrodinger.ComplexW12.toLp u.val p *
              star (Elasticity.planarScalarLaplacian ψ p) +
            ⟪Elasticity.planarGrad ψ p, weakPlanarGrad u.val p⟫_ℂ)) -
        ∫ p in gratingCell f Λ h,
          (MagneticSchrodinger.ComplexW12.toLp w₀ p *
              star (Elasticity.planarScalarLaplacian ψ p) +
            ⟪Elasticity.planarGrad ψ p, weakPlanarGrad w₀ p⟫_ℂ) := by
    have hint_part : ∀ z : MagneticSchrodinger.ComplexW12 volume (gratingCellOpens hf Λ h),
        IntegrableOn (fun p ↦
          MagneticSchrodinger.ComplexW12.toLp z p *
              star (Elasticity.planarScalarLaplacian ψ p) +
            ⟪Elasticity.planarGrad ψ p, weakPlanarGrad z p⟫_ℂ)
          (gratingCell f Λ h) volume := fun z ↦ by
      have hz_int : IntegrableOn (MagneticSchrodinger.ComplexW12.toLp z)
          (gratingCell f Λ h) volume := by
        have _ : IsFiniteMeasure (volume.restrict (gratingCellOpens hf Λ h : Set E₂)) :=
          ⟨by simpa only [coe_gratingCellOpens, Measure.restrict_apply_univ] using
            (isBounded_gratingCell hf Λ h).measure_lt_top (μ := volume)⟩
        rw [IntegrableOn, ← coe_gratingCellOpens hf Λ h]
        exact (Lp.memLp (MagneticSchrodinger.ComplexW12.toLp z)).integrable one_le_two
      have hψ2 : ContDiff ℝ 2 ψ := hψ_sm.of_le (by simp)
      have hΔψ_cont : Continuous (fun p ↦ star (Elasticity.planarScalarLaplacian ψ p)) := by
        have h0 := contDiff_planarPartial_gag (k := 0) (contDiff_planarPartial_gag (k := 1) hψ2 0) 0
        have h1 := contDiff_planarPartial_gag (k := 0) (contDiff_planarPartial_gag (k := 1) hψ2 1) 1
        have hΔ : Elasticity.planarScalarLaplacian ψ =
            fun p ↦ Elasticity.planarPartial 0 (Elasticity.planarPartial 0 ψ) p +
              Elasticity.planarPartial 1 (Elasticity.planarPartial 1 ψ) p :=
          funext fun p ↦ Elasticity.planarScalarLaplacian_def ψ p
        rw [hΔ]
        exact Complex.conjCLE.continuous.comp (h0.continuous.add h1.continuous)
      obtain ⟨C, hC⟩ :=
        (isBounded_gratingCell hf Λ h).isCompact_closure.exists_bound_of_continuousOn
          hΔψ_cont.continuousOn
      have hi_l_aux : IntegrableOn (fun p ↦ star (Elasticity.planarScalarLaplacian ψ p) *
          MagneticSchrodinger.ComplexW12.toLp z p) (gratingCell f Λ h) volume :=
        hz_int.bdd_mul hΔψ_cont.aestronglyMeasurable.restrict
          (ae_restrict_of_forall_mem (isOpen_gratingCell hf Λ h).measurableSet fun p hp ↦
            hC p (subset_closure hp))
      have hi_l : IntegrableOn (fun p ↦ MagneticSchrodinger.ComplexW12.toLp z p *
          star (Elasticity.planarScalarLaplacian ψ p)) (gratingCell f Λ h) volume :=
        hi_l_aux.congr_fun (fun p _ ↦ mul_comm _ _) (isOpen_gratingCell hf Λ h).measurableSet
      have hi_g : IntegrableOn (fun p ↦ ⟪Elasticity.planarGrad ψ p, weakPlanarGrad z p⟫_ℂ)
          (gratingCell f Λ h) volume := by
        rw [IntegrableOn, ← coe_gratingCellOpens hf Λ h]
        refine (integrable_inner_weakPlanarGrad_gag
          (ofSmoothCoreGrating hf Λ h α hψ).val z).congr ?_
        filter_upwards [weakPlanarGrad_ofSmoothCoreGrating_ae hf Λ h α hψ] with p hp
        rw [hp]
      exact hi_l.add hi_g
    rw [← integral_sub (hint_part u.val) (hint_part w₀), ← coe_gratingCellOpens hf Λ h]
    refine integral_congr_ae ?_
    have htoLp_sub : (MagneticSchrodinger.ComplexW12.toLp (u.val - w₀) : E₂ → ℂ) =ᵐ[volume.restrict
        (gratingCellOpens hf Λ h)] fun p ↦
        MagneticSchrodinger.ComplexW12.toLp u.val p - MagneticSchrodinger.ComplexW12.toLp w₀ p := by
      rw [map_sub]
      exact Lp.coeFn_sub (MagneticSchrodinger.ComplexW12.toLp u.val)
        (MagneticSchrodinger.ComplexW12.toLp w₀)
    have hre_sub : (TauCeti.W1p.gradient (u.val - w₀).re : E₂ → E₂) =ᵐ[volume.restrict
        (gratingCellOpens hf Λ h)] fun p ↦
        TauCeti.W1p.gradient u.val.re p - TauCeti.W1p.gradient w₀.re p := by
      rw [MagneticSchrodinger.ComplexW12.re_sub, map_sub]
      exact Lp.coeFn_sub (TauCeti.W1p.gradient u.val.re) (TauCeti.W1p.gradient w₀.re)
    have him_sub : (TauCeti.W1p.gradient (u.val - w₀).im : E₂ → E₂) =ᵐ[volume.restrict
        (gratingCellOpens hf Λ h)] fun p ↦
        TauCeti.W1p.gradient u.val.im p - TauCeti.W1p.gradient w₀.im p := by
      rw [MagneticSchrodinger.ComplexW12.im_sub, map_sub]
      exact Lp.coeFn_sub (TauCeti.W1p.gradient u.val.im) (TauCeti.W1p.gradient w₀.im)
    filter_upwards [htoLp_sub, hre_sub, him_sub] with p hlp hre him
    rw [hlp]
    have hwg : weakPlanarGrad (u.val - w₀) p = weakPlanarGrad u.val p - weakPlanarGrad w₀ p := by
      apply Elasticity.euclideanFinTwo_ext
      · simp only [weakPlanarGrad_def, MagneticSchrodinger.ComplexW12.reGrad_apply,
          MagneticSchrodinger.ComplexW12.imGrad_apply, hre, him, PiLp.sub_apply,
          Elasticity.planarVecMk_zero_apply, Complex.ofReal_sub]
        ring
      · simp only [weakPlanarGrad_def, MagneticSchrodinger.ComplexW12.reGrad_apply,
          MagneticSchrodinger.ComplexW12.imGrad_apply, hre, him, PiLp.sub_apply,
          Elasticity.planarVecMk_one_apply, Complex.ofReal_sub]
        ring
    rw [hwg, inner_sub_right]
    ring
  rw [hlhs_sub, h1, h2, ← mul_sub,
    ← (hs_pair (gratingTopTrace hf hΛ h α u)).tsum_sub (hs_pair γ₀)]
  congr 1; refine tsum_congr fun n ↦ ?_
  simp only [TauCeti.CircleSobolev.coeff_sub, Pi.sub_apply]
  ring

end PeriodicGrating

end

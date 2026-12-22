module

public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.DistRpow
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Fractional Perimeter and Nonlocal Almost Minimizers

This module establishes the foundational measure-theoretic theory of the nonlocal interaction
functional `MeasureTheory.nonlocalInteraction`, the localized fractional `s`-perimeter
`MeasureTheory.fractionalPerimeter`, the Gagliardo ball energy
`MeasureTheory.fractionalGagliardoBall`, and fractional `Λ`-almost minimizers, minimizers,
supersolutions, and subsolutions on a finite-dimensional real inner product space `E`.

## Main declarations

* `MeasureTheory.nonlocalInteraction`: the nonlocal `s`-interaction `L(A, B)` of two sets.
* `MeasureTheory.fractionalPerimeter`: the localized fractional `s`-perimeter `Per_s(E₀, Ω)`.
* `MeasureTheory.fractionalPerimeter_add_nonlocalInteraction_eq`: the exact additive difference
  identity `eq::PerF_PerE` in `ℝ≥0∞`, together with
  `MeasureTheory.toReal_fractionalPerimeter_sub_eq`.
* `MeasureTheory.fractionalGagliardoBall` and
  `MeasureTheory.fractionalGagliardoBall_indicator_sub_compl`: the localized Gagliardo energy `J_Ω`
  and its identity `J_Ω(χ_{E₀} - χ_{E₀ᶜ}) = 8 Per_s(E₀, Ω)`.
* `MeasureTheory.IsFractionalAlmostMinimalOn`, `MeasureTheory.IsFractionalLocallyAlmostMinimal`,
  `MeasureTheory.IsFractionalMinimizerOn`, `MeasureTheory.IsFractionalSupersol`,
  `MeasureTheory.IsFractionalSubsol`: almost minimality, local almost minimality, minimality,
  and the supersolution/subsolution properties.
* `MeasureTheory.isFractionalAlmostMinimalOn_iff_supersol_and_subsol`: equivalence of almost
  minimality with simultaneous supersolution and subsolution properties.

## References

* Serena Dipierro, Enrico Valdinoci, Riccardo Villa, *On non-local almost minimal sets and an
  application to the non-local Massari's Problem*, arXiv:2411.07727 (2024) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace MeasureTheory

open Filter MeasureTheory Measure Metric Module Set
open scoped ENNReal NNReal Pointwise symmDiff

/-! ### Private ENNReal and kernel helpers -/

section Helpers

private theorem ennreal_rpow_ne_zero {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤) (z : ℝ) :
    a ^ z ≠ 0 :=
  (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hat).ne'

private theorem ennreal_mul_rpow_of_ne_zero_ne_top {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (b : ℝ≥0∞) (z : ℝ) : (a * b) ^ z = a ^ z * b ^ z := by
  by_cases hb0 : b = 0
  · subst hb0
    rw [mul_zero]
    rcases lt_trichotomy z 0 with hz | rfl | hz
    · rw [ENNReal.zero_rpow_of_neg hz, ENNReal.mul_top (ennreal_rpow_ne_zero ha0 hat z)]
    · simp
    · simp [ENNReal.zero_rpow_of_pos hz]
  · by_cases hbt : b = ⊤
    · subst hbt
      rw [ENNReal.mul_top ha0]
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · simp [ENNReal.top_rpow_of_neg hz]
      · simp
      · rw [ENNReal.top_rpow_of_pos hz, ENNReal.mul_top (ennreal_rpow_ne_zero ha0 hat z)]
    · exact ENNReal.mul_rpow_of_ne_top hat hbt z

private theorem sdiff_subset_of_sdiff_eq {E : Type*} {E₀ F Ω : Set E} (hagree : F \ Ω = E₀ \ Ω) :
    E₀ \ F ⊆ Ω := fun x ⟨hxE, hxF⟩ ↦
  by_contra fun hxΩ ↦ hxF (by have h' : x ∈ F \ Ω := hagree ▸ ⟨hxE, hxΩ⟩; exact h'.1)

end Helpers

/-! ### Nonlocal interaction functional -/

section NonlocalInteraction

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The nonlocal `s`-interaction functional `L(A, B)` between two subsets `A` and `B` of `E`,
defined as `∫⁻ y in B, ∫⁻ x in A, ‖x - y‖ₑ⁻¹ ^ (dim E + s)`. -/
def nonlocalInteraction (s : ℝ) (A B : Set E) : ℝ≥0∞ :=
  ∫⁻ y in B, ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)

theorem nonlocalInteraction_def (s : ℝ) (A B : Set E) :
    nonlocalInteraction s A B =
      ∫⁻ y in B, ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) :=
  rfl

private theorem measurable_nonlocalKernel (s : ℝ) :
    Measurable fun p : E × E ↦
      (ENNReal.ofReal ‖p.1 - p.2‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
  refine Measurable.pow_const ?_ _
  exact ((continuous_norm.comp (continuous_fst.sub continuous_snd)).measurable.ennreal_ofReal).inv

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem nonlocalKernel_symm (s : ℝ) (x y : E) :
    (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
      (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
  rw [norm_sub_rev]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem nonlocalKernel_eq_rpow_neg (s : ℝ) {x y : E} (hxy : x ≠ y) :
    (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
      ENNReal.ofReal (‖x - y‖ ^ (-((Module.finrank ℝ E : ℝ) + s))) := by
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy)
  rw [← ENNReal.ofReal_inv_of_pos hpos, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hpos),
    Real.inv_rpow hpos.le, Real.rpow_neg hpos.le]

/-- Symmetry of the nonlocal interaction functional. -/
theorem nonlocalInteraction_comm (s : ℝ) (A B : Set E) :
    nonlocalInteraction s A B = nonlocalInteraction s B A := by
  let K : E → E → ℝ≥0∞ := fun x y ↦
    (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  have hK : Measurable (Function.uncurry K) := measurable_nonlocalKernel s
  have hint :
      ∫⁻ y in B, ∫⁻ x in A, K x y = ∫⁻ x in A, ∫⁻ y in B, K x y :=
    (lintegral_lintegral_swap (μ := (volume : Measure E).restrict A)
      (ν := (volume : Measure E).restrict B)
      (f := K) hK.aemeasurable).symm
  rw [nonlocalInteraction_def, nonlocalInteraction_def]
  calc
    ∫⁻ y in B, ∫⁻ x in A, K x y = ∫⁻ x in A, ∫⁻ y in B, K x y := hint
    _ = ∫⁻ x in A, ∫⁻ y in B, K y x := by
        refine lintegral_congr fun x ↦ lintegral_congr fun y ↦ ?_
        exact nonlocalKernel_symm s x y

/-- Monotonicity of `nonlocalInteraction` in both set arguments. -/
theorem nonlocalInteraction_mono {s : ℝ} {A₁ A₂ B₁ B₂ : Set E}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    nonlocalInteraction s A₁ B₁ ≤ nonlocalInteraction s A₂ B₂ := by
  refine lintegral_mono' (Measure.restrict_mono hB le_rfl) fun y ↦ ?_
  exact lintegral_mono_set hA

@[simp]
theorem nonlocalInteraction_empty_left (s : ℝ) (B : Set E) :
    nonlocalInteraction s ∅ B = 0 := by
  simp [nonlocalInteraction_def]

@[simp]
theorem nonlocalInteraction_empty_right (s : ℝ) (A : Set E) :
    nonlocalInteraction s A ∅ = 0 := by
  simp [nonlocalInteraction_def]

/-- Finite subadditivity of `nonlocalInteraction` in the first argument. -/
theorem nonlocalInteraction_union_left (s : ℝ) (A₁ A₂ B : Set E) :
    nonlocalInteraction s (A₁ ∪ A₂) B ≤
      nonlocalInteraction s A₁ B + nonlocalInteraction s A₂ B := by
  rw [nonlocalInteraction_def]
  calc
    ∫⁻ y in B, ∫⁻ x in A₁ ∪ A₂, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ≤ ∫⁻ y in B,
          ((∫⁻ x in A₁, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) +
            (∫⁻ x in A₂, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s))) := by
        refine lintegral_mono fun y ↦ lintegral_union_le _ A₁ A₂
    _ = nonlocalInteraction s A₁ B + nonlocalInteraction s A₂ B := by
        rw [lintegral_add_left]
        · rfl
        · exact (measurable_nonlocalKernel s).lintegral_prod_left

/-- Finite subadditivity of `nonlocalInteraction` in the second argument. -/
theorem nonlocalInteraction_union_right (s : ℝ) (A B₁ B₂ : Set E) :
    nonlocalInteraction s A (B₁ ∪ B₂) ≤
      nonlocalInteraction s A B₁ + nonlocalInteraction s A B₂ := by
  rw [nonlocalInteraction_def, nonlocalInteraction_def, nonlocalInteraction_def]
  exact lintegral_union_le _ B₁ B₂

/-- Finite additivity of `nonlocalInteraction` on a.e.-disjoint sets in the first argument. -/
theorem nonlocalInteraction_disjoint_union_left (s : ℝ) {A₁ A₂ : Set E}
    (hA₂ : NullMeasurableSet A₂ volume) (hdisj : AEDisjoint volume A₁ A₂) (B : Set E) :
    nonlocalInteraction s (A₁ ∪ A₂) B =
      nonlocalInteraction s A₁ B + nonlocalInteraction s A₂ B := by
  rw [nonlocalInteraction_def]
  calc
    ∫⁻ y in B, ∫⁻ x in A₁ ∪ A₂, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      = ∫⁻ y in B,
          ((∫⁻ x in A₁, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) +
            (∫⁻ x in A₂, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s))) := by
        refine lintegral_congr fun y ↦ ?_
        rw [Measure.restrict_union₀ hdisj hA₂, lintegral_add_measure]
    _ = nonlocalInteraction s A₁ B + nonlocalInteraction s A₂ B := by
        rw [lintegral_add_left]
        · rfl
        · exact (measurable_nonlocalKernel s).lintegral_prod_left

/-- Finite additivity of `nonlocalInteraction` on a.e.-disjoint sets in the second argument. -/
theorem nonlocalInteraction_disjoint_union_right (s : ℝ) (A : Set E) {B₁ B₂ : Set E}
    (hB₂ : NullMeasurableSet B₂ volume) (hdisj : AEDisjoint volume B₁ B₂) :
    nonlocalInteraction s A (B₁ ∪ B₂) =
      nonlocalInteraction s A B₁ + nonlocalInteraction s A B₂ := by
  rw [nonlocalInteraction_def, Measure.restrict_union₀ hdisj hB₂, lintegral_add_measure]
  rfl

/-- Almost-everywhere set congruence for `nonlocalInteraction`. -/
theorem nonlocalInteraction_congr_ae (s : ℝ) {A₁ A₂ B₁ B₂ : Set E}
    (hA : A₁ =ᵐ[volume] A₂) (hB : B₁ =ᵐ[volume] B₂) :
    nonlocalInteraction s A₁ B₁ = nonlocalInteraction s A₂ B₂ := by
  simp only [nonlocalInteraction_def, Measure.restrict_congr_set hA,
    Measure.restrict_congr_set hB]

/-- Translation invariance of `nonlocalInteraction`. -/
theorem nonlocalInteraction_preimage_addRight (s : ℝ) (v : E) (A B : Set E) :
    nonlocalInteraction s ((· + v) ⁻¹' A) ((· + v) ⁻¹' B) = nonlocalInteraction s A B := by
  have hpres := measurePreserving_add_right (volume : Measure E) v
  have hemb := (MeasurableEquiv.addRight v : E ≃ᵐ E).measurableEmbedding
  rw [nonlocalInteraction_def, nonlocalInteraction_def,
    ← hpres.setLIntegral_comp_preimage_emb hemb _ B]
  refine lintegral_congr fun y ↦ ?_
  rw [← hpres.setLIntegral_comp_preimage_emb hemb _ A]
  refine lintegral_congr fun x ↦ ?_
  simp [add_sub_add_right_eq_sub]

private theorem setLIntegral_smul {r : ℝ} (hr : 0 < r) (S : Set E) (f : E → ℝ≥0∞) :
    ∫⁻ x in (r • ·) '' S, f x =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) * ∫⁻ x in S, f (r • x) := by
  let e : E ≃ᵐ E := (Homeomorph.smulOfNeZero r hr.ne').toMeasurableEquiv
  have he : ⇑e = (r • ·) := rfl
  have hemb : MeasurableEmbedding e := e.measurableEmbedding
  have hmap : Measure.map e (volume : Measure E) =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) • (volume : Measure E) := by
    rw [he, Measure.map_addHaar_smul _ hr.ne', abs_inv, abs_pow, abs_of_nonneg hr.le]
  have hmapS : ((volume : Measure E).restrict S).map e =
      ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) •
        ((volume : Measure E).restrict ((r • ·) '' S)) := by
    have hpre : e ⁻¹' ((r • ·) '' S) = S := Set.preimage_image_eq S hemb.injective
    calc
      ((volume : Measure E).restrict S).map e
          = ((volume : Measure E).restrict (e ⁻¹' ((r • ·) '' S))).map e := by rw [hpre]
      _ = (Measure.map e volume).restrict ((r • ·) '' S) :=
            (hemb.restrict_map _ ((r • ·) '' S)).symm
      _ = ENNReal.ofReal ((r ^ Module.finrank ℝ E)⁻¹) •
            ((volume : Measure E).restrict ((r • ·) '' S)) := by
          rw [hmap, Measure.restrict_smul]
  have hpos : 0 < r ^ Module.finrank ℝ E := pow_pos hr _
  have hrestrict : (volume : Measure E).restrict ((r • ·) '' S) =
      ENNReal.ofReal (r ^ Module.finrank ℝ E) • ((volume.restrict S).map e) := by
    rw [hmapS, smul_smul, ← ENNReal.ofReal_mul hpos.le, mul_inv_cancel₀ hpos.ne',
      ENNReal.ofReal_one, one_smul]
  rw [hrestrict, lintegral_smul_measure, hemb.lintegral_map, smul_eq_mul]
  rfl

/-- Positive scaling law for `nonlocalInteraction`:
`L(s, r • A, r • B) = r ^ (dim E - s) * L(s, A, B)` for `0 < r`. -/
theorem nonlocalInteraction_smul {s r : ℝ} (hr : 0 < r) (A B : Set E) :
    nonlocalInteraction s ((r • ·) '' A) ((r • ·) '' B) =
      ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)) * nonlocalInteraction s A B := by
  have hrpow :
      (ENNReal.ofReal r)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
        ENNReal.ofReal (r ^ (-((Module.finrank ℝ E : ℝ) + s))) := by
    rw [← ENNReal.ofReal_inv_of_pos hr, ENNReal.ofReal_rpow_of_pos (inv_pos.mpr hr),
      Real.inv_rpow hr.le, Real.rpow_neg hr.le]
  have hkernel (x y : E) :
      (ENNReal.ofReal ‖r • x - r • y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) =
        ENNReal.ofReal (r ^ (-((Module.finrank ℝ E : ℝ) + s))) *
          (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hr.le, ENNReal.ofReal_mul hr.le,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.mpr hr).ne') (Or.inl ENNReal.ofReal_ne_top),
      ennreal_mul_rpow_of_ne_zero_ne_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
        (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hr).ne'),
      hrpow]
  let c₁ : ℝ≥0∞ := ENNReal.ofReal (r ^ Module.finrank ℝ E)
  let c₂ : ℝ≥0∞ := ENNReal.ofReal (r ^ (-((Module.finrank ℝ E : ℝ) + s)))
  have hcoeff : c₁ * (c₁ * c₂) = ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)) := by
    dsimp [c₁, c₂]
    rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hr.le _),
      ← ENNReal.ofReal_mul (mul_nonneg (pow_nonneg hr.le _) (pow_nonneg hr.le _)),
      ← Real.rpow_natCast r (Module.finrank ℝ E), ← Real.rpow_add hr, ← Real.rpow_add hr]
    congr 1; ring_nf
  have hinner (y : E) :
      (∫⁻ x in (r • ·) '' A, (ENNReal.ofReal ‖x - r • y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) =
        c₁ * (c₂ * ∫⁻ x in A, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) := by
    rw [setLIntegral_smul hr A]
    congr 1
    simp_rw [hkernel _ y]
    rw [lintegral_const_mul' c₂ _ ENNReal.ofReal_ne_top]
  rw [nonlocalInteraction_def, setLIntegral_smul hr B]
  simp_rw [hinner]
  rw [lintegral_const_mul' c₁ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' c₂ _ ENNReal.ofReal_ne_top,
    show ENNReal.ofReal (r ^ Module.finrank ℝ E) = c₁ from rfl,
    ← mul_assoc c₁ c₁, ← mul_assoc (c₁ * c₁) c₂, mul_assoc c₁ c₁ c₂, hcoeff,
    nonlocalInteraction_def]

private theorem setLIntegral_compl_ball_nonlocalKernel_le {s : ℝ} (hs : 0 < s)
    (x : E) {R : ℝ} (hR : 0 < R) :
    ∫⁻ y in {y : E | R < dist y x},
        (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) ≤
      volume (ball (0 : E) 1) *
        ENNReal.ofReal (2 ^ (Module.finrank ℝ E : ℝ) /
          (1 - 2 ^ (-s)) * R ^ (-s)) := by
  have hlt : (Module.finrank ℝ E : ℝ) < (Module.finrank ℝ E : ℝ) + s := by linarith
  have hμ : ∀ ρ, R < ρ →
      (volume : Measure E) (ball x ρ) ≤
        volume (ball (0 : E) 1) * ENNReal.ofReal (ρ ^ (Module.finrank ℝ E : ℝ)) := by
    intro ρ hρ
    rw [Measure.addHaar_ball_of_pos volume x (hR.trans hρ), Real.rpow_natCast, mul_comm]
  have hbound := TauCeti.setLIntegral_ofReal_dist_rpow_neg_le (μ := (volume : Measure E))
    (y := x) (A := volume (ball (0 : E) 1)) (n := (Module.finrank ℝ E : ℝ))
    (s := (Module.finrank ℝ E : ℝ) + s) hμ hlt hR
  have hexp : (Module.finrank ℝ E : ℝ) - ((Module.finrank ℝ E : ℝ) + s) = -s := by ring
  rw [hexp] at hbound
  refine le_trans (le_of_eq ?_) hbound
  refine setLIntegral_congr_fun
    ((continuous_dist.comp (continuous_id.prodMk continuous_const)).measurable
      measurableSet_Ioi) fun y hy ↦ ?_
  have hyx : y ≠ x := by
    intro h
    subst h
    simp only [mem_ofPred_eq, dist_self] at hy
    exact (hR.trans hy).false
  rw [nonlocalKernel_eq_rpow_neg s hyx, dist_eq_norm]

/-- Finiteness of `nonlocalInteraction` for a bounded set `A` and a positively separated set `B`. -/
theorem nonlocalInteraction_lt_top_of_separated {s : ℝ} (hs : 0 < s)
    {A B : Set E} (hA : Bornology.IsBounded A) {δ : ℝ} (hδ : 0 < δ)
    (hsep : ∀ x ∈ A, ∀ y ∈ B, δ ≤ dist x y) :
    nonlocalInteraction s A B < ⊤ := by
  have hB_sub : ∀ x ∈ A, B ⊆ {y : E | (δ / 2) < dist y x} := by
    intro x hx y hy
    rw [mem_ofPred_eq, dist_comm]
    linarith [hsep x hx y hy]
  let C : ℝ≥0∞ := volume (ball (0 : E) 1) *
    ENNReal.ofReal (2 ^ (Module.finrank ℝ E : ℝ) / (1 - 2 ^ (-s)) * (δ / 2) ^ (-s))
  have hC : C < ⊤ :=
    ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
  have hvolA : volume A < ⊤ := hA.measure_lt_top
  rw [nonlocalInteraction_comm, nonlocalInteraction_def]
  calc
    ∫⁻ x in A, ∫⁻ y in B, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ≤ ∫⁻ x in A, C := by
        refine setLIntegral_mono measurable_const fun x hx ↦ ?_
        exact (lintegral_mono_set (hB_sub x hx)).trans
          (setLIntegral_compl_ball_nonlocalKernel_le hs x (half_pos hδ))
    _ = C * volume A := setLIntegral_const A C
    _ < ⊤ := ENNReal.mul_lt_top hC hvolA

private theorem setLIntegral_ball_rpow_neg_lt_top {s r : ℝ} (hs : s < 1) (hr : 0 < r) :
    ∫⁻ x in ball (0 : E) r, ENNReal.ofReal ((r - ‖x‖) ^ (-s)) < ⊤ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have hle : ∫⁻ x in ball (0 : E) r, ENNReal.ofReal ((r - ‖x‖) ^ (-s)) ≤
        ENNReal.ofReal (r ^ (-s)) * volume (ball (0 : E) r) := by
      calc
        ∫⁻ x in ball (0 : E) r, ENNReal.ofReal ((r - ‖x‖) ^ (-s))
          ≤ ∫⁻ _ in ball (0 : E) r, ENNReal.ofReal (r ^ (-s)) := by
            refine setLIntegral_mono' measurableSet_ball fun x _ ↦ ?_
            rw [Subsingleton.elim x 0, norm_zero, sub_zero]
        _ = ENNReal.ofReal (r ^ (-s)) * volume (ball (0 : E) r) := setLIntegral_const _ _
    exact hle.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hmeas : Measurable fun x : E ↦ ENNReal.ofReal ((r - ‖x‖) ^ (-s)) :=
    ((measurable_const.sub measurable_norm).pow_const (-s)).ennreal_ofReal
  have hIoo : IntegrableOn (fun ρ : ℝ ↦ (r - ρ) ^ (-s)) (Ioo 0 r) := by
    have hcomp : IntegrableOn (fun t : ℝ ↦ t ^ (-s)) (Ioo 0 r) := by
      rw [intervalIntegral.integrableOn_Ioo_rpow_iff hr]
      linarith
    have hpres : MeasurePreserving (fun ρ : ℝ ↦ r - ρ) volume volume :=
      measurePreserving_sub_left volume r
    have hemb : MeasurableEmbedding (fun ρ : ℝ ↦ r - ρ) :=
      (Homeomorph.subLeft r).measurableEmbedding
    have hpre : (fun ρ : ℝ ↦ r - ρ) ⁻¹' Ioo 0 r = Ioo 0 r := by
      ext ρ
      simp only [mem_preimage, mem_Ioo]
      constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
    have h := (hpres.integrableOn_comp_preimage (f := fun t ↦ t ^ (-s)) hemb).2 hcomp
    rwa [hpre] at h
  have hrad :
      ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) *
          ENNReal.ofReal ((r - ρ) ^ (-s)) < ⊤ := by
    have hIoo_meas : Measurable fun ρ : ℝ ↦ ENNReal.ofReal ((r - ρ) ^ (-s)) :=
      ((measurable_const.sub measurable_id).pow_const (-s)).ennreal_ofReal
    calc
      ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) *
          ENNReal.ofReal ((r - ρ) ^ (-s))
        ≤ ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
            ENNReal.ofReal ((r - ρ) ^ (-s)) := by
          refine setLIntegral_mono' measurableSet_Ioo fun ρ hρ ↦ ?_
          exact mul_le_mul_left
            (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hρ.1.le hρ.2.le _)) _
      _ = ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
            ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal ((r - ρ) ^ (-s)) :=
          lintegral_const_mul _ hIoo_meas
      _ = ENNReal.ofReal (r ^ (Module.finrank ℝ E - 1)) *
            ENNReal.ofReal (∫ ρ in Ioo 0 r, (r - ρ) ^ (-s)) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hIoo]
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with ρ hρ
          exact Real.rpow_nonneg (sub_nonneg.mpr hρ.2.le) _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  let f : E → ℝ≥0∞ := (ball (0 : E) r).indicator fun x ↦ ENNReal.ofReal ((r - ‖x‖) ^ (-s))
  have hf_meas : Measurable f := hmeas.indicator measurableSet_ball
  rw [← lintegral_indicator measurableSet_ball]
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi (μ := (volume : Measure E)) hf_meas]
  have hray : ∀ u : sphere (0 : E) 1,
      (∫⁻ ρ in Ioi (0 : ℝ), ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) *
          f (ρ • (u : E))) =
        ∫⁻ ρ in Ioo 0 r, ENNReal.ofReal (ρ ^ (Module.finrank ℝ E - 1)) *
          ENNReal.ofReal ((r - ρ) ^ (-s)) := by
    intro u
    have hu : ‖(u : E)‖ = 1 := mem_sphere_zero_iff_norm.mp u.property
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun ρ ↦ ?_
    by_cases hρ : ρ ∈ Ioi (0 : ℝ)
    · have hnorm : ‖ρ • (u : E)‖ = ρ := by
        rw [norm_smul, hu, mul_one, Real.norm_of_nonneg (le_of_lt hρ)]
      by_cases hρr : ρ < r
      · have hmem : ρ • (u : E) ∈ ball (0 : E) r := by
          rw [mem_ball_zero_iff, hnorm]
          exact hρr
        have hIoo_mem : ρ ∈ Ioo 0 r := ⟨hρ, hρr⟩
        rw [indicator_of_mem hρ, indicator_of_mem hIoo_mem]
        simp only [f, indicator_of_mem hmem, hnorm]
      · have hnot : ρ • (u : E) ∉ ball (0 : E) r := by
          rw [mem_ball_zero_iff, hnorm]
          exact hρr
        have hnot' : ρ ∉ Ioo 0 r := fun h ↦ hρr h.2
        rw [indicator_of_mem hρ, indicator_of_notMem hnot']
        simp only [f, indicator_of_notMem hnot, mul_zero]
    · have hnot' : ρ ∉ Ioo 0 r := fun h ↦ hρ h.1
      rw [indicator_of_notMem hρ, indicator_of_notMem hnot']
  simp_rw [hray, lintegral_const]
  exact ENNReal.mul_lt_top hrad (measure_lt_top _ _)

/-- Finiteness of `nonlocalInteraction` between a ball and its complement for `s ∈ (0, 1)`. -/
theorem nonlocalInteraction_ball_compl_ball_lt_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {r : ℝ} (hr : 0 ≤ r) :
    nonlocalInteraction s (ball (0 : E) r) (ball (0 : E) r)ᶜ < ⊤ := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · simp
  let q : ℝ := 1 - 2 ^ (-s)
  have hq : 0 < q := sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith))
  let C : ℝ≥0∞ := volume (ball (0 : E) 1) *
    ENNReal.ofReal (2 ^ (Module.finrank ℝ E : ℝ) / q * 2 ^ s)
  have hC : C < ⊤ := ENNReal.mul_lt_top measure_ball_lt_top ENNReal.ofReal_lt_top
  rw [nonlocalInteraction_comm, nonlocalInteraction_def]
  have hpt : ∀ x ∈ ball (0 : E) r,
      ∫⁻ y in (ball (0 : E) r)ᶜ,
          (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) ≤
        C * ENNReal.ofReal ((r - ‖x‖) ^ (-s)) := by
    intro x hx
    have hx_lt : ‖x‖ < r := by simpa [mem_ball_zero_iff] using hx
    have hRx : 0 < (r - ‖x‖) / 2 := half_pos (sub_pos.mpr hx_lt)
    have hsub : (ball (0 : E) r)ᶜ ⊆ {y : E | (r - ‖x‖) / 2 < dist y x} := by
      intro y hy
      rw [mem_compl_iff, mem_ball_zero_iff, not_lt] at hy
      rw [mem_ofPred_eq, dist_eq_norm]
      have htri : r ≤ ‖y - x‖ + ‖x‖ := by
        calc
          r ≤ ‖y‖ := hy
          _ = ‖(y - x) + x‖ := by simp
          _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      linarith
    have h1 := (lintegral_mono_set hsub).trans
      (setLIntegral_compl_ball_nonlocalKernel_le hs0 x hRx)
    have hhalf : ((r - ‖x‖) / 2) ^ (-s) = 2 ^ s * (r - ‖x‖) ^ (-s) := by
      have hsub_pos : 0 < r - ‖x‖ := sub_pos.mpr hx_lt
      rw [Real.div_rpow hsub_pos.le zero_le_two, Real.rpow_neg hsub_pos.le,
        Real.rpow_neg zero_le_two, div_eq_mul_inv, inv_inv, mul_comm]
    refine h1.trans_eq ?_
    dsimp [C, q]
    rw [hhalf, mul_assoc, ← mul_assoc (2 ^ (Module.finrank ℝ E : ℝ) / (1 - 2 ^ (-s))),
      ENNReal.ofReal_mul (by positivity), ← mul_assoc]
  have hmeas_rhs : Measurable fun x : E ↦ ENNReal.ofReal ((r - ‖x‖) ^ (-s)) :=
    ((measurable_const.sub measurable_norm).pow_const (-s)).ennreal_ofReal
  calc
    ∫⁻ x in ball (0 : E) r, ∫⁻ y in (ball (0 : E) r)ᶜ,
        (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
      ≤ ∫⁻ x in ball (0 : E) r, C * ENNReal.ofReal ((r - ‖x‖) ^ (-s)) := by
        refine setLIntegral_mono_ae' measurableSet_ball (ae_of_all _ fun x hx ↦ hpt x hx)
    _ = C * ∫⁻ x in ball (0 : E) r, ENNReal.ofReal ((r - ‖x‖) ^ (-s)) :=
        lintegral_const_mul C hmeas_rhs
    _ < ⊤ := ENNReal.mul_lt_top hC (setLIntegral_ball_rpow_neg_lt_top hs1 hrpos)

end NonlocalInteraction

/-! ### Localized fractional s-perimeter -/

section FractionalPerimeter

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The localized fractional `s`-perimeter of `E₀` in `Ω`:
`Per_s(E₀, Ω) = L(E₀ ∩ Ω, E₀ᶜ) + L(E₀ \ Ω, E₀ᶜ ∩ Ω)`. -/
def fractionalPerimeter (s : ℝ) (E₀ Ω : Set E) : ℝ≥0∞ :=
  nonlocalInteraction s (E₀ ∩ Ω) E₀ᶜ + nonlocalInteraction s (E₀ \ Ω) (E₀ᶜ ∩ Ω)

theorem fractionalPerimeter_def (s : ℝ) (E₀ Ω : Set E) :
    fractionalPerimeter s E₀ Ω =
      nonlocalInteraction s (E₀ ∩ Ω) E₀ᶜ + nonlocalInteraction s (E₀ \ Ω) (E₀ᶜ ∩ Ω) :=
  rfl

/-- Symmetry of the localized fractional perimeter under complementation:
`Per_s(E₀ᶜ, Ω) = Per_s(E₀, Ω)`. -/
theorem fractionalPerimeter_compl (s : ℝ) {E₀ Ω : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume) :
    fractionalPerimeter s E₀ᶜ Ω = fractionalPerimeter s E₀ Ω := by
  have h1 : E₀ = (E₀ ∩ Ω) ∪ (E₀ \ Ω) := (Set.inter_union_sdiff E₀ Ω).symm
  have h2 : E₀ᶜ = (E₀ᶜ ∩ Ω) ∪ (E₀ᶜ \ Ω) := (Set.inter_union_sdiff E₀ᶜ Ω).symm
  have hd1 : Disjoint (E₀ ∩ Ω) (E₀ \ Ω) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hd2 : Disjoint (E₀ᶜ ∩ Ω) (E₀ᶜ \ Ω) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hL :
      nonlocalInteraction s (E₀ᶜ ∩ Ω) E₀ =
        nonlocalInteraction s (E₀ᶜ ∩ Ω) (E₀ ∩ Ω) + nonlocalInteraction s (E₀ᶜ ∩ Ω) (E₀ \ Ω) := by
    conv_lhs => rhs; rw [h1]
    exact nonlocalInteraction_disjoint_union_right s (E₀ᶜ ∩ Ω) (hE₀.diff hΩ) hd1.aedisjoint
  have hR :
      nonlocalInteraction s (E₀ ∩ Ω) E₀ᶜ =
        nonlocalInteraction s (E₀ ∩ Ω) (E₀ᶜ ∩ Ω) + nonlocalInteraction s (E₀ ∩ Ω) (E₀ᶜ \ Ω) := by
    conv_lhs => rhs; rw [h2]
    exact nonlocalInteraction_disjoint_union_right s (E₀ ∩ Ω) (hE₀.compl.diff hΩ) hd2.aedisjoint
  rw [fractionalPerimeter_def, fractionalPerimeter_def, compl_compl, hL, hR,
    nonlocalInteraction_comm s (E₀ᶜ ∩ Ω) (E₀ ∩ Ω),
    nonlocalInteraction_comm s (E₀ᶜ ∩ Ω) (E₀ \ Ω),
    nonlocalInteraction_comm s (E₀ᶜ \ Ω) (E₀ ∩ Ω)]
  abel

@[simp]
theorem fractionalPerimeter_empty (s : ℝ) (Ω : Set E) :
    fractionalPerimeter s ∅ Ω = 0 := by
  simp [fractionalPerimeter_def]

@[simp]
theorem fractionalPerimeter_univ (s : ℝ) (Ω : Set E) :
    fractionalPerimeter s Set.univ Ω = 0 := by
  simp [fractionalPerimeter_def]

@[simp]
theorem fractionalPerimeter_domain_empty (s : ℝ) (E₀ : Set E) :
    fractionalPerimeter s E₀ ∅ = 0 := by
  simp [fractionalPerimeter_def]

/-- Monotonicity of `fractionalPerimeter` in the ambient domain `Ω`. -/
theorem fractionalPerimeter_mono_domain (s : ℝ) (E₀ : Set E) {Ω₁ Ω₂ : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ₁ : NullMeasurableSet Ω₁ volume) (hΩ : Ω₁ ⊆ Ω₂) :
    fractionalPerimeter s E₀ Ω₁ ≤ fractionalPerimeter s E₀ Ω₂ := by
  have hsplit₁ : E₀ ∩ Ω₂ = (E₀ ∩ Ω₁) ∪ (E₀ ∩ (Ω₂ \ Ω₁)) := by
    ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hxE, hx2⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨hxE, hx1⟩ ↦ ⟨hxE, hΩ hx1⟩) fun ⟨hxE, hx2, _⟩ ↦ ⟨hxE, hx2⟩⟩
    by_cases hx1 : x ∈ Ω₁ <;> [exact Or.inl ⟨hxE, hx1⟩; exact Or.inr ⟨hxE, hx2, hx1⟩]
  have hd₁ : Disjoint (E₀ ∩ Ω₁) (E₀ ∩ (Ω₂ \ Ω₁)) :=
    Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2.2 h1.2
  have hsplit₂ : E₀ \ Ω₁ = (E₀ ∩ (Ω₂ \ Ω₁)) ∪ (E₀ \ Ω₂) := by
    ext x; simp only [mem_inter_iff, mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hxE, hx1⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨hxE, _, hx1⟩ ↦ ⟨hxE, hx1⟩)
        fun ⟨hxE, hx2⟩ ↦ ⟨hxE, fun h1 ↦ hx2 (hΩ h1)⟩⟩
    by_cases hx2 : x ∈ Ω₂ <;> [exact Or.inl ⟨hxE, hx2, hx1⟩; exact Or.inr ⟨hxE, hx2⟩]
  have hE₂ :
      nonlocalInteraction s (E₀ ∩ Ω₂) E₀ᶜ =
        nonlocalInteraction s (E₀ ∩ Ω₁) E₀ᶜ + nonlocalInteraction s (E₀ ∩ (Ω₂ \ Ω₁)) E₀ᶜ := by
    rw [hsplit₁, union_comm,
      nonlocalInteraction_disjoint_union_left s (hE₀.inter hΩ₁) hd₁.symm.aedisjoint, add_comm]
  have hE₁ :
      nonlocalInteraction s (E₀ \ Ω₁) (E₀ᶜ ∩ Ω₁) ≤
        nonlocalInteraction s (E₀ ∩ (Ω₂ \ Ω₁)) E₀ᶜ +
          nonlocalInteraction s (E₀ \ Ω₂) (E₀ᶜ ∩ Ω₂) := by
    calc
      nonlocalInteraction s (E₀ \ Ω₁) (E₀ᶜ ∩ Ω₁)
          = nonlocalInteraction s ((E₀ ∩ (Ω₂ \ Ω₁)) ∪ (E₀ \ Ω₂)) (E₀ᶜ ∩ Ω₁) := by rw [hsplit₂]
      _ ≤ nonlocalInteraction s (E₀ ∩ (Ω₂ \ Ω₁)) (E₀ᶜ ∩ Ω₁) +
            nonlocalInteraction s (E₀ \ Ω₂) (E₀ᶜ ∩ Ω₁) :=
            nonlocalInteraction_union_left s _ _ _
      _ ≤ nonlocalInteraction s (E₀ ∩ (Ω₂ \ Ω₁)) E₀ᶜ +
            nonlocalInteraction s (E₀ \ Ω₂) (E₀ᶜ ∩ Ω₂) := by
            gcongr
            · exact nonlocalInteraction_mono Subset.rfl inter_subset_left
            · exact nonlocalInteraction_mono Subset.rfl (inter_subset_inter_right E₀ᶜ hΩ)
  rw [fractionalPerimeter_def, fractionalPerimeter_def, hE₂]
  calc
    nonlocalInteraction s (E₀ ∩ Ω₁) E₀ᶜ + nonlocalInteraction s (E₀ \ Ω₁) (E₀ᶜ ∩ Ω₁)
        ≤ nonlocalInteraction s (E₀ ∩ Ω₁) E₀ᶜ +
            (nonlocalInteraction s (E₀ ∩ (Ω₂ \ Ω₁)) E₀ᶜ +
              nonlocalInteraction s (E₀ \ Ω₂) (E₀ᶜ ∩ Ω₂)) := by gcongr
    _ = (nonlocalInteraction s (E₀ ∩ Ω₁) E₀ᶜ + nonlocalInteraction s (E₀ ∩ (Ω₂ \ Ω₁)) E₀ᶜ) +
          nonlocalInteraction s (E₀ \ Ω₂) (E₀ᶜ ∩ Ω₂) := by abel

/-- Almost-everywhere set congruence for `fractionalPerimeter`. -/
theorem fractionalPerimeter_congr_ae (s : ℝ) {E₀ E₁ Ω₀ Ω₁ : Set E}
    (hE : E₀ =ᵐ[volume] E₁) (hΩ : Ω₀ =ᵐ[volume] Ω₁) :
    fractionalPerimeter s E₀ Ω₀ = fractionalPerimeter s E₁ Ω₁ := by
  have hEc : E₀ᶜ =ᵐ[volume] E₁ᶜ := hE.compl
  rw [fractionalPerimeter_def, fractionalPerimeter_def,
    nonlocalInteraction_congr_ae s (hE.inter hΩ) hEc,
    nonlocalInteraction_congr_ae s (hE.diff hΩ) (hEc.inter hΩ)]

/-- Translation invariance of `fractionalPerimeter`. -/
theorem fractionalPerimeter_preimage_addRight (s : ℝ) (v : E) (E₀ Ω : Set E) :
    fractionalPerimeter s ((· + v) ⁻¹' E₀) ((· + v) ⁻¹' Ω) =
      fractionalPerimeter s E₀ Ω := by
  rw [fractionalPerimeter_def, fractionalPerimeter_def, ← preimage_inter, ← preimage_compl,
    ← preimage_sdiff, ← preimage_inter, nonlocalInteraction_preimage_addRight,
    nonlocalInteraction_preimage_addRight]

/-- Positive scaling law for `fractionalPerimeter`:
`Per_s(r • E₀, r • Ω) = r ^ (dim E - s) * Per_s(E₀, Ω)` for `0 < r`. -/
theorem fractionalPerimeter_smul {s r : ℝ} (hr : 0 < r) (E₀ Ω : Set E) :
    fractionalPerimeter s ((r • ·) '' E₀) ((r • ·) '' Ω) =
      ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)) * fractionalPerimeter s E₀ Ω := by
  have hinj : Function.Injective (r • · : E → E) := smul_right_injective E hr.ne'
  have hsurj : Function.Surjective (r • · : E → E) := fun y ↦ ⟨r⁻¹ • y, smul_inv_smul₀ hr.ne' y⟩
  have hcompl (S : Set E) : ((r • ·) '' S)ᶜ = (r • ·) '' Sᶜ := by
    ext y
    rcases hsurj y with ⟨x, rfl⟩
    simp only [mem_compl_iff, mem_image]
    constructor
    · intro hx; exact ⟨x, fun h ↦ hx ⟨x, h, rfl⟩, rfl⟩
    · rintro ⟨z, hz, hzx⟩ ⟨w, hw, hwx⟩
      exact hz (hinj (hzx.trans hwx.symm) ▸ hw)
  rw [fractionalPerimeter_def, fractionalPerimeter_def, ← image_inter hinj,
    ← image_sdiff hinj, hcompl, ← image_inter hinj, nonlocalInteraction_smul hr,
    nonlocalInteraction_smul hr, mul_add]

/-- Every ball has finite fractional `s`-perimeter in any domain `Ω` when `s ∈ (0, 1)`. -/
theorem fractionalPerimeter_ball_lt_top {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {r : ℝ} (hr : 0 ≤ r) (Ω : Set E) :
    fractionalPerimeter s (ball (0 : E) r) Ω < ⊤ := by
  have hle : fractionalPerimeter s (ball (0 : E) r) Ω ≤
      nonlocalInteraction s (ball (0 : E) r) (ball (0 : E) r)ᶜ +
        nonlocalInteraction s (ball (0 : E) r) (ball (0 : E) r)ᶜ := by
    rw [fractionalPerimeter_def]
    gcongr
    · exact nonlocalInteraction_mono inter_subset_left Subset.rfl
    · exact nonlocalInteraction_mono Set.sdiff_subset inter_subset_left
  exact hle.trans_lt (ENNReal.add_lt_top.2
    ⟨nonlocalInteraction_ball_compl_ball_lt_top hs0 hs1 hr,
      nonlocalInteraction_ball_compl_ball_lt_top hs0 hs1 hr⟩)

/-- Exact `ℝ≥0∞`-valued difference identity (`eq::PerF_PerE`) for sets `E₀` and `F` agreeing
outside `Ω`, with `A⁻ := E₀ \ F` and `A⁺ := F \ E₀`. -/
theorem fractionalPerimeter_add_nonlocalInteraction_eq (s : ℝ) {E₀ F Ω : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hF : NullMeasurableSet F volume)
    (hΩ : NullMeasurableSet Ω volume) (hagree : F \ Ω = E₀ \ Ω) :
    fractionalPerimeter s F Ω +
        nonlocalInteraction s (E₀ \ F) E₀ᶜ +
        nonlocalInteraction s (F \ E₀) E₀ =
      fractionalPerimeter s E₀ Ω +
        nonlocalInteraction s (E₀ \ F) (E₀ \ (E₀ \ F)) +
        nonlocalInteraction s (F \ E₀) (E₀ᶜ \ (F \ E₀)) +
        2 * nonlocalInteraction s (E₀ \ F) (F \ E₀) := by
  set A_neg : Set E := E₀ \ F
  set A_pos : Set E := F \ E₀
  have hA_neg : NullMeasurableSet A_neg volume := hE₀.diff hF
  have hA_pos : NullMeasurableSet A_pos volume := hF.diff hE₀
  have hEΩ : E₀ ∩ Ω = (E₀ ∩ F ∩ Ω) ∪ A_neg := by
    ext x; simp only [A_neg, mem_inter_iff, mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hxE, hxΩ⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨⟨hxE, _⟩, hxΩ⟩ ↦ ⟨hxE, hxΩ⟩)
      fun ⟨hxE, hxF⟩ ↦ ⟨hxE, by_contra fun hxΩ ↦ hxF (hagree ▸ ⟨hxE, hxΩ⟩ : x ∈ F \ Ω).1⟩⟩
    by_cases hxF : x ∈ F
    · exact Or.inl ⟨⟨hxE, hxF⟩, hxΩ⟩
    · exact Or.inr ⟨hxE, hxF⟩
  have hd_EΩ : Disjoint (E₀ ∩ F ∩ Ω) A_neg := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1.2
  have hFΩ : F ∩ Ω = (E₀ ∩ F ∩ Ω) ∪ A_pos := by
    ext x; simp only [A_pos, mem_inter_iff, mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hxF, hxΩ⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨⟨_, hxF⟩, hxΩ⟩ ↦ ⟨hxF, hxΩ⟩)
      fun ⟨hxF, hxE⟩ ↦ ⟨hxF, by_contra fun hxΩ ↦ hxE (hagree.symm ▸ ⟨hxF, hxΩ⟩ : x ∈ E₀ \ Ω).1⟩⟩
    by_cases hxE : x ∈ E₀
    · exact Or.inl ⟨⟨hxE, hxF⟩, hxΩ⟩
    · exact Or.inr ⟨hxF, hxE⟩
  have hd_FΩ : Disjoint (E₀ ∩ F ∩ Ω) A_pos := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.1.1
  have hEcΩ : E₀ᶜ ∩ Ω = (E₀ᶜ ∩ Fᶜ ∩ Ω) ∪ A_pos := by
    ext x; simp only [A_pos, mem_inter_iff, mem_union, Set.mem_sdiff, mem_compl_iff]
    refine ⟨fun ⟨hxE, hxΩ⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨⟨hxE, _⟩, hxΩ⟩ ↦ ⟨hxE, hxΩ⟩)
      fun ⟨hxF, hxE⟩ ↦ ⟨hxE, by_contra fun hxΩ ↦ hxE (hagree.symm ▸ ⟨hxF, hxΩ⟩ : x ∈ E₀ \ Ω).1⟩⟩
    by_cases hxF : x ∈ F
    · exact Or.inr ⟨hxF, hxE⟩
    · exact Or.inl ⟨⟨hxE, hxF⟩, hxΩ⟩
  have hd_EcΩ : Disjoint (E₀ᶜ ∩ Fᶜ ∩ Ω) A_pos := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.1.2 h2.1
  have hFcΩ : Fᶜ ∩ Ω = (E₀ᶜ ∩ Fᶜ ∩ Ω) ∪ A_neg := by
    ext x; simp only [A_neg, mem_inter_iff, mem_union, Set.mem_sdiff, mem_compl_iff]
    refine ⟨fun ⟨hxF, hxΩ⟩ ↦ ?_, fun h ↦ h.elim (fun ⟨⟨_, hxF⟩, hxΩ⟩ ↦ ⟨hxF, hxΩ⟩)
      fun ⟨hxE, hxF⟩ ↦ ⟨hxF, by_contra fun hxΩ ↦ hxF (by
        have h' : x ∈ F \ Ω := hagree ▸ ⟨hxE, hxΩ⟩
        exact h'.1)⟩⟩
    by_cases hxE : x ∈ E₀
    · exact Or.inr ⟨hxE, hxF⟩
    · exact Or.inl ⟨⟨hxE, hxF⟩, hxΩ⟩
  have hd_FcΩ : Disjoint (E₀ᶜ ∩ Fᶜ ∩ Ω) A_neg := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.1.1 h2.1
  have hEc : E₀ᶜ = (E₀ᶜ \ A_pos) ∪ A_pos :=
    (Set.sdiff_union_of_subset (show A_pos ⊆ E₀ᶜ from fun _ hx ↦ hx.2)).symm
  have hd_Ec : Disjoint (E₀ᶜ \ A_pos) A_pos := disjoint_sdiff_self_left
  have hFc : Fᶜ = (E₀ᶜ \ A_pos) ∪ A_neg := by
    ext x; simp only [A_neg, A_pos, mem_union, Set.mem_sdiff, mem_compl_iff]
    refine ⟨fun hxF ↦ ?_,
      fun h ↦ h.elim (fun ⟨hxE, hxAp⟩ hxF' ↦ hxAp ⟨hxF', hxE⟩) fun ⟨_, hxF⟩ ↦ hxF⟩
    by_cases hxE : x ∈ E₀
    · exact Or.inr ⟨hxE, hxF⟩
    · exact Or.inl ⟨hxE, fun h ↦ hxF h.1⟩
  have hd_Fc : Disjoint (E₀ᶜ \ A_pos) A_neg := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.1 h2.1
  have hE_split : E₀ = (E₀ \ A_neg) ∪ A_neg := (Set.sdiff_union_of_subset Set.sdiff_subset).symm
  have hd_E_split : Disjoint (E₀ \ A_neg) A_neg := disjoint_sdiff_self_left
  have hE_An_split : E₀ \ A_neg = (E₀ ∩ F ∩ Ω) ∪ (E₀ \ Ω) := by
    ext x; simp only [A_neg, mem_inter_iff, mem_union, Set.mem_sdiff]
    refine ⟨fun ⟨hxE, hxAn⟩ ↦ ?_,
      fun h ↦ h.elim (fun ⟨⟨hxE, hxF⟩, _⟩ ↦ ⟨hxE, fun h ↦ h.2 hxF⟩)
        fun ⟨hxE, hxΩ⟩ ↦ ⟨hxE, fun h ↦ h.2 (by
          have h' : x ∈ F \ Ω := hagree ▸ ⟨hxE, hxΩ⟩
          exact h'.1)⟩⟩
    by_cases hxΩ : x ∈ Ω
    · exact Or.inl ⟨⟨hxE, by_contra fun h ↦ hxAn ⟨hxE, h⟩⟩, hxΩ⟩
    · exact Or.inr ⟨hxE, hxΩ⟩
  have hd_E_An : Disjoint (E₀ ∩ F ∩ Ω) (E₀ \ Ω) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hPerF :
      fractionalPerimeter s F Ω =
        nonlocalInteraction s (E₀ ∩ F ∩ Ω) (E₀ᶜ \ A_pos) +
        nonlocalInteraction s (E₀ ∩ F ∩ Ω) A_neg +
        nonlocalInteraction s A_pos (E₀ᶜ \ A_pos) +
        nonlocalInteraction s A_pos A_neg +
        nonlocalInteraction s (E₀ \ Ω) (E₀ᶜ ∩ Fᶜ ∩ Ω) +
        nonlocalInteraction s (E₀ \ Ω) A_neg := by
    rw [fractionalPerimeter_def, hFΩ, hagree]
    conv_lhs => lhs; rhs; rw [hFc]
    conv_lhs => rhs; rhs; rw [hFcΩ]
    rw [nonlocalInteraction_disjoint_union_left s hA_pos hd_FΩ.aedisjoint,
      nonlocalInteraction_disjoint_union_right s (E₀ ∩ F ∩ Ω) hA_neg hd_Fc.aedisjoint,
      nonlocalInteraction_disjoint_union_right s A_pos hA_neg hd_Fc.aedisjoint,
      nonlocalInteraction_disjoint_union_right s (E₀ \ Ω) hA_neg hd_FcΩ.aedisjoint]
    abel
  have hPerE :
      fractionalPerimeter s E₀ Ω =
        nonlocalInteraction s (E₀ ∩ F ∩ Ω) (E₀ᶜ \ A_pos) +
        nonlocalInteraction s (E₀ ∩ F ∩ Ω) A_pos +
        nonlocalInteraction s A_neg E₀ᶜ +
        nonlocalInteraction s (E₀ \ Ω) (E₀ᶜ ∩ Fᶜ ∩ Ω) +
        nonlocalInteraction s (E₀ \ Ω) A_pos := by
    rw [fractionalPerimeter_def, hEΩ,
      nonlocalInteraction_disjoint_union_left s hA_neg hd_EΩ.aedisjoint]
    conv_lhs => lhs; lhs; rhs; rw [hEc]
    conv_lhs => rhs; rhs; rw [hEcΩ]
    rw [nonlocalInteraction_disjoint_union_right s (E₀ ∩ F ∩ Ω) hA_pos hd_Ec.aedisjoint,
      nonlocalInteraction_disjoint_union_right s (E₀ \ Ω) hA_pos hd_EcΩ.aedisjoint]
    abel
  have hLAn :
      nonlocalInteraction s (E₀ ∩ F ∩ Ω) A_neg + nonlocalInteraction s (E₀ \ Ω) A_neg =
        nonlocalInteraction s A_neg (E₀ \ A_neg) := by
    rw [hE_An_split,
      nonlocalInteraction_disjoint_union_right s A_neg (hE₀.diff hΩ) hd_E_An.aedisjoint,
      nonlocalInteraction_comm s A_neg (E₀ ∩ F ∩ Ω), nonlocalInteraction_comm s A_neg (E₀ \ Ω)]
  have hLAp_E :
      nonlocalInteraction s (E₀ ∩ F ∩ Ω) A_pos + nonlocalInteraction s (E₀ \ Ω) A_pos +
          nonlocalInteraction s A_pos A_neg =
        nonlocalInteraction s A_pos E₀ := by
    have h1 :
        nonlocalInteraction s (E₀ ∩ F ∩ Ω) A_pos + nonlocalInteraction s (E₀ \ Ω) A_pos =
          nonlocalInteraction s A_pos (E₀ \ A_neg) := by
      rw [hE_An_split,
        nonlocalInteraction_disjoint_union_right s A_pos (hE₀.diff hΩ) hd_E_An.aedisjoint,
        nonlocalInteraction_comm s A_pos (E₀ ∩ F ∩ Ω), nonlocalInteraction_comm s A_pos (E₀ \ Ω)]
    rw [h1, ← nonlocalInteraction_disjoint_union_right s A_pos hA_neg hd_E_split.aedisjoint,
      ← hE_split]
  have hAp_An_comm : nonlocalInteraction s A_pos A_neg = nonlocalInteraction s A_neg A_pos :=
    nonlocalInteraction_comm s A_pos A_neg
  rw [hPerF, hPerE, two_mul, ← hLAn, ← hLAp_E, hAp_An_comm]
  abel

private theorem nonlocalInteraction_lt_top_of_subset_compl {s : ℝ} {E₀ Ω A : Set E}
    (hPer : fractionalPerimeter s E₀ Ω < ⊤) (hA : A ⊆ E₀ᶜ ∩ Ω) :
    nonlocalInteraction s A E₀ < ⊤ := by
  have hsplit : E₀ = (E₀ ∩ Ω) ∪ (E₀ \ Ω) := (Set.inter_union_sdiff E₀ Ω).symm
  have hle1 : nonlocalInteraction s E₀ A ≤
      nonlocalInteraction s (E₀ ∩ Ω) A + nonlocalInteraction s (E₀ \ Ω) A := by
    conv_lhs => rw [hsplit]
    exact nonlocalInteraction_union_left s _ _ _
  have hle2 : nonlocalInteraction s (E₀ ∩ Ω) A + nonlocalInteraction s (E₀ \ Ω) A ≤
      fractionalPerimeter s E₀ Ω := by
    rw [fractionalPerimeter_def]
    gcongr
    · exact nonlocalInteraction_mono Subset.rfl fun _ hx ↦ (hA hx).1
    · exact nonlocalInteraction_mono Subset.rfl fun _ hx ↦ hA hx
  exact ((nonlocalInteraction_comm s A E₀).trans_le (hle1.trans hle2)).trans_lt hPer

/-- Finite `ℝ`-valued difference formula (`eq::PerF_PerE`) for sets of finite fractional
`s`-perimeter agreeing outside `Ω`. -/
theorem toReal_fractionalPerimeter_sub_eq (s : ℝ) {E₀ F Ω : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hF : NullMeasurableSet F volume)
    (hΩ : NullMeasurableSet Ω volume) (hagree : F \ Ω = E₀ \ Ω)
    (hPerE : fractionalPerimeter s E₀ Ω < ⊤) (hPerF : fractionalPerimeter s F Ω < ⊤) :
    (fractionalPerimeter s F Ω).toReal - (fractionalPerimeter s E₀ Ω).toReal =
      ((nonlocalInteraction s (E₀ \ F) (E₀ \ (E₀ \ F))).toReal -
          (nonlocalInteraction s (E₀ \ F) E₀ᶜ).toReal) -
        ((nonlocalInteraction s (F \ E₀) E₀).toReal -
          (nonlocalInteraction s (F \ E₀) (E₀ᶜ \ (F \ E₀))).toReal) +
        2 * (nonlocalInteraction s (E₀ \ F) (F \ E₀)).toReal := by
  set A_neg : Set E := E₀ \ F
  set A_pos : Set E := F \ E₀
  have hAn_sub_Ω : A_neg ⊆ Ω := sdiff_subset_of_sdiff_eq hagree
  have hAp_sub_Ω : A_pos ⊆ Ω := sdiff_subset_of_sdiff_eq hagree.symm
  have hAn_Ec : nonlocalInteraction s A_neg E₀ᶜ < ⊤ :=
    (nonlocalInteraction_mono (show A_neg ⊆ E₀ ∩ Ω from fun _ hx ↦ ⟨hx.1, hAn_sub_Ω hx⟩)
      Subset.rfl).trans_lt (le_self_add.trans_lt hPerE)
  have hAp_E : nonlocalInteraction s A_pos E₀ < ⊤ :=
    nonlocalInteraction_lt_top_of_subset_compl hPerE fun _ hx ↦ ⟨hx.2, hAp_sub_Ω hx⟩
  have hAn_E : nonlocalInteraction s A_neg (E₀ \ A_neg) < ⊤ :=
    (nonlocalInteraction_mono Subset.rfl
      (show E₀ \ A_neg ⊆ F from fun _ hx ↦ by_contra fun hxF ↦ hx.2 ⟨hx.1, hxF⟩)).trans_lt
      (nonlocalInteraction_lt_top_of_subset_compl hPerF fun _ hx ↦ ⟨hx.2, hAn_sub_Ω hx⟩)
  have hAp_Ec : nonlocalInteraction s A_pos (E₀ᶜ \ A_pos) < ⊤ :=
    (nonlocalInteraction_mono (show A_pos ⊆ F ∩ Ω from fun _ hx ↦ ⟨hx.1, hAp_sub_Ω hx⟩)
      (show E₀ᶜ \ A_pos ⊆ Fᶜ from fun _ ⟨hxEc, hxAp⟩ hxF ↦ hxAp ⟨hxF, hxEc⟩)).trans_lt
      (le_self_add.trans_lt hPerF)
  have hAn_Ap : nonlocalInteraction s A_neg A_pos < ⊤ :=
    (nonlocalInteraction_comm s A_neg A_pos).trans_lt
      ((nonlocalInteraction_mono (show A_pos ⊆ F ∩ Ω from fun _ hx ↦ ⟨hx.1, hAp_sub_Ω hx⟩)
        (show A_neg ⊆ Fᶜ from fun _ hx ↦ hx.2)).trans_lt (le_self_add.trans_lt hPerF))
  have hid := congrArg ENNReal.toReal
    (fractionalPerimeter_add_nonlocalInteraction_eq s hE₀ hF hΩ hagree)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hPerF.ne, hAn_Ec.ne⟩) hAp_E.ne,
    ENNReal.toReal_add hPerF.ne hAn_Ec.ne,
    ENNReal.toReal_add
      (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨hPerE.ne, hAn_E.ne⟩, hAp_Ec.ne⟩)
      (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hAn_Ap.ne),
    ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨hPerE.ne, hAn_E.ne⟩) hAp_Ec.ne,
    ENNReal.toReal_add hPerE.ne hAn_E.ne, ENNReal.toReal_mul] at hid
  simp only [ENNReal.toReal_ofNat] at hid
  linarith

end FractionalPerimeter

/-! ### Gagliardo ball energy bridge -/

section GagliardoBridge

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The localized Gagliardo seminorm contribution `J_Ω(u)` in `Ω`, matching `defjeir`. -/
def fractionalGagliardoBall (s : ℝ) (Ω : Set E) (u : E → ℝ) : ℝ≥0∞ :=
  (∫⁻ x in Ω, ∫⁻ y in Ω,
      (ENNReal.ofReal |u x - u y|) ^ 2 *
        (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) +
    2 * ∫⁻ x in Ω, ∫⁻ y in Ωᶜ,
      (ENNReal.ofReal |u x - u y|) ^ 2 *
        (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)

theorem fractionalGagliardoBall_def (s : ℝ) (Ω : Set E) (u : E → ℝ) :
    fractionalGagliardoBall s Ω u =
      (∫⁻ x in Ω, ∫⁻ y in Ω,
          (ENNReal.ofReal |u x - u y|) ^ 2 *
            (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) +
        2 * ∫⁻ x in Ω, ∫⁻ y in Ωᶜ,
          (ENNReal.ofReal |u x - u y|) ^ 2 *
            (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) :=
  rfl

private theorem setLIntegral_gagliardo_split {s : ℝ} {E₀ A B : Set E}
    (hE₀ : NullMeasurableSet E₀ volume)
    (hA : NullMeasurableSet A volume) (hB : NullMeasurableSet B volume)
    [DecidablePred (· ∈ E₀)] :
    (∫⁻ x in A, ∫⁻ y in B,
        (ENNReal.ofReal |(if x ∈ E₀ then (1 : ℝ) else -1) -
            (if y ∈ E₀ then (1 : ℝ) else -1)|) ^ 2 *
          (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)) =
      4 * (nonlocalInteraction s (E₀ ∩ A) (E₀ᶜ ∩ B) +
          nonlocalInteraction s (E₀ᶜ ∩ A) (E₀ ∩ B)) := by
  let G : E → E → ℝ≥0∞ := fun x y ↦
    (ENNReal.ofReal |(if x ∈ E₀ then (1 : ℝ) else -1) -
        (if y ∈ E₀ then (1 : ℝ) else -1)|) ^ 2 *
      (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  have hBsplit : B = (E₀ ∩ B) ∪ (E₀ᶜ ∩ B) := by
    ext y; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
  have hAsplit : A = (E₀ ∩ A) ∪ (E₀ᶜ ∩ A) := by
    ext x; simp only [mem_union, mem_inter_iff, mem_compl_iff]; tauto
  have hdB : Disjoint (E₀ ∩ B) (E₀ᶜ ∩ B) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.1 h1.1
  have hdA : Disjoint (E₀ ∩ A) (E₀ᶜ ∩ A) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.1 h1.1
  have hB1 : NullMeasurableSet (E₀ ∩ B) volume := hE₀.inter hB
  have hB2 : NullMeasurableSet (E₀ᶜ ∩ B) volume := hE₀.compl.inter hB
  have hA2 : NullMeasurableSet (E₀ᶜ ∩ A) volume := hE₀.compl.inter hA
  have h4 : (ENNReal.ofReal 2) ^ 2 = 4 := by norm_num [ENNReal.ofReal_ofNat]
  have h_in_E (x : E) (hx : x ∈ E₀) : (∫⁻ y in B, G x y) =
      4 * ∫⁻ y in E₀ᶜ ∩ B, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
    have hae0 : ∀ᵐ y ∂(volume.restrict (E₀ ∩ B)), G x y = 0 := by
      filter_upwards [ae_restrict_mem₀ hB1] with y hy
      dsimp only [G]; rw [ite_eq_left hx, ite_eq_left hy.1]; simp
    have hae4 : ∀ᵐ y ∂(volume.restrict (E₀ᶜ ∩ B)),
        G x y = 4 * (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
      filter_upwards [ae_restrict_mem₀ hB2] with y hy
      dsimp only [G]
      rw [ite_eq_left hx, ite_eq_right hy.1, show |(1 : ℝ) - -1| = 2 by norm_num, h4]
    conv_lhs => rw [hBsplit]
    rw [Measure.restrict_union₀ hdB.aedisjoint hB2, lintegral_add_measure, lintegral_congr_ae hae0,
      lintegral_zero, zero_add, lintegral_congr_ae hae4,
      lintegral_const_mul' 4 _ ENNReal.ofNat_ne_top]
  have h_in_c (x : E) (hx : x ∈ E₀ᶜ) : (∫⁻ y in B, G x y) =
      4 * ∫⁻ y in E₀ ∩ B, (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
    have hae0 : ∀ᵐ y ∂(volume.restrict (E₀ᶜ ∩ B)), G x y = 0 := by
      filter_upwards [ae_restrict_mem₀ hB2] with y hy
      dsimp only [G]; rw [ite_eq_right hx, ite_eq_right hy.1]; simp
    have hae4 : ∀ᵐ y ∂(volume.restrict (E₀ ∩ B)),
        G x y = 4 * (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
      filter_upwards [ae_restrict_mem₀ hB1] with y hy
      dsimp only [G]
      rw [ite_eq_right hx, ite_eq_left hy.1, show |(-1 : ℝ) - 1| = 2 by norm_num, h4]
    conv_lhs => rw [hBsplit]
    rw [Measure.restrict_union₀ hdB.aedisjoint hB2, lintegral_add_measure, lintegral_congr_ae hae0,
      lintegral_zero, add_zero, lintegral_congr_ae hae4,
      lintegral_const_mul' 4 _ ENNReal.ofNat_ne_top]
  have hA1_eq : (∫⁻ x in E₀ ∩ A, ∫⁻ y in B, G x y) =
      4 * nonlocalInteraction s (E₀ ∩ A) (E₀ᶜ ∩ B) := by
    have hae : ∀ᵐ x ∂(volume.restrict (E₀ ∩ A)), (∫⁻ y in B, G x y) =
        4 * ∫⁻ y in E₀ᶜ ∩ B, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
      filter_upwards [ae_restrict_mem₀ (hE₀.inter hA)] with x hx
      rw [h_in_E x hx.1]; congr 2; ext y; rw [norm_sub_rev]
    rw [lintegral_congr_ae hae, lintegral_const_mul' 4 _ ENNReal.ofNat_ne_top,
      ← nonlocalInteraction_def, nonlocalInteraction_comm s (E₀ᶜ ∩ B) (E₀ ∩ A)]
  have hA2_eq : (∫⁻ x in E₀ᶜ ∩ A, ∫⁻ y in B, G x y) =
      4 * nonlocalInteraction s (E₀ᶜ ∩ A) (E₀ ∩ B) := by
    have hae : ∀ᵐ x ∂(volume.restrict (E₀ᶜ ∩ A)), (∫⁻ y in B, G x y) =
        4 * ∫⁻ y in E₀ ∩ B, (ENNReal.ofReal ‖y - x‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
      filter_upwards [ae_restrict_mem₀ hA2] with x hx
      rw [h_in_c x hx.1]; congr 2; ext y; rw [norm_sub_rev]
    rw [lintegral_congr_ae hae, lintegral_const_mul' 4 _ ENNReal.ofNat_ne_top,
      ← nonlocalInteraction_def, nonlocalInteraction_comm s (E₀ ∩ B) (E₀ᶜ ∩ A)]
  change (∫⁻ x in A, ∫⁻ y in B, G x y) = _
  conv_lhs => rw [hAsplit]
  rw [Measure.restrict_union₀ hdA.aedisjoint hA2, lintegral_add_measure, hA1_eq, hA2_eq, mul_add]

/-- Gagliardo ball energy of `χ_{E₀} - χ_{E₀ᶜ}` equals `8 * Per_s(E₀, Ω)` (`defjeir`). -/
theorem fractionalGagliardoBall_indicator_sub_compl (s : ℝ) {E₀ Ω : Set E}
    (hE₀ : NullMeasurableSet E₀ volume) (hΩ : NullMeasurableSet Ω volume)
    [DecidablePred (· ∈ E₀)] :
    fractionalGagliardoBall s Ω (fun x ↦ if x ∈ E₀ then (1 : ℝ) else -1) =
      8 * fractionalPerimeter s E₀ Ω := by
  rw [fractionalGagliardoBall_def,
    setLIntegral_gagliardo_split hE₀ hΩ hΩ,
    setLIntegral_gagliardo_split hE₀ hΩ hΩ.compl]
  have hinter : E₀ᶜ ∩ Ωᶜ = E₀ᶜ \ Ω := rfl
  have hinter2 : E₀ ∩ Ωᶜ = E₀ \ Ω := rfl
  rw [hinter, hinter2, nonlocalInteraction_comm s (E₀ᶜ ∩ Ω) (E₀ ∩ Ω),
    nonlocalInteraction_comm s (E₀ᶜ ∩ Ω) (E₀ \ Ω)]
  have h1 : E₀ᶜ = (E₀ᶜ ∩ Ω) ∪ (E₀ᶜ \ Ω) := (Set.inter_union_sdiff E₀ᶜ Ω).symm
  have hd : Disjoint (E₀ᶜ ∩ Ω) (E₀ᶜ \ Ω) := Set.disjoint_left.2 fun _ h1 h2 ↦ h2.2 h1.2
  have hsplit :
      nonlocalInteraction s (E₀ ∩ Ω) E₀ᶜ =
        nonlocalInteraction s (E₀ ∩ Ω) (E₀ᶜ ∩ Ω) + nonlocalInteraction s (E₀ ∩ Ω) (E₀ᶜ \ Ω) := by
    conv_lhs => rhs; rw [h1]
    exact nonlocalInteraction_disjoint_union_right s (E₀ ∩ Ω) (hE₀.compl.diff hΩ) hd.aedisjoint
  rw [fractionalPerimeter_def, hsplit]
  ring

end GagliardoBridge

/-! ### Fractional almost minimality, supersolutions, and subsolutions -/

section AlmostMinimal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A set `E₀` is a fractional `Λ`-almost minimizer for `Per_s(·, Ω)` in `Ω` (`def::almost_min`)
if `0 ≤ Λ`, `E₀` is null-measurable, `Per_s(E₀, Ω) < ⊤`, and for every null-measurable competitor
`F` agreeing with `E₀` outside `Ω`, `Per_s(E₀, Ω) ≤ Per_s(F, Ω) + Λ * volume (E₀ ∆ F)`. -/
def IsFractionalAlmostMinimalOn (s Λ : ℝ) (Ω E₀ : Set E) : Prop :=
  0 ≤ Λ ∧ NullMeasurableSet E₀ volume ∧ fractionalPerimeter s E₀ Ω < ⊤ ∧
    ∀ F : Set E, NullMeasurableSet F volume → F \ Ω = E₀ \ Ω →
      fractionalPerimeter s E₀ Ω ≤
        fractionalPerimeter s F Ω + ENNReal.ofReal Λ * volume (E₀ ∆ F)

/-- Local fractional `Λ`-almost minimality on arbitrary (possibly unbounded) domains `Ω`:
`E₀` is `Λ`-almost minimal in every bounded open subset `K ⊆ Ω` (`def::almost_min`). -/
def IsFractionalLocallyAlmostMinimal (s Λ : ℝ) (Ω E₀ : Set E) : Prop :=
  0 ≤ Λ ∧ NullMeasurableSet E₀ volume ∧
    ∀ K : Set E, IsOpen K → Bornology.IsBounded K → K ⊆ Ω →
      IsFractionalAlmostMinimalOn s Λ K E₀

/-- A fractional `s`-perimeter minimizer in `Ω` is a `0`-almost minimizer (`def::almost_min`). -/
def IsFractionalMinimizerOn (s : ℝ) (Ω E₀ : Set E) : Prop :=
  IsFractionalAlmostMinimalOn s 0 Ω E₀

theorem isFractionalMinimizerOn_iff (s : ℝ) (Ω E₀ : Set E) :
    IsFractionalMinimizerOn s Ω E₀ ↔
      NullMeasurableSet E₀ volume ∧ fractionalPerimeter s E₀ Ω < ⊤ ∧
        ∀ F : Set E, NullMeasurableSet F volume → F \ Ω = E₀ \ Ω →
          fractionalPerimeter s E₀ Ω ≤ fractionalPerimeter s F Ω := by
  simp [IsFractionalMinimizerOn, IsFractionalAlmostMinimalOn]

/-- The fractional `Λ`-supersolution property (`def::super_sub_sol`):
for every null-measurable `A ⊆ E₀ᶜ ∩ Ω`, `L(A, E₀) ≤ L(A, E₀ᶜ \ A) + Λ * volume A`. -/
def IsFractionalSupersol (s Λ : ℝ) (Ω E₀ : Set E) : Prop :=
  0 ≤ Λ ∧ ∀ A : Set E, NullMeasurableSet A volume → A ⊆ E₀ᶜ ∩ Ω →
    nonlocalInteraction s A E₀ ≤
      nonlocalInteraction s A (E₀ᶜ \ A) + ENNReal.ofReal Λ * volume A

/-- The fractional `Λ`-subsolution property (`def::super_sub_sol`):
for every null-measurable `A ⊆ E₀ ∩ Ω`, `L(A, E₀ᶜ) ≤ L(A, E₀ \ A) + Λ * volume A`. -/
def IsFractionalSubsol (s Λ : ℝ) (Ω E₀ : Set E) : Prop :=
  0 ≤ Λ ∧ ∀ A : Set E, NullMeasurableSet A volume → A ⊆ E₀ ∩ Ω →
    nonlocalInteraction s A E₀ᶜ ≤
      nonlocalInteraction s A (E₀ \ A) + ENNReal.ofReal Λ * volume A

/-- Equivalence between `Λ`-almost minimality and simultaneous `Λ`-supersolution and
`Λ`-subsolution properties (`lemma::almost_minimal_subsupersol`). -/
theorem isFractionalAlmostMinimalOn_iff_supersol_and_subsol (s Λ : ℝ) {Ω E₀ : Set E}
    (hΩ : NullMeasurableSet Ω volume) :
    IsFractionalAlmostMinimalOn s Λ Ω E₀ ↔
      NullMeasurableSet E₀ volume ∧ fractionalPerimeter s E₀ Ω < ⊤ ∧
        IsFractionalSupersol s Λ Ω E₀ ∧ IsFractionalSubsol s Λ Ω E₀ := by
  constructor
  · rintro ⟨hΛ, hE₀, hPer, hmin⟩
    refine ⟨hE₀, hPer, ⟨hΛ, fun A hA hAsub ↦ ?_⟩, ⟨hΛ, fun A hA hAsub ↦ ?_⟩⟩
    · let F := E₀ ∪ A
      have hagree : F \ Ω = E₀ \ Ω := by
        ext x; simp only [F, Set.mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hxΩ⟩ ↦ ⟨h.elim id fun hxA ↦ False.elim (hxΩ (hAsub hxA).2), hxΩ⟩,
          fun ⟨hxE, hxΩ⟩ ↦ ⟨Or.inl hxE, hxΩ⟩⟩
      have hsym : E₀ ∆ F = A := by
        ext x; simp only [F, mem_symmDiff, mem_union]
        exact ⟨fun h ↦ h.elim (fun ⟨hx, hn⟩ ↦ False.elim (hn (Or.inl hx)))
            (fun ⟨h, hx⟩ ↦ h.elim (fun hxE ↦ False.elim (hx hxE)) id),
          fun hxA ↦ Or.inr ⟨Or.inr hxA, (hAsub hxA).1⟩⟩
      have hEmF : E₀ \ F = ∅ := by
        ext x; simp only [F, Set.mem_sdiff, mem_union, mem_empty_iff_false, iff_false, not_and]
        exact fun hxE h ↦ h (Or.inl hxE)
      have hFmE : F \ E₀ = A := by
        ext x; simp only [F, Set.mem_sdiff, mem_union]
        exact ⟨fun ⟨h, hxE⟩ ↦ h.elim (fun h1 ↦ False.elim (hxE h1)) id,
          fun hxA ↦ ⟨Or.inr hxA, (hAsub hxA).1⟩⟩
      have hid := fractionalPerimeter_add_nonlocalInteraction_eq s hE₀ (hE₀.union hA) hΩ hagree
      rw [hEmF, hFmE, nonlocalInteraction_empty_left, nonlocalInteraction_empty_left,
        add_zero, add_zero, nonlocalInteraction_empty_left, mul_zero, add_zero] at hid
      have hadd := add_le_add_left (hmin F (hE₀.union hA) hagree) (nonlocalInteraction s A E₀)
      rw [hsym, add_right_comm, hid, add_assoc] at hadd
      exact ENNReal.le_of_add_le_add_left hPer.ne hadd
    · let F := E₀ \ A
      have hagree : F \ Ω = E₀ \ Ω := by
        ext x; simp only [F, Set.mem_sdiff]
        exact ⟨fun ⟨⟨hxE, _⟩, hxΩ⟩ ↦ ⟨hxE, hxΩ⟩,
          fun ⟨hxE, hxΩ⟩ ↦ ⟨⟨hxE, fun hxA ↦ hxΩ (hAsub hxA).2⟩, hxΩ⟩⟩
      have hsym : E₀ ∆ F = A := by
        ext x; simp only [F, mem_symmDiff, Set.mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun ⟨hxE, hn⟩ ↦ by_contra fun hxA ↦ hn ⟨hxE, hxA⟩)
            (fun ⟨⟨hxE, _⟩, hn⟩ ↦ False.elim (hn hxE)),
          fun hxA ↦ Or.inl ⟨(hAsub hxA).1, fun h ↦ h.2 hxA⟩⟩
      have hEmF : E₀ \ F = A := by
        ext x; simp only [F, Set.mem_sdiff]
        exact ⟨fun ⟨hxE, h⟩ ↦ by_contra fun hxA ↦ h ⟨hxE, hxA⟩,
          fun hxA ↦ ⟨(hAsub hxA).1, fun h ↦ h.2 hxA⟩⟩
      have hFmE : F \ E₀ = ∅ := by ext x; simp [F]
      have hid := fractionalPerimeter_add_nonlocalInteraction_eq s hE₀ (hE₀.diff hA) hΩ hagree
      rw [hEmF, hFmE, nonlocalInteraction_empty_left, add_zero,
        nonlocalInteraction_empty_left, add_zero, nonlocalInteraction_empty_right,
        mul_zero, add_zero] at hid
      have hadd := add_le_add_left (hmin F (hE₀.diff hA) hagree) (nonlocalInteraction s A E₀ᶜ)
      rw [hsym, add_right_comm, hid, add_assoc] at hadd
      exact ENNReal.le_of_add_le_add_left hPer.ne hadd
  · rintro ⟨hE₀, hPer, ⟨hΛ, hsup⟩, ⟨_, hsub⟩⟩
    refine ⟨hΛ, hE₀, hPer, fun F hF hagree ↦ ?_⟩
    set A_neg := E₀ \ F
    set A_pos := F \ E₀
    have hAn_sub : A_neg ⊆ E₀ ∩ Ω := fun _ hx ↦ ⟨hx.1, sdiff_subset_of_sdiff_eq hagree hx⟩
    have hAp_sub : A_pos ⊆ E₀ᶜ ∩ Ω := fun _ hx ↦ ⟨hx.2, sdiff_subset_of_sdiff_eq hagree.symm hx⟩
    have hdsym : Disjoint A_neg A_pos := Set.disjoint_left.2 fun _ h1 h2 ↦ h1.2 h2.1
    have hvol : volume (E₀ ∆ F) = volume A_neg + volume A_pos :=
      measure_union₀ (hF.diff hE₀) hdsym.aedisjoint
    have hid := fractionalPerimeter_add_nonlocalInteraction_eq s hE₀ hF hΩ hagree
    have h1 := hsub A_neg (hE₀.diff hF) hAn_sub
    have h2 := hsup A_pos (hF.diff hE₀) hAp_sub
    have hAn_Ec : nonlocalInteraction s A_neg E₀ᶜ < ⊤ :=
      (nonlocalInteraction_mono hAn_sub Subset.rfl).trans_lt (le_self_add.trans_lt hPer)
    have hAp_E : nonlocalInteraction s A_pos E₀ < ⊤ :=
      nonlocalInteraction_lt_top_of_subset_compl hPer hAp_sub
    have hsum :
        fractionalPerimeter s E₀ Ω +
            (nonlocalInteraction s A_neg E₀ᶜ + nonlocalInteraction s A_pos E₀) ≤
          fractionalPerimeter s E₀ Ω +
            (nonlocalInteraction s A_neg (E₀ \ A_neg) + ENNReal.ofReal Λ * volume A_neg +
              (nonlocalInteraction s A_pos (E₀ᶜ \ A_pos) + ENNReal.ofReal Λ * volume A_pos)) :=
      add_le_add le_rfl (add_le_add h1 h2)
    have hstep :
        (nonlocalInteraction s A_neg E₀ᶜ + nonlocalInteraction s A_pos E₀) +
            fractionalPerimeter s E₀ Ω ≤
          (nonlocalInteraction s A_neg E₀ᶜ + nonlocalInteraction s A_pos E₀) +
            (fractionalPerimeter s F Ω + ENNReal.ofReal Λ * volume (E₀ ∆ F)) := by
      calc
        (nonlocalInteraction s A_neg E₀ᶜ + nonlocalInteraction s A_pos E₀) +
            fractionalPerimeter s E₀ Ω
          ≤ fractionalPerimeter s E₀ Ω +
              (nonlocalInteraction s A_neg (E₀ \ A_neg) + ENNReal.ofReal Λ * volume A_neg +
                (nonlocalInteraction s A_pos (E₀ᶜ \ A_pos) + ENNReal.ofReal Λ * volume A_pos)) := by
            rw [add_comm]; exact hsum
        _ = (fractionalPerimeter s E₀ Ω + nonlocalInteraction s A_neg (E₀ \ A_neg) +
                nonlocalInteraction s A_pos (E₀ᶜ \ A_pos)) +
              ENNReal.ofReal Λ * volume (E₀ ∆ F) := by
            rw [hvol, mul_add]; abel
        _ ≤ (fractionalPerimeter s E₀ Ω + nonlocalInteraction s A_neg (E₀ \ A_neg) +
                nonlocalInteraction s A_pos (E₀ᶜ \ A_pos) +
                2 * nonlocalInteraction s A_neg A_pos) +
              ENNReal.ofReal Λ * volume (E₀ ∆ F) := by
            exact add_le_add le_self_add le_rfl
        _ = (nonlocalInteraction s A_neg E₀ᶜ + nonlocalInteraction s A_pos E₀) +
              (fractionalPerimeter s F Ω + ENNReal.ofReal Λ * volume (E₀ ∆ F)) := by
            rw [← hid]; abel
    exact ENNReal.le_of_add_le_add_left (ENNReal.add_ne_top.2 ⟨hAn_Ec.ne, hAp_E.ne⟩) hstep

/-- Complementation preserves fractional `Λ`-almost minimality. -/
theorem IsFractionalAlmostMinimalOn.compl {s Λ : ℝ} {Ω E₀ : Set E}
    (hΩ : NullMeasurableSet Ω volume) (h : IsFractionalAlmostMinimalOn s Λ Ω E₀) :
    IsFractionalAlmostMinimalOn s Λ Ω E₀ᶜ := by
  rw [isFractionalAlmostMinimalOn_iff_supersol_and_subsol s Λ hΩ] at h ⊢
  rcases h with ⟨hE₀, hPer, ⟨hΛ, hsup⟩, ⟨_, hsub⟩⟩
  refine ⟨hE₀.compl, by rwa [fractionalPerimeter_compl s hE₀ hΩ], ⟨hΛ, fun A hA hAsub ↦ ?_⟩,
    ⟨hΛ, fun A hA hAsub ↦ ?_⟩⟩
  · simpa [compl_compl] using hsub A hA (by simpa [compl_compl] using hAsub)
  · simpa [compl_compl] using hsup A hA (by simpa [compl_compl] using hAsub)

/-- Monotonicity of fractional `Λ`-almost minimality in the penalty parameter `Λ`. -/
theorem IsFractionalAlmostMinimalOn.mono_lambda {s Λ₁ Λ₂ : ℝ} {Ω E₀ : Set E}
    (hΛ : Λ₁ ≤ Λ₂) (h : IsFractionalAlmostMinimalOn s Λ₁ Ω E₀) :
    IsFractionalAlmostMinimalOn s Λ₂ Ω E₀ := by
  rcases h with ⟨hΛ₁, hE₀, hPer, hmin⟩
  refine ⟨hΛ₁.trans hΛ, hE₀, hPer, fun F hF hagree ↦ (hmin F hF hagree).trans ?_⟩
  gcongr

/-- Restriction of fractional `Λ`-almost minimality to a smaller domain `Ω₁ ⊆ Ω₂`. -/
theorem IsFractionalAlmostMinimalOn.mono_domain {s Λ : ℝ} {Ω₁ Ω₂ E₀ : Set E}
    (hΩ₁ : NullMeasurableSet Ω₁ volume) (hΩ₂ : NullMeasurableSet Ω₂ volume) (hΩ : Ω₁ ⊆ Ω₂)
    (h : IsFractionalAlmostMinimalOn s Λ Ω₂ E₀) :
    IsFractionalAlmostMinimalOn s Λ Ω₁ E₀ := by
  rw [isFractionalAlmostMinimalOn_iff_supersol_and_subsol s Λ hΩ₂] at h
  rcases h with ⟨hE₀, hPer, ⟨hΛ, hsup⟩, ⟨_, hsub⟩⟩
  rw [isFractionalAlmostMinimalOn_iff_supersol_and_subsol s Λ hΩ₁]
  exact ⟨hE₀, (fractionalPerimeter_mono_domain s E₀ hE₀ hΩ₁ hΩ).trans_lt hPer,
    ⟨hΛ, fun A hA hAsub ↦ hsup A hA (hAsub.trans (inter_subset_inter_right _ hΩ))⟩,
    ⟨hΛ, fun A hA hAsub ↦ hsub A hA (hAsub.trans (inter_subset_inter_right _ hΩ))⟩⟩

/-- Almost-everywhere congruence preserves fractional `Λ`-almost minimality. -/
theorem IsFractionalAlmostMinimalOn.congr_ae {s Λ : ℝ} {Ω₀ Ω₁ E₀ E₁ : Set E}
    (hΩ₀ : NullMeasurableSet Ω₀ volume) (hΩ₁ : NullMeasurableSet Ω₁ volume)
    (hE₁ : NullMeasurableSet E₁ volume) (hE : E₀ =ᵐ[volume] E₁) (hΩ : Ω₀ =ᵐ[volume] Ω₁)
    (h : IsFractionalAlmostMinimalOn s Λ Ω₀ E₀) :
    IsFractionalAlmostMinimalOn s Λ Ω₁ E₁ := by
  rw [isFractionalAlmostMinimalOn_iff_supersol_and_subsol s Λ hΩ₀] at h
  rcases h with ⟨hE₀, hPer, ⟨hΛ, hsup⟩, ⟨_, hsub⟩⟩
  rw [isFractionalAlmostMinimalOn_iff_supersol_and_subsol s Λ hΩ₁]
  refine ⟨hE₁, by rwa [← fractionalPerimeter_congr_ae s hE hΩ], ⟨hΛ, fun A hA hAsub ↦ ?_⟩,
    ⟨hΛ, fun A hA hAsub ↦ ?_⟩⟩
  · let A' := A ∩ (E₀ᶜ ∩ Ω₀)
    have hA_ae : A' =ᵐ[volume] A := by
      filter_upwards [hE.compl.inter hΩ] with x hx
      simp only [A', mem_inter_iff]
      exact ⟨fun h ↦ h.1, fun hxA ↦ ⟨hxA, hx.mpr (hAsub hxA)⟩⟩
    have hEc_ae : E₀ᶜ \ A' =ᵐ[volume] E₁ᶜ \ A := by
      filter_upwards [hE.compl, hA_ae] with x hx1 hx2
      exact hx1.and hx2.not
    have h1 := hsup A' (hA.inter (hE₀.compl.inter hΩ₀)) inter_subset_right
    rwa [nonlocalInteraction_congr_ae s hA_ae hE,
      nonlocalInteraction_congr_ae s hA_ae hEc_ae, measure_congr hA_ae] at h1
  · let A' := A ∩ (E₀ ∩ Ω₀)
    have hA_ae : A' =ᵐ[volume] A := by
      filter_upwards [hE.inter hΩ] with x hx
      simp only [A', mem_inter_iff]
      exact ⟨fun h ↦ h.1, fun hxA ↦ ⟨hxA, hx.mpr (hAsub hxA)⟩⟩
    have hE_sdiff_ae : E₀ \ A' =ᵐ[volume] E₁ \ A := by
      filter_upwards [hE, hA_ae] with x hx1 hx2
      exact hx1.and hx2.not
    have h1 := hsub A' (hA.inter (hE₀.inter hΩ₀)) inter_subset_right
    rwa [nonlocalInteraction_congr_ae s hA_ae hE.compl,
      nonlocalInteraction_congr_ae s hA_ae hE_sdiff_ae, measure_congr hA_ae] at h1

/-- Translation invariance of fractional `Λ`-almost minimality. -/
theorem IsFractionalAlmostMinimalOn.preimage_addRight {s Λ : ℝ} (v : E) {Ω E₀ : Set E}
    (h : IsFractionalAlmostMinimalOn s Λ Ω E₀) :
    IsFractionalAlmostMinimalOn s Λ ((· + v) ⁻¹' Ω) ((· + v) ⁻¹' E₀) := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  have hpres := measurePreserving_add_right (volume : Measure E) v
  have hpres_neg := measurePreserving_add_right (volume : Measure E) (-v)
  have hE₀' : NullMeasurableSet ((· + v) ⁻¹' E₀) volume :=
    hE₀.preimage hpres.quasiMeasurePreserving
  refine ⟨hΛ, hE₀', by rwa [fractionalPerimeter_preimage_addRight], fun F hF hagree ↦ ?_⟩
  let F' : Set E := (· + -v) ⁻¹' F
  have hF' : NullMeasurableSet F' volume := hF.preimage hpres_neg.quasiMeasurePreserving
  have hpreF : (· + v) ⁻¹' F' = F := by ext x; simp [F']
  have hagree' : F' \ Ω = E₀ \ Ω := by
    ext x; simp only [F', Set.mem_sdiff, mem_preimage]
    have hx : x = (x + -v) + v := by abel
    constructor
    · rintro ⟨hxF, hxΩ⟩
      have h : x + -v ∈ F \ ((· + v) ⁻¹' Ω) := ⟨hxF, by simpa [mem_preimage, ← hx] using hxΩ⟩
      rw [hagree] at h
      exact ⟨by simpa [mem_preimage, ← hx] using h.1, hxΩ⟩
    · rintro ⟨hxE, hxΩ⟩
      have h : x + -v ∈ ((· + v) ⁻¹' E₀) \ ((· + v) ⁻¹' Ω) :=
        ⟨by simpa [mem_preimage, ← hx] using hxE, by simpa [mem_preimage, ← hx] using hxΩ⟩
      rw [← hagree] at h
      exact ⟨h.1, hxΩ⟩
  have hsym : ((· + v) ⁻¹' E₀) ∆ F = (· + v) ⁻¹' (E₀ ∆ F') := by rw [← hpreF]; ext x; simp
  have hvol : volume (((· + v) ⁻¹' E₀) ∆ F) = volume (E₀ ∆ F') := by
    rw [hsym, hpres.measure_preimage (hE₀.symmDiff hF')]
  rw [fractionalPerimeter_preimage_addRight, hvol, ← hpreF, fractionalPerimeter_preimage_addRight]
  exact hmin F' hF' hagree'

/-- Positive scaling law for fractional `Λ`-almost minimality:
if `E₀` is `Λ`-almost minimal in `Ω`, then `r • E₀` is `(r ^ (-s) * Λ)`-almost minimal
in `r • Ω` for `0 < r`. -/
theorem IsFractionalAlmostMinimalOn.smul {s Λ r : ℝ} (hr : 0 < r) {Ω E₀ : Set E}
    (h : IsFractionalAlmostMinimalOn s Λ Ω E₀) :
    IsFractionalAlmostMinimalOn s (r ^ (-s) * Λ) ((r • ·) '' Ω) ((r • ·) '' E₀) := by
  rcases h with ⟨hΛ, hE₀, hPer, hmin⟩
  have hinj : Function.Injective (r • · : E → E) := smul_right_injective E hr.ne'
  have himage_null {S : Set E} (hS : NullMeasurableSet S volume) :
      NullMeasurableSet ((r • ·) '' S) volume := by
    have h1 : (r • ·) '' S = (r⁻¹ • ·) ⁻¹' S := by
      ext y; simp only [mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ by subst hxy; simpa [smul_smul, hr.ne'] using hx,
        fun hy ↦ ⟨r⁻¹ • y, hy, by simp [smul_smul, hr.ne']⟩⟩
    have hqmp : QuasiMeasurePreserving (r⁻¹ • · : E → E) volume volume := by
      refine ⟨(Homeomorph.smulOfNeZero r⁻¹ (inv_ne_zero hr.ne')).measurable.aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul _ (inv_ne_zero hr.ne')]
      exact Measure.AbsolutelyContinuous.smul_left .rfl _
    rw [h1]; exact hS.preimage hqmp
  have hvol_image {S : Set E} (hS : NullMeasurableSet S volume) :
      volume ((r • ·) '' S) = ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume S := by
    rw [← setLIntegral_one ((r • ·) '' S), setLIntegral_smul hr S, setLIntegral_one]
  refine ⟨mul_nonneg (Real.rpow_nonneg hr.le _) hΛ, himage_null hE₀, ?_, fun F hF hagree ↦ ?_⟩
  · rw [fractionalPerimeter_smul hr]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPer
  · let F' : Set E := (r • ·) ⁻¹' F
    have hF' : NullMeasurableSet F' volume := by
      refine hF.preimage ⟨(Homeomorph.smulOfNeZero r hr.ne').measurable.aemeasurable, ?_⟩
      rw [Measure.map_addHaar_smul _ hr.ne']
      exact Measure.AbsolutelyContinuous.smul_left .rfl _
    have hFim : (r • ·) '' F' = F := by
      ext y; simp only [F', mem_image, mem_preimage]
      exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ hx,
        fun hy ↦ ⟨r⁻¹ • y, by simpa [smul_smul, hr.ne'] using hy, by simp [smul_smul, hr.ne']⟩⟩
    have hagree' : F' \ Ω = E₀ \ Ω := by
      ext x; simp only [F', Set.mem_sdiff, mem_preimage]
      constructor
      · rintro ⟨hxF, hxΩ⟩
        have h : r • x ∈ F \ ((r • ·) '' Ω) := ⟨hxF, fun ⟨z, hz, hzx⟩ ↦ hxΩ (hinj hzx ▸ hz)⟩
        rw [hagree] at h; rcases h.1 with ⟨z, hz, hzx⟩; exact ⟨hinj hzx ▸ hz, hxΩ⟩
      · rintro ⟨hxE, hxΩ⟩
        have h : r • x ∈ ((r • ·) '' E₀) \ ((r • ·) '' Ω) :=
          ⟨⟨x, hxE, rfl⟩, fun ⟨z, hz, hzx⟩ ↦ hxΩ (hinj hzx ▸ hz)⟩
        rw [← hagree] at h; exact ⟨h.1, hxΩ⟩
    have hsym : ((r • ·) '' E₀) ∆ F = (r • ·) '' (E₀ ∆ F') := by
      rw [← hFim, Set.image_symmDiff hinj]
    have hcoeff :
        ENNReal.ofReal (r ^ (-s)) * ENNReal.ofReal (r ^ Module.finrank ℝ E) =
          ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)) := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _),
        ← Real.rpow_natCast r (Module.finrank ℝ E), ← Real.rpow_add hr]
      congr 1; ring_nf
    have hrew :
        ENNReal.ofReal (r ^ (-s)) *
            (ENNReal.ofReal (r ^ Module.finrank ℝ E) * (ENNReal.ofReal Λ * volume (E₀ ∆ F'))) =
          ENNReal.ofReal (r ^ (-s) * Λ) *
            (ENNReal.ofReal (r ^ Module.finrank ℝ E) * volume (E₀ ∆ F')) := by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _)]; ring
    have h1 :
        ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)) * fractionalPerimeter s E₀ Ω ≤
          ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)) *
            (fractionalPerimeter s F' Ω + ENNReal.ofReal Λ * volume (E₀ ∆ F')) := by
      simpa only [mul_comm] using mul_le_mul_right (hmin F' hF' hagree')
        (ENNReal.ofReal (r ^ ((Module.finrank ℝ E : ℝ) - s)))
    rw [← fractionalPerimeter_smul hr, mul_add, ← fractionalPerimeter_smul hr, hFim,
      ← hcoeff, mul_assoc (ENNReal.ofReal (r ^ (-s))), hrew,
      ← hvol_image (hE₀.symmDiff hF'), ← hsym] at h1
    exact h1

end AlmostMinimal

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The empty set is a fractional `Λ`-almost minimizer in every domain `Ω` for any `Λ ≥ 0`. -/
theorem isFractionalAlmostMinimalOn_empty {s Λ : ℝ} (hΛ : 0 ≤ Λ) (Ω : Set E) :
    IsFractionalAlmostMinimalOn s Λ Ω ∅ :=
  ⟨hΛ, MeasurableSet.empty.nullMeasurableSet, by simp, fun _ _ _ ↦ by simp⟩

/-- The full space `Set.univ` is a fractional `Λ`-almost minimizer in every domain `Ω`
for any `Λ ≥ 0`. -/
theorem isFractionalAlmostMinimalOn_univ {s Λ : ℝ} (hΛ : 0 ≤ Λ) (Ω : Set E) :
    IsFractionalAlmostMinimalOn s Λ Ω Set.univ :=
  ⟨hΛ, MeasurableSet.univ.nullMeasurableSet, by simp, fun _ _ _ ↦ by simp⟩

private theorem nonlocalInteraction_pos_of_open_nonempty {s : ℝ} {A B : Set E}
    (hA : IsOpen A) (hAne : A.Nonempty) (hB : IsOpen B) (hBne : B.Nonempty)
    (hAbdd : Bornology.IsBounded A) (hBbdd : Bornology.IsBounded B)
    (hexp : 0 ≤ (Module.finrank ℝ E : ℝ) + s) :
    0 < nonlocalInteraction s A B := by
  rcases hAne with ⟨x₀, hx₀⟩
  obtain ⟨R, hR⟩ := (hAbdd.union hBbdd).subset_ball x₀
  let D : ℝ := max R 1
  have hDpos : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hdist_le : ∀ x ∈ A, ∀ y ∈ B, ‖x - y‖ ≤ 2 * D := fun x hx y hy ↦ by
    have hxD : dist x x₀ < D := lt_of_lt_of_le (mem_ball.1 (hR (Or.inl hx))) (le_max_left _ _)
    have hyD : dist y x₀ < D := lt_of_lt_of_le (mem_ball.1 (hR (Or.inr hy))) (le_max_left _ _)
    rw [← dist_eq_norm]
    linarith [dist_triangle_right x y x₀]
  let c : ℝ≥0∞ := (ENNReal.ofReal (2 * D))⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s)
  have hc_pos : c ≠ 0 := (ENNReal.rpow_pos
    (ENNReal.inv_pos.mpr ENNReal.ofReal_ne_top)
    (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (by positivity)).ne')).ne'
  have hvolA : 0 < volume A := hA.measure_pos volume ⟨x₀, hx₀⟩
  have hvolB : 0 < volume B := hB.measure_pos volume hBne
  have hle : c * volume A * volume B ≤ nonlocalInteraction s A B := by
    rw [nonlocalInteraction_def]
    calc
      c * volume A * volume B = ∫⁻ _ in B, c * volume A := (setLIntegral_const B _).symm
      _ = ∫⁻ _ in B, ∫⁻ _ in A, c := by simp_rw [setLIntegral_const A c]
      _ ≤ ∫⁻ y in B, ∫⁻ x in A,
            (ENNReal.ofReal ‖x - y‖)⁻¹ ^ ((Module.finrank ℝ E : ℝ) + s) := by
          refine setLIntegral_mono' hB.measurableSet fun y hy ↦ ?_
          refine setLIntegral_mono' hA.measurableSet fun x hx ↦ ?_
          refine ENNReal.rpow_le_rpow ?_ hexp
          exact ENNReal.inv_le_inv.mpr (ENNReal.ofReal_le_ofReal (hdist_le x hx y hy))
  exact lt_of_lt_of_le (ENNReal.mul_pos (ENNReal.mul_pos hc_pos hvolA.ne').ne' hvolB.ne') hle

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem ball_two_sdiff_ball_one_nonempty [Nontrivial E] :
    (ball (0 : E) 2 \ closedBall (0 : E) 1).Nonempty := by
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨((3 / 2) / ‖v‖) • v, ?_, ?_⟩
  · rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hvpos.ne']
    norm_num
  · rw [mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
      div_mul_cancel₀ _ hvpos.ne']
    norm_num

/-- On any nontrivial space `E` and for `0 < s`, the unit ball `ball 0 1` is not a
fractional `0`-minimizer in `ball 0 2` (by comparison with `∅`). -/
theorem not_isFractionalMinimizerOn_ball [Nontrivial E] {s : ℝ} (hs0 : 0 < s) :
    ¬ IsFractionalMinimizerOn s (ball (0 : E) 2) (ball (0 : E) 1) := by
  rw [isFractionalMinimizerOn_iff]
  rintro ⟨_, _, hmin⟩
  have hagree : (∅ : Set E) \ ball (0 : E) 2 = ball (0 : E) 1 \ ball (0 : E) 2 := by
    ext x
    simp only [Set.empty_sdiff, Set.mem_sdiff, mem_ball, dist_zero_right]
    exact ⟨False.elim, fun ⟨h1, h2⟩ ↦ h2 (by linarith)⟩
  have hcomp := hmin ∅ MeasurableSet.empty.nullMeasurableSet hagree
  rw [fractionalPerimeter_empty, nonpos_iff_eq_zero] at hcomp
  have hpos : 0 < nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 2 \ closedBall (0 : E) 1) :=
    nonlocalInteraction_pos_of_open_nonempty isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
      (isOpen_ball.sdiff isClosed_closedBall) ball_two_sdiff_ball_one_nonempty
      isBounded_ball (isBounded_ball.subset Set.sdiff_subset) (by positivity)
  have hle : nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 2 \ closedBall (0 : E) 1) ≤
      fractionalPerimeter s (ball (0 : E) 1) (ball (0 : E) 2) :=
    (nonlocalInteraction_mono (subset_inter Subset.rfl (ball_subset_ball (by norm_num)))
      (show ball (0 : E) 2 \ closedBall (0 : E) 1 ⊆ (ball (0 : E) 1)ᶜ from
        fun _ hx hmem ↦ hx.2 (ball_subset_closedBall hmem))).trans le_self_add
  exact (hpos.trans_le hle).ne' hcomp

/-- On any nontrivial space `E` and for `0 < s`, the unit ball `ball 0 1` fails the
fractional `0`-subsolution property in `ball 0 2`. -/
theorem not_isFractionalSubsol_ball_zero [Nontrivial E] {s : ℝ} (hs0 : 0 < s) :
    ¬ IsFractionalSubsol s 0 (ball (0 : E) 2) (ball (0 : E) 1) := by
  rintro ⟨_, hsub⟩
  have hle := hsub (ball (0 : E) 1) measurableSet_ball.nullMeasurableSet
    (subset_inter Subset.rfl (ball_subset_ball (by norm_num)))
  rw [sdiff_self, nonlocalInteraction_empty_right, ENNReal.ofReal_zero, zero_mul, add_zero,
    nonpos_iff_eq_zero] at hle
  have hpos : 0 < nonlocalInteraction s (ball (0 : E) 1) (ball (0 : E) 2 \ closedBall (0 : E) 1) :=
    nonlocalInteraction_pos_of_open_nonempty isOpen_ball ⟨0, mem_ball_self zero_lt_one⟩
      (isOpen_ball.sdiff isClosed_closedBall) ball_two_sdiff_ball_one_nonempty
      isBounded_ball (isBounded_ball.subset Set.sdiff_subset) (by positivity)
  have hsub2 : ball (0 : E) 2 \ closedBall (0 : E) 1 ⊆ (ball (0 : E) 1)ᶜ := fun _ hx hmem ↦
    hx.2 (ball_subset_closedBall hmem)
  exact (hpos.trans_le (nonlocalInteraction_mono Subset.rfl hsub2)).ne' hle

end Witnesses

end MeasureTheory

end

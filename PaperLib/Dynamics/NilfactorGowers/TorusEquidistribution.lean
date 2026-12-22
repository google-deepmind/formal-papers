module

public import PaperLib.Dynamics.NilfactorGowers.WeylDichotomy
public import Mathlib.MeasureTheory.Constructions.Pi
public import TauCeti.Analysis.Fourier.Fejer

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Interval

/-!
# Quantitative Torus Equidistribution, Fejér Kernels, and Skew-Product Measure Invariance

Under standard Lean axioms, harmonic analysis and measure theory on the $d$-dimensional unit cube
$(0, 1]^d$ and
torus $\mathbb{R}^d/\mathbb{Z}^d$:

* `AddCircle.unitCubeMeasure`: product Lebesgue probability measure on $(0, 1]^d$,
* `AddCircle.measurePreserving_lowerTriangularFract`: lower-triangular fractional-part
  skew-product maps $x_r \mapsto \{x_r + H_r(x_0, \dots, x_{r-1})\}$ preserve `unitCubeMeasure d`,
* `AddCircle.fejerWeight`, `AddCircle.fejerConv1D`, `AddCircle.fejerKernelMulti`,
  `AddCircle.fejerConvMulti`: explicit 1D and $d$-dimensional Fejér convolutions built on
  `TauCeti.fejerKernel` with rational-power Lipschitz approximation bounds,
* `AddCircle.torus_coord_dichotomy`: quantitative $d$-dimensional polynomial torus
  equidistribution dichotomy via $d$-dimensional Fejér approximation and
  `AddCircle.weyl_one_dim_dichotomy`.

## Main declarations

* `AddCircle.unitCubeMeasure`, `AddCircle.isProbabilityMeasure_unitCubeMeasure`,
  `AddCircle.measurePreserving_fract_add_Ioc`, `AddCircle.measurePreserving_lowerTriangularFract`,
  `AddCircle.integral_unitCubeMeasure_shift_periodic`,
  `AddCircle.integral_unitCubeMeasure_sub_periodic`,
  `AddCircle.integral_charExp_int_Ioc`, `AddCircle.integral_charExp_unitCube`.
* `AddCircle.fejerWeight`, `AddCircle.fejerConv1D`,
  `AddCircle.fejerKernelMulti`, `AddCircle.fejerConvMulti`,
  `AddCircle.fejerKernel_fourier`, `AddCircle.integral_fejerKernel`,
  `AddCircle.fejerKernel_le_tail`, `AddCircle.norm_fejerConv1D_sub_le`,
  `AddCircle.fejerConv1D_fourier`, `AddCircle.fejerConvMulti_fourier`,
  `AddCircle.norm_fejerConvMulti_sub_le`.
* `AddCircle.torus_coord_dichotomy`.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Real ENNReal Topology symmDiff

namespace AddCircle

/-! ### Section 1: Unit Cube Probability Measure and Skew-Product Invariance -/

/-- Product Lebesgue probability measure on the unit cube $(0, 1]^d \subset \mathbb{R}^d$. -/
noncomputable def unitCubeMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)

lemma unitCubeMeasure_def (d : ℕ) :
    unitCubeMeasure d =
      Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1) := rfl

private lemma isProbabilityMeasure_volume_Ioc :
    IsProbabilityMeasure ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ioc]⟩

/-- `unitCubeMeasure d` is a probability measure on `Fin d → ℝ`. -/
instance isProbabilityMeasure_unitCubeMeasure (d : ℕ) :
    IsProbabilityMeasure (unitCubeMeasure d) :=
  ⟨by simp [unitCubeMeasure_def, Measure.pi_univ, Real.volume_Ioc]⟩

private lemma volume_Ioc_eq_add_Ioo (a : ℝ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {A : Set ℝ} (hA : MeasurableSet A) :
    (volume : Measure ℝ) (Set.Ioc 0 1 ∩ A) =
      volume (Set.Ioo 0 a ∩ A) + volume (Set.Ioo a 1 ∩ A) := by
  have hdisj : Disjoint (Set.Ioo 0 a ∩ A) (Set.Ioo a 1 ∩ A) :=
    Disjoint.mono Set.inter_subset_left Set.inter_subset_left
      (Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1])
  have hinter : ((Set.Ioo 0 a ∪ Set.Ioo a 1) ∩ A : Set ℝ) =ᵐ[volume] Set.Ioc 0 1 ∩ A := by
    have hpair : (volume : Measure ℝ) ({a, 1} : Set ℝ) = 0 := by
      rw [Set.insert_eq]; exact measure_union_null (by simp) (by simp)
    rw [MeasureTheory.ae_eq_set]
    constructor
    · refine measure_mono_null (fun x hx ↦ ?_) hpair
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioc] at hx
      rcases hx with ⟨⟨h1 | h1, hA'⟩, h2⟩
      · exact absurd ⟨⟨h1.1, h1.2.le.trans ha1⟩, hA'⟩ h2
      · exact absurd ⟨⟨ha0.trans_lt h1.1, h1.2.le⟩, hA'⟩ h2
    · refine measure_mono_null (fun x hx ↦ ?_) hpair
      simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, Set.mem_Ioo, Set.mem_Ioc] at hx
      rcases hx with ⟨⟨h1, hA'⟩, h2⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      by_cases hxa : x = a
      · exact Or.inl hxa
      · by_cases hx1 : x = 1
        · exact Or.inr hx1
        · exfalso
          rcases lt_or_gt_of_ne hxa with hlt | hgt
          · exact h2 ⟨Or.inl ⟨h1.1, hlt⟩, hA'⟩
          · exact h2 ⟨Or.inr ⟨hgt, lt_of_le_of_ne h1.2 hx1⟩, hA'⟩
  rw [← measure_congr hinter, Set.union_inter_distrib_right]
  exact measure_union hdisj (measurableSet_Ioo.inter hA)

/-- Fractional-part translation $t \mapsto \{t + c\}$ preserves Lebesgue measure on $(0, 1]$. -/
theorem measurePreserving_fract_add_Ioc (c : ℝ) :
    MeasurePreserving (fun t : ℝ ↦ Int.fract (t + c))
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun t : ℝ ↦ Int.fract (t + c)) :=
    measurable_fract.comp (measurable_id.add measurable_const)
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.restrict_apply (hmeas hA), Measure.restrict_apply hA,
    Set.inter_comm _ (Set.Ioc 0 1), Set.inter_comm _ (Set.Ioc 0 1)]
  set a : ℝ := Int.fract c
  have ha0 : 0 ≤ a := Int.fract_nonneg c
  have ha1 : a < 1 := Int.fract_lt_one c
  have hfract_eq (t : ℝ) : Int.fract (t + c) = Int.fract (t + a) := by
    have hc : c = (⌊c⌋ : ℝ) + a := by dsimp only [a]; linarith [Int.fract_add_floor c]
    rw [hc, show t + ((⌊c⌋ : ℝ) + a) = (t + a) + (⌊c⌋ : ℝ) by ring, Int.fract_add_intCast]
  rw [volume_Ioc_eq_add_Ioo (1 - a) (by linarith) (by linarith) (hmeas hA),
    volume_Ioc_eq_add_Ioo a ha0 ha1.le hA, add_comm (volume (Set.Ioo 0 a ∩ A))]
  have h1 : Set.Ioo 0 (1 - a) ∩ (fun t ↦ Int.fract (t + c)) ⁻¹' A =
      (fun t ↦ t + a) ⁻¹' (Set.Ioo a 1 ∩ A) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, hmem⟩
      have hf : Int.fract (t + c) = t + a := by
        rw [hfract_eq, Int.fract_eq_self]; exact ⟨by linarith, by linarith⟩
      rw [hf] at hmem; exact ⟨⟨by linarith, by linarith⟩, hmem⟩
    · rintro ⟨⟨ht0, ht1⟩, hmem⟩
      have hf : Int.fract (t + c) = t + a := by
        rw [hfract_eq, Int.fract_eq_self]; exact ⟨by linarith, by linarith⟩
      exact ⟨⟨by linarith, by linarith⟩, by rwa [hf]⟩
  have h2 : Set.Ioo (1 - a) 1 ∩ (fun t ↦ Int.fract (t + c)) ⁻¹' A =
      (fun t ↦ t + (a - 1)) ⁻¹' (Set.Ioo 0 a ∩ A) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_Ioo, Set.mem_preimage]
    constructor
    · rintro ⟨⟨ht0, ht1⟩, hmem⟩
      have hf : Int.fract (t + c) = t + (a - 1) := by
        rw [hfract_eq, show t + a = (t + (a - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self]
        exact ⟨by linarith, by linarith⟩
      rw [hf] at hmem; exact ⟨⟨by linarith, by linarith⟩, hmem⟩
    · rintro ⟨⟨ht0, ht1⟩, hmem⟩
      have hf : Int.fract (t + c) = t + (a - 1) := by
        rw [hfract_eq, show t + a = (t + (a - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring,
          Int.fract_add_intCast, Int.fract_eq_self]
        exact ⟨by linarith, by linarith⟩
      exact ⟨⟨by linarith, by linarith⟩, by rwa [hf]⟩
  rw [h1, h2, MeasureTheory.measure_preimage_add_right volume a,
    MeasureTheory.measure_preimage_add_right volume (a - 1)]

/-- **Lower-Triangular Fractional-Part Skew-Product Measure Preservation**: any measurable map
$T : \mathbb{R}^d \to \mathbb{R}^d$ of the form $(Tx)_r = \{x_r + H_r(x_0, \dots, x_{r-1})\}$
preserves `unitCubeMeasure d`. -/
theorem measurePreserving_lowerTriangularFract :
    ∀ {d : ℕ} (H : (r : Fin d) → (Fin d → ℝ) → ℝ),
      (∀ r, Measurable (H r)) →
      (∀ (r : Fin d) (x y : Fin d → ℝ), (∀ j : Fin d, j < r → x j = y j) → H r x = H r y) →
      MeasurePreserving (fun x r ↦ Int.fract (x r + H r x))
        (unitCubeMeasure d) (unitCubeMeasure d)
  | 0, H, _, _ => by
    have hfun : (fun (x : Fin 0 → ℝ) (r : Fin 0) ↦ Int.fract (x r + H r x)) = id :=
      funext fun x ↦ funext fun r ↦ Fin.elim0 r
    rw [hfun]; exact MeasurePreserving.id _
  | d + 1, H, hH_meas, hH_dep => by
    let μ₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)
    have hμ₁_prob : IsProbabilityMeasure μ₁ := isProbabilityMeasure_volume_Ioc
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) (Fin.last d)
    have he : MeasurePreserving e (unitCubeMeasure (d + 1)) (μ₁.prod (unitCubeMeasure d)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μ₁) (Fin.last d)
    let embed : (Fin d → ℝ) → (Fin (d + 1) → ℝ) := fun y ↦ e.symm (0, y)
    have hembed_meas : Measurable embed :=
      e.symm.measurable.comp (measurable_const.prodMk measurable_id)
    have hembed_lt (y : Fin d → ℝ) (j : Fin d) : embed y j.castSucc = y j := by
      have := congrFun (congrArg Prod.snd (e.apply_symm_apply (0, y))) j
      simp [e, embed] at this ⊢
    let H_base : (j : Fin d) → (Fin d → ℝ) → ℝ := fun j y ↦ H j.castSucc (embed y)
    have hH_base_meas (j : Fin d) : Measurable (H_base j) := (hH_meas j.castSucc).comp hembed_meas
    have hH_base_dep (j : Fin d) (y₁ y₂ : Fin d → ℝ) (hy : ∀ i : Fin d, i < j → y₁ i = y₂ i) :
        H_base j y₁ = H_base j y₂ := by
      apply hH_dep j.castSucc (embed y₁) (embed y₂)
      intro k hk
      have hk_lt : k.val < d := lt_trans hk j.isLt
      let i : Fin d := ⟨k.val, hk_lt⟩
      have hk_eq : k = i.castSucc := Fin.ext rfl
      rw [hk_eq, hembed_lt, hembed_lt]
      exact hy i hk
    have ih := measurePreserving_lowerTriangularFract H_base hH_base_meas hH_base_dep
    let T : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) := fun x r ↦ Int.fract (x r + H r x)
    let T_base : (Fin d → ℝ) → Fin d → ℝ := fun y j ↦ Int.fract (y j + H_base j y)
    let h_last : (Fin d → ℝ) → ℝ := fun y ↦ H (Fin.last d) (embed y)
    have hh_last_meas : Measurable h_last := (hH_meas (Fin.last d)).comp hembed_meas
    let S : ℝ × (Fin d → ℝ) → ℝ × (Fin d → ℝ) :=
      fun p ↦ (Int.fract (p.1 + h_last p.2), T_base p.2)
    have hS_meas : Measurable S :=
      (measurable_fract.comp (measurable_fst.add (hh_last_meas.comp measurable_snd))).prodMk
        (ih.measurable.comp measurable_snd)
    have hT_eq : T = e.symm ∘ S ∘ e := by
      ext x r
      have he_snd (j : Fin d) : (e x).2 j = x j.castSucc := by simp [e, Fin.init]
      have hH_eq_last : H (Fin.last d) x = h_last (e x).2 := by
        apply hH_dep (Fin.last d) x (embed (e x).2)
        intro k hk
        let i : Fin d := ⟨k.val, hk⟩
        have hk_eq : k = i.castSucc := Fin.ext rfl
        rw [hk_eq, hembed_lt, he_snd]
      have hH_eq_cast (j : Fin d) : H j.castSucc x = H_base j (e x).2 := by
        apply hH_dep j.castSucc x (embed (e x).2)
        intro k hk
        have hk_lt : k.val < d := lt_trans hk j.isLt
        let i : Fin d := ⟨k.val, hk_lt⟩
        have hk_eq : k = i.castSucc := Fin.ext rfl
        rw [hk_eq, hembed_lt, he_snd]
      refine Fin.lastCases ?_ (fun j ↦ ?_) r
      · simp only [T, Function.comp_apply, S]
        have h1 : e.symm (Int.fract ((e x).1 + h_last (e x).2), T_base (e x).2) (Fin.last d) =
            Int.fract ((e x).1 + h_last (e x).2) := by
          simp [e]
        rw [h1, hH_eq_last]; simp [e]
      · simp only [T, Function.comp_apply, S]
        have h1 : e.symm (Int.fract ((e x).1 + h_last (e x).2), T_base (e x).2) j.castSucc =
            T_base (e x).2 j := by
          simp [e]
        rw [h1]; dsimp only [T_base]; rw [he_snd, hH_eq_cast]
    have hS_mp : MeasurePreserving S
        (μ₁.prod (unitCubeMeasure d)) (μ₁.prod (unitCubeMeasure d)) := by
      refine ⟨hS_meas, ?_⟩
      ext A hA
      rw [Measure.map_apply hS_meas hA]
      have h1 : (μ₁.prod (unitCubeMeasure d)) (S ⁻¹' A) =
          ∫⁻ p, A.indicator 1 (S p) ∂(μ₁.prod (unitCubeMeasure d)) := by
        have hind_eq : (fun p ↦ A.indicator (1 : ℝ × (Fin d → ℝ) → ℝ≥0∞) (S p)) =
            (S ⁻¹' A).indicator 1 := by
          ext p; by_cases hp : S p ∈ A <;> simp [hp]
        rw [hind_eq, lintegral_indicator (hS_meas hA)]; simp
      have h2 : (μ₁.prod (unitCubeMeasure d)) A =
          ∫⁻ p, A.indicator 1 p ∂(μ₁.prod (unitCubeMeasure d)) := by
        rw [lintegral_indicator hA]; simp
      rw [h1, h2]
      have hind_meas : Measurable (A.indicator (1 : ℝ × (Fin d → ℝ) → ℝ≥0∞)) :=
        measurable_const.indicator hA
      rw [lintegral_prod_symm (fun p ↦ A.indicator 1 (S p)) (hind_meas.comp hS_meas).aemeasurable,
        lintegral_prod_symm (fun p ↦ A.indicator 1 p) hind_meas.aemeasurable]
      have hinner (y : Fin d → ℝ) :
          ∫⁻ t, A.indicator 1 (S (t, y)) ∂μ₁ = ∫⁻ t, A.indicator 1 (t, T_base y) ∂μ₁ := by
        have hslice_meas : Measurable (fun t : ℝ ↦ A.indicator (1 : ℝ × (Fin d → ℝ) → ℝ≥0∞)
            (t, T_base y)) :=
          hind_meas.comp (measurable_id.prodMk measurable_const)
        exact (measurePreserving_fract_add_Ioc (h_last y)).lintegral_comp hslice_meas
      simp_rw [hinner]
      have houter_meas : Measurable (fun y : Fin d → ℝ ↦
          ∫⁻ t, A.indicator (1 : ℝ × (Fin d → ℝ) → ℝ≥0∞) (t, y) ∂μ₁) :=
        hind_meas.lintegral_prod_left'
      exact ih.lintegral_comp houter_meas
    change MeasurePreserving T (unitCubeMeasure (d + 1)) (unitCubeMeasure (d + 1))
    rw [hT_eq]
    exact (he.symm e).comp (hS_mp.comp he)

private lemma inter_Ioo_ae_eq_inter_Ioc (B : Set ℝ) :
    (B ∩ Set.Ioo (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] B ∩ Set.Ioc (0 : ℝ) 1 := by
  rw [MeasureTheory.ae_eq_set]
  constructor
  · refine measure_mono_null (fun x hx ↦ ?_) (by simp : (volume : Measure ℝ) ({1} : Set ℝ) = 0)
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc] at hx
    exact absurd ⟨hx.1.1, hx.1.2.1, hx.1.2.2.le⟩ hx.2
  · refine measure_mono_null (fun x hx ↦ ?_) (by simp : (volume : Measure ℝ) ({1} : Set ℝ) = 0)
    simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ioc] at hx
    simp only [Set.mem_singleton_iff]
    by_contra hx1; exact hx.2 ⟨hx.1.1, hx.1.2.1, lt_of_le_of_ne hx.1.2.2 hx1⟩

private lemma measurePreserving_one_sub_Ioc :
    MeasurePreserving (fun t : ℝ ↦ 1 - t)
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
      ((volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1)) := by
  have hmeas : Measurable (fun t : ℝ ↦ 1 - t) := measurable_const.sub measurable_id
  refine ⟨hmeas, ?_⟩
  ext A hA
  rw [Measure.map_apply hmeas hA, Measure.restrict_apply (hmeas hA), Measure.restrict_apply hA,
    ← measure_congr (inter_Ioo_ae_eq_inter_Ioc ((fun t : ℝ ↦ 1 - t) ⁻¹' A)),
    ← measure_congr (inter_Ioo_ae_eq_inter_Ioc A)]
  have hpre : (fun t : ℝ ↦ 1 - t) ⁻¹' A ∩ Set.Ioo 0 1 =
      (fun t : ℝ ↦ 1 - t) ⁻¹' (A ∩ Set.Ioo 0 1) := by
    ext t; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioo]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h1, by linarith, by linarith⟩
  rw [hpre]
  exact (Measure.measurePreserving_sub_left volume (1 : ℝ)).measure_preimage
    (hA.inter measurableSet_Ioo).nullMeasurableSet

private lemma measurePreserving_one_sub_cube (d : ℕ) :
    MeasurePreserving (fun x : Fin d → ℝ ↦ fun r ↦ 1 - x r)
      (unitCubeMeasure d) (unitCubeMeasure d) := by
  have hmeas : Measurable (fun x : Fin d → ℝ ↦ fun r ↦ 1 - x r) :=
    Measurable.of_eval fun r ↦ measurable_const.sub (measurable_pi_apply r)
  refine ⟨hmeas, ?_⟩
  rw [unitCubeMeasure_def]
  symm
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs)]
  have hpre : (fun x : Fin d → ℝ ↦ fun r ↦ 1 - x r) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun r ↦ (fun t : ℝ ↦ 1 - t) ⁻¹' (s r)) := by
    ext x; simp [Set.mem_pi]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  exact measurePreserving_one_sub_Ioc.measure_preimage (hs r).nullMeasurableSet

/-- Shift invariance of `unitCubeMeasure d` for $\mathbb{Z}^d$-periodic functions. -/
theorem integral_unitCubeMeasure_shift_periodic {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin d → ℝ) → E}
    (hf : AEStronglyMeasurable f (unitCubeMeasure d))
    (hper : ∀ x (k : Fin d → ℤ), f (fun r ↦ x r + (k r : ℝ)) = f x)
    (a : Fin d → ℝ) :
    ∫ x, f (fun r ↦ x r + a r) ∂unitCubeMeasure d = ∫ x, f x ∂unitCubeMeasure d := by
  have hmp := measurePreserving_lowerTriangularFract (d := d) (fun r _ ↦ a r)
    (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ rfl)
  have hfeq : (fun x : Fin d → ℝ ↦ f (fun r ↦ x r + a r)) =
      fun x ↦ f (fun r ↦ Int.fract (x r + a r)) := by
    ext x
    have harg : (fun r ↦ Int.fract (x r + a r)) =
        fun r ↦ (x r + a r) + ((-⌊x r + a r⌋ : ℤ) : ℝ) := by
      ext r; rw [Int.fract, Int.cast_neg]; ring
    rw [harg, hper]
  rw [hfeq]
  have hmap := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- Reflection-shift invariance of `unitCubeMeasure d` for $\mathbb{Z}^d$-periodic functions:
$\int_{(0,1]^d} f(x - t)\,dt = \int_{(0,1]^d} f(u)\,du$. -/
theorem integral_unitCubeMeasure_sub_periodic {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : (Fin d → ℝ) → E}
    (hf : AEStronglyMeasurable f (unitCubeMeasure d))
    (hper : ∀ x (k : Fin d → ℤ), f (fun r ↦ x r + (k r : ℝ)) = f x)
    (x : Fin d → ℝ) :
    ∫ t, f (fun r ↦ x r - t r) ∂unitCubeMeasure d = ∫ u, f u ∂unitCubeMeasure d := by
  have hmp1 := measurePreserving_one_sub_cube d
  have hmp2 := measurePreserving_lowerTriangularFract (d := d) (fun r _ ↦ x r - 1)
    (fun _ ↦ measurable_const) (fun _ _ _ _ ↦ rfl)
  have hmp := hmp2.comp hmp1
  have hfeq : (fun t : Fin d → ℝ ↦ f (fun r ↦ x r - t r)) =
      fun t ↦ f (fun r ↦ Int.fract ((1 - t r) + (x r - 1))) := by
    ext t
    have harg : (fun r ↦ Int.fract ((1 - t r) + (x r - 1))) =
        fun r ↦ (x r - t r) + ((-⌊x r - t r⌋ : ℤ) : ℝ) := by
      ext r; rw [show (1 - t r) + (x r - 1) = x r - t r by ring, Int.fract, Int.cast_neg]; ring
    rw [harg, hper]
  rw [hfeq]
  have hmap := integral_map hmp.measurable.aemeasurable (hmp.map_eq.symm ▸ hf)
  rw [hmp.map_eq] at hmap
  exact hmap.symm

/-- Character orthogonality on $(0, 1]$: $\int_0^1 e(k t)\,dt = \mathbf{1}_{k = 0}$ for
$k \in \mathbb{Z}$. -/
theorem integral_charExp_int_Ioc (k : ℤ) :
    ∫ t in Set.Ioc (0 : ℝ) 1, charExp (((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) =
      if k = 0 then 1 else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    rw [← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hrew : (fun t : ℝ ↦ charExp (((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ))) =
        fun t : ℝ ↦ Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (t : ℂ)) := by
      ext t; rw [charExp_def]; congr 1; push_cast; ring
    rw [hrew]
    have hc : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero)
        (Int.cast_ne_zero.mpr hk)
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    rw [integral_exp_mul_complex hc]
    have h1 : Complex.exp ((2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (1 : ℝ)) = 1 := by
      rw [show (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ)) * (1 : ℝ) =
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [h1, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

/-- Character orthogonality on `unitCubeMeasure d`:
$\int_{(0,1]^d} e(k \cdot x)\,dx = \mathbf{1}_{k = 0}$ for $k \in \mathbb{Z}^d$. -/
theorem integral_charExp_unitCube {d : ℕ} (k : Fin d → ℤ) :
    ∫ x, charExp ((∑ r : Fin d, (k r : ℝ) * x r : ℝ) : AddCircle (1 : ℝ)) ∂unitCubeMeasure d =
      if k = 0 then 1 else 0 := by
  have hprod : (fun x : Fin d → ℝ ↦
        charExp ((∑ r : Fin d, (k r : ℝ) * x r : ℝ) : AddCircle (1 : ℝ))) =
      fun x ↦ ∏ r : Fin d, charExp (((k r : ℝ) * x r : ℝ) : AddCircle (1 : ℝ)) := by
    ext x
    rw [QuotientAddGroup.mk_sum]
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp [charExp_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, charExp_add, ih]
  rw [hprod, unitCubeMeasure_def,
    integral_fintype_prod_eq_prod (f := fun (r : Fin d) (t : ℝ) ↦
      charExp (((k r : ℝ) * t : ℝ) : AddCircle (1 : ℝ)))]
  simp_rw [integral_charExp_int_Ioc]
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hex : ∃ r : Fin d, k r ≠ 0 := by
      by_contra hall; push Not at hall; exact hk (funext hall)
    obtain ⟨r, hr⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-! ### Section 2: 1D and Multi-Dimensional Fejér Kernels and Lipschitz Approximation -/

/-- Triangular Fejér Fourier weight $\max(0, 1 - |k|/K)$. -/
noncomputable def fejerWeight (K : ℕ) (k : ℤ) : ℝ :=
  max 0 (1 - (k.natAbs : ℝ) / (K : ℝ))

lemma fejerWeight_def (K : ℕ) (k : ℤ) :
    fejerWeight K k = max 0 (1 - (k.natAbs : ℝ) / (K : ℝ)) := rfl

@[simp]
theorem fejerWeight_zero (K : ℕ) : fejerWeight K 0 = 1 := by
  simp [fejerWeight_def]

@[simp]
theorem fejerWeight_neg (K : ℕ) (k : ℤ) : fejerWeight K (-k) = fejerWeight K k := by
  simp [fejerWeight_def]

theorem fejerWeight_nonneg (K : ℕ) (k : ℤ) : 0 ≤ fejerWeight K k :=
  le_max_left _ _

theorem fejerWeight_le_one (K : ℕ) (k : ℤ) : fejerWeight K k ≤ 1 := by
  rw [fejerWeight_def]; refine max_le (by norm_num) ?_
  have : 0 ≤ (k.natAbs : ℝ) / (K : ℝ) := by positivity
  linarith

private lemma fourier_one_eq_charExp (k : ℤ) (t : ℝ) :
    AddCircle.fourier (T := (1 : ℝ)) k (t : AddCircle (1 : ℝ)) =
      charExp (((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) := by
  rw [AddCircle.fourier_coe_apply, charExp_def]
  congr 1; push_cast; ring

/-- Exact Fourier expansion of the 1D Fejér kernel $F_K(t) = \sum_{|k| < K} (1 - |k|/K) e(k t)$. -/
theorem fejerKernel_fourier (K : ℕ) (hK : 1 ≤ K) (t : ℝ) :
    (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) : ℂ) =
      ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
        (fejerWeight K k : ℂ) * charExp (((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have hKne : (K : ℂ) ≠ 0 := by exact_mod_cast hKpos.ne'
  have hsum := TauCeti.sum_Icc_max_sub_abs_mul_fourier
    (T := (1 : ℝ)) (M := K) (K := K) le_rfl (t : AddCircle (1 : ℝ))
  have hsub : Finset.Ioo (-(K : ℤ)) (K : ℤ) ⊆ Finset.Icc (-(K : ℤ)) (K : ℤ) :=
    Finset.Ioo_subset_Icc_self
  have hrestrict :
      ∑ n ∈ Finset.Icc (-(K : ℤ)) (K : ℤ),
          ((max (0 : ℝ) ((K : ℝ) - |(n : ℝ)|) : ℝ) : ℂ) *
            AddCircle.fourier (T := (1 : ℝ)) n (t : AddCircle (1 : ℝ)) =
        ∑ n ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
          ((max (0 : ℝ) ((K : ℝ) - |(n : ℝ)|) : ℝ) : ℂ) *
            AddCircle.fourier (T := (1 : ℝ)) n (t : AddCircle (1 : ℝ)) := by
    refine (Finset.sum_subset hsub fun n hn hnot ↦ ?_).symm
    have hnb := Finset.mem_Icc.mp hn
    have hle : (K : ℝ) ≤ |(n : ℝ)| := by
      rw [Finset.mem_Ioo] at hnot
      have habs : n = -(K : ℤ) ∨ n = (K : ℤ) := by omega
      rcases habs with rfl | rfl <;> simp [abs_of_pos hKpos]
    simp [max_eq_left (sub_nonpos.mpr hle)]
  rw [hrestrict] at hsum
  apply mul_left_cancel₀ hKne
  rw [← hsum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, fourier_one_eq_charExp]
  congr 1
  have h1 : (K : ℝ) * fejerWeight K k = max (0 : ℝ) ((K : ℝ) - |(k : ℝ)|) := by
    rw [fejerWeight_def, mul_max_of_nonneg _ _ hKpos.le, mul_zero, mul_sub, mul_one,
      mul_div_cancel₀ _ hKpos.ne', Nat.cast_natAbs, Int.cast_abs]
  exact_mod_cast h1.symm

/-- Normalization of the 1D Fejér kernel: $\int_0^1 F_K(t)\,dt = 1$ for $K \ge 1$. -/
theorem integral_fejerKernel (K : ℕ) (hK : 1 ≤ K) :
    ∫ t in Set.Ioc (0 : ℝ) 1, TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) = 1 := by
  have hC : ∫ t in Set.Ioc (0 : ℝ) 1, (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) : ℂ) = 1 := by
    simp_rw [fejerKernel_fourier K hK]
    rw [integral_finsetSum]
    · simp_rw [integral_const_mul, integral_charExp_int_Ioc]
      have h0 : (0 : ℤ) ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ) := by
        simp only [Finset.mem_Ioo]; omega
      rw [Finset.sum_eq_single 0]
      · simp
      · intro k _ hk0; simp [hk0]
      · intro h0'; exact absurd h0 h0'
    · intro k _
      exact (continuous_const.mul (continuous_charExp.comp
        (continuous_quotient_mk'.comp (continuous_const.mul continuous_id)))).integrableOn_Ioc
  have hint : IntegrableOn (fun t : ℝ ↦ TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)))
      (Set.Ioc (0 : ℝ) 1) volume :=
    ((TauCeti.continuous_fejerKernel K).comp continuous_quotient_mk').integrableOn_Ioc
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  change ∫ t in Set.Ioc (0 : ℝ) 1,
    Complex.ofRealCLM (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ))) = 1 at hC
  rw [hcomm] at hC
  exact Complex.ofReal_injective (by simpa using hC)

/-- Tail bound for the 1D Fejér kernel: $F_K(t) \le \frac{1}{4 K \|t\|_{\mathbb{R}/\mathbb{Z}}^2}$
whenever $t \notin \mathbb{Z}$. -/
theorem fejerKernel_le_tail {K : ℕ} (hK : 1 ≤ K) {t : ℝ}
    (ht : (t : AddCircle (1 : ℝ)) ≠ 0) :
    TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) ≤
      1 / (4 * (K : ℝ) * ‖(t : AddCircle (1 : ℝ))‖ ^ 2) := by
  have hKpos : (0 : ℝ) < K := by positivity
  have htn_pos : 0 < ‖(t : AddCircle (1 : ℝ))‖ := norm_pos_iff.mpr ht
  have hf1 : AddCircle.fourier (T := (1 : ℝ)) 1 (t : AddCircle (1 : ℝ)) =
      charExp (t : AddCircle (1 : ℝ)) := by
    simpa using fourier_one_eq_charExp 1 t
  have hden : 4 * ‖(t : AddCircle (1 : ℝ))‖ ≤
      ‖AddCircle.fourier (T := (1 : ℝ)) 1 (t : AddCircle (1 : ℝ)) - 1‖ := by
    rw [hf1, norm_sub_rev]
    exact four_mul_norm_le_norm_one_sub_charExp (t : AddCircle (1 : ℝ))
  have hne : AddCircle.fourier (T := (1 : ℝ)) 1 (t : AddCircle (1 : ℝ)) ≠ 1 := fun h1 ↦ by
    rw [h1, sub_self, norm_zero] at hden
    linarith
  have hle := TauCeti.fejerKernel_le (T := (1 : ℝ)) K (t : AddCircle (1 : ℝ)) hne
  have hsq : (4 * ‖(t : AddCircle (1 : ℝ))‖) ^ 2 ≤
      ‖AddCircle.fourier (T := (1 : ℝ)) 1 (t : AddCircle (1 : ℝ)) - 1‖ ^ 2 :=
    pow_le_pow_left₀ (by positivity) hden 2
  calc TauCeti.fejerKernel K (t : AddCircle (1 : ℝ))
    _ ≤ (4 / (K : ℝ)) / ‖AddCircle.fourier (T := (1 : ℝ)) 1 (t : AddCircle (1 : ℝ)) - 1‖ ^ 2 := hle
    _ ≤ (4 / (K : ℝ)) / (4 * ‖(t : AddCircle (1 : ℝ))‖) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
    _ = 1 / (4 * (K : ℝ) * ‖(t : AddCircle (1 : ℝ))‖ ^ 2) := by
        field_simp [hKpos.ne', htn_pos.ne']

/-- One-dimensional Fejér convolution $(F_K * g)(x) = \int_0^1 F_K(t) g(x - t)\,dt$. -/
noncomputable def fejerConv1D (K : ℕ) (g : ℝ → ℂ) (x : ℝ) : ℂ :=
  ∫ t in Set.Ioc (0 : ℝ) 1, (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) : ℂ) * g (x - t)

lemma fejerConv1D_def (K : ℕ) (g : ℝ → ℂ) (x : ℝ) :
    fejerConv1D K g x =
      ∫ t in Set.Ioc (0 : ℝ) 1,
        (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) : ℂ) * g (x - t) := rfl

@[simp]
theorem fejerConv1D_zero_order (g : ℝ → ℂ) (x : ℝ) : fejerConv1D 0 g x = 0 := by
  simp [fejerConv1D_def, TauCeti.fejerKernel_zero]

private lemma integral_fejerKernel_mul_min_le {K : ℕ} (hK : 1 ≤ K) {B L η : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hη : 0 < η) :
    ∫ t in Set.Ioc (0 : ℝ) 1,
        TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) *
          min (2 * B) (L * ‖(t : AddCircle (1 : ℝ))‖) ≤
      L * η + B / (2 * (K : ℝ) * η ^ 2) := by
  have hpt (t : ℝ) :
      TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) *
          min (2 * B) (L * ‖(t : AddCircle (1 : ℝ))‖) ≤
        TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) * (L * η) + B / (2 * (K : ℝ) * η ^ 2) := by
    by_cases ht : ‖(t : AddCircle (1 : ℝ))‖ < η
    · have h1 : min (2 * B) (L * ‖(t : AddCircle (1 : ℝ))‖) ≤ L * η :=
        (min_le_right _ _).trans (mul_le_mul_of_nonneg_left ht.le hL)
      have h2 : TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) *
            min (2 * B) (L * ‖(t : AddCircle (1 : ℝ))‖) ≤
          TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) * (L * η) :=
        mul_le_mul_of_nonneg_left h1 (TauCeti.fejerKernel_nonneg K _)
      have h3 : 0 ≤ B / (2 * (K : ℝ) * η ^ 2) := by positivity
      linarith
    · push Not at ht
      have hne : (t : AddCircle (1 : ℝ)) ≠ 0 := by
        intro h0; rw [h0, norm_zero] at ht; linarith
      have htail := fejerKernel_le_tail hK hne
      have hsq : η ^ 2 ≤ ‖(t : AddCircle (1 : ℝ))‖ ^ 2 :=
        pow_le_pow_left₀ hη.le ht 2
      have hKpos : (0 : ℝ) < K := by positivity
      have hfk : TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) ≤ 1 / (4 * (K : ℝ) * η ^ 2) :=
        htail.trans (one_div_le_one_div_of_le (by positivity) (by gcongr))
      have h1 : TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) *
            min (2 * B) (L * ‖(t : AddCircle (1 : ℝ))‖) ≤
          (1 / (4 * (K : ℝ) * η ^ 2)) * (2 * B) :=
        mul_le_mul hfk (min_le_left _ _)
          (le_min (by positivity) (mul_nonneg hL (norm_nonneg _))) (by positivity)
      have h2 : (1 / (4 * (K : ℝ) * η ^ 2)) * (2 * B) = B / (2 * (K : ℝ) * η ^ 2) := by
        field_simp [hKpos.ne', hη.ne']; ring
      have h3 : 0 ≤ TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) * (L * η) :=
        mul_nonneg (TauCeti.fejerKernel_nonneg K _) (by positivity)
      linarith
  have hcont_fk : Continuous (fun t : ℝ ↦ TauCeti.fejerKernel K (t : AddCircle (1 : ℝ))) :=
    (TauCeti.continuous_fejerKernel K).comp continuous_quotient_mk'
  have hcont_lhs : Continuous (fun t : ℝ ↦
      TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) *
        min (2 * B) (L * ‖(t : AddCircle (1 : ℝ))‖)) :=
    hcont_fk.mul
      (continuous_const.min (continuous_const.mul (continuous_norm.comp continuous_quotient_mk')))
  have hcont_rhs : Continuous (fun t : ℝ ↦
      TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) * (L * η) + B / (2 * (K : ℝ) * η ^ 2)) :=
    (hcont_fk.mul continuous_const).add continuous_const
  calc ∫ t in Set.Ioc (0 : ℝ) 1,
        TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) *
          min (2 * B) (L * ‖(t : AddCircle (1 : ℝ))‖)
    _ ≤ ∫ t in Set.Ioc (0 : ℝ) 1,
          (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) * (L * η) +
            B / (2 * (K : ℝ) * η ^ 2)) :=
        setIntegral_mono_on hcont_lhs.integrableOn_Ioc hcont_rhs.integrableOn_Ioc
          measurableSet_Ioc (fun t _ ↦ hpt t)
    _ = (∫ t in Set.Ioc (0 : ℝ) 1, TauCeti.fejerKernel K (t : AddCircle (1 : ℝ))) * (L * η) +
          B / (2 * (K : ℝ) * η ^ 2) := by
        rw [integral_add
          (f := fun t : ℝ ↦ TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) * (L * η))
          (g := fun _ ↦ B / (2 * (K : ℝ) * η ^ 2))
          (hcont_fk.mul continuous_const).integrableOn_Ioc
          continuous_const.integrableOn_Ioc, integral_mul_const, setIntegral_const]
        simp
    _ = L * η + B / (2 * (K : ℝ) * η ^ 2) := by
        rw [integral_fejerKernel K hK, one_mul]

/-- 1D Fejér Lipschitz approximation bound: for a continuous $B$-bounded, $L$-Lipschitz
$1$-periodic observable $g$ and any $K \ge 1$, $\eta > 0$,
$\|(F_K * g)(x) - g(x)\| \le L\eta + \frac{B}{2 K \eta^2}$. -/
theorem norm_fejerConv1D_sub_le {K : ℕ} (hK : 1 ≤ K) {g : ℝ → ℂ} {B L η : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hη : 0 < η)
    (hg_cont : Continuous g)
    (hg_bdd : ∀ x, ‖g x‖ ≤ B)
    (hg_lip : ∀ x y, ‖g x - g y‖ ≤ L * ‖((x - y : ℝ) : AddCircle (1 : ℝ))‖)
    (x : ℝ) :
    ‖fejerConv1D K g x - g x‖ ≤ L * η + B / (2 * (K : ℝ) * η ^ 2) := by
  have hcont_fk : Continuous (fun t : ℝ ↦ TauCeti.fejerKernel K (t : AddCircle (1 : ℝ))) :=
    (TauCeti.continuous_fejerKernel K).comp continuous_quotient_mk'
  have h1 : g x = ∫ t in Set.Ioc (0 : ℝ) 1,
      (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) : ℂ) * g x := by
    rw [integral_mul_const]
    have hI : ∫ t in Set.Ioc (0 : ℝ) 1,
        (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) : ℂ) = 1 := by
      have hint : IntegrableOn (fun t : ℝ ↦ TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)))
          (Set.Ioc (0 : ℝ) 1) volume := hcont_fk.integrableOn_Ioc
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint
      change ∫ t in Set.Ioc (0 : ℝ) 1,
        Complex.ofRealCLM (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ))) = 1
      rw [hcomm, integral_fejerKernel K hK]; simp
    rw [hI, one_mul]
  have hint1 : IntegrableOn (fun t : ℝ ↦
      (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) : ℂ) * g (x - t)) (Set.Ioc (0 : ℝ) 1) :=
    ((Complex.continuous_ofReal.comp hcont_fk).mul
      (hg_cont.comp (continuous_const.sub continuous_id))).integrableOn_Ioc
  have hint2 : IntegrableOn (fun t : ℝ ↦
      (TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) : ℂ) * g x) (Set.Ioc (0 : ℝ) 1) :=
    ((Complex.continuous_ofReal.comp hcont_fk).mul continuous_const).integrableOn_Ioc
  rw [fejerConv1D_def, h1, ← integral_sub hint1 hint2]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hcont_n : Continuous (fun t : ℝ ↦
      ‖(TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) : ℂ) * (g (x - t) - g x)‖) :=
    ((Complex.continuous_ofReal.comp hcont_fk).mul
      ((hg_cont.comp (continuous_const.sub continuous_id)).sub continuous_const)).norm
  have hcont_m : Continuous (fun t : ℝ ↦
      TauCeti.fejerKernel K (t : AddCircle (1 : ℝ)) *
        min (2 * B) (L * ‖(t : AddCircle (1 : ℝ))‖)) :=
    hcont_fk.mul
      (continuous_const.min (continuous_const.mul (continuous_norm.comp continuous_quotient_mk')))
  refine (setIntegral_mono_on hcont_n.integrableOn_Ioc hcont_m.integrableOn_Ioc
    measurableSet_Ioc fun t _ ↦ ?_).trans (integral_fejerKernel_mul_min_le hK hB hL hη)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (TauCeti.fejerKernel_nonneg K _)]
  refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (TauCeti.fejerKernel_nonneg K _)
  · calc ‖g (x - t) - g x‖ ≤ ‖g (x - t)‖ + ‖g x‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hg_bdd _) (hg_bdd _)
      _ = 2 * B := by ring
  · refine (hg_lip (x - t) x).trans_eq ?_
    rw [show x - t - x = -t by ring, QuotientAddGroup.mk_neg, norm_neg]

/-- Fourier series expansion of the 1D Fejér convolution $F_K * g$ for continuous $1$-periodic
$g : \mathbb{R} \to \mathbb{C}$. -/
theorem fejerConv1D_fourier {K : ℕ} (hK : 1 ≤ K) {g : ℝ → ℂ}
    (hg_cont : Continuous g) (hg_per : ∀ x (k : ℤ), g (x + (k : ℝ)) = g x) (x : ℝ) :
    fejerConv1D K g x = ∑ k ∈ Finset.Ioo (-(K : ℤ)) (K : ℤ),
      (fejerWeight K k : ℂ) *
        (∫ u in Set.Ioc (0 : ℝ) 1,
          g u * charExp (((-(k : ℤ) : ℝ) * u : ℝ) : AddCircle (1 : ℝ))) *
        charExp (((k : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) := by
  rw [fejerConv1D_def]
  simp_rw [fejerKernel_fourier K hK, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_assoc, integral_const_mul]
    congr 1
    have hsplit (t : ℝ) :
        charExp (((k : ℝ) * t : ℝ) : AddCircle (1 : ℝ)) * g (x - t) =
          charExp (((k : ℝ) * x : ℝ) : AddCircle (1 : ℝ)) *
            (g (x - t) * charExp (((-(k : ℤ) : ℝ) * (x - t) : ℝ) : AddCircle (1 : ℝ))) := by
      rw [mul_comm (g (x - t)), ← mul_assoc, ← charExp_add, ← QuotientAddGroup.mk_add]
      congr 1; congr 1; congr 1; ring
    simp_rw [hsplit, integral_const_mul]
    rw [mul_comm (charExp _)]
    congr 1
    let h : (Fin 1 → ℝ) → ℂ := fun u ↦
      g (u 0) * charExp (((-(k : ℤ) : ℝ) * (u 0) : ℝ) : AddCircle (1 : ℝ))
    have hh_cont : Continuous h :=
      (hg_cont.comp (continuous_apply 0)).mul (continuous_charExp.comp
        (continuous_quotient_mk'.comp (continuous_const.mul (continuous_apply 0))))
    have hh_per (u : Fin 1 → ℝ) (m : Fin 1 → ℤ) : h (fun r ↦ u r + (m r : ℝ)) = h u := by
      dsimp only [h]; rw [hg_per (u 0) (m 0)]
      congr 1
      have harg : ((-(k : ℤ) : ℝ) * (u 0 + (m 0 : ℝ))) =
          ((-(k : ℤ) : ℝ) * u 0) + (((-(k : ℤ) * m 0 : ℤ) : ℝ)) := by push_cast; ring
      have hzero : (((-(k : ℤ) * m 0 : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.eq_iff_sub_mem]
        exact ⟨-(k * m 0), by simp [zsmul_eq_mul]⟩
      rw [harg, QuotientAddGroup.mk_add, hzero, add_zero]
    have hmp := measurePreserving_piUnique (X := fun _ : Fin 1 ↦ ℝ)
      (fun _ : Fin 1 ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
    have hsub := integral_unitCubeMeasure_sub_periodic hh_cont.aestronglyMeasurable hh_per
      (fun _ ↦ x)
    have hL : ∫ t, h (fun r ↦ (fun _ : Fin 1 ↦ x) r - t r) ∂unitCubeMeasure 1 =
        ∫ t in Set.Ioc (0 : ℝ) 1,
          g (x - t) * charExp (((-(k : ℤ) : ℝ) * (x - t) : ℝ) : AddCircle (1 : ℝ)) := by
      rw [unitCubeMeasure_def]
      exact hmp.integral_comp'
        (fun t : ℝ ↦ g (x - t) * charExp (((-(k : ℤ) : ℝ) * (x - t) : ℝ) : AddCircle (1 : ℝ)))
    have hR : ∫ u, h u ∂unitCubeMeasure 1 =
        ∫ u in Set.Ioc (0 : ℝ) 1,
          g u * charExp (((-(k : ℤ) : ℝ) * u : ℝ) : AddCircle (1 : ℝ)) := by
      rw [unitCubeMeasure_def]
      exact hmp.integral_comp'
        (fun u : ℝ ↦ g u * charExp (((-(k : ℤ) : ℝ) * u : ℝ) : AddCircle (1 : ℝ)))
    rw [← hL, ← hR, hsub]
  · intro k _
    exact ((continuous_const.mul (continuous_charExp.comp
      (continuous_quotient_mk'.comp (continuous_const.mul continuous_id)))).mul
      (hg_cont.comp (continuous_const.sub continuous_id))).integrableOn_Ioc

/-- Multi-dimensional product Fejér kernel $F_{d, K}(t) = \prod_{r=0}^{d-1} F_K(t_r)$. -/
noncomputable def fejerKernelMulti (d K : ℕ) (t : Fin d → ℝ) : ℝ :=
  ∏ r : Fin d, TauCeti.fejerKernel K (t r : AddCircle (1 : ℝ))

lemma fejerKernelMulti_def (d K : ℕ) (t : Fin d → ℝ) :
    fejerKernelMulti d K t = ∏ r : Fin d, TauCeti.fejerKernel K (t r : AddCircle (1 : ℝ)) := rfl

@[simp]
theorem fejerKernelMulti_zero_dim (K : ℕ) (t : Fin 0 → ℝ) : fejerKernelMulti 0 K t = 1 := by
  simp [fejerKernelMulti_def]

theorem fejerKernelMulti_nonneg (d K : ℕ) (t : Fin d → ℝ) : 0 ≤ fejerKernelMulti d K t :=
  Finset.prod_nonneg fun _ _ ↦ TauCeti.fejerKernel_nonneg K _

theorem continuous_fejerKernelMulti (d K : ℕ) : Continuous (fejerKernelMulti d K) :=
  continuous_finsetProd _ fun r _ ↦
    ((TauCeti.continuous_fejerKernel K).comp continuous_quotient_mk').comp (continuous_apply r)

theorem integral_fejerKernelMulti (d K : ℕ) (hK : 1 ≤ K) :
    ∫ t, fejerKernelMulti d K t ∂unitCubeMeasure d = 1 := by
  rw [unitCubeMeasure_def]
  simp_rw [fejerKernelMulti_def]
  rw [integral_fintype_prod_eq_prod
    (f := fun _ (u : ℝ) ↦ TauCeti.fejerKernel K (u : AddCircle (1 : ℝ)))]
  simp [integral_fejerKernel K hK]

/-- Multi-dimensional Fejér convolution
$(F_{d, K} * g)(x) = \int_{(0,1]^d} F_{d, K}(t) g(x - t)\,dt$. -/
noncomputable def fejerConvMulti (d K : ℕ) (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) : ℂ :=
  ∫ t, (fejerKernelMulti d K t : ℂ) * g (fun r ↦ x r - t r) ∂unitCubeMeasure d

lemma fejerConvMulti_def (d K : ℕ) (g : (Fin d → ℝ) → ℂ) (x : Fin d → ℝ) :
    fejerConvMulti d K g x =
      ∫ t, (fejerKernelMulti d K t : ℂ) * g (fun r ↦ x r - t r) ∂unitCubeMeasure d := rfl

private lemma min_sum_le_sum_min {ι : Type*} (s : Finset ι) {M : ℝ} (hM : 0 ≤ M)
    {a : ι → ℝ} (ha : ∀ i ∈ s, 0 ≤ a i) :
    min M (∑ i ∈ s, a i) ≤ ∑ i ∈ s, min M (a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hM]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hai : 0 ≤ a i := ha i (Finset.mem_insert_self i s)
    have hih := ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
    rcases le_total M (a i) with h1 | h1
    · have hsum_nn : 0 ≤ ∑ j ∈ s, min M (a j) :=
        Finset.sum_nonneg fun j hj ↦ le_min hM (ha j (Finset.mem_insert_of_mem hj))
      calc min M (a i + ∑ j ∈ s, a j) ≤ M := min_le_left _ _
        _ = min M (a i) := (min_eq_left h1).symm
        _ ≤ min M (a i) + ∑ j ∈ s, min M (a j) := le_add_of_nonneg_right hsum_nn
    · rw [min_eq_right h1]
      rcases le_total M (∑ j ∈ s, a j) with h2 | h2
      · calc min M (a i + ∑ j ∈ s, a j) ≤ M := min_le_left _ _
          _ = min M (∑ j ∈ s, a j) := (min_eq_left h2).symm
          _ ≤ ∑ j ∈ s, min M (a j) := hih
          _ ≤ a i + ∑ j ∈ s, min M (a j) := le_add_of_nonneg_left hai
      · rw [min_eq_right h2] at hih
        calc min M (a i + ∑ j ∈ s, a j) ≤ a i + ∑ j ∈ s, a j := min_le_right _ _
          _ ≤ a i + ∑ j ∈ s, min M (a j) := add_le_add le_rfl hih

private lemma integrable_unitCube_of_continuous {d : ℕ} {E : Type*} [NormedAddCommGroup E]
    {f : (Fin d → ℝ) → E} (hf : Continuous f) :
    Integrable f (unitCubeMeasure d) := by
  have hcomp : IsCompact (Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn hf.continuousOn
  refine Integrable.of_bound hf.aestronglyMeasurable (max C 0) ?_
  have hae : ∀ᵐ x ∂unitCubeMeasure d, x ∈ Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1 := by
    rw [ae_iff, unitCubeMeasure_def]
    have h1 : Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) = 1 := by
      rw [Measure.pi_pi]; simp [Real.volume_Ioc]
    have hmeas : MeasurableSet (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1) :=
      MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
    have hadd := measure_add_measure_compl (μ := unitCubeMeasure d) hmeas
    rw [unitCubeMeasure_def] at hadd
    rw [h1, show Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
      Set.univ = 1 from measure_univ (μ := unitCubeMeasure d)] at hadd
    have hcompl :
        Measure.pi (fun _ : Fin d ↦ (volume : Measure ℝ).restrict (Set.Ioc (0 : ℝ) 1))
          (Set.univ.pi fun _ : Fin d ↦ Set.Ioc (0 : ℝ) 1)ᶜ = 0 :=
      (ENNReal.add_left_inj (by norm_num : (1 : ℝ≥0∞) ≠ ∞)).mp
        (by rw [add_comm, hadd, zero_add])
    exact hcompl
  filter_upwards [hae] with x hx
  have hx' : x ∈ Set.univ.pi fun _ : Fin d ↦ Set.Icc (0 : ℝ) 1 := fun r hr ↦
    Set.Ioc_subset_Icc_self (hx r hr)
  exact (hC x hx').trans (le_max_left _ _)

/-- Multi-dimensional Fejér Lipschitz approximation bound:
$\|(F_{d, K} * g)(x) - g(x)\| \le d \left(L\eta + \frac{B}{2 K \eta^2}\right)$. -/
theorem norm_fejerConvMulti_sub_le {d K : ℕ} (hK : 1 ≤ K) {g : (Fin d → ℝ) → ℂ} {B L η : ℝ}
    (hB : 0 ≤ B) (hL : 0 ≤ L) (hη : 0 < η)
    (hg_cont : Continuous g)
    (hg_bdd : ∀ x, ‖g x‖ ≤ B)
    (hg_lip : ∀ x y, ‖g x - g y‖ ≤ L * ∑ r : Fin d, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖)
    (x : Fin d → ℝ) :
    ‖fejerConvMulti d K g x - g x‖ ≤ (d : ℝ) * (L * η + B / (2 * (K : ℝ) * η ^ 2)) := by
  have hgx : g x = ∫ t, (fejerKernelMulti d K t : ℂ) * g x ∂unitCubeMeasure d := by
    rw [integral_mul_const]
    have hI : ∫ t, (fejerKernelMulti d K t : ℂ) ∂unitCubeMeasure d = 1 := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm
        (integrable_unitCube_of_continuous (continuous_fejerKernelMulti d K))
      change ∫ t, Complex.ofRealCLM (fejerKernelMulti d K t) ∂unitCubeMeasure d = 1
      rw [hcomm, integral_fejerKernelMulti d K hK]; simp
    rw [hI, one_mul]
  have hsub_cont : Continuous (fun t : Fin d → ℝ ↦ fun r ↦ x r - t r) :=
    continuous_pi fun r ↦ continuous_const.sub (continuous_apply r)
  have hint1 : Integrable (fun t : Fin d → ℝ ↦
      (fejerKernelMulti d K t : ℂ) * g (fun r ↦ x r - t r)) (unitCubeMeasure d) :=
    integrable_unitCube_of_continuous ((Complex.continuous_ofReal.comp
      (continuous_fejerKernelMulti d K)).mul (hg_cont.comp hsub_cont))
  have hint2 : Integrable (fun t : Fin d → ℝ ↦
      (fejerKernelMulti d K t : ℂ) * g x) (unitCubeMeasure d) :=
    integrable_unitCube_of_continuous ((Complex.continuous_ofReal.comp
      (continuous_fejerKernelMulti d K)).mul continuous_const)
  rw [fejerConvMulti_def, hgx, ← integral_sub hint1 hint2]
  simp_rw [← mul_sub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt (t : Fin d → ℝ) :
      ‖(fejerKernelMulti d K t : ℂ) * (g (fun r ↦ x r - t r) - g x)‖ ≤
        ∑ r : Fin d, fejerKernelMulti d K t * min (2 * B) (L * ‖(t r : AddCircle (1 : ℝ))‖) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (fejerKernelMulti_nonneg d K t), ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (fejerKernelMulti_nonneg d K t)
    have hbd : ‖g (fun r ↦ x r - t r) - g x‖ ≤ 2 * B := by
      calc ‖g (fun r ↦ x r - t r) - g x‖ ≤ ‖g (fun r ↦ x r - t r)‖ + ‖g x‖ := norm_sub_le _ _
        _ ≤ B + B := add_le_add (hg_bdd _) (hg_bdd _)
        _ = 2 * B := by ring
    have hlp : ‖g (fun r ↦ x r - t r) - g x‖ ≤
        ∑ r : Fin d, L * ‖(t r : AddCircle (1 : ℝ))‖ := by
      rw [← Finset.mul_sum]
      refine (hg_lip (fun r ↦ x r - t r) x).trans_eq ?_
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [show x r - t r - x r = -t r by ring, QuotientAddGroup.mk_neg, norm_neg]
    exact (le_min hbd hlp).trans (min_sum_le_sum_min Finset.univ (by positivity)
      fun r _ ↦ mul_nonneg hL (norm_nonneg _))
  have hint_lhs : Integrable (fun t : Fin d → ℝ ↦
      ‖(fejerKernelMulti d K t : ℂ) * (g (fun r ↦ x r - t r) - g x)‖) (unitCubeMeasure d) :=
    integrable_unitCube_of_continuous (((Complex.continuous_ofReal.comp
      (continuous_fejerKernelMulti d K)).mul ((hg_cont.comp hsub_cont).sub continuous_const)).norm)
  have hint_term (r : Fin d) : Integrable (fun t : Fin d → ℝ ↦
      fejerKernelMulti d K t * min (2 * B) (L * ‖(t r : AddCircle (1 : ℝ))‖))
      (unitCubeMeasure d) :=
    integrable_unitCube_of_continuous ((continuous_fejerKernelMulti d K).mul
      (continuous_const.min (continuous_const.mul
        (continuous_norm.comp (continuous_quotient_mk'.comp (continuous_apply r))))))
  refine (integral_mono hint_lhs (integrable_finsetSum _ fun r _ ↦ hint_term r) hpt).trans ?_
  rw [integral_finsetSum _ fun r _ ↦ hint_term r]
  have heach (r : Fin d) :
      ∫ t, fejerKernelMulti d K t * min (2 * B) (L * ‖(t r : AddCircle (1 : ℝ))‖)
          ∂unitCubeMeasure d ≤
        L * η + B / (2 * (K : ℝ) * η ^ 2) := by
    classical
    let φ : Fin d → ℝ → ℝ := fun j u ↦
      if j = r then
        TauCeti.fejerKernel K (u : AddCircle (1 : ℝ)) * min (2 * B) (L * ‖(u : AddCircle (1 : ℝ))‖)
      else TauCeti.fejerKernel K (u : AddCircle (1 : ℝ))
    have hprod_eq (t : Fin d → ℝ) :
        fejerKernelMulti d K t * min (2 * B) (L * ‖(t r : AddCircle (1 : ℝ))‖) =
          ∏ j : Fin d, φ j (t j) := by
      rw [fejerKernelMulti_def, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
      have hrest :
          ∏ j ∈ Finset.univ.erase r, TauCeti.fejerKernel K (t j : AddCircle (1 : ℝ)) =
            ∏ j ∈ Finset.univ.erase r, φ j (t j) :=
        Finset.prod_congr rfl fun j hj ↦ by
          have hne : j ≠ r := (Finset.mem_erase.mp hj).1
          simp only [φ, hne, ↓reduceIte]
      rw [hrest]; simp only [φ, ↓reduceIte]; ring
    simp_rw [hprod_eq]
    rw [unitCubeMeasure_def, integral_fintype_prod_eq_prod (f := φ)]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r)]
    have hothers : ∏ j ∈ Finset.univ.erase r, ∫ u in Set.Ioc (0 : ℝ) 1, φ j u = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hne : j ≠ r := (Finset.mem_erase.mp hj).1
      simp only [φ, hne, ↓reduceIte]
      exact integral_fejerKernel K hK
    rw [hothers, mul_one]
    simp only [φ, ↓reduceIte]
    exact integral_fejerKernel_mul_min_le hK hB hL hη
  calc ∑ r : Fin d, ∫ t, fejerKernelMulti d K t *
          min (2 * B) (L * ‖(t r : AddCircle (1 : ℝ))‖) ∂unitCubeMeasure d
    _ ≤ ∑ _r : Fin d, (L * η + B / (2 * (K : ℝ) * η ^ 2)) :=
        Finset.sum_le_sum fun r _ ↦ heach r
    _ = (d : ℝ) * (L * η + B / (2 * (K : ℝ) * η ^ 2)) := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]

/-- Fourier series expansion of the multi-dimensional Fejér convolution $F_{d, K} * g$ for
continuous $\mathbb{Z}^d$-periodic $g : \mathbb{R}^d \to \mathbb{C}$. -/
theorem fejerConvMulti_fourier {d K : ℕ} (hK : 1 ≤ K) {g : (Fin d → ℝ) → ℂ}
    (hg_cont : Continuous g) (hg_per : ∀ x (k : Fin d → ℤ), g (fun r ↦ x r + (k r : ℝ)) = g x)
    (x : Fin d → ℝ) :
    fejerConvMulti d K g x =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Ioo (-(K : ℤ)) (K : ℤ)),
        (∏ r : Fin d, (fejerWeight K (k r) : ℂ)) *
          (∫ u, g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))
            ∂unitCubeMeasure d) *
          charExp ((∑ r : Fin d, (k r : ℝ) * x r : ℝ) : AddCircle (1 : ℝ)) := by
  have hker (t : Fin d → ℝ) :
      (fejerKernelMulti d K t : ℂ) =
        ∑ k ∈ Fintype.piFinset (fun _ : Fin d ↦ Finset.Ioo (-(K : ℤ)) (K : ℤ)),
          (∏ r : Fin d, (fejerWeight K (k r) : ℂ)) *
            charExp ((∑ r : Fin d, (k r : ℝ) * t r : ℝ) : AddCircle (1 : ℝ)) := by
    rw [fejerKernelMulti_def, Complex.ofReal_prod]
    simp_rw [fejerKernel_fourier K hK]
    rw [← Finset.sum_prod_piFinset]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [QuotientAddGroup.mk_sum]
    clear * -
    induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
    | empty => simp [charExp_zero]
    | cons a s ha ih => rw [Finset.sum_cons, Finset.prod_cons, charExp_add, ih]
  rw [fejerConvMulti_def]
  simp_rw [hker, Finset.sum_mul]
  have hsub_cont : Continuous (fun t : Fin d → ℝ ↦ fun r ↦ x r - t r) :=
    continuous_pi fun r ↦ continuous_const.sub (continuous_apply r)
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [mul_assoc, integral_const_mul]
    congr 1
    have hsplit (t : Fin d → ℝ) :
        charExp ((∑ r : Fin d, (k r : ℝ) * t r : ℝ) : AddCircle (1 : ℝ)) *
            g (fun r ↦ x r - t r) =
          charExp ((∑ r : Fin d, (k r : ℝ) * x r : ℝ) : AddCircle (1 : ℝ)) *
            (g (fun r ↦ x r - t r) *
              charExp ((∑ r : Fin d, (-(k r) : ℝ) * (x r - t r) : ℝ) : AddCircle (1 : ℝ))) := by
      rw [mul_comm (g _), ← mul_assoc, ← charExp_add, ← QuotientAddGroup.mk_add,
        ← Finset.sum_add_distrib]
      congr 1; congr 1; congr 1
      exact Finset.sum_congr rfl fun r _ ↦ by ring
    simp_rw [hsplit, integral_const_mul]
    rw [mul_comm (charExp _)]
    congr 1
    let h : (Fin d → ℝ) → ℂ := fun u ↦
      g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))
    have hh_cont : Continuous h :=
      hg_cont.mul (continuous_charExp.comp (continuous_quotient_mk'.comp
        (continuous_finsetSum _ fun r _ ↦ continuous_const.mul (continuous_apply r))))
    have hh_per (u : Fin d → ℝ) (m : Fin d → ℤ) : h (fun r ↦ u r + (m r : ℝ)) = h u := by
      dsimp only [h]; rw [hg_per u m]
      congr 1
      have hsum : (∑ r : Fin d, (-(k r) : ℝ) * (u r + (m r : ℝ))) =
          (∑ r : Fin d, (-(k r) : ℝ) * u r) + ((∑ r : Fin d, -(k r) * m r : ℤ) : ℝ) := by
        push_cast; rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hzero : (((∑ r : Fin d, -(k r) * m r : ℤ) : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [← QuotientAddGroup.mk_zero, QuotientAddGroup.eq_iff_sub_mem]
        exact ⟨∑ r : Fin d, -(k r) * m r, by simp [zsmul_eq_mul]⟩
      rw [hsum, QuotientAddGroup.mk_add, hzero, add_zero]
    exact integral_unitCubeMeasure_sub_periodic hh_cont.aestronglyMeasurable hh_per x
  · intro k _
    refine integrable_unitCube_of_continuous ((continuous_const.mul (continuous_charExp.comp
      (continuous_quotient_mk'.comp (continuous_finsetSum _ fun r _ ↦
        continuous_const.mul (continuous_apply r))))).mul (hg_cont.comp hsub_cont))

/-! ### Section 3: Quantitative Multi-Dimensional Torus Equidistribution Dichotomy -/

private lemma natCast_le_pow_two_le {B : ℝ} (hB : 2 ≤ B) (n : ℕ) : (n : ℝ) ≤ B ^ n := by
  exact (by exact_mod_cast Nat.lt_two_pow_self.le : (n : ℝ) ≤ (2 : ℝ) ^ n).trans
    (pow_le_pow_left₀ (by norm_num) hB n)

/-- **Quantitative Multi-Dimensional Torus Equidistribution Dichotomy**: for every degree $s \ge 1$
and dimension $d \ge 1$, there exists $C = C(s, d) \ge 1$ such that if a degree-$s$ polynomial
orbit $p(n)_r = \sum_{j=0}^s \binom{n}{j} a_{r, j}$ fails to equidistribute on $\mathbb{T}^d$
against a $B$-bounded, $L$-Lipschitz $\mathbb{Z}^d$-periodic observable $g$ at scale
$\delta (B + L)$, then there exists a nonzero integer frequency $k \in \mathbb{Z}^d$ with
$|k_r| \le (2/\delta)^C$ and $\|k \cdot p\|_{C^\infty[N]} \le (2/\delta)^C$. -/
theorem torus_coord_dichotomy {s d : ℕ} (hs : 1 ≤ s) (hd : 1 ≤ d) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (δ : ℝ), 0 < δ → δ ≤ 1 → ∀ (N : ℕ), 1 ≤ N →
      ∀ (a : Fin d → ℕ → ℝ) (g : (Fin d → ℝ) → ℂ) (B L : ℝ),
        0 ≤ B → 0 ≤ L →
        Continuous g →
        (∀ x (k : Fin d → ℤ), g (fun r ↦ x r + (k r : ℝ)) = g x) →
        (∀ x, ‖g x‖ ≤ B) →
        (∀ x y, ‖g x - g y‖ ≤ L * ∑ r : Fin d, ‖((x r - y r : ℝ) : AddCircle (1 : ℝ))‖) →
        δ * (B + L) <
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              g (fun r ↦ ∑ j ∈ Finset.range (s + 1),
                ((Ring.choose (n : ℤ) j : ℤ) : ℝ) * a r j) -
            ∫ u, g u ∂unitCubeMeasure d‖ →
        ∃ k : Fin d → ℤ, k ≠ 0 ∧
          (∀ r : Fin d, ((k r).natAbs : ℝ) ≤ (2 / δ) ^ C) ∧
          smoothnessNorm s N (fun n ↦
            ((∑ r : Fin d, (k r : ℝ) *
                ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a r j : ℝ) :
              AddCircle (1 : ℝ))) ≤ (2 / δ) ^ C := by
  classical
  obtain ⟨C₁, hC₁1, hweyl⟩ := weyl_one_dim_dichotomy s hs
  set E_M : ℕ := 4 * d + 2
  set E_K : ℕ := 3 * E_M + 1
  set E_δ : ℕ := d * E_K + 3
  set C : ℕ := C₁ * E_δ + E_K
  refine ⟨C, by dsimp only [C, E_K]; omega,
    fun δ hδ0 hδ1 N hN a g B L hB hL hg_cont hg_per hg_bdd hg_lip hfail ↦ ?_⟩
  set R : ℝ := 2 / δ
  have hR2 : 2 ≤ R := (le_div_iff₀ hδ0).mpr (by linarith)
  have hR_pos : 0 < R := by linarith
  have hN_pos : (0 : ℝ) < N := by positivity
  let p : ℤ → Fin d → ℝ := fun n r ↦
    ∑ j ∈ Finset.range (s + 1), ((Ring.choose n j : ℤ) : ℝ) * a r j
  have hfail' : δ * (B + L) <
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (p (n : ℤ)) -
        ∫ u, g u ∂unitCubeMeasure d‖ := hfail
  have hB_pos : 0 < B := by
    by_contra hle; push Not at hle
    have hB0 : B = 0 := le_antisymm hle hB
    have hg0 : ∀ u, g u = 0 := fun u ↦ norm_le_zero_iff.mp ((hg_bdd u).trans_eq hB0)
    have h0 : ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (p (n : ℤ)) -
        ∫ u, g u ∂unitCubeMeasure d‖ = 0 := by
      simp [hg0]
    have hnn : 0 ≤ δ * (B + L) := by positivity
    linarith [hfail']
  set M : ℕ := Nat.ceil (4 * (d : ℝ) / δ)
  have hM_ge4 : 4 ≤ M := by
    have h4 : (4 : ℝ) ≤ 4 * (d : ℝ) / δ := by
      rw [le_div_iff₀ hδ0]
      have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      nlinarith
    have h4M : (4 : ℝ) ≤ (M : ℝ) := h4.trans (Nat.le_ceil _)
    exact_mod_cast h4M
  have hM_pos : (0 : ℝ) < M := by positivity
  set η : ℝ := (M : ℝ)⁻¹
  have hη0 : 0 < η := by positivity
  set K : ℕ := M ^ 3
  have hK1 : 1 ≤ K := Nat.pow_pos (by omega : 0 < M)
  have hK_pos : (0 : ℝ) < K := by positivity
  have hfejer_err (x : Fin d → ℝ) :
      ‖fejerConvMulti d K g x - g x‖ ≤ (δ / 4) * (B + L) := by
    refine (norm_fejerConvMulti_sub_le hK1 hB hL hη0 hg_cont hg_bdd hg_lip x).trans ?_
    have hM_ge : 4 * (d : ℝ) / δ ≤ (M : ℝ) := Nat.le_ceil _
    have hdη : (d : ℝ) * η ≤ δ / 4 := by
      dsimp only [η]
      rw [← div_eq_mul_inv, div_le_iff₀ hM_pos]
      have := (div_le_iff₀ hδ0).mp hM_ge
      linarith
    have hKη : (d : ℝ) * (B / (2 * (K : ℝ) * η ^ 2)) ≤ (δ / 4) * B := by
      have hsimp : (d : ℝ) * (B / (2 * (K : ℝ) * η ^ 2)) = ((d : ℝ) * η) * (B / 2) := by
        dsimp only [K, η]; push_cast; field_simp [hM_pos.ne']
      rw [hsimp]
      nlinarith
    calc (d : ℝ) * (L * η + B / (2 * (K : ℝ) * η ^ 2))
      _ = ((d : ℝ) * η) * L + (d : ℝ) * (B / (2 * (K : ℝ) * η ^ 2)) := by ring
      _ ≤ (δ / 4) * L + (δ / 4) * B := add_le_add (mul_le_mul_of_nonneg_right hdη hL) hKη
      _ = (δ / 4) * (B + L) := by ring
  have hconv_large : (3 / 4) * δ * B ≤
      ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, fejerConvMulti d K g (p (n : ℤ)) -
        ∫ u, g u ∂unitCubeMeasure d‖ := by
    have havg_err :
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, fejerConvMulti d K g (p (n : ℤ)) -
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (p (n : ℤ))‖ ≤ (δ / 4) * (B + L) := by
      rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
      have hsle : ‖∑ n ∈ Finset.Icc 1 N, (fejerConvMulti d K g (p (n : ℤ)) - g (p (n : ℤ)))‖ ≤
          (N : ℝ) * ((δ / 4) * (B + L)) := by
        refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ hfejer_err _).trans ?_)
        rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]; simp
      calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N,
            (fejerConvMulti d K g (p (n : ℤ)) - g (p (n : ℤ)))‖
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ((δ / 4) * (B + L))) :=
            mul_le_mul_of_nonneg_left hsle (by positivity)
        _ = (δ / 4) * (B + L) := by field_simp [hN_pos.ne']
    have htri :
        ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (p (n : ℤ)) -
            ∫ u, g u ∂unitCubeMeasure d‖ ≤
          ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, fejerConvMulti d K g (p (n : ℤ)) -
              (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (p (n : ℤ))‖ +
            ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, fejerConvMulti d K g (p (n : ℤ)) -
              ∫ u, g u ∂unitCubeMeasure d‖ := by
      have hdecomp :
          (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (p (n : ℤ)) -
              ∫ u, g u ∂unitCubeMeasure d =
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, fejerConvMulti d K g (p (n : ℤ)) -
              ∫ u, g u ∂unitCubeMeasure d) -
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, fejerConvMulti d K g (p (n : ℤ)) -
              (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, g (p (n : ℤ))) := by ring
      rw [hdecomp, add_comm]
      exact norm_sub_le _ _
    nlinarith [hfail']
  set S : Finset (Fin d → ℤ) :=
    Fintype.piFinset (fun _ : Fin d ↦ Finset.Ioo (-(K : ℤ)) (K : ℤ))
  have h0S : (0 : Fin d → ℤ) ∈ S := by
    simp only [S, Fintype.mem_piFinset, Pi.zero_apply, Finset.mem_Ioo]; intro _; omega
  have hconv_expand :
      (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, fejerConvMulti d K g (p (n : ℤ)) -
          ∫ u, g u ∂unitCubeMeasure d =
        ∑ k ∈ S.erase 0,
          (∏ r : Fin d, (fejerWeight K (k r) : ℂ)) *
            (∫ u, g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))
              ∂unitCubeMeasure d) *
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              charExp ((∑ r : Fin d, (k r : ℝ) * p (n : ℤ) r : ℝ) : AddCircle (1 : ℝ))) := by
    simp_rw [fejerConvMulti_fourier hK1 hg_cont hg_per]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm_eq (k : Fin d → ℤ) :
        (N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            (∏ r : Fin d, (fejerWeight K (k r) : ℂ)) *
              (∫ u, g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))
                ∂unitCubeMeasure d) *
              charExp ((∑ r : Fin d, (k r : ℝ) * p (n : ℤ) r : ℝ) : AddCircle (1 : ℝ)) =
          (∏ r : Fin d, (fejerWeight K (k r) : ℂ)) *
            (∫ u, g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))
              ∂unitCubeMeasure d) *
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              charExp ((∑ r : Fin d, (k r : ℝ) * p (n : ℤ) r : ℝ) : AddCircle (1 : ℝ))) := by
      rw [← Finset.mul_sum]; ring
    simp_rw [hterm_eq]
    rw [← Finset.add_sum_erase S _ h0S]
    have hzero :
        (∏ r : Fin d, (fejerWeight K ((0 : Fin d → ℤ) r) : ℂ)) *
          (∫ u, g u * charExp ((∑ r : Fin d, (-((0 : Fin d → ℤ) r) : ℝ) * u r : ℝ) :
              AddCircle (1 : ℝ)) ∂unitCubeMeasure d) *
          ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
            charExp ((∑ r : Fin d, ((0 : Fin d → ℤ) r : ℝ) * p (n : ℤ) r : ℝ) :
              AddCircle (1 : ℝ))) =
          ∫ u, g u ∂unitCubeMeasure d := by
      simp only [Pi.zero_apply, fejerWeight_zero, Complex.ofReal_one, Finset.prod_const_one,
        neg_zero, Int.cast_zero, zero_mul, Finset.sum_const_zero, QuotientAddGroup.mk_zero,
        charExp_zero, mul_one, one_mul, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
      rw [show (N + 1 - 1 : ℕ) = N by omega,
        inv_mul_cancel₀ (by exact_mod_cast hN_pos.ne' : (N : ℂ) ≠ 0), mul_one]
    rw [hzero, add_sub_cancel_left]
  have hS_card : ((S.erase 0).card : ℝ) ≤ (2 * (K : ℝ)) ^ d := by
    have h1 : (S.erase 0).card ≤ S.card := Finset.card_erase_le
    have h2 : S.card = (Finset.Ioo (-(K : ℤ)) (K : ℤ)).card ^ d := by
      dsimp only [S]; rw [Fintype.card_piFinset_const]
    have h3 : (Finset.Ioo (-(K : ℤ)) (K : ℤ)).card ≤ 2 * K := by
      rw [Int.card_Ioo]; omega
    have h4 : (S.erase 0).card ≤ (2 * K) ^ d :=
      h1.trans (h2 ▸ Nat.pow_le_pow_left h3 d)
    exact_mod_cast h4
  set δ' : ℝ := δ / (2 * (2 * (K : ℝ)) ^ d)
  have hδ'0 : 0 < δ' := by positivity
  have hδ'1 : δ' ≤ 1 := by
    dsimp only [δ']
    rw [div_le_one (by positivity)]
    have hK1' : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have h2K : (1 : ℝ) ≤ (2 * (K : ℝ)) ^ d := one_le_pow₀ (by linarith)
    nlinarith
  have hex_k₀ : ∃ k₀ ∈ S.erase 0,
      δ' ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
        charExp ((∑ r : Fin d, (k₀ r : ℝ) * p (n : ℤ) r : ℝ) : AddCircle (1 : ℝ))‖ := by
    by_contra hall; push Not at hall
    rw [hconv_expand] at hconv_large
    have hcoeff (k : Fin d → ℤ) :
        ‖(∏ r : Fin d, (fejerWeight K (k r) : ℂ)) *
          (∫ u, g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))
            ∂unitCubeMeasure d)‖ ≤ B := by
      rw [norm_mul, norm_prod]
      have hprod1 : ∏ r : Fin d, ‖(fejerWeight K (k r) : ℂ)‖ ≤ 1 := by
        have hle1 (r : Fin d) : ‖(fejerWeight K (k r) : ℂ)‖ ≤ 1 := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (fejerWeight_nonneg K _)]
          exact fejerWeight_le_one K _
        induction (Finset.univ : Finset (Fin d)) using Finset.cons_induction with
        | empty => simp
        | cons r t hr ih =>
            rw [Finset.prod_cons]
            calc ‖(fejerWeight K (k r) : ℂ)‖ * ∏ i ∈ t, ‖(fejerWeight K (k i) : ℂ)‖
              _ ≤ 1 * 1 := mul_le_mul (hle1 r) ih (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _)
                  zero_le_one
              _ = 1 := one_mul 1
      have hintB : ‖∫ u, g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) :
            AddCircle (1 : ℝ)) ∂unitCubeMeasure d‖ ≤ B := by
        refine (norm_integral_le_integral_norm _).trans ?_
        have hle (u : Fin d → ℝ) :
            ‖g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))‖ ≤ B := by
          rw [norm_mul, norm_charExp, mul_one]; exact hg_bdd u
        have hint : Integrable (fun u : Fin d → ℝ ↦
            ‖g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))‖)
            (unitCubeMeasure d) :=
          integrable_unitCube_of_continuous ((hg_cont.mul (continuous_charExp.comp
            (continuous_quotient_mk'.comp (continuous_finsetSum _ fun r _ ↦
              continuous_const.mul (continuous_apply r))))).norm)
        refine (integral_mono hint (integrable_const B) hle).trans ?_
        simp [integral_const]
      calc (∏ r : Fin d, ‖(fejerWeight K (k r) : ℂ)‖) *
            ‖∫ u, g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))
              ∂unitCubeMeasure d‖
        _ ≤ 1 * B := mul_le_mul hprod1 hintB (norm_nonneg _) zero_le_one
        _ = B := one_mul B
    have hlt : ‖∑ k ∈ S.erase 0,
          (∏ r : Fin d, (fejerWeight K (k r) : ℂ)) *
            (∫ u, g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))
              ∂unitCubeMeasure d) *
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              charExp ((∑ r : Fin d, (k r : ℝ) * p (n : ℤ) r : ℝ) : AddCircle (1 : ℝ)))‖ ≤
        (δ / 2) * B := by
      refine (norm_sum_le _ _).trans ?_
      have hterm (k : Fin d → ℤ) (hk : k ∈ S.erase 0) :
          ‖(∏ r : Fin d, (fejerWeight K (k r) : ℂ)) *
            (∫ u, g u * charExp ((∑ r : Fin d, (-(k r) : ℝ) * u r : ℝ) : AddCircle (1 : ℝ))
              ∂unitCubeMeasure d) *
            ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
              charExp ((∑ r : Fin d, (k r : ℝ) * p (n : ℤ) r : ℝ) : AddCircle (1 : ℝ)))‖ ≤
          B * δ' := by
        rw [norm_mul]
        exact mul_le_mul (hcoeff k) (hall k hk).le (norm_nonneg _) hB
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      calc ((S.erase 0).card : ℝ) * (B * δ')
        _ ≤ (2 * (K : ℝ)) ^ d * (B * (δ / (2 * (2 * (K : ℝ)) ^ d))) := by gcongr
        _ = (δ / 2) * B := by
            field_simp [(by positivity : (2 * (K : ℝ)) ^ d ≠ 0)]
    nlinarith
  obtain ⟨k₀, hk₀_mem, hk₀_avg⟩ := hex_k₀
  have hk₀_ne : k₀ ≠ 0 := (Finset.mem_erase.mp hk₀_mem).1
  have hk₀_S : k₀ ∈ S := (Finset.mem_erase.mp hk₀_mem).2
  let α : ℕ → AddCircle (1 : ℝ) := fun j ↦
    ((∑ r : Fin d, (k₀ r : ℝ) * a r j : ℝ) : AddCircle (1 : ℝ))
  have hpoly_eq (n : ℤ) :
      binomPoly s α n =
        ((∑ r : Fin d, (k₀ r : ℝ) * p n r : ℝ) : AddCircle (1 : ℝ)) := by
    rw [binomPoly_def]
    have h1 : ∑ j ∈ Finset.range (s + 1), Ring.choose n j • α j =
        ((∑ j ∈ Finset.range (s + 1),
          ((Ring.choose n j : ℤ) : ℝ) * ∑ r : Fin d, (k₀ r : ℝ) * a r j : ℝ) :
          AddCircle (1 : ℝ)) := by
      rw [QuotientAddGroup.mk_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [α]; rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
    rw [h1]; congr 1
    simp_rw [p, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  have hk₀_avg' : δ' ≤ ‖(N : ℂ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      charExp (binomPoly s α (n : ℤ))‖ := by
    simpa only [hpoly_eq] using hk₀_avg
  obtain ⟨q, hq1, hq_le, hq_sm⟩ := hweyl δ' hδ'0 hδ'1 N hN α hk₀_avg'
  have hM_le_R : (M : ℝ) ≤ R ^ E_M := by
    have hceil : (M : ℝ) < 4 * (d : ℝ) / δ + 1 := Nat.ceil_lt_add_one (by positivity)
    have h1 : 4 * (d : ℝ) / δ + 1 ≤ ((4 * d + 1 : ℕ) : ℝ) * R := by
      dsimp only [R]; push_cast
      have : (1 : ℝ) ≤ 2 / δ := by rw [le_div_iff₀ hδ0]; linarith
      have : 4 * (d : ℝ) / δ = 2 * (d : ℝ) * (2 / δ) := by ring
      nlinarith
    calc (M : ℝ) ≤ ((4 * d + 1 : ℕ) : ℝ) * R := hceil.le.trans h1
      _ ≤ R ^ (4 * d + 1) * R :=
          mul_le_mul_of_nonneg_right (natCast_le_pow_two_le hR2 _) hR_pos.le
      _ = R ^ E_M := by rw [← pow_succ]
  have h2K_le_R : 2 * (K : ℝ) ≤ R ^ E_K := by
    calc 2 * (K : ℝ) = 2 * (M : ℝ) ^ 3 := by dsimp only [K]; push_cast; rfl
      _ ≤ R * (R ^ E_M) ^ 3 :=
          mul_le_mul hR2 (pow_le_pow_left₀ hM_pos.le hM_le_R 3) (by positivity) hR_pos.le
      _ = R ^ E_K := by rw [← pow_mul, ← pow_succ']; congr 1; dsimp only [E_K]; ring
  have h2δ'_le : 2 / δ' ≤ R ^ E_δ := by
    have heq : 2 / δ' = 2 * R * (2 * (K : ℝ)) ^ d := by
      dsimp only [δ', R]; field_simp [hδ0.ne', (by positivity : (2 * (K : ℝ)) ^ d ≠ 0)]
    rw [heq]
    calc 2 * R * (2 * (K : ℝ)) ^ d
      _ ≤ R * R * (R ^ E_K) ^ d := by
          gcongr
      _ = R ^ (d * E_K + 2) := by
          rw [← pow_mul, mul_comm E_K d, ← pow_two, ← pow_add]; congr 1; ring
      _ ≤ R ^ E_δ := pow_le_pow_right₀ (by linarith) (by dsimp only [E_δ]; omega)
  have hpow_le : (2 / δ') ^ C₁ ≤ R ^ (C₁ * E_δ) := by
    rw [mul_comm C₁ E_δ, pow_mul]
    exact pow_le_pow_left₀ (by positivity) h2δ'_le C₁
  refine ⟨fun r ↦ (q : ℤ) * k₀ r, ?_, fun r ↦ ?_, ?_⟩
  · intro h0
    apply hk₀_ne; ext r
    have hr := congrFun h0 r
    simp only [Pi.zero_apply, mul_eq_zero] at hr
    exact hr.resolve_left (Int.natCast_ne_zero.mpr (by omega))
  · have hk₀r : ((k₀ r).natAbs : ℝ) ≤ (K : ℝ) := by
      have hm := Finset.mem_Ioo.mp (Fintype.mem_piFinset.mp hk₀_S r)
      exact_mod_cast (by omega : (k₀ r).natAbs ≤ K)
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.cast_mul]
    calc (q : ℝ) * ((k₀ r).natAbs : ℝ)
      _ ≤ (2 / δ') ^ C₁ * (2 * (K : ℝ)) :=
          mul_le_mul hq_le (hk₀r.trans (by linarith)) (by positivity) (by positivity)
      _ ≤ R ^ (C₁ * E_δ) * R ^ E_K :=
          mul_le_mul hpow_le h2K_le_R (by positivity) (by positivity)
      _ = R ^ C := (pow_add _ _ _).symm
  · have hphase : (fun n : ℤ ↦ ((∑ r : Fin d, (((q : ℤ) * k₀ r : ℤ) : ℝ) * p n r : ℝ) :
          AddCircle (1 : ℝ))) =
        fun n : ℤ ↦ q • binomPoly s α n := funext fun n ↦ by
      rw [hpoly_eq, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun r _ ↦ by push_cast; ring
    rw [hphase]
    exact (hq_sm.trans hpow_le).trans
      (pow_le_pow_right₀ (by linarith) (by dsimp only [C]; omega))

end AddCircle

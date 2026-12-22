module

public import PaperLib.Dynamics.Hamiltonian.TwistMap.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

import TauCeti.MeasureTheory.Measure.AddCircle

/-!
# The Normalized Chirikov–Taylor Standard Map on the Two-Torus

This module develops the normalized Chirikov–Taylor standard map on the unit two-torus
`UnitAddCircle × UnitAddCircle`, together with its explicit shear factorization and inverse
homeomorphism, Haar/Lebesgue measure preservation, inversion symmetry, canonical `[0, 1)`
coordinate representative and its symmetry/expectation laws, and non-ergodicity at zero coupling.

## Main declarations

- `Dynamics.standardMapTorus`, `Dynamics.standardMapTorusInv`,
  `Dynamics.standardMapTorusHomeomorph`: the normalized Chirikov–Taylor standard map on
  `UnitAddCircle × UnitAddCircle`, its explicit inverse, and the bundled homeomorphism.
- `Dynamics.standardMapTorus_coe`, `Dynamics.standardMapTorus_coe_eq_chirikovStandardMap`:
  evaluation on real representatives and semiconjugacy bridge to `Dynamics.chirikovStandardMap`
  under rescaling by `2π`.
- `Dynamics.measurePreserving_standardMapTorus`,
  `Dynamics.measurePreserving_standardMapTorus_symm`: preservation of product Haar/Lebesgue
  probability measure `volume` on `UnitAddCircle × UnitAddCircle` via kick- and drift-shear
  factorization.
- `Dynamics.standardMapTorus_neg`, `Dynamics.measurePreserving_neg_torus`: equivariance of
  `standardMapTorus K` under torus inversion `(q, p) ↦ (-q, -p)` and measure preservation of
  inversion.
- `Dynamics.unitCoord`, `Dynamics.unitCoord_neg_ae`,
  `Dynamics.two_mul_unitCoord_sub_one_neg_ae`, `Dynamics.integral_unitCoord`,
  `Dynamics.integral_two_mul_unitCoord_sub_one`: the canonical `[0, 1)` coordinate representative on
  `UnitAddCircle`, its almost-everywhere reflection antisymmetry, and its mean values.
- `Dynamics.not_ergodic_standardMapTorus_zero`, `Dynamics.standardMapTorus_zero_preimage_strip`,
  `Dynamics.exists_distinct_invariant_dirac_standardMapTorus_zero`: sharpness witness showing
  `standardMapTorus 0` is measure-preserving but not ergodic, alongside invariant horizontal strips
  and distinct invariant probability measures on horizontal circles.
-/

@[expose] public section

namespace Dynamics

open MeasureTheory Set
open scoped ENNReal

/-! ### Normalized Chirikov–Taylor standard map on `UnitAddCircle × UnitAddCircle` -/

section StandardMapTorusDef

/-- The **normalized Chirikov–Taylor standard map** on the unit two-torus
`UnitAddCircle × UnitAddCircle` with coupling parameter `K : ℝ`:
`p' = p + (K / (2π)) sin(2π q) mod 1`, `q' = q + p' mod 1`.
Defined canonically without choice representatives via `(AddCircle.toCircle q : ℂ).im`. -/
noncomputable def standardMapTorus (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    UnitAddCircle × UnitAddCircle :=
  let p' : UnitAddCircle :=
    x.2 + ((K / (2 * Real.pi) * (AddCircle.toCircle x.1 : ℂ).im : ℝ) : UnitAddCircle)
  (x.1 + p', p')

/-- Definitional formula for `Dynamics.standardMapTorus`. -/
lemma standardMapTorus_def (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    standardMapTorus K x =
      (x.1 + (x.2 + ((K / (2 * Real.pi) * (AddCircle.toCircle x.1 : ℂ).im : ℝ) : UnitAddCircle)),
        x.2 + ((K / (2 * Real.pi) * (AddCircle.toCircle x.1 : ℂ).im : ℝ) : UnitAddCircle)) :=
  rfl

/-- First coordinate of `Dynamics.standardMapTorus K x`. -/
@[simp, grind =]
lemma standardMapTorus_fst (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    (standardMapTorus K x).1 =
      x.1 + (x.2 + ((K / (2 * Real.pi) * (AddCircle.toCircle x.1 : ℂ).im : ℝ) : UnitAddCircle)) :=
  rfl

/-- Second coordinate of `Dynamics.standardMapTorus K x`. -/
@[simp, grind =]
lemma standardMapTorus_snd (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    (standardMapTorus K x).2 =
      x.2 + ((K / (2 * Real.pi) * (AddCircle.toCircle x.1 : ℂ).im : ℝ) : UnitAddCircle) :=
  rfl

private lemma toCircle_im_coe (q : ℝ) :
    (AddCircle.toCircle (q : UnitAddCircle) : ℂ).im = Real.sin (2 * Real.pi * q) := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_im, Complex.mul_im]
  simp only [Complex.ofReal_im, Complex.ofReal_re, Complex.I_im, Complex.I_re, mul_one, mul_zero,
    add_zero, zero_add]

/-- At `K = 0`, `Dynamics.standardMapTorus 0` reduces to the pure drift shear `(q, p) ↦ (q + p, p)`.
-/
@[simp, grind =]
lemma standardMapTorus_zero (x : UnitAddCircle × UnitAddCircle) :
    standardMapTorus 0 x = (x.1 + x.2, x.2) := by
  ext <;> simp

/-- Explicit evaluation of `Dynamics.standardMapTorus K` on real representatives `(q, p)`. -/
theorem standardMapTorus_coe (K q p : ℝ) :
    standardMapTorus K ((q : UnitAddCircle), (p : UnitAddCircle)) =
      (((q + p + K / (2 * Real.pi) * Real.sin (2 * Real.pi * q) : ℝ) : UnitAddCircle),
        ((p + K / (2 * Real.pi) * Real.sin (2 * Real.pi * q) : ℝ) : UnitAddCircle)) := by
  refine Prod.ext ?_ ?_
  · simp only [standardMapTorus_fst, toCircle_im_coe, ← QuotientAddGroup.mk_add]
    congr 1
    ring
  · simp only [standardMapTorus_snd, toCircle_im_coe, ← QuotientAddGroup.mk_add]

/-- Compatibility bridge between `Dynamics.standardMapTorus` on `UnitAddCircle × UnitAddCircle` and
`Dynamics.chirikovStandardMap` on `ℝ × ℝ`: rescaling `(q, p) ↦ (2π q, 2π p)` semiconjugates the
planar lift of `standardMapTorus K` with `chirikovStandardMap K`. -/
theorem standardMapTorus_coe_eq_chirikovStandardMap (K q p : ℝ) :
    standardMapTorus K ((q : UnitAddCircle), (p : UnitAddCircle)) =
      ((((chirikovStandardMap K (2 * Real.pi * q, 2 * Real.pi * p)).1 / (2 * Real.pi) : ℝ) :
          UnitAddCircle),
        (((chirikovStandardMap K (2 * Real.pi * q, 2 * Real.pi * p)).2 / (2 * Real.pi) : ℝ) :
          UnitAddCircle)) := by
  have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [standardMapTorus_coe]
  refine Prod.ext ?_ ?_
  · simp only [chirikovStandardMap_fst]
    congr 1
    field_simp [h2pi]
  · simp only [chirikovStandardMap_snd]
    congr 1
    field_simp [h2pi]

/-- Explicit inverse of `Dynamics.standardMapTorus K` on `UnitAddCircle × UnitAddCircle`:
`q = q' - p'`, `p = p' - (K / (2π)) sin(2π (q' - p')) mod 1`. -/
noncomputable def standardMapTorusInv (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    UnitAddCircle × UnitAddCircle :=
  let q : UnitAddCircle := x.1 - x.2
  (q, x.2 - ((K / (2 * Real.pi) * (AddCircle.toCircle q : ℂ).im : ℝ) : UnitAddCircle))

/-- Definitional formula for `Dynamics.standardMapTorusInv`. -/
lemma standardMapTorusInv_def (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    standardMapTorusInv K x =
      (x.1 - x.2,
        x.2 - ((K / (2 * Real.pi) * (AddCircle.toCircle (x.1 - x.2) : ℂ).im : ℝ) :
          UnitAddCircle)) :=
  rfl

/-- First coordinate of `Dynamics.standardMapTorusInv K x`. -/
@[simp, grind =]
lemma standardMapTorusInv_fst (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    (standardMapTorusInv K x).1 = x.1 - x.2 :=
  rfl

/-- Second coordinate of `Dynamics.standardMapTorusInv K x`. -/
@[simp, grind =]
lemma standardMapTorusInv_snd (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    (standardMapTorusInv K x).2 =
      x.2 - ((K / (2 * Real.pi) * (AddCircle.toCircle (x.1 - x.2) : ℂ).im : ℝ) : UnitAddCircle) :=
  rfl

/-- Left inverse identity `standardMapTorusInv K (standardMapTorus K x) = x`. -/
@[simp, grind =]
theorem standardMapTorusInv_standardMapTorus (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    standardMapTorusInv K (standardMapTorus K x) = x := by
  ext <;> simp

/-- Right inverse identity `standardMapTorus K (standardMapTorusInv K x) = x`. -/
@[simp, grind =]
theorem standardMapTorus_standardMapTorusInv (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    standardMapTorus K (standardMapTorusInv K x) = x := by
  ext <;> simp

private lemma continuous_kick (K : ℝ) :
    Continuous (fun q : UnitAddCircle ↦
      ((K / (2 * Real.pi) * (AddCircle.toCircle q : ℂ).im : ℝ) : UnitAddCircle)) :=
  (AddCircle.continuous_mk' (1 : ℝ)).comp
    (continuous_const.mul
      (Complex.continuous_im.comp (continuous_subtypeVal.comp AddCircle.continuous_toCircle)))

/-- Continuity of `Dynamics.standardMapTorus K` on `UnitAddCircle × UnitAddCircle`. -/
@[fun_prop, continuity]
theorem continuous_standardMapTorus (K : ℝ) : Continuous (standardMapTorus K) := by
  have hkick : Continuous (fun x : UnitAddCircle × UnitAddCircle ↦
      x.2 + ((K / (2 * Real.pi) * (AddCircle.toCircle x.1 : ℂ).im : ℝ) : UnitAddCircle)) :=
    continuous_snd.add ((continuous_kick K).comp continuous_fst)
  exact (continuous_fst.add hkick).prodMk hkick

/-- Continuity of `Dynamics.standardMapTorusInv K` on `UnitAddCircle × UnitAddCircle`. -/
@[fun_prop, continuity]
theorem continuous_standardMapTorusInv (K : ℝ) : Continuous (standardMapTorusInv K) := by
  have hq : Continuous (fun x : UnitAddCircle × UnitAddCircle ↦ x.1 - x.2) :=
    continuous_fst.sub continuous_snd
  exact hq.prodMk (continuous_snd.sub ((continuous_kick K).comp hq))

/-- Measurability of `Dynamics.standardMapTorus K` on `UnitAddCircle × UnitAddCircle`. -/
@[fun_prop]
theorem measurable_standardMapTorus (K : ℝ) : Measurable (standardMapTorus K) :=
  (continuous_standardMapTorus K).measurable

/-- Measurability of `Dynamics.standardMapTorusInv K` on `UnitAddCircle × UnitAddCircle`. -/
@[fun_prop]
theorem measurable_standardMapTorusInv (K : ℝ) : Measurable (standardMapTorusInv K) :=
  (continuous_standardMapTorusInv K).measurable

/-- Bundled homeomorphism of `UnitAddCircle × UnitAddCircle` given by `Dynamics.standardMapTorus K`
and its explicit inverse `Dynamics.standardMapTorusInv K`. -/
noncomputable def standardMapTorusHomeomorph (K : ℝ) :
    (UnitAddCircle × UnitAddCircle) ≃ₜ (UnitAddCircle × UnitAddCircle) where
  toFun := standardMapTorus K
  invFun := standardMapTorusInv K
  left_inv := standardMapTorusInv_standardMapTorus K
  right_inv := standardMapTorus_standardMapTorusInv K
  continuous_toFun := continuous_standardMapTorus K
  continuous_invFun := continuous_standardMapTorusInv K

/-- Definitional formula for the forward map of `Dynamics.standardMapTorusHomeomorph K`. -/
lemma standardMapTorusHomeomorph_def (K : ℝ) :
    ⇑(standardMapTorusHomeomorph K) = standardMapTorus K :=
  rfl

/-- Pointwise forward evaluation of `Dynamics.standardMapTorusHomeomorph K`. -/
@[simp, grind =]
lemma standardMapTorusHomeomorph_apply (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    standardMapTorusHomeomorph K x = standardMapTorus K x :=
  rfl

/-- Pointwise inverse evaluation of `Dynamics.standardMapTorusHomeomorph K`. -/
@[simp, grind =]
lemma standardMapTorusHomeomorph_symm_apply (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    (standardMapTorusHomeomorph K).symm x = standardMapTorusInv K x :=
  rfl

end StandardMapTorusDef

/-! ### Shear factorization, Haar measure preservation, and inversion symmetry -/

section MeasurePreservationAndSymmetry

private lemma measurePreserving_kickShear (f : UnitAddCircle → UnitAddCircle) (hf : Measurable f) :
    MeasurePreserving (fun x : UnitAddCircle × UnitAddCircle ↦ (x.1, x.2 + f x.1))
      volume volume := by
  have hmeas : Measurable (fun x : UnitAddCircle × UnitAddCircle ↦ (x.1, x.2 + f x.1)) :=
    measurable_fst.prodMk (measurable_snd.add (hf.comp measurable_fst))
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod, Measure.prod_apply (hmeas hs),
    Measure.prod_apply hs]
  refine lintegral_congr fun q ↦ ?_
  have hpre : Prod.mk q ⁻¹' ((fun x : UnitAddCircle × UnitAddCircle ↦ (x.1, x.2 + f x.1)) ⁻¹' s) =
      (fun p : UnitAddCircle ↦ p + f q) ⁻¹' (Prod.mk q ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_add_right (volume : Measure UnitAddCircle) (f q)).measure_preimage
    (hs.preimage measurable_prodMk_left).nullMeasurableSet

private lemma measurePreserving_driftShear :
    MeasurePreserving (fun x : UnitAddCircle × UnitAddCircle ↦ (x.1 + x.2, x.2))
      volume volume := by
  have hmeas : Measurable (fun x : UnitAddCircle × UnitAddCircle ↦ (x.1 + x.2, x.2)) :=
    (measurable_fst.add measurable_snd).prodMk measurable_snd
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, Measure.volume_eq_prod, Measure.prod_apply_symm (hmeas hs),
    Measure.prod_apply_symm hs]
  refine lintegral_congr fun p ↦ ?_
  have hpre : (fun q : UnitAddCircle ↦ (q, p)) ⁻¹'
        ((fun x : UnitAddCircle × UnitAddCircle ↦ (x.1 + x.2, x.2)) ⁻¹' s) =
      (fun q : UnitAddCircle ↦ q + p) ⁻¹' ((fun q : UnitAddCircle ↦ (q, p)) ⁻¹' s) := rfl
  rw [hpre]
  exact (measurePreserving_add_right (volume : Measure UnitAddCircle) p).measure_preimage
    (hs.preimage measurable_prodMk_right).nullMeasurableSet

/-- **Haar/Lebesgue measure preservation of `Dynamics.standardMapTorus K`.**
Factorizing `standardMapTorus K` into the vertical kick shear `(q, p) ↦ (q, p + f(q))` followed by
the horizontal drift shear `(q, p) ↦ (q + p, p)` shows that `standardMapTorus K` preserves the
product Haar probability measure `volume` on `UnitAddCircle × UnitAddCircle`. -/
theorem measurePreserving_standardMapTorus (K : ℝ) :
    MeasurePreserving (standardMapTorus K) volume volume := by
  have hcomp : standardMapTorus K =
      (fun x : UnitAddCircle × UnitAddCircle ↦ (x.1 + x.2, x.2)) ∘
        (fun x : UnitAddCircle × UnitAddCircle ↦
          (x.1, x.2 + ((K / (2 * Real.pi) * (AddCircle.toCircle x.1 : ℂ).im : ℝ) :
            UnitAddCircle))) := by
    ext x <;> rfl
  rw [hcomp]
  exact measurePreserving_driftShear.comp
    (measurePreserving_kickShear _ (continuous_kick K).measurable)

/-- **Haar/Lebesgue measure preservation of the inverse map `Dynamics.standardMapTorusInv K`.** -/
theorem measurePreserving_standardMapTorus_symm (K : ℝ) :
    MeasurePreserving (standardMapTorusInv K) volume volume := by
  have hmp := measurePreserving_standardMapTorus K
  refine ⟨measurable_standardMapTorusInv K, ?_⟩
  calc
    volume.map (standardMapTorusInv K)
        = (volume.map (standardMapTorus K)).map (standardMapTorusInv K) := by
          rw [hmp.map_eq]
    _ = volume.map (standardMapTorusInv K ∘ standardMapTorus K) := by
          rw [Measure.map_map (measurable_standardMapTorusInv K) (measurable_standardMapTorus K)]
    _ = volume.map id := by
          congr 1
          exact funext (standardMapTorusInv_standardMapTorus K)
    _ = volume := Measure.map_id

private lemma toCircle_im_neg (q : UnitAddCircle) :
    (AddCircle.toCircle (-q) : ℂ).im = -(AddCircle.toCircle q : ℂ).im := by
  rw [AddCircle.toCircle_neg, Circle.coe_inv_eq_conj, Complex.conj_im]

/-- **Inversion symmetry of `Dynamics.standardMapTorus K`.**
The map `standardMapTorus K` commutes with the central torus inversion `(q, p) ↦ (-q, -p)`. -/
theorem standardMapTorus_neg (K : ℝ) (x : UnitAddCircle × UnitAddCircle) :
    standardMapTorus K (-x.1, -x.2) =
      (-(standardMapTorus K x).1, -(standardMapTorus K x).2) := by
  refine Prod.ext ?_ ?_
  · simp only [standardMapTorus_fst, toCircle_im_neg, mul_neg, QuotientAddGroup.mk_neg]
    abel
  · simp only [standardMapTorus_snd, toCircle_im_neg, mul_neg, QuotientAddGroup.mk_neg]
    abel

/-- Torus inversion `(q, p) ↦ (-q, -p)` preserves the product Haar probability measure `volume` on
`UnitAddCircle × UnitAddCircle`. -/
theorem measurePreserving_neg_torus :
    MeasurePreserving (fun x : UnitAddCircle × UnitAddCircle ↦ (-x.1, -x.2)) volume volume := by
  have hneg : MeasurePreserving (Neg.neg : UnitAddCircle → UnitAddCircle) volume volume :=
    Measure.measurePreserving_neg (volume : Measure UnitAddCircle)
  have hprod : MeasurePreserving (Prod.map (Neg.neg : UnitAddCircle → UnitAddCircle)
      (Neg.neg : UnitAddCircle → UnitAddCircle)) (volume.prod volume) (volume.prod volume) :=
    hneg.prod hneg
  rw [Measure.volume_eq_prod]
  exact hprod

end MeasurePreservationAndSymmetry

/-! ### Canonical `[0, 1)` coordinate representative on `UnitAddCircle` -/

section UnitCoord

/-- Canonical `[0, 1)` real coordinate representative of a point on `UnitAddCircle`. -/
noncomputable def unitCoord (q : UnitAddCircle) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 q : ℝ)

/-- Definitional formula for `Dynamics.unitCoord`. -/
lemma unitCoord_def (q : UnitAddCircle) :
    unitCoord q = (AddCircle.equivIco (1 : ℝ) 0 q : ℝ) :=
  rfl

/-- Every value of `Dynamics.unitCoord` lies in the half-open unit interval `[0, 1)`. -/
theorem unitCoord_mem_Ico (q : UnitAddCircle) : unitCoord q ∈ Set.Ico (0 : ℝ) 1 := by
  simpa only [unitCoord_def, zero_add] using (AddCircle.equivIco (1 : ℝ) 0 q).property

/-- Casting `Dynamics.unitCoord q` back into `UnitAddCircle` recovers `q`. -/
@[simp, grind =]
theorem coe_unitCoord (q : UnitAddCircle) : (unitCoord q : UnitAddCircle) = q :=
  AddCircle.coe_equivIco

/-- For `t ∈ [0, 1)`, `Dynamics.unitCoord (t : UnitAddCircle) = t`. -/
theorem unitCoord_coe_of_mem_Ico {t : ℝ} (ht : t ∈ Set.Ico (0 : ℝ) 1) :
    unitCoord (t : UnitAddCircle) = t := by
  have ht' : t ∈ Set.Ico (0 : ℝ) (0 + 1) := by simpa only [zero_add] using ht
  exact AddCircle.equivIco_coe_of_mem ht'

/-- At the origin `0 : UnitAddCircle`, `Dynamics.unitCoord 0 = 0`. -/
@[simp, grind =]
theorem unitCoord_zero : unitCoord 0 = 0 := by
  rw [← QuotientAddGroup.mk_zero]
  exact unitCoord_coe_of_mem_Ico ⟨le_rfl, zero_lt_one⟩

/-- Measurability of `Dynamics.unitCoord` on `UnitAddCircle`. -/
@[fun_prop]
theorem measurable_unitCoord : Measurable unitCoord :=
  measurable_subtypeVal.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

/-- Pushforward of `volume` on `UnitAddCircle` under `Dynamics.unitCoord` is Lebesgue measure
restricted to `[0, 1)`. -/
theorem map_unitCoord_volume :
    (volume : Measure UnitAddCircle).map unitCoord = volume.restrict (Set.Ico (0 : ℝ) 1) := by
  have hfun : unitCoord = fun θ : UnitAddCircle ↦ (AddCircle.equivIco (1 : ℝ) 0 θ : ℝ) := rfl
  rw [hfun]
  simpa only [zero_add] using AddCircle.map_coe_equivIco_volume (T := (1 : ℝ)) 0

/-- For every nonzero point `q : UnitAddCircle`, `unitCoord (-q) = 1 - unitCoord q`. -/
theorem unitCoord_neg_of_ne_zero {q : UnitAddCircle} (hq : q ≠ 0) :
    unitCoord (-q) = 1 - unitCoord q := by
  have hmem := unitCoord_mem_Ico q
  have hpos : 0 < unitCoord q := by
    refine lt_of_le_of_ne hmem.1 ?_
    intro h0
    apply hq
    rw [← coe_unitCoord q, ← h0, QuotientAddGroup.mk_zero]
  have h1mem : 1 - unitCoord q ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith [hmem.2], by linarith⟩
  have hcoe : ((1 - unitCoord q : ℝ) : UnitAddCircle) = -q := by
    rw [QuotientAddGroup.mk_sub, AddCircle.coe_period, zero_sub, coe_unitCoord]
  rw [← hcoe, unitCoord_coe_of_mem_Ico h1mem]

private lemma volume_singleton_zero_unitAddCircle :
    (volume : Measure UnitAddCircle) {(0 : UnitAddCircle)} = 0 := by
  have h0 : ({(0 : UnitAddCircle)} : Set UnitAddCircle) = Metric.closedBall 0 0 := by
    simp
  rw [h0, AddCircle.volume_closedBall]
  simp

/-- Almost everywhere on `UnitAddCircle`, reflection satisfies `unitCoord (-q) = 1 - unitCoord q`.
-/
theorem unitCoord_neg_ae :
    ∀ᵐ q ∂(volume : Measure UnitAddCircle), unitCoord (-q) = 1 - unitCoord q := by
  have hne : ∀ᵐ q ∂(volume : Measure UnitAddCircle), q ≠ 0 := by
    rw [ae_iff]
    have hset : {a : UnitAddCircle | ¬a ≠ 0} = {(0 : UnitAddCircle)} := by
      ext a
      simp
    rw [hset]
    exact volume_singleton_zero_unitAddCircle
  filter_upwards [hne] with q hq
  exact unitCoord_neg_of_ne_zero hq

/-- Almost everywhere on `UnitAddCircle`, the centered coordinate `2 * unitCoord q - 1` is odd
under negation. -/
theorem two_mul_unitCoord_sub_one_neg_ae :
    ∀ᵐ q ∂(volume : Measure UnitAddCircle),
      2 * unitCoord (-q) - 1 = -(2 * unitCoord q - 1) := by
  filter_upwards [unitCoord_neg_ae] with q hq
  rw [hq]
  ring

/-- The Haar expectation of `Dynamics.unitCoord` on `UnitAddCircle` equals `1 / 2`. -/
theorem integral_unitCoord :
    ∫ q, unitCoord q ∂(volume : Measure UnitAddCircle) = 1 / 2 := by
  have hsym : ∫ q, unitCoord (-q) ∂(volume : Measure UnitAddCircle) =
      ∫ q, unitCoord q ∂(volume : Measure UnitAddCircle) :=
    (Measure.measurePreserving_neg (volume : Measure UnitAddCircle)).integral_comp'
      (f := MeasurableEquiv.neg UnitAddCircle) unitCoord
  have hcongr : ∫ q, unitCoord (-q) ∂(volume : Measure UnitAddCircle) =
      ∫ q, (1 - unitCoord q) ∂(volume : Measure UnitAddCircle) :=
    integral_congr_ae unitCoord_neg_ae
  have hint_u : Integrable unitCoord (volume : Measure UnitAddCircle) := by
    refine Integrable.of_bound measurable_unitCoord.aestronglyMeasurable (1 : ℝ)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    have hmem := unitCoord_mem_Ico q
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  have hsub : ∫ q, (1 - unitCoord q) ∂(volume : Measure UnitAddCircle) =
      1 - ∫ q, unitCoord q ∂(volume : Measure UnitAddCircle) := by
    rw [integral_sub (integrable_const (1 : ℝ)) hint_u, integral_const]
    simp
  linarith

/-- The centered first-coordinate observable `(q, p) ↦ 2 * unitCoord q - 1` has zero integral on
`UnitAddCircle × UnitAddCircle`. -/
theorem integral_two_mul_unitCoord_sub_one :
    ∫ x : UnitAddCircle × UnitAddCircle, (2 * unitCoord x.1 - 1) ∂volume = 0 := by
  have hprod : ∫ x : UnitAddCircle × UnitAddCircle, (2 * unitCoord x.1 - 1) ∂volume =
      ∫ q : UnitAddCircle, (2 * unitCoord q - 1) ∂volume := by
    rw [Measure.volume_eq_prod]
    have hprod_int : Integrable (fun x : UnitAddCircle × UnitAddCircle ↦ 2 * unitCoord x.1 - 1)
        (volume.prod volume) := by
      refine Integrable.of_bound
        ((measurable_const.mul (measurable_unitCoord.comp measurable_fst)).sub
          measurable_const).aestronglyMeasurable
        (1 : ℝ) (Filter.Eventually.of_forall fun x ↦ ?_)
      have hmem := unitCoord_mem_Ico x.1
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hmem.1, hmem.2]
    rw [integral_prod _ hprod_int]
    simp
  rw [hprod]
  have hint_u : Integrable unitCoord (volume : Measure UnitAddCircle) := by
    refine Integrable.of_bound measurable_unitCoord.aestronglyMeasurable (1 : ℝ)
      (Filter.Eventually.of_forall fun q ↦ ?_)
    have hmem := unitCoord_mem_Ico q
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  rw [integral_sub (hint_u.const_mul 2) (integrable_const (1 : ℝ)), integral_const_mul,
    integral_const, integral_unitCoord]
  simp

end UnitCoord

/-! ### Non-ergodicity sharpness witness at `K = 0` and positive measure-preservation witnesses -/

section SharpnessAndWitnesses

/-- Every horizontal strip `univ ×ˢ (unitCoord ⁻¹' I)` is strictly invariant under the uncoupled
map `Dynamics.standardMapTorus 0`. -/
theorem standardMapTorus_zero_preimage_strip (I : Set ℝ) :
    standardMapTorus 0 ⁻¹' (Set.univ ×ˢ (unitCoord ⁻¹' I)) = Set.univ ×ˢ (unitCoord ⁻¹' I) := by
  ext ⟨q, p⟩
  simp

/-- Positive witness: at `K = 5`, `Dynamics.standardMapTorus 5` preserves product Haar measure
`volume`. -/
theorem measurePreserving_standardMapTorus_five :
    MeasurePreserving (standardMapTorus 5) volume volume :=
  measurePreserving_standardMapTorus 5

/-- **Non-ergodicity sharpness witness at `K = 0`.**
Although `Dynamics.standardMapTorus 0` preserves the product Haar probability measure `volume` on
`UnitAddCircle × UnitAddCircle`, it is not ergodic: the horizontal strip
`univ ×ˢ (unitCoord ⁻¹' (1/4, 3/4))` is measurable, strictly invariant, and has measure `1 / 2`. -/
theorem not_ergodic_standardMapTorus_zero :
    ¬ Ergodic (standardMapTorus 0) volume := by
  intro herg
  let I : Set ℝ := Set.Ioo (1 / 4 : ℝ) (3 / 4)
  let S : Set (UnitAddCircle × UnitAddCircle) := Set.univ ×ˢ (unitCoord ⁻¹' I)
  have hI_meas : MeasurableSet I := measurableSet_Ioo
  have hS_meas : MeasurableSet S := MeasurableSet.univ.prod (measurable_unitCoord hI_meas)
  have hS_inv : standardMapTorus 0 ⁻¹' S = S := standardMapTorus_zero_preimage_strip I
  have hvol_strip :
      (volume : Measure UnitAddCircle) (unitCoord ⁻¹' I) = ENNReal.ofReal (1 / 2) := by
    rw [← Measure.map_apply measurable_unitCoord hI_meas, map_unitCoord_volume,
      Measure.restrict_apply hI_meas]
    have hsub : I ∩ Set.Ico (0 : ℝ) 1 = I := by
      ext t
      simp only [I, Set.mem_inter_iff, Set.mem_Ioo, Set.mem_Ico, and_iff_left_iff_imp]
      intro ht
      constructor <;> linarith [ht.1, ht.2]
    rw [hsub, Real.volume_Ioo]
    norm_num
  have hvol_S :
      (volume : Measure (UnitAddCircle × UnitAddCircle)) S = ENNReal.ofReal (1 / 2) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, UnitAddCircle.measure_univ, one_mul, hvol_strip]
  have hS_ae : standardMapTorus 0 ⁻¹' S =ᵐ[volume] S := by rw [hS_inv]
  have h01 := herg.toPreErgodic.prob_eq_zero_or_one hS_meas.nullMeasurableSet hS_ae
  rw [hvol_S] at h01
  rcases h01 with h0 | h1
  · have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / 2) := ENNReal.ofReal_pos.mpr (by norm_num)
    exact hpos.ne' h0
  · have hlt : ENNReal.ofReal (1 / 2) < 1 := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by norm_num)
    exact hlt.ne h1

/-- Distinct invariant probability measures for `Dynamics.standardMapTorus 0` supported on the
disjoint horizontal circles `p = 0` and `p = 1/2`. -/
theorem exists_distinct_invariant_dirac_standardMapTorus_zero :
    ∃ μ₁ μ₂ : Measure (UnitAddCircle × UnitAddCircle),
      IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μ₂ ∧
      MeasurePreserving (standardMapTorus 0) μ₁ μ₁ ∧
      MeasurePreserving (standardMapTorus 0) μ₂ μ₂ ∧
      μ₁ ≠ μ₂ := by
  let μ₁ : Measure (UnitAddCircle × UnitAddCircle) :=
    (volume : Measure UnitAddCircle).prod (Measure.dirac (0 : UnitAddCircle))
  let μ₂ : Measure (UnitAddCircle × UnitAddCircle) :=
    (volume : Measure UnitAddCircle).prod (Measure.dirac ((1 / 2 : ℝ) : UnitAddCircle))
  have hmp : ∀ p₀ : UnitAddCircle,
      MeasurePreserving (standardMapTorus 0)
        ((volume : Measure UnitAddCircle).prod (Measure.dirac p₀))
        ((volume : Measure UnitAddCircle).prod (Measure.dirac p₀)) := by
    intro p₀
    refine ⟨measurable_standardMapTorus 0, ?_⟩
    ext s hs
    rw [Measure.map_apply (measurable_standardMapTorus 0) hs,
      Measure.prod_apply_symm ((measurable_standardMapTorus 0) hs),
      Measure.prod_apply_symm hs, lintegral_dirac, lintegral_dirac]
    have hpre : (fun q : UnitAddCircle ↦ (q, p₀)) ⁻¹' (standardMapTorus 0 ⁻¹' s) =
        (fun q : UnitAddCircle ↦ q + p₀) ⁻¹' ((fun q : UnitAddCircle ↦ (q, p₀)) ⁻¹' s) := by
      ext q
      simp
    rw [hpre]
    exact (measurePreserving_add_right (volume : Measure UnitAddCircle) p₀).measure_preimage
      (hs.preimage measurable_prodMk_right).nullMeasurableSet
  refine ⟨μ₁, μ₂, inferInstance, inferInstance, hmp 0, hmp ((1 / 2 : ℝ) : UnitAddCircle), ?_⟩
  intro heq
  have hval := congrArg (fun μ : Measure (UnitAddCircle × UnitAddCircle) ↦
    μ (Set.univ ×ˢ ({(0 : UnitAddCircle)} : Set UnitAddCircle))) heq
  have hne : ((1 / 2 : ℝ) : UnitAddCircle) ≠ (0 : UnitAddCircle) := by
    intro h0
    rw [← QuotientAddGroup.mk_zero,
      AddCircle.coe_eq_coe_iff_of_mem_Ico (a := (0 : ℝ))
        (by norm_num : (1 / 2 : ℝ) ∈ Set.Ico 0 (0 + 1))
        (by norm_num : (0 : ℝ) ∈ Set.Ico 0 (0 + 1))] at h0
    norm_num at h0
  simp only [μ₁, μ₂, Measure.prod_prod, UnitAddCircle.measure_univ, one_mul,
    Measure.dirac_apply' _ (measurableSet_singleton (0 : UnitAddCircle)),
    Set.indicator_of_mem (Set.mem_singleton (0 : UnitAddCircle)),
    Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hne)] at hval
  exact one_ne_zero hval

end SharpnessAndWitnesses

end Dynamics

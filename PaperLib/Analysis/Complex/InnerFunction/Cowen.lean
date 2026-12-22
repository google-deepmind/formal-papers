/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.InnerFunction.Conservativity
public import PaperLib.Analysis.Complex.InnerFunction.DoeringMane

import PaperLib.Analysis.Complex.InnerFunction.CowenModel
import PaperLib.Analysis.Complex.InnerFunction.MeromorphicInner
import PaperLib.Analysis.Complex.InnerFunction.OrbitNormalFamily
import PaperLib.Analysis.Complex.InnerFunction.PositiveStepModel
import PaperLib.Analysis.Complex.InnerFunction.ZeroStepModel
import Mathlib.Dynamics.Ergodic.AddCircleAdd
import Mathlib.MeasureTheory.Group.Circle
import Mathlib.NumberTheory.Real.Irrational
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.UnitDisc.Automorphism.Rotation

/-!
# Cowen Classification and Non-Recurrent Doubly Parabolic Inner Functions

Unconditional proofs under standard Lean axioms of Cowen's classification of holomorphic
self-maps of `Metric.ball (0 : ℂ) 1` and the Barański–Fagella–Jarque–Karpińska non-recurrent
doubly parabolic inner function, together with their dynamical and ergodic consequences:

1. **Cowen's classification theorem**: `Complex.cowen_classification`, proving that every
   holomorphic self-map of `Metric.ball (0 : ℂ) 1` with boundary Denjoy–Wolff point admits a
   fundamental set on which it has a doubly parabolic, hyperbolic, or simply parabolic Cowen model.
   The existence of a fundamental set is assembled by Cayley transport to
   `UpperHalfPlane.upperHalfPlaneSet` and splitting on whether the limiting hyperbolic step
   `Complex.uhpOrbitInfStep` vanishes
   (`PaperLib.Analysis.Complex.InnerFunction.ZeroStepModel`) or is strictly positive
   (`PaperLib.Analysis.Complex.InnerFunction.PositiveStepModel`); the classification of models
   on any fundamental set is proved via the direct-limit Riemann surface and Poincaré–Koebe
   uniformization (`PaperLib.Analysis.Complex.InnerFunction.CowenModel`).
2. **Consequences for `CowenType` and ergodicity**: existence and uniqueness of `CowenType`
   for boundary Denjoy–Wolff maps (`Complex.hasCowenType_of_denjoyWolff_sphere`) and all
   holomorphic self-maps of `Metric.ball (0 : ℂ) 1`
   (`Complex.HasCowenType.exists_of_differentiableOn_mapsTo`, `Complex.existsUnique_hasCowenType`),
   unconditional iterate invariance (`Complex.hasCowenType_iterate_iff`), unconditional
   Doering–Mañé–Bonfert ergodicity equivalence
   (`Complex.IsInnerFunction.quasiErgodic_innerRadialMap_iff`), and unconditional iterate
   invariance of boundary ergodicity
   (`Complex.IsInnerFunction.quasiErgodic_innerRadialMap_iterate_iff`) across both
   non-automorphisms and elliptic automorphisms.
3. **BFJK non-recurrent doubly parabolic inner function**:
   `Complex.exists_doublyParabolic_not_conservative_innerFunction`, constructed explicitly via the
   discrete meromorphic Herglotz inner function
   `w ↦ w + ∑' k : ℕ, 2 * 8^(k + 1) * w / (16^(k + 1) - w^2)` conjugated to the unit disk
   (`PaperLib.Analysis.Complex.InnerFunction.MeromorphicInner`), witnessing that doubly
   parabolic inner functions need not have conservative radial boundary maps (sharpness of the
   analytic extension and slow-step recurrence criteria in
   `PaperLib.Analysis.Complex.InnerFunction.Conservativity`).
4. **Explicit witnesses and sharpness examples**: `Complex.existsUnique_hasCowenType_half_mul`
   and `Complex.not_quasiErgodic_innerRadialMap_id_sharpness`.

## Main declarations

* `Complex.cowen_classification`,
  `Complex.exists_doublyParabolic_not_conservative_innerFunction`
* `Complex.hasCowenType_of_denjoyWolff_sphere`,
  `Complex.HasCowenType.exists_of_differentiableOn_mapsTo`,
  `Complex.existsUnique_hasCowenType`,
  `Complex.hasCowenType_iterate_iff`,
  `Complex.IsInnerFunction.quasiErgodic_innerRadialMap_iff`,
  `Complex.IsInnerFunction.quasiErgodic_innerRadialMap_iterate_iff`
* `Complex.existsUnique_hasCowenType_half_mul`,
  `Complex.not_quasiErgodic_innerRadialMap_id_sharpness`
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Real UpperHalfPlane

namespace Complex

/-! ### Section 1: Cowen's Classification Theorem -/

section Classification

/-- **Cowen's Existence and Classification Theorem** (Cowen 1981, *Trans. Amer. Math. Soc.* 265,
69–95, Thm. 3.2): every holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1` with boundary
Denjoy–Wolff point `p ∈ sphere 0 1` admits a fundamental set `V` in `ball 0 1`, and for every
fundamental set `V` of `g` in `ball 0 1`, `g` admits a Cowen model on `V` of doubly parabolic,
hyperbolic, or simply parabolic type. -/
theorem cowen_classification {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ g^[n] z) atTop (𝓝 p)) :
    (∃ V : Set ℂ, IsFundamentalSet g (ball (0 : ℂ) 1) V) ∧
      ∀ V : Set ℂ, IsFundamentalSet g (ball (0 : ℂ) 1) V →
        HasCowenModelFor g V Set.univ (· + 1) ∨
          (∃ l : ℝ, 1 < l ∧
            HasCowenModelFor g V UpperHalfPlane.upperHalfPlaneSet (fun w ↦ (l : ℂ) * w)) ∨
          (∃ s : ℝ, (s = 1 ∨ s = -1) ∧
            HasCowenModelFor g V UpperHalfPlane.upperHalfPlaneSet (fun w ↦ w + (s : ℂ))) := by
  refine ⟨?_, fun V hV ↦ hasCowenModelFor_of_isFundamentalSet hg hmaps hp hconv hV⟩
  obtain ⟨hh, hh_maps, hh_inf⟩ := tendsto_cobounded_uhp_conj hg hmaps hp hconv
  have hex_uhp : ∃ V : Set ℂ,
      IsFundamentalSet (fun w ↦ uhpCayley p (g (uhpInvCayley p w)))
        UpperHalfPlane.upperHalfPlaneSet V := by
    rcases eq_or_lt_of_le (uhpOrbitInfStep_nonneg hh_maps) with hc0 | hc_pos
    · exact exists_isFundamentalSet_uhp_of_infStep_zero hh hh_maps hh_inf hc0.symm
    · exact exists_isFundamentalSet_uhp_of_infStep_pos hh hh_maps hh_inf hc_pos
  obtain ⟨V, hV⟩ := hex_uhp
  exact ⟨uhpInvCayley p '' V, isFundamentalSet_uhp_to_ball hmaps hp hV⟩

end Classification

/-! ### Section 2: Unconditional Cowen-Type and Ergodic Consequences -/

section Consequences

/-- Every holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1` with boundary Denjoy–Wolff point
`p ∈ sphere 0 1` has doubly parabolic, hyperbolic, or simply parabolic Cowen type. -/
theorem hasCowenType_of_denjoyWolff_sphere {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {p : ℂ} (hp : p ∈ sphere (0 : ℂ) 1)
    (hconv : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun n : ℕ ↦ g^[n] z) atTop (𝓝 p)) :
    HasCowenType g .doublyParabolic ∨ HasCowenType g .hyperbolic ∨
      HasCowenType g .simplyParabolic := by
  obtain ⟨⟨V, hV⟩, hmodel⟩ := cowen_classification hg hmaps hp hconv
  rcases hmodel V hV with hdp | ⟨l, hl, hhyp⟩ | ⟨s, hs, hsp⟩
  · exact Or.inl (hasCowenType_doublyParabolic_iff.mpr (hasCowenModel_iff.mpr ⟨V, hdp⟩))
  · exact Or.inr (Or.inl (hasCowenType_hyperbolic_iff.mpr
      ⟨l, hl, hasCowenModel_iff.mpr ⟨V, hhyp⟩⟩))
  · exact Or.inr (Or.inr (hasCowenType_simplyParabolic_iff.mpr
      ⟨s, hs, hasCowenModel_iff.mpr ⟨V, hsp⟩⟩))

/-- **Existence and uniqueness of Cowen type**: every holomorphic self-map `g` of
`Metric.ball (0 : ℂ) 1` has a unique `CowenType`. -/
theorem existsUnique_hasCowenType {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∃! t : CowenType, HasCowenType g t := by
  have hex : ∃ t : CowenType, HasCowenType g t := by
    by_cases haut : IsEllipticAut g
    · obtain ⟨_, _, z₀, hz₀, hgz₀⟩ := isEllipticAut_iff.mp haut
      exact ⟨.elliptic, hasCowenType_elliptic_iff.mpr ⟨hg, hmaps, z₀, hz₀, hgz₀⟩⟩
    · rcases exists_fixedPt_or_denjoy_wolff_sphere hg hmaps haut with
        ⟨z₀, hz₀, hgz₀, _, _⟩ | ⟨_, p, ⟨hp, hconv, _, _, _, _, _⟩, _⟩
      · exact ⟨.elliptic, hasCowenType_elliptic_iff.mpr ⟨hg, hmaps, z₀, hz₀, hgz₀⟩⟩
      · rcases hasCowenType_of_denjoyWolff_sphere hg hmaps hp
          (fun z hz ↦ hconv.tendsto_at hz) with h | h | h
        · exact ⟨.doublyParabolic, h⟩
        · exact ⟨.hyperbolic, h⟩
        · exact ⟨.simplyParabolic, h⟩
  obtain ⟨t, ht⟩ := hex
  exact ⟨t, ht, fun t' ht' ↦ ht'.unique hmaps ht⟩

/-- **Existence of Cowen type**: every holomorphic self-map `g` of `Metric.ball (0 : ℂ) 1` admits a
Cowen dynamical type `t : CowenType`. -/
theorem HasCowenType.exists_of_differentiableOn_mapsTo {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1)) :
    ∃ t : CowenType, HasCowenType g t :=
  (existsUnique_hasCowenType hg hmaps).exists

/-- **Unconditional iterate invariance of Cowen type**: for every holomorphic self-map `g` of
`Metric.ball (0 : ℂ) 1`, every `k ≥ 1`, and every `t : CowenType`, `g` has Cowen type `t` if
and only if `g^[k]` has Cowen type `t`. -/
theorem hasCowenType_iterate_iff {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball (0 : ℂ) 1))
    (hmaps : MapsTo g (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {k : ℕ} (hk : 1 ≤ k) (t : CowenType) :
    HasCowenType g t ↔ HasCowenType (g^[k]) t :=
  HasCowenType.iff_iterate hg hmaps hk (HasCowenType.exists_of_differentiableOn_mapsTo hg hmaps) t

/-- **Unconditional Doering–Mañé–Bonfert Ergodicity Characterization**: for every inner function `g`
that is not an elliptic automorphism, `innerRadialMap g` is quasi-ergodic with respect to
`Complex.unitCircleMeasure` if and only if `g` is elliptic or doubly parabolic. -/
theorem IsInnerFunction.quasiErgodic_innerRadialMap_iff {g : ℂ → ℂ}
    (hg : IsInnerFunction g) (hnot : ¬ IsEllipticAut g) :
    QuasiErgodic (innerRadialMap g) unitCircleMeasure ↔
      HasCowenType g .elliptic ∨ HasCowenType g .doublyParabolic :=
  hg.quasiErgodic_innerRadialMap_iff_of_hasCowenType hnot
    (HasCowenType.exists_of_differentiableOn_mapsTo hg.differentiableOn hg.mapsTo)

private lemma isInnerFunction_const_mul_of_norm_eq_one {c : ℂ} (hc : ‖c‖ = 1) :
    IsInnerFunction (fun z : ℂ ↦ c * z) :=
  isInnerFunction_of_continuousOn_closedBall ((differentiableOn_const c).mul differentiableOn_id)
    (fun z hz ↦ by rw [mem_ball_zero_iff, norm_mul, hc, one_mul]; exact mem_ball_zero_iff.mp hz)
    (continuous_const.mul continuous_id).continuousOn
    (fun z hz ↦ by
      rw [mem_unitCircleSet_iff, norm_mul, hc, one_mul]; exact mem_unitCircleSet_iff.mp hz)

private lemma ergodic_irrational_mul_unitCircleMeasure {θ : ℝ} (hθ : Irrational θ) :
    Ergodic (fun z : ℂ ↦ Complex.exp (2 * Real.pi * θ * I) * z) unitCircleMeasure := by
  have : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  let rot : ℂ → ℂ := fun z ↦ Complex.exp (2 * Real.pi * θ * I) * z
  let a₀ : UnitAddCircle := (θ : UnitAddCircle)
  let f_circ : UnitAddCircle → ℂ := fun t ↦ (AddCircle.toCircle t : ℂ)
  have hmeas_fc : Measurable f_circ :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  have hmap_fc : Measure.map f_circ volume = unitCircleMeasure :=
    map_toCircle_volume_eq_unitCircleMeasure
  have hsemi : ∀ t : UnitAddCircle, rot (f_circ t) = f_circ (a₀ + t) := fun t ↦ by
    dsimp only [rot, f_circ, a₀]
    rw [AddCircle.toCircle_add, AddCircle.toCircle_apply_mk, Circle.coe_mul, Circle.coe_exp]
    congr 1; push_cast; ring_nf
  have hord : addOrderOf a₀ = 0 := by
    by_contra hne
    have hpos : 0 < addOrderOf a₀ := Nat.pos_of_ne_zero hne
    have hcoe : (((addOrderOf a₀ : ℝ) * θ : ℝ) : UnitAddCircle) = 0 := by
      rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
      exact addOrderOf_nsmul_eq_zero a₀
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).mp hcoe
    have hm_eq : (m : ℝ) = (addOrderOf a₀ : ℝ) * θ := by simpa using hm
    have hq : θ = ((m : ℚ) / (addOrderOf a₀ : ℚ) : ℚ) := by
      push_cast
      have hn0 : (addOrderOf a₀ : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
      field_simp [hn0]
      linarith
    exact hθ.ne_rat ((m : ℚ) / (addOrderOf a₀ : ℚ)) hq
  have herg_add : Ergodic (a₀ + ·) (volume : Measure UnitAddCircle) :=
    AddCircle.ergodic_add_left.mpr hord
  have hmp_add : MeasurePreserving (a₀ + ·) (volume : Measure UnitAddCircle) volume :=
    measurePreserving_add_left volume a₀
  have hmp_rot : MeasurePreserving rot unitCircleMeasure unitCircleMeasure := by
    refine ⟨measurable_const_mul _, ?_⟩
    rw [← hmap_fc, Measure.map_map (measurable_const_mul _) hmeas_fc,
      show rot ∘ f_circ = f_circ ∘ (a₀ + ·) from funext hsemi,
      ← Measure.map_map hmeas_fc hmp_add.measurable, hmp_add.map_eq]
  refine Ergodic.of_preimage_eq hmp_rot fun s hs hinv ↦ ?_
  rw [eventuallyEmptyOrUniv_iff']
  have ht_meas : MeasurableSet (f_circ ⁻¹' s) := hmeas_fc hs
  have ht_inv : (a₀ + ·) ⁻¹' (f_circ ⁻¹' s) = f_circ ⁻¹' s := by
    rw [← preimage_comp, show f_circ ∘ (a₀ + ·) = rot ∘ f_circ from (funext hsemi).symm,
      preimage_comp, hinv]
  rcases herg_add.toPreErgodic.ae_empty_or_univ ht_meas.nullMeasurableSet (by rw [ht_inv]) with
      h0 | h1
  · left; rw [ae_eq_empty, ← hmap_fc, Measure.map_apply hmeas_fc hs]; exact ae_eq_empty.mp h0
  · right
    have hc : (f_circ ⁻¹' s)ᶜ =ᵐ[volume] (∅ : Set UnitAddCircle) := by
      simpa [compl_univ] using h1.compl
    have hs_c : sᶜ =ᵐ[unitCircleMeasure] (∅ : Set ℂ) := by
      rw [ae_eq_empty, ← hmap_fc, Measure.map_apply hmeas_fc hs.compl]
      exact ae_eq_empty.mp hc
    simpa using hs_c.compl

private lemma not_quasiErgodic_const_mul_of_pow_eq_one {c : ℂ} {m : ℕ} (hm : 0 < m)
    (hcm : c ^ m = 1) :
    ¬ QuasiErgodic (fun z : ℂ ↦ c * z) unitCircleMeasure := by
  intro hQE
  have : IsProbabilityMeasure unitCircleMeasure := isProbabilityMeasure_unitCircleMeasure
  let S : Set ℂ := {z : ℂ | 0 < (z ^ m).im}
  have hS_open : IsOpen S :=
    isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_pow m))
  have hS_meas : MeasurableSet S := hS_open.measurableSet
  have hinv : (fun z : ℂ ↦ c * z) ⁻¹' S = S := by
    ext z
    simp [S, mul_pow, hcm]
  have hSc_open : IsOpen {z : ℂ | (z ^ m).im < 0} :=
    isOpen_lt (Complex.continuous_im.comp (continuous_pow m)) continuous_const
  let z₀ : ℂ := Complex.exp (↑(Real.pi / (2 * (m : ℝ))) * I)
  have hz₀_circ : z₀ ∈ unitCircleSet := by
    rw [mem_unitCircleSet_iff]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz₀_pow : z₀ ^ m = I := by
    dsimp only [z₀]
    rw [← exp_natCast_mul]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have harg : (m : ℂ) * (↑(Real.pi / (2 * (m : ℝ))) * I) = (Real.pi : ℂ) / 2 * I := by
      push_cast; field_simp [hm0]
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hz₀_mem : z₀ ∈ S := by simp [S, hz₀_pow]
  obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.mp hS_open z₀ hz₀_mem
  have hS_pos : 0 < unitCircleMeasure S :=
    (unitCircleMeasure_ball_pos hz₀_circ hr₀).trans_le (measure_mono hball₀)
  let z₁ : ℂ := Complex.exp (↑(-(Real.pi / (2 * (m : ℝ)))) * I)
  have hz₁_circ : z₁ ∈ unitCircleSet := by
    rw [mem_unitCircleSet_iff]
    exact Complex.norm_exp_ofReal_mul_I _
  have hz₁_pow : z₁ ^ m = -I := by
    dsimp only [z₁]
    rw [← exp_natCast_mul]
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have harg : (m : ℂ) * (↑(-(Real.pi / (2 * (m : ℝ)))) * I) = -((Real.pi : ℂ) / 2) * I := by
      push_cast; field_simp [hm0]
    rw [harg, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg, Complex.cos_pi_div_two, Complex.sin_pi_div_two]
  have hz₁_mem : z₁ ∈ {z : ℂ | (z ^ m).im < 0} := by
    change (z₁ ^ m).im < 0; rw [hz₁_pow]; simp
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hSc_open z₁ hz₁_mem
  have hSc_pos : 0 < unitCircleMeasure Sᶜ :=
    (unitCircleMeasure_ball_pos hz₁_circ hr₁).trans_le
      (measure_mono (hball₁.trans fun (z : ℂ) hz hmem ↦
        lt_asymm (show (z ^ m).im < 0 from hz) (show 0 < (z ^ m).im from hmem)))
  rcases hQE.ae_empty_or_univ hS_meas.nullMeasurableSet (by rw [hinv]) with h0 | h1
  · exact hS_pos.ne' (ae_eq_empty.mp h0)
  · have hcompl : Sᶜ =ᵐ[unitCircleMeasure] (∅ : Set ℂ) := by simpa [compl_univ] using h1.compl
    exact hSc_pos.ne' (ae_eq_empty.mp hcompl)

private lemma quasiErgodic_innerRadialMap_iff_const_mul_of_conj
    {h T M Minv : ℂ → ℂ} (hh : IsInnerFunction h) (hM : IsInnerFunction M)
    (hMinv : IsInnerFunction Minv) (hT : IsInnerFunction T) (hT_meas : Measurable T)
    (hT_ae : innerRadialMap T =ᵐ[unitCircleMeasure] T)
    (hMM : ∀ z ∈ ball (0 : ℂ) 1, M (Minv z) = z)
    (hMinvM : ∀ z ∈ ball (0 : ℂ) 1, Minv (M z) = z)
    (hconj : ∀ z ∈ ball (0 : ℂ) 1, h (M z) = M (T z)) :
    QuasiErgodic (innerRadialMap h) unitCircleMeasure ↔ QuasiErgodic T unitCircleMeasure := by
  have hconj' : ∀ z ∈ ball (0 : ℂ) 1, Minv (h z) = T (Minv z) := fun z hz ↦ by
    have h1 := congrArg Minv (hconj (Minv z) (hMinv.mapsTo hz))
    rw [hMM z hz, hMinvM (T (Minv z)) (hT.mapsTo (hMinv.mapsTo hz))] at h1
    exact h1
  have hT_ns : IsNonsingular T unitCircleMeasure := by
    refine ⟨hT_meas, fun s hs ↦ ?_⟩
    have hpre : innerRadialMap T ⁻¹' s =ᵐ[unitCircleMeasure] T ⁻¹' s :=
      hT_ae.mono fun x hx ↦ by simp only [mem_preimage, hx]
    rw [← measure_congr hpre]
    exact hT.isNonsingular_innerRadialMap.2 s hs
  have hae_comp1 : innerRadialMap h ∘ innerRadialMap M =ᵐ[unitCircleMeasure]
      innerRadialMap M ∘ T := by
    have h1 := hM.ae_innerRadialMap_comp hh.isBoundedHolomorphicOn
    have h2 := hT.ae_innerRadialMap_comp hM.isBoundedHolomorphicOn
    have h3 : innerRadialMap (h ∘ M) = innerRadialMap (M ∘ T) := innerRadialMap_congr_ball hconj
    filter_upwards [h1, h2, hT_ae] with ξ h1' h2' hT'
    change innerRadialMap h (innerRadialMap M ξ) = innerRadialMap M (T ξ)
    calc innerRadialMap h (innerRadialMap M ξ)
        = innerRadialMap (h ∘ M) ξ := h1'.symm
      _ = innerRadialMap (M ∘ T) ξ := congrFun h3 ξ
      _ = innerRadialMap M (innerRadialMap T ξ) := h2'
      _ = innerRadialMap M (T ξ) := by rw [hT']
  have hae_comp2 : innerRadialMap Minv ∘ innerRadialMap h =ᵐ[unitCircleMeasure]
      T ∘ innerRadialMap Minv := by
    have h1 := hh.ae_innerRadialMap_comp hMinv.isBoundedHolomorphicOn
    have h2 := hMinv.ae_innerRadialMap_comp hT.isBoundedHolomorphicOn
    have h3 : innerRadialMap (Minv ∘ h) = innerRadialMap (T ∘ Minv) :=
      innerRadialMap_congr_ball hconj'
    filter_upwards [h1, h2, (hMinv.isNonsingular_innerRadialMap.quasiMeasurePreserving).ae hT_ae]
      with ξ h1' h2' hT'
    change innerRadialMap Minv (innerRadialMap h ξ) = T (innerRadialMap Minv ξ)
    calc innerRadialMap Minv (innerRadialMap h ξ)
        = innerRadialMap (Minv ∘ h) ξ := h1'.symm
      _ = innerRadialMap (T ∘ Minv) ξ := congrFun h3 ξ
      _ = innerRadialMap T (innerRadialMap Minv ξ) := h2'
      _ = T (innerRadialMap Minv ξ) := hT'
  constructor
  · intro hQEh
    refine ⟨hT_ns.quasiMeasurePreserving, ⟨fun s hs hinv ↦ ?_⟩⟩
    let s' : Set ℂ := innerRadialMap Minv ⁻¹' s
    have hs' : NullMeasurableSet s' unitCircleMeasure :=
      hs.preimage hMinv.isNonsingular_innerRadialMap.quasiMeasurePreserving
    have hinv' : innerRadialMap h ⁻¹' s' =ᵐ[unitCircleMeasure] s' := by
      have hpre_ae := (hMinv.isNonsingular_innerRadialMap.quasiMeasurePreserving).ae hinv
      filter_upwards [hae_comp2, hpre_ae] with ξ hcomp hmem
      dsimp only [Function.comp_apply] at hcomp
      change innerRadialMap Minv (innerRadialMap h ξ) ∈ s ↔ innerRadialMap Minv ξ ∈ s
      rw [hcomp]
      exact hmem
    rw [eventuallyEmptyOrUniv_iff']
    rcases hQEh.ae_empty_or_univ hs' hinv' with h0 | h1
    · left
      rw [ae_eq_empty]
      exact (hMinv.isNonsingular_innerRadialMap.measure_preimage_eq_zero_iff₀ hs).mp
        (ae_eq_empty.mp h0)
    · right
      have hc : s'ᶜ =ᵐ[unitCircleMeasure] (∅ : Set ℂ) := by simpa [compl_univ] using h1.compl
      have hsc : unitCircleMeasure sᶜ = 0 :=
        (hMinv.isNonsingular_innerRadialMap.measure_preimage_eq_zero_iff₀ hs.compl).mp
          (ae_eq_empty.mp hc)
      simpa using (ae_eq_empty.mpr hsc).compl
  · intro hQET
    refine ⟨hh.isNonsingular_innerRadialMap.quasiMeasurePreserving, ⟨fun s hs hinv ↦ ?_⟩⟩
    let s' : Set ℂ := innerRadialMap M ⁻¹' s
    have hs' : NullMeasurableSet s' unitCircleMeasure :=
      hs.preimage hM.isNonsingular_innerRadialMap.quasiMeasurePreserving
    have hinv' : T ⁻¹' s' =ᵐ[unitCircleMeasure] s' := by
      have hpre_ae := (hM.isNonsingular_innerRadialMap.quasiMeasurePreserving).ae hinv
      filter_upwards [hae_comp1, hpre_ae] with ξ hcomp hmem
      dsimp only [Function.comp_apply] at hcomp
      change innerRadialMap M (T ξ) ∈ s ↔ innerRadialMap M ξ ∈ s
      rw [← hcomp]
      exact hmem
    rw [eventuallyEmptyOrUniv_iff']
    rcases hQET.ae_empty_or_univ hs' hinv' with h0 | h1
    · left
      rw [ae_eq_empty]
      exact (hM.isNonsingular_innerRadialMap.measure_preimage_eq_zero_iff₀ hs).mp
        (ae_eq_empty.mp h0)
    · right
      have hc : s'ᶜ =ᵐ[unitCircleMeasure] (∅ : Set ℂ) := by simpa [compl_univ] using h1.compl
      have hsc : unitCircleMeasure sᶜ = 0 :=
        (hM.isNonsingular_innerRadialMap.measure_preimage_eq_zero_iff₀ hs.compl).mp
          (ae_eq_empty.mp hc)
      simpa using (ae_eq_empty.mpr hsc).compl

/-- **Unconditional iterate invariance of ergodicity for inner functions**: for every inner
function `g` and every positive integer `k`, `innerRadialMap (g^[k])` is quasi-ergodic with
respect to `Complex.unitCircleMeasure` if and only if `innerRadialMap g` is quasi-ergodic. -/
theorem IsInnerFunction.quasiErgodic_innerRadialMap_iterate_iff {g : ℂ → ℂ}
    (hg : IsInnerFunction g) {k : ℕ} (hk : 0 < k) :
    QuasiErgodic (innerRadialMap (g^[k])) unitCircleMeasure ↔
      QuasiErgodic (innerRadialMap g) unitCircleMeasure := by
  by_cases hnot : ¬ IsEllipticAut g
  · exact hg.quasiErgodic_innerRadialMap_iterate_iff_of_hasCowenType hnot
      (HasCowenType.exists_of_differentiableOn_mapsTo hg.differentiableOn hg.mapsTo) hk
  · rw [not_not] at hnot
    obtain ⟨hg_diff, hbij, a, ha, hga⟩ := isEllipticAut_iff.mp hnot
    have ha_norm : ‖a‖ < 1 := mem_ball_zero_iff.mp ha
    have hneg_norm : ‖-a‖ < 1 := by simpa using ha_norm
    let M : ℂ → ℂ := blaschkeFactor (-a)
    let Minv : ℂ → ℂ := blaschkeFactor a
    have hM_inner : IsInnerFunction M := isInnerFunction_blaschkeFactor hneg_norm
    have hMinv_inner : IsInnerFunction Minv := isInnerFunction_blaschkeFactor ha_norm
    have hMM : ∀ z ∈ ball (0 : ℂ) 1, M (Minv z) = z := fun z hz ↦
      TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha_norm hz
    have hMinvM : ∀ z ∈ ball (0 : ℂ) 1, Minv (M z) = z := fun z hz ↦ by
      have h := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one hneg_norm hz
      simpa [M, Minv, blaschkeFactor_def] using h
    let ginv : ℂ → ℂ := Function.invFunOn g (ball (0 : ℂ) 1)
    have hginv_maps : MapsTo ginv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ hz ↦
      Function.invFunOn_mem (hbij.surjOn hz)
    have hginv_diff : DifferentiableOn ℂ ginv (ball (0 : ℂ) 1) := by
      have hinv := DifferentiableOn.invFunOn hg_diff isOpen_ball hbij.injOn
      rwa [hbij.image_eq] at hinv
    have hginv_left : ∀ z ∈ ball (0 : ℂ) 1, ginv (g z) = z := fun z hz ↦
      hbij.injOn.leftInvOn_invFunOn hz
    let F : ℂ → ℂ := fun z ↦ Minv (g (M z))
    let Finv : ℂ → ℂ := fun z ↦ Minv (ginv (M z))
    have hF_maps : MapsTo F (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦
      hMinv_inner.mapsTo (hg.mapsTo (hM_inner.mapsTo hz))
    have hFinv_maps : MapsTo Finv (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun z hz ↦
      hMinv_inner.mapsTo (hginv_maps (hM_inner.mapsTo hz))
    have hF_diff : DifferentiableOn ℂ F (ball (0 : ℂ) 1) :=
      (hMinv_inner.differentiableOn.comp hg_diff hg.mapsTo).comp
        hM_inner.differentiableOn hM_inner.mapsTo
    have hFinv_diff : DifferentiableOn ℂ Finv (ball (0 : ℂ) 1) :=
      (hMinv_inner.differentiableOn.comp hginv_diff hginv_maps).comp
        hM_inner.differentiableOn hM_inner.mapsTo
    have hFinvF : ∀ z ∈ ball (0 : ℂ) 1, Finv (F z) = z := fun z hz ↦ by
      dsimp only [Finv, F]
      rw [hMM _ (hg.mapsTo (hM_inner.mapsTo hz)), hginv_left _ (hM_inner.mapsTo hz), hMinvM z hz]
    have hF0 : F 0 = 0 := by
      dsimp only [F, M, Minv]
      rw [blaschkeFactor_apply_zero, neg_neg, hga, blaschkeFactor_self]
    obtain ⟨u, hu_norm, hu_eq⟩ := TauCeti.exists_eqOn_const_mul_of_leftInvOn_ball_of_map_zero
      hF_diff hFinv_diff hF_maps hFinv_maps hFinvF hF0
    have hconj : ∀ z ∈ ball (0 : ℂ) 1, g (M z) = M (u * z) := fun z hz ↦ by
      have h1 := congrArg M (hu_eq hz)
      simpa only [F, hMM _ (hg.mapsTo (hM_inner.mapsTo hz))] using h1
    have hconj_iter : ∀ n : ℕ, ∀ z ∈ ball (0 : ℂ) 1, g^[n] (M z) = M (u ^ n * z) := fun n ↦ by
      induction n with
      | zero => intro z _; simp
      | succ n ih =>
        intro z hz
        have huz : u ^ n * z ∈ ball (0 : ℂ) 1 := by
          rw [mem_ball_zero_iff, norm_mul, norm_pow, hu_norm, one_pow, one_mul]
          exact mem_ball_zero_iff.mp hz
        rw [Function.iterate_succ_apply', ih z hz, hconj _ huz, pow_succ', mul_assoc]
    let T : ℂ → ℂ := fun z ↦ u * z
    let Tk : ℂ → ℂ := fun z ↦ u ^ k * z
    have huk_norm : ‖u ^ k‖ = 1 := by rw [norm_pow, hu_norm, one_pow]
    have hT_inner : IsInnerFunction T := isInnerFunction_const_mul_of_norm_eq_one hu_norm
    have hTk_inner : IsInnerFunction Tk := isInnerFunction_const_mul_of_norm_eq_one huk_norm
    have hT_ae : innerRadialMap T =ᵐ[unitCircleMeasure] T :=
      ae_mem_unitCircleSet.mono fun ξ hξ ↦
        innerRadialMap_of_continuousAt hξ (continuous_const.mul continuous_id).continuousAt
    have hTk_ae : innerRadialMap Tk =ᵐ[unitCircleMeasure] Tk :=
      ae_mem_unitCircleSet.mono fun ξ hξ ↦
        innerRadialMap_of_continuousAt hξ (continuous_const.mul continuous_id).continuousAt
    have hQE_lhs : QuasiErgodic (innerRadialMap (g^[k])) unitCircleMeasure ↔
        QuasiErgodic Tk unitCircleMeasure :=
      quasiErgodic_innerRadialMap_iff_const_mul_of_conj (hg.iterate k) hM_inner hMinv_inner
        hTk_inner (measurable_const_mul _) hTk_ae hMM hMinvM (hconj_iter k)
    have hQE_rhs : QuasiErgodic (innerRadialMap g) unitCircleMeasure ↔
        QuasiErgodic T unitCircleMeasure :=
      quasiErgodic_innerRadialMap_iff_const_mul_of_conj hg hM_inner hMinv_inner hT_inner
        (measurable_const_mul _) hT_ae hMM hMinvM hconj
    rw [hQE_lhs, hQE_rhs]
    let θ : ℝ := Complex.arg u / (2 * Real.pi)
    have hu_exp : Complex.exp (2 * Real.pi * θ * I) = u := by
      have harg : (2 : ℂ) * Real.pi * θ * I = ↑(Complex.arg u) * I := by
        dsimp only [θ]; push_cast; field_simp [Real.pi_ne_zero]
      rw [harg]
      simpa [hu_norm] using Complex.norm_mul_exp_arg_mul_I u
    have huk_exp : Complex.exp (2 * Real.pi * ↑((k : ℝ) * θ) * I) = u ^ k := by
      have harg : (2 : ℂ) * Real.pi * ↑((k : ℝ) * θ) * I = (k : ℂ) * (2 * Real.pi * θ * I) := by
        push_cast; ring
      rw [harg, exp_natCast_mul, hu_exp]
    by_cases hθ : Irrational θ
    · have hkθ : Irrational ((k : ℝ) * θ) := by
        rintro ⟨q, hq⟩
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
        refine hθ ⟨q / (k : ℚ), ?_⟩
        push_cast
        have hq' : (q : ℝ) = (k : ℝ) * θ := hq
        rw [hq']
        field_simp [hk0]
      have hTk_eq : Tk = fun z : ℂ ↦ Complex.exp (2 * Real.pi * ↑((k : ℝ) * θ) * I) * z :=
        funext fun z ↦ by dsimp only [Tk]; rw [huk_exp]
      have hT_eq : T = fun z : ℂ ↦ Complex.exp (2 * Real.pi * θ * I) * z :=
        funext fun z ↦ by dsimp only [T]; rw [hu_exp]
      have h1 : QuasiErgodic Tk unitCircleMeasure := by
        rw [hTk_eq]; exact (ergodic_irrational_mul_unitCircleMeasure hkθ).quasiErgodic
      have h2 : QuasiErgodic T unitCircleMeasure := by
        rw [hT_eq]; exact (ergodic_irrational_mul_unitCircleMeasure hθ).quasiErgodic
      exact iff_of_true h1 h2
    · rw [Irrational, not_not] at hθ
      obtain ⟨q, hq⟩ := hθ
      have hden0 : (q.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
      have hqm : (q.den : ℝ) * θ = (q.num : ℝ) := by
        rw [← hq, Rat.cast_def]
        field_simp [hden0]
      have hu_pow : u ^ q.den = 1 := by
        rw [← hu_exp, ← exp_natCast_mul]
        have hmul : (q.den : ℂ) * (2 * Real.pi * θ * I) = (q.num : ℂ) * (2 * Real.pi * I) := by
          have hqmC : (q.den : ℂ) * (θ : ℂ) = (q.num : ℂ) := by exact_mod_cast hqm
          calc (q.den : ℂ) * (2 * Real.pi * θ * I)
              = ((q.den : ℂ) * (θ : ℂ)) * (2 * Real.pi * I) := by ring
            _ = (q.num : ℂ) * (2 * Real.pi * I) := by rw [hqmC]
        rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
      have huk_pow : (u ^ k) ^ q.den = 1 := by
        rw [← pow_mul, mul_comm k q.den, pow_mul, hu_pow, one_pow]
      exact iff_of_false
        (not_quasiErgodic_const_mul_of_pow_eq_one q.pos huk_pow)
        (not_quasiErgodic_const_mul_of_pow_eq_one q.pos hu_pow)

end Consequences

/-! ### Section 3: BFJK Non-Recurrent Doubly Parabolic Inner Function -/

section NonRecurrentDoublyParabolic

/-- **BFJK Non-Recurrent Doubly Parabolic Inner Function** (Barański–Fagella–Jarque–Karpińska
2019, *J. Anal. Math.* 137, Example 1.3): there exists a doubly parabolic inner function on
`Metric.ball (0 : ℂ) 1` whose radial boundary map is not conservative with respect to
`Complex.unitCircleMeasure`. -/
theorem exists_doublyParabolic_not_conservative_innerFunction :
    ∃ g : ℂ → ℂ, IsInnerFunction g ∧ HasCowenType g .doublyParabolic ∧
      ¬ Conservative (innerRadialMap g) unitCircleMeasure :=
  ⟨bfjkDiskInner, hasCowenType_doublyParabolic_bfjkDiskInner_of_exists
    (HasCowenType.exists_of_differentiableOn_mapsTo
      isInnerFunction_bfjkDiskInner.differentiableOn isInnerFunction_bfjkDiskInner.mapsTo)⟩

end NonRecurrentDoublyParabolic

/-! ### Section 4: Explicit Witnesses and Sharpness Examples -/

section StandardAxiomsWitnesses

/-- **Cowen type existence and uniqueness witness**: the contraction `g z = (1 / 2 : ℂ) * z`
admits a unique Cowen type (namely `.elliptic`). -/
theorem existsUnique_hasCowenType_half_mul :
    ∃! t : CowenType, HasCowenType (fun z : ℂ ↦ (1 / 2 : ℂ) * z) t := by
  have hmaps := isFundamentalSet_half_mul.isAbsorbingDomain.mapsTo
  obtain ⟨hell, _⟩ := hasCowenType_half_mul_elliptic
  exact ⟨.elliptic, hell, fun t' ht' ↦ ht'.unique hmaps hell⟩

/-- **Sharpness counterexample for `¬ IsEllipticAut` in ergodicity**: the identity map
`id : ℂ → ℂ` is an inner function whose radial boundary map is NOT quasi-ergodic with respect to
`Complex.unitCircleMeasure`, proving that excluding elliptic automorphisms is sharp in
`Complex.IsInnerFunction.quasiErgodic_innerRadialMap_iff`. -/
theorem not_quasiErgodic_innerRadialMap_id_sharpness :
    IsInnerFunction (id : ℂ → ℂ) ∧
      ¬ QuasiErgodic (innerRadialMap (id : ℂ → ℂ)) unitCircleMeasure :=
  ⟨not_quasiErgodic_innerRadialMap_id.1, not_quasiErgodic_innerRadialMap_id.2.2.2⟩

end StandardAxiomsWitnesses

end Complex

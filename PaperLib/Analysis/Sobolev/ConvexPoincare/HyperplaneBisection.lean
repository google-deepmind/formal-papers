module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.MeasureTheory.Measure.Lebesgue.OrthogonalSlices

/-!
# Coordinate 2-Plane Projections and Convex Hyperplane Bisection

This module defines orthogonal coordinate 2-plane projections and constructs simultaneous
projected-area-halving and zero-integral hyperplane bisections of bounded, open, nonempty convex
domains `S ⊂ EuclideanSpace ℝ (Fin d)`:

1. `ConvexPoincare.coordProj2` projects `EuclideanSpace ℝ (Fin d)` orthogonally onto the 2D
   coordinate plane `(i, j)`.
2. For `i ≠ j` and any bounded, open, nonempty convex set `S` with `∫ x in S, g x = 0`, an
   intermediate-value argument on unit normals `cos θ • eᵢ + sin θ • eⱼ` and volume-bisecting
   hyperplanes of the 2D projection `coordProj2 i j '' S` produces two disjoint bounded, open,
   nonempty convex pieces `S⁺`, `S⁻` covering `S` up to a null hyperplane, each satisfying
   `∫ x in S±, g x = 0` and having at most half the 2D-projected area of `S`.

## Main declarations

* `ConvexPoincare.coordProj2`, `ConvexPoincare.coordProj2_def`: coordinate projection
  `EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 2)` onto coordinates `(i, j)`.
* `ConvexPoincare.convex_hyperplane_bisect`: simultaneous 2D-projection area halving and
  zero-integral hyperplane bisection of a bounded, open, nonempty convex domain.

## References

* L. E. Payne and H. F. Weinberger, *An optimal Poincaré inequality for convex domains*,
  Arch. Rational Mech. Anal. 5 (1960), 286–292.
* M. Bebendorf, *A note on the Poincaré inequality for convex domains*,
  Arch. Math. 80 (2003), 394–398.
* Mats K. Brun, Elyes Ahmed, Jan Martin Nordbotten, Nils Christian Stenseth, *Modeling the
  process of speciation using a multi-scale framework including error estimates*,
  arXiv:2102.04746 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace ConvexPoincare

open Filter MeasureTheory Set
open scoped ENNReal RealInnerProductSpace Topology

/-! ### 1. Coordinate 2-Plane Projections and Hyperplane Nullity -/

/-- Orthogonal coordinate projection from `EuclideanSpace ℝ (Fin d)` onto the two-dimensional
coordinate plane spanned by indices `i` and `j`. -/
@[expose] def coordProj2 {d : ℕ} (i j : Fin d) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  { toFun := fun x ↦ WithLp.toLp 2 ![x i, x j]
    map_add' := fun x y ↦ by
      ext k
      fin_cases k <;> simp
    map_smul' := fun c x ↦ by
      ext k
      fin_cases k <;> simp
    cont := by
      refine Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)) ?_
      refine continuous_pi fun k ↦ ?_
      fin_cases k
      · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) i)
      · exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j) }

/-- Coordinate formula for `coordProj2`. -/
theorem coordProj2_def {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProj2 i j x = WithLp.toLp 2 ![x i, x j] := rfl

private lemma coordProj2_apply_zero {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProj2 i j x 0 = x i := rfl

private lemma coordProj2_apply_one {d : ℕ} (i j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    coordProj2 i j x 1 = x j := rfl

private lemma isOpen_halfSpace_gt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (t : ℝ) : IsOpen {x : E | t < ⟪v, x⟫} :=
  isOpen_lt continuous_const (continuous_const.inner continuous_id)

private lemma isOpen_halfSpace_lt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (t : ℝ) : IsOpen {x : E | ⟪v, x⟫ < t} :=
  isOpen_lt (continuous_const.inner continuous_id) continuous_const

private lemma isClosed_hyperplane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (t : ℝ) : IsClosed {x : E | ⟪v, x⟫ = t} :=
  isClosed_eq (continuous_const.inner continuous_id) continuous_const

private lemma volume_inner_eq_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {v : E} (hv : ‖v‖ = 1) (t : ℝ) :
    volume {x : E | ⟪v, x⟫ = t} = 0 := by
  let e := TauCeti.orthogonalLineEquiv v hv
  have hmp := TauCeti.measurePreserving_orthogonalLineEquiv v hv
  have hpre : e ⁻¹' {x : E | ⟪v, x⟫ = t} = Set.univ ×ˢ ({t} : Set ℝ) := by
    ext ⟨y, s⟩
    simp only [mem_preimage, mem_ofPred_eq, mem_prod, mem_univ, mem_singleton_iff, true_and]
    change ⟪v, TauCeti.orthogonalLineEquiv v hv (y, s)⟫ = t ↔ s = t
    rw [TauCeti.orthogonalLineEquiv_apply, TauCeti.inner_add_smul v hv y s]
  have hmeas : MeasurableSet {x : E | ⟪v, x⟫ = t} := (isClosed_hyperplane v t).measurableSet
  rw [← hmp.measure_preimage hmeas.nullMeasurableSet, hpre, Measure.prod_prod]
  simp

private lemma setIntegral_split_hyperplane {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : MeasurableSet S) {g : E → ℝ} (hg : IntegrableOn g S volume)
    {v : E} (hv : ‖v‖ = 1) (t : ℝ) :
    ∫ x in S, g x =
      (∫ x in {x ∈ S | t < ⟪v, x⟫}, g x) + (∫ x in {x ∈ S | ⟪v, x⟫ < t}, g x) := by
  let Sp := {x ∈ S | t < ⟪v, x⟫}
  let Sm := {x ∈ S | ⟪v, x⟫ < t}
  have hm_m : MeasurableSet Sm := hS.inter (isOpen_halfSpace_lt v t).measurableSet
  have hdisj : Disjoint Sp Sm := by
    rw [Set.disjoint_left]
    intro x h1 h2
    linarith [h1.2, h2.2]
  have hdiff_null : volume (S \ (Sp ∪ Sm)) = 0 := by
    have hsub : S \ (Sp ∪ Sm) ⊆ {x : E | ⟪v, x⟫ = t} := by
      rintro x ⟨hxS, hxnot⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hxnot (Or.inr ⟨hxS, hlt⟩)
      · exact hxnot (Or.inl ⟨hxS, hgt⟩)
    exact le_antisymm ((measure_mono hsub).trans (volume_inner_eq_zero hv t).le) bot_le
  have h_ae : S =ᵐ[volume] (Sp ∪ Sm : Set E) := by
    refine MeasureTheory.ae_eq_set.2 ⟨hdiff_null, ?_⟩
    have hsub : (Sp ∪ Sm) \ S = ∅ := by
      ext x
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ h2 h.1) (fun h ↦ h2 h.1), False.elim⟩
    rw [hsub, measure_empty]
  rw [setIntegral_congr_set h_ae]
  exact setIntegral_union hdisj hm_m (hg.mono_set fun _ h ↦ h.1) (hg.mono_set fun _ h ↦ h.1)

private lemma tendsto_setIntegral_halfSpace {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {S : Set E} (hS : MeasurableSet S) {g : E → ℝ} (hg : IntegrableOn g S volume)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {v : ι → E} {v₀ : E} {t : ι → ℝ} {t₀ : ℝ}
    (hv₀ : ‖v₀‖ = 1) (hv : Tendsto v l (𝓝 v₀)) (ht : Tendsto t l (𝓝 t₀)) :
    Tendsto (fun k ↦ ∫ x in {x ∈ S | t k < ⟪v k, x⟫}, g x) l
      (𝓝 (∫ x in {x ∈ S | t₀ < ⟪v₀, x⟫}, g x)) := by
  have hmeas_k : ∀ k, MeasurableSet {x ∈ S | t k < ⟪v k, x⟫} := fun k ↦
    hS.inter (isOpen_halfSpace_gt (v k) (t k)).measurableSet
  have hmeas_0 : MeasurableSet {x ∈ S | t₀ < ⟪v₀, x⟫} :=
    hS.inter (isOpen_halfSpace_gt v₀ t₀).measurableSet
  have h_eq_k : ∀ k, ∫ x in {x ∈ S | t k < ⟪v k, x⟫}, g x =
      ∫ x, ({x ∈ S | t k < ⟪v k, x⟫}).indicator g x := fun k ↦ by
    rw [← MeasureTheory.integral_indicator (hmeas_k k)]
  have h_eq_0 : ∫ x in {x ∈ S | t₀ < ⟪v₀, x⟫}, g x =
      ∫ x, ({x ∈ S | t₀ < ⟪v₀, x⟫}).indicator g x := by
    rw [← MeasureTheory.integral_indicator hmeas_0]
  simp_rw [h_eq_k, h_eq_0]
  have hnorm_on : IntegrableOn (fun x ↦ ‖g x‖) S volume := hg.norm
  have hbound_int : Integrable (S.indicator (fun x ↦ ‖g x‖)) volume :=
    hnorm_on.integrable_indicator hS
  have hgk_meas : ∀ k, AEStronglyMeasurable
      (({x ∈ S | t k < ⟪v k, x⟫}).indicator g) volume := fun k ↦
    ((hg.mono_set fun _ (hx : _ ∈ {x ∈ S | t k < ⟪v k, x⟫}) ↦ hx.1).integrable_indicator
      (hmeas_k k)).aestronglyMeasurable
  refine tendsto_integral_filter_of_dominated_convergence (S.indicator (fun x ↦ ‖g x‖))
    (Eventually.of_forall hgk_meas)
    (Eventually.of_forall fun k ↦ Eventually.of_forall fun x ↦ ?_)
    hbound_int ?_
  · by_cases hx : x ∈ {x ∈ S | t k < ⟪v k, x⟫}
    · rw [indicator_of_mem hx, indicator_of_mem hx.1]
    · rw [indicator_of_notMem hx, norm_zero]
      exact indicator_nonneg (fun _ _ ↦ norm_nonneg _) x
  · have hae : ∀ᵐ x ∂volume, ⟪v₀, x⟫ ≠ t₀ := by
      rw [ae_iff]
      simpa using volume_inner_eq_zero hv₀ t₀
    filter_upwards [hae] with x hx_ne
    by_cases hxS : x ∈ S
    · have hinner : Tendsto (fun k ↦ ⟪v k, x⟫) l (𝓝 ⟪v₀, x⟫) := hv.inner tendsto_const_nhds
      rcases lt_or_gt_of_ne hx_ne with hlt | hgt
      · have hev : ∀ᶠ k in l, ⟪v k, x⟫ < t k :=
          ((hinner.sub ht).eventually (gt_mem_nhds (sub_neg.2 hlt))).mono fun _ ↦ sub_neg.1
        have hx0 : x ∉ {x ∈ S | t₀ < ⟪v₀, x⟫} := fun h ↦ hlt.not_gt h.2
        rw [indicator_of_notMem hx0]
        refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
        have hk' : x ∉ {x ∈ S | t k < ⟪v k, x⟫} := fun h ↦ hk.not_gt h.2
        dsimp only
        rw [indicator_of_notMem hk']
      · have hev : ∀ᶠ k in l, t k < ⟪v k, x⟫ :=
          ((ht.sub hinner).eventually (gt_mem_nhds (sub_neg.2 hgt))).mono fun _ ↦ sub_neg.1
        have hx0 : x ∈ {x ∈ S | t₀ < ⟪v₀, x⟫} := ⟨hxS, hgt⟩
        rw [indicator_of_mem hx0]
        refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
        have hk' : x ∈ {x ∈ S | t k < ⟪v k, x⟫} := ⟨hxS, hk⟩
        dsimp only
        rw [indicator_of_mem hk']
    · have hx0 : x ∉ {x ∈ S | t₀ < ⟪v₀, x⟫} := fun h ↦ hxS h.1
      rw [indicator_of_notMem hx0]
      refine tendsto_const_nhds.congr fun k ↦ ?_
      have hk' : x ∉ {x ∈ S | t k < ⟪v k, x⟫} := fun h ↦ hxS h.1
      rw [indicator_of_notMem hk']

private lemma isOpen_coordProj2_image {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {S : Set (EuclideanSpace ℝ (Fin d))} (hS : IsOpen S) :
    IsOpen (coordProj2 i j '' S) := by
  rw [isOpen_iff_mem_nhds]
  rintro y ⟨x, hx, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hS x hx
  refine Metric.mem_nhds_iff.2 ⟨r, hr, fun y' hy' ↦ ?_⟩
  let dvec : EuclideanSpace ℝ (Fin d) :=
    (y' 0 - x i) • EuclideanSpace.single i 1 + (y' 1 - x j) • EuclideanSpace.single j 1
  have hnorm_sq : ‖dvec‖ ^ 2 = ‖y' - coordProj2 i j x‖ ^ 2 := by
    have h1 : ∀ k : Fin d, dvec k =
        (if k = i then y' 0 - x i else 0) + (if k = j then y' 1 - x j else 0) := fun k ↦ by
      simp [dvec, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, coordProj2_apply_zero,
      coordProj2_apply_one]
    have heq : ∀ k : Fin d, dvec k ^ 2 =
        (if k = i then (y' 0 - x i) ^ 2 else 0) +
          (if k = j then (y' 1 - x j) ^ 2 else 0) := by
      intro k
      rw [h1 k]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · exact absurd (hki.symm.trans hkj) hij
      · simp [hki, hij]
      · simp [hkj, hij.symm]
      · simp [hki, hkj]
    have hsum : ∑ k : Fin d, dvec k ^ 2 = (y' 0 - x i) ^ 2 + (y' 1 - x j) ^ 2 := by
      simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    simpa [Real.norm_eq_abs, sq_abs] using hsum
  have hdist : dist (x + dvec) x < r := by
    rw [dist_eq_norm, add_sub_cancel_left]
    have hsq : ‖dvec‖ ^ 2 < r ^ 2 := by
      rw [hnorm_sq]
      exact pow_lt_pow_left₀ (by simpa [dist_eq_norm] using hy') (norm_nonneg _) two_ne_zero
    nlinarith [norm_nonneg dvec]
  refine ⟨x + dvec, hball hdist, ?_⟩
  ext k
  fin_cases k
  · simp [dvec, coordProj2_def, hij]
  · simp [dvec, coordProj2_def, hij.symm]

private lemma halfSpace_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (t : ℝ) :
    Convex ℝ {x : E | t < ⟪v, x⟫} := by
  intro x hx y hy a b ha hb hab
  change t < ⟪v, x⟫ at hx
  change t < ⟪v, y⟫ at hy
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab
    simpa [hab] using hy
  · rcases hb.eq_or_lt with rfl | hb_pos
    · simp only [add_zero] at hab
      simpa [hab] using hx
    · change t < ⟪v, a • x + b • y⟫
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : a * t < a * ⟪v, x⟫ := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * t < b * ⟪v, y⟫ := mul_lt_mul_of_pos_left hy hb_pos
      have h3 : (a + b) * t = t := by rw [hab, one_mul]
      linarith

private lemma halfSpace_lt_convex {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) (t : ℝ) :
    Convex ℝ {x : E | ⟪v, x⟫ < t} := by
  intro x hx y hy a b ha hb hab
  change ⟪v, x⟫ < t at hx
  change ⟪v, y⟫ < t at hy
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp only [zero_add] at hab
    simpa [hab] using hy
  · rcases hb.eq_or_lt with rfl | hb_pos
    · simp only [add_zero] at hab
      simpa [hab] using hx
    · change ⟪v, a • x + b • y⟫ < t
      rw [inner_add_right, inner_smul_right, inner_smul_right]
      have h1 : a * ⟪v, x⟫ < a * t := mul_lt_mul_of_pos_left hx ha_pos
      have h2 : b * ⟪v, y⟫ < b * t := mul_lt_mul_of_pos_left hy hb_pos
      have h3 : (a + b) * t = t := by rw [hab, one_mul]
      linarith

/-! ### 2. Hyperplane Bisection on Coordinate 2-Planes -/

private noncomputable def unitCircle2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

private lemma continuous_unitCircle2 : Continuous unitCircle2 := by
  refine Continuous.comp (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 2 ↦ ℝ)) ?_
  refine continuous_pi fun k ↦ ?_
  fin_cases k <;> [exact Real.continuous_cos; exact Real.continuous_sin]

private lemma norm_unitCircle2 (θ : ℝ) : ‖unitCircle2 θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp only [unitCircle2, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Real.norm_eq_abs, sq_abs, Real.cos_sq_add_sin_sq, Real.sqrt_one]

private lemma unitCircle2_add_pi (θ : ℝ) : unitCircle2 (θ + Real.pi) = -unitCircle2 θ := by
  ext k
  fin_cases k <;> simp [unitCircle2, Real.cos_add_pi, Real.sin_add_pi]

private noncomputable def planeVec {d : ℕ} (i j : Fin d) (θ : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  Real.cos θ • EuclideanSpace.single i 1 + Real.sin θ • EuclideanSpace.single j 1

private lemma continuous_planeVec {d : ℕ} (i j : Fin d) : Continuous (planeVec i j) :=
  (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)

private lemma norm_planeVec {d : ℕ} {i j : Fin d} (hij : i ≠ j) (θ : ℝ) :
    ‖planeVec i j θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have heq : ∀ k : Fin d, ‖planeVec i j θ k‖ ^ 2 =
      (if k = i then Real.cos θ ^ 2 else 0) +
        (if k = j then Real.sin θ ^ 2 else 0) := by
    intro k
    simp only [planeVec, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
      smul_eq_mul, Real.norm_eq_abs, sq_abs]
    by_cases hki : k = i <;> by_cases hkj : k = j
    · exact absurd (hki.symm.trans hkj) hij
    · simp [hki, hij]
    · simp [hkj, hij.symm]
    · simp [hki, hkj]
  have hsum : ∑ k : Fin d, ‖planeVec i j θ k‖ ^ 2 = 1 := by
    simp only [heq, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Real.cos_sq_add_sin_sq]
  rw [hsum, Real.sqrt_one]

private lemma planeVec_add_pi {d : ℕ} (i j : Fin d) (θ : ℝ) :
    planeVec i j (θ + Real.pi) = -planeVec i j θ := by
  ext k
  simp [planeVec, Real.cos_add_pi, Real.sin_add_pi]
  ring

private lemma inner_planeVec_eq {d : ℕ} (i j : Fin d) (θ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ⟪planeVec i j θ, x⟫ = ⟪unitCircle2 θ, coordProj2 i j x⟫ := by
  simp only [planeVec, unitCircle2, coordProj2_def, inner_add_left, inner_smul_left,
    EuclideanSpace.inner_single_left, starRingEnd_apply, star_trivial, one_mul]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Given a nonempty bounded open convex set `S ⊂ ℝ^d`, coordinate indices `i ≠ j`, and an
integrable function `g` with zero integral over `S`, there exists an affine hyperplane with unit
normal in the `(i, j)`-plane cutting `S` into two nonempty bounded open convex pieces `S⁺` and
`S⁻` covering `S` up to measure zero, each having zero integral of `g` and at most half the
2D-projected Lebesgue measure of `S` under `coordProj2 i j`. -/
theorem convex_hyperplane_bisect {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    {S : Set (EuclideanSpace ℝ (Fin d))}
    (hS_open : IsOpen S) (hS_bdd : Bornology.IsBounded S) (hS_conv : Convex ℝ S)
    (hS_ne : S.Nonempty)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IntegrableOn g S volume)
    (hS_int : ∫ x in S, g x = 0) :
    ∃ (v : EuclideanSpace ℝ (Fin d)) (t : ℝ), ‖v‖ = 1 ∧
      let Sp := {x ∈ S | t < ⟪v, x⟫}
      let Sm := {x ∈ S | ⟪v, x⟫ < t}
      Sp ⊆ S ∧ Sm ⊆ S ∧
      IsOpen Sp ∧ IsOpen Sm ∧
      Bornology.IsBounded Sp ∧ Bornology.IsBounded Sm ∧
      Convex ℝ Sp ∧ Convex ℝ Sm ∧
      Sp.Nonempty ∧ Sm.Nonempty ∧
      Disjoint Sp Sm ∧
      volume (S \ (Sp ∪ Sm)) = 0 ∧
      ∫ x in Sp, g x = 0 ∧ ∫ x in Sm, g x = 0 ∧
      (volume (coordProj2 i j '' Sp)).toReal ≤
        (1 / 2 : ℝ) * (volume (coordProj2 i j '' S)).toReal ∧
      (volume (coordProj2 i j '' Sm)).toReal ≤
        (1 / 2 : ℝ) * (volume (coordProj2 i j '' S)).toReal := by
  let U : Set (EuclideanSpace ℝ (Fin 2)) := coordProj2 i j '' S
  have hU_open : IsOpen U := isOpen_coordProj2_image hij hS_open
  have hU_bdd : Bornology.IsBounded U := (coordProj2 i j).lipschitzWith.isBounded_image hS_bdd
  have hU_conv : Convex ℝ U := hS_conv.linear_image (coordProj2 i j).toLinearMap
  have hU_ne : U.Nonempty := hS_ne.image (coordProj2 i j)
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  have hU_vol_pos : 0 < volume U := hU_open.measure_pos volume hU_ne
  have hU_vol_lt : volume U < ⊤ := hU_bdd.measure_lt_top
  have hU_real_pos : 0 < (volume U).toReal := ENNReal.toReal_pos hU_vol_pos.ne' hU_vol_lt.ne
  let halfU : ℝ := (1 / 2 : ℝ) * (volume U).toReal
  have h_halfU_pos : 0 < halfU := by dsimp [halfU]; positivity
  have h_halfU_lt : halfU < (volume U).toReal := by dsimp [halfU]; linarith
  obtain ⟨R, hR_pos, hR_sub⟩ :
      ∃ R : ℝ, 0 < R ∧ U ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) R := by
    obtain ⟨R₀, hR₀⟩ := hU_bdd.subset_ball (0 : EuclideanSpace ℝ (Fin 2))
    refine ⟨max R₀ 1, by positivity, hR₀.trans (Metric.ball_subset_ball (le_max_left _ _))⟩
  let Φ : ℝ → ℝ → ℝ := fun θ t ↦ (volume {y ∈ U | t < ⟪unitCircle2 θ, y⟫}).toReal
  have hΦ_eq_int : ∀ θ t, Φ θ t = ∫ _y in {y ∈ U | t < ⟪unitCircle2 θ, y⟫}, (1 : ℝ) := by
    intro θ t
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
  have hΦ_cont_joint : Continuous (Function.uncurry Φ) := by
    rw [continuous_iff_continuousAt]
    rintro ⟨θ₀, t₀⟩
    have hint1 : IntegrableOn (fun _y : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) U volume :=
      integrableOn_const hU_vol_lt.ne
    have hv_tend : Tendsto (fun p : ℝ × ℝ ↦ unitCircle2 p.1)
        (𝓝 (θ₀, t₀)) (𝓝 (unitCircle2 θ₀)) :=
      continuous_unitCircle2.continuousAt.tendsto.comp continuousAt_fst.tendsto
    have ht_tend : Tendsto (fun p : ℝ × ℝ ↦ p.2) (𝓝 (θ₀, t₀)) (𝓝 t₀) :=
      continuousAt_snd.tendsto
    have htend := tendsto_setIntegral_halfSpace hU_meas hint1 (norm_unitCircle2 θ₀) hv_tend ht_tend
    change Tendsto (Function.uncurry Φ) (𝓝 (θ₀, t₀)) (𝓝 (Φ θ₀ t₀))
    rw [hΦ_eq_int θ₀ t₀]
    exact htend.congr fun p ↦ (hΦ_eq_int p.1 p.2).symm
  have hΦ_le_R : ∀ θ t, R ≤ t → Φ θ t = 0 := by
    intro θ t ht
    have hempty : {y ∈ U | t < ⟪unitCircle2 θ, y⟫} = ∅ := by
      ext y
      simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
      intro hy
      have hnorm : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR_sub hy
      have hcs : ⟪unitCircle2 θ, y⟫ ≤ ‖unitCircle2 θ‖ * ‖y‖ := real_inner_le_norm _ _
      rw [norm_unitCircle2, one_mul] at hcs
      linarith
    simp [Φ, hempty]
  have hΦ_ge_negR : ∀ θ t, t ≤ -R → Φ θ t = (volume U).toReal := by
    intro θ t ht
    have heq : {y ∈ U | t < ⟪unitCircle2 θ, y⟫} = U := by
      ext y
      simp only [mem_ofPred_eq, and_iff_left_iff_imp]
      intro hy
      have hnorm : ‖y‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR_sub hy
      have habs : |⟪unitCircle2 θ, y⟫| ≤ ‖unitCircle2 θ‖ * ‖y‖ := abs_real_inner_le_norm _ _
      rw [norm_unitCircle2, one_mul] at habs
      linarith [(abs_le.1 habs).1]
    simp [Φ, heq]
  have hU_sub_ne_top : ∀ A : Set (EuclideanSpace ℝ (Fin 2)), A ⊆ U → volume A ≠ ⊤ := fun A hAU ↦
    (hU_vol_lt.trans_le' (measure_mono hAU)).ne
  have hΦ_strict : ∀ θ t₁ t₂, t₁ < t₂ → Φ θ t₁ = halfU → Φ θ t₂ = halfU → False := by
    intro θ t₁ t₂ ht₁₂ h1 h2
    have h2_pos : 0 < volume {y ∈ U | t₂ < ⟪unitCircle2 θ, y⟫} := by
      by_contra h0
      have h0' : volume {y ∈ U | t₂ < ⟪unitCircle2 θ, y⟫} = 0 := le_antisymm (not_lt.1 h0) bot_le
      have : Φ θ t₂ = 0 := by simp [Φ, h0']
      linarith
    have hne2 : {y ∈ U | t₂ < ⟪unitCircle2 θ, y⟫}.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at h2_pos
    obtain ⟨y₂, hy₂U, hy₂⟩ := hne2
    have hne1 : ∃ y₁ ∈ U, ⟪unitCircle2 θ, y₁⟫ ≤ t₁ := by
      by_contra hno
      push Not at hno
      have heq : {y ∈ U | t₁ < ⟪unitCircle2 θ, y⟫} = U := by
        ext y; exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, hno y hy⟩⟩
      have : Φ θ t₁ = (volume U).toReal := by simp [Φ, heq]
      linarith
    obtain ⟨y₁, hy₁U, hy₁⟩ := hne1
    let φ : ℝ → ℝ := fun s ↦ ⟪unitCircle2 θ, (1 - s) • y₁ + s • y₂⟫
    have hφ_cont : Continuous φ :=
      continuous_const.inner (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
    have hφ0 : φ 0 ≤ t₁ := by simpa [φ] using hy₁
    have hφ1 : t₂ < φ 1 := by simpa [φ] using hy₂
    have hmid_mem : (t₁ + t₂) / 2 ∈ Icc (φ 0) (φ 1) := ⟨by linarith, by linarith⟩
    obtain ⟨s₀, hs₀, hφ_eq⟩ := intermediate_value_Icc zero_le_one hφ_cont.continuousOn hmid_mem
    let y₀ : EuclideanSpace ℝ (Fin 2) := (1 - s₀) • y₁ + s₀ • y₂
    have hy₀U : y₀ ∈ U := hU_conv hy₁U hy₂U (sub_nonneg.2 hs₀.2) hs₀.1 (by ring)
    let W : Set (EuclideanSpace ℝ (Fin 2)) :=
      {y ∈ U | t₁ < ⟪unitCircle2 θ, y⟫ ∧ ⟪unitCircle2 θ, y⟫ < t₂}
    have hW_open : IsOpen W := hU_open.inter
      ((isOpen_halfSpace_gt (unitCircle2 θ) t₁).inter (isOpen_halfSpace_lt (unitCircle2 θ) t₂))
    have hy₀W : y₀ ∈ W :=
      ⟨hy₀U, by dsimp [φ] at hφ_eq; linarith, by dsimp [φ] at hφ_eq; linarith⟩
    have hW_pos : 0 < (volume W).toReal :=
      ENNReal.toReal_pos (hW_open.measure_pos volume ⟨y₀, hy₀W⟩).ne'
        (hU_sub_ne_top W fun _ h ↦ h.1)
    have hdisj : Disjoint W {y ∈ U | t₂ < ⟪unitCircle2 θ, y⟫} := by
      rw [Set.disjoint_left]
      intro y hyW hy2
      linarith [hyW.2.2, hy2.2]
    have hsub : W ∪ {y ∈ U | t₂ < ⟪unitCircle2 θ, y⟫} ⊆ {y ∈ U | t₁ < ⟪unitCircle2 θ, y⟫} := by
      rintro y (hy | hy)
      · exact ⟨hy.1, hy.2.1⟩
      · exact ⟨hy.1, ht₁₂.trans hy.2⟩
    have hm1 : volume (W ∪ {y ∈ U | t₂ < ⟪unitCircle2 θ, y⟫}) ≤
        volume {y ∈ U | t₁ < ⟪unitCircle2 θ, y⟫} :=
      measure_mono hsub
    rw [measure_union hdisj
      (hU_meas.inter (isOpen_halfSpace_gt (unitCircle2 θ) t₂).measurableSet)] at hm1
    have hfin1 : volume {y ∈ U | t₁ < ⟪unitCircle2 θ, y⟫} ≠ ⊤ :=
      hU_sub_ne_top _ fun _ h ↦ h.1
    have hfinW : volume W ≠ ⊤ := hU_sub_ne_top W fun _ h ↦ h.1
    have hfin2 : volume {y ∈ U | t₂ < ⟪unitCircle2 θ, y⟫} ≠ ⊤ :=
      hU_sub_ne_top _ fun _ h ↦ h.1
    have hreal := ENNReal.toReal_mono hfin1 hm1
    rw [ENNReal.toReal_add hfinW hfin2] at hreal
    change (volume W).toReal + Φ θ t₂ ≤ Φ θ t₁ at hreal
    linarith
  have hΦ_exists : ∀ θ : ℝ, ∃ t ∈ Icc (-R) R, Φ θ t = halfU := by
    intro θ
    have hcont_t : Continuous (fun t ↦ Φ θ t) :=
      hΦ_cont_joint.comp (continuous_const.prodMk continuous_id)
    have hmem : halfU ∈ Icc (Φ θ R) (Φ θ (-R)) := by
      rw [hΦ_le_R θ R le_rfl, hΦ_ge_negR θ (-R) le_rfl]
      exact ⟨h_halfU_pos.le, h_halfU_lt.le⟩
    exact intermediate_value_Icc' (by linarith) hcont_t.continuousOn hmem
  let tθ : ℝ → ℝ := fun θ ↦ Classical.choose (hΦ_exists θ)
  have htθ_eq : ∀ θ, Φ θ (tθ θ) = halfU := fun θ ↦ (Classical.choose_spec (hΦ_exists θ)).2
  have hΦ_antitone : ∀ θ t₁ t₂, t₁ ≤ t₂ → Φ θ t₂ ≤ Φ θ t₁ := fun θ t₁ t₂ hle ↦
    ENNReal.toReal_mono (hU_sub_ne_top _ fun _ h ↦ h.1)
      (measure_mono fun _ hy ↦ ⟨hy.1, hle.trans_lt hy.2⟩)
  have htθ_unique : ∀ θ t, Φ θ t = halfU → t = tθ θ := by
    intro θ t ht
    rcases lt_trichotomy t (tθ θ) with hlt | rfl | hgt
    · exact absurd (hΦ_strict θ t (tθ θ) hlt ht (htθ_eq θ)) False.elim
    · rfl
    · exact absurd (hΦ_strict θ (tθ θ) t hgt (htθ_eq θ) ht) False.elim
  have htθ_cont : Continuous tθ := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hlo_gt : halfU < Φ θ₀ (tθ θ₀ - ε) := by
      have hge := hΦ_antitone θ₀ (tθ θ₀ - ε) (tθ θ₀) (by linarith)
      rw [htθ_eq θ₀] at hge
      rcases hge.eq_or_lt with heq | hlt
      · exact absurd (hΦ_strict θ₀ (tθ θ₀ - ε) (tθ θ₀) (by linarith) heq.symm (htθ_eq θ₀))
          False.elim
      · exact hlt
    have hhi_lt : Φ θ₀ (tθ θ₀ + ε) < halfU := by
      have hle := hΦ_antitone θ₀ (tθ θ₀) (tθ θ₀ + ε) (by linarith)
      rw [htθ_eq θ₀] at hle
      rcases hle.eq_or_lt with heq | hlt
      · exact absurd (hΦ_strict θ₀ (tθ θ₀) (tθ θ₀ + ε) (by linarith) (htθ_eq θ₀) heq)
          False.elim
      · exact hlt
    have hc1 : Continuous fun θ ↦ Φ θ (tθ θ₀ - ε) :=
      hΦ_cont_joint.comp (continuous_id.prodMk continuous_const)
    have hc2 : Continuous fun θ ↦ Φ θ (tθ θ₀ + ε) :=
      hΦ_cont_joint.comp (continuous_id.prodMk continuous_const)
    have hnhds : ∀ᶠ θ in 𝓝 θ₀, halfU < Φ θ (tθ θ₀ - ε) ∧ Φ θ (tθ θ₀ + ε) < halfU :=
      (hc1.continuousAt.eventually (lt_mem_nhds hlo_gt)).and
        (hc2.continuousAt.eventually (gt_mem_nhds hhi_lt))
    obtain ⟨δ, hδ, hδ_prop⟩ := Metric.eventually_nhds_iff.1 hnhds
    refine ⟨δ, hδ, fun {θ} hθ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hδ_prop hθ
    rw [← htθ_eq θ] at h1 h2
    have hlt1 : tθ θ₀ - ε < tθ θ := by
      by_contra hle
      exact (hΦ_antitone θ (tθ θ) (tθ θ₀ - ε) (not_lt.1 hle)).not_gt h1
    have hlt2 : tθ θ < tθ θ₀ + ε := by
      by_contra hle
      exact (hΦ_antitone θ (tθ θ₀ + ε) (tθ θ) (not_lt.1 hle)).not_gt h2
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hΦ_lt_eq : ∀ θ t,
      (volume {y ∈ U | ⟪unitCircle2 θ, y⟫ < t}).toReal = Φ (θ + Real.pi) (-t) := by
    intro θ t
    have hset : {y ∈ U | -t < ⟪unitCircle2 (θ + Real.pi), y⟫} =
        {y ∈ U | ⟪unitCircle2 θ, y⟫ < t} := by
      ext y
      simp only [mem_ofPred_eq, unitCircle2_add_pi, inner_neg_left]
      constructor <;> rintro ⟨hy, h⟩ <;> exact ⟨hy, by linarith⟩
    simp [Φ, hset]
  have hΦ_sum : ∀ θ t, Φ θ t + Φ (θ + Real.pi) (-t) = (volume U).toReal := by
    intro θ t
    have h1 : ∫ _y in U, (1 : ℝ) = (volume U).toReal := by
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def]
    have hsplit := setIntegral_split_hyperplane hU_meas
      (integrableOn_const hU_vol_lt.ne :
        IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (1 : ℝ)) U volume)
      (norm_unitCircle2 θ) t
    rw [h1, setIntegral_const, smul_eq_mul, mul_one, Measure.real_def,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def] at hsplit
    rw [← hΦ_lt_eq θ t]
    exact hsplit.symm
  have htθ_odd : ∀ θ, tθ (θ + Real.pi) = -tθ θ := by
    intro θ
    have hsum := hΦ_sum θ (tθ θ)
    rw [htθ_eq θ] at hsum
    have heq : Φ (θ + Real.pi) (-tθ θ) = halfU := by
      dsimp [halfU] at hsum ⊢
      linarith
    exact (htθ_unique (θ + Real.pi) (-tθ θ) heq).symm
  let F : ℝ → ℝ := fun θ ↦ ∫ x in {x ∈ S | tθ θ < ⟪planeVec i j θ, x⟫}, g x
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro θ₀
    exact tendsto_setIntegral_halfSpace hS_open.measurableSet hg (norm_planeVec hij θ₀)
      ((continuous_planeVec i j).continuousAt) htθ_cont.continuousAt
  have hF_pi : F Real.pi = -F 0 := by
    have ht_pi : tθ Real.pi = -tθ 0 := by simpa only [zero_add] using htθ_odd 0
    have hv_pi : planeVec i j Real.pi = -planeVec i j 0 := by
      simpa only [zero_add] using planeVec_add_pi i j 0
    have hset_pi : {x ∈ S | tθ Real.pi < ⟪planeVec i j Real.pi, x⟫} =
        {x ∈ S | ⟪planeVec i j 0, x⟫ < tθ 0} := by
      ext x
      simp only [mem_ofPred_eq, ht_pi, hv_pi, inner_neg_left]
      constructor <;> rintro ⟨hx, h⟩ <;> exact ⟨hx, by linarith⟩
    have hsplit := setIntegral_split_hyperplane hS_open.measurableSet hg
      (norm_planeVec hij 0) (tθ 0)
    rw [hS_int] at hsplit
    change F Real.pi = -F 0
    dsimp [F]
    rw [hset_pi]
    linarith
  obtain ⟨θ₀, _, hF_zero⟩ : ∃ θ₀ ∈ Icc 0 Real.pi, F θ₀ = 0 := by
    rcases le_total (F 0) (F Real.pi) with hle | hle
    · have h0_mem : (0 : ℝ) ∈ Icc (F 0) (F Real.pi) :=
        ⟨by linarith [hF_pi], by linarith [hF_pi]⟩
      exact intermediate_value_Icc Real.pi_pos.le hF_cont.continuousOn h0_mem
    · have h0_mem : (0 : ℝ) ∈ Icc (F Real.pi) (F 0) :=
        ⟨by linarith [hF_pi], by linarith [hF_pi]⟩
      exact intermediate_value_Icc' Real.pi_pos.le hF_cont.continuousOn h0_mem
  let v := planeVec i j θ₀
  let t := tθ θ₀
  let Sp := {x ∈ S | t < ⟪v, x⟫}
  let Sm := {x ∈ S | ⟪v, x⟫ < t}
  have hv_norm : ‖v‖ = 1 := norm_planeVec hij θ₀
  have hSp_sub : Sp ⊆ S := fun _ h ↦ h.1
  have hSm_sub : Sm ⊆ S := fun _ h ↦ h.1
  have hSp_open : IsOpen Sp := hS_open.inter (isOpen_halfSpace_gt v t)
  have hSm_open : IsOpen Sm := hS_open.inter (isOpen_halfSpace_lt v t)
  have hSp_bdd : Bornology.IsBounded Sp := hS_bdd.subset hSp_sub
  have hSm_bdd : Bornology.IsBounded Sm := hS_bdd.subset hSm_sub
  have hSp_conv : Convex ℝ Sp := hS_conv.inter (halfSpace_convex v t)
  have hSm_conv : Convex ℝ Sm := hS_conv.inter (halfSpace_lt_convex v t)
  have hproj_p : coordProj2 i j '' Sp = {y ∈ U | t < ⟪unitCircle2 θ₀, y⟫} := by
    ext y
    simp only [mem_image, Sp, mem_ofPred_eq, U]
    constructor
    · rintro ⟨x, ⟨hxS, hx⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, by
        dsimp only [v] at hx
        simpa only [inner_planeVec_eq i j θ₀ x] using hx⟩
    · rintro ⟨⟨x, hxS, rfl⟩, hy⟩
      exact ⟨x, ⟨hxS, by
        dsimp only [v]
        simpa only [inner_planeVec_eq i j θ₀ x] using hy⟩, rfl⟩
  have hproj_m : coordProj2 i j '' Sm = {y ∈ U | ⟪unitCircle2 θ₀, y⟫ < t} := by
    ext y
    simp only [mem_image, Sm, mem_ofPred_eq, U]
    constructor
    · rintro ⟨x, ⟨hxS, hx⟩, rfl⟩
      exact ⟨⟨x, hxS, rfl⟩, by
        dsimp only [v] at hx
        simpa only [inner_planeVec_eq i j θ₀ x] using hx⟩
    · rintro ⟨⟨x, hxS, rfl⟩, hy⟩
      exact ⟨x, ⟨hxS, by
        dsimp only [v]
        simpa only [inner_planeVec_eq i j θ₀ x] using hy⟩, rfl⟩
  have hSp_proj_vol : (volume (coordProj2 i j '' Sp)).toReal = halfU := by
    rw [hproj_p]; exact htθ_eq θ₀
  have hSm_proj_vol : (volume (coordProj2 i j '' Sm)).toReal = halfU := by
    rw [hproj_m, hΦ_lt_eq θ₀ t]
    have hsum := hΦ_sum θ₀ t
    change Φ θ₀ t + Φ (θ₀ + Real.pi) (-t) = (volume U).toReal at hsum
    rw [show Φ θ₀ t = halfU from htθ_eq θ₀] at hsum
    dsimp [halfU] at hsum ⊢
    linarith
  have hSp_ne : Sp.Nonempty := by
    have hpos : 0 < volume (coordProj2 i j '' Sp) := by
      by_contra h0
      have h0' : volume (coordProj2 i j '' Sp) = 0 := le_antisymm (not_lt.1 h0) bot_le
      rw [h0', ENNReal.toReal_zero] at hSp_proj_vol
      linarith
    have hne : (coordProj2 i j '' Sp).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hpos
    obtain ⟨_, x, hx, _⟩ := hne
    exact ⟨x, hx⟩
  have hSm_ne : Sm.Nonempty := by
    have hpos : 0 < volume (coordProj2 i j '' Sm) := by
      by_contra h0
      have h0' : volume (coordProj2 i j '' Sm) = 0 := le_antisymm (not_lt.1 h0) bot_le
      rw [h0', ENNReal.toReal_zero] at hSm_proj_vol
      linarith
    have hne : (coordProj2 i j '' Sm).Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      simp [hempty] at hpos
    obtain ⟨_, x, hx, _⟩ := hne
    exact ⟨x, hx⟩
  have hdisj : Disjoint Sp Sm := by
    rw [Set.disjoint_left]; intro x h1 h2; linarith [h1.2, h2.2]
  have hdiff_null : volume (S \ (Sp ∪ Sm)) = 0 := by
    have hsub : S \ (Sp ∪ Sm) ⊆ {x : EuclideanSpace ℝ (Fin d) | ⟪v, x⟫ = t} := by
      rintro x ⟨hxS, hxnot⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hxnot (Or.inr ⟨hxS, hlt⟩)
      · exact hxnot (Or.inl ⟨hxS, hgt⟩)
    exact le_antisymm ((measure_mono hsub).trans (volume_inner_eq_zero hv_norm t).le) bot_le
  have hSp_int : ∫ x in Sp, g x = 0 := hF_zero
  have hSm_int : ∫ x in Sm, g x = 0 := by
    have hsplit := setIntegral_split_hyperplane hS_open.measurableSet hg hv_norm t
    change ∫ x in S, g x = (∫ x in Sp, g x) + (∫ x in Sm, g x) at hsplit
    rw [hS_int, hSp_int, zero_add] at hsplit
    exact hsplit.symm
  refine ⟨v, t, hv_norm, hSp_sub, hSm_sub, hSp_open, hSm_open, hSp_bdd, hSm_bdd, hSp_conv,
    hSm_conv, hSp_ne, hSm_ne, hdisj, hdiff_null, hSp_int, hSm_int, hSp_proj_vol.le,
    hSm_proj_vol.le⟩

end ConvexPoincare

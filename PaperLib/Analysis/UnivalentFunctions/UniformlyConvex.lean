module

public import PaperLib.Analysis.UnivalentFunctions.DiscStarlike

import Mathlib.Analysis.Calculus.Deriv.Pow
import PaperLib.Analysis.Complex.StarlikeRadius.TranscendentalKernels

/-!
# Uniformly Convex and Parabolic Starlike Univalent Functions

This module develops Goodman's class $\mathcal{UCV}$ of uniformly convex analytic functions on
`Metric.ball (0 : ℂ) 1` (`Complex.IsUniformlyConvex`), its Alexander duality with Rønning's class
$\mathcal{S}_p$ of parabolic starlike functions (`PaperLib.Complex.IsParabolicStarlike`), sharp
inclusions into starlike and convex functions of order `1 / 2`, analytic convexity, univalence,
second Taylor coefficient bounds, the disc-convex inclusion from `Complex.IsDiscConvex (1 / 2)`,
Rønning's and Goodman's Taylor coefficient sufficiency criteria, and positive, quadratic, and Koebe
obstruction witnesses.

## Main declarations

- `Complex.IsUniformlyConvex`, `Complex.isUniformlyConvex_def`, `Complex.isUniformlyConvex_iff`,
  `Complex.IsUniformlyConvex.isNormalizedAnalytic`, `Complex.IsUniformlyConvex.deriv_ne_zero`,
  `Complex.IsUniformlyConvex.norm_mul_deriv_deriv_div_lt_re`, `Complex.IsUniformlyConvex.congr`,
  `Complex.IsUniformlyConvex.comp_conj_mul`: definition and invariance properties of
  $\mathcal{UCV}$.
- `Complex.isUniformlyConvex_iff_isParabolicStarlike`,
  `Complex.IsParabolicStarlike.isStarlikeOfOrder_half`, `Complex.IsParabolicStarlike.isSchlicht`,
  `Complex.IsParabolicStarlike.norm_taylorCoeffZero_two_le`,
  `Complex.IsUniformlyConvex.isConvexOfOrder_half`, `Complex.IsUniformlyConvex.isConvexAnalytic`,
  `Complex.IsUniformlyConvex.isSchlicht`, `Complex.IsUniformlyConvex.norm_taylorCoeffZero_two_le`:
  Alexander duality between $\mathcal{UCV}$ and $\mathcal{S}_p$, order-`1 / 2` inclusions,
  univalence, and second-coefficient estimates.
- `Complex.isUniformlyConvex_of_isDiscConvex_half`, `Complex.isParabolicStarlike_of_tsum_le`,
  `Complex.isUniformlyConvex_of_tsum_two_mul_sub_one_le`,
  `Complex.isUniformlyConvex_of_tsum_mul_pred_le`: disc-convexity inclusion and Rønning–Goodman
  Taylor coefficient criteria.
- `Complex.isUniformlyConvex_id`, `Complex.not_isUniformlyConvex_const`,
  `Complex.not_isUniformlyConvex_koebeFun`, `Complex.not_isParabolicStarlike_koebeFun`,
  `Complex.isParabolicStarlike_add_mul_sq`, `Complex.isUniformlyConvex_add_mul_sq`: positive,
  constant, Koebe obstruction, and quadratic polynomial witnesses.

## References

* Koneri Chandrasekran, Devasir John Prabhakaran, *Geometric properties of Clausen's
  Hypergeometric Function $_3F_2(a,b,c;d,e;z)$*, arXiv:1912.11821 (2019) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Private analytic and series helpers -/

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

private lemma conj_unit_mem_ball {u z : ℂ} (hu : ‖u‖ = 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    u * z ∈ Metric.ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, norm_mul, hu, one_mul]
  exact mem_ball_zero_iff.mp hz

private lemma isNormalizedAnalytic_conj_unit {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {u : ℂ} (hu : ‖u‖ = 1) :
    IsNormalizedAnalytic (fun z ↦ u⁻¹ * f (u * z)) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv (fun w ↦ u⁻¹ * f (u * w)) z = deriv f (u * z)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hmaps : MapsTo (fun z : ℂ ↦ u * z) (Metric.ball 0 1) (Metric.ball 0 1) :=
    fun _ hz ↦ conj_unit_mem_ball hu hz
  have hdiff : DifferentiableOn ℂ (fun z ↦ u⁻¹ * f (u * z)) (Metric.ball 0 1) :=
    (differentiableOn_const u⁻¹).mul
      (hf.differentiableOn.comp ((differentiableOn_const u).mul differentiableOn_id) hmaps)
  have hd : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt (fun w ↦ u⁻¹ * f (u * w)) (deriv f (u * z)) z := fun z hz ↦ by
    have hfd : HasDerivAt f (deriv f (u * z)) (u * z) :=
      (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds (hmaps hz))).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id' z).const_mul u
    exact ((hfd.comp z hlin).const_mul u⁻¹).congr_deriv
      (by rw [mul_comm (deriv f (u * z)) u, inv_mul_cancel_left₀ hu0])
  exact ⟨isNormalizedAnalytic_iff.mpr ⟨hdiff, by simp [hf.map_zero],
    by simpa [hf.deriv_zero] using (hd 0 (mem_ball_self one_pos)).deriv⟩,
    fun z hz ↦ (hd z hz).deriv⟩

private lemma hasSum_dslope_taylorCoeffZero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ taylorCoeffZero f (n + 1) * z ^ n) (dslope f 0 z) := by
  by_cases hz0 : z = 0
  · subst hz0
    rw [hf.dslope_zero]
    have h1 : taylorCoeffZero f 1 = 1 := by simp [taylorCoeffZero_one, hf.deriv_zero]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ ?_
    cases n with
    | zero => simp [h1]
    | succ n => simp
  · have hsum := hasSum_taylorCoeffZero_mul_pow hf.differentiableOn hz
    rw [← hasSum_nat_add_iff' 1] at hsum
    simp only [Finset.sum_range_one, taylorCoeffZero_zero, hf.map_zero, zero_mul, sub_zero]
      at hsum
    rw [hf.dslope_eq_div hz0, div_eq_mul_inv]
    exact (hsum.mul_right z⁻¹).congr_fun fun n ↦ by
      rw [pow_succ]
      simp [mul_assoc, hz0]

private lemma taylorCoeffZero_dslope {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (n : ℕ) :
    taylorCoeffZero (dslope f 0) n = taylorCoeffZero f (n + 1) :=
  taylorCoeffZero_eq_of_hasSum_on_ball (fun _ hz ↦ hasSum_dslope_taylorCoeffZero hf hz) n

private lemma deriv_logDerivNormalized_zero {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    deriv (logDerivNormalized f) 0 = taylorCoeffZero f 2 := by
  have hg : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) := hf.differentiableOn_dslope
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg1 : DifferentiableAt ℂ (deriv (dslope f 0)) 0 :=
    (hg.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds h0)
  have hg0 : DifferentiableAt ℂ (dslope f 0) 0 := hg.differentiableAt (isOpen_ball.mem_nhds h0)
  have hq : DifferentiableAt ℂ (fun z ↦ deriv (dslope f 0) z / dslope f 0 z) 0 :=
    hg1.div hg0 (by rw [hf.dslope_zero]; exact one_ne_zero)
  have hd : HasDerivAt (logDerivNormalized f) (deriv (dslope f 0) 0 / dslope f 0 0) 0 := by
    have hmul := ((hasDerivAt_id' (0 : ℂ)).fun_mul hq.hasDerivAt).const_add (1 : ℂ)
    have hcon : HasDerivAt (logDerivNormalized f)
        (1 * (deriv (dslope f 0) 0 / dslope f 0 0) +
          0 * deriv (fun z ↦ deriv (dslope f 0) z / dslope f 0 z) 0) 0 :=
      hmul.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        rw [logDerivNormalized_def, mul_div_assoc])
    simpa using hcon
  rw [hd.deriv, hf.dslope_zero, div_one, ← taylorCoeffZero_one (dslope f 0),
    taylorCoeffZero_dslope hf 1]

private lemma mul_deriv_properties {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    IsNormalizedAnalytic (fun z ↦ z * deriv f z) ∧
      (∀ z : ℂ, dslope (fun w ↦ w * deriv f w) 0 z = deriv f z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) 1,
        logDerivNormalized (fun w ↦ w * deriv f w) z =
          1 + z * deriv (deriv f) z / deriv f z := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_at0 : HasDerivAt g (deriv f 0) 0 := by
    have hd0 := (hf1.differentiableAt (isOpen_ball.mem_nhds h0)).hasDerivAt
    simpa using (hasDerivAt_id' (0 : ℂ)).fun_mul hd0
  have hgA : IsNormalizedAnalytic g :=
    isNormalizedAnalytic_iff.mpr
      ⟨differentiableOn_id.mul hf1, by simp [g], hg_at0.deriv.trans hf.deriv_zero⟩
  have hdslope : ∀ z : ℂ, dslope g 0 z = deriv f z := fun z ↦ by
    by_cases hz0 : z = 0
    · subst hz0; rw [dslope_same, hg_at0.deriv]
    · rw [hgA.dslope_eq_div hz0, show g z = z * deriv f z from rfl, mul_div_cancel_left₀ _ hz0]
  have hlog : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      logDerivNormalized (fun w ↦ w * deriv f w) z =
        1 + z * deriv (deriv f) z / deriv f z := fun z _ ↦ by
    rw [logDerivNormalized_def, show dslope g 0 = deriv f from funext hdslope]
  exact ⟨hgA, hdslope, hlog⟩

private lemma taylorCoeffZero_mul_deriv_two {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) :
    taylorCoeffZero (fun z ↦ z * deriv f z) 2 = 2 * taylorCoeffZero f 2 := by
  have hev : (fun z ↦ z * deriv f z) =ᶠ[𝓝 (0 : ℂ)] ruscheweyhOp 2 f :=
    ((ruscheweyhOp_two_eqOn hf.differentiableOn).eventuallyEq_of_mem
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))).symm
  rw [taylorCoeffZero_def, hev.iteratedDeriv_eq, ← taylorCoeffZero_def,
    taylorCoeffZero_ruscheweyhOp_succ 2 hf.differentiableOn 1]
  simp [ascPochhammer_one]

private lemma taylorCoeffZero_koebeFun_two : taylorCoeffZero koebeFun 2 = 2 := by
  have hkeq : koebeFun = ruscheweyhKernel 2 := by
    ext z
    rw [koebeFun_apply, ruscheweyhKernel_apply, div_eq_mul_inv,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ofReal_natCast, cpow_neg, cpow_natCast]
  rw [hkeq]
  simp [Nat.factorial]

/-! ### Uniformly convex class $\mathcal{UCV}$ -/

section UniformlyConvexClass

/-- Goodman's class $\mathcal{UCV}$ of uniformly convex analytic functions on
`Metric.ball (0 : ℂ) 1`: normalized analytic functions `f ∈ Complex.IsNormalizedAnalytic` with
nonvanishing derivative satisfying
`‖z * deriv (deriv f) z / deriv f z‖ < (1 + z * deriv (deriv f) z / deriv f z).re` throughout
`Metric.ball (0 : ℂ) 1`. -/
def IsUniformlyConvex (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖z * deriv (deriv f) z / deriv f z‖ < (1 + z * deriv (deriv f) z / deriv f z).re

/-- Definitional characterization of `Complex.IsUniformlyConvex`. -/
theorem isUniformlyConvex_def {f : ℂ → ℂ} :
    IsUniformlyConvex f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖z * deriv (deriv f) z / deriv f z‖ < (1 + z * deriv (deriv f) z / deriv f z).re :=
  Iff.rfl

/-- Simp and grind characterization of `Complex.IsUniformlyConvex`. -/
@[simp, grind =]
theorem isUniformlyConvex_iff {f : ℂ → ℂ} :
    IsUniformlyConvex f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1,
          ‖z * deriv (deriv f) z / deriv f z‖ < (1 + z * deriv (deriv f) z / deriv f z).re :=
  Iff.rfl

/-- Every function in `Complex.IsUniformlyConvex` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsUniformlyConvex.isNormalizedAnalytic {f : ℂ → ℂ} (hf : IsUniformlyConvex f) :
    IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsUniformlyConvex` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUniformlyConvex.deriv_ne_zero {f : ℂ → ℂ} (hf : IsUniformlyConvex f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 := hf.2.1 z hz

/-- Every function in `Complex.IsUniformlyConvex` satisfies the parabolic inequality
`‖z * deriv (deriv f) z / deriv f z‖ < (1 + z * deriv (deriv f) z / deriv f z).re` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUniformlyConvex.norm_mul_deriv_deriv_div_lt_re {f : ℂ → ℂ}
    (hf : IsUniformlyConvex f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv (deriv f) z / deriv f z‖ < (1 + z * deriv (deriv f) z / deriv f z).re :=
  hf.2.2 z hz

/-- Membership in `Complex.IsUniformlyConvex` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsUniformlyConvex.congr {f₁ f₂ : ℂ → ℂ} (hf : IsUniformlyConvex f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsUniformlyConvex f₂ := by
  have hd1 := deriv_eqOn_of_eqOn_ball heq
  have hd2 := deriv_eqOn_of_eqOn_ball hd1
  refine isUniformlyConvex_iff.mpr ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · rw [← hd1 hz]; exact hf.deriv_ne_zero hz
  · rw [← hd1 hz, ← hd2 hz]; exact hf.norm_mul_deriv_deriv_div_lt_re hz

/-- Rotational invariance of `Complex.IsUniformlyConvex`: for `‖u‖ = 1` and
`IsUniformlyConvex f`, the rotated function `z ↦ u⁻¹ * f (u * z)` also belongs to
`Complex.IsUniformlyConvex`. -/
theorem IsUniformlyConvex.comp_conj_mul {f : ℂ → ℂ} (hf : IsUniformlyConvex f)
    {u : ℂ} (hu : ‖u‖ = 1) : IsUniformlyConvex (fun z ↦ u⁻¹ * f (u * z)) := by
  let g : ℂ → ℂ := fun z ↦ u⁻¹ * f (u * z)
  obtain ⟨hgA, hd1⟩ := isNormalizedAnalytic_conj_unit hf.isNormalizedAnalytic hu
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hd1_eq : Set.EqOn (deriv g) (fun w ↦ deriv f (u * w)) (Metric.ball 0 1) := hd1
  have hd2 : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      deriv (deriv g) z = deriv (deriv f) (u * z) * u := fun z hz ↦ by
    have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := conj_unit_mem_ball hu hz
    have heq_nhds : deriv g =ᶠ[𝓝 z] fun w ↦ deriv f (u * w) :=
      hd1_eq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)
    have hf2 : HasDerivAt (deriv f) (deriv (deriv f) (u * z)) (u * z) :=
      (hf1.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
    have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
      simpa using (hasDerivAt_id' z).const_mul u
    exact heq_nhds.deriv_eq.trans (hf2.comp z hlin).deriv
  refine isUniformlyConvex_iff.mpr ⟨hgA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [hd1 z hz]
    exact hf.deriv_ne_zero (conj_unit_mem_ball hu hz)
  · have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := conj_unit_mem_ball hu hz
    have hquot : z * deriv (deriv g) z / deriv g z =
        (u * z) * deriv (deriv f) (u * z) / deriv f (u * z) := by
      rw [hd1 z hz, hd2 z hz]
      ring
    rw [hquot]
    exact hf.norm_mul_deriv_deriv_div_lt_re huz

end UniformlyConvexClass

/-! ### Alexander duality with parabolic starlikeness and order inclusions -/

section AlexanderAndOrders

/-- **Rønning's Alexander-type characterization of `Complex.IsUniformlyConvex`:**
a function `f` is uniformly convex if and only if `f ∈ Complex.IsNormalizedAnalytic` and
`z ↦ z * deriv f z` belongs to `PaperLib.Complex.IsParabolicStarlike`. -/
theorem isUniformlyConvex_iff_isParabolicStarlike {f : ℂ → ℂ} :
    IsUniformlyConvex f ↔
      IsNormalizedAnalytic f ∧
        PaperLib.Complex.IsParabolicStarlike (fun z ↦ z * deriv f z) := by
  constructor
  · intro hf
    have hfA := hf.isNormalizedAnalytic
    obtain ⟨hgA, hdslope, hlog⟩ := mul_deriv_properties hfA
    refine ⟨hfA, ?_⟩
    rw [PaperLib.Complex.isParabolicStarlike_iff,
      PaperLib.Complex.isMaMindaStarlike_iff_mapsTo
        PaperLib.Complex.differentiableOn_parabolicKernel
        PaperLib.Complex.injOn_parabolicKernel
        PaperLib.Complex.parabolicKernel_zero]
    refine ⟨hgA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hdslope z]; exact hf.deriv_ne_zero hz
    · rw [PaperLib.Complex.image_parabolicKernel_ball, Set.mem_ofPred_eq, hlog z hz,
        add_sub_cancel_left]
      exact hf.norm_mul_deriv_deriv_div_lt_re hz
  · rintro ⟨hfA, hg⟩
    rw [PaperLib.Complex.isParabolicStarlike_iff,
      PaperLib.Complex.isMaMindaStarlike_iff_mapsTo
        PaperLib.Complex.differentiableOn_parabolicKernel
        PaperLib.Complex.injOn_parabolicKernel
        PaperLib.Complex.parabolicKernel_zero] at hg
    obtain ⟨_, hne, hmaps⟩ := hg
    obtain ⟨_, hdslope, hlog⟩ := mul_deriv_properties hfA
    refine isUniformlyConvex_iff.mpr ⟨hfA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [← hdslope z]; exact hne z hz
    · have hmem := hmaps z hz
      rw [PaperLib.Complex.image_parabolicKernel_ball, Set.mem_ofPred_eq, hlog z hz,
        add_sub_cancel_left] at hmem
      exact hmem

/-- Every parabolic starlike function belongs to `Complex.IsStarlikeOfOrder (1 / 2)`. -/
theorem IsParabolicStarlike.isStarlikeOfOrder_half {f : ℂ → ℂ}
    (hf : PaperLib.Complex.IsParabolicStarlike f) :
    IsStarlikeOfOrder (1 / 2) f := by
  rw [PaperLib.Complex.isParabolicStarlike_iff,
    PaperLib.Complex.isMaMindaStarlike_iff_mapsTo
      PaperLib.Complex.differentiableOn_parabolicKernel
      PaperLib.Complex.injOn_parabolicKernel
      PaperLib.Complex.parabolicKernel_zero] at hf
  obtain ⟨hfA, hne, hmaps⟩ := hf
  refine isStarlikeOfOrder_iff.mpr ⟨isNormalizedHolomorphicOn_ball_iff.mpr hfA, hne, fun z hz ↦ ?_⟩
  have hmem := hmaps z hz
  rw [PaperLib.Complex.image_parabolicKernel_ball, Set.mem_ofPred_eq] at hmem
  have h1 : (1 - logDerivNormalized f z).re ≤ ‖1 - logDerivNormalized f z‖ := re_le_norm _
  rw [norm_sub_rev, sub_re, one_re] at h1
  linarith

/-- Every parabolic starlike function is univalent on `Metric.ball (0 : ℂ) 1`
(`Complex.IsSchlicht`). -/
theorem IsParabolicStarlike.isSchlicht {f : ℂ → ℂ}
    (hf : PaperLib.Complex.IsParabolicStarlike f) : IsSchlicht f :=
  (IsParabolicStarlike.isStarlikeOfOrder_half hf).isSchlicht (by norm_num)

/-- Second-coefficient bound for `PaperLib.Complex.IsParabolicStarlike`:
`‖taylorCoeffZero f 2‖ ≤ 1`. -/
theorem IsParabolicStarlike.norm_taylorCoeffZero_two_le {f : ℂ → ℂ}
    (hf : PaperLib.Complex.IsParabolicStarlike f) :
    ‖taylorCoeffZero f 2‖ ≤ 1 := by
  have hf_half := IsParabolicStarlike.isStarlikeOfOrder_half hf
  have hcar := hf_half.isNormalizedCaratheodory
  have hbd := hcar.norm_iteratedDeriv_zero_div_factorial_le (n := 1) le_rfl
  rw [iteratedDeriv_one, Nat.factorial_one, Nat.cast_one, div_one] at hbd
  have hf_spec := isStarlikeOfOrder_iff.mp hf_half
  have hfA : IsNormalizedAnalytic f := isNormalizedHolomorphicOn_ball_iff.mp hf_spec.1
  have hld_diff : DifferentiableAt ℂ (logDerivNormalized f) 0 :=
    (differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hfA.differentiableOn hf_spec.2.1).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hp_deriv :
      deriv (fun z ↦ (logDerivNormalized f z - ((1 / 2 : ℝ) : ℂ)) /
        ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)) 0 = 2 * taylorCoeffZero f 2 := by
    have hd := ((hld_diff.hasDerivAt.sub_const ((1 / 2 : ℝ) : ℂ)).div_const
      ((1 - (1 / 2 : ℝ) : ℝ) : ℂ)).deriv
    rw [deriv_logDerivNormalized_zero hfA] at hd
    rw [hd]
    push_cast
    ring
  rw [hp_deriv, norm_mul, norm_ofNat] at hbd
  linarith

/-- Every uniformly convex function is convex of order `1 / 2`. -/
theorem IsUniformlyConvex.isConvexOfOrder_half {f : ℂ → ℂ} (hf : IsUniformlyConvex f) :
    IsConvexOfOrder (1 / 2) f := by
  obtain ⟨hfA, hg⟩ := isUniformlyConvex_iff_isParabolicStarlike.mp hf
  exact isConvexOfOrder_iff_isStarlikeOfOrder.mpr
    ⟨hfA, IsParabolicStarlike.isStarlikeOfOrder_half hg⟩

/-- Every uniformly convex function belongs to `Complex.IsConvexAnalytic`. -/
theorem IsUniformlyConvex.isConvexAnalytic {f : ℂ → ℂ} (hf : IsUniformlyConvex f) :
    IsConvexAnalytic f := by
  have hc := hf.isConvexOfOrder_half
  exact isConvexAnalytic_iff.mpr ⟨hc.isNormalizedAnalytic, fun z hz ↦ hc.deriv_ne_zero hz,
    fun z hz ↦ by linarith [hc.re_one_add_mul_deriv_div_gt hz]⟩

/-- Every uniformly convex function is univalent on `Metric.ball (0 : ℂ) 1`
(`Complex.IsSchlicht`). -/
theorem IsUniformlyConvex.isSchlicht {f : ℂ → ℂ} (hf : IsUniformlyConvex f) : IsSchlicht f :=
  hf.isConvexAnalytic.isSchlicht

/-- Second-coefficient bound for `Complex.IsUniformlyConvex`:
`‖taylorCoeffZero f 2‖ ≤ 1 / 2`. -/
theorem IsUniformlyConvex.norm_taylorCoeffZero_two_le {f : ℂ → ℂ} (hf : IsUniformlyConvex f) :
    ‖taylorCoeffZero f 2‖ ≤ 1 / 2 := by
  obtain ⟨hfA, hg⟩ := isUniformlyConvex_iff_isParabolicStarlike.mp hf
  have hbd := IsParabolicStarlike.norm_taylorCoeffZero_two_le hg
  rw [taylorCoeffZero_mul_deriv_two hfA, norm_mul, norm_ofNat] at hbd
  linarith

end AlexanderAndOrders

/-! ### Disc-convex inclusion and Rønning–Goodman coefficient criteria -/

section CoefficientCriteria

/-- Every function in `Complex.IsDiscConvex (1 / 2)` is uniformly convex
(`Complex.IsUniformlyConvex`). -/
theorem isUniformlyConvex_of_isDiscConvex_half {f : ℂ → ℂ} (hf : IsDiscConvex (1 / 2) f) :
    IsUniformlyConvex f :=
  isUniformlyConvex_iff_isParabolicStarlike.mpr
    ⟨hf.isNormalizedAnalytic, hf.isDiscStarlike_mul_deriv.isParabolicStarlike⟩

/-- **Rønning's coefficient criterion for `PaperLib.Complex.IsParabolicStarlike`:** if
`f ∈ Complex.IsNormalizedAnalytic` and
`∑' n : ℕ, (2 * (n + 2) - 1) * ‖taylorCoeffZero f (n + 2)‖ ≤ 1`, then `f` is parabolic starlike.
-/
theorem isParabolicStarlike_of_tsum_le {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖) ≤ 1) :
    PaperLib.Complex.IsParabolicStarlike f := by
  have hterm : ∀ n : ℕ,
      ((n : ℝ) + 1 + (1 / 2 : ℝ)) * ‖taylorCoeffZero f (n + 2)‖ =
        (1 / 2 : ℝ) * (((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖) := fun n ↦ by
    have hnat : ((2 * (n + 2) - 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 3 := by
      have hge : 1 ≤ 2 * (n + 2) := by omega
      rw [Nat.cast_sub hge]
      push_cast
      ring
    rw [hnat]
    ring
  have hsum_disc :
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + (1 / 2 : ℝ)) * ‖taylorCoeffZero f (n + 2)‖) := by
    simpa only [hterm] using hsum.mul_left (1 / 2 : ℝ)
  have hle_disc :
      (∑' n : ℕ, ((n : ℝ) + 1 + (1 / 2 : ℝ)) * ‖taylorCoeffZero f (n + 2)‖) ≤ 1 / 2 := by
    simp only [hterm, tsum_mul_left]
    linarith
  exact (isDiscStarlike_of_tsum_le (by norm_num : (0 : ℝ) < 1 / 2) hf hsum_disc
    hle_disc).isParabolicStarlike

/-- **Rønning's coefficient criterion for `Complex.IsUniformlyConvex`:** if
`f ∈ Complex.IsNormalizedAnalytic` and
`∑' n : ℕ, (n + 2) * (2 * (n + 2) - 1) * ‖taylorCoeffZero f (n + 2)‖ ≤ 1`, then `f` is uniformly
convex. -/
theorem isUniformlyConvex_of_tsum_two_mul_sub_one_le {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖) ≤ 1) :
    IsUniformlyConvex f := by
  have hterm : ∀ n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + (1 / 2 : ℝ)) * ‖taylorCoeffZero f (n + 2)‖ =
        (1 / 2 : ℝ) *
          (((n + 2 : ℕ) : ℝ) * ((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖) :=
    fun n ↦ by
      have hnat : ((2 * (n + 2) - 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 3 := by
        have hge : 1 ≤ 2 * (n + 2) := by omega
        rw [Nat.cast_sub hge]
        push_cast
        ring
      rw [hnat]
      ring
  have hsum_disc : Summable (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + (1 / 2 : ℝ)) * ‖taylorCoeffZero f (n + 2)‖) := by
    simpa only [hterm] using hsum.mul_left (1 / 2 : ℝ)
  have hle_disc : (∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + (1 / 2 : ℝ)) * ‖taylorCoeffZero f (n + 2)‖) ≤ 1 / 2 := by
    simp only [hterm, tsum_mul_left]
    linarith
  exact isUniformlyConvex_of_isDiscConvex_half
    (isDiscConvex_of_tsum_le (by norm_num : (0 : ℝ) < 1 / 2) hf hsum_disc hle_disc)

/-- **Goodman's coefficient criterion for `Complex.IsUniformlyConvex`:** if
`f ∈ Complex.IsNormalizedAnalytic` and
`∑' n : ℕ, (n + 2) * (n + 1) * ‖taylorCoeffZero f (n + 2)‖ ≤ 1 / 3`, then `f` is uniformly
convex. -/
theorem isUniformlyConvex_of_tsum_mul_pred_le {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖) ≤ 1 / 3) :
    IsUniformlyConvex f := by
  have hle_term : ∀ n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖ ≤
        3 * (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖) := fun n ↦ by
    have hcoeff : ((2 * (n + 2) - 1 : ℕ) : ℝ) ≤ 3 * ((n + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * (n + 2) - 1 ≤ 3 * (n + 1))
    calc ((n + 2 : ℕ) : ℝ) * ((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖
        ≤ ((n + 2 : ℕ) : ℝ) * (3 * ((n + 1 : ℕ) : ℝ)) * ‖taylorCoeffZero f (n + 2)‖ := by
          gcongr
      _ = 3 * (((n + 2 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖) := by ring
  have hsum_ronning : Summable (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle_term (hsum.mul_left 3)
  have hle_ronning : (∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ((2 * (n + 2) - 1 : ℕ) : ℝ) * ‖taylorCoeffZero f (n + 2)‖) ≤ 1 := by
    have hts := hsum_ronning.tsum_le_tsum hle_term (hsum.mul_left 3)
    rw [tsum_mul_left] at hts
    linarith
  exact isUniformlyConvex_of_tsum_two_mul_sub_one_le hf hsum_ronning hle_ronning

end CoefficientCriteria

/-! ### Witnesses and obstructions -/

section Witnesses

/-- Positive witness: the identity map belongs to `Complex.IsUniformlyConvex`. -/
theorem isUniformlyConvex_id : IsUniformlyConvex id :=
  isUniformlyConvex_of_isDiscConvex_half (isDiscConvex_id (by norm_num))

/-- Negative witness: no constant function belongs to `Complex.IsUniformlyConvex`. -/
theorem not_isUniformlyConvex_const (c : ℂ) : ¬ IsUniformlyConvex (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Koebe obstruction for `Complex.IsUniformlyConvex`: the Koebe function is not uniformly
convex. -/
theorem not_isUniformlyConvex_koebeFun : ¬ IsUniformlyConvex koebeFun := fun hf ↦ by
  have hle := hf.norm_taylorCoeffZero_two_le
  rw [taylorCoeffZero_koebeFun_two, norm_ofNat] at hle
  linarith

/-- Koebe obstruction for `PaperLib.Complex.IsParabolicStarlike`: the Koebe function is not
parabolic starlike. -/
theorem not_isParabolicStarlike_koebeFun : ¬ PaperLib.Complex.IsParabolicStarlike koebeFun :=
  fun hf ↦ by
    have hle := IsParabolicStarlike.norm_taylorCoeffZero_two_le hf
    rw [taylorCoeffZero_koebeFun_two, norm_ofNat] at hle
    linarith

/-- Quadratic polynomial witness for `PaperLib.Complex.IsParabolicStarlike`: if `‖c‖ ≤ 1 / 3`,
then `z ↦ z + c * z ^ 2` belongs to `PaperLib.Complex.IsParabolicStarlike`. -/
theorem isParabolicStarlike_add_mul_sq {c : ℂ} (hc : ‖c‖ ≤ 1 / 3) :
    PaperLib.Complex.IsParabolicStarlike (fun z : ℂ ↦ z + c * z ^ 2) :=
  (isDiscStarlike_add_mul_sq (lam := 1 / 2) (by norm_num) (by linarith)).isParabolicStarlike

/-- Quadratic polynomial witness for `Complex.IsUniformlyConvex`: if `‖c‖ ≤ 1 / 6`, then
`z ↦ z + c * z ^ 2` belongs to `Complex.IsUniformlyConvex`. -/
theorem isUniformlyConvex_add_mul_sq {c : ℂ} (hc : ‖c‖ ≤ 1 / 6) :
    IsUniformlyConvex (fun z : ℂ ↦ z + c * z ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ z + c * z ^ 2
  have hd : ∀ z : ℂ, HasDerivAt f (1 + c * (2 * z)) z := fun z ↦ by
    have hsq : HasDerivAt (fun w : ℂ ↦ c * w ^ 2) (c * (2 * z)) z := by
      simpa using ((hasDerivAt_id' z).fun_pow 2).const_mul c
    simpa [f] using (hasDerivAt_id' z).fun_add hsq
  have hfA : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr
      ⟨differentiableOn_id.add ((differentiableOn_const c).mul (differentiableOn_id.pow 2)),
        by simp [f], by simp [(hd 0).deriv]⟩
  have hc2 : ‖2 * c‖ ≤ 1 / 3 := by
    rw [norm_mul, norm_ofNat]
    linarith
  have hg : PaperLib.Complex.IsParabolicStarlike (fun z : ℂ ↦ z * deriv f z) :=
    (isParabolicStarlike_add_mul_sq hc2).congr fun z _ ↦ by
      dsimp only
      rw [(hd z).deriv]
      ring
  exact isUniformlyConvex_iff_isParabolicStarlike.mpr ⟨hfA, hg⟩

end Witnesses

end Complex

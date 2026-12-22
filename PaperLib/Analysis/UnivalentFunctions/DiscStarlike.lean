module

public import PaperLib.Analysis.Prestarlike.Basic
public import PaperLib.Analysis.Complex.StarlikeRadius.StarlikeClass
public import PaperLib.Analysis.UnivalentFunctions.CloseToConvex

import Mathlib.Analysis.Calculus.Deriv.Pow
import PaperLib.Analysis.Complex.StarlikeRadius.TranscendentalKernels
import PaperLib.Analysis.UnivalentFunctions.BoundedTurning

/-!
# Disc Starlike and Disc Convex Univalent Functions

This module develops the disc-starlike classes $\mathcal{SD}(\lambda)$ (`Complex.IsDiscStarlike`)
and disc-convex classes $\mathcal{KD}(\lambda)$ (`Complex.IsDiscConvex`) on
`Metric.ball (0 : ℂ) 1`, defined by `‖logDerivNormalized f z - 1‖ < lam` and
`IsDiscStarlike lam (fun z ↦ z * deriv f z)` (equivalently
`‖z * deriv (deriv f) z / deriv f z‖ < lam`), respectively.

## Main declarations

- `Complex.IsDiscStarlike`, `Complex.isDiscStarlike_def`, `Complex.isDiscStarlike_iff`,
  `Complex.IsDiscStarlike.isNormalizedAnalytic`, `Complex.IsDiscStarlike.dslope_ne_zero`,
  `Complex.IsDiscStarlike.norm_logDerivNormalized_sub_one_lt`, `Complex.IsDiscStarlike.lam_pos`,
  `Complex.IsDiscStarlike.congr`, `Complex.IsDiscStarlike.mono`,
  `Complex.IsDiscStarlike.comp_conj_mul`, `Complex.IsDiscStarlike.isStarlikeOfOrder`,
  `Complex.IsDiscStarlike.isSchlicht`, `Complex.IsDiscStarlike.isParabolicStarlike`,
  `Complex.IsDiscStarlike.norm_taylorCoeffZero_two_le`: disc-starlike class, inclusions into
  starlike/parabolic/schlicht classes, and sharp second-coefficient bound.
- `Complex.IsDiscConvex`, `Complex.isDiscConvex_def`, `Complex.isDiscConvex_iff`,
  `Complex.isDiscConvex_iff_forall`, `Complex.IsDiscConvex.isNormalizedAnalytic`,
  `Complex.IsDiscConvex.isDiscStarlike_mul_deriv`, `Complex.IsDiscConvex.deriv_ne_zero`,
  `Complex.IsDiscConvex.norm_mul_deriv_deriv_div_lt`, `Complex.IsDiscConvex.lam_pos`,
  `Complex.IsDiscConvex.congr`, `Complex.IsDiscConvex.mono`,
  `Complex.IsDiscConvex.comp_conj_mul`, `Complex.IsDiscConvex.isConvexOfOrder`,
  `Complex.IsDiscConvex.isConvexAnalytic`, `Complex.IsDiscConvex.isSchlicht`,
  `Complex.IsDiscConvex.norm_taylorCoeffZero_two_le`: disc-convex class, Alexander-type
  equivalence, inclusions into convex/schlicht classes, and second-coefficient bound.
- `Complex.isDiscStarlike_of_tsum_le`, `Complex.isDiscConvex_of_tsum_le`: Silverman-type Taylor
  coefficient sufficient conditions valid for all `0 < lam`.
- `Complex.isDiscStarlike_id`, `Complex.isDiscConvex_id`, `Complex.not_isDiscStarlike_const`,
  `Complex.not_isDiscConvex_const`, `Complex.not_isDiscStarlike_of_le_zero`,
  `Complex.not_isDiscConvex_of_le_zero`, `Complex.isDiscStarlike_add_mul_sq`,
  `Complex.not_isDiscStarlike_koebeFun`, `Complex.not_isDiscConvex_koebeFun`: positive, quadratic,
  empty-order, and Koebe obstruction witnesses.

## References

* Koneri Chandrasekran, Devasir John Prabhakaran, *Geometric properties of Clausen's
  Hypergeometric Function $_3F_2(a,b,c;d,e;z)$*, arXiv:1912.11821 (2019) (source licensed under
  CC BY 4.0).
-/

public section

open Filter Metric Set Topology

namespace Complex

/-! ### Private analytic and series helpers -/

private lemma dslope_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (dslope f₁ 0) (dslope f₂ 0) (Metric.ball 0 1) := fun z hz ↦ by
  have h0 : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  by_cases hz0 : z = 0
  · subst hz0
    rw [dslope_same, dslope_same, (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds h0)).deriv_eq]
  · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, heq hz, heq h0]

private lemma logDerivNormalized_eqOn_ball {f₁ f₂ : ℂ → ℂ}
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) :
    Set.EqOn (logDerivNormalized f₁) (logDerivNormalized f₂) (Metric.ball 0 1) := fun z hz ↦ by
  have hd := dslope_eqOn_ball heq
  rw [logDerivNormalized_def, logDerivNormalized_def, hd hz,
    (hd.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq]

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

private lemma dslope_conj_unit {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {u : ℂ}
    (hu : ‖u‖ = 1) (z : ℂ) :
    dslope (fun w ↦ u⁻¹ * f (u * w)) 0 z = dslope f 0 (u * z) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  have hgA := (isNormalizedAnalytic_conj_unit hf hu).1
  by_cases hz0 : z = 0
  · subst hz0
    rw [mul_zero, dslope_same, dslope_same, hgA.deriv_zero, hf.deriv_zero]
  · have huz : u * z ≠ 0 := mul_ne_zero hu0 hz0
    rw [hgA.dslope_eq_div hz0, hf.dslope_eq_div huz]
    field_simp [hu0, hz0]

private lemma logDerivNormalized_conj_unit {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) {u : ℂ}
    (hu : ‖u‖ = 1) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    logDerivNormalized (fun w ↦ u⁻¹ * f (u * w)) z = logDerivNormalized f (u * z) := by
  let g : ℂ → ℂ := fun w ↦ u⁻¹ * f (u * w)
  have hds : dslope g 0 = fun w ↦ dslope f 0 (u * w) := funext (dslope_conj_unit hf hu)
  have huz : u * z ∈ Metric.ball (0 : ℂ) 1 := conj_unit_mem_ball hu hz
  have hfd : HasDerivAt (dslope f 0) (deriv (dslope f 0) (u * z)) (u * z) :=
    (hf.differentiableOn_dslope.differentiableAt (isOpen_ball.mem_nhds huz)).hasDerivAt
  have hlin : HasDerivAt (fun w : ℂ ↦ u * w) u z := by
    simpa using (hasDerivAt_id' z).const_mul u
  have hgd : HasDerivAt (dslope g 0) (deriv (dslope f 0) (u * z) * u) z := by
    rw [hds]
    exact hfd.comp z hlin
  rw [logDerivNormalized_def, logDerivNormalized_def, hgd.deriv, hds]
  dsimp only
  ring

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
        logDerivNormalized (fun w ↦ w * deriv f w) z - 1 =
          z * deriv (deriv f) z / deriv f z := by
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
      logDerivNormalized (fun w ↦ w * deriv f w) z - 1 =
        z * deriv (deriv f) z / deriv f z := fun z _ ↦ by
    rw [logDerivNormalized_def, show dslope g 0 = deriv f from funext hdslope,
      add_sub_cancel_left]
  exact ⟨hgA, hdslope, hlog⟩

private lemma taylorCoeffZero_mul_deriv_succ {f : ℂ → ℂ} (hf : IsNormalizedAnalytic f) (n : ℕ) :
    taylorCoeffZero (fun z ↦ z * deriv f z) (n + 1) =
      ((n + 1 : ℕ) : ℂ) * taylorCoeffZero f (n + 1) := by
  have hf1 : DifferentiableOn ℂ (deriv f) (Metric.ball 0 1) :=
    hf.differentiableOn.deriv isOpen_ball
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1)
  have hsum : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasSum (fun k : ℕ ↦ a k * z ^ k) (z * deriv f z) := fun z hz ↦ by
    have hsum_d : HasSum (fun m : ℕ ↦ ((m + 1 : ℕ) : ℂ) * taylorCoeffZero f (m + 1) * z ^ m)
        (deriv f z) :=
      (hasSum_taylorCoeffZero_mul_pow hf1 hz).congr_fun fun m ↦ by
        rw [taylorCoeffZero_succ_eq_deriv f m]
        have hm1 : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
        field_simp [hm1]
    have hmul : HasSum (fun m : ℕ ↦ a (m + 1) * z ^ (m + 1)) (z * deriv f z) :=
      (hsum_d.mul_left z).congr_fun fun m ↦ by dsimp only [a]; rw [pow_succ]; ring
    exact (hasSum_nat_add_iff' (f := fun k ↦ a k * z ^ k) 1).mp (by simpa [a] using hmul)
  exact taylorCoeffZero_eq_of_hasSum_on_ball hsum (n + 1)

private lemma taylorCoeffZero_koebeFun_two : taylorCoeffZero koebeFun 2 = 2 := by
  have hkeq : koebeFun = ruscheweyhKernel 2 := by
    ext z
    rw [koebeFun_apply, ruscheweyhKernel_apply, div_eq_mul_inv,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ofReal_natCast, cpow_neg, cpow_natCast]
  rw [hkeq]
  simp [Nat.factorial]

/-! ### Disc starlike class $\mathcal{SD}(\lambda)$ -/

section DiscStarlikeClass

/-- The disc-starlike class $\mathcal{SD}(\lambda)$ on `Metric.ball (0 : ℂ) 1`: normalized
analytic functions `f ∈ Complex.IsNormalizedAnalytic` with nonvanishing `dslope f 0` satisfying
`‖logDerivNormalized f z - 1‖ < lam` throughout `Metric.ball (0 : ℂ) 1`. -/
def IsDiscStarlike (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
    ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖logDerivNormalized f z - 1‖ < lam

/-- Definitional characterization of `Complex.IsDiscStarlike`. -/
theorem isDiscStarlike_def {lam : ℝ} {f : ℂ → ℂ} :
    IsDiscStarlike lam f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖logDerivNormalized f z - 1‖ < lam :=
  Iff.rfl

/-- Simp and grind characterization of `Complex.IsDiscStarlike`. -/
@[simp, grind =]
theorem isDiscStarlike_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsDiscStarlike lam f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, dslope f 0 z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖logDerivNormalized f z - 1‖ < lam :=
  Iff.rfl

/-- Every function in `Complex.IsDiscStarlike lam` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsDiscStarlike.isNormalizedAnalytic {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsDiscStarlike lam f) : IsNormalizedAnalytic f := hf.1

/-- Every function in `Complex.IsDiscStarlike lam` has nonvanishing `dslope f 0` on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscStarlike.dslope_ne_zero {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiscStarlike lam f)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : dslope f 0 z ≠ 0 := hf.2.1 z hz

/-- Every function in `Complex.IsDiscStarlike lam` satisfies `‖logDerivNormalized f z - 1‖ < lam`
on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscStarlike.norm_logDerivNormalized_sub_one_lt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsDiscStarlike lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖logDerivNormalized f z - 1‖ < lam := hf.2.2 z hz

/-- Every function in `Complex.IsDiscStarlike lam` forces `0 < lam` via evaluation at `0`. -/
theorem IsDiscStarlike.lam_pos {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiscStarlike lam f) : 0 < lam := by
  simpa [logDerivNormalized_zero] using
    hf.norm_logDerivNormalized_sub_one_lt (mem_ball_self one_pos)

/-- Membership in `Complex.IsDiscStarlike lam` is preserved by agreement on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscStarlike.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsDiscStarlike lam f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsDiscStarlike lam f₂ :=
  ⟨hf.isNormalizedAnalytic.congr heq,
    fun _ hz ↦ dslope_eqOn_ball heq hz ▸ hf.dslope_ne_zero hz,
    fun _ hz ↦ logDerivNormalized_eqOn_ball heq hz ▸ hf.norm_logDerivNormalized_sub_one_lt hz⟩

/-- Radius monotonicity for `Complex.IsDiscStarlike`: if `lam₁ ≤ lam₂` and
`IsDiscStarlike lam₁ f`, then `IsDiscStarlike lam₂ f`. -/
theorem IsDiscStarlike.mono {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) {f : ℂ → ℂ}
    (hf : IsDiscStarlike lam₁ f) : IsDiscStarlike lam₂ f :=
  ⟨hf.isNormalizedAnalytic, hf.2.1,
    fun _ hz ↦ (hf.norm_logDerivNormalized_sub_one_lt hz).trans_le hlam⟩

/-- Rotational invariance of `Complex.IsDiscStarlike`: for `‖u‖ = 1` and `IsDiscStarlike lam f`,
the rotated function `z ↦ u⁻¹ * f (u * z)` also belongs to `Complex.IsDiscStarlike lam`. -/
theorem IsDiscStarlike.comp_conj_mul {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiscStarlike lam f)
    {u : ℂ} (hu : ‖u‖ = 1) : IsDiscStarlike lam (fun z ↦ u⁻¹ * f (u * z)) := by
  have hfA := hf.isNormalizedAnalytic
  refine ⟨(isNormalizedAnalytic_conj_unit hfA hu).1, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [dslope_conj_unit hfA hu z]
    exact hf.dslope_ne_zero (conj_unit_mem_ball hu hz)
  · rw [logDerivNormalized_conj_unit hfA hu hz]
    exact hf.norm_logDerivNormalized_sub_one_lt (conj_unit_mem_ball hu hz)

/-- Every function in `Complex.IsDiscStarlike lam` is starlike of order `1 - lam`. -/
theorem IsDiscStarlike.isStarlikeOfOrder {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsDiscStarlike lam f) : IsStarlikeOfOrder (1 - lam) f := by
  refine isStarlikeOfOrder_iff.mpr
    ⟨isNormalizedHolomorphicOn_ball_iff.mpr hf.isNormalizedAnalytic, hf.2.1, fun z hz ↦ ?_⟩
  have h1 : (1 - logDerivNormalized f z).re ≤ ‖1 - logDerivNormalized f z‖ :=
    re_le_norm (1 - logDerivNormalized f z)
  rw [norm_sub_rev, sub_re, one_re] at h1
  linarith [hf.norm_logDerivNormalized_sub_one_lt hz]

/-- Every function in `Complex.IsDiscStarlike lam` with `lam ≤ 1` is univalent on
`Metric.ball (0 : ℂ) 1` (`Complex.IsSchlicht`). -/
theorem IsDiscStarlike.isSchlicht {lam : ℝ} (hlam : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsDiscStarlike lam f) : IsSchlicht f :=
  hf.isStarlikeOfOrder.isSchlicht (sub_nonneg.mpr hlam)

/-- Every function in `Complex.IsDiscStarlike (1 / 2)` is parabolic starlike
(`PaperLib.Complex.IsParabolicStarlike`). -/
theorem IsDiscStarlike.isParabolicStarlike {f : ℂ → ℂ} (hf : IsDiscStarlike (1 / 2) f) :
    PaperLib.Complex.IsParabolicStarlike f := by
  rw [PaperLib.Complex.isParabolicStarlike_iff,
    PaperLib.Complex.isMaMindaStarlike_iff_mapsTo
      PaperLib.Complex.differentiableOn_parabolicKernel
      PaperLib.Complex.injOn_parabolicKernel
      PaperLib.Complex.parabolicKernel_zero]
  refine ⟨hf.isNormalizedAnalytic, hf.2.1, fun z hz ↦ ?_⟩
  exact PaperLib.Complex.mem_image_parabolicKernel_of_norm_sub_lt (a := 1) (R := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hf.norm_logDerivNormalized_sub_one_lt hz)

/-- Sharp second-coefficient bound for `Complex.IsDiscStarlike lam`:
`‖taylorCoeffZero f 2‖ ≤ lam`. -/
theorem IsDiscStarlike.norm_taylorCoeffZero_two_le {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsDiscStarlike lam f) : ‖taylorCoeffZero f 2‖ ≤ lam := by
  have hlam : 0 < lam := hf.lam_pos
  let ω : ℂ → ℂ := fun z ↦ (logDerivNormalized f z - 1) / (lam : ℂ)
  have hω_diff : DifferentiableOn ℂ ω (Metric.ball 0 1) :=
    ((differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.isNormalizedAnalytic.differentiableOn hf.2.1).sub
        (differentiableOn_const 1)).div_const (lam : ℂ)
  have hω_maps : Set.MapsTo ω (Metric.ball 0 1) (Metric.ball 0 1) := fun z hz ↦ by
    rw [mem_ball_zero_iff]
    dsimp only [ω]
    rw [norm_div, norm_real, Real.norm_of_nonneg hlam.le, div_lt_one hlam]
    exact hf.norm_logDerivNormalized_sub_one_lt hz
  have hω0 : ω 0 = 0 := by simp [ω, logDerivNormalized_zero]
  have hω : IsSchwarzMap ω := isSchwarzMap_iff.mpr ⟨hω_diff, hω_maps, hω0⟩
  have hbd := hω.norm_dslope_le_one (mem_ball_self one_pos)
  rw [dslope_same] at hbd
  have hld_diff : DifferentiableAt ℂ (logDerivNormalized f) 0 :=
    (differentiableOn_logDerivNormalized isOpen_ball (mem_ball_self one_pos)
      hf.isNormalizedAnalytic.differentiableOn hf.2.1).differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have hωd : deriv ω 0 = taylorCoeffZero f 2 / (lam : ℂ) := by
    have hd := ((hld_diff.hasDerivAt.sub_const (1 : ℂ)).div_const (lam : ℂ)).deriv
    change deriv ω 0 = deriv (logDerivNormalized f) 0 / (lam : ℂ) at hd
    rw [hd, deriv_logDerivNormalized_zero hf.isNormalizedAnalytic]
  rw [hωd, norm_div, norm_real, Real.norm_of_nonneg hlam.le, div_le_one hlam] at hbd
  exact hbd

end DiscStarlikeClass

/-! ### Disc convex class $\mathcal{KD}(\lambda)$ -/

section DiscConvexClass

/-- The disc-convex class $\mathcal{KD}(\lambda)$ on `Metric.ball (0 : ℂ) 1`: normalized
analytic functions `f ∈ Complex.IsNormalizedAnalytic` such that `z ↦ z * deriv f z` belongs to
`Complex.IsDiscStarlike lam`. -/
def IsDiscConvex (lam : ℝ) (f : ℂ → ℂ) : Prop :=
  IsNormalizedAnalytic f ∧ IsDiscStarlike lam (fun z ↦ z * deriv f z)

/-- Definitional characterization of `Complex.IsDiscConvex`. -/
theorem isDiscConvex_def {lam : ℝ} {f : ℂ → ℂ} :
    IsDiscConvex lam f ↔ IsNormalizedAnalytic f ∧ IsDiscStarlike lam (fun z ↦ z * deriv f z) :=
  Iff.rfl

/-- Simp and grind characterization of `Complex.IsDiscConvex`. -/
@[simp, grind =]
theorem isDiscConvex_iff {lam : ℝ} {f : ℂ → ℂ} :
    IsDiscConvex lam f ↔ IsNormalizedAnalytic f ∧ IsDiscStarlike lam (fun z ↦ z * deriv f z) :=
  Iff.rfl

/-- Pointwise differential characterization of `Complex.IsDiscConvex lam`. -/
theorem isDiscConvex_iff_forall {lam : ℝ} {f : ℂ → ℂ} :
    IsDiscConvex lam f ↔
      IsNormalizedAnalytic f ∧ (∀ z ∈ Metric.ball (0 : ℂ) 1, deriv f z ≠ 0) ∧
        ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖z * deriv (deriv f) z / deriv f z‖ < lam := by
  constructor
  · rintro ⟨hfA, hg⟩
    obtain ⟨_, hds, hlog⟩ := mul_deriv_properties hfA
    refine ⟨hfA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [← hds z]; exact hg.dslope_ne_zero hz
    · rw [← hlog z hz]; exact hg.norm_logDerivNormalized_sub_one_lt hz
  · rintro ⟨hfA, hdne, hnorm⟩
    obtain ⟨hgA, hds, hlog⟩ := mul_deriv_properties hfA
    refine ⟨hfA, hgA, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
    · rw [hds z]; exact hdne z hz
    · rw [hlog z hz]; exact hnorm z hz

/-- Every function in `Complex.IsDiscConvex lam` belongs to `Complex.IsNormalizedAnalytic`. -/
theorem IsDiscConvex.isNormalizedAnalytic {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiscConvex lam f) :
    IsNormalizedAnalytic f := hf.1

/-- For every `f ∈ Complex.IsDiscConvex lam`, `z ↦ z * deriv f z` belongs to
`Complex.IsDiscStarlike lam`. -/
theorem IsDiscConvex.isDiscStarlike_mul_deriv {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiscConvex lam f) :
    IsDiscStarlike lam (fun z ↦ z * deriv f z) := hf.2

/-- Every function in `Complex.IsDiscConvex lam` has nonvanishing derivative on
`Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscConvex.deriv_ne_zero {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiscConvex lam f) {z : ℂ}
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : deriv f z ≠ 0 :=
  (isDiscConvex_iff_forall.mp hf).2.1 z hz

/-- Every function in `Complex.IsDiscConvex lam` satisfies
`‖z * deriv (deriv f) z / deriv f z‖ < lam` on `Metric.ball (0 : ℂ) 1`. -/
theorem IsDiscConvex.norm_mul_deriv_deriv_div_lt {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsDiscConvex lam f) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    ‖z * deriv (deriv f) z / deriv f z‖ < lam :=
  (isDiscConvex_iff_forall.mp hf).2.2 z hz

/-- Every function in `Complex.IsDiscConvex lam` forces `0 < lam`. -/
theorem IsDiscConvex.lam_pos {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiscConvex lam f) : 0 < lam :=
  hf.isDiscStarlike_mul_deriv.lam_pos

/-- Membership in `Complex.IsDiscConvex lam` is preserved by agreement on `Metric.ball (0 : ℂ) 1`.
-/
theorem IsDiscConvex.congr {lam : ℝ} {f₁ f₂ : ℂ → ℂ} (hf : IsDiscConvex lam f₁)
    (heq : Set.EqOn f₁ f₂ (Metric.ball 0 1)) : IsDiscConvex lam f₂ := by
  have hd1 : Set.EqOn (deriv f₁) (deriv f₂) (Metric.ball 0 1) :=
    fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  have hd2 : Set.EqOn (deriv (deriv f₁)) (deriv (deriv f₂)) (Metric.ball 0 1) :=
    fun _ hz ↦ (hd1.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq
  refine isDiscConvex_iff_forall.mpr ⟨hf.isNormalizedAnalytic.congr heq, fun z hz ↦ ?_,
    fun z hz ↦ ?_⟩
  · rw [← hd1 hz]; exact hf.deriv_ne_zero hz
  · rw [← hd1 hz, ← hd2 hz]; exact hf.norm_mul_deriv_deriv_div_lt hz

/-- Radius monotonicity for `Complex.IsDiscConvex`: if `lam₁ ≤ lam₂` and `IsDiscConvex lam₁ f`,
then `IsDiscConvex lam₂ f`. -/
theorem IsDiscConvex.mono {lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) {f : ℂ → ℂ}
    (hf : IsDiscConvex lam₁ f) : IsDiscConvex lam₂ f :=
  ⟨hf.isNormalizedAnalytic, hf.isDiscStarlike_mul_deriv.mono hlam⟩

/-- Rotational invariance of `Complex.IsDiscConvex`: for `‖u‖ = 1` and `IsDiscConvex lam f`,
the rotated function `z ↦ u⁻¹ * f (u * z)` also belongs to `Complex.IsDiscConvex lam`. -/
theorem IsDiscConvex.comp_conj_mul {lam : ℝ} {f : ℂ → ℂ} (hf : IsDiscConvex lam f)
    {u : ℂ} (hu : ‖u‖ = 1) : IsDiscConvex lam (fun z ↦ u⁻¹ * f (u * z)) := by
  have hu0 : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  obtain ⟨hgA, hdg⟩ := isNormalizedAnalytic_conj_unit hf.isNormalizedAnalytic hu
  have hrot := hf.isDiscStarlike_mul_deriv.comp_conj_mul hu
  refine ⟨hgA, hrot.congr fun z hz ↦ ?_⟩
  dsimp only
  rw [hdg z hz]
  field_simp [hu0]

/-- Every function in `Complex.IsDiscConvex lam` is convex of order `1 - lam`. -/
theorem IsDiscConvex.isConvexOfOrder {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsDiscConvex lam f) : IsConvexOfOrder (1 - lam) f :=
  isConvexOfOrder_iff_isStarlikeOfOrder.mpr
    ⟨hf.isNormalizedAnalytic, hf.isDiscStarlike_mul_deriv.isStarlikeOfOrder⟩

/-- Every function in `Complex.IsDiscConvex lam` with `lam ≤ 1` belongs to
`Complex.IsConvexAnalytic`. -/
theorem IsDiscConvex.isConvexAnalytic {lam : ℝ} (hlam : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsDiscConvex lam f) : IsConvexAnalytic f := by
  have hc := hf.isConvexOfOrder
  refine isConvexAnalytic_iff.mpr ⟨hc.isNormalizedAnalytic, fun z hz ↦ hc.deriv_ne_zero hz,
    fun z hz ↦ ?_⟩
  have hgt := hc.re_one_add_mul_deriv_div_gt hz
  linarith [sub_nonneg.mpr hlam]

/-- Every function in `Complex.IsDiscConvex lam` with `lam ≤ 1` is univalent on
`Metric.ball (0 : ℂ) 1` (`Complex.IsSchlicht`). -/
theorem IsDiscConvex.isSchlicht {lam : ℝ} (hlam : lam ≤ 1) {f : ℂ → ℂ}
    (hf : IsDiscConvex lam f) : IsSchlicht f :=
  (hf.isConvexAnalytic hlam).isSchlicht

/-- Second-coefficient bound for `Complex.IsDiscConvex lam`: `‖taylorCoeffZero f 2‖ ≤ lam / 2`. -/
theorem IsDiscConvex.norm_taylorCoeffZero_two_le {lam : ℝ} {f : ℂ → ℂ}
    (hf : IsDiscConvex lam f) : ‖taylorCoeffZero f 2‖ ≤ lam / 2 := by
  have hbd := hf.isDiscStarlike_mul_deriv.norm_taylorCoeffZero_two_le
  rw [taylorCoeffZero_mul_deriv_succ hf.isNormalizedAnalytic 1] at hbd
  simp only [Nat.reduceAdd, Nat.cast_ofNat, norm_mul, norm_ofNat] at hbd
  linarith

end DiscConvexClass

/-! ### Silverman-type coefficient sufficient conditions -/

section CoefficientSufficiency

/-- **Silverman-type coefficient condition for `Complex.IsDiscStarlike`:** if `0 < lam`,
`f ∈ Complex.IsNormalizedAnalytic`, and `∑' n, (n + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖ ≤ lam`,
then `f ∈ Complex.IsDiscStarlike lam`. -/
theorem isDiscStarlike_of_tsum_le {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ, ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖) ≤ lam) :
    IsDiscStarlike lam f := by
  let a : ℕ → ℂ := fun n ↦ taylorCoeffZero f (n + 2)
  have h1lam_pos : 0 < 1 + lam := by linarith
  have hsum_1lam : Summable (fun n : ℕ ↦ (1 + lam) * ‖a n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg h1lam_pos.le (norm_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right (by linarith [Nat.cast_nonneg (α := ℝ) n])
        (norm_nonneg _)) hsum
  have hsum_a : Summable (fun n : ℕ ↦ ‖a n‖) := by
    simpa [inv_mul_cancel_left₀ h1lam_pos.ne'] using hsum_1lam.mul_left (1 + lam)⁻¹
  have hsum_na : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖a n‖) :=
    Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity) (norm_nonneg _))
      (fun n ↦ mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)) hsum
  have ha_sum_le : (∑' n : ℕ, ‖a n‖) ≤ lam / (1 + lam) := by
    have hts : (∑' n : ℕ, (1 + lam) * ‖a n‖) ≤ lam :=
      (hsum_1lam.tsum_le_tsum (fun n ↦ mul_le_mul_of_nonneg_right
        (by linarith [Nat.cast_nonneg (α := ℝ) n]) (norm_nonneg _)) hsum).trans hle
    rw [tsum_mul_left] at hts
    exact (le_div_iff₀' h1lam_pos).mpr hts
  have hlam_div_lt : lam / (1 + lam) < 1 := (div_lt_one h1lam_pos).mpr (by linarith)
  have hcond : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      dslope f 0 z ≠ 0 ∧ ‖logDerivNormalized f z - 1‖ < lam := fun z hz ↦ by
    have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
    have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
    have hpow_le_z : ∀ n : ℕ, ‖z‖ ^ (n + 1) ≤ ‖z‖ := fun n ↦ by
      rw [pow_succ]
      exact mul_le_of_le_one_left hz_nonneg (pow_le_one₀ hz_nonneg hz_lt.le)
    have hpow_le_one : ∀ n : ℕ, ‖z‖ ^ (n + 1) ≤ 1 := fun n ↦
      (hpow_le_z n).trans hz_lt.le
    have hsum0 : Summable (fun n : ℕ ↦ ‖a n‖ * ‖z‖ ^ (n + 1)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ mul_le_of_le_one_right (norm_nonneg _) (hpow_le_one n)) hsum_a
    have hsum1 : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * ‖a n‖ * ‖z‖ ^ (n + 1)) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ mul_le_of_le_one_right (by positivity) (hpow_le_one n)) hsum_na
    let S₀ : ℝ := ∑' n : ℕ, ‖a n‖ * ‖z‖ ^ (n + 1)
    let S₁ : ℝ := ∑' n : ℕ, ((n : ℝ) + 1) * ‖a n‖ * ‖z‖ ^ (n + 1)
    have hS₀_le : S₀ ≤ lam / (1 + lam) :=
      (hsum0.tsum_le_tsum (fun n ↦ mul_le_of_le_one_right (norm_nonneg _) (hpow_le_one n))
        hsum_a).trans ha_sum_le
    have h1S₀_pos : 0 < 1 - S₀ := sub_pos.mpr (hS₀_le.trans_lt hlam_div_lt)
    have hds_hasSum : HasSum (fun n : ℕ ↦ a n * z ^ (n + 1)) (dslope f 0 z - 1) := by
      have hs := hasSum_dslope_taylorCoeffZero hf hz
      rw [← hasSum_nat_add_iff' 1] at hs
      simpa [a, Finset.sum_range_one, taylorCoeffZero_one, hf.deriv_zero] using hs
    have hds_sub_norm : ‖dslope f 0 z - 1‖ ≤ S₀ := by
      rw [← hds_hasSum.tsum_eq]
      have hnsum : Summable (fun n : ℕ ↦ ‖a n * z ^ (n + 1)‖) := by
        simpa [norm_mul, norm_pow] using hsum0
      simpa [S₀, norm_mul, norm_pow] using norm_tsum_le_tsum_norm hnsum
    have hds_norm_ge : 1 - S₀ ≤ ‖dslope f 0 z‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖dslope f 0 z‖ ≤ ‖1 - dslope f 0 z‖ := norm_sub_norm_le _ _
      rw [norm_one, norm_sub_rev] at htri
      linarith
    have hds_ne : dslope f 0 z ≠ 0 := norm_ne_zero_iff.mp (h1S₀_pos.trans_le hds_norm_ge).ne'
    have hg_diff : DifferentiableOn ℂ (dslope f 0) (Metric.ball 0 1) := hf.differentiableOn_dslope
    have hzdg_hasSum : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℂ) * a n * z ^ (n + 1))
        (z * deriv (dslope f 0) z) := by
      have hs := hasSum_taylorCoeffZero_mul_pow (hg_diff.deriv isOpen_ball) hz
      refine (hs.mul_left z).congr_fun fun n ↦ ?_
      have hrec := taylorCoeffZero_succ_eq_deriv (dslope f 0) n
      rw [taylorCoeffZero_dslope hf (n + 1)] at hrec
      have hn1 : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
      have hderiv_c : taylorCoeffZero (deriv (dslope f 0)) n = ((n + 1 : ℕ) : ℂ) * a n := by
        dsimp only [a]
        rw [hrec]
        field_simp [hn1]
      rw [hderiv_c, pow_succ]
      ring
    have hzdg_norm : ‖z * deriv (dslope f 0) z‖ ≤ S₁ := by
      have hnorm_eq : ∀ n : ℕ,
          ‖((n + 1 : ℕ) : ℂ) * a n * z ^ (n + 1)‖ =
            ((n : ℝ) + 1) * ‖a n‖ * ‖z‖ ^ (n + 1) := fun n ↦ by
        rw [norm_mul, norm_mul, norm_natCast, Nat.cast_add, Nat.cast_one, norm_pow]
      rw [← hzdg_hasSum.tsum_eq]
      have hnsum : Summable (fun n : ℕ ↦ ‖((n + 1 : ℕ) : ℂ) * a n * z ^ (n + 1)‖) := by
        simp_rw [hnorm_eq]
        exact hsum1
      have hle' := norm_tsum_le_tsum_norm hnsum
      simp_rw [hnorm_eq] at hle'
      exact hle'
    have hS₁_add : S₁ + lam * S₀ < lam := by
      have hsum_comb : S₁ + lam * S₀ =
          ∑' n : ℕ, ((n : ℝ) + 1 + lam) * ‖a n‖ * ‖z‖ ^ (n + 1) := by
        dsimp only [S₁, S₀]
        rw [← tsum_mul_left, ← hsum1.tsum_add (hsum0.mul_left lam)]
        refine tsum_congr fun n ↦ ?_
        ring
      have hsum_le_r : (∑' n : ℕ, ((n : ℝ) + 1 + lam) * ‖a n‖ * ‖z‖ ^ (n + 1)) ≤
          ‖z‖ * ∑' n : ℕ, ((n : ℝ) + 1 + lam) * ‖a n‖ := by
        have hterm : ∀ n : ℕ,
            ((n : ℝ) + 1 + lam) * ‖a n‖ * ‖z‖ ^ (n + 1) ≤
              ‖z‖ * (((n : ℝ) + 1 + lam) * ‖a n‖) := fun n ↦ by
          rw [mul_comm ‖z‖ _]
          exact mul_le_mul_of_nonneg_left (hpow_le_z n) (by positivity)
        have hsum_z : Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + lam) * ‖a n‖ * ‖z‖ ^ (n + 1)) :=
          Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm (hsum.mul_left ‖z‖)
        rw [← tsum_mul_left]
        exact hsum_z.tsum_le_tsum hterm (hsum.mul_left ‖z‖)
      have hrlam : ‖z‖ * lam < lam := by nlinarith
      calc S₁ + lam * S₀
          = ∑' n : ℕ, ((n : ℝ) + 1 + lam) * ‖a n‖ * ‖z‖ ^ (n + 1) := hsum_comb
        _ ≤ ‖z‖ * ∑' n : ℕ, ((n : ℝ) + 1 + lam) * ‖a n‖ := hsum_le_r
        _ ≤ ‖z‖ * lam := mul_le_mul_of_nonneg_left hle hz_nonneg
        _ < lam := hrlam
    have hS₁_lt : S₁ < lam * (1 - S₀) := by linarith
    have hdiv_le : ‖logDerivNormalized f z - 1‖ ≤ S₁ / (1 - S₀) := by
      rw [logDerivNormalized_def, add_sub_cancel_left, norm_div]
      exact div_le_div₀ (tsum_nonneg fun _ ↦ by positivity) hzdg_norm h1S₀_pos hds_norm_ge
    exact ⟨hds_ne, hdiv_le.trans_lt ((div_lt_iff₀ h1S₀_pos).mpr hS₁_lt)⟩
  exact ⟨hf, fun z hz ↦ (hcond z hz).1, fun z hz ↦ (hcond z hz).2⟩

/-- **Silverman-type coefficient condition for `Complex.IsDiscConvex`:** if `0 < lam`,
`f ∈ Complex.IsNormalizedAnalytic`, and
`∑' n, (n + 2) * (n + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖ ≤ lam`, then
`f ∈ Complex.IsDiscConvex lam`. -/
theorem isDiscConvex_of_tsum_le {lam : ℝ} (hlam : 0 < lam) {f : ℂ → ℂ}
    (hf : IsNormalizedAnalytic f)
    (hsum : Summable (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖))
    (hle : (∑' n : ℕ,
      ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖) ≤ lam) :
    IsDiscConvex lam f := by
  let g : ℂ → ℂ := fun z ↦ z * deriv f z
  have hgA := (mul_deriv_properties hf).1
  have hterm : ∀ n : ℕ,
      ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero g (n + 2)‖ =
        ((n + 2 : ℕ) : ℝ) * ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖ := fun n ↦ by
    rw [taylorCoeffZero_mul_deriv_succ hf (n + 1), norm_mul, norm_natCast]
    ring
  have hsum_g : Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero g (n + 2)‖) :=
    by simpa only [hterm] using hsum
  have hle_g : (∑' n : ℕ, ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero g (n + 2)‖) ≤ lam := by
    simpa only [hterm] using hle
  exact ⟨hf, isDiscStarlike_of_tsum_le hlam hgA hsum_g hle_g⟩

end CoefficientSufficiency

/-! ### Witnesses and obstructions -/

section Witnesses

/-- Positive witness: the identity map belongs to `Complex.IsDiscStarlike lam` for every
`0 < lam`. -/
theorem isDiscStarlike_id {lam : ℝ} (hlam : 0 < lam) : IsDiscStarlike lam id := by
  have hd : dslope (id : ℂ → ℂ) 0 = fun _ ↦ 1 := funext fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [dslope_same]
    · rw [dslope_of_ne _ hz, slope_def_field]; simp [div_self hz]
  refine ⟨isNormalizedAnalytic_id, fun _ _ ↦ by rw [hd]; exact one_ne_zero, fun _ _ ↦ ?_⟩
  rw [logDerivNormalized_def, hd, deriv_const, mul_zero, zero_div, add_zero, sub_self, norm_zero]
  exact hlam

/-- Positive witness: the identity map belongs to `Complex.IsDiscConvex lam` for every
`0 < lam`. -/
theorem isDiscConvex_id {lam : ℝ} (hlam : 0 < lam) : IsDiscConvex lam id :=
  ⟨isNormalizedAnalytic_id, (isDiscStarlike_id hlam).congr fun _ _ ↦ by simp [deriv_id]⟩

/-- Negative witness: no constant function belongs to `Complex.IsDiscStarlike lam`. -/
theorem not_isDiscStarlike_const (lam : ℝ) (c : ℂ) : ¬ IsDiscStarlike lam (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Negative witness: no constant function belongs to `Complex.IsDiscConvex lam`. -/
theorem not_isDiscConvex_const (lam : ℝ) (c : ℂ) : ¬ IsDiscConvex lam (fun _ ↦ c) :=
  fun hf ↦ not_isNormalizedAnalytic_const c hf.isNormalizedAnalytic

/-- Empty-radius obstruction: `Complex.IsDiscStarlike lam` is empty whenever `lam ≤ 0`. -/
theorem not_isDiscStarlike_of_le_zero {lam : ℝ} (hlam : lam ≤ 0) (f : ℂ → ℂ) :
    ¬ IsDiscStarlike lam f := fun hf ↦ not_lt_of_ge hlam hf.lam_pos

/-- Empty-radius obstruction: `Complex.IsDiscConvex lam` is empty whenever `lam ≤ 0`. -/
theorem not_isDiscConvex_of_le_zero {lam : ℝ} (hlam : lam ≤ 0) (f : ℂ → ℂ) :
    ¬ IsDiscConvex lam f := fun hf ↦ not_lt_of_ge hlam hf.lam_pos

/-- Quadratic polynomial witness: for `0 < lam` and `(1 + lam) * ‖c‖ ≤ lam`,
`z ↦ z + c * z ^ 2` belongs to `Complex.IsDiscStarlike lam`. -/
theorem isDiscStarlike_add_mul_sq {lam : ℝ} (hlam : 0 < lam) {c : ℂ}
    (hc : (1 + lam) * ‖c‖ ≤ lam) : IsDiscStarlike lam (fun z : ℂ ↦ z + c * z ^ 2) := by
  let f : ℂ → ℂ := fun z ↦ z + c * z ^ 2
  have hd : ∀ z : ℂ, HasDerivAt f (1 + c * (2 * z)) z := fun z ↦ by
    have hsq : HasDerivAt (fun w : ℂ ↦ c * w ^ 2) (c * (2 * z)) z := by
      simpa using ((hasDerivAt_id' z).fun_pow 2).const_mul c
    simpa [f] using (hasDerivAt_id' z).fun_add hsq
  have hfA : IsNormalizedAnalytic f :=
    isNormalizedAnalytic_iff.mpr
      ⟨differentiableOn_id.add ((differentiableOn_const c).mul (differentiableOn_id.pow 2)),
        by simp [f], by simp [(hd 0).deriv]⟩
  let a : ℕ → ℂ := fun k ↦ match k with
    | 0 => 0
    | 1 => 1
    | 2 => c
    | _ + 3 => 0
  have hf_sum : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun k : ℕ ↦ a k * z ^ k) (f z) :=
    fun z _ ↦ by
      have h0 : HasSum (fun k : ℕ ↦ a k * z ^ k) (∑ k ∈ Finset.range 3, a k * z ^ k) :=
        hasSum_sum_of_ne_finset_zero fun k hk ↦ by
          obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.mp (Finset.mem_range.not.mp hk))
          simp [a, show 3 + m = m + 3 by omega]
      simpa [Finset.sum_range_succ, a, f] using h0
  have hcoeff : ∀ k : ℕ, taylorCoeffZero f k = a k := taylorCoeffZero_eq_of_hasSum_on_ball hf_sum
  have hzero : ∀ n : ℕ, n ≠ 0 →
      ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖ = 0 := fun n hn0 ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    rw [hcoeff (m + 1 + 2)]
    simp [a]
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖) :=
    summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn ↦
      hzero n (Finset.mem_singleton.not.mp hn)
  have hle : (∑' n : ℕ, ((n : ℝ) + 1 + lam) * ‖taylorCoeffZero f (n + 2)‖) ≤ lam := by
    rw [tsum_eq_single 0 hzero, hcoeff 2]
    simpa [a] using hc
  exact isDiscStarlike_of_tsum_le hlam hfA hsum hle

/-- Koebe obstruction for `Complex.IsDiscStarlike`: for every `lam < 2`, the Koebe function
does not belong to `Complex.IsDiscStarlike lam`. -/
theorem not_isDiscStarlike_koebeFun {lam : ℝ} (hlam : lam < 2) : ¬ IsDiscStarlike lam koebeFun :=
  fun hf ↦ by
    have hle := hf.norm_taylorCoeffZero_two_le
    rw [taylorCoeffZero_koebeFun_two, norm_ofNat] at hle
    linarith

/-- Koebe obstruction for `Complex.IsDiscConvex`: for every `lam < 4`, the Koebe function does
not belong to `Complex.IsDiscConvex lam`. -/
theorem not_isDiscConvex_koebeFun {lam : ℝ} (hlam : lam < 4) : ¬ IsDiscConvex lam koebeFun :=
  fun hf ↦ by
    have hle := hf.norm_taylorCoeffZero_two_le
    rw [taylorCoeffZero_koebeFun_two, norm_ofNat] at hle
    linarith

end Witnesses

end Complex

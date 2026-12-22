module

public import PaperLib.Analysis.Complex.UnivalentDistortion.AreaTheorem
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import PaperLib.Analysis.Complex.UnivalentDistortion.Distortion
import PaperLib.Analysis.Complex.UnivalentDistortion.Koebe
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import TauCeti.Analysis.Calculus.Deriv.Polynomial
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.PowerSeries.FourierCoeff
import TauCeti.Analysis.Fourier.AreaEnergy
import TauCeti.Analysis.Green.Examples.CurveArea.Jordan
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Circle
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# Koebe In-Radius, Marty and Pick Bounds, Littlewood's Theorem, and Univalent Polynomials

This module develops the Koebe in-radius `Complex.koebeRadius` on subsets of `ℂ`, Marty's bound
in terms of the second Taylor coefficient $|a_2|$, Pick's bound $|a_2| \le 2(1 - M^{-1})$ for
bounded schlicht functions, Littlewood's unconditional coefficient bound $|a_k| \le e k$ for
$f \in \mathcal{S}$, resulting Koebe radius lower bounds for univalent polynomials, and the exact
univalence and Koebe radius characterization for quadratic polynomials $z + a z^2$.

## Main declarations

* `Complex.koebeRadius`, `Complex.koebeRadius_def`, `Complex.koebeRadius_nonneg`,
  `Complex.koebeRadius_mono`, `Complex.le_koebeRadius_of_ball_subset`,
  `Complex.ball_koebeRadius_subset`, `Complex.le_koebeRadius_iff_ball_subset`,
  `Complex.nonempty_compl_image_ball_of_isSchlicht`, `Complex.quarter_le_koebeRadius_of_isSchlicht`,
  `Complex.koebeRadius_image_ball_eq_infDist_sphere`: Koebe in-radius API and boundary-distance
  identity for univalent maps continuous on the closed unit disc.
* `Complex.inv_two_add_norm_a2_le_norm_of_notMem_image_of_isSchlicht`,
  `Complex.inv_two_add_norm_a2_le_koebeRadius_of_isSchlicht`: Marty's bound
  $(2 + |a_2|)^{-1} \le \mathrm{koebeRadius}(f(B(0, 1)))$.
* `Complex.one_le_of_isSchlicht_of_norm_le`,
  `Complex.norm_iteratedDeriv_two_zero_div_two_le_two_mul_one_sub_inv`,
  `Complex.one_add_inv_two_mul_div_four_le_koebeRadius`: Pick's bound for bounded schlicht
  functions and its combined Koebe radius lower bound.
* `Complex.norm_iteratedDeriv_zero_div_factorial_le_exp_one_mul`: Littlewood's coefficient theorem
  $|f^{(k)}(0) / k!| \le e k$ for $f \in \mathcal{S}$ and $k \ge 1$.
* `Complex.norm_polynomial_eval_le_sum_of_coeff_le`,
  `Complex.norm_polynomial_eval_le_exp_one_mul_tri`,
  `Complex.one_add_inv_exp_one_mul_add_one_div_four_le_koebeRadius_polynomial`,
  `Complex.one_add_inv_two_mul_exp_one_mul_sq_div_four_le_koebeRadius_polynomial`,
  `Complex.one_add_inv_mul_add_one_div_four_le_koebeRadius_polynomial_of_coeff_le`: polynomial
  growth and Koebe radius lower bounds (unconditional via Littlewood and conditional on
  $|a_k| \le k$).
* `Complex.isSchlicht_add_mul_sq_iff`, `Complex.koebeRadius_image_add_mul_sq`,
  `Complex.half_le_koebeRadius_image_add_mul_sq`: exact univalence and Koebe radius
  characterization for $z + a z^2$.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ENNReal Real Topology

namespace Complex

/-! ### Koebe in-radius -/

/-- The Koebe in-radius of a set `U ⊆ ℂ`: the distance from the origin to `Uᶜ`. -/
noncomputable def koebeRadius (U : Set ℂ) : ℝ := Metric.infDist 0 Uᶜ

/-- Definitional formula for `Complex.koebeRadius`. -/
theorem koebeRadius_def (U : Set ℂ) :
    koebeRadius U = Metric.infDist 0 Uᶜ := by rfl

/-- The Koebe in-radius is nonnegative. -/
theorem koebeRadius_nonneg (U : Set ℂ) : 0 ≤ koebeRadius U := Metric.infDist_nonneg

/-- Monotonicity of `Complex.koebeRadius` on sets with nonempty complement. -/
theorem koebeRadius_mono {U V : Set ℂ} (hUV : U ⊆ V) (hV : Vᶜ.Nonempty) :
    koebeRadius U ≤ koebeRadius V :=
  Metric.infDist_le_infDist_of_subset (Set.compl_subset_compl.mpr hUV) hV

/-- If `Uᶜ` is nonempty and `Metric.ball 0 r ⊆ U`, then `r ≤ koebeRadius U`. -/
theorem le_koebeRadius_of_ball_subset {U : Set ℂ} {r : ℝ} (hU : Uᶜ.Nonempty)
    (hsub : Metric.ball 0 r ⊆ U) : r ≤ koebeRadius U := by
  rw [koebeRadius_def, Metric.le_infDist hU]
  intro y hy; by_contra hlt; push Not at hlt
  exact hy (hsub (by simpa [Metric.mem_ball, dist_comm] using hlt))

/-- The open disc of radius `koebeRadius U` centered at `0` is contained in `U`. -/
theorem ball_koebeRadius_subset (U : Set ℂ) : Metric.ball 0 (koebeRadius U) ⊆ U := by
  intro z hz; by_contra hnot
  have hle : koebeRadius U ≤ dist 0 z := Metric.infDist_le_dist_of_mem hnot
  rw [Metric.mem_ball, dist_comm] at hz; linarith

/-- Characterization of lower bounds on `Complex.koebeRadius` via open discs about `0`. -/
theorem le_koebeRadius_iff_ball_subset {U : Set ℂ} {r : ℝ} (hU : Uᶜ.Nonempty) :
    r ≤ koebeRadius U ↔ Metric.ball 0 r ⊆ U :=
  ⟨fun hr ↦ (Metric.ball_subset_ball hr).trans (ball_koebeRadius_subset U),
    le_koebeRadius_of_ball_subset hU⟩

/-- The image of the open unit disc under a normalized schlicht map is not all of `ℂ`. -/
theorem nonempty_compl_image_ball_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    (f '' Metric.ball 0 1)ᶜ.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hne
  let g : ℂ → ℂ := Function.invFunOn f (Metric.ball 0 1)
  have hgd : Differentiable ℂ g := by
    rw [← differentiableOn_univ, ← hne]
    exact DifferentiableOn.invFunOn hf.differentiableOn isOpen_ball hf.injOn
  have hgb : Bornology.IsBounded (Set.range g) := by
    refine (Metric.isBounded_ball (x := (0 : ℂ)) (r := 1)).subset ?_
    rintro _ ⟨w, rfl⟩
    obtain ⟨z, hz, rfl⟩ : w ∈ f '' Metric.ball 0 1 := hne.symm ▸ Set.mem_univ w
    simpa [g, hf.injOn.leftInvOn_invFunOn hz] using hz
  have hhalf : ((1 / 2 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]; norm_num
  have heq := hgd.apply_eq_apply_of_bounded hgb (f 0) (f ((1 / 2 : ℝ) : ℂ))
  dsimp only [g] at heq
  rw [hf.injOn.leftInvOn_invFunOn (mem_ball_self one_pos),
    hf.injOn.leftInvOn_invFunOn hhalf] at heq
  norm_num at heq

/-- **Koebe's One-Quarter Theorem** in terms of `Complex.koebeRadius`. -/
theorem quarter_le_koebeRadius_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    (1 / 4 : ℝ) ≤ koebeRadius (f '' Metric.ball 0 1) :=
  le_koebeRadius_of_ball_subset (nonempty_compl_image_ball_of_isSchlicht hf)
    (ball_one_fourth_subset_image_of_isSchlicht hf)

/-- For a univalent holomorphic map on the open unit disc that extends continuously to the closed
unit disc and fixes `0`, the Koebe in-radius of `f '' Metric.ball 0 1` equals the distance from `0`
to the boundary image `f '' Metric.sphere 0 1`. -/
theorem koebeRadius_image_ball_eq_infDist_sphere {f : ℂ → ℂ}
    (hfc : ContinuousOn f (Metric.closedBall 0 1))
    (hfd : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hfi : Set.InjOn f (Metric.ball 0 1)) (hf0 : f 0 = 0) :
    koebeRadius (f '' Metric.ball 0 1) = Metric.infDist 0 (f '' Metric.sphere 0 1) := by
  let U : Set ℂ := f '' Metric.ball 0 1
  let S : Set ℂ := f '' Metric.sphere 0 1
  have hUo : IsOpen U := TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball hfd hfi
  have hS_ne : S.Nonempty := ⟨f 1, 1, by simp, rfl⟩
  have hS_sub : S ⊆ Uᶜ := by
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, heq⟩
    have hz1 : ‖z‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hz
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
    let r : ℝ := (1 - ‖w‖) / 2
    have hr_pos : 0 < r := by dsimp [r]; linarith
    have hball_sub : Metric.ball w r ⊆ Metric.ball 0 1 := fun x hx ↦ by
      rw [mem_ball_zero_iff]
      have hxw : ‖x - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hx
      have htri : ‖x‖ ≤ ‖w‖ + ‖x - w‖ := by
        simpa [add_comm] using norm_add_le (x - w) w
      dsimp [r] at hxw; linarith
    have hV_open : IsOpen (f '' Metric.ball w r) :=
      TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball (hfd.mono hball_sub)
        (hfi.mono hball_sub)
    have hnhds := (hfc z (by rw [mem_closedBall_zero_iff, hz1])).preimage_mem_nhdsWithin
      (hV_open.mem_nhds ⟨w, mem_ball_self hr_pos, heq⟩)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hnhds
    let t : ℝ := min (min (δ / 2) (r / 2)) (1 / 2)
    have ht_pos : 0 < t := lt_min (lt_min (half_pos hδ_pos) (half_pos hr_pos)) (by norm_num)
    have ht_lt_δ : t < δ :=
      (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    have ht_lt_r : t < r :=
      (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hr_pos))
    have ht_le_half : t ≤ 1 / 2 := min_le_right _ _
    let x : ℂ := ((1 - t : ℝ) : ℂ) * z
    have hx_norm : ‖x‖ = 1 - t := by
      dsimp [x]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hz1, mul_one]
    have hx_ball : x ∈ Metric.ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hx_norm]; linarith
    have hx_dist : dist x z < δ := by
      rw [dist_eq_norm, show x - z = ((-t : ℝ) : ℂ) * z by dsimp [x]; push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, hz1, mul_one]
      exact ht_lt_δ
    obtain ⟨w', hw', hfw'⟩ := hδ_sub ⟨hx_dist, ball_subset_closedBall hx_ball⟩
    rw [← hfi hx_ball (hball_sub hw') hfw'.symm] at hw'
    have hxw : ‖x - w‖ < r := by simpa [Metric.mem_ball, dist_eq_norm] using hw'
    have htri : ‖x‖ ≤ ‖w‖ + ‖x - w‖ := by simpa [add_comm] using norm_add_le (x - w) w
    dsimp [r] at hxw ht_lt_r; linarith
  have hUc_ne : Uᶜ.Nonempty := hS_ne.mono hS_sub
  refine le_antisymm (Metric.infDist_le_infDist_of_subset hS_sub hS_ne)
    (le_koebeRadius_of_ball_subset hUc_ne ?_)
  let R : ℝ := Metric.infDist 0 S
  rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := (0 : ℂ)) (s := S)) with hR0 | hR_pos
  · rw [← hR0, Metric.ball_zero]; exact empty_subset U
  · have hcl_sub : closure U ⊆ U ∪ S := by
      have hcomp := (isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hfc
      calc closure U ⊆ f '' Metric.closedBall 0 1 :=
            closure_minimal (image_mono ball_subset_closedBall) hcomp.isClosed
        _ = f '' (Metric.ball 0 1 ∪ Metric.sphere 0 1) := by rw [Metric.ball_union_sphere]
        _ = U ∪ S := image_union f _ _
    refine (convex_ball (0 : ℂ) R).isPreconnected.subset_of_closure_inter_subset hUo
      ⟨0, mem_ball_self hR_pos, 0, mem_ball_self one_pos, hf0⟩ ?_
    rintro y ⟨hyc, hyb⟩
    rcases hcl_sub hyc with hyU | hyS
    · exact hyU
    · exfalso
      have hle : R ≤ dist 0 y := Metric.infDist_le_dist_of_mem hyS
      rw [Metric.mem_ball, dist_comm] at hyb; linarith

/-! ### Marty's bound -/

/-- **Marty's bound (omitted-value form):** if $f \in \mathcal{S}$ omits $w \in \mathbb{C}$ on
`Metric.ball (0 : ℂ) 1`, then $(2 + |f''(0) / 2|)^{-1} \le |w|$. -/
theorem inv_two_add_norm_a2_le_norm_of_notMem_image_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {w : ℂ} (hw : w ∉ f '' Metric.ball 0 1) :
    (2 + ‖iteratedDeriv 2 f 0 / 2‖)⁻¹ ≤ ‖w‖ := by
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hw0 : w ≠ 0 := fun h0 ↦ hw ⟨0, h0_mem, hf.map_zero.trans h0.symm⟩
  let g : ℂ → ℂ := fun z ↦ w * f z / (w - f z)
  have hsub_ne : ∀ z ∈ Metric.ball (0 : ℂ) 1, w - f z ≠ 0 :=
    fun z hz hsub ↦ hw ⟨z, hz, (sub_eq_zero.mp hsub).symm⟩
  have hd_g : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (w ^ 2 * deriv f z / (w - f z) ^ 2) z := by
    intro z hz
    have hdf := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hden := hsub_ne z hz
    exact ((hdf.const_mul w).div (hdf.const_sub w) hden).congr_deriv (by field_simp [hden]; ring)
  have hg_sch : IsSchlicht g := by
    refine isSchlicht_iff.mpr ⟨fun z hz ↦ (hd_g z hz).differentiableAt.differentiableWithinAt, ?_,
      by simp [g, hf.map_zero], ?_⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      dsimp [g] at heq; rw [div_eq_div_iff (hsub_ne z₁ hz₁) (hsub_ne z₂ hz₂)] at heq
      have hdiff : w ^ 2 * (f z₁ - f z₂) = 0 := by linear_combination heq
      exact hf.injOn hz₁ hz₂
        (sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (pow_ne_zero 2 hw0)))
    · rw [(hd_g 0 h0_mem).deriv, hf.map_zero, hf.deriv_zero, sub_zero, mul_one,
        div_self (pow_ne_zero 2 hw0)]
  have han_f : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0_mem)
  have hd2_g : iteratedDeriv 2 g 0 / 2 = iteratedDeriv 2 f 0 / 2 + w⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv g =ᶠ[𝓝 0] fun z ↦ w ^ 2 * deriv f z / (w - f z) ^ 2 := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz using (hd_g z hz).deriv
    have p1 : HasDerivAt (fun z ↦ w ^ 2 * deriv f z) (w ^ 2 * deriv (deriv f) 0) 0 :=
      (han_f.deriv.differentiableAt.hasDerivAt).const_mul (w ^ 2)
    have p2 : HasDerivAt (fun z ↦ (w - f z) ^ 2) (2 * (w - f 0) ^ 1 * (-deriv f 0)) 0 :=
      ((han_f.differentiableAt.hasDerivAt).const_sub w).pow 2
    have hdiv : HasDerivAt (fun z ↦ w ^ 2 * deriv f z / (w - f z) ^ 2)
        ((w ^ 2 * deriv (deriv f) 0 * (w - f 0) ^ 2 -
            w ^ 2 * deriv f 0 * (2 * (w - f 0) ^ 1 * (-deriv f 0))) /
          ((w - f 0) ^ 2) ^ 2) 0 := p1.div p2 (pow_ne_zero 2 (hsub_ne 0 h0_mem))
    rw [hev.deriv_eq, hdiv.deriv, hf.map_zero, hf.deriv_zero]; field_simp [hw0]; ring
  have hb_g := norm_iteratedDeriv_two_zero_div_two_le_two hg_sch
  have hinv_le : ‖w‖⁻¹ ≤ 2 + ‖iteratedDeriv 2 f 0 / 2‖ := by
    rw [← norm_inv, show w⁻¹ = iteratedDeriv 2 g 0 / 2 - iteratedDeriv 2 f 0 / 2 by
      linear_combination -hd2_g]
    exact (norm_sub_le _ _).trans (by linarith)
  exact (inv_le_comm₀ (by positivity) (norm_pos_iff.mpr hw0)).mpr hinv_le

/-- **Marty's bound (in-radius form):** for every $f \in \mathcal{S}$,
$(2 + |f''(0) / 2|)^{-1} \le \mathrm{koebeRadius}(f(B(0, 1)))$. -/
theorem inv_two_add_norm_a2_le_koebeRadius_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f) :
    (2 + ‖iteratedDeriv 2 f 0 / 2‖)⁻¹ ≤ koebeRadius (f '' Metric.ball 0 1) := by
  rw [koebeRadius_def, Metric.le_infDist (nonempty_compl_image_ball_of_isSchlicht hf)]
  intro w hw; rw [dist_zero_left]
  exact inv_two_add_norm_a2_le_norm_of_notMem_image_of_isSchlicht hf hw

/-! ### Pick's bound for bounded schlicht functions -/

private lemma diffContOnCl_ball_of_differentiableOn {g : ℂ → ℂ} {r : ℝ}
    (hg : DifferentiableOn ℂ g (Metric.ball 0 1)) (hr0 : 0 < r) (hr1 : r < 1) :
    DiffContOnCl ℂ g (Metric.ball 0 r) :=
  ⟨hg.mono (Metric.ball_subset_ball hr1.le), by
    rw [closure_ball (0 : ℂ) hr0.ne']
    exact (hg.mono (Metric.closedBall_subset_ball hr1)).continuousOn⟩

/-- Any uniform upper bound `M` for a normalized schlicht map on `Metric.ball (0 : ℂ) 1`
satisfies `1 ≤ M`. -/
theorem one_le_of_isSchlicht_of_norm_le {f : ℂ → ℂ} {M : ℝ} (hf : IsSchlicht f)
    (hb : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ M) : 1 ≤ M := by
  refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
  by_cases hr0 : 0 < r
  · have hdc := diffContOnCl_ball_of_differentiableOn hf.differentiableOn hr0 hr
    have h1 := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr0 hdc fun z hz ↦
      hb z (Metric.closedBall_subset_ball hr (Metric.sphere_subset_closedBall hz))
    rw [hf.deriv_zero, norm_one, le_div_iff₀ hr0, one_mul] at h1
    exact h1
  · have h0 := hb 0 (mem_ball_self one_pos)
    rw [hf.map_zero, norm_zero] at h0
    linarith

/-- **Pick's bound:** if $f \in \mathcal{S}$ satisfies $|f(z)| \le M$ on `Metric.ball (0 : ℂ) 1`,
then $|f''(0) / 2| \le 2 (1 - M^{-1})$. -/
theorem norm_iteratedDeriv_two_zero_div_two_le_two_mul_one_sub_inv {f : ℂ → ℂ} {M : ℝ}
    (hf : IsSchlicht f) (hb : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ M) :
    ‖iteratedDeriv 2 f 0 / 2‖ ≤ 2 * (1 - M⁻¹) := by
  have hM1 : 1 ≤ M := one_le_of_isSchlicht_of_norm_le hf hb
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hM_ne : (M : ℂ) ≠ 0 := by exact_mod_cast hM_pos.ne'
  have hlt : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖f z‖ < M := by
    intro z hz
    refine lt_of_le_of_ne (hb z hz) fun heq ↦ ?_
    have hmax : IsMaxOn (norm ∘ f) (Metric.ball 0 1) z := fun w hw ↦ by
      simpa [Function.comp_apply, heq] using hb w hw
    have hconst := Complex.norm_eqOn_of_isPreconnected_of_isMaxOn
      (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball hf.differentiableOn hz hmax
      (mem_ball_self one_pos)
    simp only [Function.comp_apply, Function.const_apply, hf.map_zero, norm_zero, heq] at hconst
    linarith
  let a₂ : ℂ := iteratedDeriv 2 f 0 / 2
  let θ : ℝ := Complex.arg a₂
  let k : ℂ → ℂ := rotatedKoebeFun θ
  let g : ℂ → ℂ := fun z ↦ (M : ℂ) * k (f z / (M : ℂ))
  have hk_sch : IsSchlicht k := isSchlicht_rotatedKoebeFun θ
  have hdiv_mem : ∀ z ∈ Metric.ball (0 : ℂ) 1, f z / (M : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg hM_pos.le,
      div_lt_one hM_pos]
    exact hlt z hz
  have hd_g : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      HasDerivAt g (deriv k (f z / (M : ℂ)) * deriv f z) z := by
    intro z hz
    have hdf := (hf.differentiableOn.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have hdk := (hk_sch.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hdiv_mem z hz))).hasDerivAt
    exact ((hdk.comp z (hdf.div_const (M : ℂ))).const_mul (M : ℂ)).congr_deriv
      (by field_simp [hM_ne])
  have h0_mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hg_sch : IsSchlicht g := by
    refine isSchlicht_iff.mpr ⟨fun z hz ↦ (hd_g z hz).differentiableAt.differentiableWithinAt, ?_,
      by simp [g, k, hf.map_zero], ?_⟩
    · intro z₁ hz₁ z₂ hz₂ heq
      have h1 := mul_left_cancel₀ hM_ne (by simpa [g] using heq)
      have h2 := hk_sch.injOn (hdiv_mem z₁ hz₁) (hdiv_mem z₂ hz₂) h1
      exact hf.injOn hz₁ hz₂ (div_left_inj₀ hM_ne |>.mp h2)
    · rw [(hd_g 0 h0_mem).deriv, hf.map_zero, zero_div, hk_sch.deriv_zero, hf.deriv_zero, mul_one]
  have hd2_g : iteratedDeriv 2 g 0 / 2 = a₂ + 2 * Complex.exp (θ * I) / (M : ℂ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv g =ᶠ[𝓝 0] (deriv k ∘ fun w ↦ f w / (M : ℂ)) * deriv f := by
      filter_upwards [isOpen_ball.mem_nhds h0_mem] with z hz using (hd_g z hz).deriv
    have han_f : AnalyticAt ℂ f 0 := hf.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0_mem)
    have han_k : AnalyticAt ℂ k 0 :=
      hk_sch.differentiableOn.analyticAt (isOpen_ball.mem_nhds h0_mem)
    have hdf0 : HasDerivAt (fun z ↦ f z / (M : ℂ)) (1 / (M : ℂ)) 0 := by
      simpa [hf.deriv_zero] using han_f.differentiableAt.hasDerivAt.div_const (M : ℂ)
    have hdk1 : HasDerivAt (deriv k ∘ fun z ↦ f z / (M : ℂ))
        (deriv (deriv k) 0 * (1 / (M : ℂ))) 0 := by
      have h1 : HasDerivAt (deriv k) (deriv (deriv k) (f 0 / (M : ℂ))) (f 0 / (M : ℂ)) := by
        rw [hf.map_zero, zero_div]; exact han_k.deriv.differentiableAt.hasDerivAt
      have hcomp := h1.comp 0 hdf0
      rwa [hf.map_zero, zero_div] at hcomp
    have hprod := hdk1.mul han_f.deriv.differentiableAt.hasDerivAt
    rw [hev.deriv_eq, hprod.deriv, Function.comp_apply, hf.map_zero, zero_div, hk_sch.deriv_zero,
      hf.deriv_zero]
    have hk2 : deriv (deriv k) 0 / 2 = 2 * Complex.exp (θ * I) := by
      simpa [k, iteratedDeriv_succ] using iteratedDeriv_two_rotatedKoebeFun_zero θ
    have hf2 : deriv (deriv f) 0 / 2 = a₂ := by simp [a₂, iteratedDeriv_succ]
    linear_combination hf2 + hk2 / (M : ℂ)
  have hbieb := norm_iteratedDeriv_two_zero_div_two_le_two hg_sch
  rw [hd2_g] at hbieb
  have hsum_eq : a₂ + 2 * Complex.exp (θ * I) / (M : ℂ) =
      (((‖a₂‖ + 2 / M : ℝ) : ℂ)) * Complex.exp (θ * I) := by
    have hpolar : a₂ = (‖a₂‖ : ℂ) * Complex.exp (θ * I) :=
      (Complex.norm_mul_exp_arg_mul_I a₂).symm
    conv_lhs => rw [hpolar]
    push_cast; ring
  rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
    Complex.norm_exp_ofReal_mul_I, mul_one] at hbieb
  rw [mul_sub, mul_one, ← div_eq_mul_inv]; linarith

/-- **Marty--Pick Koebe radius bound:** if $f \in \mathcal{S}$ satisfies $|f(z)| \le M$ on
`Metric.ball (0 : ℂ) 1`, then $(1 + (2 M)^{-1}) / 4 \le \mathrm{koebeRadius}(f(B(0, 1)))$. -/
theorem one_add_inv_two_mul_div_four_le_koebeRadius {f : ℂ → ℂ} {M : ℝ}
    (hf : IsSchlicht f) (hb : ∀ z ∈ Metric.ball 0 1, ‖f z‖ ≤ M) :
    (1 + (2 * M)⁻¹) / 4 ≤ koebeRadius (f '' Metric.ball 0 1) := by
  have hM1 : 1 ≤ M := one_le_of_isSchlicht_of_norm_le hf hb
  have hM_pos : 0 < M := zero_lt_one.trans_le hM1
  have hpick := norm_iteratedDeriv_two_zero_div_two_le_two_mul_one_sub_inv hf hb
  have hmarty := inv_two_add_norm_a2_le_koebeRadius_of_isSchlicht hf
  have hden_pos : 0 < 2 + ‖iteratedDeriv 2 f 0 / 2‖ := by positivity
  have hsub_pos : 0 < 1 - (2 * M)⁻¹ := by
    have : (2 * M)⁻¹ ≤ 1 / 2 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
    linarith
  have hbound : 2 + ‖iteratedDeriv 2 f 0 / 2‖ ≤ 4 * (1 - (2 * M)⁻¹) := by
    have hinv : 2 * M⁻¹ = 4 * (2 * M)⁻¹ := by field_simp [hM_pos.ne']; ring
    linarith
  have hstep1 : (4 * (1 - (2 * M)⁻¹))⁻¹ ≤ (2 + ‖iteratedDeriv 2 f 0 / 2‖)⁻¹ :=
    inv_anti₀ hden_pos hbound
  have hstep2 : (1 + (2 * M)⁻¹) / 4 ≤ (4 * (1 - (2 * M)⁻¹))⁻¹ := by
    rw [div_eq_mul_inv, mul_inv_rev (4 : ℝ) (1 - (2 * M)⁻¹)]
    gcongr
    rw [le_inv_comm₀ (by positivity) hsub_pos, inv_eq_one_div (1 + (2 * M)⁻¹),
      le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg ((2 * M)⁻¹)]
  exact hstep2.trans (hstep1.trans hmarty)

/-! ### Littlewood's coefficient theorem -/

private lemma fourierCoeffOn_circleMap_eq_div_two_pi {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r) (n : ℤ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ g (circleMap 0 r θ)) n =
      (2 * Real.pi : ℂ)⁻¹ * (r : ℂ) ^ n *
        ∫ θ in 0..2 * Real.pi, circleMap 0 r θ ^ (-n) * g (circleMap 0 r θ) := by
  rw [AddCircle.fourierCoeffOn_eq_integral]
  simp only [sub_zero, real_smul, smul_eq_mul, one_div, ofReal_inv, ofReal_mul, ofReal_ofNat]
  rw [mul_assoc]
  congr 1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hr0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun θ _ ↦ ?_
  rw [AddCircle.fourier_coe_apply]
  simp only [sub_zero, circleMap, zero_add]
  rw [mul_zpow, ← Complex.exp_intCast_mul]
  have hexp : Complex.exp (2 * ↑Real.pi * I * ↑(-n) * ↑θ / ↑(2 * Real.pi)) =
      Complex.exp (↑(-n) * (↑θ * I)) := by congr 1; push_cast; field_simp [hpi]
  have hrpow : (r : ℂ) ^ n * ((r : ℂ) ^ (-n) * Complex.exp (↑(-n) * (↑θ * I))) =
      Complex.exp (↑(-n) * (↑θ * I)) := by
    rw [← mul_assoc, ← zpow_add₀ hr0, add_neg_cancel, zpow_zero, one_mul]
  rw [hexp]; linear_combination -hrpow * g (↑r * Complex.exp (↑θ * I))

private lemma fourierCoeffOn_circleMap_of_diffContOnCl_nat {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 r)) (m : ℕ) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ g (circleMap 0 r θ)) (m : ℤ) =
      (r : ℂ) ^ m * (iteratedDeriv m g 0 / (m.factorial : ℂ)) := by
  rw [fourierCoeffOn_circleMap_eq_div_two_pi hr (m : ℤ)]
  have h1 := TauCeti.circleIntegral_sub_zpow_sub_one_smul g 0 hr.ne' (-(m : ℤ))
  have h2 := hg.circleIntegral_one_div_sub_center_pow_smul hr m
  have hcongr : (∮ z in C(0, r), (z - 0) ^ (-(m : ℤ) - 1) • g z) =
      ∮ z in C(0, r), (1 / (z - 0) ^ (m + 1)) • g z := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [sub_zero, smul_eq_mul, one_div]
    congr 2
    rw [show -(m : ℤ) - 1 = -((m + 1 : ℕ) : ℤ) by push_cast; ring, zpow_neg, zpow_natCast]
  rw [hcongr, show (∮ z in C(0, r), (1 / (z - 0) ^ (m + 1)) • g z) =
      (2 * ↑Real.pi * I / (m.factorial : ℂ)) • iteratedDeriv m g 0 by
      simpa [one_div, inv_pow] using h2] at h1
  simp only [smul_eq_mul] at h1
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  have hfac : (m.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have hint : (∫ θ in 0..2 * Real.pi, circleMap 0 r θ ^ (-(m : ℤ)) * g (circleMap 0 r θ)) =
      2 * Real.pi * (iteratedDeriv m g 0 / (m.factorial : ℂ)) := by
    apply mul_left_cancel₀ I_ne_zero; rw [← h1]; field_simp [hfac]
  rw [hint, zpow_natCast]; field_simp [hpi]

private lemma fourierCoeffOn_circleMap_of_diffContOnCl_neg {g : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hg : DiffContOnCl ℂ g (Metric.ball 0 r)) {n : ℤ} (hn : n < 0) :
    AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ : ℝ ↦ g (circleMap 0 r θ)) n = 0 := by
  rw [fourierCoeffOn_circleMap_eq_div_two_pi hr n]
  have h0 := hg.intervalIntegral_circleMap_zpow_smul_eq_zero hr.le (neg_pos.mpr hn)
  simp only [smul_eq_mul] at h0; rw [h0, mul_zero]

private lemma area_series_bound_of_odd_lift {f h : ℂ → ℂ} (hf : IsSchlicht f) (hh : IsSchlicht h)
    (hsq : ∀ z ∈ Metric.ball (0 : ℂ) 1, h z ^ 2 = f (z ^ 2)) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    Summable (fun m : ℕ ↦ (m : ℝ) * ‖iteratedDeriv m h 0 / (m.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * m)) ∧
      (∑' m : ℕ, (m : ℝ) * ‖iteratedDeriv m h 0 / (m.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * m)) ≤
        ρ ^ 2 / (1 - ρ ^ 2) ^ 2 := by
  let γ : ℝ → ℂ := fun θ ↦ h (circleMap 0 ρ θ)
  have hmem : ∀ θ : ℝ, circleMap 0 ρ θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hρ0]; exact hρ1
  have hAC : AbsolutelyContinuousOnInterval γ 0 (2 * Real.pi) :=
    (TauCeti.absolutelyContinuousOnInterval_circleMap 0 ρ 0 (2 * Real.pi)).comp_of_contDiffAt
      fun _ ⟨θ, _, hθ⟩ ↦ ((hh.differentiableOn.contDiffOn isOpen_ball).contDiffAt
        (isOpen_ball.mem_nhds (hθ ▸ hmem θ))).restrict_scalars ℝ
  have hclosed : γ 0 = γ (2 * Real.pi) := by
    change h (circleMap 0 ρ 0) = h (circleMap 0 ρ (2 * Real.pi))
    rw [show (2 * Real.pi : ℝ) = 0 + 2 * Real.pi by ring, (periodic_circleMap 0 ρ) 0]
  have hinj : Set.InjOn γ (Ico 0 (2 * Real.pi)) := fun θ₁ hθ₁ θ₂ hθ₂ heq ↦
    injOn_circleMap_of_abs_sub_le' hρ0.ne' (by linarith) hθ₁ hθ₂
      (hh.injOn (hmem θ₁) (hmem θ₂) heq)
  have hderiv : ∀ θ : ℝ, HasDerivAt γ ((circleMap 0 ρ θ * I) • deriv h (circleMap 0 ρ θ)) θ :=
    fun θ ↦ ((hh.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (hmem θ))).hasDerivAt).scomp θ (hasDerivAt_circleMap 0 ρ θ)
  have hcont_γ' : Continuous (fun θ ↦ (circleMap 0 ρ θ * I) • deriv h (circleMap 0 ρ θ)) :=
    Continuous.smul ((continuous_circleMap 0 ρ).mul continuous_const)
      ((hh.differentiableOn.deriv isOpen_ball).continuousOn.comp_continuous
        (continuous_circleMap 0 ρ) hmem)
  have harea := TauCeti.hasSum_mul_sq_fourierCoeffOn_signedArea Real.two_pi_pos hAC
    (Eventually.of_forall fun θ _ ↦ hderiv θ) hclosed
    ((hcont_γ'.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top)
  have hdc := diffContOnCl_ball_of_differentiableOn hh.differentiableOn hρ0 hρ1
  have hneg_zero : ∀ n : ℕ,
      Real.pi * ((-((n : ℤ) + 1) : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) + 1))‖ ^ 2 = 0 := fun n ↦ by
    rw [fourierCoeffOn_circleMap_of_diffContOnCl_neg hρ0 hdc (by omega)]; simp
  have hpos_sum : HasSum (fun m : ℕ ↦ Real.pi * ((m : ℤ) : ℝ) *
      ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (m : ℤ)‖ ^ 2) (TauCeti.signedArea γ 0
          (2 * Real.pi)) := by
    have hnat : HasSum (fun m : ℕ ↦ Real.pi * ((m : ℤ) : ℝ) *
        ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (m : ℤ)‖ ^ 2)
        (∑' m : ℕ, Real.pi * ((m : ℤ) : ℝ) * ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ
            (m : ℤ)‖ ^ 2) :=
      (harea.summable.comp_injective fun _ _ hmn ↦ by omega).hasSum
    have heq := harea.unique (HasSum.of_nat_of_neg_add_one hnat
      (hasSum_zero.congr_fun fun n ↦ hneg_zero n))
    rw [add_zero] at heq; rwa [← heq] at hnat
  have hpos_eq : HasSum
      (fun m : ℕ ↦ (m : ℝ) * ‖iteratedDeriv m h 0 / (m.factorial : ℂ)‖ ^ 2 * ρ ^ (2 * m))
      (TauCeti.signedArea γ 0 (2 * Real.pi) / Real.pi) := by
    rw [div_eq_inv_mul]
    refine (hpos_sum.mul_left Real.pi⁻¹).congr_fun fun m ↦ ?_
    rw [fourierCoeffOn_circleMap_of_diffContOnCl_nat hρ0 hdc m]
    simp only [Int.cast_natCast, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hρ0.le, mul_pow, ← pow_mul, mul_comm m 2]
    field_simp [Real.pi_ne_zero]
  let M : ℝ := ρ / (1 - ρ ^ 2)
  have hM_pos : 0 < M := div_pos hρ0 (sub_pos.mpr (by nlinarith))
  have him_sub : γ '' uIcc 0 (2 * Real.pi) ⊆ Metric.closedBall 0 M := by
    rintro _ ⟨θ, _, rfl⟩
    rw [mem_closedBall_zero_iff]
    let z : ℂ := circleMap 0 ρ θ
    have hz_norm : ‖z‖ = ρ := by simp [z, norm_circleMap_zero, abs_of_pos hρ0]
    have hz2_ball : z ^ 2 ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_pow, hz_norm]; nlinarith
    have hgrowth := (norm_bounds_of_isSchlicht hf hz2_ball).2
    rw [← hsq z (hmem θ), norm_pow, norm_pow, hz_norm] at hgrowth
    have hM2 : M ^ 2 = ρ ^ 2 / (1 - ρ ^ 2) ^ 2 := by dsimp [M]; rw [div_pow]
    nlinarith [norm_nonneg (h z)]
  have hfill_sub : TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \ (γ '' uIcc 0 (2 * Real.pi)) ⊆
      Metric.closedBall 0 M := by
    have hne : (γ '' uIcc 0 (2 * Real.pi)).Nonempty := ⟨γ 0, 0, left_mem_uIcc, rfl⟩
    exact sdiff_subset.trans ((TauCeti.filledHull_subset_closedConvexHull hne).trans
      (closedConvexHull_min him_sub (convex_closedBall 0 M) isClosed_closedBall))
  refine ⟨hpos_eq.summable, ?_⟩
  rw [hpos_eq.tsum_eq, div_le_iff₀ Real.pi_pos]
  calc TauCeti.signedArea γ 0 (2 * Real.pi)
      ≤ |TauCeti.signedArea γ 0 (2 * Real.pi)| := le_abs_self _
    _ = volume.real (TauCeti.filledHull (γ '' uIcc 0 (2 * Real.pi)) \
          (γ '' uIcc 0 (2 * Real.pi))) :=
        hAC.abs_signedArea_eq_volume_real Real.two_pi_pos hclosed hinj
    _ ≤ volume.real (Metric.closedBall (0 : ℂ) M) :=
        measureReal_mono hfill_sub measure_closedBall_lt_top.ne
    _ = Real.pi * M ^ 2 := by
        simp [Measure.real, Complex.volume_closedBall, ENNReal.toReal_mul, ENNReal.toReal_pow,
          hM_pos.le, mul_comm]
    _ = ρ ^ 2 / (1 - ρ ^ 2) ^ 2 * Real.pi := by dsimp [M]; rw [div_pow, mul_comm]

private lemma mean_norm_circleMap_le_of_isSchlicht {f : ℂ → ℂ} (hf : IsSchlicht f)
    {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1) :
    (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖ ≤ R / (1 - R) := by
  obtain ⟨h, hh, _, hsq, _, _⟩ := exists_odd_isSchlicht_sq_eq hf
  let r : ℝ := Real.sqrt R
  have hr0 : 0 < r := Real.sqrt_pos.mpr hR0
  have hr1 : r < 1 := by rw [Real.sqrt_lt' zero_lt_one, one_pow]; exact hR1
  have hr2 : r ^ 2 = R := Real.sq_sqrt hR0.le
  let c : ℕ → ℝ := fun m ↦ ‖iteratedDeriv m h 0 / (m.factorial : ℂ)‖ ^ 2
  have hc0 : c 0 = 0 := by simp [c, hh.map_zero]
  have hfin_le : ∀ N : ℕ, ∑ m ∈ Finset.range N, c m * r ^ (2 * m) ≤ r ^ 2 / (1 - r ^ 2) := by
    intro N
    have hpt : ∀ ρ ∈ uIcc (0 : ℝ) r,
        ∑ m ∈ Finset.range N, (m : ℝ) * c m * ρ ^ (2 * m - 1) ≤ ρ / (1 - ρ ^ 2) ^ 2 := by
      intro ρ hρ
      rw [uIcc_of_le hr0.le] at hρ
      rcases eq_or_lt_of_le hρ.1 with rfl | hρ_pos
      · rw [Finset.sum_eq_zero fun m _ ↦ by
          cases m with
          | zero => simp
          | succ m => rw [zero_pow (by omega : 2 * (m + 1) - 1 ≠ 0), mul_zero]]; simp
      · obtain ⟨hsum, htsum⟩ := area_series_bound_of_odd_lift hf hh hsq hρ_pos (hρ.2.trans_lt hr1)
        have hmul_eq : ρ * ∑ m ∈ Finset.range N, (m : ℝ) * c m * ρ ^ (2 * m - 1) =
            ∑ m ∈ Finset.range N, (m : ℝ) * c m * ρ ^ (2 * m) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun m _ ↦ ?_
          cases m with
          | zero => simp
          | succ m =>
            have hpow : ρ * ρ ^ (2 * (m + 1) - 1) = ρ ^ (2 * (m + 1)) := by
              rw [← pow_succ', show 2 * (m + 1) - 1 + 1 = 2 * (m + 1) by omega]
            linear_combination ((m + 1 : ℕ) : ℝ) * c (m + 1) * hpow
        have hle := (hsum.sum_le_tsum (Finset.range N) fun m _ ↦ by positivity).trans htsum
        rw [← hmul_eq] at hle
        exact le_of_mul_le_mul_left (hle.trans_eq (by ring)) hρ_pos
    have hint_lhs : ∫ ρ in 0..r, (∑ m ∈ Finset.range N, (m : ℝ) * c m * ρ ^ (2 * m - 1)) =
        (∑ m ∈ Finset.range N, c m * r ^ (2 * m)) / 2 := by
      rw [intervalIntegral.integral_finsetSum (s := Finset.range N)
        (f := fun m ρ ↦ (m : ℝ) * c m * ρ ^ (2 * m - 1)) fun m _ ↦
        (continuous_const.mul (continuous_pow (2 * m - 1))).intervalIntegrable 0 r, Finset.sum_div]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      cases m with
      | zero => simp [hc0]
      | succ m =>
        have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun ρ : ℝ ↦ c (m + 1) * ρ ^ (2 * (m + 1)) / 2)
          (f' := fun ρ : ℝ ↦ ((m + 1 : ℕ) : ℝ) * c (m + 1) * ρ ^ (2 * (m + 1) - 1))
          (a := 0) (b := r)
          (fun ρ _ ↦ (((hasDerivAt_pow (2 * (m + 1)) ρ).const_mul (c (m + 1))).div_const
            2).congr_deriv (by push_cast; ring))
          ((continuous_const.mul (continuous_pow (2 * (m + 1) - 1))).intervalIntegrable 0 r)
        simpa [zero_pow (by omega : 2 * (m + 1) ≠ 0)] using hFTC
    have hcont_rhs : ContinuousOn (fun ρ : ℝ ↦ ρ / (1 - ρ ^ 2) ^ 2) (uIcc 0 r) := by
      refine continuousOn_id.div (((continuousOn_const.sub (continuousOn_pow 2)).pow 2)) ?_
      intro ρ hρ; rw [uIcc_of_le hr0.le] at hρ
      exact pow_ne_zero 2 (sub_pos.mpr (by nlinarith [hρ.1, hρ.2, hr1])).ne'
    have hint_rhs : ∫ ρ in 0..r, ρ / (1 - ρ ^ 2) ^ 2 = r ^ 2 / (2 * (1 - r ^ 2)) := by
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ρ : ℝ ↦ (2 * (1 - ρ ^ 2))⁻¹) (f' := fun ρ : ℝ ↦ ρ / (1 - ρ ^ 2) ^ 2)
        (a := 0) (b := r)
        (fun ρ hρ ↦ by
          rw [uIcc_of_le hr0.le] at hρ
          have h1 : 1 - ρ ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith [hρ.1, hρ.2, hr1])).ne'
          have hd1 : HasDerivAt (fun x : ℝ ↦ 2 * (1 - x ^ 2)) (2 * (-(2 * ρ ^ 1))) ρ := by
            simpa using (((hasDerivAt_pow 2 ρ).const_sub 1).const_mul 2)
          exact (hd1.inv (mul_ne_zero two_ne_zero h1)).congr_deriv (by field_simp [h1]))
        hcont_rhs.intervalIntegrable
      rw [hFTC]
      have h1r : 1 - r ^ 2 ≠ 0 := (sub_pos.mpr (by nlinarith)).ne'
      field_simp [h1r]; ring
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hr0.le
      ((continuous_finsetSum _ fun m _ ↦
        continuous_const.mul (continuous_pow (2 * m - 1))).intervalIntegrable 0 r)
      hcont_rhs.intervalIntegrable fun ρ hρ ↦ hpt ρ (uIcc_of_le hr0.le ▸ hρ)
    simp only [Pi.mul_apply] at hmono
    rw [hint_lhs, hint_rhs, ← div_div, div_right_comm] at hmono
    linarith
  let γ : ℝ → ℂ := fun θ ↦ h (circleMap 0 r θ)
  have hmem : ∀ θ : ℝ, circleMap 0 r θ ∈ Metric.ball (0 : ℂ) 1 := fun θ ↦ by
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]; exact hr1
  have hγ_cont : Continuous γ :=
    (hh.differentiableOn.continuousOn).comp_continuous (continuous_circleMap 0 r) hmem
  have hγ_L2 : MemLp γ 2 (volume.restrict (Ioc 0 (2 * Real.pi))) :=
    (hγ_cont.continuousOn.memLp_top_restrict_of_subset_isCompact isCompact_Icc measurableSet_Ioc
      Ioc_subset_Icc_self).mono_exponent le_top
  have hparseval := AddCircle.hasSum_sq_fourierCoeffOn Real.two_pi_pos hγ_L2
  have hdc := diffContOnCl_ball_of_differentiableOn hh.differentiableOn hr0 hr1
  have hparseval_nat : HasSum (fun m : ℕ ↦ c m * r ^ (2 * m))
      ((2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, ‖γ θ‖ ^ 2) := by
    have hneg_zero : ∀ n : ℕ, ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (-((n : ℤ) +
        1))‖ ^ 2 = 0 :=
      fun n ↦ by rw [fourierCoeffOn_circleMap_of_diffContOnCl_neg hr0 hdc (by omega)]; simp
    have hnat : HasSum (fun m : ℕ ↦ ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (m : ℤ)‖ ^ 2)
        (∑' m : ℕ, ‖AddCircle.fourierCoeffOn Real.two_pi_pos γ (m : ℤ)‖ ^ 2) :=
      (hparseval.summable.comp_injective fun _ _ hmn ↦ by omega).hasSum
    have heq := hparseval.unique (HasSum.of_nat_of_neg_add_one hnat
      (hasSum_zero.congr_fun fun n ↦ hneg_zero n))
    rw [add_zero, sub_zero, smul_eq_mul] at heq; rw [← heq] at hnat
    refine hnat.congr_fun fun m ↦ ?_
    rw [fourierCoeffOn_circleMap_of_diffContOnCl_nat hr0 hdc m]
    simp only [c, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le, mul_pow,
      ← pow_mul, mul_comm m 2, mul_comm (r ^ (2 * m))]
  have hL2_le : (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, ‖γ θ‖ ^ 2 ≤ R / (1 - R) := by
    rw [← hr2, ← hparseval_nat.tsum_eq]
    exact hparseval_nat.summable.tsum_le_of_sum_range_le hfin_le
  have hint_eq : (∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖) =
      ∫ θ in 0..2 * Real.pi, ‖γ θ‖ ^ 2 := by
    have hper : Function.Periodic (fun θ : ℝ ↦ ‖f (circleMap 0 R θ)‖) (2 * Real.pi) := fun θ ↦ by
      dsimp only; rw [periodic_circleMap 0 R θ]
    have hcont_f : Continuous (fun θ : ℝ ↦ ‖f (circleMap 0 R θ)‖) :=
      continuous_norm.comp ((hf.differentiableOn.continuousOn).comp_continuous
        (continuous_circleMap 0 R) fun θ ↦ by
          rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hR0]; exact hR1)
    have hdouble : (∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 R (2 * θ))‖) =
        ∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖ := by
      have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * Real.pi)
        (c := (2 : ℝ)) (f := fun θ : ℝ ↦ ‖f (circleMap 0 R θ)‖) two_ne_zero
      rw [mul_zero, smul_eq_mul, show 2 * (2 * Real.pi) = 2 * Real.pi + 2 * Real.pi by ring,
        ← intervalIntegral.integral_add_adjacent_intervals
          (hcont_f.intervalIntegrable 0 (2 * Real.pi))
          (hcont_f.intervalIntegrable (2 * Real.pi) (2 * Real.pi + 2 * Real.pi)),
        hper.intervalIntegral_add_eq (2 * Real.pi) 0, zero_add] at hcomp
      linarith
    rw [← hdouble]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hsq_map : circleMap 0 r θ ^ 2 = circleMap 0 R (2 * θ) := by
      simp only [circleMap, zero_add, mul_pow, ← exp_natCast_mul, ← ofReal_pow, hr2]
      congr 2; push_cast; ring
    dsimp [γ]; rw [← norm_pow, hsq (circleMap 0 r θ) (hmem θ), hsq_map]
  rw [hint_eq]; exact hL2_le

/-- **Littlewood's Coefficient Theorem:** for every $f \in \mathcal{S}$ and every $k \ge 1$,
$|f^{(k)}(0) / k!| \le e \cdot k$. -/
theorem norm_iteratedDeriv_zero_div_factorial_le_exp_one_mul {f : ℂ → ℂ} (hf : IsSchlicht f)
    {k : ℕ} (hk : 1 ≤ k) :
    ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ Real.exp 1 * k := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp only [iteratedDeriv_one, hf.deriv_zero, Nat.factorial_one, Nat.cast_one, div_one,
      norm_one, mul_one]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
  have hkm1_pos : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (by omega : 0 < k - 1)
  let R : ℝ := 1 - (k : ℝ)⁻¹
  have hR0 : 0 < R := by
    dsimp [R]; rw [sub_pos, inv_lt_one_iff₀]; right; exact_mod_cast hk2
  have hR1 : R < 1 := by dsimp [R]; linarith [inv_pos.mpr hk_pos]
  have hdc := diffContOnCl_ball_of_differentiableOn hf.differentiableOn hR0 hR1
  have hfc := fourierCoeffOn_circleMap_of_diffContOnCl_nat hR0 hdc k
  have hnorm_fc : R ^ k * ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤
      (2 * Real.pi)⁻¹ * ∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖ := by
    have h1 : ‖AddCircle.fourierCoeffOn Real.two_pi_pos (fun θ ↦ f (circleMap 0 R θ)) (k : ℤ)‖ =
        R ^ k * ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ := by
      rw [hfc, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR0.le]
    rw [← h1, AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le)]
    gcongr
    calc ‖∫ θ in 0..2 * Real.pi,
            AddCircle.fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • f (circleMap 0 R θ)‖
        ≤ ∫ θ in 0..2 * Real.pi,
            ‖AddCircle.fourier (-(k : ℤ)) (θ : AddCircle (2 * Real.pi)) • f (circleMap 0 R θ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
      _ = ∫ θ in 0..2 * Real.pi, ‖f (circleMap 0 R θ)‖ := by
          refine intervalIntegral.integral_congr fun θ _ ↦ ?_; simp [AddCircle.fourier_apply]
  have hbound : R ^ k * ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ R / (1 - R) :=
    hnorm_fc.trans (mean_norm_circleMap_le_of_isSchlicht hf hR0 hR1)
  rw [show R ^ k = R * R ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk], mul_assoc] at hbound
  have hbound' : R ^ (k - 1) * ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ k := by
    have h1 : R ^ (k - 1) * ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ (1 - R)⁻¹ :=
      le_of_mul_le_mul_left (by rwa [← div_eq_mul_inv]) hR0
    rwa [show 1 - R = (k : ℝ)⁻¹ by dsimp [R]; ring, inv_inv] at h1
  have hR_inv : R⁻¹ = 1 + ((k - 1 : ℕ) : ℝ)⁻¹ := by
    have hk_cast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hk
    dsimp [R]; rw [hk_cast]
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := by linarith [show (2 : ℝ) ≤ k by exact_mod_cast hk2]
    field_simp [hk_pos.ne', hk1_ne]; ring
  have hpow_le : (R⁻¹) ^ (k - 1) ≤ Real.exp 1 := by
    calc (R⁻¹) ^ (k - 1)
        = (1 + ((k - 1 : ℕ) : ℝ)⁻¹) ^ (k - 1) := by rw [hR_inv]
      _ ≤ (Real.exp (((k - 1 : ℕ) : ℝ)⁻¹)) ^ (k - 1) := by
          gcongr; linarith [Real.add_one_le_exp (((k - 1 : ℕ) : ℝ)⁻¹)]
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * ((k - 1 : ℕ) : ℝ)⁻¹) := by rw [← Real.exp_natCast_mul]
      _ = Real.exp 1 := by rw [mul_inv_cancel₀ hkm1_pos.ne']
  have hstep : ‖iteratedDeriv k f 0 / (k.factorial : ℂ)‖ ≤ (R⁻¹) ^ (k - 1) * k := by
    have hmul := mul_le_mul_of_nonneg_left hbound' (pow_nonneg (inv_nonneg.mpr hR0.le) (k - 1))
    rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow, one_mul] at hmul
  exact hstep.trans (mul_le_mul_of_nonneg_right hpow_le hk_pos.le)

/-! ### Polynomial Koebe radius lower bounds -/

private lemma one_le_natDegree_of_isSchlicht {p : Polynomial ℂ}
    (hp : IsSchlicht (fun z ↦ p.eval z)) : 1 ≤ p.natDegree := by
  have hc1 : p.coeff 1 = 1 := by
    have h := Polynomial.iteratedDeriv_div_factorial_eq_coeff_of_eventuallyEq (p := p)
      EventuallyEq.rfl 1
    rw [iteratedDeriv_one, hp.deriv_zero] at h
    simpa using h.symm
  exact Polynomial.le_natDegree_of_ne_zero (by rw [hc1]; exact one_ne_zero)

private lemma sum_Icc_cast_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (k : ℝ) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_Icc_succ_top (Nat.succ_pos n), ih]; push_cast; ring

/-- Sup-norm bound on `Metric.ball (0 : ℂ) 1` for a polynomial vanishing at `0` from coefficient
bounds on `1 ≤ k ≤ p.natDegree`. -/
theorem norm_polynomial_eval_le_sum_of_coeff_le {p : Polynomial ℂ} {B : ℕ → ℝ}
    (hp0 : p.coeff 0 = 0) (hB : ∀ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ ≤ B k)
    {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    ‖p.eval z‖ ≤ ∑ k ∈ Finset.Icc 1 p.natDegree, B k := by
  have hsum_eq : p.eval z = ∑ k ∈ Finset.Icc 1 p.natDegree, p.coeff k * z ^ k := by
    rw [Polynomial.eval_eq_sum_range, Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), hp0, zero_mul,
      zero_add]
    rfl
  rw [hsum_eq]
  calc ‖∑ k ∈ Finset.Icc 1 p.natDegree, p.coeff k * z ^ k‖
      ≤ ∑ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k * z ^ k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Icc 1 p.natDegree, B k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        rw [norm_mul, norm_pow]
        have hz1 : ‖z‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg z) (mem_ball_zero_iff.mp hz).le
        exact (mul_le_of_le_one_right (norm_nonneg _) hz1).trans (hB k hk)

/-- Unconditional sup-norm bound on `Metric.ball (0 : ℂ) 1` for a normalized univalent polynomial
via Littlewood's coefficient theorem. -/
theorem norm_polynomial_eval_le_exp_one_mul_tri {p : Polynomial ℂ}
    (hp : IsSchlicht (fun z ↦ p.eval z)) {z : ℂ} (hz : z ∈ Metric.ball 0 1) :
    ‖p.eval z‖ ≤ Real.exp 1 * ((p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1) / 2) := by
  have hp0 : p.coeff 0 = 0 := p.coeff_zero_eq_eval_zero.trans hp.map_zero
  have hB : ∀ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ ≤ Real.exp 1 * (k : ℝ) := fun k hk ↦ by
    rw [← Polynomial.iteratedDeriv_div_factorial_eq_coeff_of_eventuallyEq (p := p)
      EventuallyEq.rfl k]
    exact norm_iteratedDeriv_zero_div_factorial_le_exp_one_mul hp (Finset.mem_Icc.mp hk).1
  calc ‖p.eval z‖
      ≤ ∑ k ∈ Finset.Icc 1 p.natDegree, Real.exp 1 * (k : ℝ) :=
        norm_polynomial_eval_le_sum_of_coeff_le hp0 hB hz
    _ = Real.exp 1 * ∑ k ∈ Finset.Icc 1 p.natDegree, (k : ℝ) := by rw [← Finset.mul_sum]
    _ = Real.exp 1 * ((p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1) / 2) := by rw [sum_Icc_cast_eq]

/-- Unconditional Koebe radius lower bound for a normalized univalent polynomial of degree `n`:
$(1 + (e n (n + 1))^{-1}) / 4 \le \mathrm{koebeRadius}(p(B(0, 1)))$. -/
theorem one_add_inv_exp_one_mul_add_one_div_four_le_koebeRadius_polynomial {p : Polynomial ℂ}
    (hp : IsSchlicht (fun z ↦ p.eval z)) :
    (1 + (Real.exp 1 * (p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1))⁻¹) / 4 ≤
      koebeRadius ((fun z ↦ p.eval z) '' Metric.ball 0 1) := by
  have h := one_add_inv_two_mul_div_four_le_koebeRadius hp
    fun z hz ↦ norm_polynomial_eval_le_exp_one_mul_tri hp hz
  convert h using 2; ring

/-- Simplified quadratic-degree Koebe radius lower bound for a normalized univalent polynomial of
degree `n`: $(1 + (2 e n^2)^{-1}) / 4 \le \mathrm{koebeRadius}(p(B(0, 1)))$. -/
theorem one_add_inv_two_mul_exp_one_mul_sq_div_four_le_koebeRadius_polynomial {p : Polynomial ℂ}
    (hp : IsSchlicht (fun z ↦ p.eval z)) :
    (1 + (2 * Real.exp 1 * (p.natDegree : ℝ) ^ 2)⁻¹) / 4 ≤
      koebeRadius ((fun z ↦ p.eval z) '' Metric.ball 0 1) := by
  have hn1 : (1 : ℝ) ≤ (p.natDegree : ℝ) := by exact_mod_cast one_le_natDegree_of_isSchlicht hp
  have hden_le : Real.exp 1 * (p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1) ≤
      2 * Real.exp 1 * (p.natDegree : ℝ) ^ 2 := by
    have hq : (p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1) ≤ 2 * (p.natDegree : ℝ) ^ 2 := by
      nlinarith
    linarith [mul_le_mul_of_nonneg_left hq (Real.exp_pos 1).le]
  have hinv_le : (2 * Real.exp 1 * (p.natDegree : ℝ) ^ 2)⁻¹ ≤
      (Real.exp 1 * (p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1))⁻¹ :=
    inv_anti₀ (by positivity) hden_le
  exact (by linarith : (1 + (2 * Real.exp 1 * (p.natDegree : ℝ) ^ 2)⁻¹) / 4 ≤
    (1 + (Real.exp 1 * (p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1))⁻¹) / 4).trans
    (one_add_inv_exp_one_mul_add_one_div_four_le_koebeRadius_polynomial hp)

/-- Conditional de Branges Koebe radius lower bound for a normalized univalent polynomial
satisfying $|a_k| \le k$ for all $1 \le k \le n$:
$(1 + (n (n + 1))^{-1}) / 4 \le \mathrm{koebeRadius}(p(B(0, 1)))$. -/
theorem one_add_inv_mul_add_one_div_four_le_koebeRadius_polynomial_of_coeff_le {p : Polynomial ℂ}
    (hp : IsSchlicht (fun z ↦ p.eval z))
    (hcoeff : ∀ k ∈ Finset.Icc 1 p.natDegree, ‖p.coeff k‖ ≤ (k : ℝ)) :
    (1 + ((p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1))⁻¹) / 4 ≤
      koebeRadius ((fun z ↦ p.eval z) '' Metric.ball 0 1) := by
  have hp0 : p.coeff 0 = 0 := p.coeff_zero_eq_eval_zero.trans hp.map_zero
  have hb : ∀ z ∈ Metric.ball 0 1, ‖p.eval z‖ ≤ (p.natDegree : ℝ) * ((p.natDegree : ℝ) + 1) / 2 :=
    fun z hz ↦ (norm_polynomial_eval_le_sum_of_coeff_le hp0 hcoeff hz).trans_eq (sum_Icc_cast_eq _)
  have h := one_add_inv_two_mul_div_four_le_koebeRadius hp hb
  convert h using 2; ring

/-! ### Exact quadratic univalence and Koebe radius characterization -/

/-- Exact univalence criterion for normalized quadratic polynomials:
`z ↦ z + a * z ^ 2` belongs to $\mathcal{S}$ if and only if $|a| \le 1 / 2$. -/
theorem isSchlicht_add_mul_sq_iff (a : ℂ) :
    IsSchlicht (fun z : ℂ ↦ z + a * z ^ 2) ↔ ‖a‖ ≤ 1 / 2 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ z + a * z ^ 2) (Metric.ball 0 1) :=
    (differentiable_id.add ((differentiable_id.pow 2).const_mul a)).differentiableOn
  have hderiv : deriv (fun z : ℂ ↦ z + a * z ^ 2) 0 = 1 := by
    have hd : HasDerivAt (fun z : ℂ ↦ z + a * z ^ 2) (1 + a * (2 * 0 ^ 1)) 0 :=
      (hasDerivAt_id (0 : ℂ)).add ((hasDerivAt_pow 2 (0 : ℂ)).const_mul a)
    simpa using hd.deriv
  constructor
  · intro hf
    by_contra hgt; push Not at hgt
    have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
    let z₀ : ℂ := -(2 * a)⁻¹
    have hz₀_norm : ‖z₀‖ < 1 := by
      dsimp [z₀]; rw [norm_neg, norm_inv, norm_mul, Complex.norm_ofNat, inv_lt_one_iff₀]
      right; linarith
    let δ : ℝ := (1 - ‖z₀‖) / 2
    have hδ_pos : 0 < δ := by dsimp [δ]; linarith
    let z₁ : ℂ := z₀ + (δ : ℂ)
    let z₂ : ℂ := z₀ - (δ : ℂ)
    have hz₁_mem : z₁ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have htri := norm_add_le z₀ (δ : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at htri; dsimp [z₁, δ] at *; linarith
    have hz₂_mem : z₂ ∈ Metric.ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff]
      have htri := norm_sub_le z₀ (δ : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg hδ_pos.le] at htri; dsimp [z₂, δ] at *; linarith
    have hfeq : z₁ + a * z₁ ^ 2 = z₂ + a * z₂ ^ 2 := by dsimp [z₁, z₂, z₀]; field_simp [ha0]; ring
    have hsub : z₁ - z₂ = 2 * (δ : ℂ) := by dsimp [z₁, z₂]; ring
    rw [sub_eq_zero.mpr (hf.injOn hz₁_mem hz₂_mem hfeq)] at hsub
    exact hδ_pos.ne' (Complex.ofReal_eq_zero.mp (by linear_combination -hsub / 2))
  · intro ha
    refine isSchlicht_iff.mpr ⟨hdiff, ?_, by simp, hderiv⟩
    intro z₁ hz₁ z₂ hz₂ heq
    rcases mul_eq_zero.mp (show (z₁ - z₂) * (1 + a * (z₁ + z₂)) = 0 by linear_combination heq) with
      hsub | hsum
    · exact sub_eq_zero.mp hsub
    · exfalso
      have hsum_lt : ‖z₁ + z₂‖ < 2 := (norm_add_le z₁ z₂).trans_lt
        (by linarith [mem_ball_zero_iff.mp hz₁, mem_ball_zero_iff.mp hz₂])
      have hprod_lt : ‖a * (z₁ + z₂)‖ < 1 := by
        rw [norm_mul]; nlinarith [norm_nonneg (z₁ + z₂)]
      have h1 : ‖a * (z₁ + z₂)‖ = 1 := by
        rw [show a * (z₁ + z₂) = -1 by linear_combination hsum, norm_neg, norm_one]
      linarith

/-- Exact Koebe in-radius of the image of `Metric.ball (0 : ℂ) 1` under the normalized univalent
quadratic polynomial `z ↦ z + a * z ^ 2` with $|a| \le 1 / 2$. -/
theorem koebeRadius_image_add_mul_sq {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) :
    koebeRadius ((fun z : ℂ ↦ z + a * z ^ 2) '' Metric.ball 0 1) = 1 - ‖a‖ := by
  let f : ℂ → ℂ := fun z ↦ z + a * z ^ 2
  have hf : IsSchlicht f := (isSchlicht_add_mul_sq_iff a).mpr ha
  have hfc : ContinuousOn f (Metric.closedBall 0 1) :=
    (continuous_id.add ((continuous_pow 2).const_mul a)).continuousOn
  rw [koebeRadius_image_ball_eq_infDist_sphere hfc hf.differentiableOn hf.injOn hf.map_zero]
  have hS_ne : (f '' Metric.sphere (0 : ℂ) 1).Nonempty := ⟨f 1, 1, by simp, rfl⟩
  refine le_antisymm ?_ ?_
  · by_cases ha0 : a = 0
    · subst ha0
      have hmem : f 1 ∈ f '' Metric.sphere (0 : ℂ) 1 := ⟨1, by simp, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (by simp [f])
    · let z₀ : ℂ := -((‖a‖ : ℂ) / a)
      have hz₀ : z₀ ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]; dsimp [z₀]
        rw [norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg a),
          div_self (norm_ne_zero_iff.mpr ha0)]
      have hfz₀ : f z₀ = z₀ * (((1 - ‖a‖ : ℝ) : ℂ)) := by
        dsimp [f, z₀]; push_cast; field_simp [ha0]; ring
      have hmem : f z₀ ∈ f '' Metric.sphere (0 : ℂ) 1 := ⟨z₀, hz₀, rfl⟩
      exact (Metric.infDist_le_dist_of_mem hmem).trans_eq (by
        rw [dist_zero_left, hfz₀, norm_mul, mem_sphere_zero_iff_norm.mp hz₀, one_mul,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)])
  · rw [Metric.le_infDist hS_ne]
    rintro _ ⟨z, hz, rfl⟩
    have htri := norm_sub_norm_le z (-(a * z ^ 2))
    rw [dist_zero_left]
    rw [sub_neg_eq_add, norm_neg, norm_mul, norm_pow, mem_sphere_zero_iff_norm.mp hz, one_pow,
      mul_one] at htri
    exact htri

/-- Sharp lower bound $1 / 2$ for the Koebe in-radius of every normalized univalent quadratic
polynomial `z ↦ z + a * z ^ 2`. -/
theorem half_le_koebeRadius_image_add_mul_sq {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) :
    (1 / 2 : ℝ) ≤ koebeRadius ((fun z : ℂ ↦ z + a * z ^ 2) '' Metric.ball 0 1) := by
  rw [koebeRadius_image_add_mul_sq ha]; linarith

end Complex

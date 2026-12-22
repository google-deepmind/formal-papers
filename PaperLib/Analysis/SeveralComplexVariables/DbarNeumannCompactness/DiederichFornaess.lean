module

public import PaperLib.Analysis.SeveralComplexVariablesDbar.PseudoconvexDomain
public import PaperLib.Geometry.Euclidean.SmoothBoundary

import PaperLib.Analysis.SeveralComplexVariablesDbar.LeviExhaustion
import PaperLib.Analysis.SeveralComplexVariablesDbar.SmoothExhaustion
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.HausdorffDistance
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Complex.LeviForm.Basic
import TauCeti.Analysis.Complex.LeviForm.Laplacian
import TauCeti.Analysis.Complex.LeviForm.MaximumPrinciple
import TauCeti.Analysis.Complex.LeviForm.MeanValue
import TauCeti.Analysis.Complex.LeviForm.RealTrace
import TauCeti.Analysis.Complex.QuadraticLeviForm

/-!
# Diederich–Fornaess Bounded Smooth Plurisubharmonic Exhaustion

This module proves the existence of a bounded $C^2$-smooth plurisubharmonic exhaustion function on
every bounded pseudoconvex open set $\Omega \subseteq \mathbb{C}^n$ with $C^\infty$-smooth boundary
(Diederich–Fornaess 1977, *Invent. Math.* 39, pp. 129–141).

## Main declarations

* `PaperLib.Complex.exists_global_defining_fun_of_hasSmoothBoundary`: glues local $C^\infty$
  defining functions around the compact boundary $\partial\Omega$ into a global $C^\infty$ function
  $\rho$ with nonvanishing gradient and $\Omega \cap V = \{\rho < 0\}$ on an open neighborhood $V$
  of $\partial\Omega$.
* `PaperLib.Complex.exists_bounded_c2_psh_exhaustion_of_hasSmoothBoundary`: constructs a $C^2$
  plurisubharmonic function $\tilde{r} : \mathbb{C}^n \to \mathbb{R}$ on $\Omega$ satisfying
  $-1 \le \tilde{r} < 0$ on $\Omega$, $\mathrm{Re}\,\mathcal{L}_{\tilde{r}} \ge 0$ on
  $\Omega$, and compact sublevel sets $\{z \in \Omega \mid \tilde{r}(z) \le -c\}$ for every
  $c > 0$.

## References

* Gian Maria Dall'Ara, Samuele Mongodi, John N. Treuer, *The Levi $q$-core and Property
  ($P_q$)*, arXiv:2505.17693 (2025) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter InnerProductSpace Metric Set TauCeti TopologicalSpace
open scoped ContDiff Gradient RealInnerProductSpace Topology

namespace PaperLib.Complex

section GlobalDefiningFun

private lemma contDiff_mul_of_tsupport_subset {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {b ρ : E → ℝ} (hb : ContDiff ℝ ∞ b)
    (hρ : ContDiffOn ℝ ∞ ρ U) (hts : tsupport b ⊆ U) :
    ContDiff ℝ ∞ (fun x ↦ b x * ρ x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ tsupport b
  · exact hb.contDiffAt.mul (hρ.contDiffAt (hU.mem_nhds (hts hx)))
  · have hev : b =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.1 hx
    have hmul : (fun y ↦ b y * ρ y) =ᶠ[𝓝 x] 0 := hev.mono fun y hy ↦ by simp [hy]
    exact contDiffAt_const.congr_of_eventuallyEq hmul

private lemma fderiv_mul_eq_smul_of_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {b ρ : E → ℝ} (hb : ContDiff ℝ ∞ b) (hρ : ContDiffOn ℝ ∞ ρ U)
    {p : E} (hpU : p ∈ U) (hp0 : ρ p = 0) :
    fderiv ℝ (fun x ↦ b x * ρ x) p = b p • fderiv ℝ ρ p := by
  have hbp : HasFDerivAt b (fderiv ℝ b p) p := (hb.differentiable (by simp) p).hasFDerivAt
  have hρp : HasFDerivAt ρ (fderiv ℝ ρ p) p :=
    ((hρ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hpU)).hasFDerivAt
  have hmul := hbp.mul hρp
  rw [hp0, zero_smul, add_zero] at hmul
  exact hmul.fderiv

private lemma fderiv_mul_eq_zero_of_notMem_tsupport {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {b ρ : E → ℝ} {p : E} (hp : p ∉ tsupport b) :
    fderiv ℝ (fun x ↦ b x * ρ x) p = 0 := by
  have hev : (fun x ↦ b x * ρ x) =ᶠ[𝓝 p] 0 :=
    (notMem_tsupport_iff_eventuallyEq.1 hp).mono fun y hy ↦ by simp [hy]
  rw [hev.fderiv_eq]; simp

/-- On a bounded open set `Ω` with `C^∞`-smooth boundary in a finite-dimensional real inner product
space, there exists a global `C^∞` function `ρ` and an open neighborhood `V` of `frontier Ω` such
that `∇ ρ ≠ 0` on `V`, `Ω ∩ V = {x ∈ V | ρ x < 0}`, and `frontier Ω ∩ V = {x ∈ V | ρ x = 0}`. -/
theorem exists_global_defining_fun_of_hasSmoothBoundary {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Set E} (hbdd : Bornology.IsBounded Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    ∃ (V : Set E) (ρ : E → ℝ),
      IsOpen V ∧ frontier Ω ⊆ V ∧ ContDiff ℝ ∞ ρ ∧
      (∀ x ∈ V, ∇ ρ x ≠ 0) ∧
      (∀ x ∈ V, x ∈ Ω ↔ ρ x < 0) ∧
      (∀ x ∈ V, x ∈ frontier Ω ↔ ρ x = 0) := by
  classical
  have hopen : IsOpen Ω := hsm.1
  have hK : IsCompact (frontier Ω) := EuclideanGeometry.isCompact_frontier_of_isBounded hbdd
  have hloc : ∀ p ∈ frontier Ω, ∃ (U : Set E) (ρ : E → ℝ) (r : ℝ),
      0 < r ∧ Metric.closedBall p r ⊆ U ∧
      EuclideanGeometry.IsLocalDefiningFun ∞ Ω U ρ p ∧
      ∀ x ∈ Metric.closedBall p r, ∇ ρ x ≠ 0 := by
    intro p hp
    obtain ⟨_, U, ρ, hρ⟩ := hsm.2 p hp
    have hgrad_cont : ContinuousAt (∇ ρ) p := by
      have hcd : ContDiffAt ℝ ∞ ρ p := hρ.2.2.1.contDiffAt (hρ.1.mem_nhds hρ.2.1)
      have hfd : ContinuousAt (fderiv ℝ ρ) p :=
        (hcd.fderiv_right (m := (1 : ℕ)) (by simp)).continuousAt
      have heq : ∇ ρ = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ρ x) := by
        ext x; rfl
      rw [heq]
      exact (InnerProductSpace.toDual ℝ E).symm.continuous.continuousAt.comp hfd
    have hnhd : {x | x ∈ U ∧ ∇ ρ x ≠ 0} ∈ 𝓝 p :=
      Filter.inter_mem (hρ.1.mem_nhds hρ.2.1)
        (hgrad_cont.eventually (isOpen_ne.mem_nhds hρ.2.2.2.1))
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hnhd
    refine ⟨U, ρ, r / 2, half_pos hr, ?_, hρ, ?_⟩
    · exact fun x hx ↦ (hball (Metric.closedBall_subset_ball (half_lt_self hr) hx)).1
    · exact fun x hx ↦ (hball (Metric.closedBall_subset_ball (half_lt_self hr) hx)).2
  choose U ρ_loc r hr_pos hr_sub hρ_def hr_grad using hloc
  let ballHalf (p : frontier Ω) : Set E := Metric.ball p.val (r p.val p.property / 2)
  have hcov : frontier Ω ⊆ ⋃ p : frontier Ω, ballHalf p := fun p hp ↦
    mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (half_pos (hr_pos p hp))⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover ballHalf (fun _ ↦ isOpen_ball) hcov
  let bump (p : frontier Ω) : ContDiffBump p.val :=
    ⟨r p.val p.property / 2, r p.val p.property, half_pos (hr_pos p.val p.property), half_lt_self
        (hr_pos p.val p.property)⟩
  have hts_sub (p : frontier Ω) :
      tsupport (bump p : E → ℝ) ⊆ Metric.closedBall p.val (r p.val p.property) := by
    refine closure_minimal (fun x hx ↦ ?_) Metric.isClosed_closedBall
    rw [(bump p).support_eq] at hx
    exact Metric.ball_subset_closedBall hx
  let term (p : frontier Ω) (x : E) : ℝ := bump p x * ρ_loc p.val p.property x
  let ρ : E → ℝ := fun x ↦ ∑ p ∈ s, term p x
  have hterm_cd (p : frontier Ω) : ContDiff ℝ ∞ (term p) :=
    contDiff_mul_of_tsupport_subset (hρ_def p.val p.property).1 (bump p).contDiff
      (hρ_def p.val p.property).2.2.1 ((hts_sub p).trans (hr_sub p.val p.property))
  have hρ_cd : ContDiff ℝ ∞ ρ := ContDiff.sum fun p _ ↦ hterm_cd p
  let V₀ : Set E := ⋃ p ∈ s, ballHalf p
  have hV₀_open : IsOpen V₀ := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hiff_V₀ : ∀ x ∈ V₀, x ∈ Ω ↔ ρ x < 0 := by
    intro x hxV₀
    obtain ⟨p₀, hp₀s, hxp₀⟩ := mem_iUnion₂.1 hxV₀
    have hb_one : bump p₀ x = 1 :=
      (bump p₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hxp₀)
    have hxp₀U : x ∈ U p₀.val p₀.property :=
      hr_sub p₀.val p₀.property (Metric.ball_subset_closedBall (Metric.ball_subset_ball
        (half_lt_self (hr_pos p₀.val p₀.property)).le hxp₀))
    constructor
    · intro hxΩ
      rw [← neg_pos]
      change 0 < -(∑ p ∈ s, term p x)
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, hp₀s, ?_⟩
      · rw [neg_nonneg]
        by_cases hmem : x ∈ tsupport (bump p : E → ℝ)
        · have hxU : x ∈ U p.val p.property := hr_sub p.val p.property (hts_sub p hmem)
          have hneg : ρ_loc p.val p.property x < 0 :=
              ((hρ_def p.val p.property).2.2.2.2 x hxU).1 hxΩ
          exact mul_nonpos_of_nonneg_of_nonpos (bump p).nonneg hneg.le
        · simp [term, image_eq_zero_of_notMem_tsupport hmem]
      · dsimp only [term]
        rw [hb_one, one_mul, neg_pos]
        exact ((hρ_def p₀.val p₀.property).2.2.2.2 x hxp₀U).1 hxΩ
    · intro hρneg
      by_contra hxΩ
      have hge : 0 ≤ ρ x := Finset.sum_nonneg fun p _ ↦ by
        by_cases hmem : x ∈ tsupport (bump p : E → ℝ)
        · have hxU : x ∈ U p.val p.property := hr_sub p.val p.property (hts_sub p hmem)
          have hnn : 0 ≤ ρ_loc p.val p.property x :=
              not_lt.1 (mt ((hρ_def p.val p.property).2.2.2.2 x hxU).2 hxΩ)
          exact mul_nonneg (bump p).nonneg hnn
        · simp [term, image_eq_zero_of_notMem_tsupport hmem]
      linarith
  have hgrad_ne_fr : ∀ x ∈ frontier Ω, ∇ ρ x ≠ 0 := by
    intro x hxfr
    obtain ⟨p₀, hp₀s, hxp₀⟩ := mem_iUnion₂.1 (hs hxfr)
    have hfd_sum : fderiv ℝ ρ x = ∑ p ∈ s, fderiv ℝ (term p) x :=
      fderiv_fun_sum fun p _ ↦ (hterm_cd p).differentiable (by simp) x
    have hgrad_sum : ∇ ρ x = ∑ p ∈ s, ∇ (term p) x := by
      change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ρ x) = _
      rw [hfd_sum, map_sum]; rfl
    have hgrad_term (p : frontier Ω) :
        ∇ (term p) x =
          if x ∈ tsupport (bump p : E → ℝ) then
            (bump p x * ‖∇ (ρ_loc p.val p.property) x‖) • EuclideanGeometry.boundaryOuterNormal Ω x
          else 0 := by
      split_ifs with hmem
      · have hxU : x ∈ U p.val p.property := hr_sub p.val p.property (hts_sub p hmem)
        have hloc_x : EuclideanGeometry.IsLocalDefiningFun 1 Ω (U p.val p.property)
            (ρ_loc p.val p.property) x :=
          ⟨(hρ_def p.val p.property).1, hxU, (hρ_def p.val p.property).2.2.1.of_le (by simp),
            hr_grad p.val p.property x (hts_sub p hmem), (hρ_def p.val p.property).2.2.2.2⟩
        have hp0 : ρ_loc p.val p.property x = 0 := hloc_x.eq_zero_at le_rfl hopen hxfr
        have hfd := fderiv_mul_eq_smul_of_zero (hρ_def p.val p.property).1 (bump p).contDiff
          (hρ_def p.val p.property).2.2.1 hxU hp0
        change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (term p) x) = _
        rw [hfd, map_smul]
        have hnu := EuclideanGeometry.boundaryOuterNormal_eq_of_isLocalDefiningFun hopen hxfr hloc_x
        have hgn : ‖∇ (ρ_loc p.val p.property) x‖ ≠ 0 :=
          norm_ne_zero_iff.2 (hr_grad p.val p.property x (hts_sub p hmem))
        change bump p x • ∇ (ρ_loc p.val p.property) x = _
        rw [hnu, smul_smul, mul_assoc, mul_inv_cancel₀ hgn, mul_one]
      · change (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (term p) x) = 0
        rw [fderiv_mul_eq_zero_of_notMem_tsupport hmem, map_zero]
    rw [hgrad_sum]
    have hcoeff : ∑ p ∈ s, ∇ (term p) x =
        (∑ p ∈ s, if x ∈ tsupport (bump p : E → ℝ) then
            bump p x * ‖∇ (ρ_loc p.val p.property) x‖ else 0) •
          EuclideanGeometry.boundaryOuterNormal Ω x := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hgrad_term p]
      split_ifs <;> simp
    rw [hcoeff]
    have hsum_pos : 0 < ∑ p ∈ s, if x ∈ tsupport (bump p : E → ℝ) then
        bump p x * ‖∇ (ρ_loc p.val p.property) x‖ else 0 := by
      refine Finset.sum_pos' (fun p _ ↦ ?_) ⟨p₀, hp₀s, ?_⟩
      · split_ifs
        · exact mul_nonneg (bump p).nonneg (norm_nonneg _)
        · exact le_rfl
      · have hxp₀_ts : x ∈ tsupport (bump p₀ : E → ℝ) := by
          refine subset_closure ?_
          rw [(bump p₀).support_eq]
          exact Metric.ball_subset_ball (half_lt_self (hr_pos p₀.val p₀.property)).le hxp₀
        simp only [hxp₀_ts, ↓reduceIte]
        rw [(bump p₀).one_of_mem_closedBall (Metric.ball_subset_closedBall hxp₀), one_mul]
        exact norm_pos_iff.2 (hr_grad p₀.val p₀.property x (hts_sub p₀ hxp₀_ts))
    have hnu_ne : EuclideanGeometry.boundaryOuterNormal Ω x ≠ 0 := by
      have hnu1 := EuclideanGeometry.norm_boundaryOuterNormal hopen ((hsm.2 x hxfr).of_le (by simp))
      intro h0; rw [h0, norm_zero] at hnu1; norm_num at hnu1
    exact smul_ne_zero hsum_pos.ne' hnu_ne
  let V : Set E := {x ∈ V₀ | ∇ ρ x ≠ 0}
  have hgrad_cont : Continuous (∇ ρ) := by
    have heq : ∇ ρ = fun x ↦ (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ ρ x) := by ext x; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ E).symm.continuous.comp
      (hρ_cd.continuous_fderiv (by simp))
  have hV_open : IsOpen V := hV₀_open.inter (isOpen_ne.preimage hgrad_cont)
  refine ⟨V, ρ, hV_open, fun x hx ↦ ⟨hs hx, hgrad_ne_fr x hx⟩, hρ_cd, fun _ hx ↦ hx.2,
    fun x hx ↦ hiff_V₀ x hx.1, ?_⟩
  intro x hxV
  have hloc_x : EuclideanGeometry.IsLocalDefiningFun ∞ Ω V ρ x :=
    ⟨hV_open, hxV, hρ_cd.contDiffOn, hxV.2, fun y hy ↦ hiff_V₀ y hy.1⟩
  constructor
  · intro hxfr
    exact hloc_x.eq_zero_at (by simp) hopen hxfr
  · intro hρ0
    refine ⟨Metric.mem_closure_iff.2 fun ε hε ↦ ?_, fun hxint ↦ ?_⟩
    · have hne : ∇ ρ x ≠ 0 := hxV.2
      have hneg_dir : ⟪∇ ρ x, -∇ ρ x⟫_ℝ < 0 := by
        rw [inner_neg_right, real_inner_self_eq_norm_sq]
        exact neg_lt_zero.2 (sq_pos_of_pos (norm_pos_iff.2 hne))
      have hcurve : HasDerivAt (fun t : ℝ ↦ ρ (x + t • (-∇ ρ x))) (⟪∇ ρ x, -∇ ρ x⟫_ℝ) 0 := by
        have hlin : HasDerivAt (fun t : ℝ ↦ x + t • (-∇ ρ x)) (-∇ ρ x) 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (-∇ ρ x)).const_add x
        have hρ0' : HasFDerivAt ρ (fderiv ℝ ρ x) (x + (0 : ℝ) • (-∇ ρ x)) := by
          simpa using (hρ_cd.differentiable (by simp) x).hasFDerivAt
        have hd := hρ0'.comp_hasDerivAt 0 hlin
        change HasDerivAt (fun t : ℝ ↦ ρ (x + t • (-∇ ρ x))) (fderiv ℝ ρ x (-∇ ρ x)) 0 at hd
        rwa [← inner_gradient_left] at hd
      have hev_neg : ∀ᶠ t : ℝ in 𝓝[>] 0, ρ (x + t • (-∇ ρ x)) < 0 := by
        filter_upwards [nhdsWithin_le_nhds (eventually_nhdsWithin_sign_eq_of_deriv_neg
          (by rwa [hcurve.deriv]) (by simp [hρ0])), self_mem_nhdsWithin] with t hs htpos
        rw [mem_Ioi] at htpos
        rwa [sign_eq_neg_one_iff.2 (by linarith : (0 : ℝ) - t < 0), sign_eq_neg_one_iff] at hs
      have hcont_ray : Continuous (fun t : ℝ ↦ x + t • (-∇ ρ x)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hev_V : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (-∇ ρ x) ∈ V :=
        nhdsWithin_le_nhds <| (hcont_ray.tendsto 0).eventually (by simpa using hV_open.mem_nhds hxV)
      have hev_ball : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (-∇ ρ x) ∈ Metric.ball x ε := by
        have hmem : Metric.ball x ε ∈ 𝓝 (x + (0 : ℝ) • (-∇ ρ x)) := by
          simpa using Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hε)
        exact nhdsWithin_le_nhds <| (hcont_ray.tendsto 0).eventually hmem
      obtain ⟨t, htneg, htV, htball⟩ := (hev_neg.and (hev_V.and hev_ball)).exists
      exact ⟨x + t • (-∇ ρ x), (hiff_V₀ _ htV.1).2 htneg,
        by rwa [Metric.mem_ball, dist_comm] at htball⟩
    · have hxΩ : x ∈ Ω := hopen.interior_eq ▸ hxint
      exact lt_irrefl 0 (hρ0 ▸ (hiff_V₀ x hxV.1).1 hxΩ)

end GlobalDefiningFun

section DiederichFornaessHelpers

private lemma exists_pos_infDist_subset_open {E : Type*} [NormedAddCommGroup E]
    {K V : Set E} (hK : IsCompact K) (hKne : K.Nonempty) (hV : IsOpen V) (hKV : K ⊆ V) :
    ∃ δ : ℝ, 0 < δ ∧ {x : E | Metric.infDist x K ≤ δ} ⊆ V := by
  by_cases hVc : Vᶜ.Nonempty
  · have hpos : ∀ p ∈ K, 0 < Metric.infDist p Vᶜ := fun p hp ↦
      (hV.isClosed_compl.notMem_iff_infDist_pos hVc).1 (fun h ↦ h (hKV hp))
    obtain ⟨p₀, hp₀, hmin⟩ := hK.exists_isMinOn hKne (Metric.continuous_infDist_pt Vᶜ).continuousOn
    refine ⟨Metric.infDist p₀ Vᶜ / 2, half_pos (hpos p₀ hp₀), fun x hx ↦ ?_⟩
    by_contra hxVc
    obtain ⟨p, hpK, hdp⟩ := hK.exists_infDist_eq_dist hKne x
    have h1 : Metric.infDist p₀ Vᶜ ≤ Metric.infDist p Vᶜ := hmin hpK
    have h2 : Metric.infDist p Vᶜ ≤ dist p x := Metric.infDist_le_dist_of_mem hxVc
    have h3 : dist p x ≤ Metric.infDist p₀ Vᶜ / 2 := by rwa [dist_comm, ← hdp]
    linarith [hpos p₀ hp₀]
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hVc
    exact ⟨1, zero_lt_one, by simp [hVc]⟩

private lemma isCompact_infDist_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {K : Set E} (hK : IsCompact K) (hKne : K.Nonempty) (δ : ℝ) :
    IsCompact {x : E | Metric.infDist x K ≤ δ} := by
  refine Metric.isCompact_of_isClosed_isBounded
    (isClosed_le (Metric.continuous_infDist_pt _) continuous_const) ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  refine (Metric.isBounded_closedBall (x := (0 : E)) (r := max R 0 + max δ 0 + 1)).subset ?_
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  obtain ⟨p, hp, hdp⟩ := hK.exists_infDist_eq_dist hKne x
  have hpx : ‖x - p‖ ≤ δ := by rw [← dist_eq_norm, ← hdp]; exact hx
  have hpR : ‖p‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hR hp
  calc ‖x‖ = ‖(x - p) + p‖ := by abel_nf
    _ ≤ ‖x - p‖ + ‖p‖ := norm_add_le _ _
    _ ≤ max R 0 + max δ 0 + 1 := by linarith [le_max_left R 0, le_max_left δ 0]

private lemma norm_extendRCLike_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : E →L[ℝ] ℝ) (v : E) :
    ‖StrongDual.extendRCLike (𝕜 := ℂ) L v‖ ≤ 2 * ‖L‖ * ‖v‖ := by
  rw [StrongDual.extendRCLike_apply]
  have hre : ‖(L v : ℂ)‖ ≤ ‖L‖ * ‖v‖ := by
    rw [Complex.norm_real]; exact L.le_opNorm v
  have him : ‖(Complex.I : ℂ) * (L (Complex.I • v) : ℂ)‖ ≤ ‖L‖ * ‖v‖ := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    simpa [norm_smul] using L.le_opNorm (Complex.I • v)
  calc ‖(L v : ℂ) - Complex.I * (L (Complex.I • v) : ℂ)‖
      ≤ ‖(L v : ℂ)‖ + ‖Complex.I * (L (Complex.I • v) : ℂ)‖ := norm_sub_le _ _
    _ ≤ ‖L‖ * ‖v‖ + ‖L‖ * ‖v‖ := add_le_add hre him
    _ = 2 * ‖L‖ * ‖v‖ := by ring

private lemma real_inner_eq_re_complex_inner {n : ℕ} (x v : EuclideanSpace ℂ (Fin n)) :
    ⟪x, v⟫_ℝ = (⟪x, v⟫_ℂ).re := by
  simp [PiLp.inner_apply, Complex.inner, Complex.re_sum]

private lemma extendRCLike_fderiv_norm_sq_bound {n : ℕ} (x v : EuclideanSpace ℂ (Fin n)) :
    ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) x)
      v‖ ≤ 2 * ‖x‖ * ‖v‖ := by
  have hfd : ∀ w, fderiv ℝ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) x w = 2 * ⟪x, w⟫_ℝ := by
    intro w
    have hg := TauCeti.hasGradientAt_norm_sq_sub (0 : EuclideanSpace ℂ (Fin n)) x
    have h1 : (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z - 0‖ ^ 2) =
        (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) := by ext z; simp
    rw [h1] at hg
    rw [← inner_gradient_left, hg.gradient, sub_zero, inner_smul_left, conj_trivial]
  have heq : StrongDual.extendRCLike (𝕜 := ℂ)
      (fderiv ℝ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) x) v = (2 : ℂ) * ⟪x, v⟫_ℂ := by
    apply Complex.ext
    · rw [StrongDual.extendRCLike_apply]
      change (↑(fderiv ℝ (fun z ↦ ‖z‖ ^ 2) x v) -
        Complex.I * ↑(fderiv ℝ (fun z ↦ ‖z‖ ^ 2) x (Complex.I • v))).re = _
      rw [hfd v, real_inner_eq_re_complex_inner]
      simp
    · rw [StrongDual.extendRCLike_apply]
      change (↑(fderiv ℝ (fun z ↦ ‖z‖ ^ 2) x v) -
        Complex.I * ↑(fderiv ℝ (fun z ↦ ‖z‖ ^ 2) x (Complex.I • v))).im = _
      rw [hfd (Complex.I • v), real_inner_eq_re_complex_inner, inner_smul_right]
      simp
  rw [heq, norm_mul, Complex.norm_ofNat]
  calc (2 : ℝ) * ‖⟪x, v⟫_ℂ‖ ≤ 2 * (‖x‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left (norm_inner_le_norm x v) zero_le_two
    _ = 2 * ‖x‖ * ‖v‖ := by ring

private lemma extendRCLike_fderiv_real_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f g : E → ℝ} {x : E} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (v : E) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z ↦ f z * g z) x) v =
      (f x : ℂ) * StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x) v +
        (g x : ℂ) * StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) v := by
  have hfd : fderiv ℝ (fun z ↦ f z * g z) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [hfd]
  apply Complex.ext
  · simp [StrongDual.extendRCLike_apply]
  · simp [StrongDual.extendRCLike_apply]; ring

private lemma extendRCLike_fderiv_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {φ : ℝ → ℝ} {f : E → ℝ} {x : E} (hφ : DifferentiableAt ℝ φ (f x))
    (hf : DifferentiableAt ℝ f x) (v : E) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (φ ∘ f) x) v =
      ((deriv φ (f x) : ℝ) : ℂ) * StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f x) v := by
  have hfd : fderiv ℝ (φ ∘ f) x = deriv φ (f x) • fderiv ℝ f x := by
    have hcomp := (hφ.hasDerivAt.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    ext w
    rw [hcomp]
    simp [ContinuousLinearMap.comp_apply, smul_eq_mul, mul_comm]
  rw [hfd]
  apply Complex.ext
  · simp [StrongDual.extendRCLike_apply]
  · simp [StrongDual.extendRCLike_apply]

private lemma re_leviForm_diederichFornaess_nonneg {n : ℕ}
    {ρ : EuclideanSpace ℂ (Fin n) → ℝ} {x v : EuclideanSpace ℂ (Fin n)}
    {C R L η : ℝ} (hρ_cd : ContDiffAt ℝ 2 ρ x) (hρ_neg : ρ x < 0)
    (hxR : ‖x‖ ≤ R) (hC : 0 ≤ C)
    (hL : L = C + 2 * C ^ 2 + 1)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 4) (hη_R : 2 * η * L ^ 2 * R ^ 2 ≤ 1 / 2)
    (hlevi_low : -(C * (-ρ x) * ‖v‖ ^ 2 +
        C * ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ x) v‖ * ‖v‖) ≤
      (TauCeti.leviForm ρ x v v).re) :
    0 ≤ (TauCeti.leviForm
      (fun z ↦ -((-ρ z) * Real.exp (-L * ‖z‖ ^ 2)) ^ η) x v v).re := by
  let s : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ -ρ z
  let u : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ -L * ‖z‖ ^ 2
  let e : EuclideanSpace ℂ (Fin n) → ℝ := Real.exp ∘ u
  let g : EuclideanSpace ℂ (Fin n) → ℝ := s * e
  let φ : ℝ → ℝ := fun t ↦ -(t ^ η)
  have hs_pos : 0 < s x := neg_pos.2 hρ_neg
  have he_pos : 0 < e x := Real.exp_pos _
  have hg_pos : 0 < g x := mul_pos hs_pos he_pos
  have hs_cd : ContDiffAt ℝ 2 s x := hρ_cd.neg
  have hu_cd : ContDiffAt ℝ 2 u x :=
    contDiffAt_const.mul ((contDiff_id.norm_sq ℝ).contDiffAt.of_le le_top)
  have he_cd : ContDiffAt ℝ 2 e x := (Real.contDiff_exp.contDiffAt.of_le le_top).comp x hu_cd
  have hg_cd : ContDiffAt ℝ 2 g x := hs_cd.mul he_cd
  have hφ_cd : ContDiffAt ℝ 2 φ (g x) :=
    ((ContDiffAt.rpow_const_of_ne contDiffAt_id hg_pos.ne').of_le le_top).neg
  have hφ_d1 : deriv φ (g x) = -(η * (g x) ^ (η - 1)) :=
    (Real.hasDerivAt_rpow_const (Or.inl hg_pos.ne')).neg.deriv
  have hφ_d2 : iteratedDeriv 2 φ (g x) = η * (1 - η) * (g x) ^ (η - 2) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv φ =ᶠ[𝓝 (g x)] fun t : ℝ ↦ -(η * t ^ (η - 1)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hg_pos] with t ht
      exact (Real.hasDerivAt_rpow_const (Or.inl ht.ne')).neg.deriv
    rw [hev.deriv_eq]
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ (η - 1)) ((η - 1) * (g x) ^ ((η - 1) - 1)) (g x) :=
      Real.hasDerivAt_rpow_const (Or.inl hg_pos.ne')
    have h2 : HasDerivAt (fun t : ℝ ↦ -(η * t ^ (η - 1)))
        (-(η * ((η - 1) * (g x) ^ ((η - 1) - 1)))) (g x) := (h1.const_mul η).neg
    rw [h2.deriv, show (η - 1) - 1 = η - 2 by ring]; ring
  have hcomp_eq : (fun z ↦ -((-ρ z) * Real.exp (-L * ‖z‖ ^ 2)) ^ η) = φ ∘ g := rfl
  rw [hcomp_eq, TauCeti.leviForm_scalar_comp_apply hφ_cd hg_cd v v]
  set A : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ s x) v
  set du : ℂ := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ u x) v
  set B : ℂ := (s x : ℂ) * du
  have hA_norm : ‖A‖ = ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ x) v‖ := by
    have hfd_s : fderiv ℝ s x = -(fderiv ℝ ρ x) := by simp [s]
    have hA_neg : A = -StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ x) v := by
      dsimp only [A]; rw [hfd_s]; apply Complex.ext <;> simp [StrongDual.extendRCLike_apply]
    rw [hA_neg, norm_neg]
  have hB_norm : ‖B‖ ≤ 2 * s x * L * R * ‖v‖ := by
    have hfd_u : fderiv ℝ u x = (-L) •
        fderiv ℝ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) x :=
      ((((contDiff_id.norm_sq ℝ).of_le le_top).differentiable
        (by norm_num : (2 : WithTop ℕ∞) ≠ 0) x).hasFDerivAt.const_mul (-L)).fderiv
    have hu_ext : du = ((-L : ℝ) : ℂ) * StrongDual.extendRCLike (𝕜 := ℂ)
          (fderiv ℝ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) x) v := by
      dsimp only [du]; rw [hfd_u]
      apply Complex.ext <;> simp [StrongDual.extendRCLike_apply]
    have hL_pos : 0 < L := by nlinarith
    dsimp only [B]
    rw [hu_ext, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, Real.norm_eq_abs, abs_neg, abs_of_pos hL_pos]
    calc s x * (L * ‖StrongDual.extendRCLike (𝕜 := ℂ)
            (fderiv ℝ (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) x) v‖)
        ≤ s x * (L * (2 * ‖x‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (extendRCLike_fderiv_norm_sq_bound x v) hL_pos.le) hs_pos.le
      _ ≤ s x * (L * (2 * R * ‖v‖)) := by gcongr
      _ = 2 * s x * L * R * ‖v‖ := by ring
  have hde : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ e x) v = (e x : ℂ) * du := by
    simpa [e, du, Real.deriv_exp] using
      extendRCLike_fderiv_comp_real (Real.differentiableAt_exp (x := u x))
        (hu_cd.differentiableAt (by norm_num)) v
  have hdg : StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x) v = (e x : ℂ) * (A + B) := by
    have h := extendRCLike_fderiv_real_mul (hs_cd.differentiableAt (by norm_num))
      (he_cd.differentiableAt (by norm_num)) v
    change StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z ↦ s z * e z) x) v = _
    rw [h, hde]; dsimp only [A, B]; ring
  have hlevi_u : (TauCeti.leviForm u x v v).re = -L * ‖v‖ ^ 2 := by
    have h1 : u = (-L) • (fun z : EuclideanSpace ℂ (Fin n) ↦ ‖z‖ ^ 2) := rfl
    rw [h1, TauCeti.leviForm_smul, TauCeti.leviForm_norm_sq]
    simp [Complex.mul_re, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have h4inv : ((4 : ℂ)⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) := by norm_num
  have hlevi_e : (TauCeti.leviForm e x v v).re = e x * (-L * ‖v‖ ^ 2 + ‖du‖ ^ 2 / 4) := by
    rw [TauCeti.leviForm_scalar_comp_apply (Real.contDiff_exp.contDiffAt.of_le le_top) hu_cd v v]
    have h1 : deriv Real.exp (u x) = e x := by simp [e]
    have h2 : iteratedDeriv 2 Real.exp (u x) = e x := by
      rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_exp, Real.deriv_exp]; rfl
    change (deriv Real.exp (u x) * TauCeti.leviForm u x v v +
      iteratedDeriv 2 Real.exp (u x) * ((4 : ℂ)⁻¹ * (starRingEnd ℂ du * du))).re = _
    rw [h1, h2, Complex.conj_mul', h4inv]
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, ← Complex.ofReal_pow, hlevi_u]
    ring
  have hlevi_s : (TauCeti.leviForm s x v v).re = -(TauCeti.leviForm ρ x v v).re := by
    have h1 : s = -ρ := rfl
    rw [h1, TauCeti.leviForm_neg]; simp
  have hlevi_g : (TauCeti.leviForm g x v v).re =
      e x * (-L * s x * ‖v‖ ^ 2 + s x * ‖du‖ ^ 2 / 4 -
        (TauCeti.leviForm ρ x v v).re + (starRingEnd ℂ A * du).re / 2) := by
    rw [TauCeti.leviForm_mul_apply hs_cd he_cd v v, hde]
    change (s x * TauCeti.leviForm e x v v + e x * TauCeti.leviForm s x v v +
      (4 : ℂ)⁻¹ * (starRingEnd ℂ A * ((e x : ℂ) * du) +
        starRingEnd ℂ ((e x : ℂ) * du) * A)).re = _
    have hcross : (starRingEnd ℂ A * ((e x : ℂ) * du) +
        starRingEnd ℂ ((e x : ℂ) * du) * A).re = 2 * e x * (starRingEnd ℂ A * du).re := by
      have hconj : (starRingEnd ℂ ((e x : ℂ) * du) * A).re =
          (starRingEnd ℂ A * ((e x : ℂ) * du)).re := by
        rw [← Complex.conj_re (starRingEnd ℂ A * _)]; simp [mul_comm]
      rw [Complex.add_re, hconj, show starRingEnd ℂ A * ((e x : ℂ) * du) =
        (e x : ℂ) * (starRingEnd ℂ A * du) by ring, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero]
      ring
    rw [Complex.add_re, Complex.add_re, h4inv,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      hlevi_e, hlevi_s, hcross]
    ring
  have hmain_re :
      (deriv φ (g x) * TauCeti.leviForm g x v v +
        iteratedDeriv 2 φ (g x) * ((4 : ℂ)⁻¹ *
          (starRingEnd ℂ (StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x) v) *
            StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g x) v))).re =
      η * (g x) ^ (η - 2) * (e x) ^ 2 *
        (L * (s x) ^ 2 * ‖v‖ ^ 2 + s x * (TauCeti.leviForm ρ x v v).re +
          ((1 - η) / 4) * ‖A‖ ^ 2 - (η / 2) * (starRingEnd ℂ A * B).re -
          (η / 4) * ‖B‖ ^ 2) := by
    rw [hφ_d1, hφ_d2, hdg, Complex.conj_mul', norm_mul, Complex.norm_real,
      Real.norm_of_nonneg he_pos.le, h4inv]
    have hAB_sq : ‖A + B‖ ^ 2 = ‖A‖ ^ 2 + 2 * (starRingEnd ℂ A * B).re + ‖B‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add]
      have hre : (A * starRingEnd ℂ B).re = (starRingEnd ℂ A * B).re := by
        rw [← Complex.conj_re (A * starRingEnd ℂ B)]; simp
      rw [hre]; ring
    have hB_sq : ‖B‖ ^ 2 = (s x) ^ 2 * ‖du‖ ^ 2 := by
      dsimp only [B]; rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, mul_pow]
    have hAB_re : (starRingEnd ℂ A * B).re = s x * (starRingEnd ℂ A * du).re := by
      dsimp only [B]
      rw [show starRingEnd ℂ A * ((s x : ℂ) * du) = (s x : ℂ) * (starRingEnd ℂ A * du) by ring,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hrpow : (g x) ^ (η - 1) = (g x) ^ (η - 2) * (s x * e x) := by
      have hg_eq : g x = s x * e x := rfl
      rw [← hg_eq, ← Real.rpow_add_one hg_pos.ne']; congr 1; ring
    have hmre (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re := by simp
    simp only [Complex.add_re, hmre, ← Complex.ofReal_pow, Complex.ofReal_re, hlevi_g]
    rw [mul_pow, hrpow, hAB_sq, hB_sq, hAB_re]
    ring
  rw [hmain_re]
  refine mul_nonneg (mul_nonneg (mul_nonneg hη_pos.le (Real.rpow_nonneg hg_pos.le _)) (sq_nonneg _))
    ?_
  have hAB_cs : |(starRingEnd ℂ A * B).re| ≤ ‖A‖ * ‖B‖ :=
    (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, RCLike.norm_conj])
  have hAB_amgm : -(starRingEnd ℂ A * B).re ≥ -(‖A‖ ^ 2 / 2 + ‖B‖ ^ 2 / 2) := by
    have h1 := (abs_le.1 hAB_cs).2
    have h2 : ‖A‖ ^ 2 / 2 + ‖B‖ ^ 2 / 2 - ‖A‖ * ‖B‖ = (1 / 2) * (‖A‖ - ‖B‖) ^ 2 := by ring
    linarith only [h1, h2, sq_nonneg (‖A‖ - ‖B‖)]
  have hB_sq_le : ‖B‖ ^ 2 ≤ 4 * (s x) ^ 2 * L ^ 2 * R ^ 2 * ‖v‖ ^ 2 := by
    calc ‖B‖ ^ 2 ≤ (2 * s x * L * R * ‖v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hB_norm 2
      _ = 4 * (s x) ^ 2 * L ^ 2 * R ^ 2 * ‖v‖ ^ 2 := by ring
  have hlevi_s_low : s x * (TauCeti.leviForm ρ x v v).re ≥
      -(C * (s x) ^ 2 * ‖v‖ ^ 2 + C * s x * ‖A‖ * ‖v‖) := by
    rw [hA_norm]
    have hm := mul_le_mul_of_nonneg_left hlevi_low hs_pos.le
    dsimp only [s] at hm ⊢; linarith only [hm]
  have hcross_young : C * s x * ‖A‖ * ‖v‖ ≤ ‖A‖ ^ 2 / 8 + 2 * C ^ 2 * (s x) ^ 2 * ‖v‖ ^ 2 := by
    have h2 : ‖A‖ ^ 2 / 8 + 2 * C ^ 2 * (s x) ^ 2 * ‖v‖ ^ 2 - C * s x * ‖A‖ * ‖v‖ =
        (1 / 8) * (‖A‖ - 4 * C * s x * ‖v‖) ^ 2 := by ring
    linarith only [h2, sq_nonneg (‖A‖ - 4 * C * s x * ‖v‖)]
  have hterm_ηB : (η / 2) * ‖B‖ ^ 2 ≤ (1 / 2) * (s x) ^ 2 * ‖v‖ ^ 2 := by
    have h1 : (η / 2) * ‖B‖ ^ 2 ≤ (2 * η * L ^ 2 * R ^ 2) * ((s x) ^ 2 * ‖v‖ ^ 2) := by
      have h2 := mul_le_mul_of_nonneg_left hB_sq_le (by positivity : 0 ≤ η / 2)
      linarith only [h2]
    have h2 := mul_le_mul_of_nonneg_right hη_R (mul_nonneg (sq_nonneg (s x)) (sq_nonneg ‖v‖))
    linarith only [h1, h2]
  have hcoeff_A : 0 ≤ ((1 - η) / 4 - η / 4 - 1 / 8) * ‖A‖ ^ 2 :=
    mul_nonneg (by linarith only [hη_le]) (sq_nonneg _)
  have hcoeff_v : 0 ≤ (L - C - 2 * C ^ 2 - 1 / 2) * ((s x) ^ 2 * ‖v‖ ^ 2) :=
    mul_nonneg (by linarith only [hL]) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  have hη_B_step : -(η / 2) * (starRingEnd ℂ A * B).re - (η / 4) * ‖B‖ ^ 2 ≥
      -(η / 4) * ‖A‖ ^ 2 - (η / 2) * ‖B‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hAB_amgm (by positivity : 0 ≤ η / 2)
    linarith only [h1]
  linarith only [hlevi_s_low, hcross_young, hterm_ηB, hcoeff_A, hcoeff_v, hη_B_step]

private lemma dist_to_frontier_le_of_defining_fun {n : ℕ} [Nontrivial (EuclideanSpace ℂ (Fin n))]
    {Ω V : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    {R₁ c₀ M₂ δ₀ : ℝ} (hopen : IsOpen Ω) (hbdd : Bornology.IsBounded Ω)
    (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω)
    (hV_open : IsOpen V) (hfr_V : frontier Ω ⊆ V) (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_grad : ∀ x ∈ V, ∇ ρ x ≠ 0) (hρ_Ω : ∀ x ∈ V, x ∈ Ω ↔ ρ x < 0)
    (hρ_fr : ∀ x ∈ V, x ∈ frontier Ω ↔ ρ x = 0)
    (hΩ_R₁ : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁)
    (hfr_R₁ : frontier Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁)
    (hc₀_pos : 0 < c₀) (hc₀_le : ∀ p ∈ frontier Ω, c₀ ≤ ‖∇ ρ p‖)
    (hM₂_pos : 0 < M₂)
    (hfd1_lip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖fderiv ℝ ρ x - fderiv ℝ ρ p‖ ≤ M₂ * ‖x - p‖)
    {x : EuclideanSpace ℂ (Fin n)} (hxΩ : x ∈ Ω)
    (hdx : Metric.infDist x (frontier Ω) ≤ min δ₀ (c₀ / (2 * M₂))) :
    ∃ p ∈ frontier Ω, ‖x - p‖ = Metric.infDist x (frontier Ω) ∧
      ‖x - p‖ ≤ (2 / c₀) * (-ρ x) := by
  obtain ⟨p, hpfr, hpx_eq⟩ :=
    EuclideanGeometry.exists_mem_frontier_norm_sub_eq_minBoundaryDist hopen hbdd hxΩ
  have hmin_eq : EuclideanGeometry.minBoundaryDist Ω x = Metric.infDist x (frontier Ω) := by
    rw [EuclideanGeometry.minBoundaryDist_def, Metric.infDist_eq_iInf]
    have hset : ((fun y ↦ ‖y - x‖) '' frontier Ω) = Set.range (fun y : frontier Ω ↦ dist x y) := by
      ext r; simp [dist_eq_norm, norm_sub_rev]
    rw [hset, sInf_range]
  have hnorm_xp : ‖x - p‖ = Metric.infDist x (frontier Ω) := by rw [norm_sub_rev, hpx_eq, hmin_eq]
  have hdist_pos : 0 < ‖p - x‖ := by
    rw [hpx_eq]; exact EuclideanGeometry.minBoundaryDist_pos hopen hbdd hxΩ
  have hball_sub : Metric.ball x ‖p - x‖ ⊆ Ω := by
    rw [hpx_eq]; exact EuclideanGeometry.ball_minBoundaryDist_subset hxΩ
  have hnu1 : EuclideanGeometry.boundaryOuterNormal Ω p = ‖p - x‖⁻¹ • (p - x) :=
    EuclideanGeometry.boundaryOuterNormal_eq_of_ball_subset hopen hdist_pos hball_sub
      ((hsm.2 p hpfr).of_le (by simp)) rfl
  have hloc_p : EuclideanGeometry.IsLocalDefiningFun 1 Ω V ρ p :=
    ⟨hV_open, hfr_V hpfr, (hρ_cd.of_le (by simp)).contDiffOn, hρ_grad p (hfr_V hpfr), hρ_Ω⟩
  have hnu2 : EuclideanGeometry.boundaryOuterNormal Ω p = ‖∇ ρ p‖⁻¹ • ∇ ρ p :=
    EuclideanGeometry.boundaryOuterNormal_eq_of_isLocalDefiningFun hopen hpfr hloc_p
  have hxp_dir : x - p = (-(‖x - p‖ / ‖∇ ρ p‖)) • ∇ ρ p := by
    have h1 : ‖p - x‖⁻¹ • (p - x) = ‖∇ ρ p‖⁻¹ • ∇ ρ p := hnu1.symm.trans hnu2
    have h2 : p - x = (‖p - x‖ / ‖∇ ρ p‖) • ∇ ρ p := by
      calc p - x = ‖p - x‖ • (‖p - x‖⁻¹ • (p - x)) := by
            rw [smul_smul, mul_inv_cancel₀ hdist_pos.ne', one_smul]
        _ = ‖p - x‖ • (‖∇ ρ p‖⁻¹ • ∇ ρ p) := by rw [h1]
        _ = (‖p - x‖ / ‖∇ ρ p‖) • ∇ ρ p := by rw [smul_smul, div_eq_mul_inv]
    conv_lhs => rw [← neg_sub p x, h2]
    rw [← neg_smul, norm_sub_rev]
  have hinner_dir : ⟪∇ ρ p, x - p⟫_ℝ = -‖∇ ρ p‖ * ‖x - p‖ := by
    conv_lhs => rw [hxp_dir]
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have hgn : ‖∇ ρ p‖ ≠ 0 := norm_ne_zero_iff.2 (hρ_grad p (hfr_V hpfr))
    field_simp [hgn]
  let γ : ℝ → ℝ := fun t ↦ ρ (p + t • (x - p))
  have hγ_deriv : ∀ t : ℝ, HasDerivAt γ (⟪∇ ρ (p + t • (x - p)), x - p⟫_ℝ) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ p + s • (x - p)) (x - p) t := by
      simpa using ((hasDerivAt_id t).smul_const (x - p)).const_add p
    have h2 : HasDerivAt γ (fderiv ℝ ρ (p + t • (x - p)) (x - p)) t :=
      (hρ_cd.differentiable (by simp) (p + t • (x - p))).hasFDerivAt.comp_hasDerivAt t h1
    rwa [← inner_gradient_left] at h2
  obtain ⟨t, htIoo, ht_eq⟩ := exists_hasDerivAt_eq_slope γ
    (fun t ↦ ⟪∇ ρ (p + t • (x - p)), x - p⟫_ℝ) zero_lt_one
    (fun t _ ↦ (hγ_deriv t).continuousAt.continuousWithinAt) (fun t _ ↦ hγ_deriv t)
  have hρp0 : ρ p = 0 := (hρ_fr p (hfr_V hpfr)).1 hpfr
  have hρx_eq : ρ x = ⟪∇ ρ (p + t • (x - p)), x - p⟫_ℝ := by
    have hγ0 : γ 0 = 0 := by simp [γ, hρp0]
    have hγ1 : γ 1 = ρ x := by simp [γ]
    rw [hγ1, hγ0, sub_zero, sub_zero, div_one] at ht_eq
    exact ht_eq.symm
  have hp_B : p ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁ := hfr_R₁ hpfr
  have hx_B : x ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁ := hΩ_R₁ hxΩ
  have hpt_B : p + t • (x - p) ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁ := by
    rw [show p + t • (x - p) = (1 - t) • p + t • x by module]
    exact (convex_closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁) hp_B hx_B
      (sub_nonneg.2 htIoo.2.le) htIoo.1.le (by ring)
  have hgrad_diff : ‖∇ ρ (p + t • (x - p)) - ∇ ρ p‖ ≤ M₂ * ‖x - p‖ := by
    have hnorm_eq : ‖∇ ρ (p + t • (x - p)) - ∇ ρ p‖ =
        ‖fderiv ℝ ρ (p + t • (x - p)) - fderiv ℝ ρ p‖ := by
      have hsub : ∇ ρ (p + t • (x - p)) - ∇ ρ p =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin n))).symm
            (fderiv ℝ ρ (p + t • (x - p)) - fderiv ℝ ρ p) := by rw [map_sub]; rfl
      rw [hsub, LinearIsometryEquiv.norm_map]
    rw [hnorm_eq]
    calc ‖fderiv ℝ ρ (p + t • (x - p)) - fderiv ℝ ρ p‖
        ≤ M₂ * ‖(p + t • (x - p)) - p‖ := hfd1_lip _ hpt_B p hp_B
      _ = M₂ * (t * ‖x - p‖) := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htIoo.1.le]
      _ ≤ M₂ * ‖x - p‖ := by gcongr; exact mul_le_of_le_one_left (norm_nonneg _) htIoo.2.le
  have hρx_le : ρ x ≤ -(c₀ / 2) * ‖x - p‖ := by
    have hsplit : ⟪∇ ρ (p + t • (x - p)), x - p⟫_ℝ =
        ⟪∇ ρ p, x - p⟫_ℝ + ⟪∇ ρ (p + t • (x - p)) - ∇ ρ p, x - p⟫_ℝ := by
      rw [inner_sub_left]; ring
    have hcs : ⟪∇ ρ (p + t • (x - p)) - ∇ ρ p, x - p⟫_ℝ ≤ M₂ * ‖x - p‖ * ‖x - p‖ :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hgrad_diff (norm_nonneg _))
    have hdx_le : ‖x - p‖ ≤ c₀ / (2 * M₂) := hnorm_xp.symm ▸ hdx.trans (min_le_right _ _)
    have hM₂_le : M₂ * ‖x - p‖ ≤ c₀ / 2 := by
      calc M₂ * ‖x - p‖ ≤ M₂ * (c₀ / (2 * M₂)) := mul_le_mul_of_nonneg_left hdx_le hM₂_pos.le
        _ = c₀ / 2 := by field_simp [hM₂_pos.ne']
    have hgp : c₀ ≤ ‖∇ ρ p‖ := hc₀_le p hpfr
    rw [hρx_eq, hsplit, hinner_dir]
    nlinarith [norm_nonneg (x - p)]
  refine ⟨p, hpfr, hnorm_xp, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hc₀_pos]
  linarith

private lemma re_leviForm_near_frontier_ge {n : ℕ}
    {Ω V : Set (EuclideanSpace ℂ (Fin n))} {ρ : EuclideanSpace ℂ (Fin n) → ℝ}
    {R₁ c₀ M₁ M₂ M₃ : ℝ} (hΩ : IsPseudoconvex Ω)
    (hV_open : IsOpen V) (hfr_V : frontier Ω ⊆ V) (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_grad : ∀ x ∈ V, ∇ ρ x ≠ 0) (hρ_Ω : ∀ x ∈ V, x ∈ Ω ↔ ρ x < 0)
    (hρ_fr : ∀ x ∈ V, x ∈ frontier Ω ↔ ρ x = 0)
    (hc₀_pos : 0 < c₀) (hc₀_le : ∀ p ∈ frontier Ω, c₀ ≤ ‖∇ ρ p‖)
    (hM₁_ge : 1 ≤ M₁) (hM₂_pos : 0 < M₂) (hM₃_pos : 0 < M₃)
    (hfd1_bd : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁, ‖fderiv ℝ ρ y‖ ≤ M₁)
    (hfd2_bd : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ‖fderiv ℝ (fderiv ℝ ρ) y‖ ≤ M₂)
    (hfd1_lip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖fderiv ℝ ρ x - fderiv ℝ ρ p‖ ≤ M₂ * ‖x - p‖)
    (hfd2_lip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖fderiv ℝ (fderiv ℝ ρ) x - fderiv ℝ (fderiv ℝ ρ) p‖ ≤ M₃ * ‖x - p‖)
    {x p v : EuclideanSpace ℂ (Fin n)} (hx_B : x ∈ Metric.closedBall 0 R₁)
    (hp_B : p ∈ Metric.closedBall 0 R₁) (hpfr : p ∈ frontier Ω)
    (hρ_neg : ρ x < 0) (hxp_le : ‖x - p‖ ≤ (2 / c₀) * (-ρ x)) :
    let K := 3 * M₂ * M₁ * (M₁ * (2 * M₁ / c₀ ^ 2) + 1);
    let C := max (M₃ * (2 / c₀) + K * (2 / c₀) * (2 * M₂ / c₀ ^ 2)) (K / c₀ ^ 2) + 1;
    -(C * (-ρ x) * ‖v‖ ^ 2 +
        C * ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ x) v‖ * ‖v‖) ≤
      (TauCeti.leviForm ρ x v v).re := by
  intro K C
  have hK_nn : 0 ≤ K := by positivity
  have hdef_p : IsDefiningFunctionAt Ω p V ρ := by
    refine ⟨hV_open, hpfr, hfr_V hpfr, (hρ_cd.of_le (by simp)).contDiffOn, ?_, ?_, ?_⟩
    · ext y; simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hρ_Ω y h2).1 h1⟩, fun ⟨h2, h1⟩ ↦ ⟨(hρ_Ω y h2).2 h1, h2⟩⟩
    · ext y; simp only [mem_inter_iff, mem_ofPred_eq]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, (hρ_fr y h2).1 h1⟩, fun ⟨h2, h1⟩ ↦ ⟨(hρ_fr y h2).2 h1, h2⟩⟩
    · intro h0
      apply hρ_grad p (hfr_V hpfr)
      change (InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin n))).symm (fderiv ℝ ρ p) = 0
      rw [h0, map_zero]
  let Lp := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p)
  let Lx := StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ x)
  let g := ∇ ρ p
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.2 (hρ_grad p (hfr_V hpfr))
  have hc₀_g : c₀ ≤ ‖g‖ := hc₀_le p hpfr
  have hg_le : ‖g‖ ≤ M₁ := by
    have hnorm : ‖g‖ = ‖fderiv ℝ ρ p‖ :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin n))).symm.norm_map _
    rw [hnorm]; exact hfd1_bd p hp_B
  have hLp_g : Lp g = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [Lp, g]
    rw [StrongDual.extendRCLike_apply]
    have h1 : fderiv ℝ ρ p (∇ ρ p) = ‖∇ ρ p‖ ^ 2 := by
      rw [← inner_gradient_left, real_inner_self_eq_norm_sq]
    have h2 : fderiv ℝ ρ p ((RCLike.I : ℂ) • ∇ ρ p) = 0 := by
      rw [← inner_gradient_left, real_inner_eq_re_complex_inner, inner_smul_right,
        inner_self_eq_norm_sq_to_K]
      simp [← Complex.ofReal_pow]
    rw [h1, h2]; simp
  let α : ℂ := Lp v / ((‖g‖ ^ 2 : ℝ) : ℂ)
  let vT : EuclideanSpace ℂ (Fin n) := v - α • g
  have hLp_vT : Lp vT = 0 := by
    dsimp only [vT, α]
    rw [map_sub, map_smul, hLp_g, smul_eq_mul, div_mul_cancel₀ _ (by
      exact_mod_cast (sq_pos_of_pos hg_pos).ne'), sub_self]
  have hlevi_vT : 0 ≤ (TauCeti.leviForm ρ p vT vT).re :=
    re_leviForm_nonneg_of_isPseudoconvex hΩ hdef_p hpfr (hfr_V hpfr) hdef_p.2.2.2.2.2.2 hLp_vT
  have hLp_diff : ‖Lp v - Lx v‖ ≤ 2 * M₂ * ‖x - p‖ * ‖v‖ := by
    have hsub : Lp v - Lx v = StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p - fderiv ℝ ρ x) v := by
      dsimp only [Lp, Lx]
      apply Complex.ext
      · simp [StrongDual.extendRCLike_apply]
      · simp [StrongDual.extendRCLike_apply]; ring
    rw [hsub]
    calc ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ ρ p - fderiv ℝ ρ x) v‖
        ≤ 2 * ‖fderiv ℝ ρ p - fderiv ℝ ρ x‖ * ‖v‖ := norm_extendRCLike_le _ v
      _ = 2 * ‖fderiv ℝ ρ x - fderiv ℝ ρ p‖ * ‖v‖ := by rw [norm_sub_rev]
      _ ≤ 2 * (M₂ * ‖x - p‖) * ‖v‖ := by gcongr; exact hfd1_lip x hx_B p hp_B
      _ = 2 * M₂ * ‖x - p‖ * ‖v‖ := by ring
  have hα_le : ‖α‖ ≤ (‖Lx v‖ + 2 * M₂ * ‖x - p‖ * ‖v‖) / c₀ ^ 2 := by
    dsimp only [α]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hnum : ‖Lp v‖ ≤ ‖Lx v‖ + 2 * M₂ * ‖x - p‖ * ‖v‖ := by
      calc ‖Lp v‖ = ‖Lx v + (Lp v - Lx v)‖ := by abel_nf
        _ ≤ ‖Lx v‖ + ‖Lp v - Lx v‖ := norm_add_le _ _
        _ ≤ ‖Lx v‖ + 2 * M₂ * ‖x - p‖ * ‖v‖ := add_le_add le_rfl hLp_diff
    calc ‖Lp v‖ / ‖g‖ ^ 2 ≤ (‖Lx v‖ + 2 * M₂ * ‖x - p‖ * ‖v‖) / ‖g‖ ^ 2 :=
          div_le_div_of_nonneg_right hnum (sq_nonneg _)
      _ ≤ (‖Lx v‖ + 2 * M₂ * ‖x - p‖ * ‖v‖) / c₀ ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hc₀_pos)
            (pow_le_pow_left₀ hc₀_pos.le hc₀_g 2)
  have hα_coarse : ‖α‖ ≤ (2 * M₁ / c₀ ^ 2) * ‖v‖ := by
    dsimp only [α]
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have hnum : ‖Lp v‖ ≤ 2 * M₁ * ‖v‖ :=
      (norm_extendRCLike_le _ v).trans (by gcongr; exact hfd1_bd p hp_B)
    calc ‖Lp v‖ / ‖g‖ ^ 2 ≤ (2 * M₁ * ‖v‖) / c₀ ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hc₀_pos)
            (pow_le_pow_left₀ hc₀_pos.le hc₀_g 2)
      _ = (2 * M₁ / c₀ ^ 2) * ‖v‖ := by ring
  have hvT_le : ‖vT‖ ≤ (M₁ * (2 * M₁ / c₀ ^ 2) + 1) * ‖v‖ := by
    dsimp only [vT]
    calc ‖v - α • g‖ ≤ ‖v‖ + ‖α • g‖ := norm_sub_le _ _
      _ = ‖v‖ + ‖α‖ * ‖g‖ := by rw [norm_smul]
      _ ≤ ‖v‖ + ((2 * M₁ / c₀ ^ 2) * ‖v‖) * M₁ := by gcongr
      _ = (M₁ * (2 * M₁ / c₀ ^ 2) + 1) * ‖v‖ := by ring
  have hlevi_p_bd (u w : EuclideanSpace ℂ (Fin n)) :
      |(TauCeti.leviForm ρ p u w).re| ≤ M₂ * ‖u‖ * ‖w‖ := by
    rw [TauCeti.re_leviForm_apply]
    have h1 : |fderiv ℝ (fderiv ℝ ρ) p u w| ≤ M₂ * ‖u‖ * ‖w‖ := by
      have h := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ ρ) p) u w
      rw [Real.norm_eq_abs] at h
      exact h.trans (by gcongr; exact hfd2_bd p hp_B)
    have h2 : |fderiv ℝ (fderiv ℝ ρ) p (Complex.I • u) (Complex.I • w)| ≤ M₂ * ‖u‖ * ‖w‖ := by
      have h := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ ρ) p) (Complex.I • u)
        (Complex.I • w)
      rw [Real.norm_eq_abs] at h
      calc |fderiv ℝ (fderiv ℝ ρ) p (Complex.I • u) (Complex.I • w)|
          ≤ ‖fderiv ℝ (fderiv ℝ ρ) p‖ * ‖Complex.I • u‖ * ‖Complex.I • w‖ := h
        _ = ‖fderiv ℝ (fderiv ℝ ρ) p‖ * ‖u‖ * ‖w‖ := by simp [norm_smul]
        _ ≤ M₂ * ‖u‖ * ‖w‖ := by gcongr; exact hfd2_bd p hp_B
    have h3 := abs_add_le (fderiv ℝ (fderiv ℝ ρ) p u w)
      (fderiv ℝ (fderiv ℝ ρ) p (Complex.I • u) (Complex.I • w))
    have hnn : 0 ≤ M₂ * ‖u‖ * ‖w‖ := by positivity
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hxp_levi : |(TauCeti.leviForm ρ x v v).re - (TauCeti.leviForm ρ p v v).re| ≤
      M₃ * ‖x - p‖ * ‖v‖ ^ 2 := by
    have hlip := mul_le_mul_of_nonneg_right (hfd2_lip x hx_B p hp_B) (sq_nonneg ‖v‖)
    have hle := TauCeti.abs_re_leviForm_apply_self_sub_le ρ ρ p x v
    have hnn : 0 ≤ M₃ * ‖x - p‖ * ‖v‖ ^ 2 := by positivity
    linarith
  have hv_decomp : v = vT + α • g := by simp [vT]
  have hexpand : (TauCeti.leviForm ρ p v v).re =
      (TauCeti.leviForm ρ p vT vT).re + (TauCeti.leviForm ρ p vT (α • g)).re +
        (TauCeti.leviForm ρ p (α • g) vT).re + (TauCeti.leviForm ρ p (α • g) (α • g)).re := by
    conv_lhs => rw [hv_decomp]
    simp [map_add, LinearMap.add_apply, Complex.add_re]; ring
  have hrem : |(TauCeti.leviForm ρ p vT (α • g)).re +
        (TauCeti.leviForm ρ p (α • g) vT).re +
        (TauCeti.leviForm ρ p (α • g) (α • g)).re| ≤ K * ‖α‖ * ‖v‖ := by
    have h1 := hlevi_p_bd vT (α • g)
    have h2 := hlevi_p_bd (α • g) vT
    have h3 := hlevi_p_bd (α • g) (α • g)
    have hαg : ‖α • g‖ ≤ M₁ * ‖α‖ := by rw [norm_smul, mul_comm]; gcongr
    have hαg_v : ‖α • g‖ ≤ M₁ * (2 * M₁ / c₀ ^ 2) * ‖v‖ :=
      hαg.trans (by calc M₁ * ‖α‖ ≤ M₁ * ((2 * M₁ / c₀ ^ 2) * ‖v‖) := by gcongr
        _ = M₁ * (2 * M₁ / c₀ ^ 2) * ‖v‖ := by ring)
    have hb1 : M₂ * ‖vT‖ * ‖α • g‖ ≤
        M₂ * ((M₁ * (2 * M₁ / c₀ ^ 2) + 1) * ‖v‖) * (M₁ * ‖α‖) := by gcongr
    have hb3 : M₂ * ‖α • g‖ * ‖α • g‖ ≤
        M₂ * (M₁ * (2 * M₁ / c₀ ^ 2) * ‖v‖) * (M₁ * ‖α‖) := by gcongr
    have htri : |(TauCeti.leviForm ρ p vT (α • g)).re + (TauCeti.leviForm ρ p (α • g) vT).re +
        (TauCeti.leviForm ρ p (α • g) (α • g)).re| ≤
        |(TauCeti.leviForm ρ p vT (α • g)).re| + |(TauCeti.leviForm ρ p (α • g) vT).re| +
          |(TauCeti.leviForm ρ p (α • g) (α • g)).re| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    have hsum : M₂ * ‖vT‖ * ‖α • g‖ + M₂ * ‖α • g‖ * ‖vT‖ + M₂ * ‖α • g‖ * ‖α • g‖ ≤
        K * ‖α‖ * ‖v‖ := by
      have hnn : 0 ≤ M₂ * ‖α‖ * ‖v‖ * M₁ := by positivity
      dsimp only [K]
      nlinarith [hb1, hb3, hnn]
    linarith
  have hrem2 : K * ‖α‖ * ‖v‖ ≤
      (K / c₀ ^ 2) * ‖Lx v‖ * ‖v‖ + (K * (2 * M₂ / c₀ ^ 2)) * ‖x - p‖ * ‖v‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hα_le (norm_nonneg v)) hK_nn
    calc K * ‖α‖ * ‖v‖ = K * (‖α‖ * ‖v‖) := by ring
      _ ≤ K * ((‖Lx v‖ + 2 * M₂ * ‖x - p‖ * ‖v‖) / c₀ ^ 2 * ‖v‖) := hm
      _ = (K / c₀ ^ 2) * ‖Lx v‖ * ‖v‖ + (K * (2 * M₂ / c₀ ^ 2)) * ‖x - p‖ * ‖v‖ ^ 2 := by ring
  have h1 := (abs_le.1 hxp_levi).1
  have h2 := (abs_le.1 hrem).1
  have hC1 : M₃ * (2 / c₀) + K * (2 / c₀) * (2 * M₂ / c₀ ^ 2) ≤ C := by
    dsimp only [C]; linarith [le_max_left (M₃ * (2 / c₀) + K * (2 / c₀) * (2 * M₂ / c₀ ^ 2))
      (K / c₀ ^ 2)]
  have hC2 : K / c₀ ^ 2 ≤ C := by
    dsimp only [C]; linarith [le_max_right (M₃ * (2 / c₀) + K * (2 / c₀) * (2 * M₂ / c₀ ^ 2))
      (K / c₀ ^ 2)]
  have hcomb1 : (M₃ + K * (2 * M₂ / c₀ ^ 2)) * ‖x - p‖ ≤ C * (-ρ x) := by
    have hnn : 0 ≤ M₃ + K * (2 * M₂ / c₀ ^ 2) := by positivity
    calc (M₃ + K * (2 * M₂ / c₀ ^ 2)) * ‖x - p‖
        ≤ (M₃ + K * (2 * M₂ / c₀ ^ 2)) * ((2 / c₀) * (-ρ x)) :=
          mul_le_mul_of_nonneg_left hxp_le hnn
      _ = (M₃ * (2 / c₀) + K * (2 / c₀) * (2 * M₂ / c₀ ^ 2)) * (-ρ x) := by ring
      _ ≤ C * (-ρ x) := mul_le_mul_of_nonneg_right hC1 (neg_pos.2 hρ_neg).le
  have hcomb_v : (M₃ + K * (2 * M₂ / c₀ ^ 2)) * ‖x - p‖ * ‖v‖ ^ 2 ≤ C * (-ρ x) * ‖v‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hcomb1 (sq_nonneg _)
  have hcomb_L : (K / c₀ ^ 2) * ‖Lx v‖ * ‖v‖ ≤ C * ‖Lx v‖ * ‖v‖ := by
    have := mul_le_mul_of_nonneg_right hC2 (mul_nonneg (norm_nonneg (Lx v)) (norm_nonneg v))
    linarith
  change -(C * (-ρ x) * ‖v‖ ^ 2 + C * ‖Lx v‖ * ‖v‖) ≤ _
  linarith

end DiederichFornaessHelpers

section DiederichFornaessMain

/-- **Diederich–Fornaess bounded smooth plurisubharmonic exhaustion**: on any bounded pseudoconvex
open set `Ω ⊆ EuclideanSpace ℂ (Fin n)` with `C^∞`-smooth boundary, there exists a `C^2`
plurisubharmonic function `r : EuclideanSpace ℂ (Fin n) → ℝ` on `Ω` satisfying `-1 ≤ r z < 0` on
`Ω`, `0 ≤ (TauCeti.leviForm r z v v).re` for all `z ∈ Ω` and `v`, and compact sublevel sets
`{z ∈ Ω | r z ≤ -c}` for every `c > 0`. -/
theorem exists_bounded_c2_psh_exhaustion_of_hasSmoothBoundary {n : ℕ}
    {Ω : Set (EuclideanSpace ℂ (Fin n))} (hbdd : Bornology.IsBounded Ω)
    (hΩ : IsPseudoconvex Ω) (hsm : EuclideanGeometry.HasSmoothBoundary ∞ Ω) :
    ∃ r : EuclideanSpace ℂ (Fin n) → ℝ,
      ContDiffOn ℝ 2 r Ω ∧
      (∀ z ∈ Ω, -1 ≤ r z ∧ r z < 0) ∧
      (∀ z ∈ Ω, ∀ v : EuclideanSpace ℂ (Fin n), 0 ≤ (TauCeti.leviForm r z v v).re) ∧
      (∀ c : ℝ, 0 < c → IsCompact {z ∈ Ω | r z ≤ -c}) := by
  by_cases hΩne : Ω.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty] at hΩne
    refine ⟨fun _ ↦ -1 / 2, contDiffOn_const, fun _ hz ↦ by simp [hΩne] at hz,
      fun _ hz _ ↦ by simp [hΩne] at hz, fun c _ ↦ by simp [hΩne]⟩
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨fun _ ↦ -1 / 2, contDiffOn_const, fun _ _ ↦ by norm_num, fun z _ v ↦ by
      have hv : v = 0 := Subsingleton.elim _ _; simp [hv],
      fun c _ ↦ Set.Finite.isCompact (Set.toFinite _)⟩
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.2 hn0
  have : Nontrivial (EuclideanSpace ℂ (Fin n)) :=
    ⟨⟨EuclideanSpace.single ⟨0, hn1⟩ 1, 0, fun h ↦ by
      have h0 := congrArg (fun x : EuclideanSpace ℂ (Fin n) ↦ x ⟨0, hn1⟩) h; simp at h0⟩⟩
  have hopen : IsOpen Ω := hsm.1
  have hK_fr : IsCompact (frontier Ω) := EuclideanGeometry.isCompact_frontier_of_isBounded hbdd
  have hfr_ne : (frontier Ω).Nonempty :=
    EuclideanGeometry.nonempty_frontier_of_isOpen_isBounded hopen hbdd hΩne
  obtain ⟨V, ρ, hV_open, hfr_V, hρ_cd, hρ_grad, hρ_Ω, hρ_fr⟩ :=
    exists_global_defining_fun_of_hasSmoothBoundary hbdd hsm
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ :=
    exists_pos_infDist_subset_open hK_fr hfr_ne hV_open hfr_V
  let K₀ : Set (EuclideanSpace ℂ (Fin n)) := {x | Metric.infDist x (frontier Ω) ≤ δ₀}
  have hK₀_cpt : IsCompact K₀ := isCompact_infDist_le hK_fr hfr_ne δ₀
  obtain ⟨R₀, hR₀⟩ := (hK₀_cpt.isBounded.union hbdd).subset_closedBall
    (0 : EuclideanSpace ℂ (Fin n))
  let R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hK₀_R₁ : K₀ ⊆ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁ :=
    fun x hx ↦ Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ (Or.inl hx))
  have hΩ_R₁ : Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁ :=
    fun x hx ↦ Metric.closedBall_subset_closedBall (le_max_left _ _) (hR₀ (Or.inr hx))
  have hfr_R₁ : frontier Ω ⊆ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁ := fun p hp ↦
    hK₀_R₁ (by simp [K₀, Metric.infDist_zero_of_mem hp, hδ₀_pos.le])
  have hgrad_cont : Continuous (∇ ρ) := by
    have heq : ∇ ρ = fun x ↦ (InnerProductSpace.toDual ℝ (EuclideanSpace ℂ (Fin n))).symm
        (fderiv ℝ ρ x) := by ext x; rfl
    rw [heq]
    exact (InnerProductSpace.toDual ℝ _).symm.continuous.comp (hρ_cd.continuous_fderiv (by simp))
  obtain ⟨p_min, hp_min, hmin_grad⟩ := hK_fr.exists_isMinOn hfr_ne hgrad_cont.norm.continuousOn
  let c₀ : ℝ := ‖∇ ρ p_min‖
  have hc₀_pos : 0 < c₀ := norm_pos_iff.2 (hρ_grad p_min (hfr_V hp_min))
  have hc₀_le : ∀ p ∈ frontier Ω, c₀ ≤ ‖∇ ρ p‖ := fun p hp ↦ hmin_grad hp
  have hB_cpt : IsCompact (Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁) :=
    isCompact_closedBall _ _
  obtain ⟨M₁', hM₁'⟩ := hB_cpt.exists_bound_of_continuousOn
    (hρ_cd.continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₂', hM₂'⟩ := hB_cpt.exists_bound_of_continuousOn
    ((hρ_cd.fderiv_right (m := ∞) (by simp)).continuous_fderiv (by simp)).continuousOn
  obtain ⟨M₃', hM₃'⟩ := hB_cpt.exists_bound_of_continuousOn
    (((hρ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
      (by simp)).continuous_fderiv (by simp)).continuousOn
  let M₁ : ℝ := max M₁' 1
  let M₂ : ℝ := max M₂' 1
  let M₃ : ℝ := max M₃' 1
  have hM₁_ge : 1 ≤ M₁ := le_max_right _ _
  have hM₁_pos : 0 < M₁ := by linarith
  have hM₂_pos : 0 < M₂ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hfd1_bd : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ‖fderiv ℝ ρ y‖ ≤ M₁ := fun y hy ↦ (hM₁' y hy).trans (le_max_left _ _)
  have hfd2_bd : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ‖fderiv ℝ (fderiv ℝ ρ) y‖ ≤ M₂ := fun y hy ↦ (hM₂' y hy).trans (le_max_left _ _)
  have hfd3_bd : ∀ y ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ‖fderiv ℝ (fderiv ℝ (fderiv ℝ ρ)) y‖ ≤ M₃ := fun y hy ↦ (hM₃' y hy).trans (le_max_left _ _)
  have hfd1_lip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖fderiv ℝ ρ x - fderiv ℝ ρ p‖ ≤ M₂ * ‖x - p‖ := fun x hx p hp ↦
    (convex_closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ (hρ_cd.fderiv_right (m := ∞) (by simp)).differentiable (by simp) y) hfd2_bd hp hx
  have hfd2_lip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖fderiv ℝ (fderiv ℝ ρ) x - fderiv ℝ (fderiv ℝ ρ) p‖ ≤ M₃ * ‖x - p‖ := fun x hx p hp ↦
    (convex_closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ ((hρ_cd.fderiv_right (m := ∞) (by simp)).fderiv_right (m := ∞)
        (by simp)).differentiable (by simp) y) hfd3_bd hp hx
  have hρ_lip : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
      ∀ p ∈ Metric.closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁,
        ‖ρ x - ρ p‖ ≤ M₁ * ‖x - p‖ := fun x hx p hp ↦
    (convex_closedBall (0 : EuclideanSpace ℂ (Fin n)) R₁).norm_image_sub_le_of_norm_fderiv_le
      (fun y _ ↦ hρ_cd.differentiable (by simp) y) hfd1_bd hp hx
  let δ₁ : ℝ := min δ₀ (c₀ / (2 * M₂))
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₀_pos (div_pos hc₀_pos (by positivity))
  let K_levi : ℝ := 3 * M₂ * M₁ * (M₁ * (2 * M₁ / c₀ ^ 2) + 1)
  let C_levi : ℝ :=
    max (M₃ * (2 / c₀) + K_levi * (2 / c₀) * (2 * M₂ / c₀ ^ 2)) (K_levi / c₀ ^ 2) + 1
  have hC_pos : 0 < C_levi := by
    have h1 : 0 ≤ K_levi / c₀ ^ 2 := by positivity
    have h2 : K_levi / c₀ ^ 2 ≤ max (M₃ * (2 / c₀) + K_levi * (2 / c₀) * (2 * M₂ / c₀ ^ 2))
        (K_levi / c₀ ^ 2) := le_max_right _ _
    dsimp only [C_levi]; linarith
  let L : ℝ := C_levi + 2 * C_levi ^ 2 + 1
  let η : ℝ := min (1 / 4) (1 / (4 * L ^ 2 * R₁ ^ 2 + 1))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le : η ≤ 1 / 4 := min_le_left _ _
  have hη_R : 2 * η * L ^ 2 * R₁ ^ 2 ≤ 1 / 2 := by
    have h1 : η ≤ 1 / (4 * L ^ 2 * R₁ ^ 2 + 1) := min_le_right _ _
    have h2 : 2 * η * L ^ 2 * R₁ ^ 2 ≤ 2 * (1 / (4 * L ^ 2 * R₁ ^ 2 + 1)) * L ^ 2 * R₁ ^ 2 := by
      gcongr
    have h3 : 2 * (1 / (4 * L ^ 2 * R₁ ^ 2 + 1)) * L ^ 2 * R₁ ^ 2 ≤ 1 / 2 := by
      rw [mul_one_div, mul_assoc, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
      nlinarith [sq_nonneg (L * R₁)]
    exact h2.trans h3
  let r : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦ -((-ρ z) * Real.exp (-L * ‖z‖ ^ 2)) ^ η
  let W₁ : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | Metric.infDist z (frontier Ω) < δ₁}
  have hW₁_open : IsOpen W₁ :=
    hopen.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  have hr_neg : ∀ z ∈ W₁, r z < 0 := fun z hz ↦ by
    have hρn : ρ z < 0 := (hρ_Ω z (hδ₀_sub (hz.2.le.trans (min_le_left _ _)))).1 hz.1
    exact neg_lt_zero.2 (Real.rpow_pos_of_pos (mul_pos (neg_pos.2 hρn) (Real.exp_pos _)) _)
  have hr_cd : ContDiffOn ℝ 2 r W₁ := fun z hz ↦ by
    have hρn : ρ z < 0 := (hρ_Ω z (hδ₀_sub (hz.2.le.trans (min_le_left _ _)))).1 hz.1
    have harg_pos : 0 < (-ρ z) * Real.exp (-L * ‖z‖ ^ 2) :=
      mul_pos (neg_pos.2 hρn) (Real.exp_pos _)
    have harg_cd : ContDiffAt ℝ 2 (fun w : EuclideanSpace ℂ (Fin n) ↦
        (-ρ w) * Real.exp (-L * ‖w‖ ^ 2)) z :=
      (hρ_cd.contDiffAt.of_le (by simp)).neg.mul
        ((Real.contDiff_exp.contDiffAt.of_le le_top).comp z
          (contDiffAt_const.mul ((contDiff_id.norm_sq ℝ).contDiffAt.of_le le_top)))
    exact ((ContDiffAt.rpow_const_of_ne harg_cd harg_pos.ne').neg).contDiffWithinAt
  have hr_levi : ∀ z ∈ W₁, ∀ v : EuclideanSpace ℂ (Fin n), 0 ≤ (TauCeti.leviForm r z v v).re := by
    intro z hz v
    have hρn : ρ z < 0 := (hρ_Ω z (hδ₀_sub (hz.2.le.trans (min_le_left _ _)))).1 hz.1
    obtain ⟨p, hpfr, _, hxp_le⟩ := dist_to_frontier_le_of_defining_fun hopen hbdd hsm hV_open
      hfr_V hρ_cd hρ_grad hρ_Ω hρ_fr hΩ_R₁ hfr_R₁ hc₀_pos hc₀_le hM₂_pos hfd1_lip hz.1 hz.2.le
    have hlow := re_leviForm_near_frontier_ge hΩ hV_open hfr_V hρ_cd hρ_grad hρ_Ω hρ_fr hc₀_pos
      hc₀_le hM₁_ge hM₂_pos (lt_of_lt_of_le zero_lt_one (le_max_right M₃' 1))
      hfd1_bd hfd2_bd hfd1_lip hfd2_lip (hΩ_R₁ hz.1) (hfr_R₁ hpfr) hpfr
      hρn hxp_le (v := v)
    exact re_leviForm_diederichFornaess_nonneg (hρ_cd.contDiffAt.of_le (by simp)) hρn
      (by simpa [Metric.mem_closedBall, dist_zero_right] using hΩ_R₁ hz.1)
      hC_pos.le rfl hη_pos hη_le hη_R hlow
  -- Bottom-flattening on the compact annulus `A ⊆ W₁`.
  let A : Set (EuclideanSpace ℂ (Fin n)) :=
    {z ∈ closure Ω | δ₁ / 3 ≤ Metric.infDist z (frontier Ω) ∧
      Metric.infDist z (frontier Ω) ≤ 2 * δ₁ / 3}
  have hA_sub_W₁ : A ⊆ W₁ := fun z hz ↦ by
    have hzΩ : z ∈ Ω := by
      have h1 : z ∉ frontier Ω := fun hfr ↦ by
        have hhz := hz.2.1
        rw [Metric.infDist_zero_of_mem hfr] at hhz; linarith [hhz, hδ₁_pos]
      have hcl : closure Ω = Ω ∪ frontier Ω := by
        rw [frontier, hopen.interior_eq]; exact (union_sdiff_cancel subset_closure).symm
      exact (hcl ▸ hz.1).resolve_right h1
    exact ⟨hzΩ, by linarith [hz.2.2, hδ₁_pos]⟩
  have hA_cpt : IsCompact A :=
    (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).of_isClosed_subset
      (isClosed_closure.inter
        ((isClosed_le continuous_const (Metric.continuous_infDist_pt _)).inter
          (isClosed_le (Metric.continuous_infDist_pt _) continuous_const)))
      (fun _ hz ↦ hz.1)
  have hm₀_ex : ∃ m₀ : ℝ, 0 < m₀ ∧ ∀ z ∈ A, r z ≤ -2 * m₀ := by
    by_cases hAne : A.Nonempty
    · obtain ⟨z₀, hz₀A, hz₀max⟩ := hA_cpt.exists_isMaxOn hAne (hr_cd.continuousOn.mono hA_sub_W₁)
      exact ⟨-r z₀ / 2, by linarith [hr_neg z₀ (hA_sub_W₁ hz₀A)], fun z hz ↦ by
        have h : r z ≤ r z₀ := hz₀max hz; linarith⟩
    · exact ⟨1 / 2, by norm_num, fun z hz ↦ absurd ⟨z, hz⟩ hAne⟩
  obtain ⟨m₀, hm₀_pos, hm₀_le⟩ := hm₀_ex
  have htau94_pos : 0 < tauRamp (9 / 4) := tauRamp_pos_of_gt (by norm_num)
  let γ : ℝ → ℝ := fun t ↦ tauRamp (t / m₀ + 9 / 4) / tauRamp (9 / 4) - 1
  have hγ_cd : ContDiff ℝ ∞ γ :=
    ((contDiff_tauRamp.comp ((contDiff_id.div_const m₀).add contDiff_const)).div_const
      (tauRamp (9 / 4))).sub contDiff_const
  have hγ_d1 (t : ℝ) : deriv γ t =
      deriv tauRamp (t / m₀ + 9 / 4) * (m₀⁻¹ / tauRamp (9 / 4)) := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / m₀ + 9 / 4) m₀⁻¹ t := by
      simpa using ((hasDerivAt_id t).div_const m₀).add_const (9 / 4 : ℝ)
    have h2 : HasDerivAt γ (expNegInvGlue (t / m₀ + 9 / 4 - 1 / 4) * m₀⁻¹ / tauRamp (9 / 4)) t :=
      (((hasDerivAt_tauRamp (t / m₀ + 9 / 4)).comp t h1).div_const
        (tauRamp (9 / 4))).sub_const 1
    rw [h2.deriv, deriv_tauRamp]; ring
  have hγ_d1_nn (t : ℝ) : 0 ≤ deriv γ t := by
    rw [hγ_d1]; exact mul_nonneg (deriv_tauRamp_nonneg _) (by positivity)
  have hγ_d2_nn (t : ℝ) : 0 ≤ iteratedDeriv 2 γ t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv γ = fun s ↦ deriv tauRamp (s / m₀ + 9 / 4) * (m₀⁻¹ / tauRamp (9 / 4)) from
        funext hγ_d1]
    have h1 : HasDerivAt (fun s : ℝ ↦ s / m₀ + 9 / 4) m₀⁻¹ t := by
      simpa using ((hasDerivAt_id t).div_const m₀).add_const (9 / 4 : ℝ)
    have hdt_eq : deriv tauRamp = fun s ↦ expNegInvGlue (s - 1 / 4) := funext deriv_tauRamp
    have hdt_diff : DifferentiableAt ℝ (deriv tauRamp) (t / m₀ + 9 / 4) := by
      rw [hdt_eq]
      exact ((expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).of_le
        (by simp : (2 : WithTop ℕ∞) ≤ ∞)).differentiable (by norm_num : (2 : WithTop ℕ∞) ≠ 0) _
    have h2 : HasDerivAt (fun s ↦ deriv tauRamp (s / m₀ + 9 / 4) * (m₀⁻¹ / tauRamp (9 / 4)))
        (deriv (deriv tauRamp) (t / m₀ + 9 / 4) * m₀⁻¹ * (m₀⁻¹ / tauRamp (9 / 4))) t :=
      (hdt_diff.hasDerivAt.comp t h1).mul_const (m₀⁻¹ / tauRamp (9 / 4))
    rw [h2.deriv]
    have hnn2 : 0 ≤ deriv (deriv tauRamp) (t / m₀ + 9 / 4) := by
      simpa [iteratedDeriv_succ, iteratedDeriv_one] using
        iteratedDeriv_two_tauRamp_nonneg (t / m₀ + 9 / 4)
    exact mul_nonneg (mul_nonneg hnn2 (by positivity)) (by positivity)
  have hγ_neg1 : ∀ t ≤ -2 * m₀, γ t = -1 := fun t ht ↦ by
    dsimp only [γ]
    have hle : t / m₀ + 9 / 4 ≤ 1 / 4 := by
      have : t / m₀ ≤ -2 := (div_le_iff₀ hm₀_pos).2 (by linarith)
      linarith
    rw [tauRamp_eq_zero_of_le hle, zero_div, zero_sub]
  have hγ_bounds : ∀ t < 0, -1 ≤ γ t ∧ γ t < 0 := fun t ht ↦ by
    dsimp only [γ]
    refine ⟨by linarith [div_nonneg (tauRamp_nonneg (t / m₀ + 9 / 4)) htau94_pos.le], ?_⟩
    rw [sub_lt_zero, div_lt_one htau94_pos]
    have ha : t / m₀ + 9 / 4 < 9 / 4 := by
      have : t / m₀ < 0 := div_neg_of_neg_of_pos ht hm₀_pos
      linarith
    by_cases hle : t / m₀ + 9 / 4 ≤ 1 / 4
    · rw [tauRamp_eq_zero_of_le hle]; exact htau94_pos
    · push Not at hle
      have hsub : tauRamp (9 / 4) - tauRamp (t / m₀ + 9 / 4) =
          ∫ s in (t / m₀ + 9 / 4)..(9 / 4), expNegInvGlue (s - 1 / 4) :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hasDerivAt_tauRamp s)
          (((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
            (continuous_id.sub continuous_const)).intervalIntegrable _ _)).symm
      have hint_pos : 0 < ∫ s in (t / m₀ + 9 / 4)..(9 / 4), expNegInvGlue (s - 1 / 4) :=
        intervalIntegral.integral_pos ha
          ((expNegInvGlue.contDiff (n := (0 : ℕ))).continuous.comp
            (continuous_id.sub continuous_const)).continuousOn
          (fun s _ ↦ expNegInvGlue.nonneg _)
          ⟨9 / 4, ⟨ha.le, le_rfl⟩, expNegInvGlue.pos_of_pos (by norm_num)⟩
      linarith
  have hγ_zero : γ 0 = 0 := by simp [γ, htau94_pos.ne']
  let r_glued : EuclideanSpace ℂ (Fin n) → ℝ := fun z ↦
    if Metric.infDist z (frontier Ω) ≤ δ₁ / 2 then γ (r z) else -1
  let U_out : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | Metric.infDist z (frontier Ω) < 2 * δ₁ / 3}
  let U_in : Set (EuclideanSpace ℂ (Fin n)) := {z ∈ Ω | δ₁ / 3 < Metric.infDist z (frontier Ω)}
  have hU_out_open : IsOpen U_out :=
    hopen.inter (isOpen_lt (Metric.continuous_infDist_pt _) continuous_const)
  have hU_in_open : IsOpen U_in :=
    hopen.inter (isOpen_lt continuous_const (Metric.continuous_infDist_pt _))
  have hEq_out : Set.EqOn r_glued (γ ∘ r) U_out := fun z hz ↦ by
    dsimp only [r_glued, Function.comp_apply]
    split_ifs with hle
    · rfl
    · push Not at hle
      exact (hγ_neg1 (r z) (hm₀_le z ⟨subset_closure hz.1, by linarith [hδ₁_pos], hz.2.le⟩)).symm
  have hEq_in : Set.EqOn r_glued (fun _ ↦ -1) U_in := fun z hz ↦ by
    dsimp only [r_glued]
    split_ifs with hle
    · exact hγ_neg1 (r z) (hm₀_le z ⟨subset_closure hz.1, hz.2.le, by linarith [hδ₁_pos]⟩)
    · rfl
  refine ⟨r_glued, ?_, ?_, ?_, ?_⟩
  · intro z hz
    by_cases hlt : Metric.infDist z (frontier Ω) < 2 * δ₁ / 3
    · have hcd_γr : ContDiffAt ℝ 2 (γ ∘ r) z :=
        (hγ_cd.contDiffAt.of_le (by simp)).comp z
          (hr_cd.contDiffAt (hW₁_open.mem_nhds ⟨hz, by linarith [hδ₁_pos]⟩))
      exact (hcd_γr.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_out_open.mem_nhds ⟨hz, hlt⟩) hEq_out)).contDiffWithinAt
    · push Not at hlt
      exact (contDiffAt_const.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_in_open.mem_nhds ⟨hz, by linarith [hδ₁_pos]⟩)
          hEq_in)).contDiffWithinAt
  · intro z hz
    dsimp only [r_glued]
    split_ifs with hle
    · exact hγ_bounds (r z) (hr_neg z ⟨hz, by linarith [hδ₁_pos]⟩)
    · norm_num
  · intro z hz v
    by_cases hlt : Metric.infDist z (frontier Ω) < 2 * δ₁ / 3
    · have hzW₁ : z ∈ W₁ := ⟨hz, by linarith [hδ₁_pos]⟩
      rw [TauCeti.leviForm_congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_out_open.mem_nhds ⟨hz, hlt⟩) hEq_out)]
      exact (mul_nonneg (hγ_d1_nn (r z)) (hr_levi z hzW₁ v)).trans
        (TauCeti.le_re_leviForm_scalar_comp_apply_self (hγ_cd.contDiffAt.of_le (by simp))
          (hr_cd.contDiffAt (hW₁_open.mem_nhds hzW₁)) (hγ_d2_nn (r z)) v)
    · push Not at hlt
      rw [TauCeti.leviForm_congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_in_open.mem_nhds ⟨hz, by linarith [hδ₁_pos]⟩) hEq_in)]
      simp
  · intro c hc
    have hnhd : {t : ℝ | -c < γ t} ∈ 𝓝 (0 : ℝ) :=
      hγ_cd.continuous.continuousAt.preimage_mem_nhds
        (isOpen_Ioi.mem_nhds (show -c < γ 0 by rw [hγ_zero]; linarith))
    obtain ⟨t₀, ht₀_pos, ht₀_mem⟩ := Metric.mem_nhds_iff.1 hnhd
    let δ_c : ℝ := min (δ₁ / 2) (t₀ ^ η⁻¹ / (2 * M₁))
    have hδc_pos : 0 < δ_c := lt_min (half_pos hδ₁_pos) (by positivity)
    let K_c : Set (EuclideanSpace ℂ (Fin n)) :=
      {z ∈ closure Ω | δ_c ≤ Metric.infDist z (frontier Ω)}
    have hKc_cpt : IsCompact K_c :=
      (Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure).of_isClosed_subset
        (isClosed_closure.inter (isClosed_le continuous_const (Metric.continuous_infDist_pt _)))
        (fun _ hz ↦ hz.1)
    have hsub_Kc : {z ∈ Ω | r_glued z ≤ -c} ⊆ K_c := fun z ⟨hzΩ, hzr⟩ ↦ by
      refine ⟨subset_closure hzΩ, ?_⟩
      by_contra hlt; push Not at hlt
      have hle_half : Metric.infDist z (frontier Ω) ≤ δ₁ / 2 := hlt.le.trans (min_le_left _ _)
      have hzW₁ : z ∈ W₁ := ⟨hzΩ, by linarith [hδ₁_pos]⟩
      obtain ⟨p, hpfr, hdp⟩ := hK_fr.exists_infDist_eq_dist hfr_ne z
      have hρp0 : ρ p = 0 := (hρ_fr p (hfr_V hpfr)).1 hpfr
      have hneg_ρ : -ρ z ≤ M₁ * Metric.infDist z (frontier Ω) := by
        have h1 : |ρ z| ≤ M₁ * ‖z - p‖ := by
          simpa [hρp0, Real.norm_eq_abs] using hρ_lip z (hΩ_R₁ hzΩ) p (hfr_R₁ hpfr)
        rw [← dist_eq_norm, ← hdp] at h1
        exact (neg_le_abs _).trans h1
      have hL_nn : 0 ≤ L := by nlinarith
      have hexp_le1 : Real.exp (-L * ‖z‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg ‖z‖])
      have hpos_ρ : 0 < -ρ z :=
        neg_pos.2 ((hρ_Ω z (hδ₀_sub (hzW₁.2.le.trans (min_le_left _ _)))).1 hzΩ)
      have harg_lt : (-ρ z) * Real.exp (-L * ‖z‖ ^ 2) < t₀ ^ η⁻¹ := by
        calc (-ρ z) * Real.exp (-L * ‖z‖ ^ 2)
            ≤ (-ρ z) * 1 := mul_le_mul_of_nonneg_left hexp_le1 hpos_ρ.le
          _ = -ρ z := mul_one _
          _ ≤ M₁ * Metric.infDist z (frontier Ω) := hneg_ρ
          _ < M₁ * δ_c := mul_lt_mul_of_pos_left hlt hM₁_pos
          _ ≤ M₁ * (t₀ ^ η⁻¹ / (2 * M₁)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) hM₁_pos.le
          _ = t₀ ^ η⁻¹ / 2 := by field_simp [hM₁_pos.ne']
          _ < t₀ ^ η⁻¹ := half_lt_self (Real.rpow_pos_of_pos ht₀_pos _)
      have hrz_gt : -t₀ < r z := by
        dsimp only [r]
        have hpow : ((-ρ z) * Real.exp (-L * ‖z‖ ^ 2)) ^ η < (t₀ ^ η⁻¹) ^ η :=
          Real.rpow_lt_rpow (mul_nonneg hpos_ρ.le (Real.exp_nonneg _)) harg_lt hη_pos
        rw [← Real.rpow_mul ht₀_pos.le, inv_mul_cancel₀ hη_pos.ne', Real.rpow_one] at hpow
        linarith
      have hγ_gt : -c < γ (r z) := ht₀_mem <| by
        rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨hrz_gt, (hr_neg z hzW₁).trans ht₀_pos⟩
      have hrg_eq : r_glued z = γ (r z) := by simp [r_glued, hle_half]
      linarith
    have hKc_sub_Ω : K_c ⊆ Ω := fun z ⟨hzcl, hge⟩ ↦ by
      have h1 : z ∉ frontier Ω := fun hfr ↦ by
        rw [Metric.infDist_zero_of_mem hfr] at hge; linarith
      have hcl : closure Ω = Ω ∪ frontier Ω := by
        rw [frontier, hopen.interior_eq]; exact (union_sdiff_cancel subset_closure).symm
      exact (hcl ▸ hzcl).resolve_right h1
    have hcont_r : ContinuousOn r_glued Ω := fun z hz ↦ by
      by_cases hlt : Metric.infDist z (frontier Ω) < 2 * δ₁ / 3
      · have hc1 : ContinuousAt (γ ∘ r) z :=
          hγ_cd.continuous.continuousAt.comp
            (hr_cd.continuousOn.continuousAt (hW₁_open.mem_nhds ⟨hz, by linarith [hδ₁_pos]⟩))
        exact (hc1.congr (Filter.eventuallyEq_of_mem (hU_out_open.mem_nhds ⟨hz, hlt⟩)
          hEq_out).symm).continuousWithinAt
      · push Not at hlt
        exact (continuousAt_const.congr (Filter.eventuallyEq_of_mem
          (hU_in_open.mem_nhds ⟨hz, by linarith [hδ₁_pos]⟩) hEq_in).symm).continuousWithinAt
    have hclosed_in_Kc : IsClosed ({z ∈ Ω | r_glued z ≤ -c}) := by
      have heq : {z ∈ Ω | r_glued z ≤ -c} = K_c ∩ {z | r_glued z ≤ -c} := by
        ext z; exact ⟨fun hz ↦ ⟨hsub_Kc hz, hz.2⟩, fun hz ↦ ⟨hKc_sub_Ω hz.1, hz.2⟩⟩
      rw [heq]
      exact (hcont_r.mono hKc_sub_Ω).preimage_isClosed_of_isClosed hKc_cpt.isClosed isClosed_Iic
    exact hKc_cpt.of_isClosed_subset hclosed_in_Kc hsub_Kc

end DiederichFornaessMain

end PaperLib.Complex

module

public import PaperLib.Dynamics.Flow.Fenichel.TubularRetraction
public import TauCeti.Dynamics.Flow.OfLipschitz
public import TauCeti.Dynamics.Flow.Variational

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.ODE.Gronwall.Integrable
import TauCeti.Analysis.ODE.GlobalSolution

/-!
# Cutoff Flow Interface, Linear Model, and $C^1$-Close Flow Estimates

This module provides the specification and analytic building blocks for globally Lipschitz $C^r$
cutoff flows near a normally hyperbolic equilibrium submanifold `M₀` equipped with a $C^\infty$
approximate spectral splitting `S : SmoothFenichelSplitting F M₀ K₀` and a $C^r$ tubular retraction
`T : TubularRetraction S r`.

Specifically, it develops:

1. Time-reversal symmetry (`F ↦ -F`) for splittings, tubular retractions, linear models, and
   `CutoffFlowSpec`.
2. Smooth compactly supported bump functions, nested submanifold neighborhoods, and compact
   symmetric tubular boxes `tubeOpen` and `tubeClosed`.
3. Forward-time local-Lipschitz Grönwall comparison bounds for orbits and linear variational
   equations, together with forward-time $C^0$/$C^1$ flow comparison against the exact vertical
   linear model `linModelVF` / `linModelFlow`.
4. The `CutoffFlowSpec` structure bundling a globally Lipschitz $C^r$ modified vector field, its
   global $C^r$ flow, and uniform $C^0$/$C^1$ proximity bounds to `linModelFlow`.

## Main declarations

* `PaperLib.Dynamics.SmoothFenichelSplitting.neg` and `PaperLib.Dynamics.TubularRetraction.neg`:
  time-reversal symmetry swapping stable and unstable bundles while preserving `Pc` and `π`.
* `PaperLib.Dynamics.exists_contDiff_bump_one_on_compact`: $C^\infty$ compactly supported bump
  equal to `1` on a neighborhood of a compact set inside an open set.
* `PaperLib.Dynamics.exists_compact_nhds_in_submanifold`: nested open neighborhoods
  `K ⊆ U_1 ⊂ closure U_1 ⊆ U_2 ⊂ closure U_2 ⊆ U_M` with `M₀ ∩ closure U_M ⊆ K₀` compact.
* `PaperLib.Dynamics.norm_flowOfLipschitz_sub_curve_le_of_nonneg` and
  `PaperLib.Dynamics.norm_sub_le_of_linear_ode_perturbation_nonneg`: forward-time local-Lipschitz
  Grönwall comparison theorems for orbits and linear variational equations.
* `PaperLib.Dynamics.linModelVF`, `PaperLib.Dynamics.linModelFlow`: exact vertical linear model
  vector field and flow on the tubular neighborhood.
* `PaperLib.Dynamics.CutoffFlowSpec` and `PaperLib.Dynamics.CutoffFlowSpec.neg`: bundled
  specification for a globally Lipschitz $C^r$ cutoff flow with uniform $C^1$ proximity to
  `linModelFlow` and its time-reversal symmetry.
* `PaperLib.Dynamics.forward_flow_estimates`: forward-time $C^0$ and variational $C^1$ comparison
  between a globally Lipschitz $C^1$ flow and `linModelFlow`.

## References

* N. Fenichel, *Geometric singular perturbation theory for ordinary differential equations*,
  J. Differential Equations **31** (1979), 53–98, §IV–V, Theorem 9.1.
* C. Kuehn, *Multiple Time Scale Dynamics*, Applied Mathematical Sciences **191**,
  Springer, 2015, Chapter 3, Theorem 3.1.4.
-/

public section

namespace PaperLib.Dynamics

open Set Filter Topology Metric ContinuousLinearMap MeasureTheory
open scoped NNReal

/-! ### Time-Reversal Symmetry for Splittings and Tubular Retractions -/

section TimeReversal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Time-reversed Fenichel splitting for `-F`: swaps `Ps` and `Pu`, negates `A₀`, and preserves
`W`, `Pc`, `Kh`, `α`, and `exactPc`. -/
noncomputable def SmoothFenichelSplitting.neg {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) :
    SmoothFenichelSplitting (-F) M₀ K₀ where
  W := S.W
  isOpen_W := S.isOpen_W
  K₀_subset_W := S.K₀_subset_W
  Pc := S.Pc
  Ps := S.Pu
  Pu := S.Ps
  A₀ := fun x ↦ -S.A₀ x
  contDiff_Pc := S.contDiff_Pc
  contDiff_Ps := S.contDiff_Pu
  contDiff_Pu := S.contDiff_Ps
  contDiff_A₀ := S.contDiff_A₀.neg
  idem_Pc := S.idem_Pc
  idem_Ps := S.idem_Pu
  idem_Pu := S.idem_Ps
  mul_Pc_Ps := S.mul_Pc_Pu
  mul_Ps_Pc := S.mul_Pu_Pc
  mul_Pc_Pu := S.mul_Pc_Ps
  mul_Pu_Pc := S.mul_Ps_Pc
  mul_Ps_Pu := S.mul_Pu_Ps
  mul_Pu_Ps := S.mul_Ps_Pu
  sum_projs x hx := by
    have h := S.sum_projs x hx
    abel_nf at h ⊢
    exact h
  A₀_mul_Pc x hx := by rw [neg_mul, S.A₀_mul_Pc x hx, neg_zero]
  Pc_mul_A₀ x hx := by rw [mul_neg, S.Pc_mul_A₀ x hx, neg_zero]
  comm_A₀_Ps x hx := (S.comm_A₀_Pu x hx).neg_left
  comm_A₀_Pu x hx := (S.comm_A₀_Ps x hx).neg_left
  Kh := S.Kh
  α := S.α
  Kh_pos := S.Kh_pos
  α_pos := S.α_pos
  decay_s x hx t ht v := by
    have h := S.decay_u x hx (-t) (by linarith) v
    simpa [smul_neg, neg_smul, mul_neg, neg_mul] using h
  decay_u x hx t ht v := by
    have h := S.decay_s x hx (-t) (by linarith) v
    simpa [smul_neg, neg_smul, mul_neg, neg_mul] using h
  tol := S.tol
  tol_pos := S.tol_pos
  exactPc := S.exactPc
  exact_Pc_idem := S.exact_Pc_idem
  exact_Pc_range := S.exact_Pc_range
  exact_Pc_close := S.exact_Pc_close
  exact_Pc_invertible := S.exact_Pc_invertible
  A₀_close x hx := by
    rw [fderiv_neg, sub_neg_eq_add, neg_add_eq_sub, norm_sub_rev]
    exact S.A₀_close x hx

/-- A tubular retraction for `S` is tautologically a tubular retraction for `S.neg`, since
`TubularRetraction` depends only on `S.W` and `S.Pc`. -/
def TubularRetraction.neg {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) :
    TubularRetraction S.neg r where
  V := T.V
  isOpen_V := T.isOpen_V
  V_subset_W := T.V_subset_W
  U₀ := T.U₀
  isOpen_U₀ := T.isOpen_U₀
  K₀_subset_U₀ := T.K₀_subset_U₀
  U₀_subset_V := T.U₀_subset_V
  δ := T.δ
  δ_pos := T.δ_pos
  π := T.π
  contDiff_π := T.contDiff_π
  mapsTo_M₀ := T.mapsTo_M₀
  proj_eq_zero := T.proj_eq_zero
  idem_on_M₀ := T.idem_on_M₀
  retract_fiber := T.retract_fiber

@[simp] theorem SmoothFenichelSplitting.neg_W {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) : S.neg.W = S.W := by rfl

@[simp] theorem SmoothFenichelSplitting.neg_Pc {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) : S.neg.Pc = S.Pc := by rfl

@[simp] theorem SmoothFenichelSplitting.neg_Ps {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) : S.neg.Ps = S.Pu := by rfl

@[simp] theorem SmoothFenichelSplitting.neg_Pu {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) : S.neg.Pu = S.Ps := by rfl

@[simp] theorem SmoothFenichelSplitting.neg_A₀ {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) (x : E) : S.neg.A₀ x = -S.A₀ x := by rfl

@[simp] theorem SmoothFenichelSplitting.neg_Kh {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) : S.neg.Kh = S.Kh := by rfl

@[simp] theorem SmoothFenichelSplitting.neg_α {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) : S.neg.α = S.α := by rfl

@[simp] theorem SmoothFenichelSplitting.neg_tol {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) : S.neg.tol = S.tol := by rfl

@[simp] theorem TubularRetraction.neg_V {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) :
    T.neg.V = T.V := by rfl

@[simp] theorem TubularRetraction.neg_U₀ {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) :
    T.neg.U₀ = T.U₀ := by rfl

@[simp] theorem TubularRetraction.neg_δ {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) :
    T.neg.δ = T.δ := by rfl

@[simp] theorem TubularRetraction.neg_π {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) :
    T.neg.π = T.π := by rfl

end TimeReversal

/-! ### Smooth Bump Functions and Nested Submanifold Neighborhoods -/

section SmoothBumps

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- For a compact set `A` inside an open set `U` in a finite-dimensional real normed space,
there exists a $C^\infty$ compactly supported bump function `χ : E → ℝ` with values in `[0, 1]`,
equal to `1` on an open neighborhood `W ⊇ A`, and `tsupport χ ⊆ U`. -/
theorem exists_contDiff_bump_one_on_compact {A U : Set E} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ⊆ U) :
    ∃ χ : E → ℝ, ContDiff ℝ (⊤ : ℕ∞) χ ∧ (∀ x, χ x ∈ Icc (0 : ℝ) 1) ∧
      (∃ W : Set E, IsOpen W ∧ A ⊆ W ∧ ∀ x ∈ W, χ x = 1) ∧
      tsupport χ ⊆ U ∧ IsCompact (tsupport χ) := by
  classical
  have hrad : ∀ x : A, ∃ r : ℝ, 0 < r ∧ closedBall x.val r ⊆ U := fun x ↦ by
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hU x.val (hAU x.property)
    exact ⟨r / 2, half_pos hr, closedBall_subset_ball (half_lt_self hr) |>.trans hsub⟩
  choose rx hrx_pos hrx_sub using hrad
  obtain ⟨s, hs_cov⟩ := hA.elim_finite_subcover (fun x : A ↦ ball x.val (rx x / 2))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hrx_pos _))⟩)
  let c : A → ContDiffBump (0 : E) := fun i ↦
    { rIn := rx i / 2
      rOut := rx i
      rIn_pos := half_pos (hrx_pos i)
      rIn_lt_rOut := half_lt_self (hrx_pos i) }
  let fi : A → E → ℝ := fun i y ↦ c i (y - i.val)
  have hfi_cd : ∀ i : A, ContDiff ℝ (⊤ : ℕ∞) (fi i) := fun i ↦
    (c i).contDiff.comp (contDiff_id.sub contDiff_const)
  have hfi_mem : ∀ i : A, ∀ y : E, fi i y ∈ Icc (0 : ℝ) 1 := fun i y ↦
    ⟨(c i).nonneg, (c i).le_one⟩
  let χ : E → ℝ := fun y ↦ 1 - ∏ i ∈ s, (1 - fi i y)
  have hprod_cd : ContDiff ℝ (⊤ : ℕ∞) (fun y ↦ ∏ i ∈ s, (1 - fi i y)) := by
    have h := Finset.prod_induction (s := s) (f := fun i y ↦ 1 - fi i y)
      (p := fun g : E → ℝ ↦ ContDiff ℝ (⊤ : ℕ∞) g)
      (fun _ _ ha hb ↦ ha.mul hb) contDiff_const
      (fun i _ ↦ contDiff_const.sub (hfi_cd i))
    convert h using 1
    ext y
    simp [Finset.prod_apply]
  have hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ := contDiff_const.sub hprod_cd
  have hχ_mem : ∀ y, χ y ∈ Icc (0 : ℝ) 1 := fun y ↦ by
    have hprod_mem : (∏ i ∈ s, (1 - fi i y)) ∈ Icc (0 : ℝ) 1 := by
      refine Finset.prod_induction (s := s) (f := fun i ↦ 1 - fi i y)
        (p := fun a : ℝ ↦ a ∈ Icc (0 : ℝ) 1)
        (fun a b ha hb ↦ ⟨mul_nonneg ha.1 hb.1, by nlinarith [ha.1, ha.2, hb.1, hb.2]⟩)
        ⟨zero_le_one, le_rfl⟩
        (fun i _ ↦ ⟨sub_nonneg.mpr (hfi_mem i y).2, by linarith [(hfi_mem i y).1]⟩)
    exact ⟨by linarith [hprod_mem.2], by linarith [hprod_mem.1]⟩
  let W : Set E := ⋃ i ∈ s, ball i.val (rx i / 2)
  have hW_open : IsOpen W := isOpen_biUnion fun _ _ ↦ isOpen_ball
  have hW_one : ∀ y ∈ W, χ y = 1 := by
    intro y hy
    obtain ⟨i, his, hyi⟩ := mem_iUnion₂.mp hy
    have hfi1 : fi i y = 1 := by
      apply (c i).one_of_mem_closedBall
      change dist (y - i.val) 0 ≤ rx i / 2
      rw [dist_zero_right, ← dist_eq_norm]
      exact hyi.le
    have hprod0 : ∏ j ∈ s, (1 - fi j y) = 0 :=
      Finset.prod_eq_zero his (by rw [hfi1, sub_self])
    simp [χ, hprod0]
  let K_supp : Set E := ⋃ i ∈ s, closedBall i.val (rx i)
  have hK_supp_comp : IsCompact K_supp := s.isCompact_biUnion fun i _ ↦ isCompact_closedBall _ _
  have hK_supp_sub : K_supp ⊆ U := iUnion₂_subset fun i _ ↦ hrx_sub i
  have hsupp_sub : Function.support χ ⊆ K_supp := by
    intro y hy
    by_contra hnot
    have hprod1 : ∏ i ∈ s, (1 - fi i y) = 1 := by
      refine Finset.prod_eq_one fun i his ↦ ?_
      have hy_out : rx i ≤ dist (y - i.val) 0 := by
        rw [dist_zero_right, ← dist_eq_norm]
        by_contra hlt
        push Not at hlt
        exact hnot (mem_iUnion₂.mpr ⟨i, his, hlt.le⟩)
      have hfi0 : fi i y = 0 := (c i).zero_of_le_dist hy_out
      rw [hfi0, sub_zero]
    have hχ0 : χ y = 0 := by simp [χ, hprod1]
    exact hy hχ0
  have htsupp_sub : tsupport χ ⊆ K_supp :=
    hK_supp_comp.isClosed.closure_subset_iff.mpr hsupp_sub
  exact ⟨χ, hχ_cd, hχ_mem, ⟨W, hW_open, hs_cov, hW_one⟩,
    htsupp_sub.trans hK_supp_sub, hK_supp_comp.of_isClosed_subset isClosed_closure htsupp_sub⟩

omit [FiniteDimensional ℝ E] in
/-- A globally `C^1` map with compact support on a finite-dimensional real normed space is
globally Lipschitz. -/
theorem lipschitzWith_of_contDiff_hasCompactSupport {f : E → E} (hf : ContDiff ℝ 1 f)
    (hsupp : HasCompactSupport f) :
    ∃ K : ℝ≥0, LipschitzWith K f := by
  have hcont : Continuous (fun x ↦ ‖fderiv ℝ f x‖) :=
    (hf.continuous_fderiv one_ne_zero).norm
  have hbd : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : E, ‖fderiv ℝ f x‖ ≤ C := by
    rcases (tsupport f).eq_empty_or_nonempty with hemp | hne
    · refine ⟨0, le_rfl, fun x ↦ ?_⟩
      have hev : f =ᶠ[𝓝 x] (fun _ ↦ (0 : E)) := by
        have hnot : x ∉ tsupport f := by simp [hemp]
        exact notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
    · obtain ⟨x₀, _, hx₀⟩ := hsupp.exists_isMaxOn hne hcont.continuousOn
      refine ⟨‖fderiv ℝ f x₀‖, norm_nonneg _, fun x ↦ ?_⟩
      by_cases hx : x ∈ tsupport f
      · exact hx₀ hx
      · have hev : f =ᶠ[𝓝 x] (fun _ ↦ (0 : E)) := notMem_tsupport_iff_eventuallyEq.mp hx
        rw [hev.fderiv_eq, fderiv_const_apply, norm_zero]
        exact norm_nonneg _
  obtain ⟨C, hC0, hC⟩ := hbd
  refine ⟨⟨C, hC0⟩, lipschitzWith_of_nnNorm_fderiv_le (hf.differentiable one_ne_zero)
    (fun x ↦ by exact_mod_cast hC x)⟩

/-- Given a compact subset `K` of a `C^r` submanifold `M₀` inside an open set `U`, construct
nested open neighborhoods `K ⊆ U_1 ⊂ closure U_1 ⊆ U_2 ⊂ closure U_2 ⊆ U_M` with
`closure U_M ⊆ U` compact and a compact subset `K₀ ⊆ M₀ ∩ U` containing `M₀ ∩ closure U_M`. -/
theorem exists_compact_nhds_in_submanifold {M₀ K U : Set E} {d r : ℕ}
    (hM₀ : _root_.Dynamics.IsCkSubmanifold r Set.univ M₀ d)
    (hK : IsCompact K) (hKM₀ : K ⊆ M₀) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ (K₀ U₁ U₂ U_M : Set E),
      IsCompact K₀ ∧ K₀ ⊆ M₀ ∩ U ∧
      IsOpen U₁ ∧ K ⊆ U₁ ∧
      IsOpen U₂ ∧ closure U₁ ⊆ U₂ ∧
      IsOpen U_M ∧ closure U₂ ⊆ U_M ∧
      IsCompact (closure U_M) ∧ closure U_M ⊆ U ∧
      M₀ ∩ closure U_M ⊆ K₀ := by
  classical
  have hloc : ∀ x : K, ∃ s : ℝ, 0 < s ∧ closedBall x.val s ⊆ U ∧
      IsCompact (M₀ ∩ closedBall x.val s) := by
    intro x
    obtain ⟨c⟩ := hM₀.2.2 x.val (hKM₀ x.property)
    obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.isOpen_iff.mp c.isOpen_U (0 : Fin d → ℝ) c.zero_mem_U
    have hcbU : closedBall (0 : Fin d → ℝ) (r₀ / 2) ⊆ c.U :=
      (closedBall_subset_ball (half_lt_self hr₀)).trans hr₀_sub
    have hψ_at : ContinuousAt c.ψ x.val :=
      c.contDiffOn_ψ.continuousOn.continuousAt (c.isOpen_W.mem_nhds c.center_mem_W)
    have hev : ∀ᶠ y in 𝓝 x.val,
        y ∈ c.W ∩ U ∧ c.ψ y ∈ closedBall (0 : Fin d → ℝ) (r₀ / 2) := by
      filter_upwards [(c.isOpen_W.inter hU).mem_nhds ⟨c.center_mem_W, hKU x.property⟩,
        hψ_at.eventually (by rw [c.ψ_center]; exact closedBall_mem_nhds 0 (half_pos hr₀))]
        with y hy1 hy2
      exact ⟨hy1, hy2⟩
    obtain ⟨s₀, hs₀, hs₀_sub⟩ := Metric.eventually_nhds_iff.mp hev
    let s : ℝ := s₀ / 2
    have hs : 0 < s := half_pos hs₀
    have hcb_prop : ∀ y ∈ closedBall x.val s,
        y ∈ c.W ∩ U ∧ c.ψ y ∈ closedBall (0 : Fin d → ℝ) (r₀ / 2) :=
      fun y hy ↦ hs₀_sub (lt_of_le_of_lt hy (half_lt_self hs₀))
    have heq : M₀ ∩ closedBall x.val s =
        (c.φ '' closedBall (0 : Fin d → ℝ) (r₀ / 2)) ∩ closedBall x.val s := by
      ext y
      refine ⟨fun ⟨hyM, hyb⟩ ↦ ?_, fun ⟨⟨u, hu, huy⟩, hyb⟩ ↦ ?_⟩
      · refine ⟨⟨c.ψ y, (hcb_prop y hyb).2, c.right_inv y ⟨hyM, (hcb_prop y hyb).1.1⟩⟩, hyb⟩
      · have hmem : y ∈ c.φ '' c.U := ⟨u, hcbU hu, huy⟩
        rw [c.image_φ] at hmem
        exact ⟨hmem.1, hyb⟩
    have himg_comp : IsCompact (c.φ '' closedBall (0 : Fin d → ℝ) (r₀ / 2)) :=
      (isCompact_closedBall (0 : Fin d → ℝ) (r₀ / 2)).image_of_continuousOn
        (c.contDiffOn_φ.continuousOn.mono hcbU)
    refine ⟨s, hs, fun y hy ↦ (hcb_prop y hy).1.2, ?_⟩
    rw [heq]
    exact himg_comp.inter_right isClosed_closedBall
  choose sx hsx_pos hsx_U hsx_comp using hloc
  obtain ⟨I, hI_cov⟩ := hK.elim_finite_subcover (fun x : K ↦ ball x.val (sx x / 4))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (by linarith [hsx_pos ⟨x, hx⟩])⟩)
  let U₁ : Set E := ⋃ i ∈ I, ball i.val (sx i / 4)
  let U₂ : Set E := ⋃ i ∈ I, ball i.val (sx i / 2)
  let U_M : Set E := ⋃ i ∈ I, ball i.val (3 * sx i / 4)
  let K₀ : Set E := ⋃ i ∈ I, M₀ ∩ closedBall i.val (sx i)
  have hcl_sub : ∀ (a : K → ℝ), closure (⋃ i ∈ I, ball i.val (a i)) ⊆
      ⋃ i ∈ I, closedBall i.val (a i) := fun a ↦ by
    refine (isClosed_biUnion_finset fun _ _ ↦ isClosed_closedBall).closure_subset_iff.mpr ?_
    exact iUnion₂_mono fun _ _ ↦ ball_subset_closedBall
  have hclU₁ : closure U₁ ⊆ U₂ := (hcl_sub (fun i ↦ sx i / 4)).trans
    (iUnion₂_mono fun i _ ↦ closedBall_subset_ball (by linarith [hsx_pos i]))
  have hclU₂ : closure U₂ ⊆ U_M := (hcl_sub (fun i ↦ sx i / 2)).trans
    (iUnion₂_mono fun i _ ↦ closedBall_subset_ball (by linarith [hsx_pos i]))
  have hclUM_cb : closure U_M ⊆ ⋃ i ∈ I, closedBall i.val (sx i) :=
    (hcl_sub (fun i ↦ 3 * sx i / 4)).trans
      (iUnion₂_mono fun i _ ↦ closedBall_subset_closedBall (by linarith [hsx_pos i]))
  have hcb_comp : IsCompact (⋃ i ∈ I, closedBall i.val (sx i)) :=
    I.isCompact_biUnion fun _ _ ↦ isCompact_closedBall _ _
  refine ⟨K₀, U₁, U₂, U_M, I.isCompact_biUnion fun i _ ↦ hsx_comp i,
    iUnion₂_subset fun i _ y hy ↦ ⟨hy.1, hsx_U i hy.2⟩,
    isOpen_biUnion fun _ _ ↦ isOpen_ball, hI_cov,
    isOpen_biUnion fun _ _ ↦ isOpen_ball, hclU₁,
    isOpen_biUnion fun _ _ ↦ isOpen_ball, hclU₂,
    hcb_comp.of_isClosed_subset isClosed_closure hclUM_cb,
    hclUM_cb.trans (iUnion₂_subset fun i _ ↦ hsx_U i),
    fun y ⟨hyM, hycl⟩ ↦ ?_⟩
  obtain ⟨i, hi, hyb⟩ := mem_iUnion₂.mp (hclUM_cb hycl)
  exact mem_iUnion₂.mpr ⟨i, hi, hyM, hyb⟩

end SmoothBumps

/-! ### Local-Lipschitz Grönwall Comparison for Flows and Variational Equations -/

section LocalGronwall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Local-Lipschitz Grönwall comparison for forward time `0 ≤ t`**: if `γ₀` stays inside an open
set `U_out` with buffer `r_buf` where `‖fderiv ℝ v‖ ≤ K_loc`, and `‖v (γ₀ s) - v₀ s‖ ≤ δ₀` with
`δ₀ * t * exp (K_loc * t) < r_buf`, then the flow of `v` stays inside `closedBall (γ₀ s) r_buf`
and satisfies `‖flowOfLipschitz v hv s y₀ - γ₀ s‖ ≤ δ₀ * s * exp (K_loc * s)` on `[0, t]`. -/
theorem norm_flowOfLipschitz_sub_curve_le_of_nonneg
    {v : E → E} {globLip : ℝ≥0} (hv : LipschitzWith globLip v)
    {U_out : Set E} (hU_out : IsOpen U_out) (hv_cd : ContDiffOn ℝ 1 v U_out)
    {K_loc δ₀ r_buf t : ℝ} (hK_loc : 0 ≤ K_loc) (hδ₀ : 0 ≤ δ₀) (hr_buf : 0 < r_buf)
    (ht : 0 ≤ t)
    (hv_bd : ∀ y ∈ U_out, ‖fderiv ℝ v y‖ ≤ K_loc)
    {y₀ : E} {γ₀ v₀ : ℝ → E} (hγ₀_0 : γ₀ 0 = y₀)
    (hγ₀_d : ∀ s ∈ Icc 0 t, HasDerivAt γ₀ (v₀ s) s)
    (hv₀_cont : ContinuousOn v₀ (Icc 0 t))
    (hbuf : ∀ s ∈ Icc 0 t, closedBall (γ₀ s) r_buf ⊆ U_out)
    (hdiff : ∀ s ∈ Icc 0 t, ‖v (γ₀ s) - v₀ s‖ ≤ δ₀)
    (hsmall : δ₀ * t * Real.exp (K_loc * t) < r_buf) :
    ∀ s ∈ Icc 0 t,
      TauCeti.flowOfLipschitz v hv s y₀ ∈ closedBall (γ₀ s) r_buf ∧
      ‖TauCeti.flowOfLipschitz v hv s y₀ - γ₀ s‖ ≤ δ₀ * s * Real.exp (K_loc * s) := by
  let φ : ℝ → E := fun s ↦ TauCeti.flowOfLipschitz v hv s y₀
  have hφ_cont : Continuous φ :=
    (TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const
  have hγ₀_cont : ContinuousOn γ₀ (Icc 0 t) :=
    fun s hs ↦ (hγ₀_d s hs).continuousAt.continuousWithinAt
  have hgr_on : ∀ τ ∈ Icc 0 t, (∀ σ ∈ Icc 0 τ, ‖φ σ - γ₀ σ‖ ≤ r_buf) →
      ∀ σ ∈ Icc 0 τ, ‖φ σ - γ₀ σ‖ ≤ δ₀ * τ * Real.exp (K_loc * σ) := by
    intro τ hτ hin
    have hsub_cont : ContinuousOn (fun σ ↦ ‖φ σ - γ₀ σ‖) (Icc 0 τ) :=
      ((hφ_cont.continuousOn.mono (Icc_subset_Icc_right hτ.2)).sub
        (hγ₀_cont.mono (Icc_subset_Icc_right hτ.2))).norm
    have hle : ∀ σ ∈ Icc 0 τ,
        ‖φ σ - γ₀ σ‖ ≤ δ₀ * τ + K_loc * ∫ s in (0 : ℝ)..σ, ‖φ s - γ₀ s‖ := by
      intro σ hσ
      have hσ_t : σ ∈ Icc 0 t := ⟨hσ.1, hσ.2.trans hτ.2⟩
      have hI_sub : Icc 0 σ ⊆ Icc 0 t := Icc_subset_Icc_right hσ_t.2
      have hderiv_sub : ∀ s ∈ uIcc 0 σ,
          HasDerivAt (fun r ↦ φ r - γ₀ r) (v (φ s) - v₀ s) s := fun s hs ↦ by
        rw [uIcc_of_le hσ.1] at hs
        exact (TauCeti.hasDerivAt_flowOfLipschitz hv y₀ s).sub (hγ₀_d s (hI_sub hs))
      have hint_sub : IntervalIntegrable (fun s ↦ v (φ s) - v₀ s) volume 0 σ := by
        have hcont : ContinuousOn (fun s ↦ v (φ s) - v₀ s) (uIcc 0 σ) := by
          rw [uIcc_of_le hσ.1]
          exact (hv.continuous.comp hφ_cont).continuousOn.sub (hv₀_cont.mono hI_sub)
        exact hcont.intervalIntegrable
      have hftc : φ σ - γ₀ σ = ∫ s in (0 : ℝ)..σ, (v (φ s) - v₀ s) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sub hint_sub
        have h0 : φ 0 - γ₀ 0 = 0 := by simp [φ, hγ₀_0]
        rw [h, h0, sub_zero]
      have hpt : ∀ s ∈ Icc 0 σ, ‖v (φ s) - v₀ s‖ ≤ δ₀ + K_loc * ‖φ s - γ₀ s‖ := fun s hs ↦ by
        have hs_τ : s ∈ Icc 0 τ := ⟨hs.1, hs.2.trans hσ.2⟩
        have hs_t : s ∈ Icc 0 t := ⟨hs.1, hs.2.trans hσ_t.2⟩
        have hcb_sub : closedBall (γ₀ s) r_buf ⊆ U_out := hbuf s hs_t
        have hv_lip : ‖v (φ s) - v (γ₀ s)‖ ≤ K_loc * ‖φ s - γ₀ s‖ := by
          have hconv := convex_closedBall (γ₀ s) r_buf
          have h := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
            (f := v) (f' := fderiv ℝ v)
            (fun z hz ↦ ((hv_cd.contDiffAt (hU_out.mem_nhds (hcb_sub hz))).differentiableAt
              one_ne_zero).hasFDerivAt.hasFDerivWithinAt)
            (fun z hz ↦ hv_bd z (hcb_sub hz))
            (mem_closedBall_self hr_buf.le)
            (by simpa [mem_closedBall, dist_eq_norm] using hin s hs_τ)
          exact h
        calc
          ‖v (φ s) - v₀ s‖ = ‖(v (φ s) - v (γ₀ s)) + (v (γ₀ s) - v₀ s)‖ := by abel_nf
          _ ≤ ‖v (φ s) - v (γ₀ s)‖ + ‖v (γ₀ s) - v₀ s‖ := norm_add_le _ _
          _ ≤ K_loc * ‖φ s - γ₀ s‖ + δ₀ := add_le_add hv_lip (hdiff s hs_t)
          _ = δ₀ + K_loc * ‖φ s - γ₀ s‖ := add_comm _ _
      have hint_mul : IntervalIntegrable (fun s ↦ K_loc * ‖φ s - γ₀ s‖) volume 0 σ :=
        (continuousOn_const.mul
          (hsub_cont.mono (Icc_subset_Icc_right hσ.2))).intervalIntegrable_of_Icc hσ.1
      calc
        ‖φ σ - γ₀ σ‖ = ‖∫ s in (0 : ℝ)..σ, (v (φ s) - v₀ s)‖ := congrArg norm hftc
        _ ≤ ∫ s in (0 : ℝ)..σ, ‖v (φ s) - v₀ s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hσ.1
        _ ≤ ∫ s in (0 : ℝ)..σ, (δ₀ + K_loc * ‖φ s - γ₀ s‖) :=
          intervalIntegral.integral_mono_on hσ.1 hint_sub.norm
            (intervalIntegrable_const.add hint_mul) hpt
        _ = δ₀ * σ + K_loc * ∫ s in (0 : ℝ)..σ, ‖φ s - γ₀ s‖ := by
          rw [intervalIntegral.integral_add intervalIntegrable_const hint_mul,
            intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm σ δ₀,
            intervalIntegral.integral_const_mul]
        _ ≤ δ₀ * τ + K_loc * ∫ s in (0 : ℝ)..σ, ‖φ s - γ₀ s‖ := by
          gcongr
          exact hσ.2
    intro σ hσ
    simpa [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral
      hsub_cont.integrableOn_Icc hK_loc (ae_restrict_of_forall_mem measurableSet_Icc hle)
      hσ (hle σ hσ)
  have hin_all : ∀ s ∈ Icc 0 t, ‖φ s - γ₀ s‖ ≤ r_buf := by
    by_contra hnot
    push Not at hnot
    let Bad : Set ℝ := {s ∈ Icc 0 t | r_buf ≤ ‖φ s - γ₀ s‖}
    have hBad_ne : Bad.Nonempty := by
      obtain ⟨s, hs, hgt⟩ := hnot
      exact ⟨s, hs, hgt.le⟩
    have hBad_bdd : BddBelow Bad := ⟨0, fun _ h ↦ h.1.1⟩
    let sStar : ℝ := sInf Bad
    have hBad_closed : IsClosed Bad := by
      have hcont : ContinuousOn (fun s ↦ ‖φ s - γ₀ s‖) (Icc 0 t) :=
        (hφ_cont.continuousOn.sub hγ₀_cont).norm
      have hpre := hcont.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := r_buf))
      simpa [Bad, Set.inter_def, Set.mem_Ici] using hpre
    have hsStar_mem : sStar ∈ Bad := hBad_closed.csInf_mem hBad_ne hBad_bdd
    have hin_sStar : ∀ σ ∈ Icc 0 sStar, ‖φ σ - γ₀ σ‖ ≤ r_buf := fun σ hσ ↦ by
      by_cases hlt : σ < sStar
      · by_contra hgt
        push Not at hgt
        have hmem : σ ∈ Bad := ⟨⟨hσ.1, hσ.2.trans hsStar_mem.1.2⟩, hgt.le⟩
        exact not_lt_of_ge (csInf_le hBad_bdd hmem) hlt
      · have heq : σ = sStar := le_antisymm hσ.2 (not_lt.mp hlt)
        rw [heq]
        by_contra hgt
        push Not at hgt
        have hsStar_pos : 0 < sStar := by
          rcases hsStar_mem.1.1.eq_or_lt with h0 | hpos
          · exfalso
            have hnorm0 : ‖φ sStar - γ₀ sStar‖ = 0 := by rw [← h0]; simp [φ, hγ₀_0]
            linarith [hsStar_mem.2]
          · exact hpos
        have hcont_at : ContinuousWithinAt (fun s ↦ ‖φ s - γ₀ s‖) (Icc 0 t) sStar :=
          ((hφ_cont.continuousOn.sub hγ₀_cont).norm) sStar hsStar_mem.1
        obtain ⟨δc, hδc, hδc_sub⟩ := Metric.eventually_nhds_iff.mp
          (eventually_nhdsWithin_iff.mp (hcont_at.eventually (lt_mem_nhds hgt)))
        let σ₀ : ℝ := max 0 (sStar - δc / 2)
        have hσ₀_lt : σ₀ < sStar := max_lt hsStar_pos (by linarith)
        have hσ₀_Icc : σ₀ ∈ Icc 0 t := ⟨le_max_left _ _, hσ₀_lt.le.trans hsStar_mem.1.2⟩
        have hσ₀_dist : dist σ₀ sStar < δc := by
          rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hσ₀_lt)]
          have : sStar - δc / 2 ≤ σ₀ := le_max_right _ _
          linarith
        have hσ₀_gt : r_buf < ‖φ σ₀ - γ₀ σ₀‖ := hδc_sub hσ₀_dist hσ₀_Icc
        exact not_lt_of_ge (csInf_le hBad_bdd ⟨hσ₀_Icc, hσ₀_gt.le⟩) hσ₀_lt
    have hbd := hgr_on sStar hsStar_mem.1 hin_sStar sStar ⟨hsStar_mem.1.1, le_rfl⟩
    have hlt_buf : δ₀ * sStar * Real.exp (K_loc * sStar) < r_buf := by
      calc
        δ₀ * sStar * Real.exp (K_loc * sStar)
            ≤ δ₀ * t * Real.exp (K_loc * t) := by
              gcongr
              · exact hsStar_mem.1.2
              · exact hsStar_mem.1.2
        _ < r_buf := hsmall
    linarith [hsStar_mem.2]
  intro s hs
  refine ⟨?_, hgr_on s hs (fun σ hσ ↦ hin_all σ ⟨hσ.1, hσ.2.trans hs.2⟩) s ⟨hs.1, le_rfl⟩⟩
  rw [mem_closedBall, dist_eq_norm]
  exact hin_all s hs

/-- **Linear variational Grönwall comparison**: if `Z, Z₀ : ℝ → (E →L[ℝ] E)` solve
`Z' = A ∘L Z` and `Z₀' = A₀ ∘L Z₀` on `[0, t]` with `Z 0 = Z₀ 0`, `‖A‖ ≤ K_loc`, `‖Z₀‖ ≤ C₀`,
and `‖A - A₀‖ ≤ δ₁`, then `‖Z s - Z₀ s‖ ≤ δ₁ * C₀ * s * exp (K_loc * s)` on `[0, t]`. -/
theorem norm_sub_le_of_linear_ode_perturbation_nonneg
    {Z Z₀ A A₀ : ℝ → (E →L[ℝ] E)} {K_loc C₀ δ₁ t : ℝ}
    (hK_loc : 0 ≤ K_loc) (hC₀ : 0 ≤ C₀) (hδ₁ : 0 ≤ δ₁) (_ht : 0 ≤ t)
    (h0 : Z 0 = Z₀ 0)
    (hZ_d : ∀ s ∈ Icc 0 t, HasDerivAt Z (A s ∘L Z s) s)
    (hZ₀_d : ∀ s ∈ Icc 0 t, HasDerivAt Z₀ (A₀ s ∘L Z₀ s) s)
    (hA_cont : ContinuousOn A (Icc 0 t)) (hA₀_cont : ContinuousOn A₀ (Icc 0 t))
    (hA_bd : ∀ s ∈ Icc 0 t, ‖A s‖ ≤ K_loc)
    (hZ₀_bd : ∀ s ∈ Icc 0 t, ‖Z₀ s‖ ≤ C₀)
    (hdiff : ∀ s ∈ Icc 0 t, ‖A s - A₀ s‖ ≤ δ₁) :
    ∀ s ∈ Icc 0 t, ‖Z s - Z₀ s‖ ≤ δ₁ * C₀ * s * Real.exp (K_loc * s) := by
  have hZ_cont : ContinuousOn Z (Icc 0 t) :=
    fun s hs ↦ (hZ_d s hs).continuousAt.continuousWithinAt
  have hZ₀_cont : ContinuousOn Z₀ (Icc 0 t) :=
    fun s hs ↦ (hZ₀_d s hs).continuousAt.continuousWithinAt
  intro s hs
  have hsub_cont : ContinuousOn (fun σ ↦ ‖Z σ - Z₀ σ‖) (Icc 0 s) :=
    ((hZ_cont.mono (Icc_subset_Icc_right hs.2)).sub
      (hZ₀_cont.mono (Icc_subset_Icc_right hs.2))).norm
  have hle : ∀ σ ∈ Icc 0 s,
      ‖Z σ - Z₀ σ‖ ≤ δ₁ * C₀ * s + K_loc * ∫ r in (0 : ℝ)..σ, ‖Z r - Z₀ r‖ := by
    intro σ hσ
    have hI_sub : Icc 0 σ ⊆ Icc 0 t := Icc_subset_Icc_right (hσ.2.trans hs.2)
    have hderiv_sub : ∀ r ∈ uIcc 0 σ,
        HasDerivAt (fun u ↦ Z u - Z₀ u) (A r ∘L Z r - A₀ r ∘L Z₀ r) r := fun r hr ↦ by
      rw [uIcc_of_le hσ.1] at hr
      exact (hZ_d r (hI_sub hr)).sub (hZ₀_d r (hI_sub hr))
    have hint : IntervalIntegrable (fun r ↦ A r ∘L Z r - A₀ r ∘L Z₀ r) volume 0 σ := by
      have hcont : ContinuousOn (fun r ↦ A r ∘L Z r - A₀ r ∘L Z₀ r) (uIcc 0 σ) := by
        rw [uIcc_of_le hσ.1]
        exact ((hA_cont.mono hI_sub).clm_comp (hZ_cont.mono hI_sub)).sub
          ((hA₀_cont.mono hI_sub).clm_comp (hZ₀_cont.mono hI_sub))
      exact hcont.intervalIntegrable
    have hftc : Z σ - Z₀ σ = ∫ r in (0 : ℝ)..σ, (A r ∘L Z r - A₀ r ∘L Z₀ r) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_sub hint
      have hz0 : Z 0 - Z₀ 0 = 0 := sub_eq_zero.mpr h0
      rw [h, hz0, sub_zero]
    have hpt : ∀ r ∈ Icc 0 σ,
        ‖A r ∘L Z r - A₀ r ∘L Z₀ r‖ ≤ δ₁ * C₀ + K_loc * ‖Z r - Z₀ r‖ := fun r hr ↦ by
      have hr_t : r ∈ Icc 0 t := hI_sub hr
      have hsplit : A r ∘L Z r - A₀ r ∘L Z₀ r =
          A r ∘L (Z r - Z₀ r) + (A r - A₀ r) ∘L Z₀ r := by
        ext v; simp [sub_eq_add_neg]
      calc
        ‖A r ∘L Z r - A₀ r ∘L Z₀ r‖
            = ‖A r ∘L (Z r - Z₀ r) + (A r - A₀ r) ∘L Z₀ r‖ := congrArg norm hsplit
        _ ≤ ‖A r ∘L (Z r - Z₀ r)‖ + ‖(A r - A₀ r) ∘L Z₀ r‖ := norm_add_le _ _
        _ ≤ ‖A r‖ * ‖Z r - Z₀ r‖ + ‖A r - A₀ r‖ * ‖Z₀ r‖ :=
          add_le_add (opNorm_comp_le _ _) (opNorm_comp_le _ _)
        _ ≤ K_loc * ‖Z r - Z₀ r‖ + δ₁ * C₀ :=
          add_le_add (mul_le_mul_of_nonneg_right (hA_bd r hr_t) (norm_nonneg _))
            (mul_le_mul (hdiff r hr_t) (hZ₀_bd r hr_t) (norm_nonneg _) hδ₁)
        _ = δ₁ * C₀ + K_loc * ‖Z r - Z₀ r‖ := add_comm _ _
    have hint_mul : IntervalIntegrable (fun r ↦ K_loc * ‖Z r - Z₀ r‖) volume 0 σ :=
      (continuousOn_const.mul
        (hsub_cont.mono (Icc_subset_Icc_right hσ.2))).intervalIntegrable_of_Icc hσ.1
    calc
      ‖Z σ - Z₀ σ‖ = ‖∫ r in (0 : ℝ)..σ, (A r ∘L Z r - A₀ r ∘L Z₀ r)‖ := congrArg norm hftc
      _ ≤ ∫ r in (0 : ℝ)..σ, ‖A r ∘L Z r - A₀ r ∘L Z₀ r‖ :=
        intervalIntegral.norm_integral_le_integral_norm hσ.1
      _ ≤ ∫ r in (0 : ℝ)..σ, (δ₁ * C₀ + K_loc * ‖Z r - Z₀ r‖) :=
        intervalIntegral.integral_mono_on hσ.1 hint.norm
          (intervalIntegrable_const.add hint_mul) hpt
      _ = δ₁ * C₀ * σ + K_loc * ∫ r in (0 : ℝ)..σ, ‖Z r - Z₀ r‖ := by
        rw [intervalIntegral.integral_add intervalIntegrable_const hint_mul,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm σ (δ₁ * C₀),
          intervalIntegral.integral_const_mul]
      _ ≤ δ₁ * C₀ * s + K_loc * ∫ r in (0 : ℝ)..σ, ‖Z r - Z₀ r‖ := by
        gcongr
        exact hσ.2
  simpa [sub_zero] using TauCeti.le_mul_exp_of_le_add_mul_integral
    hsub_cont.integrableOn_Icc hK_loc (ae_restrict_of_forall_mem measurableSet_Icc hle)
    ⟨hs.1, le_rfl⟩ (hle s ⟨hs.1, le_rfl⟩)

end LocalGronwall

/-! ### Exact Vertical Linear Model Vector Field and Flow -/

section LinearModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The exact vertical linear model vector field `F_lin y = S.A₀ (T.π y) (y - T.π y)` on `T.V`. -/
noncomputable def linModelVF {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (y : E) : E :=
  S.A₀ (T.π y) (y - T.π y)

theorem linModelVF_eq {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (y : E) :
    linModelVF T y = S.A₀ (T.π y) (y - T.π y) := by rfl

/-- The exact vertical linear model flow
`Φ₀ t y = T.π y + exp (t • S.A₀ (T.π y)) (y - T.π y)` on `T.V`. -/
noncomputable def linModelFlow {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (t : ℝ) (y : E) : E :=
  T.π y + NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y)

theorem linModelFlow_eq {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (t : ℝ) (y : E) :
    linModelFlow T t y = T.π y + NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y) := by rfl

@[simp]
theorem linModelFlow_zero {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (y : E) :
    linModelFlow T 0 y = y := by
  simp [linModelFlow]

theorem linModelVF_neg {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (y : E) :
    linModelVF T.neg y = -linModelVF T y := by
  simp [linModelVF, TubularRetraction.neg, SmoothFenichelSplitting.neg]

theorem linModelFlow_neg {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (t : ℝ) (y : E) :
    linModelFlow T.neg t y = linModelFlow T (-t) y := by
  simp [linModelFlow, TubularRetraction.neg, SmoothFenichelSplitting.neg, smul_neg, neg_smul]

theorem contDiffOn_linModelVF {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) :
    ContDiffOn ℝ r (linModelVF T) T.V := by
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hA : ContDiffOn ℝ r (fun y ↦ S.A₀ (T.π y)) T.V :=
    (S.contDiff_A₀.of_le hr_top).comp T.contDiff_π fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2
  exact hA.clm_apply (contDiffOn_id.sub T.contDiff_π)

theorem contDiffOn_linModelFlow [CompleteSpace E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) (t : ℝ) :
    ContDiffOn ℝ r (linModelFlow T t) T.V := by
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hA : ContDiffOn ℝ r (fun y ↦ t • S.A₀ (T.π y)) T.V :=
    ((S.contDiff_A₀.of_le hr_top).comp T.contDiff_π
      fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2).const_smul t
  have hexp_cd : ContDiff ℝ r (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    AnalyticOnNhd.contDiff (f := (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)))
      (fun x _ ↦ NormedSpace.exp_analytic x)
  have hexp : ContDiffOn ℝ r (fun y ↦ NormedSpace.exp (t • S.A₀ (T.π y))) T.V :=
    hexp_cd.comp_contDiffOn hA
  exact T.contDiff_π.add (hexp.clm_apply (contDiffOn_id.sub T.contDiff_π))

/-- `S.Pc x` annihilates `exp (t • S.A₀ x) v` whenever `S.Pc x v = 0`. -/
theorem Pc_exp_A₀_eq_zero {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {x : E} (hx : x ∈ S.W) (t : ℝ) {v : E}
    (hv : S.Pc x v = 0) :
    S.Pc x (NormedSpace.exp (t • S.A₀ x) v) = 0 := by
  have hcomm : Commute (S.Pc x) (t • S.A₀ x) := by
    change S.Pc x * (t • S.A₀ x) = (t • S.A₀ x) * S.Pc x
    rw [mul_smul_comm, smul_mul_assoc, S.Pc_mul_A₀ x hx, S.A₀_mul_Pc x hx, smul_zero]
  have hcomm_exp : Commute (S.Pc x) (NormedSpace.exp (t • S.A₀ x)) := hcomm.exp_right
  change (S.Pc x * NormedSpace.exp (t • S.A₀ x)) v = 0
  rw [hcomm_exp.eq]
  change NormedSpace.exp (t • S.A₀ x) (S.Pc x v) = 0
  rw [hv, map_zero]

/-- As long as `T.π y ∈ M₀ ∩ T.U₀` and `‖exp (t • S.A₀ (T.π y)) (y - T.π y)‖ < T.δ`,
the linear model flow `linModelFlow T t y` lies in `T.V`, projects to `T.π y`, and solves
`d/dt (linModelFlow T t y) = linModelVF T (linModelFlow T t y)`. -/
theorem hasDerivAt_linModelFlow [CompleteSpace E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r)
    {y : E} (hyV : y ∈ T.V) (hπU : T.π y ∈ T.U₀) (t : ℝ)
    (hnorm : ‖NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y)‖ < T.δ) :
    linModelFlow T t y ∈ T.V ∧
    T.π (linModelFlow T t y) = T.π y ∧
    HasDerivAt (fun s ↦ linModelFlow T s y) (linModelVF T (linModelFlow T t y)) t := by
  have hπM : T.π y ∈ M₀ := (T.mapsTo_M₀ y hyV).1
  have hπW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hyV).2
  have hPc0 : S.Pc (T.π y) (NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y)) = 0 :=
    Pc_exp_A₀_eq_zero hπW t (T.proj_eq_zero y hyV)
  obtain ⟨hmemV, hretract⟩ := T.retract_fiber (T.π y) ⟨hπM, hπU⟩ _ hPc0 hnorm
  refine ⟨hmemV, hretract, ?_⟩
  have hexp_d : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • S.A₀ (T.π y)))
      (S.A₀ (T.π y) * NormedSpace.exp (t • S.A₀ (T.π y))) t :=
    hasDerivAt_exp_smul_const' (S.A₀ (T.π y)) t
  have happ_d : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • S.A₀ (T.π y)) (y - T.π y))
      (S.A₀ (T.π y) (NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y))) t := by
    simpa using hexp_d.clm_apply (hasDerivAt_const t (y - T.π y))
  have hadd_d : HasDerivAt (fun s : ℝ ↦ linModelFlow T s y)
      (S.A₀ (T.π y) (NormedSpace.exp (t • S.A₀ (T.π y)) (y - T.π y))) t :=
    happ_d.const_add (T.π y)
  convert hadd_d using 1
  dsimp only [linModelVF, linModelFlow]
  rw [hretract, add_sub_cancel_left]

end LinearModel

/-! ### Symmetric Tubular Boxes and Cutoff Flow Data -/

section CutoffFlowStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Symmetric open tubular box around `M₀ ∩ U_M` of stable and unstable fiber radii `< ρ`. -/
@[expose] def tubeOpen {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (U_M : Set E) (ρ : ℝ) : Set E :=
  {y ∈ T.V | T.π y ∈ U_M ∧ ‖S.Ps (T.π y) (y - T.π y)‖ < ρ ∧ ‖S.Pu (T.π y) (y - T.π y)‖ < ρ}

/-- Symmetric closed tubular box around `M₀ ∩ closure U_M` of stable and unstable radii `≤ ρ`. -/
@[expose] def tubeClosed {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (U_M : Set E) (ρ : ℝ) : Set E :=
  {y ∈ T.V | T.π y ∈ closure U_M ∧
    ‖S.Ps (T.π y) (y - T.π y)‖ ≤ ρ ∧ ‖S.Pu (T.π y) (y - T.π y)‖ ≤ ρ}

/-- Idealized derivative of the linear model flow at base point `x`:
`Pc x + exp (t • A₀ x) ∘L (Ps x + Pu x)`. -/
noncomputable def linModelFlowDeriv {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) (t : ℝ) (x : E) : E →L[ℝ] E :=
  S.Pc x + NormedSpace.exp (t • S.A₀ x) ∘L (S.Ps x + S.Pu x)

theorem linModelFlowDeriv_eq {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) (t : ℝ) (x : E) :
    linModelFlowDeriv S t x = S.Pc x + NormedSpace.exp (t • S.A₀ x) ∘L (S.Ps x + S.Pu x) := by
  rfl

theorem tubeOpen_neg {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (U_M : Set E) (ρ : ℝ) :
    tubeOpen T.neg U_M ρ = tubeOpen T U_M ρ := by
  ext y
  simp only [tubeOpen, TubularRetraction.neg, SmoothFenichelSplitting.neg, mem_ofPred_eq]
  tauto

theorem tubeClosed_neg {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) (U_M : Set E) (ρ : ℝ) :
    tubeClosed T.neg U_M ρ = tubeClosed T U_M ρ := by
  ext y
  simp only [tubeClosed, TubularRetraction.neg, SmoothFenichelSplitting.neg, mem_ofPred_eq]
  tauto

theorem linModelFlowDeriv_neg {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) (t : ℝ) (x : E) :
    linModelFlowDeriv S.neg t x = linModelFlowDeriv S (-t) x := by
  simp only [linModelFlowDeriv, SmoothFenichelSplitting.neg, smul_neg, neg_smul, add_comm]

theorem tubeOpen_subset_tubeClosed {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) (U_M : Set E) (ρ : ℝ) :
    tubeOpen T U_M ρ ⊆ tubeClosed T U_M ρ :=
  fun _ hy ↦ ⟨hy.1, subset_closure hy.2.1, hy.2.2.1.le, hy.2.2.2.le⟩

theorem isOpen_tubeOpen {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ}
    (T : TubularRetraction S r) {U_M : Set E} (hUM : IsOpen U_M) (ρ : ℝ) :
    IsOpen (tubeOpen T U_M ρ) := by
  have hπ_cont : ContinuousOn T.π T.V := T.contDiff_π.continuousOn
  have hPs_cont : ContinuousOn (fun y ↦ ‖S.Ps (T.π y) (y - T.π y)‖) T.V :=
    ((S.contDiff_Ps.continuousOn.comp hπ_cont
      fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2).clm_apply
      (continuousOn_id.sub hπ_cont)).norm
  have hPu_cont : ContinuousOn (fun y ↦ ‖S.Pu (T.π y) (y - T.π y)‖) T.V :=
    ((S.contDiff_Pu.continuousOn.comp hπ_cont
      fun y hy ↦ T.V_subset_W (T.mapsTo_M₀ y hy).2).clm_apply
      (continuousOn_id.sub hπ_cont)).norm
  have h1 : IsOpen (T.V ∩ T.π ⁻¹' U_M) := hπ_cont.isOpen_inter_preimage T.isOpen_V hUM
  have h2 : IsOpen (T.V ∩ (fun y ↦ ‖S.Ps (T.π y) (y - T.π y)‖) ⁻¹' Iio ρ) :=
    hPs_cont.isOpen_inter_preimage T.isOpen_V isOpen_Iio
  have h3 : IsOpen (T.V ∩ (fun y ↦ ‖S.Pu (T.π y) (y - T.π y)‖) ⁻¹' Iio ρ) :=
    hPu_cont.isOpen_inter_preimage T.isOpen_V isOpen_Iio
  convert (h1.inter h2).inter h3 using 1
  ext y
  simp only [tubeOpen, mem_inter_iff, mem_preimage, mem_Iio, mem_ofPred_eq]
  tauto

theorem sub_pi_eq_Ps_add_Pu {F : E → E} {M₀ K₀ : Set E} {S : SmoothFenichelSplitting F M₀ K₀}
    {r : ℕ} (T : TubularRetraction S r) {y : E} (hyV : y ∈ T.V) :
    y - T.π y = S.Ps (T.π y) (y - T.π y) + S.Pu (T.π y) (y - T.π y) := by
  have hW : T.π y ∈ S.W := T.V_subset_W (T.mapsTo_M₀ y hyV).2
  have hsum := S.sum_projs (T.π y) hW
  have h1 : (S.Pc (T.π y) + S.Ps (T.π y) + S.Pu (T.π y)) (y - T.π y) = y - T.π y := by
    rw [hsum]; rfl
  simp only [add_apply, T.proj_eq_zero y hyV, zero_add] at h1
  exact h1.symm

theorem norm_sub_pi_le_of_mem_tubeClosed {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) {U_M : Set E} {ρ : ℝ}
    {y : E} (hy : y ∈ tubeClosed T U_M ρ) :
    ‖y - T.π y‖ ≤ 2 * ρ := by
  rw [sub_pi_eq_Ps_add_Pu T hy.1]
  calc
    ‖S.Ps (T.π y) (y - T.π y) + S.Pu (T.π y) (y - T.π y)‖
        ≤ ‖S.Ps (T.π y) (y - T.π y)‖ + ‖S.Pu (T.π y) (y - T.π y)‖ := norm_add_le _ _
    _ ≤ ρ + ρ := add_le_add hy.2.2.1 hy.2.2.2
    _ = 2 * ρ := by ring

theorem isCompact_tubeClosed [FiniteDimensional ℝ E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) {U_M : Set E} {ρ : ℝ}
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ M₀) (hM₀_clUM : M₀ ∩ closure U_M ⊆ K₀)
    (h2ρ_lt : 2 * ρ < T.δ) :
    IsCompact (tubeClosed T U_M ρ) := by
  let K_base : Set E := K₀ ∩ closure U_M
  have hK_base_comp : IsCompact K_base := hK₀_comp.inter_right isClosed_closure
  have hK_amb : IsCompact ((fun p : E × E ↦ p.1 + p.2) '' (K_base ×ˢ closedBall (0 : E) (2 * ρ))) :=
    (hK_base_comp.prod (isCompact_closedBall (0 : E) (2 * ρ))).image continuous_add
  have hsub : tubeClosed T U_M ρ ⊆
      (fun p : E × E ↦ p.1 + p.2) '' (K_base ×ˢ closedBall (0 : E) (2 * ρ)) := by
    intro y hy
    refine ⟨(T.π y, y - T.π y), ⟨⟨hM₀_clUM ⟨(T.mapsTo_M₀ y hy.1).1, hy.2.1⟩, hy.2.1⟩, ?_⟩,
      add_sub_cancel _ _⟩
    rw [mem_closedBall, dist_zero_right]
    exact norm_sub_pi_le_of_mem_tubeClosed T hy
  have hclosed : IsClosed (tubeClosed T U_M ρ) := by
    rw [← isSeqClosed_iff_isClosed]
    intro u y hu hlim
    have hu_base : ∀ n, T.π (u n) ∈ K_base := fun n ↦
      ⟨hM₀_clUM ⟨(T.mapsTo_M₀ (u n) (hu n).1).1, (hu n).2.1⟩, (hu n).2.1⟩
    obtain ⟨x, hx_base, φ, hφ_mono, hx_lim⟩ := hK_base_comp.tendsto_subseq hu_base
    have hy_sub : Tendsto (fun n ↦ u (φ n)) atTop (𝓝 y) := hlim.comp hφ_mono.tendsto_atTop
    have hv_lim : Tendsto (fun n ↦ u (φ n) - T.π (u (φ n))) atTop (𝓝 (y - x)) :=
      hy_sub.sub hx_lim
    have hxM : x ∈ M₀ := hK₀_sub hx_base.1
    have hxU₀ : x ∈ T.U₀ := T.K₀_subset_U₀ hx_base.1
    have hxW : x ∈ S.W := T.V_subset_W (T.U₀_subset_V hxU₀)
    have hnorm_le : ‖y - x‖ ≤ 2 * ρ := le_of_tendsto hv_lim.norm
      (Eventually.of_forall fun n ↦ norm_sub_pi_le_of_mem_tubeClosed T (hu (φ n)))
    have happ_cont : Continuous (fun p : (E →L[ℝ] E) × E ↦ p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have hPc_lim : Tendsto (fun n ↦ S.Pc (T.π (u (φ n))) (u (φ n) - T.π (u (φ n)))) atTop
        (𝓝 (S.Pc x (y - x))) :=
      (happ_cont.tendsto (S.Pc x, y - x)).comp
        (((S.contDiff_Pc.continuousOn.continuousAt (S.isOpen_W.mem_nhds hxW)).tendsto.comp
          hx_lim).prodMk_nhds hv_lim)
    have hPc0 : S.Pc x (y - x) = 0 := tendsto_nhds_unique hPc_lim
      (by simpa only [T.proj_eq_zero _ (hu (φ _)).1] using tendsto_const_nhds)
    obtain ⟨hyV, hπy⟩ := T.retract_fiber x ⟨hxM, hxU₀⟩ (y - x) hPc0 (lt_of_le_of_lt hnorm_le h2ρ_lt)
    rw [add_sub_cancel] at hyV hπy
    have hPs_lim : Tendsto (fun n ↦ ‖S.Ps (T.π (u (φ n))) (u (φ n) - T.π (u (φ n)))‖) atTop
        (𝓝 ‖S.Ps x (y - x)‖) :=
      ((happ_cont.tendsto (S.Ps x, y - x)).comp
        (((S.contDiff_Ps.continuousOn.continuousAt (S.isOpen_W.mem_nhds hxW)).tendsto.comp
          hx_lim).prodMk_nhds hv_lim)).norm
    have hPu_lim : Tendsto (fun n ↦ ‖S.Pu (T.π (u (φ n))) (u (φ n) - T.π (u (φ n)))‖) atTop
        (𝓝 ‖S.Pu x (y - x)‖) :=
      ((happ_cont.tendsto (S.Pu x, y - x)).comp
        (((S.contDiff_Pu.continuousOn.continuousAt (S.isOpen_W.mem_nhds hxW)).tendsto.comp
          hx_lim).prodMk_nhds hv_lim)).norm
    refine ⟨hyV, by rw [hπy]; exact hx_base.2, ?_, ?_⟩
    · rw [hπy]; exact le_of_tendsto hPs_lim (Eventually.of_forall fun n ↦ (hu (φ n)).2.2.1)
    · rw [hπy]; exact le_of_tendsto hPu_lim (Eventually.of_forall fun n ↦ (hu (φ n)).2.2.2)
  exact hK_amb.of_isClosed_subset hclosed hsub

theorem closure_tubeOpen_subset_tubeClosed [FiniteDimensional ℝ E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) {U_M : Set E} {ρ : ℝ}
    (hK₀_comp : IsCompact K₀) (hK₀_sub : K₀ ⊆ M₀) (hM₀_clUM : M₀ ∩ closure U_M ⊆ K₀)
    (h2ρ_lt : 2 * ρ < T.δ) :
    closure (tubeOpen T U_M ρ) ⊆ tubeClosed T U_M ρ :=
  (isCompact_tubeClosed T hK₀_comp hK₀_sub hM₀_clUM h2ρ_lt).isClosed.closure_subset_iff.mpr
    (tubeOpen_subset_tubeClosed T U_M ρ)

/-- Bundled globally Lipschitz $C^r$ cutoff vector field and uniform $C^1$-close flow estimates
on `tubeClosed T U_M ρ × [-T_step, T_step]`, completely symmetric under time reversal. -/
structure CutoffFlowSpec [CompleteSpace E] {F : E → E} {M₀ K₀ : Set E}
    (S : SmoothFenichelSplitting F M₀ K₀) {r : ℕ} (T : TubularRetraction S r)
    (U₁ U_M : Set E) (M ρ T_step δ_flow : ℝ) (F' : E → E) where
  hr : 1 ≤ r
  hM : 1 ≤ M
  hρ : 0 < ρ
  hT_step : 0 < T_step
  hδ_flow : 0 < δ_flow
  hU₁_open : IsOpen U₁
  hUM_open : IsOpen U_M
  hU₁_sub : U₁ ⊆ U_M
  hK₀_comp : IsCompact K₀
  hK₀_sub : K₀ ⊆ M₀
  hM₀_clUM : M₀ ∩ closure U_M ⊆ K₀
  h2ρ_lt_δ : 2 * ρ < T.δ
  hK₀_bounds : ∀ x ∈ K₀, ‖S.Pc x‖ ≤ M ∧ ‖S.Ps x‖ ≤ M ∧ ‖S.Pu x‖ ≤ M ∧ ‖S.A₀ x‖ ≤ M
  hπ_fderiv_bd : ∀ y ∈ tubeClosed T U_M ρ, ‖fderiv ℝ T.π y - S.Pc (T.π y)‖ ≤ δ_flow
  hA₀_deriv_bd : ∀ y ∈ tubeClosed T U_M ρ,
    ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * (2 * ρ) ≤ δ_flow
  hP_deriv_bd : ∀ y ∈ tubeClosed T U_M ρ,
    (‖fderiv ℝ (fun z ↦ S.Pc (T.π z)) y‖ + ‖fderiv ℝ (fun z ↦ S.Ps (T.π z)) y‖ +
      ‖fderiv ℝ (fun z ↦ S.Pu (T.π z)) y‖) * (2 * ρ) ≤ δ_flow
  /-- Globally Lipschitz $C^r$ localized cutoff vector field. -/
  modVF : E → E
  /-- Global Lipschitz constant of `modVF`. -/
  globLip : ℝ≥0
  hLip : LipschitzWith globLip modVF
  contDiff_F_mod : ContDiff ℝ r modVF
  hF_mod_eq_F' : ∀ y ∈ tubeOpen T U₁ (ρ / 2), modVF y = F' y
  hflow_mem_V : ∀ y ∈ tubeClosed T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
    TauCeti.flowOfLipschitz modVF hLip t y ∈ T.V
  hflow_π_mem_open : ∀ y ∈ tubeOpen T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
    T.π (TauCeti.flowOfLipschitz modVF hLip t y) ∈ U_M
  hflow_π_mem_closed : ∀ y ∈ tubeClosed T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
    T.π (TauCeti.flowOfLipschitz modVF hLip t y) ∈ closure U_M
  hflow_C0 : ∀ y ∈ tubeClosed T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
    ‖TauCeti.flowOfLipschitz modVF hLip t y - linModelFlow T t y‖ ≤ δ_flow * ρ
  hflow_deriv_close : ∀ y ∈ tubeClosed T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
    ‖fderiv ℝ (TauCeti.flowOfLipschitz modVF hLip t) y - linModelFlowDeriv S t (T.π y)‖ ≤ δ_flow
  hflow_π_C0 : ∀ y ∈ tubeClosed T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
    ‖T.π (TauCeti.flowOfLipschitz modVF hLip t y) - T.π y‖ ≤ (M + 2) * δ_flow * ρ
  hflow_proj_close : ∀ y ∈ tubeClosed T U_M ρ, ∀ t ∈ Icc (-T_step) T_step,
    ‖S.Pc (T.π (TauCeti.flowOfLipschitz modVF hLip t y)) - S.Pc (T.π y)‖ +
      ‖S.Ps (T.π (TauCeti.flowOfLipschitz modVF hLip t y)) - S.Ps (T.π y)‖ +
      ‖S.Pu (T.π (TauCeti.flowOfLipschitz modVF hLip t y)) - S.Pu (T.π y)‖ ≤ δ_flow

/-- The global flow `Φ` of `D.modVF`. -/
noncomputable def CutoffFlowSpec.flow [CompleteSpace E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') : ℝ → E → E :=
  TauCeti.flowOfLipschitz D.modVF D.hLip

theorem CutoffFlowSpec.flow_eq [CompleteSpace E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (t : ℝ) (y : E) :
    D.flow t y = TauCeti.flowOfLipschitz D.modVF D.hLip t y := by rfl

theorem CutoffFlowSpec.contDiff_flow [CompleteSpace E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (t : ℝ) :
    ContDiff ℝ r (D.flow t) := by
  have hr : 1 ≤ r := D.hr
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  simpa [CutoffFlowSpec.flow] using
    TauCeti.contDiff_flowOfLipschitz_apply m D.modVF D.hLip (by exact_mod_cast D.contDiff_F_mod) t

theorem flowOfLipschitz_neg [CompleteSpace E] (v : E → E) {K : ℝ≥0} (hv : LipschitzWith K v)
    (t : ℝ) (y : E) :
    TauCeti.flowOfLipschitz (-v) hv.neg t y = TauCeti.flowOfLipschitz v hv (-t) y := by
  rw [TauCeti.flowOfLipschitz_apply, TauCeti.flowOfLipschitz_apply]
  exact (ODE.globalSolution_neg v hv y t).symm

/-- Time-reversal symmetry for `CutoffFlowSpec`: negates `F`, `F'`, `modVF`, swaps `Ps`/`Pu`,
and preserves the exact same tubular boxes and bounds. -/
noncomputable def CutoffFlowSpec.neg [CompleteSpace E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') :
    CutoffFlowSpec S.neg T.neg U₁ U_M M ρ T_step δ_flow (-F') where
  hr := D.hr
  hM := D.hM
  hρ := D.hρ
  hT_step := D.hT_step
  hδ_flow := D.hδ_flow
  hU₁_open := D.hU₁_open
  hUM_open := D.hUM_open
  hU₁_sub := D.hU₁_sub
  hK₀_comp := D.hK₀_comp
  hK₀_sub := D.hK₀_sub
  hM₀_clUM := D.hM₀_clUM
  h2ρ_lt_δ := D.h2ρ_lt_δ
  hK₀_bounds x hx := by
    obtain ⟨h1, h2, h3, h4⟩ := D.hK₀_bounds x hx
    exact ⟨h1, h3, h2, by simpa [SmoothFenichelSplitting.neg] using h4⟩
  hπ_fderiv_bd y hy := by
    rw [tubeClosed_neg] at hy
    exact D.hπ_fderiv_bd y hy
  hA₀_deriv_bd y hy := by
    rw [tubeClosed_neg] at hy
    have hneg : (fun z ↦ S.neg.A₀ (T.neg.π z)) = -(fun z ↦ S.A₀ (T.π z)) := rfl
    rw [hneg, fderiv_neg, norm_neg]
    exact D.hA₀_deriv_bd y hy
  hP_deriv_bd y hy := by
    rw [tubeClosed_neg] at hy
    have h := D.hP_deriv_bd y hy
    simpa [SmoothFenichelSplitting.neg, TubularRetraction.neg, add_assoc, add_left_comm,
      add_comm] using h
  modVF := -D.modVF
  globLip := D.globLip
  hLip := D.hLip.neg
  contDiff_F_mod := D.contDiff_F_mod.neg
  hF_mod_eq_F' y hy := by
    rw [tubeOpen_neg] at hy
    simp [D.hF_mod_eq_F' y hy]
  hflow_mem_V y hy t ht := by
    rw [tubeClosed_neg] at hy
    rw [flowOfLipschitz_neg]
    exact D.hflow_mem_V y hy (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  hflow_π_mem_open y hy t ht := by
    rw [tubeOpen_neg] at hy
    rw [flowOfLipschitz_neg]
    exact D.hflow_π_mem_open y hy (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  hflow_π_mem_closed y hy t ht := by
    rw [tubeClosed_neg] at hy
    rw [flowOfLipschitz_neg]
    exact D.hflow_π_mem_closed y hy (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  hflow_C0 y hy t ht := by
    rw [tubeClosed_neg] at hy
    rw [flowOfLipschitz_neg, linModelFlow_neg]
    exact D.hflow_C0 y hy (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  hflow_deriv_close y hy t ht := by
    rw [tubeClosed_neg] at hy
    have hfun : TauCeti.flowOfLipschitz (-D.modVF) D.hLip.neg t =
        TauCeti.flowOfLipschitz D.modVF D.hLip (-t) := funext (flowOfLipschitz_neg D.modVF D.hLip t)
    rw [hfun, linModelFlowDeriv_neg]
    exact D.hflow_deriv_close y hy (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  hflow_π_C0 y hy t ht := by
    rw [tubeClosed_neg] at hy
    rw [flowOfLipschitz_neg]
    exact D.hflow_π_C0 y hy (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  hflow_proj_close y hy t ht := by
    rw [tubeClosed_neg] at hy
    have h := D.hflow_proj_close y hy (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [← flowOfLipschitz_neg D.modVF D.hLip t y] at h
    change ‖S.Pc (T.π _) - S.Pc (T.π y)‖ + ‖S.Pu (T.π _) - S.Pu (T.π y)‖ +
        ‖S.Ps (T.π _) - S.Ps (T.π y)‖ ≤ δ_flow
    linarith only [h]

theorem CutoffFlowSpec.flow_neg [CompleteSpace E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} {T : TubularRetraction S r}
    {U₁ U_M : Set E} {M ρ T_step δ_flow : ℝ} {F' : E → E}
    (D : CutoffFlowSpec S T U₁ U_M M ρ T_step δ_flow F') (t : ℝ) (y : E) :
    D.neg.flow t y = D.flow (-t) y :=
  flowOfLipschitz_neg D.modVF D.hLip t y

end CutoffFlowStructure

section CompactHelpers

variable {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

omit [NormedSpace ℝ E] in
/-- Every compact subset `A` of an open set `U` admits a uniform positive closed-ball buffer
`r > 0` such that `closedBall x r ⊆ U` for all `x ∈ A`. -/
theorem exists_lebesgue_closedBall {A U : Set E} (hA : IsCompact A) (hU : IsOpen U)
    (hAU : A ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, closedBall x r ⊆ U := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  have hloc : ∀ x : A, ∃ rx : ℝ, 0 < rx ∧ closedBall x.val rx ⊆ U := fun x ↦ by
    obtain ⟨rx, hrx, hsub⟩ := Metric.isOpen_iff.mp hU x.val (hAU x.property)
    exact ⟨rx / 2, half_pos hrx, (closedBall_subset_ball (half_lt_self hrx)).trans hsub⟩
  choose rx hrx_pos hrx_sub using hloc
  obtain ⟨s, hs_cov⟩ := hA.elim_finite_subcover (fun x : A ↦ ball x.val (rx x / 2))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hrx_pos _))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs_cov hx₀)
    exact ⟨i, hi⟩
  let r : ℝ := s.inf' hs_ne (fun i ↦ rx i / 2)
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ half_pos (hrx_pos i)
  refine ⟨r, hr_pos, fun x hx y hy ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs_cov hx)
  have hr_le : r ≤ rx i / 2 := Finset.inf'_le (fun j ↦ rx j / 2) hi
  have hyi : y ∈ closedBall i.val (rx i) := by
    rw [mem_closedBall]
    calc
      dist y i.val ≤ dist y x + dist x i.val := dist_triangle y x i.val
      _ ≤ r + rx i / 2 := add_le_add hy hxi.le
      _ ≤ rx i / 2 + rx i / 2 := add_le_add_left hr_le _
      _ = rx i := add_halves _
  exact hrx_sub i hyi

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
/-- Uniform continuity modulus on a compact subset `A` of an open set `U`: for any `ε > 0`,
there exists `r > 0` such that `x ∈ A` and `dist y x ≤ r` imply `y ∈ U` and `‖f y - f x‖ ≤ ε`. -/
theorem exists_uniform_modulus_on_compact {A U : Set E} {f : E → G}
    (hA : IsCompact A) (hU : IsOpen U) (hAU : A ⊆ U) (hf : ContinuousOn f U)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ x ∈ A, ∀ y : E, dist y x ≤ r → y ∈ U ∧ ‖f y - f x‖ ≤ ε := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, fun _ hx ↦ hx.elim⟩
  have hloc : ∀ x : A, ∃ rx : ℝ, 0 < rx ∧ closedBall x.val rx ⊆ U ∧
      ∀ y ∈ closedBall x.val rx, ‖f y - f x.val‖ ≤ ε / 2 := fun x ↦ by
    have hcont := hf.continuousAt (hU.mem_nhds (hAU x.property))
    have hev : ∀ᶠ y in 𝓝 x.val, y ∈ U ∧ ‖f y - f x.val‖ < ε / 2 := by
      filter_upwards [hU.mem_nhds (hAU x.property),
        hcont.eventually (Metric.ball_mem_nhds (f x.val) (half_pos hε))] with y hy1 hy2
      exact ⟨hy1, by simpa [mem_ball, dist_eq_norm] using hy2⟩
    obtain ⟨rx, hrx, hrx_sub⟩ := Metric.eventually_nhds_iff.mp hev
    refine ⟨rx / 2, half_pos hrx, fun y hy ↦ (hrx_sub (lt_of_le_of_lt hy (half_lt_self hrx))).1,
      fun y hy ↦ (hrx_sub (lt_of_le_of_lt hy (half_lt_self hrx))).2.le⟩
  choose rx hrx_pos hrx_U hrx_bd using hloc
  obtain ⟨s, hs_cov⟩ := hA.elim_finite_subcover (fun x : A ↦ ball x.val (rx x / 2))
    (fun _ ↦ isOpen_ball)
    (fun x hx ↦ mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (half_pos (hrx_pos _))⟩)
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hne
    obtain ⟨i, hi, _⟩ := mem_iUnion₂.mp (hs_cov hx₀)
    exact ⟨i, hi⟩
  let r : ℝ := s.inf' hs_ne (fun i ↦ rx i / 2)
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hs_ne).mpr fun i _ ↦ half_pos (hrx_pos i)
  refine ⟨r, hr_pos, fun x hx y hyx ↦ ?_⟩
  obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs_cov hx)
  have hr_le : r ≤ rx i / 2 := Finset.inf'_le (fun j ↦ rx j / 2) hi
  have hxi_lt : dist x i.val < rx i / 2 := hxi
  have hxi_cb : x ∈ closedBall i.val (rx i) := by
    rw [mem_closedBall]; linarith [hxi_lt, hrx_pos i]
  have hyi_cb : y ∈ closedBall i.val (rx i) := by
    rw [mem_closedBall]
    calc
      dist y i.val ≤ dist y x + dist x i.val := dist_triangle y x i.val
      _ ≤ r + rx i / 2 := add_le_add hyx hxi_lt.le
      _ ≤ rx i / 2 + rx i / 2 := add_le_add_left hr_le _
      _ = rx i := add_halves _
  refine ⟨hrx_U i hyi_cb, ?_⟩
  calc
    ‖f y - f x‖ = ‖(f y - f i.val) - (f x - f i.val)‖ := by abel_nf
    _ ≤ ‖f y - f i.val‖ + ‖f x - f i.val‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (hrx_bd i y hyi_cb) (hrx_bd i x hxi_cb)
    _ = ε := add_halves _

omit [NormedSpace ℝ E] [NormedSpace ℝ G] in
/-- A continuous map on a compact set is norm-bounded by a nonnegative constant. -/
theorem exists_norm_bound_on_compact {A : Set E} {f : E → G} (hA : IsCompact A)
    (hf : ContinuousOn f A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ A, ‖f x‖ ≤ C := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, le_rfl, fun _ hx ↦ hx.elim⟩
  obtain ⟨x₀, _, hx₀⟩ := hA.exists_isMaxOn hne hf.norm
  exact ⟨‖f x₀‖, norm_nonneg _, fun x hx ↦ hx₀ hx⟩

end CompactHelpers

section LinearModelDerivs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem fderiv_linModelVF_norm_sub_le {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) (hr : 1 ≤ r)
    {y : E} (hyV : y ∈ T.V) :
    ‖fderiv ℝ (linModelVF T) y -
        S.A₀ (T.π y) ∘L (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y)‖ ≤
      ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * ‖y - T.π y‖ := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hπ_d : DifferentiableAt ℝ T.π y :=
    ((T.contDiff_π.of_le hr1).contDiffAt (T.isOpen_V.mem_nhds hyV)).differentiableAt one_ne_zero
  have hA_cd : ContDiffOn ℝ 1 (fun z ↦ S.A₀ (T.π z)) T.V :=
    ((S.contDiff_A₀.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hA_d : DifferentiableAt ℝ (fun z ↦ S.A₀ (T.π z)) y :=
    (hA_cd.contDiffAt (T.isOpen_V.mem_nhds hyV)).differentiableAt one_ne_zero
  have hsub_d : HasFDerivAt (fun z ↦ z - T.π z)
      (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y) y :=
    (hasFDerivAt_id y).sub hπ_d.hasFDerivAt
  have hvf_d := hA_d.hasFDerivAt.clm_apply hsub_d
  have hfun : linModelVF T = fun z ↦ S.A₀ (T.π z) (z - T.π z) := funext (linModelVF_eq T)
  have hfderiv : fderiv ℝ (linModelVF T) y =
      (S.A₀ (T.π y)).comp (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y) +
        (fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y).flip (y - T.π y) := by
    rw [hfun]
    exact hvf_d.fderiv
  rw [hfderiv, add_sub_cancel_left]
  refine opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) fun v ↦ ?_
  change ‖(fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y v) (y - T.π y)‖ ≤ _
  calc
    ‖(fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y v) (y - T.π y)‖
        ≤ ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y v‖ * ‖y - T.π y‖ := le_opNorm _ _
    _ ≤ (‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * ‖v‖) * ‖y - T.π y‖ :=
      mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
    _ = ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * ‖y - T.π y‖ * ‖v‖ := by ring

theorem fderiv_linModelFlow_norm_sub_le [CompleteSpace E] {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r) (hr : 1 ≤ r)
    (t : ℝ) {y : E} (hyV : y ∈ T.V) :
    ‖fderiv ℝ (linModelFlow T t) y -
        (fderiv ℝ T.π y + NormedSpace.exp (t • S.A₀ (T.π y)) ∘L
          (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y))‖ ≤
      ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))‖ * |t| *
        ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * ‖y - T.π y‖ := by
  have hr1 : (1 : WithTop ℕ∞) ≤ r := by exact_mod_cast hr
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  have hπ_d : DifferentiableAt ℝ T.π y :=
    ((T.contDiff_π.of_le hr1).contDiffAt (T.isOpen_V.mem_nhds hyV)).differentiableAt one_ne_zero
  have hA_cd : ContDiffOn ℝ 1 (fun z ↦ S.A₀ (T.π z)) T.V :=
    ((S.contDiff_A₀.of_le hr_top).comp T.contDiff_π
      fun z hz ↦ T.V_subset_W (T.mapsTo_M₀ z hz).2).of_le hr1
  have hA_d : DifferentiableAt ℝ (fun z ↦ S.A₀ (T.π z)) y :=
    (hA_cd.contDiffAt (T.isOpen_V.mem_nhds hyV)).differentiableAt one_ne_zero
  have hexp_cd : ContDiff ℝ 1 (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    AnalyticOnNhd.contDiff (f := (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)))
      (fun x _ ↦ NormedSpace.exp_analytic x)
  have hexp_d : DifferentiableAt ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E))
      (t • S.A₀ (T.π y)) :=
    (hexp_cd.differentiable one_ne_zero) _
  have htA_d : HasFDerivAt (fun z ↦ t • S.A₀ (T.π z))
      (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y) y :=
    hA_d.hasFDerivAt.const_smul t
  have hcomp_d := hexp_d.hasFDerivAt.comp y htA_d
  have hsub_d : HasFDerivAt (fun z ↦ z - T.π z)
      (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y) y :=
    (hasFDerivAt_id y).sub hπ_d.hasFDerivAt
  have hfl_d := hπ_d.hasFDerivAt.add (hcomp_d.clm_apply hsub_d)
  have hfun : linModelFlow T t =
      T.π + fun z ↦ ((NormedSpace.exp ∘ fun w ↦ t • S.A₀ (T.π w)) z) (z - T.π z) :=
    funext (linModelFlow_eq T t)
  have hfderiv : fderiv ℝ (linModelFlow T t) y =
      fderiv ℝ T.π y +
        ((NormedSpace.exp (t • S.A₀ (T.π y))).comp
          (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y) +
        ((fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))).comp
          (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y)).flip (y - T.π y)) := by
    rw [hfun]
    exact hfl_d.fderiv
  have hsub_eq : fderiv ℝ (linModelFlow T t) y -
      (fderiv ℝ T.π y + NormedSpace.exp (t • S.A₀ (T.π y)) ∘L
        (ContinuousLinearMap.id ℝ E - fderiv ℝ T.π y)) =
      ((fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))).comp
        (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y)).flip (y - T.π y) := by
    rw [hfderiv]; abel
  rw [hsub_eq]
  refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
  change ‖((fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))).comp
      (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y) v) (y - T.π y)‖ ≤ _
  have h1 : ‖(fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))).comp
        (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y)‖ ≤
      ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))‖ *
        (|t| * ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖) := by
    calc
      _ ≤ ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))‖ *
            ‖t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ := opNorm_comp_le _ _
      _ = ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))‖ *
            (|t| * ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖) := by
          rw [norm_smul, Real.norm_eq_abs]
  calc
    ‖((fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))).comp
          (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y) v) (y - T.π y)‖
        ≤ ‖(fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))).comp
            (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y) v‖ * ‖y - T.π y‖ := le_opNorm _ _
    _ ≤ (‖(fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))).comp
            (t • fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y)‖ * ‖v‖) * ‖y - T.π y‖ :=
      mul_le_mul_of_nonneg_right (le_opNorm _ _) (norm_nonneg _)
    _ ≤ (‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))‖ *
            (|t| * ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖) * ‖v‖) * ‖y - T.π y‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (norm_nonneg _)) (norm_nonneg _)
    _ = ‖fderiv ℝ (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) (t • S.A₀ (T.π y))‖ * |t| *
          ‖fderiv ℝ (fun z ↦ S.A₀ (T.π z)) y‖ * ‖y - T.π y‖ * ‖v‖ := by ring

end LinearModelDerivs

section ForwardFlowComparison

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Forward-time `C^0` and variational `C^1` comparison**: compares a globally Lipschitz `C^1`
flow `flowOfLipschitz v hv` with `linModelFlow T` on `[0, T_step]` using a globally Lipschitz
extension `v_lin` of `linModelVF T`. -/
theorem forward_flow_estimates {F : E → E} {M₀ K₀ : Set E}
    {S : SmoothFenichelSplitting F M₀ K₀} {r : ℕ} (T : TubularRetraction S r)
    {v v_lin : E → E} {K_v K_lin : ℝ≥0}
    (hv : LipschitzWith K_v v) (hv_cd : ContDiff ℝ 1 v)
    (hv_lin : LipschitzWith K_lin v_lin) (hv_lin_cd : ContDiff ℝ 1 v_lin)
    {U_loc : Set E} (hU_loc : IsOpen U_loc)
    {K_loc C₀ δ₀ δ₁ ρ T_step : ℝ}
    (hK_loc : 0 ≤ K_loc) (hC₀ : 0 ≤ C₀) (hδ₀ : 0 ≤ δ₀) (hδ₁ : 0 ≤ δ₁)
    (hρ : 0 < ρ) (hT : 0 < T_step)
    (hv_lin_eq : ∀ z ∈ U_loc, v_lin z = linModelVF T z)
    (hv_bd : ∀ z ∈ U_loc, ‖fderiv ℝ v z‖ ≤ K_loc)
    (hv_lin_bd : ∀ z ∈ U_loc, ‖fderiv ℝ v_lin z‖ ≤ K_loc)
    (hdiff0 : ∀ z ∈ U_loc, ‖v z - linModelVF T z‖ ≤ δ₀ * ρ)
    (hdiff1 : ∀ z ∈ U_loc, ‖fderiv ℝ v z - fderiv ℝ v_lin z‖ ≤ δ₁)
    {y : E} (hyV : y ∈ T.V) (hπU₀ : T.π y ∈ T.U₀)
    (hexp_lt : ∀ s ∈ Icc 0 T_step, ‖NormedSpace.exp (s • S.A₀ (T.π y)) (y - T.π y)‖ < T.δ)
    (hbuf : ∀ s ∈ Icc 0 T_step, closedBall (linModelFlow T s y) ρ ⊆ U_loc)
    (hmod : ∀ s ∈ Icc 0 T_step, ∀ z ∈ closedBall (linModelFlow T s y) ρ,
      ‖fderiv ℝ v_lin z - fderiv ℝ v_lin (linModelFlow T s y)‖ ≤ δ₁)
    (hZ₀_bd : ∀ s ∈ Icc 0 T_step, ‖fderiv ℝ (linModelFlow T s) y‖ ≤ C₀)
    (hsmall : (δ₀ * ρ) * T_step * Real.exp (K_loc * T_step) < ρ) :
    ∀ s ∈ Icc 0 T_step,
      TauCeti.flowOfLipschitz v hv s y ∈ closedBall (linModelFlow T s y) ρ ∧
      ‖TauCeti.flowOfLipschitz v hv s y - linModelFlow T s y‖ ≤
        δ₀ * ρ * s * Real.exp (K_loc * s) ∧
      ‖fderiv ℝ (TauCeti.flowOfLipschitz v hv s) y - fderiv ℝ (linModelFlow T s) y‖ ≤
        (2 * δ₁) * C₀ * s * Real.exp (K_loc * s) := by
  have hγ₀_d : ∀ s ∈ Icc 0 T_step,
      HasDerivAt (fun τ ↦ linModelFlow T τ y) (linModelVF T (linModelFlow T s y)) s :=
    fun s hs ↦ (hasDerivAt_linModelFlow T hyV hπU₀ s (hexp_lt s hs)).2.2
  have hv₀_cont : ContinuousOn (fun s ↦ linModelVF T (linModelFlow T s y)) (Icc 0 T_step) := by
    have h1 : ContinuousOn (fun s ↦ linModelFlow T s y) (Icc 0 T_step) :=
      fun s hs ↦ (hγ₀_d s hs).continuousAt.continuousWithinAt
    exact (contDiffOn_linModelVF T).continuousOn.comp h1
      fun s hs ↦ (hasDerivAt_linModelFlow T hyV hπU₀ s (hexp_lt s hs)).1
  have hC0 := norm_flowOfLipschitz_sub_curve_le_of_nonneg hv hU_loc hv_cd.contDiffOn
    hK_loc (mul_nonneg hδ₀ hρ.le) hρ hT.le hv_bd
    (linModelFlow_zero T y) hγ₀_d hv₀_cont hbuf
    (fun s hs ↦ hdiff0 (linModelFlow T s y) (hbuf s hs (mem_closedBall_self hρ.le)))
    hsmall
  -- Show `flowOfLipschitz v_lin hv_lin s` agrees with `linModelFlow T s` on a neighborhood of `y`
  have hexp_cont : Continuous (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)) :=
    (AnalyticOnNhd.contDiff (𝕜 := ℝ) (n := (1 : ℕ∞))
      (f := (NormedSpace.exp : (E →L[ℝ] E) → (E →L[ℝ] E)))
      (fun x _ ↦ NormedSpace.exp_analytic x)).continuous
  have hlin_joint : ContinuousOn (fun p : ℝ × E ↦ linModelFlow T p.1 p.2) (Set.univ ×ˢ T.V) := by
    have hfun : (fun p : ℝ × E ↦ linModelFlow T p.1 p.2) =
        fun p : ℝ × E ↦ T.π p.2 + NormedSpace.exp (p.1 • S.A₀ (T.π p.2)) (p.2 - T.π p.2) :=
      funext fun p ↦ linModelFlow_eq T p.1 p.2
    rw [hfun]
    have hπ_j : ContinuousOn (fun p : ℝ × E ↦ T.π p.2) (Set.univ ×ˢ T.V) :=
      T.contDiff_π.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    have hA_j : ContinuousOn (fun p : ℝ × E ↦ p.1 • S.A₀ (T.π p.2)) (Set.univ ×ˢ T.V) :=
      continuousOn_fst.smul (S.contDiff_A₀.continuousOn.comp hπ_j
        fun p hp ↦ T.V_subset_W (T.mapsTo_M₀ p.2 hp.2).2)
    exact hπ_j.add ((hexp_cont.comp_continuousOn hA_j).clm_apply (continuousOn_snd.sub hπ_j))
  have hexp_norm_joint : ContinuousOn
      (fun p : ℝ × E ↦ ‖NormedSpace.exp (p.1 • S.A₀ (T.π p.2)) (p.2 - T.π p.2)‖)
      (Set.univ ×ˢ T.V) := by
    have hπ_j : ContinuousOn (fun p : ℝ × E ↦ T.π p.2) (Set.univ ×ˢ T.V) :=
      T.contDiff_π.continuousOn.comp continuousOn_snd fun _ hp ↦ hp.2
    have hA_j : ContinuousOn (fun p : ℝ × E ↦ p.1 • S.A₀ (T.π p.2)) (Set.univ ×ˢ T.V) :=
      continuousOn_fst.smul (S.contDiff_A₀.continuousOn.comp hπ_j
        fun p hp ↦ T.V_subset_W (T.mapsTo_M₀ p.2 hp.2).2)
    exact ((hexp_cont.comp_continuousOn hA_j).clm_apply (continuousOn_snd.sub hπ_j)).norm
  have hnhd_open : IsOpen {p : ℝ × E | p.2 ∈ T.V ∧ T.π p.2 ∈ T.U₀ ∧
      ‖NormedSpace.exp (p.1 • S.A₀ (T.π p.2)) (p.2 - T.π p.2)‖ < T.δ ∧
      dist (linModelFlow T p.1 p.2) (linModelFlow T p.1 y) < ρ / 2} := by
    have hopen0 : IsOpen (Set.univ ×ˢ T.V : Set (ℝ × E)) := isOpen_univ.prod T.isOpen_V
    have h1 : IsOpen ((Set.univ ×ˢ T.V) ∩ (fun p : ℝ × E ↦ T.π p.2) ⁻¹' T.U₀) :=
      (T.contDiff_π.continuousOn.comp continuousOn_snd
        (fun (p : ℝ × E) (hp : p ∈ Set.univ ×ˢ T.V) ↦ hp.2)).isOpen_inter_preimage
        hopen0 T.isOpen_U₀
    have h2 : IsOpen ((Set.univ ×ˢ T.V) ∩
        (fun p : ℝ × E ↦ ‖NormedSpace.exp (p.1 • S.A₀ (T.π p.2)) (p.2 - T.π p.2)‖) ⁻¹' Iio T.δ) :=
      hexp_norm_joint.isOpen_inter_preimage hopen0 isOpen_Iio
    have hdist_cont : ContinuousOn
        (fun p : ℝ × E ↦ dist (linModelFlow T p.1 p.2) (linModelFlow T p.1 y))
        (Set.univ ×ˢ T.V) :=
      continuous_dist.comp_continuousOn
        (hlin_joint.prodMk (hlin_joint.comp (continuousOn_fst.prodMk continuousOn_const)
          fun _ _ ↦ ⟨trivial, hyV⟩))
    have h3 : IsOpen ((Set.univ ×ˢ T.V) ∩
        (fun p : ℝ × E ↦ dist (linModelFlow T p.1 p.2) (linModelFlow T p.1 y)) ⁻¹' Iio (ρ / 2)) :=
      hdist_cont.isOpen_inter_preimage hopen0 isOpen_Iio
    convert (h1.inter h2).inter h3 using 1
    ext p
    simp only [mem_inter_iff, mem_prod, mem_univ, true_and, mem_preimage, mem_Iio, mem_ofPred_eq]
    tauto
  have hsub_tube : Icc 0 T_step ×ˢ ({y} : Set E) ⊆
      {p : ℝ × E | p.2 ∈ T.V ∧ T.π p.2 ∈ T.U₀ ∧
        ‖NormedSpace.exp (p.1 • S.A₀ (T.π p.2)) (p.2 - T.π p.2)‖ < T.δ ∧
        dist (linModelFlow T p.1 p.2) (linModelFlow T p.1 y) < ρ / 2} := by
    intro p ⟨hp1, hp2⟩
    rcases mem_singleton_iff.mp hp2 with rfl
    exact ⟨hyV, hπU₀, hexp_lt p.1 hp1, by simpa using half_pos hρ⟩
  obtain ⟨U_t, N, hUt_open, hN_open, hIcc_sub, hyN, hUN_sub⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hnhd_open hsub_tube
  have hlin_agree : ∀ z ∈ N, ∀ s ∈ Icc 0 T_step,
      TauCeti.flowOfLipschitz v_lin hv_lin s z = linModelFlow T s z := by
    intro z hz s hs
    have hprop : ∀ σ ∈ Icc 0 T_step, z ∈ T.V ∧ T.π z ∈ T.U₀ ∧
        ‖NormedSpace.exp (σ • S.A₀ (T.π z)) (z - T.π z)‖ < T.δ ∧
        dist (linModelFlow T σ z) (linModelFlow T σ y) < ρ / 2 :=
      fun σ hσ ↦ hUN_sub (show (σ, z) ∈ U_t ×ˢ N from ⟨hIcc_sub hσ, hz⟩)
    have hbuf_z : ∀ σ ∈ Icc 0 T_step, closedBall (linModelFlow T σ z) (ρ / 2) ⊆ U_loc := by
      intro σ hσ w hw
      have hw_y : w ∈ closedBall (linModelFlow T σ y) ρ := by
        rw [mem_closedBall]
        calc
          dist w (linModelFlow T σ y)
              ≤ dist w (linModelFlow T σ z) + dist (linModelFlow T σ z) (linModelFlow T σ y) :=
            dist_triangle _ _ _
          _ ≤ ρ / 2 + ρ / 2 := add_le_add hw (hprop σ hσ).2.2.2.le
          _ = ρ := add_halves ρ
      exact hbuf σ hσ hw_y
    have hz_d : ∀ σ ∈ Icc 0 T_step,
        HasDerivAt (fun τ ↦ linModelFlow T τ z) (linModelVF T (linModelFlow T σ z)) σ :=
      fun σ hσ ↦ (hasDerivAt_linModelFlow T (hprop σ hσ).1 (hprop σ hσ).2.1 σ
        (hprop σ hσ).2.2.1).2.2
    have hz_vcont : ContinuousOn (fun σ ↦ linModelVF T (linModelFlow T σ z)) (Icc 0 T_step) := by
      have h1 : ContinuousOn (fun σ ↦ linModelFlow T σ z) (Icc 0 T_step) :=
        fun σ hσ ↦ (hz_d σ hσ).continuousAt.continuousWithinAt
      exact (contDiffOn_linModelVF T).continuousOn.comp h1
        fun σ hσ ↦ (hasDerivAt_linModelFlow T (hprop σ hσ).1 (hprop σ hσ).2.1 σ
          (hprop σ hσ).2.2.1).1
    have h0 := norm_flowOfLipschitz_sub_curve_le_of_nonneg hv_lin hU_loc hv_lin_cd.contDiffOn
      hK_loc le_rfl (half_pos hρ) hT.le hv_lin_bd
      (linModelFlow_zero T z) hz_d hz_vcont hbuf_z
      (fun σ hσ ↦ by
        rw [hv_lin_eq _ (hbuf_z σ hσ (mem_closedBall_self (half_pos hρ).le)), sub_self, norm_zero])
      (by simp [half_pos hρ])
    have hnorm0 : ‖TauCeti.flowOfLipschitz v_lin hv_lin s z - linModelFlow T s z‖ ≤ 0 := by
      simpa using (h0 s hs).2
    exact sub_eq_zero.mp (norm_le_zero_iff.mp hnorm0)
  have hfderiv_lin_eq : ∀ s ∈ Icc 0 T_step,
      fderiv ℝ (TauCeti.flowOfLipschitz v_lin hv_lin s) y = fderiv ℝ (linModelFlow T s) y := by
    intro s hs
    have hev : TauCeti.flowOfLipschitz v_lin hv_lin s =ᶠ[𝓝 y] linModelFlow T s :=
      Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨N, hN_open.mem_nhds (hyN (mem_singleton y)), fun z hz ↦ hlin_agree z hz s hs⟩
    exact hev.fderiv_eq
  -- Apply linear variational Grönwall comparison on `[0, T_step]`
  let Z : ℝ → (E →L[ℝ] E) := fun s ↦ fderiv ℝ (TauCeti.flowOfLipschitz v hv s) y
  let Z₀ : ℝ → (E →L[ℝ] E) := fun s ↦ fderiv ℝ (TauCeti.flowOfLipschitz v_lin hv_lin s) y
  let A : ℝ → (E →L[ℝ] E) := fun s ↦ fderiv ℝ v (TauCeti.flowOfLipschitz v hv s y)
  let A₀ : ℝ → (E →L[ℝ] E) := fun s ↦ fderiv ℝ v_lin (TauCeti.flowOfLipschitz v_lin hv_lin s y)
  have hZ0 : Z 0 = Z₀ 0 := by
    have h1 : TauCeti.flowOfLipschitz v hv 0 = id := by ext z; simp
    have h2 : TauCeti.flowOfLipschitz v_lin hv_lin 0 = id := by ext z; simp
    simp [Z, Z₀, h1, h2]
  have hA_cont : ContinuousOn A (Icc 0 T_step) :=
    ((hv_cd.continuous_fderiv one_ne_zero).comp
      ((TauCeti.flowOfLipschitz v hv).continuous continuous_id continuous_const)).continuousOn
  have hA₀_cont : ContinuousOn A₀ (Icc 0 T_step) :=
    ((hv_lin_cd.continuous_fderiv one_ne_zero).comp
      ((TauCeti.flowOfLipschitz v_lin hv_lin).continuous
        continuous_id continuous_const)).continuousOn
  have hA_bd : ∀ s ∈ Icc 0 T_step, ‖A s‖ ≤ K_loc :=
    fun s hs ↦ hv_bd _ (hbuf s hs (hC0 s hs).1)
  have hZ₀_bd' : ∀ s ∈ Icc 0 T_step, ‖Z₀ s‖ ≤ C₀ := fun s hs ↦ by
    change ‖fderiv ℝ (TauCeti.flowOfLipschitz v_lin hv_lin s) y‖ ≤ C₀
    rw [hfderiv_lin_eq s hs]
    exact hZ₀_bd s hs
  have hA_diff : ∀ s ∈ Icc 0 T_step, ‖A s - A₀ s‖ ≤ 2 * δ₁ := fun s hs ↦ by
    have hφ_mem : TauCeti.flowOfLipschitz v hv s y ∈ closedBall (linModelFlow T s y) ρ :=
      (hC0 s hs).1
    have hφ₀_eq : TauCeti.flowOfLipschitz v_lin hv_lin s y = linModelFlow T s y :=
      hlin_agree y (hyN (mem_singleton y)) s hs
    change ‖fderiv ℝ v (TauCeti.flowOfLipschitz v hv s y) -
        fderiv ℝ v_lin (TauCeti.flowOfLipschitz v_lin hv_lin s y)‖ ≤ 2 * δ₁
    rw [hφ₀_eq]
    calc
      ‖fderiv ℝ v (TauCeti.flowOfLipschitz v hv s y) - fderiv ℝ v_lin (linModelFlow T s y)‖
          = ‖(fderiv ℝ v (TauCeti.flowOfLipschitz v hv s y) -
              fderiv ℝ v_lin (TauCeti.flowOfLipschitz v hv s y)) +
            (fderiv ℝ v_lin (TauCeti.flowOfLipschitz v hv s y) -
              fderiv ℝ v_lin (linModelFlow T s y))‖ := by abel_nf
      _ ≤ ‖fderiv ℝ v (TauCeti.flowOfLipschitz v hv s y) -
            fderiv ℝ v_lin (TauCeti.flowOfLipschitz v hv s y)‖ +
          ‖fderiv ℝ v_lin (TauCeti.flowOfLipschitz v hv s y) -
            fderiv ℝ v_lin (linModelFlow T s y)‖ := norm_add_le _ _
      _ ≤ δ₁ + δ₁ := add_le_add (hdiff1 _ (hbuf s hs hφ_mem)) (hmod s hs _ hφ_mem)
      _ = 2 * δ₁ := by ring
  have hvar := norm_sub_le_of_linear_ode_perturbation_nonneg
    hK_loc hC₀ (by linarith) hT.le hZ0
    (fun s _ ↦ TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv hv_cd y s)
    (fun s _ ↦ TauCeti.hasDerivAt_fderiv_flowOfLipschitz hv_lin hv_lin_cd y s)
    hA_cont hA₀_cont hA_bd hZ₀_bd' hA_diff
  intro s hs
  refine ⟨(hC0 s hs).1, (hC0 s hs).2, ?_⟩
  have hvs := hvar s hs
  change ‖fderiv ℝ (TauCeti.flowOfLipschitz v hv s) y -
      fderiv ℝ (TauCeti.flowOfLipschitz v_lin hv_lin s) y‖ ≤ _ at hvs
  rwa [hfderiv_lin_eq s hs] at hvs

omit [CompleteSpace E] in
/-- Multiplying a `C^r` map on an open set `U` by a globally `C^∞` scalar bump with
`tsupport χ ⊆ U` yields a globally `C^r` map whose `tsupport` is contained in `tsupport χ`. -/
theorem contDiff_smul_of_tsupport_subset {χ : E → ℝ} {g : E → E} {U : Set E} {r : ℕ}
    (hU : IsOpen U) (hχ : ContDiff ℝ (⊤ : ℕ∞) χ) (hsupp : tsupport χ ⊆ U)
    (hg : ContDiffOn ℝ r g U) :
    ContDiff ℝ r (fun y ↦ χ y • g y) ∧ tsupport (fun y ↦ χ y • g y) ⊆ tsupport χ := by
  have hr_top : ((r : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) :=
    WithTop.coe_le_coe.mpr le_top
  refine ⟨contDiff_iff_contDiffAt.mpr fun y ↦ ?_, ?_⟩
  · by_cases hy : y ∈ U
    · exact ((hχ.of_le hr_top).contDiffAt).smul (hg.contDiffAt (hU.mem_nhds hy))
    · have hnot : y ∉ tsupport χ := fun h ↦ hy (hsupp h)
      have hev : (fun z ↦ χ z • g z) =ᶠ[𝓝 y] fun _ ↦ (0 : E) := by
        filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hnot] with z hz
        simp [hz]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · refine isClosed_closure.closure_subset_iff.mpr fun y hy ↦ subset_closure ?_
    intro h0
    exact hy (by simp [h0])


end ForwardFlowComparison

end PaperLib.Dynamics

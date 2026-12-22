module

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.NonlinearProgramming.ConvexSlater
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Convex.Continuous

/-!
# Successive Convex Inner Approximation and Marks–Wright KKT Convergence

Deterministic first-order Karush–Kuhn–Tucker stationary-point convergence for successive convex
inner-approximation (majorization-minimization / sequential convex programming) algorithms on smooth
inequality-constrained nonlinear programs (Marks and Wright, *Operations Research* 26(4),
681–683, 1978):

1. **Positive-scaled KKT transfer**:
   `Optimization.NonlinearProgram.IsKKTPoint.of_innerApprox_scaled` and its unit-scaling
   specialization `Optimization.NonlinearProgram.IsKKTPoint.of_innerApprox`, showing that a KKT
   multiplier vector `lamSub` for an inner-approximating subproblem transfers to
   `(fun j ↦ c j * lamSub j)` for the original nonlinear program whenever objective and constraint
   values agree at `x` and each surrogate constraint derivative is a nonnegative multiple `c j`
   of the true constraint derivative.
2. **Subsequential limit optimality**:
   `Optimization.NonlinearProgram.isMinOn_of_innerApprox_subseq`, proving that any cluster point
   `xStar` of a monotone-objective iterate sequence solving convex inner-approximation subproblems
   is feasible and globally optimal for the limit convex subproblem whenever Slater's condition
   holds at `xStar`.
3. **Marks–Wright KKT stationary-point convergence**:
   `Optimization.NonlinearProgram.exists_isKKTPoint_of_innerApprox_subseq`, combining limit
   subproblem optimality, Boyd–Vandenberghe convex KKT necessity under Slater's condition, and
   positive-scaled KKT transfer to produce KKT multipliers for the original nonconvex program at
   `xStar`.
4. **Concrete Euclidean witnesses**: `Optimization.exists_nonconvex_innerApprox_isKKTPoint_fin2`
   (positive convergence witness on a nonconvex parabolic feasible region in
   `EuclideanSpace ℝ (Fin 2)`) and `Optimization.exists_concave_min_no_slater_not_isKKTPoint_fin1`
   (Slater-failure sharpness counterexample on `EuclideanSpace ℝ (Fin 1)`).

## Main declarations

- `Optimization.NonlinearProgram.IsKKTPoint.of_innerApprox_scaled`
- `Optimization.NonlinearProgram.IsKKTPoint.of_innerApprox`
- `Optimization.NonlinearProgram.isMinOn_of_innerApprox_subseq`
- `Optimization.NonlinearProgram.exists_isKKTPoint_of_innerApprox_subseq`
- `Optimization.exists_nonconvex_innerApprox_isKKTPoint_fin2`
- `Optimization.exists_concave_min_no_slater_not_isKKTPoint_fin1`

## References

* Jaehyup Seong, Juha Park, Juhwan Lee, Jungwoo Lee, Jung-Bin Kim, et al., *Rate-Matching
  Framework for RSMA-Enabled Multibeam LEO Satellite Communications*, arXiv:2502.05535 (2025)
  (source licensed under CC0 1.0).
-/

public section

open Filter Set
open scoped Topology BigOperators

namespace Optimization

namespace NonlinearProgram

/-! ### 1. Positive-Scaled KKT Transfer Between Surrogate and Target Programs -/

section ScaledTransfer

variable {E ιIneq : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ιIneq]

/-- **Positive-scaled KKT transfer**: if `subP` and `P` share the same objective, `x` is a KKT
point of `subP` with inequality multipliers `lamSub`, `subP.ineqCon j x = P.ineqCon j x` for every
`j`, and `fderiv ℝ (subP.ineqCon j) x = c j • fderiv ℝ (P.ineqCon j) x` with `0 ≤ c j`, then `x`
is a KKT point of `P` with multipliers `fun j ↦ c j * lamSub j`. -/
theorem IsKKTPoint.of_innerApprox_scaled {P subP : NonlinearProgram E Empty ιIneq}
    {x : E} {lamSub c : ιIneq → ℝ}
    (hkkt : subP.IsKKTPoint x isEmptyElim lamSub)
    (hobj : subP.obj = P.obj)
    (hval : ∀ j, subP.ineqCon j x = P.ineqCon j x)
    (hc_nonneg : ∀ j, 0 ≤ c j)
    (hderiv : ∀ j, fderiv ℝ (subP.ineqCon j) x = c j • fderiv ℝ (P.ineqCon j) x) :
    P.IsKKTPoint x isEmptyElim (fun j ↦ c j * lamSub j) := by
  rw [isKKTPoint_iff] at hkkt ⊢
  obtain ⟨⟨_, hsub_ineq⟩, hlam_nonneg, hcompl, hstat⟩ := hkkt
  refine ⟨⟨fun i ↦ isEmptyElim i, fun j ↦ ?_⟩, fun j ↦ ?_, fun j ↦ ?_, ?_⟩
  · rw [← hval j]; exact hsub_ineq j
  · exact mul_nonneg (hc_nonneg j) (hlam_nonneg j)
  · rw [← hval j, mul_assoc, hcompl j, mul_zero]
  · have hsum : (∑ j, (c j * lamSub j) • fderiv ℝ (P.ineqCon j) x) =
        ∑ j, lamSub j • fderiv ℝ (subP.ineqCon j) x := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm (c j) (lamSub j), mul_smul, hderiv j]
    rw [← hobj, hsum]
    exact hstat

/-- **Unit-scaled KKT transfer**: specialization of `IsKKTPoint.of_innerApprox_scaled` when every
surrogate constraint has the exact same Fréchet derivative as `P.ineqCon j` at `x`. -/
theorem IsKKTPoint.of_innerApprox {P subP : NonlinearProgram E Empty ιIneq}
    {x : E} {lamSub : ιIneq → ℝ}
    (hkkt : subP.IsKKTPoint x isEmptyElim lamSub)
    (hobj : subP.obj = P.obj)
    (hval : ∀ j, subP.ineqCon j x = P.ineqCon j x)
    (hderiv : ∀ j, fderiv ℝ (subP.ineqCon j) x = fderiv ℝ (P.ineqCon j) x) :
    P.IsKKTPoint x isEmptyElim lamSub := by
  simpa using hkkt.of_innerApprox_scaled (c := fun _ ↦ 1) hobj hval
    (fun _ ↦ zero_le_one) (fun j ↦ by simpa using hderiv j)

end ScaledTransfer

/-! ### 2. Subsequential Limit Optimality for Convex Inner Approximations -/

section LimitOptimality

private lemma tendsto_obj_subseq_succ {E : Type*} [TopologicalSpace E] {f : E → ℝ}
    {x : ℕ → E} {φ : ℕ → ℕ} {xStar : E}
    (hf_cont : Continuous f) (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar)) (hf_anti : Antitone (fun n ↦ f (x n))) :
    Tendsto (fun n ↦ f (x (φ n + 1))) atTop (𝓝 (f xStar)) := by
  have hf_phi : Tendsto (fun n ↦ f (x (φ n))) atTop (𝓝 (f xStar)) :=
    (hf_cont.tendsto xStar).comp hφ_lim
  have hf_phi_succ : Tendsto (fun n ↦ f (x (φ (n + 1)))) atTop (𝓝 (f xStar)) :=
    hf_phi.comp (tendsto_add_atTop_nat 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hf_phi_succ hf_phi (fun n ↦ ?_) (fun n ↦ ?_)
  · exact hf_anti (Nat.succ_le_of_lt (hφ_mono (Nat.lt_succ_self n)))
  · exact hf_anti (Nat.le_succ (φ n))

private lemma obj_le_of_strict_limit_slater {E ιIneq : Type*} [TopologicalSpace E] [Finite ιIneq]
    {f : E → ℝ} {hHat : ιIneq → E → E → ℝ} {x : ℕ → E} {φ : ℕ → ℕ} {xStar z₀ : E}
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hf_succ : Tendsto (fun n ↦ f (x (φ n + 1))) atTop (𝓝 (f xStar)))
    (hstep_min : ∀ n, IsMinOn f {z | ∀ j, 0 ≤ hHat j (x n) z} (x (n + 1)))
    (hanchor_cont : ∀ j z, ContinuousAt (fun y ↦ hHat j y z) xStar)
    (hz₀ : ∀ j, 0 < hHat j xStar z₀) :
    f xStar ≤ f z₀ := by
  have hevt : ∀ᶠ n in atTop, ∀ j, 0 < hHat j (x (φ n)) z₀ :=
    Filter.eventually_all.2 fun j ↦
      ((hanchor_cont j z₀).tendsto.comp hφ_lim).eventually (Ioi_mem_nhds (hz₀ j))
  have hle_evt : ∀ᶠ n in atTop, f (x (φ n + 1)) ≤ f z₀ := by
    filter_upwards [hevt] with n hn
    exact hstep_min (φ n) fun j ↦ (hn j).le
  exact le_of_tendsto hf_succ hle_evt

private lemma tendsto_slater_line_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E] (xSl z : E) :
    Tendsto (fun k : ℕ ↦ (1 - (1 - 1 / ((k : ℝ) + 2))) • xSl +
      (1 - 1 / ((k : ℝ) + 2)) • z) atTop (𝓝 z) := by
  have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have ht : Tendsto (fun k : ℕ ↦ (1 : ℝ) - 1 / ((k : ℝ) + 2)) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  have h1t : Tendsto (fun k : ℕ ↦ 1 - ((1 : ℝ) - 1 / ((k : ℝ) + 2))) atTop (𝓝 0) := by
    simpa only [sub_self] using (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  simpa only [zero_smul, one_smul, zero_add] using
    (h1t.smul_const xSl).add (ht.smul_const z)

/-- **Limit optimality of convex inner approximations** (Marks and Wright, 1978, Lemma 1):
suppose `f : E → ℝ` is continuous, `(x n)` has a subsequence `x ∘ φ` converging to `xStar`,
`n ↦ f (x n)` is antitone, each `x (n + 1)` minimizes `f` over `{z | ∀ j, 0 ≤ hHat j (x n) z}`,
each `hHat j` is jointly continuous at `(xStar, xStar)` with `0 ≤ hHat j (x n) (x n)`, each
`y ↦ hHat j y z` is continuous at `xStar`, each `hHat j xStar` is concave on `Set.univ`, and the
limit subproblem satisfies Slater's condition (`∃ xSl, ∀ j, 0 < hHat j xStar xSl`). Then `xStar`
is feasible for the limit subproblem and minimizes `f` over `{z | ∀ j, 0 ≤ hHat j xStar z}`. -/
theorem isMinOn_of_innerApprox_subseq {E ιIneq : Type*}
    [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul ℝ E]
    [Finite ιIneq]
    {f : E → ℝ} {hHat : ιIneq → E → E → ℝ}
    {x : ℕ → E} {φ : ℕ → ℕ} {xStar : E}
    (hf_cont : Continuous f)
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hf_anti : Antitone (fun n ↦ f (x n)))
    (hstep_min : ∀ n, IsMinOn f {z | ∀ j, 0 ≤ hHat j (x n) z} (x (n + 1)))
    (hdiag_nonneg : ∀ n j, 0 ≤ hHat j (x n) (x n))
    (hjoint_cont : ∀ j, ContinuousAt (Function.uncurry (hHat j)) (xStar, xStar))
    (hanchor_cont : ∀ j z, ContinuousAt (fun y ↦ hHat j y z) xStar)
    (hhat_conc : ∀ j, ConcaveOn ℝ Set.univ (hHat j xStar))
    (hSlater : ∃ xSl : E, ∀ j, 0 < hHat j xStar xSl) :
    xStar ∈ {z | ∀ j, 0 ≤ hHat j xStar z} ∧
      IsMinOn f {z | ∀ j, 0 ≤ hHat j xStar z} xStar := by
  have hxStar_mem : xStar ∈ {z | ∀ j, 0 ≤ hHat j xStar z} := by
    intro j
    have hpair : Tendsto (fun n ↦ (x (φ n), x (φ n))) atTop (𝓝 (xStar, xStar)) :=
      hφ_lim.prodMk_nhds hφ_lim
    have hlim : Tendsto (fun n ↦ hHat j (x (φ n)) (x (φ n))) atTop (𝓝 (hHat j xStar xStar)) :=
      (hjoint_cont j).tendsto.comp hpair
    exact ge_of_tendsto' hlim fun n ↦ hdiag_nonneg (φ n) j
  refine ⟨hxStar_mem, ?_⟩
  have hf_succ := tendsto_obj_subseq_succ hf_cont hφ_mono hφ_lim hf_anti
  obtain ⟨xSl, hxSl⟩ := hSlater
  intro z hz
  let t : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
  have hseg_le : ∀ k : ℕ, f xStar ≤ f ((1 - t k) • xSl + t k • z) := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1t_pos : 0 < 1 - t k := by simp only [t, sub_sub_cancel]; positivity
    have ht_nonneg : 0 ≤ t k := by
      have hdiv : 1 / ((k : ℝ) + 2) ≤ 1 := by
        rw [div_le_one hk_pos]; linarith [Nat.cast_nonneg (α := ℝ) k]
      simp only [t]; linarith
    refine obj_le_of_strict_limit_slater hφ_lim hf_succ hstep_min hanchor_cont fun j ↦ ?_
    have hconc := (hhat_conc j).2 (mem_univ xSl) (mem_univ z) h1t_pos.le ht_nonneg
      (sub_add_cancel 1 (t k))
    rw [smul_eq_mul, smul_eq_mul] at hconc
    have hpos1 : 0 < (1 - t k) * hHat j xStar xSl := mul_pos h1t_pos (hxSl j)
    have hnonneg2 : 0 ≤ t k * hHat j xStar z := mul_nonneg ht_nonneg (hz j)
    linarith
  have hf_seg_lim : Tendsto (fun k : ℕ ↦ f ((1 - t k) • xSl + t k • z)) atTop (𝓝 (f z)) :=
    (hf_cont.tendsto z).comp (tendsto_slater_line_segment xSl z)
  exact ge_of_tendsto' hf_seg_lim hseg_le

end LimitOptimality

/-! ### 3. Marks–Wright (1978) KKT Stationary-Point Convergence -/

section MarksWrightConvergence

variable {E ιIneq : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ιIneq]

/-- **Marks–Wright (1978) KKT stationary-point convergence theorem**: let
`P : NonlinearProgram E Empty ιIneq` have a convex objective `P.obj` on `Set.univ` differentiable
at `xStar`, and let `(x n)` have a subsequence `x ∘ φ` converging to `xStar` such that:
1. `n ↦ P.obj (x n)` is antitone,
2. each `x (n + 1)` minimizes `P.obj` over `{z | ∀ j, 0 ≤ hHat j (x n) z}`,
3. each surrogate `hHat j` is jointly continuous at `(xStar, xStar)` with `0 ≤ hHat j (x n) (x n)`
   and continuous in its anchor `y` at `xStar` for every `z`,
4. each limit surrogate `hHat j xStar` is concave on `Set.univ`, differentiable at `xStar`, and
   satisfies Slater's condition (`∃ xSl, ∀ j, 0 < hHat j xStar xSl`),
5. value tightness (`hHat j xStar xStar = P.ineqCon j xStar`) and positive-scaled derivative
   tangency (`fderiv ℝ (hHat j xStar) xStar = c j • fderiv ℝ (P.ineqCon j) xStar` with `0 ≤ c j`)
   hold at `xStar`.
Then `xStar` is a KKT stationary point of `P`. -/
theorem exists_isKKTPoint_of_innerApprox_subseq
    (P : NonlinearProgram E Empty ιIneq)
    {hHat : ιIneq → E → E → ℝ} {x : ℕ → E} {φ : ℕ → ℕ} {xStar : E} {c : ιIneq → ℝ}
    (hf_conv : ConvexOn ℝ Set.univ P.obj)
    (hf_diff : DifferentiableAt ℝ P.obj xStar)
    (hφ_mono : StrictMono φ)
    (hφ_lim : Tendsto (x ∘ φ) atTop (𝓝 xStar))
    (hf_anti : Antitone (fun n ↦ P.obj (x n)))
    (hstep_min : ∀ n, IsMinOn P.obj {z | ∀ j, 0 ≤ hHat j (x n) z} (x (n + 1)))
    (hdiag_nonneg : ∀ n j, 0 ≤ hHat j (x n) (x n))
    (hjoint_cont : ∀ j, ContinuousAt (Function.uncurry (hHat j)) (xStar, xStar))
    (hanchor_cont : ∀ j z, ContinuousAt (fun y ↦ hHat j y z) xStar)
    (hhat_conc : ∀ j, ConcaveOn ℝ Set.univ (hHat j xStar))
    (hhat_diff : ∀ j, DifferentiableAt ℝ (hHat j xStar) xStar)
    (hSlater : ∃ xSl : E, ∀ j, 0 < hHat j xStar xSl)
    (hval : ∀ j, hHat j xStar xStar = P.ineqCon j xStar)
    (hc_nonneg : ∀ j, 0 ≤ c j)
    (hderiv : ∀ j, fderiv ℝ (hHat j xStar) xStar = c j • fderiv ℝ (P.ineqCon j) xStar) :
    ∃ lam : ιIneq → ℝ, P.IsKKTPoint xStar isEmptyElim lam := by
  have hf_cont : Continuous P.obj := continuousOn_univ.1 (hf_conv.continuousOn isOpen_univ)
  obtain ⟨hxStar_mem, hxStar_min⟩ := isMinOn_of_innerApprox_subseq hf_cont hφ_mono hφ_lim
    hf_anti hstep_min hdiag_nonneg hjoint_cont hanchor_cont hhat_conc hSlater
  let g : ιIneq → E → ℝ := fun j z ↦ -hHat j xStar z
  let A : E →L[ℝ] EuclideanSpace ℝ Empty := 0
  let b : EuclideanSpace ℝ Empty := 0
  have hg_conv : ∀ j, ConvexOn ℝ Set.univ (g j) := fun j ↦ (hhat_conc j).neg
  have hg_diff : ∀ j, DifferentiableAt ℝ (g j) xStar := fun j ↦ (hhat_diff j).neg
  have hSlaterStd : HasStdSlater Set.univ g A b := by
    obtain ⟨xSl, hxSl⟩ := hSlater
    exact ⟨xSl, mem_univ xSl, fun j ↦ neg_lt_zero.2 (hxSl j), by simp [A, b]⟩
  have hxStarStd : IsStdConvexFeasible Set.univ g A b xStar :=
    ⟨mem_univ xStar, fun j ↦ neg_nonpos.2 (hxStar_mem j), by simp [A, b]⟩
  have hminStd : IsMinOn P.obj (stdConvexFeasibleSet Set.univ g A b) xStar := fun z hz ↦
    hxStar_min fun j ↦ neg_nonpos.1 (hz.2.1 j)
  obtain ⟨lamSub, ν, hStdKKT⟩ := exists_isStdKKT_univ_of_isMinOn_of_hasStdSlater hf_conv hg_conv
    hf_diff hg_diff hSlaterStd hxStarStd hminStd
  have hkkt_sub : (stdConvexToNLP P.obj g A b).IsKKTPoint xStar isEmptyElim lamSub := by
    have h0 := (isStdKKT_univ_iff_isKKTPoint P.obj g A b xStar lamSub ν).1 hStdKKT
    rwa [show (-ν.ofLp : Empty → ℝ) = isEmptyElim from funext isEmptyElim] at h0
  refine ⟨fun j ↦ c j * lamSub j, hkkt_sub.of_innerApprox_scaled (c := c)
    (stdConvexToNLP_obj P.obj g A b) (fun j ↦ ?_) hc_nonneg (fun j ↦ ?_)⟩
  · rw [stdConvexToNLP_ineqCon]; simp [g, hval j]
  · have hfun : (stdConvexToNLP P.obj g A b).ineqCon j = hHat j xStar := by
      ext z; rw [stdConvexToNLP_ineqCon]; simp [g]
    rw [hfun, hderiv j]

end MarksWrightConvergence

end NonlinearProgram

/-! ### 4. Concrete Nonconvex Inner-Approximation and Slater-Failure Witnesses -/

section Witnesses

private lemma convex_combo_sq_sub {a b u v : ℝ} (hab : a + b = 1) :
    a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; ring

private lemma hasFDerivAt_coord_eucl {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp k)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (Pi.single k (1 : ℝ)))) x := by
  let ek : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Pi.single k (1 : ℝ))
  have hfun : (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp k) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ek := by
    ext y; simp [ek, PiLp.inner_apply]
  rw [hfun]; exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) ek).hasFDerivAt

private lemma fderiv_coord_eucl {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin n) ↦ y.ofLp k) x =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (Pi.single k (1 : ℝ))) :=
  (hasFDerivAt_coord_eucl k x).fderiv

private lemma hasFDerivAt_sub_sq_coord_eucl {n : ℕ} (k : Fin n) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y.ofLp k - c) ^ 2)
      ((2 * (x.ofLp k - c)) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (Pi.single k (1 : ℝ)))) x := by
  have h := ((hasFDerivAt_coord_eucl k x).sub_const c).pow 2
  convert h using 1; ext v; simp [pow_one, mul_assoc]

private lemma hasFDerivAt_sq_coord_eucl {n : ℕ} (k : Fin n) (x : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ (y.ofLp k) ^ 2)
      ((2 * x.ofLp k) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))
        (WithLp.toLp 2 (Pi.single k (1 : ℝ)))) x := by
  simpa only [sub_zero] using hasFDerivAt_sub_sq_coord_eucl k 0 x

private lemma basis_inner_self_eucl {n : ℕ} (k : Fin n) :
    inner ℝ (WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin n))
      (WithLp.toLp 2 (Pi.single k (1 : ℝ)) : EuclideanSpace ℝ (Fin n)) = 1 := by
  rw [PiLp.inner_apply]; simp [Pi.single_apply]

/-- **Positive nonconvex inner-approximation witness on `EuclideanSpace ℝ (Fin 2)`**:
minimizing `f x = (x 0 - 2) ^ 2 + (x 1) ^ 2` subject to the nonconvex parabolic constraint
`ineqCon 0 x = (x 1) ^ 2 - x 0 ≥ 0` via the concave first-order linearization
`hHat 0 y x = 2 * y 1 * x 1 - (y 1) ^ 2 - x 0` satisfies the global inner-approximation bound
`hHat 0 y x ≤ ineqCon 0 x` with diagonal tightness `hHat 0 y y = ineqCon 0 y`, has a nonconvex
feasible set, and `exists_isKKTPoint_of_innerApprox_subseq` yields a KKT multiplier `lam 0 > 0` at
`xStar = 0`. -/
theorem exists_nonconvex_innerApprox_isKKTPoint_fin2 :
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x.ofLp 0 - 2) ^ 2 + (x.ofLp 1) ^ 2
    let P : NonlinearProgram (EuclideanSpace ℝ (Fin 2)) Empty (Fin 1) :=
      ⟨f, isEmptyElim, fun _ x ↦ (x.ofLp 1) ^ 2 - x.ofLp 0⟩
    let hHat : Fin 1 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun _ y x ↦ 2 * y.ofLp 1 * x.ofLp 1 - (y.ofLp 1) ^ 2 - x.ofLp 0
    ¬ Convex ℝ P.feasibleSet ∧
      (∀ y x, hHat 0 y x ≤ P.ineqCon 0 x) ∧
      (∀ y, hHat 0 y y = P.ineqCon 0 y) ∧
      ∃ lam : Fin 1 → ℝ, P.IsKKTPoint 0 isEmptyElim lam ∧ 0 < lam 0 := by
  intro f P hHat
  have hnot_conv : ¬ Convex ℝ P.feasibleSet := by
    intro hconv
    let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    have hp₁ : p₁ ∈ P.feasibleSet :=
      ⟨isEmptyElim, fun j ↦ by fin_cases j; norm_num [P, p₁]⟩
    have hp₂ : p₂ ∈ P.feasibleSet :=
      ⟨isEmptyElim, fun j ↦ by fin_cases j; norm_num [P, p₂]⟩
    have hmid := hconv hp₁ hp₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    have h0 := hmid.2 0
    norm_num [P, p₁, p₂] at h0
  have hinner_le : ∀ y x, hHat 0 y x ≤ P.ineqCon 0 x := fun y x ↦ by
    simp only [hHat, P]
    nlinarith [sq_nonneg (x.ofLp 1 - y.ofLp 1)]
  have htight : ∀ y, hHat 0 y y = P.ineqCon 0 y := fun y ↦ by
    simp only [hHat, P]; ring
  have hf_conv : ConvexOn ℝ Set.univ P.obj := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [P, f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hshift : a * x.ofLp 0 + b * y.ofLp 0 - 2 = a * (x.ofLp 0 - 2) + b * (y.ofLp 0 - 2) := by
      linear_combination 2 * hab
    rw [hshift]
    have hid₀ := convex_combo_sq_sub (u := x.ofLp 0 - 2) (v := y.ofLp 0 - 2) hab
    have hid₁ := convex_combo_sq_sub (u := x.ofLp 1) (v := y.ofLp 1) hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.ofLp 0 - 2 - (y.ofLp 0 - 2))),
      mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.ofLp 1 - y.ofLp 1))]
  have hf_diff : DifferentiableAt ℝ P.obj 0 :=
    ((hasFDerivAt_sub_sq_coord_eucl 0 2 0).fun_add
      (hasFDerivAt_sq_coord_eucl 1 0)).differentiableAt
  have hstep_min : ∀ _ : ℕ, IsMinOn P.obj {z | ∀ j, 0 ≤ hHat j 0 z} 0 := fun _ z hz ↦ by
    have hz0 : z.ofLp 0 ≤ 0 := by
      have h0 := hz 0
      simp only [hHat, PiLp.zero_apply] at h0
      linarith
    change P.obj 0 ≤ P.obj z
    simp only [P, f, PiLp.zero_apply]
    nlinarith [sq_nonneg (z.ofLp 1)]
  have hjoint_cont0 : ContinuousAt (Function.uncurry (hHat 0)) (0, 0) := by
    have hc0 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.1.ofLp 1) := (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_fst)
    have hc1 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.2.ofLp 1) := (continuous_apply 1).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    have hc2 : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
        p.2.ofLp 0) := (continuous_apply 0).comp ((PiLp.continuous_ofLp 2 _).comp continuous_snd)
    have hcont : Continuous (Function.uncurry (hHat 0)) :=
      (((continuous_const.mul hc0).mul hc1).sub (hc0.pow 2)).sub hc2
    exact hcont.continuousAt
  have hanchor_cont0 : ∀ z, ContinuousAt (fun y ↦ hHat 0 y z) 0 := fun z ↦ by
    have hc : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦ y.ofLp 1) :=
      (continuous_apply 1).comp (PiLp.continuous_ofLp 2 _)
    exact ((((continuous_const.mul hc).mul continuous_const).sub (hc.pow 2)).sub
      continuous_const).continuousAt
  have hhat_conc0 : ConcaveOn ℝ Set.univ (hHat 0 0) := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [hHat, PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linarith
  have hhat_diff0 : DifferentiableAt ℝ (hHat 0 0) 0 := by
    have hfun : hHat 0 0 = fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x.ofLp 0) := by
      ext x; simp [hHat]
    rw [hfun]
    exact (hasFDerivAt_coord_eucl 0 0).differentiableAt.neg
  have hSlater : ∃ xSl : EuclideanSpace ℝ (Fin 2), ∀ j : Fin 1, 0 < hHat j 0 xSl :=
    ⟨WithLp.toLp 2 ![-1, 0], fun j ↦ by fin_cases j; norm_num [hHat]⟩
  have hderiv_eq0 : fderiv ℝ (hHat 0 0) 0 = (1 : ℝ) • fderiv ℝ (P.ineqCon 0) 0 := by
    have hfun0 : hHat 0 0 = fun x : EuclideanSpace ℝ (Fin 2) ↦ -(x.ofLp 0) := by
      ext x; simp [hHat]
    have hsq1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 1) ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
      simpa using hasFDerivAt_sq_coord_eucl 1 0
    have hP0 : HasFDerivAt (P.ineqCon 0)
        ((0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) -
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
            (WithLp.toLp 2 (Pi.single 0 (1 : ℝ)))) 0 :=
      hsq1.fun_sub (hasFDerivAt_coord_eucl 0 0)
    rw [hfun0, fderiv_fun_neg, fderiv_coord_eucl 0 0, hP0.fderiv, zero_sub, one_smul]
  obtain ⟨lam, hkkt⟩ := P.exists_isKKTPoint_of_innerApprox_subseq (c := fun _ ↦ 1)
    hf_conv hf_diff strictMono_id tendsto_const_nhds antitone_const hstep_min
    (fun _ j ↦ by fin_cases j; simp [hHat])
    (fun j ↦ by fin_cases j; exact hjoint_cont0)
    (fun j z ↦ by fin_cases j; exact hanchor_cont0 z)
    (fun j ↦ by fin_cases j; exact hhat_conc0)
    (fun j ↦ by fin_cases j; exact hhat_diff0)
    hSlater (fun j ↦ by fin_cases j; exact htight 0)
    (fun _ ↦ zero_le_one)
    (fun j ↦ by fin_cases j; exact hderiv_eq0)
  refine ⟨hnot_conv, hinner_le, htight, lam, hkkt, ?_⟩
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have hf_fderiv : fderiv ℝ P.obj 0 =
      (-4 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0 +
        (0 : ℝ) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))
          (WithLp.toLp 2 (Pi.single 1 (1 : ℝ))) := by
    have h := (hasFDerivAt_sub_sq_coord_eucl (0 : Fin 2) 2 0).fun_add
      (hasFDerivAt_sq_coord_eucl (1 : Fin 2) 0)
    convert h.fderiv using 2
    · norm_num [e0]
    · norm_num
  have hg_fderiv : fderiv ℝ (P.ineqCon 0) 0 =
      -InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) e0 := by
    have hsq1 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x.ofLp 1) ^ 2)
        (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 2))) 0 := by
      simpa using hasFDerivAt_sq_coord_eucl 1 0
    have hP0 := hsq1.fun_sub (hasFDerivAt_coord_eucl 0 0)
    rw [hP0.fderiv, zero_sub]
  have hstat := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ L e0)
    hkkt.stationarity
  simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_one,
    sub_apply, smul_apply, hf_fderiv, hg_fderiv, neg_apply, zero_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, add_zero, zero_smul] at hstat
  rw [basis_inner_self_eucl (0 : Fin 2)] at hstat
  linarith

/-- **Slater-failure sharpness counterexample on `EuclideanSpace ℝ (Fin 1)`**: for `f x = x 0`
and concave constraint `ineqCon 0 x = -(x 0) ^ 2 ≥ 0`, `0` is the unique global minimizer on
`P.feasibleSet`, all smoothness and convexity hypotheses hold, Slater's condition fails at `0`,
and no KKT multiplier `lam : Fin 1 → ℝ` exists at `0`. -/
theorem exists_concave_min_no_slater_not_isKKTPoint_fin1 :
    let P : NonlinearProgram (EuclideanSpace ℝ (Fin 1)) Empty (Fin 1) :=
      ⟨fun x ↦ x.ofLp 0, isEmptyElim, fun _ x ↦ -((x.ofLp 0) ^ 2)⟩
    ConvexOn ℝ Set.univ P.obj ∧ (∀ j, ConcaveOn ℝ Set.univ (P.ineqCon j)) ∧
      P.IsFeasible 0 ∧ IsMinOn P.obj P.feasibleSet 0 ∧
      (∀ y ∈ P.feasibleSet, y = 0) ∧
      (¬ ∃ xSl : EuclideanSpace ℝ (Fin 1), ∀ j, 0 < P.ineqCon j xSl) ∧
      ¬ ∃ lam : Fin 1 → ℝ, P.IsKKTPoint 0 isEmptyElim lam := by
  intro P
  let e0 : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (Pi.single 0 (1 : ℝ))
  have hf_conv : ConvexOn ℝ Set.univ P.obj :=
    ⟨convex_univ, fun _ _ _ _ _ _ _ _ _ ↦ by simp [P]⟩
  have hg_conc : ∀ j : Fin 1, ConcaveOn ℝ Set.univ (P.ineqCon j) := fun j ↦ by
    fin_cases j
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [P, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hid := convex_combo_sq_sub (u := x.ofLp 0) (v := y.ofLp 0) hab
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x.ofLp 0 - y.ofLp 0))]
  have hfeas0 : P.IsFeasible 0 := ⟨isEmptyElim, fun _ ↦ by simp [P]⟩
  have hfeas_eq : ∀ y ∈ P.feasibleSet, y = 0 := fun y hy ↦ by
    have hz : y.ofLp 0 = 0 := by nlinarith [hy.2 0, sq_nonneg (y.ofLp 0)]
    ext i; fin_cases i; exact hz
  have hmin : IsMinOn P.obj P.feasibleSet 0 := fun y hy ↦ by
    change P.obj 0 ≤ P.obj y; rw [hfeas_eq y hy]
  have hnot_slater : ¬ ∃ xSl : EuclideanSpace ℝ (Fin 1), ∀ j, 0 < P.ineqCon j xSl := by
    rintro ⟨xSl, hxSl⟩; linarith [hxSl 0, sq_nonneg (xSl.ofLp 0)]
  have hnot_kkt : ¬ ∃ lam : Fin 1 → ℝ, P.IsKKTPoint 0 isEmptyElim lam := by
    rintro ⟨lam, hkkt⟩
    have hf_fderiv : fderiv ℝ P.obj 0 =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 1)) e0 :=
      fderiv_coord_eucl 0 0
    have hg_fderiv : fderiv ℝ (P.ineqCon 0) 0 = 0 := by
      have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ (y.ofLp 0) ^ 2)
          (0 : StrongDual ℝ (EuclideanSpace ℝ (Fin 1))) 0 := by
        simpa using hasFDerivAt_sq_coord_eucl 0 0
      have hneg := hsq.fun_neg
      rw [neg_zero] at hneg
      exact hneg.fderiv
    have hstat := congr_arg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 1)) ↦ L e0)
      hkkt.stationarity
    simp only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero, Fin.sum_univ_one,
      sub_apply, smul_apply, hf_fderiv, hg_fderiv, zero_apply,
      smul_eq_mul, mul_zero, InnerProductSpace.toDual_apply_apply] at hstat
    rw [basis_inner_self_eucl (0 : Fin 1)] at hstat
    norm_num at hstat
  exact ⟨hf_conv, hg_conc, hfeas0, hmin, hfeas_eq, hnot_slater, hnot_kkt⟩

end Witnesses

end Optimization

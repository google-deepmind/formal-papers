/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Compact
public import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Linear Information Complexity and Optimal Adaptive Recovery

This module develops deterministic linear-information complexity and optimal adaptive recovery
for bounded and compact operators between normed and Hilbert spaces, together with bijection and
unconditional-sum invariance theorems for `TauCeti.decreasingRearrangement`.

For a bounded linear map `T : E →L[𝕜] F` and error tolerance `ε : ℝ`,
`ContinuousLinearMap.infoComplexity T ε` is the least rank/information budget `n : ℕ` for which
the `n`-th approximation number satisfies `(T.singularValue n : ℝ) ≤ ε`. Deterministic adaptive
linear-information algorithms of budget `n` are modeled by the decision tree
`ContinuousLinearMap.AdaptiveLinearAlgorithm 𝕜 E F n`, where each internal node measures a
continuous linear functional `E →L[𝕜] 𝕜` and branches adaptively on its scalar outcome.

* **Optimality lower bound.** Every budget-`n` adaptive linear-information algorithm
  `A : AdaptiveLinearAlgorithm 𝕜 E F n` agrees with `A.eval 0` on the kernel of an `n`-functional
  continuous linear map `E →L[𝕜] (Fin n → 𝕜)` (`AdaptiveLinearAlgorithm.exists_ker_eq_eval_zero`).
  On a complete inner product space, testing antipodal unit vectors in that kernel bounds the
  restricted operator norm on `(ker L)ᗮᗮ = ker L`, giving
  `(T.singularValue n : ℝ) ≤ r` (`singularValue_le_of_adaptiveLinearAlgorithm`).
* **Optimal non-adaptive achievability.** For a compact operator `T : E →L[𝕜] F` from a Hilbert
  space to an inner product space, truncating the Schmidt expansion from
  `IsCompactOperator.exists_orthonormal_hasSum_rankOne` to the at most `n` singular vectors above
  `aₙ(T)` gives a budget-`n` linear-information algorithm whose worst-case closed-unit-ball error
  is at most `(T.singularValue n : ℝ)` (`exists_adaptiveLinearAlgorithm_error_le_singularValue`).
  Consequently, `T.infoComplexity ε` equals the minimum adaptive linear-information budget
  achieving closed-unit-ball error `≤ ε` (`infoComplexity_eq_sInf_adaptiveLinearAlgorithm`).
* **Decreasing-rearrangement bijections and sums.** For a cofinally null family `r : ι → ℝ`,
  the positive entries of `decreasingRearrangement r` biject onto the positive entries of `r`
  preserving values (`Function.exists_equiv_decreasingRearrangement_pos`), yielding an equivalence
  `ℕ ≃ ι` when `r` is everywhere positive on an infinite index type
  (`Function.exists_equiv_decreasingRearrangement`), as well as `Summable` equivalence and `tsum`
  equality for functions vanishing at `0`.

## Main declarations

* `ContinuousLinearMap.infoComplexity`, `ContinuousLinearMap.infoComplexity_def`,
  `ContinuousLinearMap.infoComplexity_zero_op`, `ContinuousLinearMap.infoComplexity_of_norm_le`,
  `ContinuousLinearMap.singularValue_infoComplexity_le`,
  `ContinuousLinearMap.infoComplexity_le_iff`, `ContinuousLinearMap.lt_infoComplexity_iff`,
  `ContinuousLinearMap.infoComplexity_antitoneOn`, `ContinuousLinearMap.tendsto_infoComplexity`:
  linear information complexity and its monotone/asymptotic calculus.
* `ContinuousLinearMap.AdaptiveLinearAlgorithm`,
  `ContinuousLinearMap.AdaptiveLinearAlgorithm.eval`,
  `ContinuousLinearMap.AdaptiveLinearAlgorithm.eval_halt`,
  `ContinuousLinearMap.AdaptiveLinearAlgorithm.eval_branch`,
  `ContinuousLinearMap.AdaptiveLinearAlgorithm.exists_ker_eq_eval_zero`: adaptive
  linear-information decision trees and their constant-value kernels.
* `ContinuousLinearMap.singularValue_le_of_adaptiveLinearAlgorithm`,
  `ContinuousLinearMap.infoComplexity_le_of_adaptiveLinearAlgorithm`,
  `ContinuousLinearMap.exists_adaptiveLinearAlgorithm_error_le_singularValue`,
  `ContinuousLinearMap.infoComplexity_eq_sInf_adaptiveLinearAlgorithm`: adaptive optimality lower
  bound, Schmidt truncation achievability, and exact `sInf` characterization.
* `ContinuousLinearMap.infoComplexity_euclideanTwo_id_half`,
  `ContinuousLinearMap.not_exists_adaptiveLinearAlgorithm_euclideanTwo_id_one`,
  `ContinuousLinearMap.exists_adaptiveLinearAlgorithm_euclideanTwo_id_two`: concrete witnesses on
  `EuclideanSpace ℝ (Fin 2)`.
* `Function.exists_equiv_decreasingRearrangement_pos`,
  `Function.exists_equiv_decreasingRearrangement`,
  `Function.summable_comp_decreasingRearrangement_iff`,
  `Function.tsum_comp_decreasingRearrangement_eq`: decreasing-rearrangement bijections and
  infinite sum invariance.

## References

* Onyekachi Emenike, Fred J. Hickernell, Peter Kritzer, *A unified treatment of tractability for
  approximation problems defined on Hilbert spaces*, arXiv:2310.17777 (2023) (source licensed
  under CC BY 4.0).
-/

public section

open Filter Topology InnerProductSpace
open scoped InnerProductSpace NNReal

namespace ContinuousLinearMap

/-! ### Linear Information Complexity -/

section InfoComplexity

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- The linear information complexity of `T : E →L[𝕜] F` at tolerance `ε : ℝ`, defined as the
least integer `n` for which the `n`-th approximation number satisfies `(T.singularValue n : ℝ) ≤ ε`.
When `T.singularValue` tends to `0` and `0 < ε`, the defining set is nonempty and this is a
genuine minimum. -/
noncomputable def infoComplexity (T : E →L[𝕜] F) (ε : ℝ) : ℕ :=
  sInf {n : ℕ | (T.singularValue n : ℝ) ≤ ε}

/-- Definitional formula for `ContinuousLinearMap.infoComplexity`. -/
theorem infoComplexity_def (T : E →L[𝕜] F) (ε : ℝ) :
    T.infoComplexity ε = sInf {n : ℕ | (T.singularValue n : ℝ) ≤ ε} := by
  rw [infoComplexity]

/-- The zero operator has information complexity `0` at every nonnegative tolerance. -/
@[simp]
theorem infoComplexity_zero_op {ε : ℝ} (hε : 0 ≤ ε) :
    (0 : E →L[𝕜] F).infoComplexity ε = 0 := by
  refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
  simpa using hε

/-- If `‖T‖ ≤ ε`, then `T.infoComplexity ε = 0`. -/
theorem infoComplexity_of_norm_le (T : E →L[𝕜] F) {ε : ℝ} (hε : ‖T‖ ≤ ε) :
    T.infoComplexity ε = 0 := by
  refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
  simpa using hε

private lemma nonempty_setOf_singularValue_le {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    {n : ℕ | (T.singularValue n : ℝ) ≤ ε}.Nonempty := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((NNReal.tendsto_coe.mpr hT).eventually_le_const hε)
  exact ⟨N, hN N le_rfl⟩

/-- When `T.singularValue` tends to `0` and `0 < ε`, the approximation number at
`T.infoComplexity ε` is at most `ε`. -/
theorem singularValue_infoComplexity_le {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    (T.singularValue (T.infoComplexity ε) : ℝ) ≤ ε :=
  Nat.sInf_mem (nonempty_setOf_singularValue_le hT hε)

/-- When `T.singularValue` tends to `0` and `0 < ε`, `T.infoComplexity ε ≤ n` if and only if
`(T.singularValue n : ℝ) ≤ ε`. -/
theorem infoComplexity_le_iff {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) {n : ℕ} :
    T.infoComplexity ε ≤ n ↔ (T.singularValue n : ℝ) ≤ ε := by
  refine ⟨fun hn ↦ ?_, fun hn ↦ Nat.sInf_le hn⟩
  have hanti : (T.singularValue n : ℝ) ≤ T.singularValue (T.infoComplexity ε) :=
    NNReal.coe_le_coe.mpr (T.antitone_singularValue hn)
  exact hanti.trans (singularValue_infoComplexity_le hT hε)

/-- When `T.singularValue` tends to `0` and `0 < ε`, `n < T.infoComplexity ε` if and only if
`ε < (T.singularValue n : ℝ)`. -/
theorem lt_infoComplexity_iff {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) {n : ℕ} :
    n < T.infoComplexity ε ↔ ε < (T.singularValue n : ℝ) := by
  rw [← not_le, ← not_le, infoComplexity_le_iff hT hε]

/-- When `T.singularValue` tends to `0`, `T.infoComplexity` is antitone on `(0, ∞)`. -/
theorem infoComplexity_antitoneOn {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) :
    AntitoneOn T.infoComplexity (Set.Ioi 0) := by
  intro ε₁ hε₁ ε₂ hε₂ h₁₂
  refine (infoComplexity_le_iff hT hε₂).mpr ?_
  exact (singularValue_infoComplexity_le hT hε₁).trans h₁₂

/-- When `T.singularValue` tends to `0` and remains strictly positive at every index,
`T.infoComplexity ε → ∞` as `ε → 0⁺`. -/
theorem tendsto_infoComplexity {T : E →L[𝕜] F}
    (hT : Tendsto T.singularValue atTop (𝓝 0)) (hTpos : ∀ n, 0 < T.singularValue n) :
    Tendsto T.infoComplexity (𝓝[>] 0) atTop := by
  refine tendsto_atTop.mpr fun N ↦ ?_
  have hpos : (0 : ℝ) < T.singularValue N := NNReal.coe_pos.mpr (hTpos N)
  have hmem : Set.Ioo (0 : ℝ) (T.singularValue N) ∈ 𝓝[>] (0 : ℝ) :=
    inter_mem_nhdsWithin _ (Iio_mem_nhds hpos)
  filter_upwards [hmem] with ε hε
  exact ((lt_infoComplexity_iff hT hε.1).mpr hε.2).le

end InfoComplexity

/-! ### Adaptive Linear-Information Algorithms -/

section AdaptiveAlgorithm

/-- Deterministic adaptive linear-information algorithm of budget `n : ℕ` on input space `E` over
`𝕜` with output space `F`: either `halt` with a constant output, or `branch` by evaluating a
continuous linear functional `E →L[𝕜] 𝕜` and choosing a sub-algorithm of budget `n` based on the
observed scalar value. -/
inductive AdaptiveLinearAlgorithm (𝕜 E F : Type*) [NontriviallyNormedField 𝕜]
    [SeminormedAddCommGroup E] [NormedSpace 𝕜 E] : ℕ → Type _ where
  | halt {n : ℕ} (output : F) : AdaptiveLinearAlgorithm 𝕜 E F n
  | branch {n : ℕ} (functional : E →L[𝕜] 𝕜)
      (next : 𝕜 → AdaptiveLinearAlgorithm 𝕜 E F n) : AdaptiveLinearAlgorithm 𝕜 E F (n + 1)

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace AdaptiveLinearAlgorithm

/-- Evaluate a deterministic adaptive linear-information algorithm on an input `x : E`. -/
def eval : ∀ {n : ℕ}, AdaptiveLinearAlgorithm 𝕜 E F n → E → F
  | _, .halt output, _ => output
  | _, .branch functional next, x => (next (functional x)).eval x

@[simp]
theorem eval_halt {n : ℕ} (output : F) (x : E) :
    (AdaptiveLinearAlgorithm.halt (𝕜 := 𝕜) (E := E) output :
      AdaptiveLinearAlgorithm 𝕜 E F n).eval x = output := by
  rw [eval]

@[simp]
theorem eval_branch {n : ℕ} (functional : E →L[𝕜] 𝕜)
    (next : 𝕜 → AdaptiveLinearAlgorithm 𝕜 E F n) (x : E) :
    (AdaptiveLinearAlgorithm.branch functional next).eval x =
      (next (functional x)).eval x := by
  rw [eval]

/-- Every budget-`n` adaptive linear-information algorithm is constant along the kernel of some
continuous linear map `E →L[𝕜] (Fin n → 𝕜)` (constructed along the zero-observation path). -/
theorem exists_ker_eq_eval_zero {n : ℕ} (A : AdaptiveLinearAlgorithm 𝕜 E F n) :
    ∃ L : E →L[𝕜] (Fin n → 𝕜),
      ∀ x ∈ LinearMap.ker (L : E →ₗ[𝕜] (Fin n → 𝕜)), A.eval x = A.eval 0 := by
  induction A with
  | halt output =>
    refine ⟨0, fun x _ ↦ ?_⟩
    simp
  | @branch m functional next ih =>
    obtain ⟨L₀, hL₀⟩ := ih 0
    let coords : Fin (m + 1) → E →L[𝕜] 𝕜 :=
      Fin.cases functional fun j ↦
        ContinuousLinearMap.comp
          (ContinuousLinearMap.proj (R := 𝕜) (φ := fun _ : Fin m ↦ 𝕜) j) L₀
    let L : E →L[𝕜] (Fin (m + 1) → 𝕜) := ContinuousLinearMap.pi coords
    refine ⟨L, fun x hx ↦ ?_⟩
    have hLx : L x = 0 := LinearMap.mem_ker.mp hx
    have hfx : functional x = 0 := by
      have h0 := congrFun hLx 0
      simpa [L, coords] using h0
    have hx₀ : x ∈ LinearMap.ker (L₀ : E →ₗ[𝕜] (Fin m → 𝕜)) := by
      rw [LinearMap.mem_ker]
      ext j
      have hj := congrFun hLx j.succ
      simpa [L, coords] using hj
    simp only [eval_branch, hfx, map_zero]
    exact hL₀ x hx₀

private def ofFinLE {m n : ℕ} (h : m ≤ n) (φ : Fin m → E →L[𝕜] 𝕜) (g : (Fin m → 𝕜) → F) :
    AdaptiveLinearAlgorithm 𝕜 E F n :=
  match m, n, h with
  | 0, _, _ => .halt (g Fin.elim0)
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ + 1, _ + 1, h =>
    .branch (φ 0) fun c ↦
      ofFinLE (Nat.le_of_succ_le_succ h) (fun k ↦ φ k.succ) (fun cs ↦ g (Fin.cons c cs))

private theorem eval_ofFinLE :
    ∀ {m n : ℕ} (h : m ≤ n) (φ : Fin m → E →L[𝕜] 𝕜) (g : (Fin m → 𝕜) → F) (x : E),
      (ofFinLE h φ g).eval x = g (fun k ↦ φ k x)
  | 0, _, _, φ, g, x => by
    simp only [ofFinLE, eval_halt]
    congr 1
    exact funext fun k ↦ k.elim0
  | _ + 1, 0, h, _, _, _ => absurd h (Nat.not_succ_le_zero _)
  | m + 1, n + 1, h, φ, g, x => by
    simp only [ofFinLE, eval_branch]
    rw [eval_ofFinLE (Nat.le_of_succ_le_succ h)]
    congr 1
    ext k
    refine Fin.cases ?_ ?_ k <;> simp

end AdaptiveLinearAlgorithm

end AdaptiveAlgorithm

/-! ### Optimality Lower Bound -/

section OptimalityLowerBound

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- **Adaptive optimality lower bound.** No deterministic adaptive linear-information algorithm of
budget `n` can approximate `T : E →L[𝕜] F` on the closed unit ball of a Hilbert space `E` within
worst-case error strictly smaller than `(T.singularValue n : ℝ)`. -/
theorem singularValue_le_of_adaptiveLinearAlgorithm (T : E →L[𝕜] F) {n : ℕ}
    (A : AdaptiveLinearAlgorithm 𝕜 E F n) {r : ℝ}
    (hA : ∀ x ∈ Metric.closedBall (0 : E) 1, ‖T x - A.eval x‖ ≤ r) :
    (T.singularValue n : ℝ) ≤ r := by
  have hr0 : 0 ≤ r := (norm_nonneg (T 0 - A.eval 0)).trans (hA 0 (by simp))
  obtain ⟨L, hL⟩ := A.exists_ker_eq_eval_zero
  let K : Submodule 𝕜 E := LinearMap.ker (L : E →ₗ[𝕜] (Fin n → 𝕜))
  let U : Submodule 𝕜 E := Kᗮ
  have hU : Module.rank 𝕜 U ≤ n := by
    have hdisj : Disjoint U (LinearMap.ker (L : E →ₗ[𝕜] (Fin n → 𝕜))) :=
      K.orthogonal_disjoint.symm
    have hrankL : (L : E →ₗ[𝕜] (Fin n → 𝕜)).rank ≤ n := by
      rw [LinearMap.rank]
      refine (Submodule.rank_le _).trans_eq ?_
      rw [← Module.finrank_eq_rank, Module.finrank_pi, Fintype.card_fin]
    have hle := (Submodule.lift_rank_le_of_disjoint_ker hdisj).trans
      (Cardinal.lift_le.mpr hrankL)
    rwa [Cardinal.lift_natCast, Cardinal.lift_le_natCast_iff] at hle
  have hKclosed : IsClosed (K : Set E) := isClosed_singleton.preimage L.continuous
  have hUorth : Uᗮ = K := by
    dsimp [U]
    rw [Submodule.orthogonal_orthogonal_eq_closure]
    exact hKclosed.submodule_topologicalClosure_eq
  refine (NNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm_comp_orthogonal hU)).trans ?_
  refine ContinuousLinearMap.opNorm_le_bound _ hr0 fun x ↦ ?_
  have hxK : (x : E) ∈ K := hUorth ▸ x.property
  rcases eq_or_ne (x : E) 0 with hx0 | hx0
  · simp [hx0]
  have hxpos : 0 < ‖(x : E)‖ := norm_pos_iff.mpr hx0
  let u : E := ((‖(x : E)‖⁻¹ : ℝ) : 𝕜) • (x : E)
  have huK : u ∈ K := K.smul_mem _ hxK
  have hnegK : -u ∈ K := K.neg_mem huK
  have hunorm : ‖u‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm, inv_mul_cancel₀ hxpos.ne']
  have hball_u : u ∈ Metric.closedBall (0 : E) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, hunorm]
  have hball_neg : -u ∈ Metric.closedBall (0 : E) 1 := by
    simp [Metric.mem_closedBall, dist_zero_right, norm_neg, hunorm]
  have h1 : ‖T u - A.eval 0‖ ≤ r := by
    simpa only [hL u huK] using hA u hball_u
  have h2 : ‖-(T u) - A.eval 0‖ ≤ r := by
    simpa only [map_neg, hL (-u) hnegK] using hA (-u) hball_neg
  have h2Tu : 2 * ‖T u‖ ≤ 2 * r := by
    have heq : T u - A.eval 0 - (-(T u) - A.eval 0) = ((2 : ℝ) : 𝕜) • T u := by
      rw [show ((2 : ℝ) : 𝕜) = (1 + 1 : 𝕜) by norm_cast, add_smul, one_smul]
      abel
    have hnorm2 : ‖((2 : ℝ) : 𝕜) • T u‖ = 2 * ‖T u‖ := by
      rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (by positivity)]
    calc 2 * ‖T u‖ = ‖T u - A.eval 0 - (-(T u) - A.eval 0)‖ := by rw [heq, hnorm2]
      _ ≤ ‖T u - A.eval 0‖ + ‖-(T u) - A.eval 0‖ := norm_sub_le _ _
      _ ≤ r + r := add_le_add h1 h2
      _ = 2 * r := (two_mul r).symm
  have hTu : ‖T u‖ ≤ r := by linarith
  have hTu_eq : ‖T u‖ = ‖(x : E)‖⁻¹ * ‖T (x : E)‖ := by
    rw [map_smul, norm_smul, RCLike.norm_ofReal, abs_inv, abs_norm]
  rw [hTu_eq, inv_mul_le_iff₀ hxpos, mul_comm] at hTu
  simpa [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply] using hTu

/-- Any adaptive linear-information algorithm of budget `n` achieving closed-unit-ball error at
most `r` witnesses `T.infoComplexity r ≤ n`. -/
theorem infoComplexity_le_of_adaptiveLinearAlgorithm (T : E →L[𝕜] F) {n : ℕ}
    (A : AdaptiveLinearAlgorithm 𝕜 E F n) {r : ℝ}
    (hA : ∀ x ∈ Metric.closedBall (0 : E) 1, ‖T x - A.eval x‖ ≤ r) :
    T.infoComplexity r ≤ n :=
  Nat.sInf_le (singularValue_le_of_adaptiveLinearAlgorithm T A hA)

end OptimalityLowerBound

/-! ### Achievability and Optimal Budget Characterization -/

section Achievability

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]

omit [CompleteSpace E] in
private lemma exists_adaptiveLinearAlgorithm_sum_finset {ι : Type*}
    (e : ι → E) (f : ι → F) (σ : ι → ℝ) {n : ℕ} (t : Finset ι) (ht : t.card ≤ n) :
    ∃ A : AdaptiveLinearAlgorithm 𝕜 E F n,
      ∀ x : E, A.eval x = ∑ i ∈ t, ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x := by
  let v : Fin t.card ≃ t := t.equivFin.symm
  let φ : Fin t.card → E →L[𝕜] 𝕜 := fun k ↦ innerSL 𝕜 (e (v k))
  let g : (Fin t.card → 𝕜) → F :=
    fun c ↦ ∑ k : Fin t.card, (c k * (σ (v k) : 𝕜)) • f (v k)
  refine ⟨AdaptiveLinearAlgorithm.ofFinLE ht φ g, fun x ↦ ?_⟩
  rw [AdaptiveLinearAlgorithm.eval_ofFinLE]
  have hterm (k : Fin t.card) :
      (φ k x * (σ (v k) : 𝕜)) • f (v k) =
        ((σ (v k).val : 𝕜) • rankOne 𝕜 (f (v k).val) (e (v k).val)) x := by
    simp only [φ, innerSL_apply_apply, smul_apply, rankOne_apply, smul_smul, mul_comm]
  calc
    ∑ k : Fin t.card, (φ k x * (σ (v k) : 𝕜)) • f (v k)
        = ∑ k : Fin t.card, ((σ (v k).val : 𝕜) • rankOne 𝕜 (f (v k).val) (e (v k).val)) x := by
          refine Finset.sum_congr rfl fun k _ ↦ hterm k
    _ = ∑ i : t, ((σ i.val : 𝕜) • rankOne 𝕜 (f i.val) (e i.val)) x :=
          Fintype.sum_equiv v _ _ fun _ ↦ rfl
    _ = ∑ i ∈ t, ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x :=
          Finset.sum_coe_sort t fun i ↦ ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x

omit [CompleteSpace E] in
private lemma norm_sub_sum_rankOne_le_tail {ι : Type*} {T : E →L[𝕜] F}
    {e : ι → E} {f : ι → F} {σ : ι → ℝ} (he : Orthonormal 𝕜 e) (hf : Orthonormal 𝕜 f)
    (hσpos : ∀ i, 0 < σ i) (hsum : HasSum (fun i ↦ (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) T)
    (t : Finset ι) {c : ℝ} (hc0 : 0 ≤ c) (hc : ∀ i ∉ t, σ i ≤ c)
    {x : E} (hx1 : ‖x‖ ≤ 1) :
    ‖T x - ∑ i ∈ t, ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x‖ ≤ c := by
  have hsum_x : HasSum (fun i ↦ ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x) (T x) := by
    rw [HasSum, Metric.tendsto_nhds]
    intro ε hε
    have hε' : 0 < ε / (‖x‖ + 1) := div_pos hε (by positivity)
    filter_upwards [Metric.tendsto_nhds.mp hsum (ε / (‖x‖ + 1)) hε'] with s hs
    have hdiff :
        dist (∑ i ∈ s, ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x) (T x) =
          ‖((∑ i ∈ s, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) - T) x‖ := by
      simp [dist_eq_norm]
    rw [hdiff]
    have hle := ((∑ i ∈ s, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) - T).le_opNorm x
    have hdist : ‖(∑ i ∈ s, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) - T‖ < ε / (‖x‖ + 1) := by
      simpa [dist_eq_norm] using hs
    calc ‖((∑ i ∈ s, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) - T) x‖
        ≤ ‖(∑ i ∈ s, (σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) - T‖ * ‖x‖ := hle
      _ ≤ (ε / (‖x‖ + 1)) * ‖x‖ := mul_le_mul_of_nonneg_right hdist.le (norm_nonneg x)
      _ < ε := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith [hε, norm_nonneg x]
  have hsub :
      HasSum (fun i : {i : ι // i ∉ t} ↦ ((σ i.val : 𝕜) • rankOne 𝕜 (f i.val) (e i.val)) x)
        (T x - ∑ i ∈ t, ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x) :=
    (t.hasSum_iff_compl (f := fun i ↦ ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x)).mp hsum_x
  have htail_sum :
      HasSum (fun i : {i : ι // i ∉ t} ↦ ((σ i.val : 𝕜) * ⟪e i.val, x⟫_𝕜) • f i.val)
        (T x - ∑ i ∈ t, ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x) :=
    hsub.congr_fun fun i ↦ by simp [smul_apply, rankOne_apply, smul_smul]
  have horth : Pairwise fun i j : {i : ι // i ∉ t} ↦
      ⟪((σ i.val : 𝕜) * ⟪e i.val, x⟫_𝕜) • f i.val,
        ((σ j.val : 𝕜) * ⟪e j.val, x⟫_𝕜) • f j.val⟫_𝕜 = 0 := by
    intro i j hij
    rw [inner_smul_left, inner_smul_right, hf.inner_eq_zero (Subtype.coe_ne_coe.mpr hij),
      mul_zero, mul_zero]
  have hpyth := TauCeti.hasSum_norm_sq_of_pairwise_inner_eq_zero horth htail_sum
  have hbessel_sub : Summable (fun i : {i : ι // i ∉ t} ↦ ‖⟪e i.val, x⟫_𝕜‖ ^ 2) :=
    (he.inner_products_summable x).subtype _
  have hle_tail :
      ‖T x - ∑ i ∈ t, ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x‖ ^ 2 ≤
        c ^ 2 * ∑' i : {i : ι // i ∉ t}, ‖⟪e i.val, x⟫_𝕜‖ ^ 2 := by
    refine hasSum_le (fun i ↦ ?_) hpyth (hbessel_sub.hasSum.mul_left (c ^ 2))
    have hi_le : σ i.val ≤ c := hc i.val i.property
    have hfnorm : ‖f i.val‖ = 1 := hf.1 i.val
    rw [norm_smul, hfnorm, mul_one, norm_mul, RCLike.norm_ofReal,
      abs_of_pos (hσpos i.val), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (hσpos i.val).le hi_le 2) (sq_nonneg _)
  have hsub_le_total :
      ∑' i : {i : ι // i ∉ t}, ‖⟪e i.val, x⟫_𝕜‖ ^ 2 ≤ ∑' i, ‖⟪e i, x⟫_𝕜‖ ^ 2 :=
    hbessel_sub.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
      (fun _ _ ↦ sq_nonneg _) (fun _ ↦ le_rfl) (he.inner_products_summable x)
  have hsq : ‖T x - ∑ i ∈ t, ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x‖ ^ 2 ≤ c ^ 2 := calc
    ‖T x - ∑ i ∈ t, ((σ i : 𝕜) • rankOne 𝕜 (f i) (e i)) x‖ ^ 2
        ≤ c ^ 2 * ∑' i : {i : ι // i ∉ t}, ‖⟪e i.val, x⟫_𝕜‖ ^ 2 := hle_tail
    _ ≤ c ^ 2 * ∑' i, ‖⟪e i, x⟫_𝕜‖ ^ 2 :=
          mul_le_mul_of_nonneg_left hsub_le_total (sq_nonneg _)
    _ ≤ c ^ 2 * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (he.tsum_inner_products_le x) (sq_nonneg _)
    _ ≤ c ^ 2 * 1 ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg x) hx1 2) (sq_nonneg _)
    _ = c ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) hc0 two_ne_zero).mp hsq

/-- **Optimal non-adaptive achievability.** For every compact operator `T : E →L[𝕜] F` from a
Hilbert space to an inner product space and every budget `n : ℕ`, there exists an adaptive
(in fact non-adaptive) linear-information algorithm of budget `n` with worst-case error at most
`(T.singularValue n : ℝ)` on the closed unit ball. -/
theorem exists_adaptiveLinearAlgorithm_error_le_singularValue (T : E →L[𝕜] F)
    (hTc : IsCompactOperator T) (n : ℕ) :
    ∃ A : AdaptiveLinearAlgorithm 𝕜 E F n,
      ∀ x ∈ Metric.closedBall (0 : E) 1, ‖T x - A.eval x‖ ≤ (T.singularValue n : ℝ) := by
  classical
  obtain ⟨ι, e, f, σ, -, he, hf, hσpos, hσlim, hsum, hsing⟩ :=
    hTc.exists_orthonormal_hasSum_rankOne (𝕜 := 𝕜)
  have hbdd : BddAbove (Set.range σ) := hσlim.bddAbove_range_of_cofinite
  let t : Finset ι := (TauCeti.finite_setOf_decreasingRearrangement_lt hbdd n).toFinset
  have htcard : t.card ≤ n :=
    TauCeti.card_le_of_forall_decreasingRearrangement_lt hbdd fun i hi ↦ by
      simpa [t] using hi
  obtain ⟨A, hAx⟩ := exists_adaptiveLinearAlgorithm_sum_finset (𝕜 := 𝕜) e f σ t htcard
  refine ⟨A, fun x hx ↦ ?_⟩
  have hx1 : ‖x‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hx
  have hhc : ∀ i ∉ t, σ i ≤ (T.singularValue n : ℝ) := by
    intro i hi
    rw [hsing n]
    by_contra! hlt
    exact hi (by simpa [t] using hlt)
  rw [hAx x]
  exact norm_sub_sum_rankOne_le_tail he hf hσpos hsum t (NNReal.coe_nonneg _) hhc hx1

/-- **Exact optimal adaptive budget characterization.** For a compact operator `T : E →L[𝕜] F`
from a Hilbert space to an inner product space and `0 < ε`, `T.infoComplexity ε` equals the
minimum budget `n` of a deterministic adaptive linear-information algorithm achieving error at most
`ε` on the closed unit ball. -/
theorem infoComplexity_eq_sInf_adaptiveLinearAlgorithm (T : E →L[𝕜] F)
    (hTc : IsCompactOperator T) {ε : ℝ} (hε : 0 < ε) :
    T.infoComplexity ε =
      sInf {n : ℕ | ∃ A : AdaptiveLinearAlgorithm 𝕜 E F n,
        ∀ x ∈ Metric.closedBall (0 : E) 1, ‖T x - A.eval x‖ ≤ ε} := by
  let S : Set ℕ := {n : ℕ | ∃ A : AdaptiveLinearAlgorithm 𝕜 E F n,
    ∀ x ∈ Metric.closedBall (0 : E) 1, ‖T x - A.eval x‖ ≤ ε}
  have hS_ne : S.Nonempty := by
    obtain ⟨A, hA⟩ := exists_adaptiveLinearAlgorithm_error_le_singularValue T hTc
      (T.infoComplexity ε)
    refine ⟨T.infoComplexity ε, A, fun x hx ↦ (hA x hx).trans ?_⟩
    exact singularValue_infoComplexity_le hTc.tendsto_singularValue hε
  refine le_antisymm ?_ ?_
  · obtain ⟨A, hA⟩ := Nat.sInf_mem hS_ne
    exact infoComplexity_le_of_adaptiveLinearAlgorithm T A hA
  · obtain ⟨A, hA⟩ := exists_adaptiveLinearAlgorithm_error_le_singularValue T hTc
      (T.infoComplexity ε)
    refine Nat.sInf_le ⟨A, fun x hx ↦ (hA x hx).trans ?_⟩
    exact singularValue_infoComplexity_le hTc.tendsto_singularValue hε

end Achievability

/-! ### Concrete Witness on `EuclideanSpace ℝ (Fin 2)` -/

section ConcreteWitness

private lemma singularValue_euclideanTwo_id (n : ℕ) :
    ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).singularValue n : ℝ) =
      if n < 2 then 1 else 0 := by
  rw [singularValue_id_of_finiteDimensional, finrank_euclideanSpace_fin]
  split_ifs <;> simp

/-- On `EuclideanSpace ℝ (Fin 2)`, the identity operator has linear information complexity `2` at
tolerance `1 / 2`. -/
theorem infoComplexity_euclideanTwo_id_half :
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).infoComplexity (1 / 2) = 2 := by
  have hlim : Tendsto
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).singularValue atTop (𝓝 0) :=
    (_root_.isCompactOperator_id (E := EuclideanSpace ℝ (Fin 2))).tendsto_singularValue
  have hle : (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).infoComplexity (1 / 2) ≤ 2 := by
    rw [infoComplexity_le_iff hlim (by norm_num), singularValue_euclideanTwo_id]
    norm_num
  have hgt : 1 < (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).infoComplexity (1 / 2) := by
    rw [lt_infoComplexity_iff hlim (by norm_num), singularValue_euclideanTwo_id]
    norm_num
  omega

/-- No adaptive linear-information algorithm of budget `1` can approximate the identity on the
closed unit ball of `EuclideanSpace ℝ (Fin 2)` within error `1 / 2`. -/
theorem not_exists_adaptiveLinearAlgorithm_euclideanTwo_id_one :
    ¬ ∃ A : AdaptiveLinearAlgorithm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 1,
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖x - A.eval x‖ ≤ 1 / 2 := by
  rintro ⟨A, hA⟩
  have hle := singularValue_le_of_adaptiveLinearAlgorithm
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) A hA
  rw [singularValue_euclideanTwo_id] at hle
  norm_num at hle

/-- An explicit budget-`2` linear-information algorithm recovers every vector in
`EuclideanSpace ℝ (Fin 2)` exactly (with zero worst-case error, hence at most `1 / 2`). -/
theorem exists_adaptiveLinearAlgorithm_euclideanTwo_id_two :
    ∃ A : AdaptiveLinearAlgorithm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2,
        ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1, ‖x - A.eval x‖ ≤ 1 / 2 := by
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  let A : AdaptiveLinearAlgorithm ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)) 2 :=
    .branch (innerSL ℝ e0) fun c0 ↦
      .branch (innerSL ℝ e1) fun c1 ↦
        .halt (c0 • e0 + c1 • e1)
  refine ⟨A, fun x _ ↦ ?_⟩
  have h0 : innerSL ℝ e0 x = x 0 := by
    simp [e0, EuclideanSpace.inner_single_left]
  have h1 : innerSL ℝ e1 x = x 1 := by
    simp [e1, EuclideanSpace.inner_single_left]
  have hrepr : x 0 • e0 + x 1 • e1 = x := by
    ext i
    fin_cases i <;> simp [e0, e1]
  have hAx : A.eval x = x := by
    simp [A, h0, h1, hrepr]
  rw [hAx, sub_self, norm_zero]
  norm_num

end ConcreteWitness

end ContinuousLinearMap

/-! ### Decreasing Rearrangement Bijections and Infinite Sums -/

namespace Function

open TauCeti

section Equiv

private lemma finite_setOf_le {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) {v : ℝ} (hv : 0 < v) :
    {i | v ≤ r i}.Finite := by
  simpa only [eventually_cofinite, not_lt] using hr.eventually_lt_const hv

private lemma finite_setOf_lt {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) {v : ℝ} (hv : 0 < v) :
    {i | v < r i}.Finite :=
  (finite_setOf_le hr hv).subset fun _ hi ↦ (Set.mem_ofPred_eq.mp hi).le

private lemma setOf_le_decreasingRearrangement {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) {v : ℝ} (hv : 0 < v) :
    {n | v ≤ decreasingRearrangement r n} = Set.Iio (finite_setOf_le hr hv).toFinset.card := by
  classical
  have hfin_half := finite_setOf_lt hr (half_pos hv)
  let t := (hfin_half.toFinset.filter fun i ↦ r i < v).image r
  let s := insert (v / 2) t
  have hs : s.Nonempty := ⟨_, Finset.mem_insert_self _ _⟩
  let b := s.max' hs
  have hb_half : v / 2 ≤ b := Finset.le_max' s _ (Finset.mem_insert_self _ _)
  have hb_pos : 0 < b := (half_pos hv).trans_le hb_half
  have hbv : b < v := by
    apply (Finset.max'_lt_iff s hs).mpr
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact half_lt_self hv
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hi).2
  have hiff_r (i : ι) : b < r i ↔ v ≤ r i := by
    refine ⟨fun hi ↦ ?_, fun hi ↦ hbv.trans_le hi⟩
    by_contra! hlt
    have hit : i ∈ hfin_half.toFinset := hfin_half.mem_toFinset.mpr (hb_half.trans_lt hi)
    have him : r i ∈ s :=
      Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨hit, hlt⟩, rfl⟩)
    exact hi.not_ge (Finset.le_max' s _ him)
  have hiff_dr (n : ℕ) : v ≤ decreasingRearrangement r n ↔ b < decreasingRearrangement r n := by
    refine ⟨fun hn ↦ hbv.trans_le hn, fun hn ↦ ?_⟩
    obtain ⟨i, hi⟩ := exists_eq_decreasingRearrangement hr (hb_pos.trans hn)
    rw [← hi] at hn ⊢
    exact (hiff_r i).mp hn
  have hfin_b : {i | b < r i}.Finite := finite_setOf_lt hr hb_pos
  have hcard : hfin_b.toFinset.card = (finite_setOf_le hr hv).toFinset.card := by
    congr 1
    ext i
    simp [hiff_r]
  ext n
  rw [Set.mem_ofPred_eq, hiff_dr,
    ← Set.mem_ofPred_eq (p := fun m ↦ b < decreasingRearrangement r m),
    setOf_lt_decreasingRearrangement hb_pos.le hfin_b, hcard]

private lemma nonempty_fiber_equiv {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) {v : ℝ} (hv : 0 < v) :
    Nonempty ({n : ℕ // decreasingRearrangement r n = v} ≃ {i : ι // r i = v}) := by
  classical
  let hle := finite_setOf_le hr hv
  let hlt := finite_setOf_lt hr hv
  let heq : {i | r i = v}.Finite := hle.subset fun _ hi ↦ (Set.mem_ofPred_eq.mp hi).symm.le
  have hsub : hlt.toFinset ⊆ hle.toFinset := fun i hi ↦ by
    rw [Set.Finite.mem_toFinset] at hi ⊢
    exact (Set.mem_ofPred_eq.mp hi).le
  have hsdiff : hle.toFinset \ hlt.toFinset = heq.toFinset := by
    ext i
    simp only [Finset.mem_sdiff, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, h2⟩ ↦ le_antisymm (not_lt.mp h2) h1,
      fun h ↦ ⟨h.symm.le, not_lt.mpr h.le⟩⟩
  have hcard_i : Nat.card {i : ι // r i = v} = hle.toFinset.card - hlt.toFinset.card := by
    let heq_sub : {i : ι // r i = v} ≃ {i : ι // i ∈ heq.toFinset} :=
      { toFun := fun i ↦ ⟨i.val, heq.mem_toFinset.mpr i.property⟩
        invFun := fun i ↦ ⟨i.val, heq.mem_toFinset.mp i.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr heq_sub, Nat.card_eq_fintype_card, Fintype.card_coe heq.toFinset,
      ← hsdiff, Finset.card_sdiff_of_subset hsub]
  have hN_set : {n : ℕ | decreasingRearrangement r n = v} =
      Set.Ico hlt.toFinset.card hle.toFinset.card := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_Ico]
    have h1 : v ≤ decreasingRearrangement r n ↔ n < hle.toFinset.card := by
      have hmem := Set.ext_iff.mp (setOf_le_decreasingRearrangement hr hv) n
      simpa using hmem
    have h2 : v < decreasingRearrangement r n ↔ n < hlt.toFinset.card := by
      have hmem := Set.ext_iff.mp (setOf_lt_decreasingRearrangement hv.le hlt) n
      simpa using hmem
    rw [le_antisymm_iff]
    constructor
    · rintro ⟨hle', hge'⟩
      exact ⟨not_lt.mp (h2.not.mp (not_lt.mpr hle')), h1.mp hge'⟩
    · rintro ⟨hc1, hc2⟩
      exact ⟨not_lt.mp (h2.not.mpr (not_lt.mpr hc1)), h1.mpr hc2⟩
  have hcard_n : Nat.card {n : ℕ // decreasingRearrangement r n = v} =
      hle.toFinset.card - hlt.toFinset.card := by
    let hN_sub : {n : ℕ // decreasingRearrangement r n = v} ≃
        {n : ℕ // n ∈ Finset.Ico hlt.toFinset.card hle.toFinset.card} :=
      { toFun := fun n ↦ ⟨n.val, Finset.mem_Ico.mpr
          (Set.mem_Ico.mp ((Set.ext_iff.mp hN_set n.val).mp (Set.mem_ofPred_eq.mpr n.property)))⟩
        invFun := fun n ↦ ⟨n.val, Set.mem_ofPred_eq.mp ((Set.ext_iff.mp hN_set n.val).mpr
          (Set.mem_Ico.mpr (Finset.mem_Ico.mp n.property)))⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr hN_sub, Nat.card_eq_fintype_card,
      Fintype.card_coe (Finset.Ico hlt.toFinset.card hle.toFinset.card), Nat.card_Ico]
  have hfin_n : Finite {n : ℕ // decreasingRearrangement r n = v} := by
    have hset : Set.Finite {n : ℕ | decreasingRearrangement r n = v} :=
      hN_set ▸ Set.finite_Ico _ _
    exact hset.to_subtype
  have hfin_i : Finite {i : ι // r i = v} := heq.to_subtype
  exact Finite.card_eq.mp (hcard_n.trans hcard_i.symm)

/-- **Positive-part bijection for decreasing rearrangements.** For any cofinally null family
`r : ι → ℝ`, the positive indices of `decreasingRearrangement r` biject onto the positive indices
of `r` while preserving values. -/
theorem exists_equiv_decreasingRearrangement_pos {ι : Type*} {r : ι → ℝ}
    (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ e : {n : ℕ // 0 < decreasingRearrangement r n} ≃ {i : ι // 0 < r i},
      ∀ n, r (e n) = decreasingRearrangement r n := by
  classical
  let Npos := {n : ℕ // 0 < decreasingRearrangement r n}
  let Ipos := {i : ι // 0 < r i}
  let fN : Npos → Set.Ioi (0 : ℝ) := fun n ↦ ⟨decreasingRearrangement r n.val, n.property⟩
  let fI : Ipos → Set.Ioi (0 : ℝ) := fun i ↦ ⟨r i.val, i.property⟩
  have hfib : ∀ v : Set.Ioi (0 : ℝ),
      Nonempty ({n : Npos // fN n = v} ≃ {i : Ipos // fI i = v}) := fun v ↦ by
    obtain ⟨e_v⟩ := nonempty_fiber_equiv hr v.property
    let eN : {n : Npos // fN n = v} ≃ {n : ℕ // decreasingRearrangement r n = v.val} :=
      { toFun := fun n ↦ ⟨n.val.val, congrArg Subtype.val n.property⟩
        invFun := fun n ↦ ⟨⟨n.val, by rw [n.property]; exact v.property⟩, Subtype.ext n.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    let eI : {i : Ipos // fI i = v} ≃ {i : ι // r i = v.val} :=
      { toFun := fun i ↦ ⟨i.val.val, congrArg Subtype.val i.property⟩
        invFun := fun i ↦ ⟨⟨i.val, by rw [i.property]; exact v.property⟩, Subtype.ext i.property⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨eN.trans (e_v.trans eI.symm)⟩
  let ev : ∀ v : Set.Ioi (0 : ℝ), {n : Npos // fN n = v} ≃ {i : Ipos // fI i = v} :=
    fun v ↦ Classical.choice (hfib v)
  let e : Npos ≃ Ipos :=
    (Equiv.sigmaFiberEquiv fN).symm.trans
      ((Equiv.sigmaCongrRight ev).trans (Equiv.sigmaFiberEquiv fI))
  refine ⟨e, fun n ↦ ?_⟩
  have hval : fI (e n) = fN n := by
    dsimp [e]
    simp only [Equiv.sigmaCongrRight_apply]
    exact ((ev (fN n)) ⟨n, rfl⟩).property
  exact congrArg Subtype.val hval

/-- **Full bijection for strictly positive decreasing rearrangements.** If `ι` is infinite and
`r : ι → ℝ` is strictly positive and tends to `0` cofinitely, then `decreasingRearrangement r` is
a permutation of `r` along a bijection `ℕ ≃ ι`. -/
theorem exists_equiv_decreasingRearrangement {ι : Type*} [Infinite ι] {r : ι → ℝ}
    (hrpos : ∀ i, 0 < r i) (hr : Tendsto r cofinite (𝓝 0)) :
    ∃ e : ℕ ≃ ι, ∀ n, r (e n) = decreasingRearrangement r n := by
  obtain ⟨e₀, he₀⟩ := exists_equiv_decreasingRearrangement_pos hr
  have hbdd : BddAbove (Set.range r) := hr.bddAbove_range_of_cofinite
  have hnpos : ∀ n : ℕ, 0 < decreasingRearrangement r n := fun n ↦ by
    obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq ι (n + 1)
    exact (lt_decreasingRearrangement_iff hbdd le_rfl n).mpr ⟨s, hs, fun i _ ↦ hrpos i⟩
  let eN : ℕ ≃ {n : ℕ // 0 < decreasingRearrangement r n} :=
    (Equiv.subtypeUnivEquiv hnpos).symm
  let eI : {i : ι // 0 < r i} ≃ ι := Equiv.subtypeUnivEquiv hrpos
  refine ⟨eN.trans (e₀.trans eI), fun n ↦ ?_⟩
  exact he₀ (eN n)

end Equiv

section SummableTsum

variable {ι F : Type*} [AddCommMonoid F]

private lemma support_comp_decreasingRearrangement_subset {r : ι → ℝ}
    {f : ℝ → F} (hf0 : f 0 = 0) :
    Function.support (fun n ↦ f (decreasingRearrangement r n)) ⊆
      {n : ℕ | 0 < decreasingRearrangement r n} := by
  intro n hn
  have hnonneg : 0 ≤ decreasingRearrangement r n :=
    decreasingRearrangement_nonneg n
  refine lt_of_le_of_ne hnonneg fun heq ↦ hn ?_
  simp [← heq, hf0]

private lemma support_comp_subset_pos {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    {f : ℝ → F} (hf0 : f 0 = 0) :
    Function.support (fun i ↦ f (r i)) ⊆ {i : ι | 0 < r i} := by
  intro i hi
  refine lt_of_le_of_ne (hr0 i) fun heq ↦ hi ?_
  simp [← heq, hf0]

variable [TopologicalSpace F]

private lemma summable_subtype_iff_of_support_subset {α : Type*} {g : α → F} {P : α → Prop}
    (hs : Function.support g ⊆ {x | P x}) :
    Summable (fun x : {x : α // P x} ↦ g x.val) ↔ Summable g :=
  Function.Injective.summable_iff (f := g) Subtype.val_injective fun x hx ↦ by
    by_contra hne
    exact False.elim (hx ⟨⟨x, hs hne⟩, rfl⟩)

private lemma tsum_subtype_eq_of_support_subset' {α : Type*} {g : α → F} {P : α → Prop}
    (hs : Function.support g ⊆ {x | P x}) :
    ∑' x : {x : α // P x}, g x.val = ∑' x, g x :=
  Subtype.val_injective.tsum_eq (f := g) fun x hx ↦ ⟨⟨x, hs hx⟩, rfl⟩

/-- For a nonnegative cofinally null family `r : ι → ℝ` and `f : ℝ → F` with `f 0 = 0`,
`n ↦ f (decreasingRearrangement r n)` is summable if and only if `i ↦ f (r i)` is summable. -/
theorem summable_comp_decreasingRearrangement_iff {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr : Tendsto r cofinite (𝓝 0)) {f : ℝ → F} (hf0 : f 0 = 0) :
    Summable (fun n ↦ f (decreasingRearrangement r n)) ↔ Summable (fun i ↦ f (r i)) := by
  obtain ⟨e, he⟩ := exists_equiv_decreasingRearrangement_pos hr
  rw [← summable_subtype_iff_of_support_subset (support_comp_decreasingRearrangement_subset hf0),
      ← summable_subtype_iff_of_support_subset (support_comp_subset_pos hr0 hf0)]
  have hfun : (fun n : {n : ℕ // 0 < decreasingRearrangement r n} ↦
      f (decreasingRearrangement r n.val)) = (fun i : {i : ι // 0 < r i} ↦ f (r i.val)) ∘ e :=
    funext fun n ↦ congrArg f (he n).symm
  rw [hfun]
  exact e.summable_iff

/-- For a nonnegative cofinally null family `r : ι → ℝ` and `f : ℝ → F` with `f 0 = 0`, the
unconditional sum of `f (decreasingRearrangement r n)` equals the unconditional sum of `f (r i)`. -/
theorem tsum_comp_decreasingRearrangement_eq {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr : Tendsto r cofinite (𝓝 0)) {f : ℝ → F} (hf0 : f 0 = 0) :
    ∑' n, f (decreasingRearrangement r n) = ∑' i, f (r i) := by
  obtain ⟨e, he⟩ := exists_equiv_decreasingRearrangement_pos hr
  rw [← tsum_subtype_eq_of_support_subset' (support_comp_decreasingRearrangement_subset hf0),
      ← tsum_subtype_eq_of_support_subset' (support_comp_subset_pos hr0 hf0)]
  have hfun : (fun n : {n : ℕ // 0 < decreasingRearrangement r n} ↦
      f (decreasingRearrangement r n.val)) = (fun i : {i : ι // 0 < r i} ↦ f (r i.val)) ∘ e :=
    funext fun n ↦ congrArg f (he n).symm
  rw [hfun]
  exact e.tsum_eq fun i ↦ f (r i.val)

end SummableTsum

end Function

module

public import PaperLib.Optimization.MonotoneOperator.MetricInverse
public import PaperLib.Optimization.MonotoneOperator.QuasiNonexpansive
public import Mathlib.Analysis.LocallyConvex.WeakSpace

import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity

/-!
# Weighted Opial Principle and Preconditioned Forward–Backward Splitting

Weighted Browder demiclosedness, Opial weak convergence, Krasnoselskii–Mann convergence in a
metric-operator norm `‖·‖_M`, maximal monotonicity of Lipschitz monotone perturbations `A + G`,
and convergence of preconditioned forward–backward splitting `precondFBStep` for
$0 \in A(x) + B(x)$:

1. **Weighted Browder demiclosedness, Opial lemma, and Krasnoselskii–Mann convergence**:
   `metric_browder_demiclosed` for `IsMetricNonexpansive` operators, Opial's weak convergence
   criterion in the $M$-metric (`opial_tendsto_toWeakSpace_of_tendsto_metricNorm_sub`), and
   Krasnoselskii–Mann weak/strong convergence for operators with cocoercive displacement.
2. **Lipschitz monotone perturbations**:
   `IsMaximalMonotone.opAdd_ofFun_of_lipschitzWith` showing `opAdd A (ofFun G)` is maximally
   monotone for maximally monotone `A` and monotone Lipschitz `G`.
3. **Preconditioned forward–backward splitting**:
   `precondFBStep hM A B σ x := precondResolvent M A σ (x - σ • metricInv hM (B x))`,
   fixed-point / zero-set identification with `zeroSet (opAdd A (ofFun B))`, $M$-averagedness and
   one-step quadratic contraction under `0 < σ ≤ 2 * β * lMin`, and weak (resp. finite-dimensional
   strong) convergence of relaxed and unrelaxed iterations for `0 < σ < 2 * β * lMin`.
4. **Non-vacuity and sharpness witnesses**.

All declarations are proved under standard Lean axioms.

## Main declarations

Unless prefixed by a root namespace, declarations live in namespace `MonotoneOperator`:

- Demiclosedness, Opial & KM: `metric_browder_demiclosed`,
  `IsMetricNonexpansive.isWeaklyDemiclosedAtZero`,
  `eq_of_tendsto_metricNorm_sub_of_tendsto_subseq_toWeakSpace`,
  `opial_tendsto_toWeakSpace_of_tendsto_metricNorm_sub`,
  `metricNorm_krasnoselskiiMann_succ_sub_sq_le`,
  `existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isMetricCocoercive_id_sub`,
  `existsUnique_tendsto_toWeakSpace_iterate_of_isMetricCocoercive_id_sub`,
  `existsUnique_tendsto_iterate_of_isMetricCocoercive_id_sub_of_finiteDimensional`,
  `IsMaximalMonotone.opAdd_ofFun_of_lipschitzWith`.
- Preconditioned forward–backward: `precondFBStep`, `precondFBStep_def`, `precondFBStep_apply`,
  `precondFBStep_zero_right`, `IsMaximalMonotone.eq_precondFBStep_iff`,
  `IsMaximalMonotone.precondFBStep_mem`, `IsMaximalMonotone.isFixedPt_precondFBStep_iff`,
  `IsMaximalMonotone.fixedPoints_precondFBStep`, `isMetricCocoercive_id_sub_precondFBStep`,
  `isMetricCocoercive_id_sub_precondFBStep_of_isCocoercive`, `isMetricAveragedIoc_precondFBStep`,
  `isMetricAveragedIoc_precondFBStep_of_isCocoercive`,
  `isMetricNonexpansive_precondFBStep_of_isCocoercive`,
  `metricNorm_precondFBStep_sub_sq_add_le_of_isCocoercive`,
  `metricNorm_precondFBStep_sub_zero_sq_add_le_of_isCocoercive`,
  `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_precondFB_km`,
  `existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_iterate_precondFB`,
  `existsUnique_mem_zeroSet_and_tendsto_iterate_precondFB_of_finiteDimensional`.
- Witnesses: `exists_nontrivial_precondFB_convergent_witness`,
  `exists_nonneg_cone_precondFB_witness`, `exists_precondFBStep_critical_and_divergent_witness`.

## References

* Hamed Sadeghi, Sebastian Banert, Pontus Giselsson, *Incorporating History and Deviations in
  Forward--Backward Splitting*, arXiv:2208.05498 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Bornology Filter Set Topology
open scoped InnerProductSpace NNReal

namespace MonotoneOperator

/-! ### Weighted Browder Demiclosedness, Opial Principle, and KM Convergence -/

section MetricBrowderAndOpial

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma surjective_inclusionInDoubleDual_hilbert_metric [CompleteSpace H] :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e : H ≃L[ℝ] StrongDual ℝ H := (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv
  let x : H := e.symm (Φ.comp e.toContinuousLinearMap)
  refine ⟨x, ContinuousLinearMap.ext fun f ↦ ?_⟩
  have hfe : f = e (e.symm f) := (e.apply_symm_apply f).symm
  conv_lhs => rw [hfe]
  conv_rhs => rw [hfe]
  change (InnerProductSpace.toDual ℝ H (e.symm f)) x = (Φ.comp e.toContinuousLinearMap) (e.symm f)
  simp only [InnerProductSpace.toDual_apply_apply]; rw [real_inner_comm]
  exact DFunLike.congr_fun (e.apply_symm_apply (Φ.comp e.toContinuousLinearMap)) (e.symm f)

private lemma isBounded_range_of_tendsto_metricNorm_sub {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {x : ℕ → H} {z₀ : H} {l : ℝ}
    (hl : Tendsto (fun n ↦ metricNorm M (x n - z₀)) atTop (𝓝 l)) :
    Bornology.IsBounded (Set.range x) := by
  have hev : ∀ᶠ n in atTop, metricNorm M (x n - z₀) < l + 1 :=
    (tendsto_order.mp hl).2 (l + 1) (by linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  let B : ℝ := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
    (fun n ↦ ‖x n‖)
  have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
  refine isBounded_iff_forall_norm_le.mpr ⟨max B ((l + 1) / Real.sqrt lMin + ‖z₀‖), ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · exact (Finset.le_sup' (fun k ↦ ‖x k‖) (Finset.mem_range.mpr (by omega))).trans
      (le_max_left _ _)
  · have hle : ‖x n - z₀‖ ≤ (l + 1) / Real.sqrt lMin :=
      (le_div_iff₀' hsp).mpr ((sqrt_lower_mul_norm_le_metricNorm hM (x n - z₀)).trans
        (hN n (not_lt.mp hn)).le)
    have htri : ‖x n‖ ≤ ‖x n - z₀‖ + ‖z₀‖ := by
      simpa [sub_add_cancel] using norm_add_le (x n - z₀) z₀
    exact (htri.trans (add_le_add_left hle _)).trans (le_max_right _ _)

/-- **Weighted Browder demiclosedness principle**: if $S : H \to H$ is $M$-nonexpansive for a
metric operator $M$, $x_k \rightharpoonup x^*$ weakly, and $x_k - S(x_k) \to y$ strongly, then
$x^* - S(x^*) = y$. -/
theorem metric_browder_demiclosed {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {S : H → H} (hS : IsMetricNonexpansive M S)
    {x : ℕ → H} {xStar y : H}
    (hx : Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xStar)))
    (hy : Tendsto (fun k ↦ x k - S (x k)) atTop (𝓝 y)) :
    xStar - S xStar = y := by
  let S' : H → H := fun u ↦ S u + y
  have hS' : IsMetricNonexpansive M S' := fun u v ↦ by
    have hsub : S' u - S' v = S u - S v := by dsimp only [S']; abel
    rw [hsub]; exact hS u v
  let r : ℕ → H := fun k ↦ x k - S' (x k)
  have hr : Tendsto (fun k ↦ metricNorm M (r k)) atTop (𝓝 0) := by
    have hr0 : Tendsto r atTop (𝓝 0) := by
      simpa [r, S', sub_add_eq_sub_sub] using hy.sub (tendsto_const_nhds (x := y))
    simpa [Function.comp_def] using ((continuous_metricNorm M).tendsto 0).comp hr0
  have hstep : ∀ k : ℕ,
      metricNorm M (xStar - S' xStar) ^ 2 ≤
        metricNorm M (r k) ^ 2 + 2 * metricNorm M (r k) * metricNorm M (x k - xStar) -
          2 * ⟪x k - xStar, M (xStar - S' xStar)⟫_ℝ := fun k ↦ by
    have h1 : x k - S' xStar = r k + (S' (x k) - S' xStar) := by dsimp only [r]; abel
    have hupper : metricNorm M (x k - S' xStar) ^ 2 ≤
        metricNorm M (r k) ^ 2 + 2 * metricNorm M (r k) * metricNorm M (x k - xStar) +
          metricNorm M (x k - xStar) ^ 2 := by
      rw [h1, metricNorm_add_sq hM]
      have hcs : ⟪r k, M (S' (x k) - S' xStar)⟫_ℝ ≤
          metricNorm M (r k) * metricNorm M (x k - xStar) :=
        ((le_abs_self _).trans (abs_inner_metric_le hM (r k) (S' (x k) - S' xStar))).trans
          (mul_le_mul_of_nonneg_left (hS' (x k) xStar) (metricNorm_nonneg M _))
      have hnsq : metricNorm M (S' (x k) - S' xStar) ^ 2 ≤ metricNorm M (x k - xStar) ^ 2 :=
        pow_le_pow_left₀ (metricNorm_nonneg M _) (hS' (x k) xStar) 2
      linarith
    have h2 : x k - S' xStar = (x k - xStar) + (xStar - S' xStar) := by abel
    have hlower : metricNorm M (x k - S' xStar) ^ 2 =
        metricNorm M (x k - xStar) ^ 2 + 2 * ⟪x k - xStar, M (xStar - S' xStar)⟫_ℝ +
          metricNorm M (xStar - S' xStar) ^ 2 := by rw [h2, metricNorm_add_sq hM]
    linarith
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx.isBounded_range_of_toWeakSpace
  let K : ℝ := ‖M‖ * (max 0 C + ‖xStar‖) ^ 2 + 1
  have hbound : ∀ k : ℕ, metricNorm M (x k - xStar) ≤ Real.sqrt K := fun k ↦ by
    have hnk : ‖x k - xStar‖ ≤ max 0 C + ‖xStar‖ :=
      (norm_sub_le (x k) xStar).trans
        (add_le_add_left ((hC (x k) (mem_range_self k)).trans (le_max_right 0 C)) _)
    rw [metricNorm_def]
    refine Real.sqrt_le_sqrt ?_
    calc ⟪x k - xStar, M (x k - xStar)⟫_ℝ ≤ ‖x k - xStar‖ * ‖M (x k - xStar)‖ :=
          real_inner_le_norm _ _
      _ ≤ ‖x k - xStar‖ * (‖M‖ * ‖x k - xStar‖) :=
          mul_le_mul_of_nonneg_left (M.le_opNorm _) (norm_nonneg _)
      _ = ‖M‖ * ‖x k - xStar‖ ^ 2 := by ring
      _ ≤ ‖M‖ * (max 0 C + ‖xStar‖) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hnk 2) (norm_nonneg M)
      _ ≤ K := by dsimp only [K]; linarith
  have hinner : Tendsto (fun k ↦ ⟪x k - xStar, M (xStar - S' xStar)⟫_ℝ) atTop (𝓝 0) := by
    let f : StrongDual ℝ H := innerSL ℝ (M (xStar - S' xStar))
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hx) f
    have hdiff : Tendsto (fun k ↦ f (x k) - f xStar) atTop (𝓝 0) := by
      simpa using hf.sub (tendsto_const_nhds (x := f xStar))
    refine hdiff.congr fun k ↦ ?_
    change ⟪M (xStar - S' xStar), x k⟫_ℝ - ⟪M (xStar - S' xStar), xStar⟫_ℝ =
      ⟪x k - xStar, M (xStar - S' xStar)⟫_ℝ
    rw [← inner_sub_right, real_inner_comm]
  have hprod : Tendsto (fun k ↦ 2 * metricNorm M (r k) * metricNorm M (x k - xStar))
      atTop (𝓝 0) :=
    squeeze_zero (g := fun k ↦ 2 * metricNorm M (r k) * Real.sqrt K)
      (fun k ↦ mul_nonneg (mul_nonneg zero_le_two (metricNorm_nonneg M (r k)))
        (metricNorm_nonneg M (x k - xStar)))
      (fun k ↦ mul_le_mul_of_nonneg_left (hbound k)
        (mul_nonneg zero_le_two (metricNorm_nonneg M (r k))))
      (by simpa using (hr.const_mul 2).mul_const (Real.sqrt K))
  have hrhs : Tendsto
      (fun k ↦ metricNorm M (r k) ^ 2 + 2 * metricNorm M (r k) * metricNorm M (x k - xStar) -
        2 * ⟪x k - xStar, M (xStar - S' xStar)⟫_ℝ) atTop (𝓝 0) := by
    simpa using ((hr.pow 2).add hprod).sub (hinner.const_mul 2)
  have hsq_le : metricNorm M (xStar - S' xStar) ^ 2 ≤ 0 :=
    ge_of_tendsto hrhs (Eventually.of_forall hstep)
  have hzero : xStar - S' xStar = 0 := (metricNorm_eq_zero_iff hM).mp <|
    le_antisymm (by nlinarith [metricNorm_nonneg M (xStar - S' xStar)]) (metricNorm_nonneg M _)
  dsimp only [S'] at hzero
  exact eq_of_sub_eq_zero (by rw [← sub_sub] at hzero; exact hzero)

/-- Every $M$-nonexpansive operator (with $M$ a metric operator) is weakly demiclosed at zero. -/
theorem IsMetricNonexpansive.isWeaklyDemiclosedAtZero {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {S : H → H} (hS : IsMetricNonexpansive M S) :
    IsWeaklyDemiclosedAtZero S :=
  fun _ _ hx hy ↦ (sub_eq_zero.mp (metric_browder_demiclosed hM hS hx hy)).symm

/-- **Weighted Opial uniqueness**: if `metricNorm M (x n - z₁)` and `metricNorm M (x n - z₂)`
both converge, and subsequences of `x` converge weakly to `z₁` and `z₂` respectively, then
`z₁ = z₂`. -/
theorem eq_of_tendsto_metricNorm_sub_of_tendsto_subseq_toWeakSpace
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {x : ℕ → H} {z₁ z₂ : H} {l₁ l₂ : ℝ}
    (h₁ : Tendsto (fun n ↦ metricNorm M (x n - z₁)) atTop (𝓝 l₁))
    (h₂ : Tendsto (fun n ↦ metricNorm M (x n - z₂)) atTop (𝓝 l₂))
    {φ ψ : ℕ → ℕ} (hφ : StrictMono φ) (hψ : StrictMono ψ)
    (hxφ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z₁)))
    (hxψ : Tendsto (fun k ↦ toWeakSpace ℝ H (x (ψ k))) atTop (𝓝 (toWeakSpace ℝ H z₂))) :
    z₁ = z₂ := by
  have hdiff : Tendsto (fun n ↦ metricNorm M (x n - z₁) ^ 2 - metricNorm M (x n - z₂) ^ 2)
      atTop (𝓝 (l₁ ^ 2 - l₂ ^ 2)) := (h₁.pow 2).sub (h₂.pow 2)
  have hpol : ∀ w : H, metricNorm M (w - z₁) ^ 2 - metricNorm M (w - z₂) ^ 2 =
      metricNorm M z₁ ^ 2 - metricNorm M z₂ ^ 2 - 2 * ⟪M (z₁ - z₂), w⟫_ℝ := fun w ↦ by
    rw [metricNorm_sub_sq hM w z₁, metricNorm_sub_sq hM w z₂, real_inner_comm (M z₁) w,
      real_inner_comm (M z₂) w, map_sub, inner_sub_left]
    ring
  let f : StrongDual ℝ H := innerSL ℝ (M (z₁ - z₂))
  have hlim_f : ∀ {χ : ℕ → ℕ} {z : H}, StrictMono χ →
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (χ k))) atTop (𝓝 (toWeakSpace ℝ H z)) →
      l₁ ^ 2 - l₂ ^ 2 = metricNorm M z₁ ^ 2 - metricNorm M z₂ ^ 2 - 2 * f z := by
    intro χ z hχ hxχ
    have hf := (TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hxχ) f
    exact tendsto_nhds_unique ((hdiff.comp hχ.tendsto_atTop).congr fun k ↦ hpol (x (χ k)))
      (tendsto_const_nhds.sub (hf.const_mul 2))
  have hf_eq : f z₁ = f z₂ := by
    linarith [hlim_f hφ hxφ, hlim_f hψ hxψ]
  have hzero_sq : metricNorm M (z₁ - z₂) ^ 2 = 0 := by
    rw [metricNorm_sq hM, ← hM.inner_symm, inner_sub_right]
    exact sub_eq_zero.mpr hf_eq
  exact sub_eq_zero.mp ((metricNorm_eq_zero_iff hM).mp
    (by nlinarith [metricNorm_nonneg M (z₁ - z₂)]))

/-- **Weighted Opial weak convergence principle**: on a real Hilbert space, if
$\|x_n - z\|_M$ converges for every $z \in S$ ($S \neq \emptyset$) and every weak sequential
cluster point of $(x_n)$ belongs to $S$, then $x_n \rightharpoonup x^*$ weakly for a unique
$x^* \in S$. -/
theorem opial_tendsto_toWeakSpace_of_tendsto_metricNorm_sub [CompleteSpace H]
    {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {S : Set H} (hS : S.Nonempty) {x : ℕ → H}
    (hlim : ∀ z ∈ S, ∃ l : ℝ, Tendsto (fun n ↦ metricNorm M (x n - z)) atTop (𝓝 l))
    (hcluster : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ z : H,
      Tendsto (fun k ↦ toWeakSpace ℝ H (x (φ k))) atTop (𝓝 (toWeakSpace ℝ H z)) → z ∈ S) :
    ∃! xStar : H, xStar ∈ S ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  obtain ⟨z₀, hz₀⟩ := hS
  obtain ⟨l₀, hl₀⟩ := hlim z₀ hz₀
  have hK : IsCompact (closure (toWeakSpace ℝ H '' Set.range x)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      surjective_inclusionInDoubleDual_hilbert_metric
      (isBounded_range_of_tendsto_metricNorm_sub hM hl₀)
  obtain ⟨xStar, φ, hφ, hxφ⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK (fun n ↦ mem_range_self n)
  have hxStar : xStar ∈ S := hcluster φ hφ xStar hxφ
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨σ, -, hνσ⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨z, τ, hτ, hz_lim⟩ :=
      TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hK
        (u := fun k ↦ x (ν (σ k))) fun k ↦ mem_range_self _
    have hψ : StrictMono (fun k ↦ ν (σ (τ k))) := hνσ.comp hτ
    have hz : z ∈ S := hcluster (fun k ↦ ν (σ (τ k))) hψ z hz_lim
    obtain ⟨l₁, hl₁⟩ := hlim xStar hxStar
    obtain ⟨l₂, hl₂⟩ := hlim z hz
    have heq := eq_of_tendsto_metricNorm_sub_of_tendsto_subseq_toWeakSpace hM hl₁ hl₂ hφ hψ hxφ
      hz_lim
    exact ⟨fun k ↦ σ (τ k), heq ▸ hz_lim⟩
  refine ⟨xStar, ⟨hxStar, hweak⟩, fun y ⟨_, hy⟩ ↦ ?_⟩
  exact (toWeakSpace ℝ H).injective (tendsto_nhds_unique hy hweak)

/-- One-step squared $M$-norm descent for Krasnoselskii–Mann iterations of an operator `T` whose
displacement `I - T` is `c`-cocoercive in the $M$-metric ($M \succeq 0$). -/
theorem metricNorm_krasnoselskiiMann_succ_sub_sq_le {P : H →L[ℝ] H} (hP : P.IsPositive)
    {c : ℝ} {T : H → H} (hT : IsMetricCocoercive P c (fun x ↦ x - T x))
    {η : ℕ → ℝ} (x₀ : H) {zStar : H} (hz : zStar ∈ Function.fixedPoints T)
    {k : ℕ} (hη : 0 ≤ η k) :
    metricNorm P (krasnoselskiiMann T η x₀ (k + 1) - zStar) ^ 2 +
        η k * (2 * c - η k) *
          metricNorm P (krasnoselskiiMann T η x₀ k - T (krasnoselskiiMann T η x₀ k)) ^ 2 ≤
      metricNorm P (krasnoselskiiMann T η x₀ k - zStar) ^ 2 := by
  set xk := krasnoselskiiMann T η x₀ k
  set uk := xk - T xk
  have hsub : krasnoselskiiMann T η x₀ (k + 1) - zStar = (xk - zStar) - η k • uk := by
    simp only [xk, uk, krasnoselskiiMann_succ, smul_sub, sub_smul, one_smul]; abel
  have hcoc : c * metricNorm P uk ^ 2 ≤ ⟪uk, P (xk - zStar)⟫_ℝ := by
    have h0 := hT xk zStar
    have hz_eq : zStar - T zStar = 0 := sub_eq_zero.mpr (Function.mem_fixedPoints_iff.mp hz).symm
    simpa only [hz_eq, sub_zero] using h0
  rw [hsub, metricNorm_sub_sq_of_isPositive hP, metricNorm_smul, abs_of_nonneg hη, mul_pow,
    map_smul, real_inner_smul_right, inner_comm_of_isPositive hP uk (xk - zStar)]
  have h2η : 2 * η k * (c * metricNorm P uk ^ 2) ≤ 2 * η k * ⟪uk, P (xk - zStar)⟫_ℝ :=
    mul_le_mul_of_nonneg_left hcoc (by positivity)
  linarith

/-- **Weighted Krasnoselskii–Mann weak convergence**: if $M$ is a metric operator on a real Hilbert
space, $\mathrm{Id} - T$ is $c$-cocoercive in the $M$-metric with $1/2 < c$,
$\mathrm{Fix}(T) \neq \emptyset$, and $\eta_k \ge 0$ satisfies $\eta_k (2c - \eta_k) \ge \delta > 0$
for all $k$, then the Krasnoselskii–Mann iterates converge weakly to a unique fixed point of $T$. -/
theorem existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isMetricCocoercive_id_sub
    [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {c δ : ℝ} {T : H → H} (hT : IsMetricCocoercive M c (fun x ↦ x - T x))
    (hc : 1 / 2 < c) (hFix : (Function.fixedPoints T).Nonempty) {η : ℕ → ℝ} (hδ : 0 < δ)
    (hη_nn : ∀ k, 0 ≤ η k) (hη_bd : ∀ k, δ ≤ η k * (2 * c - η k)) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (krasnoselskiiMann T η x₀ k)) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) := by
  let x : ℕ → H := krasnoselskiiMann T η x₀
  have hstep : ∀ zStar ∈ Function.fixedPoints T, ∀ k : ℕ,
      metricNorm M (x (k + 1) - zStar) ^ 2 + δ * metricNorm M (x k - T (x k)) ^ 2 ≤
        metricNorm M (x k - zStar) ^ 2 := fun zStar hz k ↦ by
    have h1 := metricNorm_krasnoselskiiMann_succ_sub_sq_le hM.isPositive hT x₀ hz (hη_nn k)
    have h2 : δ * metricNorm M (x k - T (x k)) ^ 2 ≤
        η k * (2 * c - η k) * metricNorm M (x k - T (x k)) ^ 2 :=
      mul_le_mul_of_nonneg_right (hη_bd k) (sq_nonneg _)
    linarith
  have hlim : ∀ zStar ∈ Function.fixedPoints T,
      ∃ l : ℝ, Tendsto (fun k ↦ metricNorm M (x k - zStar)) atTop (𝓝 l) := by
    intro zStar hz
    have hanti : Antitone (fun k ↦ metricNorm M (x k - zStar) ^ 2) :=
      antitone_nat_of_succ_le fun k ↦ by
        have hk := hstep zStar hz k
        linarith [mul_nonneg hδ.le (sq_nonneg (metricNorm M (x k - T (x k))))]
    have hL := tendsto_atTop_ciInf hanti ⟨0, fun _ ⟨k, hk⟩ ↦ hk ▸ sq_nonneg _⟩
    refine ⟨Real.sqrt (⨅ k, metricNorm M (x k - zStar) ^ 2), ?_⟩
    exact ((Real.continuous_sqrt.tendsto _).comp hL).congr fun k ↦
      Real.sqrt_sq (metricNorm_nonneg M _)
  have ⟨z₀, hz₀⟩ := hFix
  have hsum_bd : ∀ N : ℕ,
      ∑ k ∈ Finset.range N, δ * metricNorm M (x k - T (x k)) ^ 2 ≤ metricNorm M (x 0 - z₀) ^ 2 :=
    fun N ↦ by
      have htel : ∑ k ∈ Finset.range N, δ * metricNorm M (x k - T (x k)) ^ 2 ≤
          ∑ k ∈ Finset.range N,
            (metricNorm M (x k - z₀) ^ 2 - metricNorm M (x (k + 1) - z₀) ^ 2) :=
        Finset.sum_le_sum fun k _ ↦ by linarith [hstep z₀ hz₀ k]
      rw [Finset.sum_range_sub' (fun k ↦ metricNorm M (x k - z₀) ^ 2) N] at htel
      linarith [sq_nonneg (metricNorm M (x N - z₀))]
  have hres_sum : Summable (fun k ↦ δ * metricNorm M (x k - T (x k)) ^ 2) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hsum_bd
  have hres_m0 : Tendsto (fun k ↦ metricNorm M (x k - T (x k))) atTop (𝓝 0) := by
    have hsq0 : Tendsto (fun k ↦ metricNorm M (x k - T (x k)) ^ 2) atTop (𝓝 0) := by
      simpa [hδ.ne'] using (hres_sum.tendsto_atTop_zero.const_mul δ⁻¹)
    simpa [Real.sqrt_zero, Function.comp_def, Real.sqrt_sq (metricNorm_nonneg M _)] using
      (Real.continuous_sqrt.tendsto 0).comp hsq0
  have hres_0 : Tendsto (fun k ↦ x k - T (x k)) atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hsp : 0 < Real.sqrt lMin := Real.sqrt_pos.mpr hM.pos_lower
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (le_div_iff₀' hsp).mpr (sqrt_lower_mul_norm_le_metricNorm hM _))
      (by simpa using hres_m0.div_const (Real.sqrt lMin))
  have hT_ne : IsMetricNonexpansive M T := hT.isMetricNonexpansive_of_id_sub hM.isPositive hc.le
  exact opial_tendsto_toWeakSpace_of_tendsto_metricNorm_sub hM hFix hlim fun φ hφ z hz_lim ↦
    (hT_ne.isWeaklyDemiclosedAtZero hM) (fun k ↦ x (φ k)) z hz_lim (hres_0.comp hφ.tendsto_atTop)

/-- Exact iteration ($x_{k+1} = T(x_k)$, i.e. $\eta_k \equiv 1$) weak convergence when
$\mathrm{Id} - T$ is $c$-cocoercive in the $M$-metric with $1/2 < c$. -/
theorem existsUnique_tendsto_toWeakSpace_iterate_of_isMetricCocoercive_id_sub
    [CompleteSpace H] {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    {c : ℝ} {T : H → H} (hT : IsMetricCocoercive M c (fun x ↦ x - T x))
    (hc : 1 / 2 < c) (hFix : (Function.fixedPoints T).Nonempty) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (T^[k] x₀)) atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have heq : ∀ k : ℕ, krasnoselskiiMann T (fun _ ↦ (1 : ℝ)) x₀ k = T^[k] x₀ := fun k ↦ by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [krasnoselskiiMann_succ, ih, sub_self, zero_smul, zero_add, one_smul,
        Function.iterate_succ_apply']
  simpa only [heq] using
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isMetricCocoercive_id_sub hM hT hc hFix
      (by linarith : 0 < 2 * c - 1) (fun _ ↦ zero_le_one) (fun _ ↦ by rw [one_mul]) x₀

/-- Strong convergence in finite dimensions for $x_{k+1} = T(x_k)$ when $\mathrm{Id} - T$ is
$c$-cocoercive in the $M$-metric with $1/2 < c$. -/
theorem existsUnique_tendsto_iterate_of_isMetricCocoercive_id_sub_of_finiteDimensional
    [FiniteDimensional ℝ H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {c : ℝ} {T : H → H}
    (hT : IsMetricCocoercive M c (fun x ↦ x - T x)) (hc : 1 / 2 < c)
    (hFix : (Function.fixedPoints T).Nonempty) (x₀ : H) :
    ∃! xStar : H, xStar ∈ Function.fixedPoints T ∧ Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) := by
  obtain ⟨xStar, ⟨hxStar, hx_weak⟩, hx_uniq⟩ :=
    existsUnique_tendsto_toWeakSpace_iterate_of_isMetricCocoercive_id_sub hM hT hc hFix x₀
  have hstrong : Tendsto (fun k ↦ T^[k] x₀) atTop (𝓝 xStar) := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hx_weak.isBounded_range_of_toWeakSpace
    exact TauCeti.tendsto_of_tendsto_toWeakSpace_of_isCompact (isCompact_closedBall (0 : H) C)
      (Eventually.of_forall fun k ↦ mem_closedBall_zero_iff.mpr (hC _ (mem_range_self k)))
      hx_weak
  refine ⟨xStar, ⟨hxStar, hstrong⟩, fun y ⟨hy_fix, hy_lim⟩ ↦ ?_⟩
  exact hx_uniq y ⟨hy_fix, ((toWeakSpaceCLM ℝ H).continuous.tendsto y).comp hy_lim⟩

/-- Maximal monotonicity of $A + \widehat{G}$ when $A$ is maximally monotone on a real Hilbert space
and $G : H \to H$ is single-valued monotone and Lipschitz. -/
theorem IsMaximalMonotone.opAdd_ofFun_of_lipschitzWith [CompleteSpace H] {A : H → Set H}
    (hA : IsMaximalMonotone A) {G : H → H} {K : ℝ≥0} (hG_mono : IsMonotoneOperator G)
    (hG_lip : LipschitzWith K G) : IsMaximalMonotone (opAdd A (ofFun G)) := by
  have hmono : IsSetMonotone (opAdd A (ofFun G)) :=
    isSetMonotone_opAdd hA.isSetMonotone (isSetMonotone_ofFun_iff.mpr hG_mono)
  let γ : ℝ := ((K : ℝ) + 1)⁻¹
  have hγ_pos : 0 < γ := inv_pos.mpr (by positivity)
  have hγK_lt : γ * (K : ℝ) < 1 := by
    dsimp only [γ]; rw [inv_mul_lt_iff₀ (by positivity)]; linarith
  let q : ℝ≥0 := ⟨γ * (K : ℝ), mul_nonneg hγ_pos.le K.coe_nonneg⟩
  have hsurj : ∀ y : H, ∃ x : H, y - x ∈ MonotoneOperator.opSmul γ (opAdd A (ofFun G)) x := by
    intro y
    let Φ : H → H := fun x ↦ resolvent A γ (y - γ • G x)
    have hΦ_lip : LipschitzWith q Φ := LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ by
      have hres := (hA.isFirmlyNonexpansive_resolvent hγ_pos).lipschitzWith_one.dist_le_mul
        (y - γ • G x₁) (y - γ • G x₂)
      simp only [NNReal.coe_one, one_mul, dist_eq_norm] at hres
      rw [show (y - γ • G x₁) - (y - γ • G x₂) = -(γ • (G x₁ - G x₂)) by rw [smul_sub]; abel,
        norm_neg, norm_smul, Real.norm_of_nonneg hγ_pos.le] at hres
      have hG := hG_lip.dist_le_mul x₁ x₂
      rw [dist_eq_norm, dist_eq_norm] at hG ⊢
      calc ‖Φ x₁ - Φ x₂‖ ≤ γ * ‖G x₁ - G x₂‖ := hres
        _ ≤ γ * ((K : ℝ) * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hG hγ_pos.le
        _ = (q : ℝ) * ‖x₁ - x₂‖ := by dsimp only [q]; rw [← mul_assoc]; rfl
    have hcontr : ContractingWith q Φ := ⟨by exact_mod_cast hγK_lt, hΦ_lip⟩
    let x : H := hcontr.fixedPoint Φ
    have hmemA : γ⁻¹ • ((y - γ • G x) - x) ∈ A x := by
      have h := hA.sub_resolvent_mem hγ_pos (y - γ • G x)
      change γ⁻¹ • ((y - γ • G x) - Φ x) ∈ A (Φ x) at h
      rwa [hcontr.fixedPoint_isFixedPt] at h
    refine ⟨x, γ⁻¹ • ((y - γ • G x) - x) + G x,
      ⟨γ⁻¹ • ((y - γ • G x) - x), hmemA, G x, rfl, rfl⟩, ?_⟩
    dsimp only; rw [smul_add, smul_inv_smul₀ hγ_pos.ne']; abel
  have hback := ((isSetMonotone_opSmul hγ_pos.le hmono).isMaximalMonotone_of_surjective_id_add
    hsurj).opSmul (inv_pos.mpr hγ_pos)
  rwa [opSmul_smul, inv_mul_cancel₀ hγ_pos.ne', opSmul_one] at hback

end MetricBrowderAndOpial

/-! ### Preconditioned Forward–Backward Splitting -/

section PreconditionedForwardBackward

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- The **preconditioned forward–backward splitting step**
$T_{\mathrm{FB}}(x) := P_{\sigma A}^M(x - \sigma M^{-1} B(x))
= (M + \sigma A)^{-1}(M x - \sigma B(x))$
for the structured monotone inclusion $0 \in A(x) + B(x)$. -/
noncomputable def precondFBStep {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (B : H → H) (σ : ℝ) (x : H) : H :=
  precondResolvent M A σ (x - σ • metricInv hM (B x))

/-- Definitional unfolding of `precondFBStep`. -/
theorem precondFBStep_def {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    (A : H → Set H) (B : H → H) (σ : ℝ) :
    precondFBStep hM A B σ = fun x ↦ precondResolvent M A σ (x - σ • metricInv hM (B x)) := rfl

/-- Pointwise evaluation of `precondFBStep`. -/
@[simp, grind =]
theorem precondFBStep_apply {M : H →L[ℝ] H} {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax)
    (A : H → Set H) (B : H → H) (σ : ℝ) (x : H) :
    precondFBStep hM A B σ x = precondResolvent M A σ (x - σ • metricInv hM (B x)) := rfl

/-- When $B = 0$, `precondFBStep` reduces to `precondResolvent M A σ`. -/
theorem precondFBStep_zero_right {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) (A : H → Set H) (σ : ℝ) (x : H) :
    precondFBStep hM A (fun _ ↦ 0) σ x = precondResolvent M A σ x := by simp [precondFBStep_apply]

/-- Variational inclusion characterization of `precondFBStep`: for maximally monotone `A` and
`σ > 0`, $w = T_{\mathrm{FB}}(x)$ iff $\sigma^{-1} M(x - w) - B(x) \in A(w)$. -/
theorem IsMaximalMonotone.eq_precondFBStep_iff {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    (B : H → H) {σ : ℝ} (hσ : 0 < σ) {w x : H} :
    w = precondFBStep hM A B σ x ↔ (1 / σ) • M (x - w) - B x ∈ A w := by
  rw [precondFBStep_apply, hA.eq_precondResolvent_iff hM hσ]
  have heq : (1 / σ) • M ((x - σ • metricInv hM (B x)) - w) = (1 / σ) • M (x - w) - B x := by
    rw [show (x - σ • metricInv hM (B x)) - w = (x - w) - σ • metricInv hM (B x) by abel,
      map_sub, map_smul, apply_metricInv, smul_sub, smul_smul, one_div_mul_cancel hσ.ne', one_smul]
  rw [heq]

/-- Inclusion satisfied by `precondFBStep`:
$\sigma^{-1} M(x - T_{\mathrm{FB}}(x)) - B(x) \in A(T_{\mathrm{FB}}(x))$. -/
theorem IsMaximalMonotone.precondFBStep_mem {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    (B : H → H) {σ : ℝ} (hσ : 0 < σ) (x : H) :
    (1 / σ) • M (x - precondFBStep hM A B σ x) - B x ∈ A (precondFBStep hM A B σ x) :=
  (hA.eq_precondFBStep_iff hM B hσ).mp rfl

/-- Fixed-point / zero-set equivalence for `precondFBStep`: for maximally monotone `A` and `σ > 0`,
`x` is a fixed point of `precondFBStep hM A B σ` iff `x ∈ zeroSet (opAdd A (ofFun B))`. -/
theorem IsMaximalMonotone.isFixedPt_precondFBStep_iff {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    (B : H → H) {σ : ℝ} (hσ : 0 < σ) {x : H} :
    Function.IsFixedPt (precondFBStep hM A B σ) x ↔ x ∈ zeroSet (opAdd A (ofFun B)) := by
  rw [Function.IsFixedPt, eq_comm, hA.eq_precondFBStep_iff hM B hσ, sub_self, map_zero,
    smul_zero, zero_sub, mem_zeroSet_iff, mem_opAdd_iff]
  refine ⟨fun hneg ↦ ⟨-B x, hneg, B x, rfl, neg_add_cancel _⟩, fun ⟨u, hu, _, rfl, hsum⟩ ↦ ?_⟩
  rwa [← eq_neg_of_add_eq_zero_left hsum]

/-- The fixed-point set of `precondFBStep hM A B σ` coincides with `zeroSet (opAdd A (ofFun B))`
for maximally monotone `A` and `σ > 0`. -/
@[simp]
theorem IsMaximalMonotone.fixedPoints_precondFBStep {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    (B : H → H) {σ : ℝ} (hσ : 0 < σ) :
    Function.fixedPoints (precondFBStep hM A B σ) = zeroSet (opAdd A (ofFun B)) :=
  Set.ext fun _ ↦ hA.isFixedPt_precondFBStep_iff hM B hσ

/-- **Key cocoercivity estimate for preconditioned forward–backward splitting**: if `A` is
maximally monotone, `M⁻¹ ∘ B` is $\beta_M$-cocoercive in the $M$-metric ($\beta_M > 0$), and
$\sigma > 0$, then $\mathrm{Id} - T_{\mathrm{FB}}$ is $(1 - \sigma / (4 \beta_M))$-cocoercive
in the $M$-metric. -/
theorem isMetricCocoercive_id_sub_precondFBStep {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {βM σ : ℝ}
    (hB : IsMetricCocoercive M βM (fun x ↦ metricInv hM (B x))) (hβ : 0 < βM) (hσ : 0 < σ) :
    IsMetricCocoercive M (1 - σ / (4 * βM)) (fun x ↦ x - precondFBStep hM A B σ x) := by
  intro x y
  set T := precondFBStep hM A B σ
  set w₁ := T x
  set w₂ := T y
  set u := (x - w₁) - (y - w₂)
  set v := metricInv hM (B x) - metricInv hM (B y)
  have h1 : (1 / σ) • M (x - w₁) - B x ∈ A w₁ := hA.precondFBStep_mem hM B hσ x
  have h2 : (1 / σ) • M (y - w₂) - B y ∈ A w₂ := hA.precondFBStep_mem hM B hσ y
  have hdiff : ((1 / σ) • M (x - w₁) - B x) - ((1 / σ) • M (y - w₂) - B y) =
      (1 / σ) • M (u - σ • v) := by
    simp only [u, v, map_sub, map_smul, apply_metricInv, smul_sub, smul_smul,
      one_div_mul_cancel hσ.ne', one_smul]
    abel
  have hmono : 0 ≤ σ * ⟪w₁ - w₂, ((1 / σ) • M (x - w₁) - B x) -
      ((1 / σ) • M (y - w₂) - B y)⟫_ℝ := mul_nonneg hσ.le (hA.isSetMonotone h1 h2)
  rw [hdiff, real_inner_smul_right, ← mul_assoc, mul_one_div_cancel hσ.ne', one_mul] at hmono
  have hw_eq : w₁ - w₂ = (x - y) - u := by dsimp only [u]; abel
  have hexp : ⟪w₁ - w₂, M (u - σ • v)⟫_ℝ =
      ⟪u, M (x - y)⟫_ℝ - metricNorm M u ^ 2 - σ * (⟪v, M (x - y)⟫_ℝ - ⟪u, M v⟫_ℝ) := by
    rw [hw_eq, map_sub, map_smul, inner_sub_left, inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, ← metricNorm_sq hM u,
      hM.inner_comm (x - y) u, hM.inner_comm (x - y) v]
    ring
  have hbase : metricNorm M u ^ 2 + σ * (⟪v, M (x - y)⟫_ℝ - ⟪u, M v⟫_ℝ) ≤
      ⟪u, M (x - y)⟫_ℝ := by linarith
  have hsq_comp : 0 ≤ metricNorm M (u - (2 * βM) • v) ^ 2 := sq_nonneg _
  rw [metricNorm_sub_sq hM, map_smul, real_inner_smul_right, metricNorm_smul,
    abs_of_pos (by positivity : 0 < 2 * βM), mul_pow] at hsq_comp
  have hcoc_v : βM * metricNorm M v ^ 2 ≤ ⟪v, M (x - y)⟫_ℝ := hB x y
  have hcs_uv : -(metricNorm M u ^ 2) ≤ 4 * βM * (⟪v, M (x - y)⟫_ℝ - ⟪u, M v⟫_ℝ) := by nlinarith
  have hmul_σ : -(σ * metricNorm M u ^ 2) ≤
      4 * βM * (σ * (⟪v, M (x - y)⟫_ℝ - ⟪u, M v⟫_ℝ)) := by
    nlinarith [mul_le_mul_of_nonneg_left hcs_uv hσ.le]
  have h4β : 0 < 4 * βM := by positivity
  have hfin : (4 * βM) * ((1 - σ / (4 * βM)) * metricNorm M u ^ 2) ≤
      (4 * βM) * ⟪u, M (x - y)⟫_ℝ := by
    rw [show (4 * βM) * ((1 - σ / (4 * βM)) * metricNorm M u ^ 2) =
      4 * βM * metricNorm M u ^ 2 - σ * metricNorm M u ^ 2 by field_simp [h4β.ne']]
    nlinarith
  exact le_of_mul_le_mul_left hfin h4β

/-- Cocoercivity of $\mathrm{Id} - T_{\mathrm{FB}}$ under Euclidean $\beta$-cocoercivity of `B`
($\beta > 0$): $\mathrm{Id} - T_{\mathrm{FB}}$ is $(1 - \sigma / (4 \beta l_{\min}))$-cocoercive
in the $M$-metric. -/
theorem isMetricCocoercive_id_sub_precondFBStep_of_isCocoercive {M : H →L[ℝ] H}
    {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {β σ : ℝ} (hB : IsCocoercive β B) (hβ : 0 < β)
    (hσ : 0 < σ) :
    IsMetricCocoercive M (1 - σ / (4 * (β * lMin))) (fun x ↦ x - precondFBStep hM A B σ x) :=
  isMetricCocoercive_id_sub_precondFBStep hM hA
    (isMetricCocoercive_comp_metricInv_of_isCocoercive hM hβ.le hB) (mul_pos hβ hM.pos_lower) hσ

/-- **Extended averagedness of `precondFBStep`** under $M$-cocoercive $M^{-1} \circ B$:
when $0 < \sigma \le 2 \beta_M$, `precondFBStep hM A B σ` is
$(2\beta_M / (4\beta_M - \sigma))$-averaged on $(0, 1]$ in the $M$-metric. -/
theorem isMetricAveragedIoc_precondFBStep {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {βM σ : ℝ}
    (hB : IsMetricCocoercive M βM (fun x ↦ metricInv hM (B x))) (hβ : 0 < βM)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 2 * βM) :
    IsMetricAveragedIoc M (2 * βM / (4 * βM - σ)) (precondFBStep hM A B σ) := by
  have hden : 0 < 4 * βM - σ := by linarith
  have hθ0 : 0 < 2 * βM / (4 * βM - σ) := div_pos (by positivity) hden
  have hθ1 : 2 * βM / (4 * βM - σ) ≤ 1 := (div_le_one hden).mpr (by linarith)
  rw [isMetricAveragedIoc_iff_isMetricCocoercive_id_sub hM.isPositive hθ0 hθ1]
  have hcoef : 1 / (2 * (2 * βM / (4 * βM - σ))) = 1 - σ / (4 * βM) := by
    field_simp [hden.ne', hβ.ne']; ring
  rw [hcoef]
  exact isMetricCocoercive_id_sub_precondFBStep hM hA hB hβ hσ0

/-- **Extended averagedness of `precondFBStep`** under Euclidean $\beta$-cocoercivity of `B`:
when $0 < \sigma \le 2 \beta l_{\min}$, `precondFBStep hM A B σ` is
$(2 \beta l_{\min} / (4 \beta l_{\min} - \sigma))$-averaged on $(0, 1]$ in the $M$-metric. -/
theorem isMetricAveragedIoc_precondFBStep_of_isCocoercive {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {β σ : ℝ} (hB : IsCocoercive β B) (hβ : 0 < β)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 2 * β * lMin) :
    IsMetricAveragedIoc M (2 * (β * lMin) / (4 * (β * lMin) - σ)) (precondFBStep hM A B σ) :=
  isMetricAveragedIoc_precondFBStep hM hA
    (isMetricCocoercive_comp_metricInv_of_isCocoercive hM hβ.le hB) (mul_pos hβ hM.pos_lower)
    hσ0 (by linarith)

/-- `precondFBStep hM A B σ` is $M$-nonexpansive whenever $0 < \sigma \le 2 \beta l_{\min}$. -/
theorem isMetricNonexpansive_precondFBStep_of_isCocoercive {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {β σ : ℝ} (hB : IsCocoercive β B) (hβ : 0 < β)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 2 * β * lMin) :
    IsMetricNonexpansive M (precondFBStep hM A B σ) :=
  (isMetricAveragedIoc_precondFBStep_of_isCocoercive hM hA hB hβ hσ0 hσ1).isMetricNonexpansive
    hM.isPositive

/-- Quantitative two-point contraction bound for `precondFBStep`:
$\|T(x) - T(y)\|_M^2 + (1 - \frac{\sigma}{2\beta l_{\min}})\|(x - T(x)) - (y - T(y))\|_M^2
\le \|x - y\|_M^2$. -/
theorem metricNorm_precondFBStep_sub_sq_add_le_of_isCocoercive {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {β σ : ℝ} (hB : IsCocoercive β B) (hβ : 0 < β)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 2 * β * lMin) (x y : H) :
    metricNorm M (precondFBStep hM A B σ x - precondFBStep hM A B σ y) ^ 2 +
        (1 - σ / (2 * (β * lMin))) *
          metricNorm M ((x - precondFBStep hM A B σ x) - (y - precondFBStep hM A B σ y)) ^ 2 ≤
      metricNorm M (x - y) ^ 2 := by
  have havg := isMetricAveragedIoc_precondFBStep_of_isCocoercive hM hA hB hβ hσ0 hσ1
  have hineq := havg.norm_sub_sq_add_div_le hM.isPositive x y
  have hden : 0 < 4 * (β * lMin) - σ := by linarith
  have hcoef : (1 - 2 * (β * lMin) / (4 * (β * lMin) - σ)) /
      (2 * (β * lMin) / (4 * (β * lMin) - σ)) = 1 - σ / (2 * (β * lMin)) := by
    have h2 : 2 * (β * lMin) ≠ 0 := mul_ne_zero two_ne_zero (mul_ne_zero hβ.ne' hM.pos_lower.ne')
    rw [one_sub_div hden.ne', div_div_div_cancel_right₀ hden.ne']
    field_simp [h2, hM.pos_lower.ne']; ring
  rwa [hcoef] at hineq

/-- One-step Fejér descent for `precondFBStep` at a zero $z^* \in \mathrm{zer}(A + B)$:
$\|T(x) - z^*\|_M^2 + (1 - \frac{\sigma}{2\beta l_{\min}})\|x - T(x)\|_M^2 \le \|x - z^*\|_M^2$.
-/
theorem metricNorm_precondFBStep_sub_zero_sq_add_le_of_isCocoercive {M : H →L[ℝ] H}
    {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {β σ : ℝ} (hB : IsCocoercive β B) (hβ : 0 < β)
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 2 * β * lMin) (x : H) {zStar : H}
    (hz : zStar ∈ zeroSet (opAdd A (ofFun B))) :
    metricNorm M (precondFBStep hM A B σ x - zStar) ^ 2 +
        (1 - σ / (2 * (β * lMin))) * metricNorm M (x - precondFBStep hM A B σ x) ^ 2 ≤
      metricNorm M (x - zStar) ^ 2 := by
  have hz_fix : precondFBStep hM A B σ zStar = zStar :=
    (hA.isFixedPt_precondFBStep_iff hM B hσ0).mpr hz
  have h := metricNorm_precondFBStep_sub_sq_add_le_of_isCocoercive hM hA hB hβ hσ0 hσ1 x zStar
  simpa only [hz_fix, sub_self, sub_zero] using h

private lemma half_lt_one_sub_div_four {β lMin σ : ℝ} (hβ : 0 < β) (hl : 0 < lMin)
    (hσ : σ < 2 * β * lMin) : 1 / 2 < 1 - σ / (4 * (β * lMin)) := by
  have hden : 0 < 4 * (β * lMin) := by positivity
  have hdiv : σ / (4 * (β * lMin)) < 1 / 2 := by rw [div_lt_div_iff₀ hden (by norm_num)]; linarith
  linarith

/-- **Relaxed preconditioned forward–backward weak convergence**: for maximally monotone `A`,
$\beta$-cocoercive `B` ($\beta > 0$), $0 < \sigma < 2\beta l_{\min}$, and relaxation schedule
$\eta_k \ge 0$ with $\eta_k (2 - \frac{\sigma}{2\beta l_{\min}} - \eta_k) \ge \delta > 0$,
the Krasnoselskii–Mann iterates of `precondFBStep hM A B σ` converge weakly to a unique zero in
`zeroSet (opAdd A (ofFun B))`. -/
theorem existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_precondFB_km {M : H →L[ℝ] H}
    {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {β σ δ : ℝ} (hB : IsCocoercive β B)
    (hβ : 0 < β) (hσ0 : 0 < σ) (hσ1 : σ < 2 * β * lMin)
    (hZero : (zeroSet (opAdd A (ofFun B))).Nonempty) (hδ : 0 < δ) {η : ℕ → ℝ}
    (hη_nn : ∀ k, 0 ≤ η k) (hη_bd : ∀ k, δ ≤ η k * (2 - σ / (2 * (β * lMin)) - η k))
    (x₀ : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H (krasnoselskiiMann (precondFBStep hM A B σ) η x₀ k))
        atTop (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hη_bd' : ∀ k, δ ≤ η k * (2 * (1 - σ / (4 * (β * lMin))) - η k) := fun k ↦ by
    have heq : 2 * (1 - σ / (4 * (β * lMin))) = 2 - σ / (2 * (β * lMin)) := by
      field_simp [hβ.ne', hM.pos_lower.ne']; ring
    rw [heq]; exact hη_bd k
  have hFix : (Function.fixedPoints (precondFBStep hM A B σ)).Nonempty := by
    rwa [hA.fixedPoints_precondFBStep hM B hσ0]
  simpa only [hA.fixedPoints_precondFBStep hM B hσ0] using
    existsUnique_tendsto_toWeakSpace_krasnoselskiiMann_of_isMetricCocoercive_id_sub hM
      (isMetricCocoercive_id_sub_precondFBStep_of_isCocoercive hM hA hB hβ hσ0)
      (half_lt_one_sub_div_four hβ hM.pos_lower hσ1) hFix hδ hη_nn hη_bd' x₀

/-- **Unrelaxed preconditioned forward–backward weak convergence**: for maximally monotone `A`,
$\beta$-cocoercive `B` ($\beta > 0$), and $0 < \sigma < 2\beta l_{\min}$, the iterates
$x_{k+1} = T_{\mathrm{FB}}(x_k)$ converge weakly to a unique point in
`zeroSet (opAdd A (ofFun B))`. -/
theorem existsUnique_mem_zeroSet_and_tendsto_toWeakSpace_iterate_precondFB {M : H →L[ℝ] H}
    {lMin lMax : ℝ} (hM : IsMetricOperator M lMin lMax) {A : H → Set H}
    (hA : IsMaximalMonotone A) {B : H → H} {β σ : ℝ} (hB : IsCocoercive β B)
    (hβ : 0 < β) (hσ0 : 0 < σ) (hσ1 : σ < 2 * β * lMin)
    (hZero : (zeroSet (opAdd A (ofFun B))).Nonempty) (x₀ : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (fun k ↦ toWeakSpace ℝ H ((precondFBStep hM A B σ)^[k] x₀)) atTop
        (𝓝 (toWeakSpace ℝ H xStar)) := by
  have hFix : (Function.fixedPoints (precondFBStep hM A B σ)).Nonempty := by
    rwa [hA.fixedPoints_precondFBStep hM B hσ0]
  simpa only [hA.fixedPoints_precondFBStep hM B hσ0] using
    existsUnique_tendsto_toWeakSpace_iterate_of_isMetricCocoercive_id_sub hM
      (isMetricCocoercive_id_sub_precondFBStep_of_isCocoercive hM hA hB hβ hσ0)
      (half_lt_one_sub_div_four hβ hM.pos_lower hσ1) hFix x₀

/-- **Finite-dimensional strong convergence of preconditioned forward–backward splitting**: when
`H` is finite-dimensional and $0 < \sigma < 2\beta l_{\min}$, `(precondFBStep hM A B σ)^[k] x₀`
converges in norm to a unique point in `zeroSet (opAdd A (ofFun B))`. -/
theorem existsUnique_mem_zeroSet_and_tendsto_iterate_precondFB_of_finiteDimensional
    [FiniteDimensional ℝ H] {M : H →L[ℝ] H} {lMin lMax : ℝ}
    (hM : IsMetricOperator M lMin lMax) {A : H → Set H} (hA : IsMaximalMonotone A)
    {B : H → H} {β σ : ℝ} (hB : IsCocoercive β B) (hβ : 0 < β) (hσ0 : 0 < σ)
    (hσ1 : σ < 2 * β * lMin) (hZero : (zeroSet (opAdd A (ofFun B))).Nonempty) (x₀ : H) :
    ∃! xStar : H, xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
      Tendsto (fun k ↦ (precondFBStep hM A B σ)^[k] x₀) atTop (𝓝 xStar) := by
  have hFix : (Function.fixedPoints (precondFBStep hM A B σ)).Nonempty := by
    rwa [hA.fixedPoints_precondFBStep hM B hσ0]
  simpa only [hA.fixedPoints_precondFBStep hM B hσ0] using
    existsUnique_tendsto_iterate_of_isMetricCocoercive_id_sub_of_finiteDimensional hM
      (isMetricCocoercive_id_sub_precondFBStep_of_isCocoercive hM hA hB hβ hσ0)
      (half_lt_one_sub_div_four hβ hM.pos_lower hσ1) hFix x₀

end PreconditionedForwardBackward

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Nontrivial positive witness on any `[Nontrivial H] [CompleteSpace H]`: for $M = 2 \mathrm{Id}$,
$A = \widehat{\mathrm{Id}}$, $B = \mathrm{Id}$, and $\sigma = 1 < 4$, `precondFBStep hM A B 1`
moves every nonzero $v$ strictly closer to $0$ and converges strongly to the unique zero $0$. -/
theorem exists_nontrivial_precondFB_convergent_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (M : H →L[ℝ] H) (hM : IsMetricOperator M 2 2) (A : H → Set H) (B : H → H)
      (v xStar : H),
      v ≠ 0 ∧ IsMaximalMonotone A ∧ IsCocoercive 1 B ∧
        precondFBStep hM A B 1 v ≠ v ∧
        xStar ∈ zeroSet (opAdd A (ofFun B)) ∧
        Tendsto (fun k ↦ (precondFBStep hM A B 1)^[k] v) atTop (𝓝 xStar) := by
  let M : H →L[ℝ] H := (2 : ℝ) • ContinuousLinearMap.id ℝ H
  have hM : IsMetricOperator M 2 2 :=
    ⟨fun _ _ ↦ by simp [M, real_inner_smul_left, real_inner_smul_right], by norm_num,
      fun x ↦ by simp [M, real_inner_smul_right], fun x ↦ by simp [M, real_inner_smul_right]⟩
  let A : H → Set H := ofFun id
  let B : H → H := id
  have hA : IsMaximalMonotone A := isMaximalMonotone_ofFun_id
  have hB : IsCocoercive 1 B := fun x y ↦ by simp [B]
  have hstep : ∀ x : H, precondFBStep hM A B 1 x = (1 / 3 : ℝ) • x := fun x ↦ by
    rw [eq_comm, hA.eq_precondFBStep_iff hM B zero_lt_one]
    change (1 / 1 : ℝ) • M (x - (1 / 3 : ℝ) • x) - x = (1 / 3 : ℝ) • x
    simp only [M, one_div, inv_one, one_smul, FunLike.coe_smul,
      ContinuousLinearMap.id_apply, Pi.smul_apply]
    module
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have hne : precondFBStep hM A B 1 v ≠ v := by
    rw [hstep v]; intro h
    have hsub : (2 / 3 : ℝ) • v = 0 := by
      calc (2 / 3 : ℝ) • v = v - (1 / 3 : ℝ) • v := by module
        _ = 0 := by rw [h, sub_self]
    exact hv ((smul_eq_zero.mp hsub).resolve_left (by norm_num))
  have h0 : (0 : H) ∈ zeroSet (opAdd A (ofFun B)) := by simp [A, B]
  have hlim : Tendsto (fun k ↦ (precondFBStep hM A B 1)^[k] v) atTop (𝓝 (0 : H)) := by
    have hit : ∀ k : ℕ, (precondFBStep hM A B 1)^[k] v = ((1 / 3 : ℝ) ^ k) • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih => rw [Function.iterate_succ_apply', ih, hstep, smul_smul, pow_succ']
    simp_rw [hit]
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 3 : ℝ))
      (by norm_num) (by norm_num)).smul_const v
  exact ⟨M, hM, A, B, v, 0, hv, hA, hB, hne, h0, hlim⟩

/-- Constrained set-valued witness on `ℝ` with normal cone $N_{[0, \infty)}$ and $B(x) = x + 1$:
`zeroSet (opAdd A (ofFun B)) = {0}`, `precondFBStep` moves $x_0 = 1$ strictly inward, and the
iterates converge to $0$. -/
theorem exists_nonneg_cone_precondFB_witness :
    ∃ (M : ℝ →L[ℝ] ℝ) (hM : IsMetricOperator M 1 1) (A : ℝ → Set ℝ) (B : ℝ → ℝ),
      IsMaximalMonotone A ∧ IsCocoercive 1 B ∧
        zeroSet (opAdd A (ofFun B)) = {0} ∧
        precondFBStep hM A B (1 / 2) 1 = 0 ∧
        Tendsto (fun k ↦ (precondFBStep hM A B (1 / 2))^[k] 1) atTop (𝓝 0) := by
  let M : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  have hM : IsMetricOperator M 1 1 := isMetricOperator_id
  let A : ℝ → Set ℝ := VariationalAnalysis.convexNormalCone (Set.Ici 0)
  let B : ℝ → ℝ := fun x ↦ x + 1
  have hA : IsMaximalMonotone A :=
    isMaximalMonotone_convexNormalCone ⟨0, Set.mem_Ici.mpr le_rfl⟩ isClosed_Ici (convex_Ici 0)
  have hB : IsCocoercive 1 B := fun x y ↦ by simp [B]
  have hZero : zeroSet (opAdd A (ofFun B)) = {0} := by
    ext x
    rw [mem_zeroSet_iff, mem_opAdd_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨u, hu, _, rfl, hsum⟩
      have hu_eq : u = -(x + 1) := eq_neg_of_add_eq_zero_left hsum
      subst hu_eq
      rw [VariationalAnalysis.mem_convexNormalCone_iff] at hu
      have h0 := hu.2 0 (Set.mem_Ici.mpr le_rfl)
      simp only [RCLike.inner_apply, conj_trivial, zero_sub] at h0
      have hx0 : x ≤ 0 := by nlinarith [Set.mem_Ici.mp hu.1]
      exact le_antisymm hx0 (Set.mem_Ici.mp hu.1)
    · rintro rfl
      refine ⟨-1, ?_, 1, by simp [B], by norm_num⟩
      rw [VariationalAnalysis.mem_convexNormalCone_iff]
      refine ⟨Set.mem_Ici.mpr le_rfl, fun y hy ↦ ?_⟩
      simp only [RCLike.inner_apply, conj_trivial, sub_zero]
      linarith [Set.mem_Ici.mp hy]
  have hstep : ∀ x : ℝ, precondFBStep hM A B (1 / 2) x = max 0 ((x - 1) / 2) := fun x ↦ by
    rw [eq_comm, hA.eq_precondFBStep_iff hM B (by norm_num),
      VariationalAnalysis.mem_convexNormalCone_iff]
    refine ⟨Set.mem_Ici.mpr (le_max_left _ _), fun y hy ↦ ?_⟩
    simp only [M, ContinuousLinearMap.id_apply, B, RCLike.inner_apply, conj_trivial, smul_eq_mul]
    have hy0 : 0 ≤ y := Set.mem_Ici.mp hy
    rcases le_total ((x - 1) / 2) 0 with hle | hge
    · rw [max_eq_left hle, sub_zero]
      nlinarith
    · rw [max_eq_right hge]
      nlinarith
  have h1 : precondFBStep hM A B (1 / 2) 1 = 0 := by rw [hstep]; norm_num
  have h0 : precondFBStep hM A B (1 / 2) 0 = 0 := by rw [hstep]; norm_num
  have hit : ∀ k : ℕ, 1 ≤ k → (precondFBStep hM A B (1 / 2))^[k] 1 = 0 := fun k hk ↦ by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    induction m with
    | zero => simpa using h1
    | succ m ih => rw [Function.iterate_succ_apply', ih (Nat.le_add_left 1 m), h0]
  have hlim : Tendsto (fun k ↦ (precondFBStep hM A B (1 / 2))^[k] 1) atTop (𝓝 0) :=
    tendsto_atTop_of_eventually_const (i₀ := 1) fun k hk ↦ hit k hk
  exact ⟨M, hM, A, B, hA, hB, hZero, h1, hlim⟩

/-- **Stepsize boundary and divergence witness**: on any nontrivial real Hilbert space $H$, taking
$M = \mathrm{Id}$ ($l_{\min} = 1$), $A = \widehat{0}$, and $B = \mathrm{Id}$ ($\beta = 1$):
at the critical threshold $\sigma = 2 = 2\beta l_{\min}$, `precondFBStep` is $x \mapsto -x$, which
is $M$-nonexpansive yet fails `IsMetricAveragedIoc M θ` for all $\theta < 1$ and oscillates; at
$\sigma = 3 > 2\beta l_{\min}$, `precondFBStep` fails $M$-nonexpansiveness. -/
theorem exists_precondFBStep_critical_and_divergent_witness (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Nontrivial H] :
    ∃ (M : H →L[ℝ] H) (hM : IsMetricOperator M 1 1) (A : H → Set H) (B : H → H) (v : H),
      v ≠ 0 ∧ IsMaximalMonotone A ∧ IsCocoercive 1 B ∧
        IsMetricNonexpansive M (precondFBStep hM A B 2) ∧
        (∀ θ : ℝ, θ < 1 → ¬ IsMetricAveragedIoc M θ (precondFBStep hM A B 2)) ∧
        (∀ k : ℕ, (precondFBStep hM A B 2)^[k] v = ((-1 : ℝ) ^ k) • v) ∧
        ¬ IsMetricNonexpansive M (precondFBStep hM A B 3) := by
  let M : H →L[ℝ] H := ContinuousLinearMap.id ℝ H
  have hM : IsMetricOperator M 1 1 := isMetricOperator_id
  let A : H → Set H := ofFun 0
  let B : H → H := id
  have hA : IsMaximalMonotone A := isMaximalMonotone_zero
  have hB : IsCocoercive 1 B := fun x y ↦ by simp [B]
  have h2 : ∀ x : H, precondFBStep hM A B 2 x = -x := fun x ↦ by
    rw [eq_comm, hA.eq_precondFBStep_iff hM B (by norm_num)]
    change (1 / 2 : ℝ) • M (x - -x) - x = 0
    simp only [M, ContinuousLinearMap.id_apply]; module
  have h3 : ∀ x : H, precondFBStep hM A B 3 x = (-2 : ℝ) • x := fun x ↦ by
    rw [eq_comm, hA.eq_precondFBStep_iff hM B (by norm_num)]
    change (1 / 3 : ℝ) • M (x - (-2 : ℝ) • x) - x = 0
    simp only [M, ContinuousLinearMap.id_apply]; module
  obtain ⟨v, hv⟩ := exists_ne (0 : H)
  have h2_ne : IsMetricNonexpansive M (precondFBStep hM A B 2) := fun x y ↦ by
    rw [h2 x, h2 y, show -x - -y = -(x - y) by abel, metricNorm_neg]
  have h2_not_avg : ∀ θ : ℝ, θ < 1 → ¬ IsMetricAveragedIoc M θ (precondFBStep hM A B 2) := by
    intro θ hθ1 havg
    have hcoc := havg.isMetricCocoercive_id_sub hM.isPositive v 0
    dsimp only at hcoc
    rw [h2 v, h2 0, neg_zero, sub_zero, sub_neg_eq_add, ← two_smul ℝ v, sub_zero,
      metricNorm_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2), mul_pow, metricNorm_id,
      show M (v - 0) = v by simp [M], real_inner_smul_left, real_inner_self_eq_norm_sq] at hcoc
    have hv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    have hle : 1 / (2 * θ) * 4 ≤ 2 := by nlinarith
    have hmul : 2 ≤ 2 * θ := by
      calc (2 : ℝ) = (1 / (2 * θ) * 4) * θ := by field_simp [havg.1.1.ne']; ring
        _ ≤ 2 * θ := mul_le_mul_of_nonneg_right hle havg.1.1.le
    linarith
  have h2_it : ∀ k : ℕ, (precondFBStep hM A B 2)^[k] v = ((-1 : ℝ) ^ k) • v := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih, h2, ← neg_one_smul ℝ, smul_smul, pow_succ']
  have h3_not_ne : ¬ IsMetricNonexpansive M (precondFBStep hM A B 3) := by
    intro hne
    have h := hne v 0
    rw [h3 v, h3 0, smul_zero, sub_zero, sub_zero, metricNorm_smul, metricNorm_id,
      abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg] at h
    linarith [norm_pos_iff.mpr hv]
  exact ⟨M, hM, A, B, v, hv, hA, hB, h2_ne, h2_not_avg, h2_it, h3_not_ne⟩

end Witnesses

end MonotoneOperator

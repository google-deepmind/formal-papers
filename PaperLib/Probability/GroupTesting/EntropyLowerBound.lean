module

public import PaperLib.Probability.GroupTesting.Hypergraph
public import PaperLib.InformationTheory.Entropy.SourceCoding
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

import Mathlib.Analysis.Convex.Jensen
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Information-Theoretic Entropy and Fano Lower Bounds for Group Testing

This module establishes information-theoretic lower bounds on the expected number of queries of
adaptive, randomized, and non-adaptive group testing algorithms over general correlated hypergraph
priors $\mathcal{D}$ on $2^V$, using only standard Lean axioms:

1. Decision-tree query traces (`QueryComplexity.DTree.trace`) and their prefix-free encoding
   property whenever leaf evaluation is injective on the support of an input family.
2. Zero-error Shannon entropy lower bounds $H_2(\mathcal{D}) \le \mathbb{E}[L]$ for deterministic
   and randomized adaptive group testing algorithms.
3. Variable-length Fano lower bounds relating the prior entropy $H_2(\mathcal{D})$, the error
   probability $P_e$, the binary entropy $h_2(P_e)$, and the expected query cost $\mathbb{E}[L]$,
   including the sharp $|E| - 1$ refinement, the randomized adaptive bound via concavity of
   `Real.binEntropy`, the non-adaptive fixed-length bound, and the uniform-prior specialization.
4. Sharpness counterexamples refuting the naive linear bound $(1 - P_e) H_2(\mathcal{D}) \le
   \mathbb{E}[L]$ for general non-uniform priors, both with an explicit $1$-vertex independent
   Bernoulli prior and with an unbounded gap at any prescribed error rate $\varepsilon \in (0, 1)$.

## Main declarations

- `QueryComplexity.DTree.trace`, `QueryComplexity.DTree.trace_length`,
  `QueryComplexity.DTree.trace_prefix_imp_eval_eq`,
  `QueryComplexity.DTree.trace_isPrefixFreeCode_of_eval_injective`
- `ProbabilityTheory.pmfEntropyBase_le_hypergraphExpectedCost_of_error_zero`
- `ProbabilityTheory.pmfEntropyBase_le_randomized_expectedCost_of_error_zero`
- `ProbabilityTheory.fano_hypergraphExpectedCost_lower_bound`
- `ProbabilityTheory.fano_hypergraphExpectedCost_lower_bound_sub_one`
- `ProbabilityTheory.fano_randomized_expectedCost_lower_bound`
- `ProbabilityTheory.fano_nonAdaptive_lower_bound`
- `ProbabilityTheory.uniform_fano_hypergraphExpectedCost_lower_bound`
- `ProbabilityTheory.exists_counterexample_naive_entropy_lower_bound`
- `ProbabilityTheory.exists_unbounded_gap_naive_entropy_lower_bound`

## References

* Hesam Nikpey, Saswati Sarkar, Shirin Saeedi Bidokhti, *Group Testing with General Correlation
  Using Hypergraphs*, arXiv:2412.17751 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators ENNReal

namespace QueryComplexity.DTree

/-! ### Decision-tree query traces and prefix-free codes -/

/-- Sequence of oracle answers observed along the root-to-leaf path of decision tree `T` on
oracle `y`. -/
def trace {I A O : Type*} : DTree I A O → (I → A) → List A
  | .leaf _, _ => []
  | .node q k, y => y q :: (k (y q)).trace y

/-- Definitional unfolding of `DTree.trace`. -/
lemma trace_def {I A O : Type*} (T : DTree I A O) (y : I → A) :
    T.trace y = match T with
      | .leaf _ => []
      | .node q k => y q :: (k (y q)).trace y := by
  cases T <;> rfl

/-- Evaluating `trace` on a leaf produces the empty list. -/
@[simp, grind =] lemma trace_leaf {I A O : Type*} (o : O) (y : I → A) :
    (DTree.leaf o : DTree I A O).trace y = [] := by rfl

/-- Evaluating `trace` on an internal node prepends the query answer to the subtree trace. -/
@[simp, grind =] lemma trace_node {I A O : Type*} (q : I) (k : A → DTree I A O) (y : I → A) :
    (DTree.node q k).trace y = y q :: (k (y q)).trace y := by rfl

/-- The length of a decision-tree trace equals the query cost of the tree on the same oracle. -/
@[simp] lemma trace_length {I A O : Type*} (T : DTree I A O) (y : I → A) :
    (T.trace y).length = T.cost y := by
  induction T with
  | leaf _ => simp
  | node q k ih =>
      simp only [trace_node, List.length_cons, cost_node, ih]
      omega

/-- If the query trace of `T` on `y₁` is a prefix of its trace on `y₂`, then `T` reaches the same
leaf and returns the same output on `y₁` and `y₂`. -/
theorem trace_prefix_imp_eval_eq {I A O : Type*} (T : DTree I A O) {y₁ y₂ : I → A}
    (h : T.trace y₁ <+: T.trace y₂) : T.eval y₁ = T.eval y₂ := by
  induction T with
  | leaf _ => simp
  | node q k ih =>
      simp only [trace_node] at h
      rcases List.cons_prefix_cons.mp h with ⟨heq, hpref⟩
      simp only [eval_node, heq]
      rw [heq] at hpref
      exact ih (y₂ q) hpref

/-- If `T.eval ∘ f` is injective on `α`, then the induced trace map `a ↦ T.trace (f a)` is an
injective prefix-free code. -/
theorem trace_isPrefixFreeCode_of_eval_injective {α I A O : Type*} (T : DTree I A O)
    (f : α → I → A) (hinj : Function.Injective fun a ↦ T.eval (f a)) :
    InformationTheory.IsPrefixFreeCode (fun a ↦ T.trace (f a)) :=
  InformationTheory.isPrefixFreeCode_iff_forall_prefix.mpr fun _ _ hpref ↦
    hinj (trace_prefix_imp_eval_eq T hpref)

end QueryComplexity.DTree

namespace ProbabilityTheory

/-! ### Private entropy-algebra helpers -/

/-- Upper bound on the sum of `Real.negMulLog` over a finite set of nonnegative weights via the
elementary logarithm inequality $\ln t \le t - 1$. -/
private lemma sum_negMulLog_le_of_finset {α : Type*} (S : Finset α) (w : α → ℝ)
    (hw : ∀ x ∈ S, 0 ≤ w x) :
    ∑ x ∈ S, Real.negMulLog (w x) ≤
      Real.negMulLog (∑ x ∈ S, w x) + (∑ x ∈ S, w x) * Real.log (S.card : ℝ) := by
  set W : ℝ := ∑ x ∈ S, w x
  have hW_nn : 0 ≤ W := Finset.sum_nonneg hw
  by_cases hW0 : W = 0
  · have hzero : ∀ x ∈ S, w x = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hw).mp hW0
    have hlhs : ∑ x ∈ S, Real.negMulLog (w x) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by simp [hzero x hx]
    rw [hlhs, hW0]
    simp
  · have hW_pos : 0 < W := lt_of_le_of_ne hW_nn (Ne.symm hW0)
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      simp [W, hempty] at hW0
    have hcard_pos : (0 : ℝ) < (S.card : ℝ) := by
      exact_mod_cast hS_ne.card_pos
    set u : ℝ := W / (S.card : ℝ)
    have hu_pos : 0 < u := div_pos hW_pos hcard_pos
    have hpt : ∀ x ∈ S, Real.negMulLog (w x) ≤ -(w x * Real.log u) + (u - w x) := by
      intro x hx
      by_cases hwx0 : w x = 0
      · simp [hwx0, hu_pos.le]
      · have hwx_pos : 0 < w x := lt_of_le_of_ne (hw x hx) (Ne.symm hwx0)
        have hlog := Real.log_le_sub_one_of_pos (div_pos hu_pos hwx_pos)
        rw [Real.log_div hu_pos.ne' hwx_pos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hwx_pos.le
        have hsimpl : w x * (u / w x - 1) = u - w x := by
          field_simp [hwx_pos.ne']
        rw [hsimpl] at hmul
        rw [Real.negMulLog_def]
        dsimp only
        linarith
    have hsum := Finset.sum_le_sum hpt
    have hrhs : ∑ x ∈ S, (-(w x * Real.log u) + (u - w x)) =
        Real.negMulLog W + W * Real.log (S.card : ℝ) := by
      rw [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
      have hcard_u : (S.card : ℝ) * u = W := mul_div_cancel₀ W hcard_pos.ne'
      rw [hcard_u, Real.log_div hW_pos.ne' hcard_pos.ne', Real.negMulLog_def]
      ring
    exact hsum.trans_eq hrhs

section EntropyBounds

variable {V : Type*} [Fintype V] [DecidableEq V]

private lemma sum_negMulLog_conditionPMF (𝒟 : PMF (Finset V)) (A : Finset (Finset V))
    (hA : 0 < ∑ e ∈ A, (𝒟 e).toReal) :
    ∑ e ∈ A, Real.negMulLog (𝒟 e).toReal =
      (∑ e ∈ A, (𝒟 e).toReal) *
        (Real.log 2 * InformationTheory.pmfEntropyBase 2 (conditionPMF 𝒟 A hA)) +
      Real.negMulLog (∑ e ∈ A, (𝒟 e).toReal) := by
  set P : ℝ := ∑ e ∈ A, (𝒟 e).toReal
  set q : PMF (Finset V) := conditionPMF 𝒟 A hA
  have hlog2 : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hterm : ∀ e ∈ A, Real.negMulLog (𝒟 e).toReal =
      P * Real.negMulLog (q e).toReal + (q e).toReal * Real.negMulLog P := fun e he ↦ by
    have hmul : (𝒟 e).toReal = P * (q e).toReal := by
      rw [conditionPMF_toReal_of_mem 𝒟 A hA he]
      exact (mul_div_cancel₀ _ hA.ne').symm
    rw [hmul, Real.negMulLog_mul]
    ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hsum_q : ∑ e ∈ A, (q e).toReal = 1 := by
    rw [← q.sum_toReal_eq_one]
    exact Finset.sum_subset (Finset.subset_univ A) fun e _ he ↦
      conditionPMF_toReal_of_notMem 𝒟 A hA he
  have hsum_ent : ∑ e ∈ A, Real.negMulLog (q e).toReal =
      Real.log 2 * InformationTheory.pmfEntropyBase 2 q := by
    rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2]
    exact Finset.sum_subset (Finset.subset_univ A) fun e _ he ↦ by
      simp [q, conditionPMF_toReal_of_notMem 𝒟 A hA he]
  rw [hsum_q, one_mul, hsum_ent]

/-! ### Zero-error adaptive entropy lower bounds -/

/-- **Zero-error deterministic adaptive lower bound**: any deterministic adaptive group testing
decision tree achieving zero error probability on prior `𝒟` requires expected query cost at least
$H_2(\mathcal{D})$. -/
theorem pmfEntropyBase_le_hypergraphExpectedCost_of_error_zero (𝒟 : PMF (Finset V))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V))
    (h0 : hypergraphErrorProb 𝒟 T = 0) :
    InformationTheory.pmfEntropyBase 2 𝒟 ≤ hypergraphExpectedCost 𝒟 T := by
  classical
  have heval : ∀ e : Finset V, 𝒟 e ≠ 0 → hypergraphEval T e = e :=
    (hypergraphErrorProb_eq_zero_iff 𝒟 T).mp h0
  let f : 𝒟.support → (Finset V → Bool) := fun e ↦ groupOracle (edgeIndicator e.val)
  have hinj : Function.Injective fun e : 𝒟.support ↦ T.eval (f e) := by
    intro e₁ e₂ heq
    dsimp only at heq
    apply Subtype.ext
    have h1 : T.eval (f e₁) = e₁.val := by
      rw [show f e₁ = groupOracle (edgeIndicator e₁.val) from rfl, ← hypergraphEval_def]
      exact heval e₁.val ((𝒟.mem_support_iff e₁.val).mp e₁.property)
    have h2 : T.eval (f e₂) = e₂.val := by
      rw [show f e₂ = groupOracle (edgeIndicator e₂.val) from rfl, ← hypergraphEval_def]
      exact heval e₂.val ((𝒟.mem_support_iff e₂.val).mp e₂.property)
    rw [← h1, ← h2, heq]
  have hpf : InformationTheory.IsPrefixFreeCode (fun e : 𝒟.support ↦ T.trace (f e)) :=
    QueryComplexity.DTree.trace_isPrefixFreeCode_of_eval_injective T f hinj
  have hbound :=
    hpf.pmfEntropyBase_le_expectedCodeLength (by simp : 2 ≤ Fintype.card Bool) 𝒟.restrictSupport
  rw [Fintype.card_bool, InformationTheory.pmfEntropyBase_restrictSupport] at hbound
  refine hbound.trans_eq ?_
  rw [InformationTheory.expectedCodeLength_def, hypergraphExpectedCost_def]
  let s : Finset (Finset V) := 𝒟.support.toFinset
  have hs : ∀ e : Finset V, e ∉ s → (𝒟 e).toReal * (hypergraphCost T e : ℝ) = 0 := fun e he ↦ by
    have h𝒟0 : 𝒟 e = 0 := by simpa [s] using he
    simp [h𝒟0]
  rw [← Finset.sum_subset (Finset.subset_univ s) fun e _ he ↦ hs e he, ← Finset.sum_coe_sort s]
  let eqv : ↥𝒟.support ≃ ↥s :=
    { toFun := fun e ↦ ⟨e.val, Set.mem_toFinset.mpr e.property⟩
      invFun := fun e ↦ ⟨e.val, Set.mem_toFinset.mp e.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eqv.sum_comp]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  simp only [PMF.restrictSupport_apply, QueryComplexity.DTree.trace_length, f, hypergraphCost_def]
  rfl

/-- **Zero-error randomized adaptive lower bound**: any randomized adaptive group testing algorithm
achieving zero error probability on prior `𝒟` requires expected query cost at least
$H_2(\mathcal{D})$. -/
theorem pmfEntropyBase_le_randomized_expectedCost_of_error_zero {R : Type*} [Fintype R]
    (𝒟 : PMF (Finset V)) (A : RandomizedGroupTest V R) (h0 : A.errorProb 𝒟 = 0) :
    InformationTheory.pmfEntropyBase 2 𝒟 ≤ A.expectedCost 𝒟 := by
  rw [RandomizedGroupTest.errorProb_def] at h0
  have hterm0 : ∀ r ∈ (Finset.univ : Finset R),
      (A.dist r).toReal * hypergraphErrorProb 𝒟 (A.tree r) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun r _ ↦
      mul_nonneg ENNReal.toReal_nonneg (hypergraphErrorProb_nonneg 𝒟 (A.tree r))).mp h0
  rw [RandomizedGroupTest.expectedCost_def]
  calc
    InformationTheory.pmfEntropyBase 2 𝒟
        = ∑ r : R, (A.dist r).toReal * InformationTheory.pmfEntropyBase 2 𝒟 := by
      rw [← Finset.sum_mul, A.dist.sum_toReal_eq_one, one_mul]
    _ ≤ ∑ r : R, (A.dist r).toReal * hypergraphExpectedCost 𝒟 (A.tree r) := by
      refine Finset.sum_le_sum fun r _ ↦ ?_
      by_cases hr : (A.dist r).toReal = 0
      · simp [hr]
      · have herr0 : hypergraphErrorProb 𝒟 (A.tree r) = 0 :=
          (mul_eq_zero.mp (hterm0 r (Finset.mem_univ r))).resolve_left hr
        exact mul_le_mul_of_nonneg_left
          (pmfEntropyBase_le_hypergraphExpectedCost_of_error_zero 𝒟 (A.tree r) herr0)
          ENNReal.toReal_nonneg

/-! ### Variable-length Fano lower bounds -/

private lemma fano_core_bound (𝒟 : PMF (Finset V)) (E : Finset (Finset V))
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V)))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    InformationTheory.pmfEntropyBase 2 𝒟 -
      Real.binEntropy (hypergraphErrorProb 𝒟 T) / Real.log 2 -
      hypergraphErrorProb 𝒟 T *
        (Real.log ((E.filter (fun e ↦ hypergraphEval T e ≠ e)).card : ℝ) / Real.log 2) ≤
      hypergraphExpectedCost 𝒟 T := by
  set E_ok : Finset (Finset V) := E.filter (fun e ↦ hypergraphEval T e = e)
  set E_err : Finset (Finset V) := E.filter (fun e ↦ hypergraphEval T e ≠ e)
  set Pe : ℝ := hypergraphErrorProb 𝒟 T
  set Ps : ℝ := hypergraphSuccessProb 𝒟 T
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hzero_out : ∀ e : Finset V, e ∉ E → (𝒟 e).toReal = 0 := fun e he ↦ by
    have hnot : e ∉ 𝒟.support := fun h ↦ he (Finset.mem_coe.mp (hsupp h))
    have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using hnot
    simp [h0]
  have hPs_sum : ∑ e ∈ E_ok, (𝒟 e).toReal = Ps := by
    rw [show Ps = hypergraphSuccessProb 𝒟 T from rfl, hypergraphSuccessProb_def,
      ← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by simp [hzero_out e he]]
    rw [← Finset.sum_filter]
  have hPe_sum : ∑ e ∈ E_err, (𝒟 e).toReal = Pe := by
    rw [show Pe = hypergraphErrorProb 𝒟 T from rfl, hypergraphErrorProb_def,
      ← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by simp [hzero_out e he]]
    have hite : ∀ e ∈ E, (if hypergraphEval T e = e then (0 : ℝ) else (𝒟 e).toReal) =
        if hypergraphEval T e ≠ e then (𝒟 e).toReal else 0 := fun e _ ↦ by
      by_cases h : hypergraphEval T e = e <;> simp [h]
    rw [Finset.sum_congr rfl hite, ← Finset.sum_filter]
  have hPs_eq : Ps = 1 - Pe := by
    linarith [hypergraphSuccessProb_add_errorProb 𝒟 T]
  have hsplit_ent : Real.log 2 * InformationTheory.pmfEntropyBase 2 𝒟 =
      (∑ e ∈ E_ok, Real.negMulLog (𝒟 e).toReal) +
      (∑ e ∈ E_err, Real.negMulLog (𝒟 e).toReal) := by
    rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat, mul_div_cancel₀ _ hlog2_pos.ne',
      ← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by simp [hzero_out e he]]
    have hpart := (Finset.sum_filter_add_sum_filter_not E (fun e ↦ hypergraphEval T e = e)
      (fun e ↦ Real.negMulLog (𝒟 e).toReal)).symm
    exact hpart
  have hok_bound : ∑ e ∈ E_ok, Real.negMulLog (𝒟 e).toReal ≤
      Real.negMulLog Ps + Real.log 2 * hypergraphExpectedCost 𝒟 T := by
    by_cases hPs0 : Ps = 0
    · have hall0 : ∀ e ∈ E_ok, (𝒟 e).toReal = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg).mp
          (hPs_sum.trans hPs0)
      have hlhs0 : ∑ e ∈ E_ok, Real.negMulLog (𝒟 e).toReal = 0 :=
        Finset.sum_eq_zero fun e he ↦ by simp [hall0 e he]
      rw [hlhs0, hPs0, Real.negMulLog_zero, zero_add]
      exact mul_nonneg hlog2_pos.le (hypergraphExpectedCost_nonneg 𝒟 T)
    · have hPs_pos : 0 < ∑ e ∈ E_ok, (𝒟 e).toReal := by
        rw [hPs_sum]
        exact lt_of_le_of_ne (hypergraphSuccessProb_nonneg 𝒟 T) (Ne.symm hPs0)
      set q : PMF (Finset V) := conditionPMF 𝒟 E_ok hPs_pos
      have hq_err0 : hypergraphErrorProb q T = 0 := by
        rw [hypergraphErrorProb_eq_zero_iff]
        intro e he
        have he_mem : e ∈ E_ok :=
          Finset.mem_coe.mp
            (conditionPMF_support_subset 𝒟 E_ok hPs_pos ((q.mem_support_iff e).mpr he))
        exact (Finset.mem_filter.mp he_mem).2
      have hq_lb := pmfEntropyBase_le_hypergraphExpectedCost_of_error_zero q T hq_err0
      have hq_cost : Ps * hypergraphExpectedCost q T ≤ hypergraphExpectedCost 𝒟 T := by
        rw [hypergraphExpectedCost_def, hypergraphExpectedCost_def,
          ← Finset.sum_subset (Finset.subset_univ E_ok) fun e _ he ↦ by
            simp [q, conditionPMF_toReal_of_notMem 𝒟 E_ok hPs_pos he],
          Finset.mul_sum]
        have hcongr : ∑ e ∈ E_ok, Ps * ((q e).toReal * (hypergraphCost T e : ℝ)) =
            ∑ e ∈ E_ok, (𝒟 e).toReal * (hypergraphCost T e : ℝ) := by
          refine Finset.sum_congr rfl fun e he ↦ ?_
          rw [show q = conditionPMF 𝒟 E_ok hPs_pos from rfl,
            conditionPMF_toReal_of_mem 𝒟 E_ok hPs_pos he, hPs_sum]
          have hPs_ne : Ps ≠ 0 := hPs0
          field_simp [hPs_ne]
        rw [hcongr]
        exact Finset.sum_le_univ_sum_of_nonneg fun e ↦
          mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
      have hcond := sum_negMulLog_conditionPMF 𝒟 E_ok hPs_pos
      rw [hPs_sum] at hcond
      rw [hcond]
      have hPs_nn : 0 ≤ Ps := hypergraphSuccessProb_nonneg 𝒟 T
      have h1 : Ps * (Real.log 2 * InformationTheory.pmfEntropyBase 2 q) ≤
          Real.log 2 * (Ps * hypergraphExpectedCost q T) := by
        have := mul_le_mul_of_nonneg_left hq_lb (mul_nonneg hPs_nn hlog2_pos.le)
        linarith
      have h2 : Real.log 2 * (Ps * hypergraphExpectedCost q T) ≤
          Real.log 2 * hypergraphExpectedCost 𝒟 T :=
        mul_le_mul_of_nonneg_left hq_cost hlog2_pos.le
      linarith
  have herr_bound : ∑ e ∈ E_err, Real.negMulLog (𝒟 e).toReal ≤
      Real.negMulLog Pe + Pe * Real.log (E_err.card : ℝ) := by
    have h := sum_negMulLog_le_of_finset E_err (fun e ↦ (𝒟 e).toReal)
      (fun _ _ ↦ ENNReal.toReal_nonneg)
    rwa [hPe_sum] at h
  have hcomb : Real.log 2 * InformationTheory.pmfEntropyBase 2 𝒟 ≤
      Real.binEntropy Pe + Pe * Real.log (E_err.card : ℝ) +
        Real.log 2 * hypergraphExpectedCost 𝒟 T := by
    rw [hsplit_ent, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, ← hPs_eq]
    linarith
  have hdiv : (Real.log 2 * InformationTheory.pmfEntropyBase 2 𝒟 - Real.binEntropy Pe -
      Pe * Real.log (E_err.card : ℝ)) / Real.log 2 ≤ hypergraphExpectedCost 𝒟 T := by
    rw [div_le_iff₀ hlog2_pos]
    linarith
  have hlhs : InformationTheory.pmfEntropyBase 2 𝒟 - Real.binEntropy Pe / Real.log 2 -
      Pe * (Real.log (E_err.card : ℝ) / Real.log 2) =
      (Real.log 2 * InformationTheory.pmfEntropyBase 2 𝒟 - Real.binEntropy Pe -
        Pe * Real.log (E_err.card : ℝ)) / Real.log 2 := by
    field_simp [hlog2_pos.ne']
  rw [hlhs]
  exact hdiv

/-- **Variable-length Fano lower bound (deterministic adaptive)**: for any prior `𝒟` supported on
a nonempty hyperedge family `E` and any adaptive decision tree `T`,
$H_2(\mathcal{D}) - h_2(P_e) - P_e \log_2 |E| \le \mathbb{E}[L]$. -/
theorem fano_hypergraphExpectedCost_lower_bound (𝒟 : PMF (Finset V))
    (E : Finset (Finset V)) (hE : E.Nonempty)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V)))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    InformationTheory.pmfEntropyBase 2 𝒟 -
      Real.binEntropy (hypergraphErrorProb 𝒟 T) / Real.log 2 -
      hypergraphErrorProb 𝒟 T * (Real.log (E.card : ℝ) / Real.log 2) ≤
    hypergraphExpectedCost 𝒟 T := by
  set E_err : Finset (Finset V) := E.filter (fun e ↦ hypergraphEval T e ≠ e)
  have hcore := fano_core_bound 𝒟 E hsupp T
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog_le : Real.log (E_err.card : ℝ) ≤ Real.log (E.card : ℝ) := by
    by_cases herr_empty : E_err.card = 0
    · rw [herr_empty, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by exact_mod_cast hE.card_pos)
    · have herr_pos : (0 : ℝ) < (E_err.card : ℝ) := by
        exact_mod_cast Nat.pos_of_ne_zero herr_empty
      have hcard_le : (E_err.card : ℝ) ≤ (E.card : ℝ) := by
        exact_mod_cast Finset.card_filter_le E _
      exact Real.log_le_log herr_pos hcard_le
  have hmono : hypergraphErrorProb 𝒟 T * (Real.log (E_err.card : ℝ) / Real.log 2) ≤
      hypergraphErrorProb 𝒟 T * (Real.log (E.card : ℝ) / Real.log 2) :=
    mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hlog_le hlog2_pos.le)
      (hypergraphErrorProb_nonneg 𝒟 T)
  linarith

/-- **Sharp `|E| - 1` variable-length Fano lower bound**: when $|E| \ge 2$ and every leaf output
of `T` on `E` belongs to `E`, the support-size factor sharpens from $\log_2 |E|$ to
$\log_2(|E| - 1)$. -/
theorem fano_hypergraphExpectedCost_lower_bound_sub_one (𝒟 : PMF (Finset V))
    (E : Finset (Finset V)) (hE : 2 ≤ E.card)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V)))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V))
    (hEval : ∀ e ∈ E, hypergraphEval T e ∈ E) :
    InformationTheory.pmfEntropyBase 2 𝒟 -
      Real.binEntropy (hypergraphErrorProb 𝒟 T) / Real.log 2 -
      hypergraphErrorProb 𝒟 T * (Real.log ((E.card : ℝ) - 1) / Real.log 2) ≤
    hypergraphExpectedCost 𝒟 T := by
  set E_ok : Finset (Finset V) := E.filter (fun e ↦ hypergraphEval T e = e)
  set E_err : Finset (Finset V) := E.filter (fun e ↦ hypergraphEval T e ≠ e)
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  by_cases hok : E_ok.Nonempty
  · have hcore := fano_core_bound 𝒟 E hsupp T
    have hdisj : Disjoint E_ok E_err := by
      rw [Finset.disjoint_left]
      intro e h1 h2
      exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hunion : E_ok ∪ E_err = E := by
      ext e
      simp only [E_ok, E_err, Finset.mem_union, Finset.mem_filter]
      by_cases h : hypergraphEval T e = e <;> simp [h]
    have hsum_card : E_ok.card + E_err.card = E.card := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hok_pos : 1 ≤ E_ok.card := hok.card_pos
    have herr_le : (E_err.card : ℝ) ≤ (E.card : ℝ) - 1 := by
      have : E_err.card + 1 ≤ E.card := by omega
      have hcast : (E_err.card : ℝ) + 1 ≤ (E.card : ℝ) := by exact_mod_cast this
      linarith
    have hmono : hypergraphErrorProb 𝒟 T * (Real.log (E_err.card : ℝ) / Real.log 2) ≤
        hypergraphErrorProb 𝒟 T * (Real.log ((E.card : ℝ) - 1) / Real.log 2) := by
      by_cases herr_empty : E_err.card = 0
      · have hE_err_eq : E_err = ∅ := Finset.card_eq_zero.mp herr_empty
        have hPe0 : hypergraphErrorProb 𝒟 T = 0 := by
          rw [hypergraphErrorProb_def]
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          by_cases he : e ∈ E
          · by_cases heval : hypergraphEval T e = e
            · simp [heval]
            · exfalso
              have hmem : e ∈ E_err := Finset.mem_filter.mpr ⟨he, heval⟩
              rw [hE_err_eq] at hmem
              exact Finset.notMem_empty e hmem
          · have hnot : e ∉ 𝒟.support := fun h ↦ he (Finset.mem_coe.mp (hsupp h))
            have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using hnot
            simp [h0]
        simp [hPe0]
      · have herr_pos : (0 : ℝ) < (E_err.card : ℝ) := by
          exact_mod_cast Nat.pos_of_ne_zero herr_empty
        have hlog_le : Real.log (E_err.card : ℝ) ≤ Real.log ((E.card : ℝ) - 1) :=
          Real.log_le_log herr_pos herr_le
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hlog_le hlog2_pos.le)
          (hypergraphErrorProb_nonneg 𝒟 T)
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hok
    have hPs0 : hypergraphSuccessProb 𝒟 T = 0 := by
      rw [hypergraphSuccessProb_def]
      refine Finset.sum_eq_zero fun e _ ↦ ?_
      by_cases he : e ∈ E
      · by_cases heval : hypergraphEval T e = e
        · exfalso
          have hmem : e ∈ E_ok := Finset.mem_filter.mpr ⟨he, heval⟩
          rw [hok] at hmem
          exact Finset.notMem_empty e hmem
        · simp [heval]
      · have hnot : e ∉ 𝒟.support := fun h ↦ he (Finset.mem_coe.mp (hsupp h))
        have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using hnot
        simp [h0]
    have hPe1 : hypergraphErrorProb 𝒟 T = 1 := by
      linarith [hypergraphSuccessProb_add_errorProb 𝒟 T]
    have hcost_ge_one : 1 ≤ hypergraphExpectedCost 𝒟 T := by
      cases hT : T with
      | leaf S =>
          exfalso
          have hE_ne : E.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨e₀, he₀⟩ := hE_ne
          have hS_mem : S ∈ E := by
            have := hEval e₀ he₀
            simpa [hT] using this
          have hS_ok : S ∈ E_ok := Finset.mem_filter.mpr ⟨hS_mem, by simp [hT]⟩
          rw [hok] at hS_ok
          exact Finset.notMem_empty S hS_ok
      | node Q k =>
          rw [hypergraphExpectedCost_def, ← 𝒟.sum_toReal_eq_one]
          refine Finset.sum_le_sum fun e _ ↦ ?_
          have hc : (1 : ℝ) ≤ (hypergraphCost (.node Q k) e : ℝ) := by
            rw [hypergraphCost_node]
            exact_mod_cast Nat.le_add_right 1 _
          calc
            (𝒟 e).toReal = (𝒟 e).toReal * 1 := (mul_one _).symm
            _ ≤ (𝒟 e).toReal * (hypergraphCost (.node Q k) e : ℝ) :=
              mul_le_mul_of_nonneg_left hc ENNReal.toReal_nonneg
    have hent_le : InformationTheory.pmfEntropyBase 2 𝒟 ≤ Real.log (E.card : ℝ) / Real.log 2 := by
      rw [InformationTheory.pmfEntropyBase_def]
      refine div_le_div_of_nonneg_right ?_ hlog2_pos.le
      have hzero_out : ∀ e : Finset V, e ∉ E → Real.negMulLog (𝒟 e).toReal = 0 := fun e he ↦ by
        have hnot : e ∉ 𝒟.support := fun h ↦ he (Finset.mem_coe.mp (hsupp h))
        have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using hnot
        simp [h0]
      rw [← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ hzero_out e he]
      have hsumE : ∑ e ∈ E, (𝒟 e).toReal = 1 := by
        rw [← 𝒟.sum_toReal_eq_one]
        exact Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ by
          have hnot : e ∉ 𝒟.support := fun h ↦ he (Finset.mem_coe.mp (hsupp h))
          have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using hnot
          simp [h0]
      have hle := sum_negMulLog_le_of_finset E (fun e ↦ (𝒟 e).toReal)
        (fun _ _ ↦ ENNReal.toReal_nonneg)
      rw [hsumE, Real.negMulLog_one, zero_add, one_mul] at hle
      exact hle
    have hE_cast : (2 : ℝ) ≤ (E.card : ℝ) := by exact_mod_cast hE
    have hE_sub_pos : (0 : ℝ) < (E.card : ℝ) - 1 := by linarith
    have hE_pos : (0 : ℝ) < (E.card : ℝ) := by linarith
    have hratio_le : (E.card : ℝ) / ((E.card : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hE_sub_pos]
      linarith
    have hlog_diff : Real.log (E.card : ℝ) - Real.log ((E.card : ℝ) - 1) ≤ Real.log 2 := by
      rw [← Real.log_div hE_pos.ne' hE_sub_pos.ne']
      exact Real.log_le_log (div_pos hE_pos hE_sub_pos) hratio_le
    have hdiff_le_one : Real.log (E.card : ℝ) / Real.log 2 -
        Real.log ((E.card : ℝ) - 1) / Real.log 2 ≤ 1 := by
      rw [← sub_div, div_le_one hlog2_pos]
      exact hlog_diff
    rw [hPe1, Real.binEntropy_one, zero_div, sub_zero, one_mul]
    linarith

/-- **Variable-length Fano lower bound (randomized adaptive)**: averaging the deterministic Fano
bound over random coins `R` and applying Jensen's inequality to the concave binary entropy
`Real.binEntropy` yields $H_2(\mathcal{D}) - h_2(P_e) - P_e \log_2 |E| \le \mathbb{E}[L]$. -/
theorem fano_randomized_expectedCost_lower_bound {R : Type*} [Fintype R]
    (𝒟 : PMF (Finset V)) (E : Finset (Finset V)) (hE : E.Nonempty)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V)))
    (A : RandomizedGroupTest V R) :
    InformationTheory.pmfEntropyBase 2 𝒟 -
      Real.binEntropy (A.errorProb 𝒟) / Real.log 2 -
      A.errorProb 𝒟 * (Real.log (E.card : ℝ) / Real.log 2) ≤
    A.expectedCost 𝒟 := by
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have havg :
      ∑ r : R, (A.dist r).toReal *
        (InformationTheory.pmfEntropyBase 2 𝒟 -
          Real.binEntropy (hypergraphErrorProb 𝒟 (A.tree r)) / Real.log 2 -
          hypergraphErrorProb 𝒟 (A.tree r) * (Real.log (E.card : ℝ) / Real.log 2)) ≤
      A.expectedCost 𝒟 := by
    rw [RandomizedGroupTest.expectedCost_def]
    refine Finset.sum_le_sum fun r _ ↦
      mul_le_mul_of_nonneg_left
        (fano_hypergraphExpectedCost_lower_bound 𝒟 E hE hsupp (A.tree r))
        ENNReal.toReal_nonneg
  have hjensen :
      ∑ r : R, (A.dist r).toReal * Real.binEntropy (hypergraphErrorProb 𝒟 (A.tree r)) ≤
        Real.binEntropy (A.errorProb 𝒟) := by
    have h := ConcaveOn.le_map_sum Real.strictConcave_binEntropy.concaveOn
      (t := Finset.univ)
      (w := fun r : R ↦ (A.dist r).toReal)
      (p := fun r : R ↦ hypergraphErrorProb 𝒟 (A.tree r))
      (fun r _ ↦ ENNReal.toReal_nonneg)
      A.dist.sum_toReal_eq_one
      (fun r _ ↦ ⟨hypergraphErrorProb_nonneg 𝒟 (A.tree r),
        hypergraphErrorProb_le_one 𝒟 (A.tree r)⟩)
    simpa only [smul_eq_mul, RandomizedGroupTest.errorProb_def] using h
  have havg_eq :
      ∑ r : R, (A.dist r).toReal *
        (InformationTheory.pmfEntropyBase 2 𝒟 -
          Real.binEntropy (hypergraphErrorProb 𝒟 (A.tree r)) / Real.log 2 -
          hypergraphErrorProb 𝒟 (A.tree r) * (Real.log (E.card : ℝ) / Real.log 2)) =
      InformationTheory.pmfEntropyBase 2 𝒟 -
        (∑ r : R, (A.dist r).toReal * Real.binEntropy (hypergraphErrorProb 𝒟 (A.tree r))) /
          Real.log 2 -
        A.errorProb 𝒟 * (Real.log (E.card : ℝ) / Real.log 2) := by
    have hterm : ∀ r : R,
        (A.dist r).toReal *
          (InformationTheory.pmfEntropyBase 2 𝒟 -
            Real.binEntropy (hypergraphErrorProb 𝒟 (A.tree r)) / Real.log 2 -
            hypergraphErrorProb 𝒟 (A.tree r) * (Real.log (E.card : ℝ) / Real.log 2)) =
        (A.dist r).toReal * InformationTheory.pmfEntropyBase 2 𝒟 -
          ((A.dist r).toReal * Real.binEntropy (hypergraphErrorProb 𝒟 (A.tree r))) / Real.log 2 -
          ((A.dist r).toReal * hypergraphErrorProb 𝒟 (A.tree r)) *
            (Real.log (E.card : ℝ) / Real.log 2) := fun r ↦ by ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_div,
      A.dist.sum_toReal_eq_one, one_mul, ← RandomizedGroupTest.errorProb_def]
  have hjensen_div :
      (∑ r : R, (A.dist r).toReal * Real.binEntropy (hypergraphErrorProb 𝒟 (A.tree r))) /
          Real.log 2 ≤
        Real.binEntropy (A.errorProb 𝒟) / Real.log 2 :=
    div_le_div_of_nonneg_right hjensen hlog2_pos.le
  linarith

/-- **Non-adaptive Fano lower bound**: any non-adaptive $L$-test scheme `N` on prior `𝒟` supported
on `E` satisfies $H_2(\mathcal{D}) - h_2(P_e) - P_e \log_2 |E| \le L$. -/
theorem fano_nonAdaptive_lower_bound {L : ℕ} (𝒟 : PMF (Finset V))
    (E : Finset (Finset V)) (hE : E.Nonempty)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V)))
    (N : NonAdaptiveGroupTest V L) :
    InformationTheory.pmfEntropyBase 2 𝒟 -
      Real.binEntropy (N.errorProb 𝒟) / Real.log 2 -
      N.errorProb 𝒟 * (Real.log (E.card : ℝ) / Real.log 2) ≤
    (L : ℝ) := by
  have herr : N.errorProb 𝒟 = hypergraphErrorProb 𝒟 N.toDTree := by
    simp [NonAdaptiveGroupTest.errorProb_def, hypergraphErrorProb_def]
  rw [herr, ← N.hypergraphExpectedCost_toDTree 𝒟]
  exact fano_hypergraphExpectedCost_lower_bound 𝒟 E hE hsupp N.toDTree

/-- **Uniform-prior sharp Fano lower bound**: when `𝒟` is uniform on `E`, $H_2(\mathcal{D}) =
\log_2 |E|$ and the variable-length Fano bound specializes to
$(1 - P_e) H_2(\mathcal{D}) - h_2(P_e) \le \mathbb{E}[L]$. -/
theorem uniform_fano_hypergraphExpectedCost_lower_bound (𝒟 : PMF (Finset V))
    (E : Finset (Finset V)) (hE : E.Nonempty)
    (hsupp : 𝒟.support ⊆ (E : Set (Finset V)))
    (hunif : ∀ e ∈ E, (𝒟 e).toReal = 1 / (E.card : ℝ))
    (T : QueryComplexity.DTree (Finset V) Bool (Finset V)) :
    (1 - hypergraphErrorProb 𝒟 T) * InformationTheory.pmfEntropyBase 2 𝒟 -
      Real.binEntropy (hypergraphErrorProb 𝒟 T) / Real.log 2 ≤
    hypergraphExpectedCost 𝒟 T := by
  have hcard_pos : (0 : ℝ) < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  have hent : InformationTheory.pmfEntropyBase 2 𝒟 = Real.log (E.card : ℝ) / Real.log 2 := by
    rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat]
    congr 1
    have hzero_out : ∀ e : Finset V, e ∉ E → Real.negMulLog (𝒟 e).toReal = 0 := fun e he ↦ by
      have hnot : e ∉ 𝒟.support := fun h ↦ he (Finset.mem_coe.mp (hsupp h))
      have h0 : 𝒟 e = 0 := by simpa [PMF.mem_support_iff] using hnot
      simp [h0]
    rw [← Finset.sum_subset (Finset.subset_univ E) fun e _ he ↦ hzero_out e he]
    have hcongr : ∑ e ∈ E, Real.negMulLog (𝒟 e).toReal =
        ∑ _e ∈ E, Real.negMulLog (1 / (E.card : ℝ)) :=
      Finset.sum_congr rfl fun e he ↦ by rw [hunif e he]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, Real.negMulLog_def]
    dsimp only
    rw [one_div, Real.log_inv]
    field_simp [hcard_pos.ne']
  have hfano := fano_hypergraphExpectedCost_lower_bound 𝒟 E hE hsupp T
  rw [← hent] at hfano
  linarith

end EntropyBounds

/-! ### Sharpness and counterexamples to the naive linear bound -/

section Sharpness

/-- **Two-edge counterexample to the naive `(1 - P_e) H_2(𝒟) ≤ E[L]` bound**: on a single vertex
with independent infection probability $1/2$, the zero-query leaf tree `T = .leaf ∅` has
$P_e = 1/2$, $H_2(\mathcal{D}) = 1$, and $\mathbb{E}[L] = 0 < (1 - P_e) H_2(\mathcal{D}) = 1/2$. -/
theorem exists_counterexample_naive_entropy_lower_bound :
    ∃ (p : Fin 1 → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1)
      (T : QueryComplexity.DTree (Finset (Fin 1)) Bool (Finset (Fin 1))),
      hypergraphErrorProb (indepInfectionPMF p hp) T = 1 / 2 ∧
      InformationTheory.pmfEntropyBase 2 (indepInfectionPMF p hp) = 1 ∧
      hypergraphExpectedCost (indepInfectionPMF p hp) T = 0 ∧
      hypergraphExpectedCost (indepInfectionPMF p hp) T <
        (1 - hypergraphErrorProb (indepInfectionPMF p hp) T) *
          InformationTheory.pmfEntropyBase 2 (indepInfectionPMF p hp) := by
  let p : Fin 1 → ℝ := fun _ ↦ 1 / 2
  have hp : ∀ v : Fin 1, 0 ≤ p v ∧ p v ≤ 1 := fun _ ↦ by norm_num [p]
  let T : QueryComplexity.DTree (Finset (Fin 1)) Bool (Finset (Fin 1)) := .leaf ∅
  have hlog2_ne : (Real.log 2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hPe : hypergraphErrorProb (indepInfectionPMF p hp) T = 1 / 2 := by
    have hPs : hypergraphSuccessProb (indepInfectionPMF p hp) T = 1 / 2 := by
      rw [hypergraphSuccessProb_def]
      have hite : ∀ e : Finset (Fin 1),
          (if hypergraphEval T e = e then (indepInfectionPMF p hp e).toReal else 0) =
          if e = ∅ then (indepInfectionPMF p hp e).toReal else 0 := fun e ↦ by
        simp [T, eq_comm]
      simp_rw [hite]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, indepInfectionPMF_toReal]
      simp [p]
      norm_num
    linarith [hypergraphSuccessProb_add_errorProb (indepInfectionPMF p hp) T]
  have hEnt : InformationTheory.pmfEntropyBase 2 (indepInfectionPMF p hp) = 1 := by
    rw [pmfEntropyBase_indepInfectionPMF p hp]
    simp only [Fin.sum_univ_one, p, one_div, Real.binEntropy_two_inv, div_self hlog2_ne]
  have hCost : hypergraphExpectedCost (indepInfectionPMF p hp) T = 0 :=
    hypergraphExpectedCost_leaf (indepInfectionPMF p hp) ∅
  refine ⟨p, hp, T, hPe, hEnt, hCost, ?_⟩
  rw [hPe, hEnt, hCost]
  norm_num

/-- **Unbounded-gap counterexample to the naive linear bound**: for any error budget
$\varepsilon \in (0, 1)$ and any threshold $M \in \mathbb{R}$, there exist $n \in \mathbb{N}$, a
prior $\mathcal{D}$ on $2^{\mathrm{Fin}\,n}$, and a zero-query tree `T` with $P_e \le \varepsilon$,
$\mathbb{E}[L] = 0$, and $M < (1 - \varepsilon) H_2(\mathcal{D})$. -/
theorem exists_unbounded_gap_naive_entropy_lower_bound {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (M : ℝ) :
    ∃ (n : ℕ) (𝒟 : PMF (Finset (Fin n)))
      (T : QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n))),
      hypergraphErrorProb 𝒟 T ≤ ε ∧
      hypergraphExpectedCost 𝒟 T = 0 ∧
      M < (1 - ε) * InformationTheory.pmfEntropyBase 2 𝒟 := by
  have h1mε : 0 < 1 - ε := by linarith
  have hprod_pos : 0 < (1 - ε) * ε := mul_pos h1mε hε0
  let n : ℕ := max 2 (Nat.ceil (M / ((1 - ε) * ε)) + 2)
  have hn2 : 2 ≤ n := le_max_left _ _
  have hn_ceil : Nat.ceil (M / ((1 - ε) * ε)) + 2 ≤ n := le_max_right _ _
  let S : Finset (Finset (Fin n)) := Finset.univ.erase ∅
  have hS_card_nat : S.card = 2 ^ n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin]
  have h2n_ge : 2 ^ (n - 1) + 1 ≤ 2 ^ n := by
    have h1 : 1 ≤ n := by omega
    have hsplit : 2 ^ n = 2 ^ (n - 1) + 2 ^ (n - 1) := by
      have : n = (n - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hpow : 1 ≤ 2 ^ (n - 1) := Nat.one_le_pow (n - 1) 2 (by omega)
    omega
  have hS_card_ge : 2 ^ (n - 1) ≤ S.card := by omega
  have hS_card_pos_nat : 0 < S.card :=
    lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) hS_card_ge
  have hS_card_pos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast hS_card_pos_nat
  let w : Finset (Fin n) → ℝ := fun e ↦ if e = ∅ then 1 - ε else ε / (S.card : ℝ)
  have hw_nn : ∀ e : Finset (Fin n), 0 ≤ w e := fun e ↦ by
    dsimp only [w]
    split_ifs
    · exact h1mε.le
    · exact div_nonneg hε0.le hS_card_pos.le
  have hw_sum : ∑ e : Finset (Fin n), w e = 1 := by
    rw [← Finset.add_sum_erase Finset.univ w (Finset.mem_univ ∅)]
    have hhead : w ∅ = 1 - ε := by simp [w]
    have htail : ∑ e ∈ S, w e = ε := by
      have hcongr : ∑ e ∈ S, w e = ∑ _e ∈ S, (ε / (S.card : ℝ)) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hne : e ≠ ∅ := (Finset.mem_erase.mp he).1
          simp [w, hne]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hS_card_pos.ne']
    rw [hhead, htail]
    ring
  let 𝒟 : PMF (Finset (Fin n)) := PMF.ofFintype (fun e ↦ ENNReal.ofReal (w e)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun e _ ↦ hw_nn e, hw_sum, ENNReal.ofReal_one])
  have h𝒟 : ∀ e : Finset (Fin n), (𝒟 e).toReal = w e := fun e ↦ by
    simp [𝒟, ENNReal.toReal_ofReal (hw_nn e)]
  let T : QueryComplexity.DTree (Finset (Fin n)) Bool (Finset (Fin n)) := .leaf ∅
  have hPe : hypergraphErrorProb 𝒟 T = ε := by
    have hPs : hypergraphSuccessProb 𝒟 T = 1 - ε := by
      rw [hypergraphSuccessProb_def]
      have hite : ∀ e : Finset (Fin n),
          (if hypergraphEval T e = e then (𝒟 e).toReal else 0) =
          if e = ∅ then (𝒟 e).toReal else 0 := fun e ↦ by
        simp [T, eq_comm]
      simp_rw [hite]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, h𝒟]
      simp [w]
    linarith [hypergraphSuccessProb_add_errorProb 𝒟 T]
  have hCost : hypergraphExpectedCost 𝒟 T = 0 := hypergraphExpectedCost_leaf 𝒟 ∅
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hEnt_lb : ε * ((n - 1 : ℕ) : ℝ) ≤ InformationTheory.pmfEntropyBase 2 𝒟 := by
    rw [InformationTheory.pmfEntropyBase_def, Nat.cast_ofNat, le_div_iff₀ hlog2_pos]
    simp_rw [h𝒟]
    rw [← Finset.add_sum_erase Finset.univ (fun e ↦ Real.negMulLog (w e)) (Finset.mem_univ ∅)]
    have hhead_nn : 0 ≤ Real.negMulLog (w ∅) := by
      simp only [w, ↓reduceIte]
      exact Real.negMulLog_nonneg h1mε.le (by linarith)
    have htail_ge : ε * Real.log (S.card : ℝ) ≤ ∑ e ∈ S, Real.negMulLog (w e) := by
      have hcongr : ∑ e ∈ S, Real.negMulLog (w e) =
          ∑ _e ∈ S, Real.negMulLog (ε / (S.card : ℝ)) :=
        Finset.sum_congr rfl fun e he ↦ by
          have hne : e ≠ ∅ := (Finset.mem_erase.mp he).1
          simp [w, hne]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul, Real.negMulLog_def]
      dsimp only
      rw [Real.log_div hε0.ne' hS_card_pos.ne']
      have hlogε_np : Real.log ε ≤ 0 := Real.log_nonpos hε0.le hε1.le
      have hsimp : (S.card : ℝ) * (-(ε / (S.card : ℝ)) * (Real.log ε - Real.log (S.card : ℝ))) =
          ε * Real.log (S.card : ℝ) - ε * Real.log ε := by
        field_simp [hS_card_pos.ne']
        ring
      rw [hsimp]
      have : 0 ≤ -(ε * Real.log ε) :=
        neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hε0.le hlogε_np)
      linarith
    have hlog_card : ((n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (S.card : ℝ) := by
      have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
      have hle_cast : ((2 : ℝ) ^ (n - 1)) ≤ (S.card : ℝ) := by exact_mod_cast hS_card_ge
      calc
        ((n - 1 : ℕ) : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ (n - 1)) := by
          rw [Real.log_pow]
        _ ≤ Real.log (S.card : ℝ) := Real.log_le_log hpow_pos hle_cast
    have hmul_log : ε * ((n - 1 : ℕ) : ℝ) * Real.log 2 ≤ ε * Real.log (S.card : ℝ) := by
      calc
        ε * ((n - 1 : ℕ) : ℝ) * Real.log 2 = ε * (((n - 1 : ℕ) : ℝ) * Real.log 2) := by ring
        _ ≤ ε * Real.log (S.card : ℝ) := mul_le_mul_of_nonneg_left hlog_card hε0.le
    linarith
  have hM_lt : M < (1 - ε) * InformationTheory.pmfEntropyBase 2 𝒟 := by
    have hn_sub_gt : M / ((1 - ε) * ε) < ((n - 1 : ℕ) : ℝ) := by
      have h1 : (Nat.ceil (M / ((1 - ε) * ε)) : ℝ) + 1 ≤ ((n - 1 : ℕ) : ℝ) := by
        have : Nat.ceil (M / ((1 - ε) * ε)) + 1 ≤ n - 1 := by omega
        exact_mod_cast this
      have h2 : M / ((1 - ε) * ε) ≤ (Nat.ceil (M / ((1 - ε) * ε)) : ℝ) := Nat.le_ceil _
      linarith
    have hM_lt' : M < (1 - ε) * ε * ((n - 1 : ℕ) : ℝ) := by
      have := mul_lt_mul_of_pos_left hn_sub_gt hprod_pos
      rwa [mul_div_cancel₀ _ hprod_pos.ne'] at this
    have hbound : (1 - ε) * ε * ((n - 1 : ℕ) : ℝ) ≤
        (1 - ε) * InformationTheory.pmfEntropyBase 2 𝒟 := by
      calc
        (1 - ε) * ε * ((n - 1 : ℕ) : ℝ) = (1 - ε) * (ε * ((n - 1 : ℕ) : ℝ)) := by ring
        _ ≤ (1 - ε) * InformationTheory.pmfEntropyBase 2 𝒟 :=
          mul_le_mul_of_nonneg_left hEnt_lb h1mε.le
    linarith
  exact ⟨n, 𝒟, T, hPe.le, hCost, hM_lt⟩

end Sharpness

end ProbabilityTheory

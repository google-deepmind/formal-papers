module

public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.Probability.Independence.Integration
public import TauCeti.LinearAlgebra.Matrix.Trace.Pow

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Closed-Walk Trace-Power Expansions and Even-Walk Moment Comparison

Combinatorial closed-walk expansions for traces of powers of symmetric matrices, expectation
factorization under independent unordered-pair entries, and the Bandeira–van Handel even-walk
moment comparison theorem for structured random matrices with independent entries.

## Main declarations

* `Matrix.IsSymm.sym2Lift`, `Matrix.IsSymm.sym2Lift_def`, and `Matrix.IsSymm.sym2Lift_mk`: lift a
  symmetric matrix `A : Matrix ι ι R` (`hA : A.IsSymm`) to unordered index pairs `Sym2 ι` via
  `Sym2.lift`.
* `Matrix.walkEdge`, `Matrix.walkEdgeFinset`, `Matrix.walkEdgeMult`, and `Matrix.IsEvenWalk`:
  unordered step edges, traversed edge set, edge multiplicities, and even-multiplicity predicate
  for cyclic closed walks `u : Fin r → α`.
* `Matrix.trace_pow_eq_sum_walks`, `Matrix.trace_pow_eq_sum_walks_finRotate`, and
  `Matrix.trace_pow_eq_sum_walks_prod_edgeMult`: algebraic identities over any finite index type
  `ι` and commutative semiring `R` expanding `(A ^ r).trace` (`1 ≤ r`) over closed walks and
  grouping symmetric entries by traversed unordered edges.
* `ProbabilityTheory.integral_trace_pow_eq_sum_walks` and
  `ProbabilityTheory.integral_trace_pow_eq_sum_walks_of_memLp`: expectation of `((X ω) ^ r).trace`
  for a symmetric random matrix with mutually independent unordered-pair entries.
* `ProbabilityTheory.sum_walk_prod_le_div_card_mul_sum_walk_prod`: master combinatorial even-walk
  comparison inequality bounding a structured `n × n` moment walk sum by `(n * K ^ (2 * p) / M)`
  times a model `M × M` moment walk sum whenever `σ2 / K ^ 2 ≤ M - p`.
* `ProbabilityTheory.exists_evenWalkComparison_witness`: non-degenerate `2 × 2` / `3 × 3`
  benchmark witness verifying joint satisfiability of all variance and moment comparison
  hypotheses.

## References

* Alessio Catanzaro, Rajat Subhra Hazra, Diego Garlaschelli, *Spectra of random graphs with
  discrete scale invariance*, arXiv:2509.12407 (2025) (source licensed under CC BY 4.0).
-/

public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators Matrix

namespace Matrix

/-! ### 1. Symmetric unordered-pair lift and closed-walk combinatorics -/

section Sym2Lift

/-- Lift a symmetric matrix `A : Matrix ι ι R` (`hA : A.IsSymm`) to a function on unordered
index pairs `Sym2 ι`. -/
def IsSymm.sym2Lift {ι R : Type*} {A : Matrix ι ι R} (hA : A.IsSymm) : Sym2 ι → R :=
  Sym2.lift ⟨A, fun i j ↦ hA.apply j i⟩

/-- Definitional unfolding of `Matrix.IsSymm.sym2Lift`. -/
theorem IsSymm.sym2Lift_def {ι R : Type*} {A : Matrix ι ι R} (hA : A.IsSymm) :
    hA.sym2Lift = Sym2.lift ⟨A, fun i j ↦ hA.apply j i⟩ := by rfl

/-- Evaluating `hA.sym2Lift` at `s(i, j)` recovers `A i j`. -/
@[simp, grind =]
theorem IsSymm.sym2Lift_mk {ι R : Type*} {A : Matrix ι ι R} (hA : A.IsSymm) (i j : ι) :
    hA.sym2Lift s(i, j) = A i j := by rfl

end Sym2Lift

section ClosedWalks

/-- The unordered edge `s(u t, u (finRotate r t))` traversed at step `t` of a cyclic closed walk
`u : Fin r → α` (`finRotate r t = t + 1` whenever `r ≠ 0`). -/
def walkEdge {α : Type*} {r : ℕ} (u : Fin r → α) (t : Fin r) : Sym2 α :=
  s(u t, u (finRotate r t))

/-- Definitional unfolding of `Matrix.walkEdge`. -/
theorem walkEdge_def {α : Type*} {r : ℕ} (u : Fin r → α) (t : Fin r) :
    walkEdge u t = s(u t, u (finRotate r t)) := by rfl

/-- For `r ≠ 0`, `Matrix.walkEdge u t` equals `s(u t, u (t + 1))` using cyclic addition in
`Fin r`. -/
theorem walkEdge_eq_mk_add_one {α : Type*} {r : ℕ} [NeZero r] (u : Fin r → α) (t : Fin r) :
    walkEdge u t = s(u t, u (t + 1)) := by
  rw [walkEdge_def, finRotate_apply]

@[simp, grind =]
theorem walkEdge_comp {α β : Type*} {r : ℕ} (φ : α → β) (u : Fin r → α) (t : Fin r) :
    walkEdge (φ ∘ u) t = Sym2.map φ (walkEdge u t) := by rfl

/-- The finite set of unordered edges traversed by a cyclic closed walk `u : Fin r → α`. -/
def walkEdgeFinset {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) : Finset (Sym2 α) :=
  Finset.univ.image (walkEdge u)

/-- Definitional unfolding of `Matrix.walkEdgeFinset`. -/
theorem walkEdgeFinset_def {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) :
    walkEdgeFinset u = Finset.univ.image (walkEdge u) := by rfl

@[simp, grind =]
theorem mem_walkEdgeFinset {α : Type*} [DecidableEq α] {r : ℕ} {u : Fin r → α} {e : Sym2 α} :
    e ∈ walkEdgeFinset u ↔ ∃ t : Fin r, walkEdge u t = e := by
  simp [walkEdgeFinset]

/-- Every step edge `Matrix.walkEdge u t` belongs to `Matrix.walkEdgeFinset u`. -/
theorem walkEdge_mem_walkEdgeFinset {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α)
    (t : Fin r) : walkEdge u t ∈ walkEdgeFinset u :=
  Finset.mem_image_of_mem (walkEdge u) (Finset.mem_univ t)

/-- The multiplicity with which an unordered edge `e : Sym2 α` is traversed by `u : Fin r → α`. -/
def walkEdgeMult {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) (e : Sym2 α) : ℕ :=
  (Finset.univ.filter fun t : Fin r ↦ walkEdge u t = e).card

/-- Definitional unfolding of `Matrix.walkEdgeMult`. -/
theorem walkEdgeMult_def {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) (e : Sym2 α) :
    walkEdgeMult u e = (Finset.univ.filter fun t : Fin r ↦ walkEdge u t = e).card := by rfl

@[simp, grind =]
theorem walkEdgeMult_pos_iff {α : Type*} [DecidableEq α] {r : ℕ} {u : Fin r → α} {e : Sym2 α} :
    0 < walkEdgeMult u e ↔ e ∈ walkEdgeFinset u := by
  rw [walkEdgeMult_def, Finset.card_pos, Finset.filter_nonempty_iff, mem_walkEdgeFinset]
  simp

/-- Each edge multiplicity of a closed walk of length `r` is at most `r`. -/
theorem walkEdgeMult_le {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) (e : Sym2 α) :
    walkEdgeMult u e ≤ r := by
  simpa [walkEdgeMult_def] using
    Finset.card_le_univ (Finset.univ.filter fun t : Fin r ↦ walkEdge u t = e)

/-- The edge multiplicities summed over `Matrix.walkEdgeFinset u` equal the walk length `r`. -/
theorem sum_walkEdgeMult {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) :
    ∑ e ∈ walkEdgeFinset u, walkEdgeMult u e = r := by
  simp_rw [walkEdgeMult_def, walkEdgeFinset_def]
  rw [← Finset.card_eq_sum_card_image (walkEdge u) Finset.univ, Finset.card_univ, Fintype.card_fin]

/-- A cyclic closed walk `u : Fin r → α` is even if every unordered edge has even multiplicity. -/
def IsEvenWalk {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) : Prop :=
  ∀ e : Sym2 α, Even (walkEdgeMult u e)

/-- Definitional unfolding of `Matrix.IsEvenWalk`. -/
theorem isEvenWalk_def {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) :
    IsEvenWalk u ↔ ∀ e : Sym2 α, Even (walkEdgeMult u e) := by rfl

@[simp, grind =]
theorem isEvenWalk_iff {α : Type*} [DecidableEq α] {r : ℕ} {u : Fin r → α} :
    IsEvenWalk u ↔ ∀ e ∈ walkEdgeFinset u, Even (walkEdgeMult u e) := by
  refine ⟨fun h e _ ↦ h e, fun h e ↦ ?_⟩
  by_cases he : e ∈ walkEdgeFinset u
  · exact h e he
  · rw [Nat.eq_zero_of_not_pos (mt walkEdgeMult_pos_iff.mp he)]
    exact Even.zero

/-- **Trace of a matrix power as a closed-walk sum**: for `[NeZero r]` and `A : Matrix ι ι R`
over a finite index type `ι` and commutative semiring `R`, the trace `(A ^ r).trace` equals the
sum over all cyclic closed walks `u : Fin r → ι` of the product of the step entries
`A (u t) (u (t + 1))`. -/
theorem trace_pow_eq_sum_walks {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommSemiring R]
    {r : ℕ} [NeZero r] (A : Matrix ι ι R) :
    (A ^ r).trace = ∑ u : Fin r → ι, ∏ t : Fin r, A (u t) (u (t + 1)) := by
  rw [Matrix.trace_pow_eq_sum_prod A (NeZero.ne r)]
  refine Finset.sum_congr rfl fun u _ ↦ Finset.prod_congr rfl fun t _ ↦ ?_
  rw [finRotate_apply]

/-- `finRotate` form of `Matrix.trace_pow_eq_sum_walks` accepting `1 ≤ r` without `[NeZero r]`. -/
theorem trace_pow_eq_sum_walks_finRotate {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {r : ℕ} (hr : 1 ≤ r) (A : Matrix ι ι R) :
    (A ^ r).trace = ∑ u : Fin r → ι, ∏ t : Fin r, A (u t) (u (finRotate r t)) :=
  Matrix.trace_pow_eq_sum_prod A (Nat.one_le_iff_ne_zero.mp hr)

/-- **Symmetric trace-power grouped by unordered edge multiplicities**: for symmetric
`A : Matrix ι ι R` over a finite index type `ι` and commutative semiring `R` and `1 ≤ r`, the
product along each closed walk groups over `walkEdgeFinset u` with exponent `walkEdgeMult u e`. -/
theorem trace_pow_eq_sum_walks_prod_edgeMult {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommSemiring R] {r : ℕ} (hr : 1 ≤ r) {A : Matrix ι ι R} (hA : A.IsSymm) :
    (A ^ r).trace =
      ∑ u : Fin r → ι,
        ∏ e ∈ walkEdgeFinset u, (hA.sym2Lift e) ^ (walkEdgeMult u e) := by
  rw [Matrix.trace_pow_eq_sum_prod A (Nat.one_le_iff_ne_zero.mp hr)]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hstep (t : Fin r) :
      A (u t) (u (finRotate r t)) = hA.sym2Lift (walkEdge u t) := by
    rw [walkEdge_def, IsSymm.sym2Lift_mk]
  simp_rw [hstep]
  rw [← Finset.prod_fiberwise_of_maps_to (g := walkEdge u) (t := walkEdgeFinset u)
    (fun t _ ↦ walkEdge_mem_walkEdgeFinset u t)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  rw [Finset.prod_eq_pow_card (b := hA.sym2Lift e)
    fun t ht ↦ by rw [(Finset.mem_filter.mp ht).2]]
  rfl

end ClosedWalks

end Matrix

namespace ProbabilityTheory

/-! ### 2. Expectation factorization for symmetric matrices with independent entries -/

section TraceExpectation

private lemma integrable_finset_prod_of_iIndepFun_real {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y : ι → Ω → ℝ} (hind : iIndepFun Y μ)
    (hmeas : ∀ i, AEMeasurable (Y i) μ) {S : Finset ι} (hint : ∀ i ∈ S, Integrable (Y i) μ) :
    Integrable (fun ω ↦ ∏ i ∈ S, Y i ω) μ := by
  have := hind.isProbabilityMeasure
  classical
  suffices Integrable (∏ i ∈ S, Y i) μ by simpa only [Finset.prod_fn] using this
  induction S using Finset.cons_induction with
  | empty => simpa only [Finset.prod_empty, Pi.one_def] using integrable_const (1 : ℝ)
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    exact (hind.indepFun_finsetProd_of_notMem₀ hmeas hi).symm.integrable_mul
      (hint i (Finset.mem_cons_self i s))
      (ih fun j hj ↦ hint j (Finset.mem_cons_of_mem hj))

/-- **Expected trace of a power of a symmetric random matrix with independent unordered-pair
entries**: if `(X ω).IsSymm` for all `ω`, the unordered-pair entry family
`e ↦ fun ω ↦ (hX_symm ω).sym2Lift e` is mutually independent, almost-everywhere measurable, and
has integrable powers up to `r`, then for `1 ≤ r`, `∫ ω, ((X ω) ^ r).trace ∂μ` expands as the sum
over closed walks `u : Fin r → ι` of the product over `e ∈ Matrix.walkEdgeFinset u` of the
`Matrix.walkEdgeMult u e`-th moments. -/
theorem integral_trace_pow_eq_sum_walks {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 1 ≤ r)
    {X : Ω → Matrix ι ι ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hind : iIndepFun (fun (e : Sym2 ι) ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hmeas : ∀ e : Sym2 ι, AEMeasurable (fun ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hint : ∀ (e : Sym2 ι) (k : ℕ), k ≤ r →
      Integrable (fun ω ↦ ((hX_symm ω).sym2Lift e) ^ k) μ) :
    ∫ ω, ((X ω) ^ r).trace ∂μ =
      ∑ u : Fin r → ι,
        ∏ e ∈ Matrix.walkEdgeFinset u,
          ∫ ω, ((hX_symm ω).sym2Lift e) ^ (Matrix.walkEdgeMult u e) ∂μ := by
  let E_X : Sym2 ι → Ω → ℝ := fun e ω ↦ (hX_symm ω).sym2Lift e
  have htr (ω : Ω) :
      ((X ω) ^ r).trace =
        ∑ u : Fin r → ι, ∏ e ∈ Matrix.walkEdgeFinset u, (E_X e ω) ^ (Matrix.walkEdgeMult u e) :=
    Matrix.trace_pow_eq_sum_walks_prod_edgeMult hr (hX_symm ω)
  simp_rw [htr]
  have hint_walk (u : Fin r → ι) :
      Integrable (fun ω ↦ ∏ e ∈ Matrix.walkEdgeFinset u, (E_X e ω) ^ (Matrix.walkEdgeMult u e))
        μ :=
    integrable_finset_prod_of_iIndepFun_real
      (hind.comp (fun e x ↦ x ^ Matrix.walkEdgeMult u e) fun _ ↦ (continuous_pow _).measurable)
      (fun e ↦ (hmeas e).pow_const (Matrix.walkEdgeMult u e))
      fun e _ ↦ hint e (Matrix.walkEdgeMult u e) (Matrix.walkEdgeMult_le u e)
  rw [integral_finsetSum Finset.univ fun u _ ↦ hint_walk u]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  let S : Finset (Sym2 ι) := Matrix.walkEdgeFinset u
  have hindS : iIndepFun (fun (e : S) ω ↦ (E_X e.val ω) ^ (Matrix.walkEdgeMult u e.val)) μ :=
    (hind.precomp Subtype.val_injective).comp
      (fun e x ↦ x ^ Matrix.walkEdgeMult u e.val) fun _ ↦ (continuous_pow _).measurable
  have hgroup :
      (fun ω ↦ ∏ e ∈ S, (E_X e ω) ^ (Matrix.walkEdgeMult u e)) =
        (fun ω ↦ ∏ e : S, (E_X e.val ω) ^ (Matrix.walkEdgeMult u e.val)) :=
    funext fun ω ↦ (Finset.prod_coe_sort S fun e ↦ (E_X e ω) ^ (Matrix.walkEdgeMult u e)).symm
  change ∫ ω, ∏ e ∈ S, (E_X e ω) ^ (Matrix.walkEdgeMult u e) ∂μ =
    ∏ e ∈ S, ∫ ω, (E_X e ω) ^ (Matrix.walkEdgeMult u e) ∂μ
  rw [hgroup, hindS.integral_fun_prod_eq_prod_integral
    fun e ↦ ((hmeas e.val).pow_const _).aestronglyMeasurable]
  exact Finset.prod_coe_sort S fun e ↦ ∫ ω, (E_X e ω) ^ (Matrix.walkEdgeMult u e) ∂μ

/-- `MemLp` specialization of `ProbabilityTheory.integral_trace_pow_eq_sum_walks` when every
unordered-pair entry belongs to `ℒ^r(μ)`. -/
theorem integral_trace_pow_eq_sum_walks_of_memLp {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] [Fintype ι] [DecidableEq ι] {r : ℕ} (hr : 1 ≤ r)
    {X : Ω → Matrix ι ι ℝ} (hX_symm : ∀ ω, (X ω).IsSymm)
    (hind : iIndepFun (fun (e : Sym2 ι) ω ↦ (hX_symm ω).sym2Lift e) μ)
    (hLp : ∀ e : Sym2 ι, MemLp (fun ω ↦ (hX_symm ω).sym2Lift e) r μ) :
    ∫ ω, ((X ω) ^ r).trace ∂μ =
      ∑ u : Fin r → ι,
        ∏ e ∈ Matrix.walkEdgeFinset u,
          ∫ ω, ((hX_symm ω).sym2Lift e) ^ (Matrix.walkEdgeMult u e) ∂μ := by
  refine integral_trace_pow_eq_sum_walks hr hX_symm hind
    (fun e ↦ (hLp e).aestronglyMeasurable.aemeasurable) fun e k hkr ↦ ?_
  have hnorm : Integrable (fun ω ↦ ‖(hX_symm ω).sym2Lift e‖ ^ k) μ :=
    integrable_norm_pow_of_le (hLp e).aestronglyMeasurable hkr ((hLp e).integrable_norm_pow')
  exact hnorm.mono' (((hLp e).aestronglyMeasurable.aemeasurable.pow_const k).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ by simp [norm_pow])

end TraceExpectation

/-! ### 3. Canonical closed-walk shapes, spanning trees, and moment comparison -/

section EvenWalkComparison

private lemma walkEdgeFinset_comp {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} (φ : α → β) (s : Fin r → α) :
    Matrix.walkEdgeFinset (φ ∘ s) = (Matrix.walkEdgeFinset s).image (Sym2.map φ) := by
  rw [Matrix.walkEdgeFinset_def, Matrix.walkEdgeFinset_def, Finset.image_image]
  exact Finset.image_congr fun t _ ↦ by rw [Matrix.walkEdge_comp, Function.comp_apply]

private lemma walkEdgeMult_comp_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} {φ : α → β} (hφ : Function.Injective φ) (s : Fin r → α) (e : Sym2 α) :
    Matrix.walkEdgeMult (φ ∘ s) (Sym2.map φ e) = Matrix.walkEdgeMult s e := by
  rw [Matrix.walkEdgeMult_def, Matrix.walkEdgeMult_def]; congr 1; ext t
  simp [(Sym2.map.injective hφ).eq_iff]

private lemma prod_walkEdgeFinset_comp {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} {φ : α → β} (hφ : Function.Injective φ) (s : Fin r → α) (F : Sym2 β → ℕ → ℝ) :
    ∏ e ∈ Matrix.walkEdgeFinset (φ ∘ s), F e (Matrix.walkEdgeMult (φ ∘ s) e) =
      ∏ e ∈ Matrix.walkEdgeFinset s, F (Sym2.map φ e) (Matrix.walkEdgeMult s e) := by
  rw [walkEdgeFinset_comp φ s, Finset.prod_image fun _ _ _ _ heq ↦ Sym2.map.injective hφ heq]
  exact Finset.prod_congr rfl fun e _ ↦ by rw [walkEdgeMult_comp_of_injective hφ s e]

private lemma isEvenWalk_comp_iff {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} {φ : α → β} (hφ : Function.Injective φ) (s : Fin r → α) :
    Matrix.IsEvenWalk (φ ∘ s) ↔ Matrix.IsEvenWalk s := by
  rw [Matrix.isEvenWalk_iff, Matrix.isEvenWalk_iff, walkEdgeFinset_comp φ s]
  refine ⟨fun h e he ↦ ?_, fun h e' he' ↦ ?_⟩
  · simpa [walkEdgeMult_comp_of_injective hφ s e] using
      h (Sym2.map φ e) (Finset.mem_image_of_mem _ he)
  · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp he'
    simpa [walkEdgeMult_comp_of_injective hφ s e] using h e he

private def walkFirstPos {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) (x : α) : ℕ :=
  if h : (Finset.univ.filter fun t : Fin r ↦ u t = x).Nonempty then
    ((Finset.univ.filter fun t : Fin r ↦ u t = x).min' h).val
  else r

private lemma walkFirstPos_lt {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) {x : α}
    (hx : x ∈ Finset.univ.image u) : walkFirstPos u x < r := by
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
  have hne : (Finset.univ.filter fun q : Fin r ↦ u q = u t).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  simp only [walkFirstPos, hne, ↓reduceDIte]
  exact ((Finset.univ.filter fun q : Fin r ↦ u q = u t).min' hne).isLt

private lemma walkFirstPos_apply {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) {x : α}
    (hx : x ∈ Finset.univ.image u) : u ⟨walkFirstPos u x, walkFirstPos_lt u hx⟩ = x := by
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hx
  have hne : (Finset.univ.filter fun q : Fin r ↦ u q = x).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht⟩⟩
  convert (Finset.mem_filter.mp (Finset.min'_mem _ hne)).2 using 2; ext; simp [walkFirstPos, hne]

private lemma walkFirstPos_le {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) (t : Fin r) :
    walkFirstPos u (u t) ≤ t.val := by
  have hne : (Finset.univ.filter fun q : Fin r ↦ u q = u t).Nonempty :=
    ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  simp only [walkFirstPos, hne, ↓reduceDIte]
  exact Finset.min'_le (Finset.univ.filter fun q : Fin r ↦ u q = u t) t
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)

private lemma walkFirstPos_inj {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) {x y : α}
    (hx : x ∈ Finset.univ.image u) (hy : y ∈ Finset.univ.image u)
    (heq : walkFirstPos u x = walkFirstPos u y) : x = y := by
  rw [← walkFirstPos_apply u hx, ← walkFirstPos_apply u hy]; exact congrArg u (Fin.ext heq)

private lemma walkFirstPos_comp_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} {φ : α → β} (hφ : Function.Injective φ) (s : Fin r → α) (x : α) :
    walkFirstPos (φ ∘ s) (φ x) = walkFirstPos s x := by
  have hfilt : (Finset.univ.filter fun q : Fin r ↦ (φ ∘ s) q = φ x) =
      (Finset.univ.filter fun q : Fin r ↦ s q = x) := by ext q; simp [hφ.eq_iff]
  simp only [walkFirstPos, hfilt]

private def walkRank {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) (x : α) : ℕ :=
  ((Finset.univ.image u).filter fun z ↦ walkFirstPos u z < walkFirstPos u x).card

private lemma walkRank_lt_card {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) {x : α}
    (hx : x ∈ Finset.univ.image u) : walkRank u x < (Finset.univ.image u).card :=
  Finset.card_lt_card ((Finset.ssubset_iff_of_subset (Finset.filter_subset _ _)).mpr
    ⟨x, hx, by simp⟩)

private lemma walkRank_lt_of_firstPos_lt {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α)
    {x y : α} (hx : x ∈ Finset.univ.image u) (hlt : walkFirstPos u x < walkFirstPos u y) :
    walkRank u x < walkRank u y := by
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun z hz ↦ ?_).mpr
    ⟨x, Finset.mem_filter.mpr ⟨hx, hlt⟩, by simp⟩)
  exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, (Finset.mem_filter.mp hz).2.trans hlt⟩

private lemma walkRank_injOn {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) {x y : α}
    (hx : x ∈ Finset.univ.image u) (hy : y ∈ Finset.univ.image u)
    (hrk : walkRank u x = walkRank u y) : x = y := by
  rcases lt_trichotomy (walkFirstPos u x) (walkFirstPos u y) with hlt | heq | hgt
  · exact absurd hrk (ne_of_lt (walkRank_lt_of_firstPos_lt u hx hlt))
  · exact walkFirstPos_inj u hx hy heq
  · exact absurd hrk.symm (ne_of_lt (walkRank_lt_of_firstPos_lt u hy hgt))

private lemma walkRank_comp_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} {φ : α → β} (hφ : Function.Injective φ) (s : Fin r → α) (x : α) :
    walkRank (φ ∘ s) (φ x) = walkRank s x := by
  unfold walkRank
  rw [show Finset.univ.image (φ ∘ s) = (Finset.univ.image s).image φ by rw [Finset.image_image],
    Finset.filter_image, Finset.card_image_of_injective _ hφ]
  congr 1; ext z; simp only [Finset.mem_filter, walkFirstPos_comp_of_injective hφ s]

private noncomputable def walkRankEquiv {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) :
    {x // x ∈ Finset.univ.image u} ≃ Fin (Finset.univ.image u).card :=
  Equiv.ofBijective (fun x ↦ ⟨walkRank u x.val, walkRank_lt_card u x.property⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun x y h ↦ Subtype.ext (walkRank_injOn u x.property y.property (Fin.mk.inj h)), by simp⟩)

private noncomputable def walkLabel {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) :
    Fin (Finset.univ.image u).card ↪ α :=
  ⟨fun j ↦ ((walkRankEquiv u).symm j).val,
    fun _ _ h ↦ (walkRankEquiv u).symm.injective (Subtype.ext h)⟩

private lemma walkLabel_walkRank {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) (t : Fin r) :
    walkLabel u
      ⟨walkRank u (u t), walkRank_lt_card u (Finset.mem_image_of_mem u (Finset.mem_univ t))⟩ =
      u t := by
  have hx : u t ∈ Finset.univ.image u := Finset.mem_image_of_mem u (Finset.mem_univ t)
  change ((walkRankEquiv u).symm (walkRankEquiv u ⟨u t, hx⟩)).val = u t; simp

private def walkShape {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) : Fin r → Fin r :=
  fun t ↦ ⟨walkRank u (u t),
    (walkRank_lt_card u (Finset.mem_image_of_mem u (Finset.mem_univ t))).trans_le
      (Finset.card_image_le.trans (by simp))⟩

private lemma walkShape_comp_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : ℕ} {φ : α → β} (hφ : Function.Injective φ) (s : Fin r → α) :
    walkShape (φ ∘ s) = walkShape s := by
  funext t; ext; exact walkRank_comp_of_injective hφ s (s t)

private def IsCanonicalShape {r : ℕ} (s : Fin r → Fin r) : Prop :=
  (∀ t : Fin r, (s t).val < (Finset.univ.image s).card) ∧
    ∀ t₁ t₂ : Fin r, walkFirstPos s (s t₁) < walkFirstPos s (s t₂) → (s t₁).val < (s t₂).val

private instance instDecidablePredIsCanonicalShape {r : ℕ} :
    DecidablePred (@IsCanonicalShape r) := fun s ↦ by
  unfold IsCanonicalShape; infer_instance

private noncomputable def canonicalImageEquiv {r : ℕ} {s : Fin r → Fin r}
    (hs : IsCanonicalShape s) :
    (Finset.univ.image s : Finset (Fin r)) ≃ Fin (Finset.univ.image s).card :=
  Equiv.ofBijective
    (fun x ↦ ⟨x.val.val, let ⟨q, _, hq⟩ := Finset.mem_image.mp x.property; hq ▸ hs.1 q⟩)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ h ↦ Subtype.ext (Fin.ext (Fin.mk.inj h)),
        by rw [Fintype.card_coe, Fintype.card_fin]⟩)

private lemma isCanonicalShape_val_eq_walkRank {r : ℕ} {s : Fin r → Fin r}
    (hs : IsCanonicalShape s) (t : Fin r) : (s t).val = walkRank s (s t) := by
  let V := Finset.univ.image s
  let f := canonicalImageEquiv hs
  have hiff (z : Fin r) (hz : z ∈ V) :
      walkFirstPos s z < walkFirstPos s (s t) ↔ z.val < (s t).val := by
    obtain ⟨q, _, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨hs.2 q t, fun hval ↦ ?_⟩
    rcases lt_trichotomy (walkFirstPos s (s q)) (walkFirstPos s (s t)) with hlt | heq | hgt
    · exact hlt
    · exact absurd (walkFirstPos_inj s (Finset.mem_image_of_mem s (Finset.mem_univ q))
        (Finset.mem_image_of_mem s (Finset.mem_univ t)) heq ▸ hval) (Nat.lt_irrefl _)
    · exact absurd (hs.2 t q hgt) (Nat.not_lt_of_gt hval)
  have hcard : walkRank s (s t) =
      ((Finset.univ : Finset (Fin V.card)).filter fun j ↦ j.val < (s t).val).card := by
    refine Finset.card_bij (fun z hz ↦ f ⟨z, (Finset.mem_filter.mp hz).1⟩) ?_ ?_ ?_
    · intro z hz
      rcases Finset.mem_filter.mp hz with ⟨hzV, hfp⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hiff z hzV).mp hfp⟩
    · intro _ _ _ _ heq; exact congrArg Subtype.val (f.injective heq)
    · intro j hj
      obtain ⟨⟨z, hzV⟩, hfz⟩ := f.surjective j
      have hfz_val : z.val = j.val := congrArg Fin.val hfz
      exact ⟨z, Finset.mem_filter.mpr ⟨hzV, (hiff z hzV).mpr
        (hfz_val ▸ (Finset.mem_filter.mp hj).2)⟩, hfz⟩
  have hfin : ((Finset.univ : Finset (Fin V.card)).filter fun j ↦ j.val < (s t).val) =
      (Finset.univ : Finset (Fin (s t).val)).map
        ⟨fun i ↦ ⟨i.val, i.isLt.trans (hs.1 t)⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
    ext ⟨m, _⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun h ↦ ⟨⟨m, h⟩, rfl⟩, fun ⟨⟨_, hi⟩, h⟩ ↦ by cases h; exact hi⟩
  rw [hcard, hfin, Finset.card_map, Finset.card_fin]

private lemma walkShape_eq_self_of_isCanonicalShape {r : ℕ} {s : Fin r → Fin r}
    (hs : IsCanonicalShape s) : walkShape s = s := by
  funext t; ext; exact (isCanonicalShape_val_eq_walkRank hs t).symm

private lemma card_image_walkShape {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) :
    (Finset.univ.image (walkShape u)).card = (Finset.univ.image u).card := by
  let k := (Finset.univ.image u).card
  let φ : Fin k ↪ Fin r :=
    ⟨fun j ↦ ⟨j.val, j.isLt.trans_le (Finset.card_image_le.trans (by simp))⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  have himg : Finset.univ.image (walkShape u) = (Finset.univ : Finset (Fin k)).image φ := by
    ext z; simp only [Finset.mem_image, Finset.mem_univ, true_and, walkShape]
    refine ⟨fun ⟨t, ht⟩ ↦ ⟨⟨walkRank u (u t), walkRank_lt_card u
      (Finset.mem_image_of_mem u (Finset.mem_univ t))⟩, ht⟩, fun ⟨j, hj⟩ ↦ ?_⟩
    obtain ⟨⟨_, hx⟩, hxj⟩ := (walkRankEquiv u).surjective j
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
    exact ⟨t, by rw [← hj]; exact Fin.ext (congrArg (@Fin.val k) hxj)⟩
  rw [himg, Finset.card_image_of_injective _ φ.injective, Finset.card_univ, Fintype.card_fin]

private lemma walkShape_isCanonical {α : Type*} [DecidableEq α] {r : ℕ} (u : Fin r → α) :
    IsCanonicalShape (walkShape u) := by
  let k := (Finset.univ.image u).card
  let φ : Fin k ↪ Fin r :=
    ⟨fun j ↦ ⟨j.val, j.isLt.trans_le (Finset.card_image_le.trans (by simp))⟩,
      fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  let s₀ : Fin r → Fin k := fun t ↦
    ⟨walkRank u (u t), walkRank_lt_card u (Finset.mem_image_of_mem u (Finset.mem_univ t))⟩
  have hu_eq : u = walkLabel u ∘ s₀ := funext fun t ↦ (walkLabel_walkRank u t).symm
  have hfp_eq (t : Fin r) : walkFirstPos (walkShape u) (walkShape u t) = walkFirstPos u (u t) :=
    (walkFirstPos_comp_of_injective φ.injective s₀ (s₀ t)).trans
      ((walkFirstPos_comp_of_injective (walkLabel u).injective s₀ (s₀ t)).symm.trans
        (by rw [← hu_eq, walkLabel_walkRank]))
  refine ⟨fun t ↦ ?_, fun t₁ t₂ hlt ↦ ?_⟩
  · rw [card_image_walkShape]
    exact walkRank_lt_card u (Finset.mem_image_of_mem u (Finset.mem_univ t))
  · rw [hfp_eq, hfp_eq] at hlt
    exact walkRank_lt_of_firstPos_lt u (Finset.mem_image_of_mem u (Finset.mem_univ t₁)) hlt

private def shapeVertexIndex {r : ℕ} (s : {s : Fin r → Fin r // IsCanonicalShape s})
    (t : Fin r) : Fin (Finset.univ.image s.val).card :=
  ⟨(s.val t).val, s.property.1 t⟩

private lemma shapeVertexIndex_injective_comp {r : ℕ}
    (s : {s : Fin r → Fin r // IsCanonicalShape s}) :
    ∃ ι : Fin (Finset.univ.image s.val).card ↪ Fin r, s.val = ι ∘ shapeVertexIndex s :=
  ⟨⟨fun j ↦ ⟨j.val, j.isLt.trans_le (Finset.card_image_le.trans (by simp))⟩,
    fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩, rfl⟩

private lemma shapeVertexIndex_surjective {r : ℕ}
    (s : {s : Fin r → Fin r // IsCanonicalShape s}) :
    Function.Surjective (shapeVertexIndex s) := fun j ↦ by
  obtain ⟨⟨_, hx⟩, hfx⟩ := (canonicalImageEquiv s.property).surjective j
  obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
  exact ⟨t, Fin.ext (congrArg Fin.val hfx)⟩

private def composeShapeLabel {α : Type*} {r : ℕ}
    (p : Σ s : {s : Fin r → Fin r // IsCanonicalShape s},
      (Fin (Finset.univ.image s.val).card ↪ α)) : Fin r → α :=
  p.2 ∘ shapeVertexIndex p.1

private lemma walkShape_composeShapeLabel {α : Type*} [DecidableEq α] {r : ℕ}
    (s : {s : Fin r → Fin r // IsCanonicalShape s}) (φ : Fin (Finset.univ.image s.val).card ↪ α) :
    walkShape (composeShapeLabel ⟨s, φ⟩) = s.val := by
  obtain ⟨ι, hs_eq⟩ := shapeVertexIndex_injective_comp s
  exact (walkShape_comp_of_injective φ.injective _).trans
    ((walkShape_comp_of_injective ι.injective _).symm.trans
      (hs_eq ▸ walkShape_eq_self_of_isCanonicalShape s.property))

private lemma composeShapeLabel_bijective (α : Type*) (r : ℕ) :
    Function.Bijective (@composeShapeLabel α r) := by
  classical
  refine ⟨fun ⟨s₁, φ₁⟩ ⟨s₂, φ₂⟩ heq ↦ ?_, fun u ↦ ?_⟩
  · have hs_eq : s₁ = s₂ := Subtype.ext ((walkShape_composeShapeLabel s₁ φ₁).symm.trans
      ((congrArg walkShape heq).trans (walkShape_composeShapeLabel s₂ φ₂)))
    subst hs_eq; congr 1; ext j
    obtain ⟨t, rfl⟩ := shapeVertexIndex_surjective s₁ j
    exact congrFun heq t
  · refine ⟨⟨⟨walkShape u, walkShape_isCanonical u⟩,
      (finCongr (card_image_walkShape u)).toEmbedding.trans (walkLabel u)⟩,
      funext fun t ↦ walkLabel_walkRank u t⟩

private noncomputable def walkShapeEquiv (α : Type*) (r : ℕ) :
    (Σ s : {s : Fin r → Fin r // IsCanonicalShape s},
      (Fin (Finset.univ.image s.val).card ↪ α)) ≃ (Fin r → α) :=
  Equiv.ofBijective composeShapeLabel (composeShapeLabel_bijective α r)

private lemma walkShapeEquiv_apply {α : Type*} {r : ℕ}
    (p : Σ s : {s : Fin r → Fin r // IsCanonicalShape s},
      (Fin (Finset.univ.image s.val).card ↪ α)) :
    walkShapeEquiv α r p = p.2 ∘ shapeVertexIndex p.1 := rfl

private lemma isCanonicalShape_zero_eq {r : ℕ} {s : Fin r → Fin r} (hr : 1 ≤ r)
    (hs : IsCanonicalShape s) : (s ⟨0, hr⟩).val = 0 := by
  rw [isCanonicalShape_val_eq_walkRank hs ⟨0, hr⟩]; unfold walkRank
  simp [Nat.eq_zero_of_le_zero (walkFirstPos_le s ⟨0, hr⟩)]

private lemma card_image_pos_of_pos {α : Type*} [DecidableEq α] {r : ℕ} (hr : 1 ≤ r)
    (s : Fin r → α) : 1 ≤ (Finset.univ.image s).card :=
  Finset.card_pos.mpr ⟨s ⟨0, hr⟩, Finset.mem_image_of_mem s (Finset.mem_univ (⟨0, hr⟩ : Fin r))⟩

private def shapeSuccTarget {r : ℕ} (hr : 1 ≤ r)
    (s : {s : Fin r → Fin r // IsCanonicalShape s})
    (j : Fin ((Finset.univ.image s.val).card - 1)) : Fin r :=
  ⟨j.val + 1, (show j.val + 1 < (Finset.univ.image s.val).card by
    have := card_image_pos_of_pos hr s.val; omega).trans_le (Finset.card_image_le.trans (by simp))⟩

private lemma shapeSuccTarget_mem {r : ℕ} (hr : 1 ≤ r)
    (s : {s : Fin r → Fin r // IsCanonicalShape s})
    (j : Fin ((Finset.univ.image s.val).card - 1)) :
    shapeSuccTarget hr s j ∈ Finset.univ.image s.val := by
  have hk : 1 ≤ (Finset.univ.image s.val).card := card_image_pos_of_pos hr s.val
  obtain ⟨t, ht⟩ := shapeVertexIndex_surjective s ⟨j.val + 1, by omega⟩
  exact Finset.mem_image.mpr ⟨t, Finset.mem_univ t,
    Fin.ext (congrArg (@Fin.val (Finset.univ.image s.val).card) ht)⟩

private def shapeParent {r : ℕ} (hr : 1 ≤ r)
    (s : {s : Fin r → Fin r // IsCanonicalShape s})
    (j : Fin ((Finset.univ.image s.val).card - 1)) : Fin (Finset.univ.image s.val).card :=
  shapeVertexIndex s ⟨walkFirstPos s.val (shapeSuccTarget hr s j) - 1, by
    have ht0_lt := walkFirstPos_lt s.val (shapeSuccTarget_mem hr s j); omega⟩

private def shapeTreeEdge {r : ℕ} (hr : 1 ≤ r)
    (s : {s : Fin r → Fin r // IsCanonicalShape s})
    (j : Fin ((Finset.univ.image s.val).card - 1)) : Sym2 (Fin (Finset.univ.image s.val).card) :=
  s(shapeParent hr s j, ⟨j.val + 1, by have := card_image_pos_of_pos hr s.val; omega⟩)

private lemma shapeParent_lt_succ {r : ℕ} (hr : 1 ≤ r)
    (s : {s : Fin r → Fin r // IsCanonicalShape s})
    (j : Fin ((Finset.univ.image s.val).card - 1)) :
    (shapeParent hr s j).val < j.val + 1 ∧
      shapeTreeEdge hr s j ∈ Matrix.walkEdgeFinset (shapeVertexIndex s) := by
  let v : Fin r := shapeSuccTarget hr s j
  have hv_mem : v ∈ Finset.univ.image s.val := shapeSuccTarget_mem hr s j
  let t0 : ℕ := walkFirstPos s.val v
  have ht0_lt : t0 < r := walkFirstPos_lt s.val hv_mem
  have ht0_apply : s.val ⟨t0, ht0_lt⟩ = v := walkFirstPos_apply s.val hv_mem
  have ht0_pos : 0 < t0 := by
    by_contra h0
    have hval := congrArg Fin.val ht0_apply
    simp only [show t0 =
      0 by omega, isCanonicalShape_zero_eq hr s.property, v, shapeSuccTarget] at hval
    omega
  let t_prev : Fin r := ⟨t0 - 1, by omega⟩
  have hfp_lt : walkFirstPos s.val (s.val t_prev) < walkFirstPos s.val (s.val ⟨t0, ht0_lt⟩) := by
    have hle : walkFirstPos s.val (s.val t_prev) ≤ t0 - 1 := walkFirstPos_le s.val t_prev
    rw [ht0_apply]; omega
  have hparent_eq : shapeParent hr s j = shapeVertexIndex s t_prev := rfl
  have hval_lt : (shapeParent hr s j).val < j.val + 1 := by
    rw [hparent_eq]
    simpa [shapeVertexIndex, ht0_apply, v, shapeSuccTarget] using (s.property.2 t_prev ⟨t0,
      ht0_lt⟩ hfp_lt)
  refine ⟨hval_lt, Matrix.mem_walkEdgeFinset.mpr ⟨t_prev, ?_⟩⟩
  rw [Matrix.walkEdge_def]
  obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hrot : finRotate (r' + 1) t_prev = ⟨t0, ht0_lt⟩ :=
    (finRotate_of_lt (show t0 - 1 < r' by omega)).trans (Fin.ext (by dsimp; omega))
  rw [hrot]; dsimp only [shapeTreeEdge, shapeParent]
  congr 1; ext
  simpa [shapeVertexIndex, v, shapeSuccTarget] using congrArg Fin.val ht0_apply

private lemma shapeTreeEdge_injective {r : ℕ} (hr : 1 ≤ r)
    (s : {s : Fin r → Fin r // IsCanonicalShape s}) :
    Function.Injective (shapeTreeEdge hr s) := by
  intro j₁ j₂ heq
  have h₁ : (shapeParent hr s j₁).val < j₁.val + 1 := (shapeParent_lt_succ hr s j₁).1
  have h₂ : (shapeParent hr s j₂).val < j₂.val + 1 := (shapeParent_lt_succ hr s j₂).1
  dsimp only [shapeTreeEdge] at heq
  rw [Sym2.eq_iff] at heq
  rcases heq with ⟨_, hsucc⟩ | ⟨hp₁, hp₂⟩
  · have hv := Fin.mk.inj hsucc; exact Fin.ext (by omega)
  · have hv₁ := congrArg Fin.val hp₁; have hv₂ := congrArg Fin.val hp₂
    dsimp at hv₁ hv₂; omega

private lemma shape_vertices_sub_one_le_edges {r : ℕ} (hr : 1 ≤ r)
    (s : {s : Fin r → Fin r // IsCanonicalShape s}) :
    (Finset.univ.image s.val).card - 1 ≤ (Matrix.walkEdgeFinset (shapeVertexIndex s)).card := by
  rw [← Fintype.card_fin ((Finset.univ.image s.val).card - 1), ← Finset.card_univ,
    ← Finset.card_image_of_injective _ (shapeTreeEdge_injective hr s)]
  exact Finset.card_le_card fun e he ↦
    let ⟨j, _, hj⟩ := Finset.mem_image.mp he; hj ▸ (shapeParent_lt_succ hr s j).2

private lemma even_shape_edges_le {p : ℕ} {α : Type*} [DecidableEq α]
    {u : Fin (2 * p) → α} (heven : Matrix.IsEvenWalk u) :
    (Matrix.walkEdgeFinset u).card ≤ p := by
  have hge2 (e : Sym2 α) (he : e ∈ Matrix.walkEdgeFinset u) : 2 ≤ Matrix.walkEdgeMult u e := by
    have hpos := Matrix.walkEdgeMult_pos_iff.mpr he; obtain ⟨q, hq⟩ := heven e; omega
  have hsum : 2 * (Matrix.walkEdgeFinset u).card ≤ 2 * p :=
    (show 2 * (Matrix.walkEdgeFinset u).card = ∑ _e ∈ Matrix.walkEdgeFinset u, 2 by
      simp [mul_comm]).trans_le ((Finset.sum_le_sum hge2).trans_eq (Matrix.sum_walkEdgeMult u))
  omega

private lemma sum_tree_prod_le {n : ℕ} {v : Fin n → Fin n → ℝ} {σ2 : ℝ}
    (hv_nn : ∀ i j, 0 ≤ v i j) (hσ2 : 0 ≤ σ2) (hrow : ∀ i, ∑ j : Fin n, v i j ≤ σ2) :
    ∀ (m : ℕ) (par : Fin m → ℕ) (_hpar : ∀ j : Fin m, par j < j.val + 1),
      ∑ φ : Fin (m + 1) → Fin n,
        ∏ j : Fin m, v (φ ⟨par j, (_hpar j).trans_le (by omega)⟩) (φ j.succ) ≤
      (n : ℝ) * σ2 ^ m
  | 0, _, _ => by simp
  | m + 1, par, hpar => by
    let par₀ : Fin m → ℕ := fun j ↦ par j.castSucc
    have hpar₀ (j : Fin m) : par₀ j < j.val + 1 := hpar j.castSucc
    let e : (Fin n × (Fin (m + 1) → Fin n)) ≃ (Fin (m + 2) → Fin n) :=
      Fin.snocEquiv fun _ ↦ Fin n
    rw [← e.sum_comp, Fintype.sum_prod_type_right]
    have hinner (ψ : Fin (m + 1) → Fin n) :
        (∑ a : Fin n, ∏ j : Fin (m + 1),
          v (e (a, ψ) ⟨par j, (hpar j).trans_le (by omega)⟩) (e (a, ψ) j.succ)) =
        (∏ j : Fin m, v (ψ ⟨par₀ j, (hpar₀ j).trans_le (by omega)⟩) (ψ j.succ)) *
          ∑ a : Fin n, v (ψ ⟨par (Fin.last m), hpar (Fin.last m)⟩) a := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
      have he (i : Fin (m + 2)) : e (a, ψ) i = @Fin.snoc (m + 1) (fun _ ↦ Fin n) ψ a i := rfl
      simp_rw [he]; rw [Fin.prod_univ_castSucc]; congr 1
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hp_c : (⟨par j.castSucc, (hpar j.castSucc).trans_le (by omega)⟩ : Fin (m + 2)) =
            (⟨par₀ j, (hpar₀ j).trans_le (by omega)⟩ : Fin (m + 1)).castSucc := rfl
        rw [hp_c, show j.castSucc.succ = j.succ.castSucc from rfl,
          Fin.snoc_castSucc, Fin.snoc_castSucc]
      · have hp_l : (⟨par (Fin.last m), (hpar (Fin.last m)).trans_le (by omega)⟩ : Fin (m + 2)) =
            (⟨par (Fin.last m), hpar (Fin.last m)⟩ : Fin (m + 1)).castSucc := rfl
        rw [hp_l, show (Fin.last m).succ = Fin.last (m + 1) from rfl,
          Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hinner]
    calc ∑ ψ : Fin (m + 1) → Fin n,
          (∏ j : Fin m, v (ψ ⟨par₀ j, (hpar₀ j).trans_le (by omega)⟩) (ψ j.succ)) *
            ∑ a : Fin n, v (ψ ⟨par (Fin.last m), hpar (Fin.last m)⟩) a
        ≤ (∑ ψ : Fin (m + 1) → Fin n,
            ∏ j : Fin m, v (ψ ⟨par₀ j, (hpar₀ j).trans_le (by omega)⟩) (ψ j.succ)) * σ2 := by
          rw [Finset.sum_mul]
          exact Finset.sum_le_sum fun _ _ ↦ mul_le_mul_of_nonneg_left
            (hrow _) (Finset.prod_nonneg fun _ _ ↦ hv_nn _ _)
      _ ≤ ((n : ℝ) * σ2 ^ m) * σ2 :=
          mul_le_mul_of_nonneg_right (sum_tree_prod_le hv_nn hσ2 hrow m par₀ hpar₀) hσ2
      _ = (n : ℝ) * σ2 ^ (m + 1) := by rw [mul_assoc, pow_succ]

private lemma pow_le_descFactorial_div {M p m : ℕ} {x : ℝ}
    (hx0 : 0 ≤ x) (hmp : m ≤ p) (hpM : p + 1 ≤ M) (hx : x ≤ (M : ℝ) - (p : ℝ)) :
    x ^ m ≤ (M.descFactorial (m + 1) : ℝ) / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  rw [le_div_iff₀ hM_pos]
  induction m with
  | zero => simp
  | succ d ih =>
    have hxd : x ≤ (M : ℝ) - ((d + 1 : ℕ) : ℝ) := by
      have hcast : ((d + 1 : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast hmp
      linarith
    calc x ^ (d + 1) * (M : ℝ) = x * (x ^ d * (M : ℝ)) := by ring
      _ ≤ ((M : ℝ) - ((d + 1 : ℕ) : ℝ)) * (M.descFactorial (d + 1) : ℝ) :=
          mul_le_mul hxd (ih (by omega)) (mul_nonneg (pow_nonneg hx0 d) hM_pos.le) (hx0.trans hxd)
      _ = (M.descFactorial (d + 2) : ℝ) := by
          rw [← Nat.cast_sub (by omega : d + 1 ≤ M), Nat.descFactorial_succ M (d + 1)]
          push_cast; rfl

private lemma shape_walk_prod_eq_zero_of_not_even {α : Type*} [DecidableEq α] {p : ℕ}
    {F : Sym2 α → ℕ → ℝ} (hodd : ∀ e k, F e (2 * k + 1) = 0)
    {u : Fin (2 * p) → α} (hnot : ¬ Matrix.IsEvenWalk u) :
    ∏ e ∈ Matrix.walkEdgeFinset u, F e (Matrix.walkEdgeMult u e) = 0 := by
  rw [Matrix.isEvenWalk_iff] at hnot; push Not at hnot
  obtain ⟨e₀, he₀, k₀, hk₀⟩ := hnot
  exact Finset.prod_eq_zero he₀ (by rw [hk₀, hodd])

private lemma even_edgeMult_exists {α : Type*} [DecidableEq α] {p : ℕ}
    {u : Fin (2 * p) → α} (heven : Matrix.IsEvenWalk u)
    {e : Sym2 α} (he : e ∈ Matrix.walkEdgeFinset u) :
    ∃ q : ℕ, 1 ≤ q ∧ Matrix.walkEdgeMult u e = 2 * q ∧ Matrix.walkEdgeMult u e / 2 = q := by
  have hpos := Matrix.walkEdgeMult_pos_iff.mpr he; obtain ⟨q, hq⟩ := heven e
  exact ⟨q, by omega, by omega, by omega⟩

private lemma shape_embedding_prod_le {n p : ℕ} (hp : 1 ≤ p)
    {v : Fin n → Fin n → ℝ} (hv_nn : ∀ i j, 0 ≤ v i j) (hv_symm : ∀ i j, v i j = v j i)
    {K : ℝ} (hK : 0 < K) (hv_le : ∀ i j, v i j ≤ K ^ 2) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    {m : Sym2 (Fin n) → ℕ → ℝ}
    (hm_even : ∀ e k, 1 ≤ k →
      0 ≤ m e (2 * k) ∧ m e (2 * k) ≤ c k * Sym2.lift ⟨v, hv_symm⟩ e * K ^ (2 * k - 2))
    (s : {s : Fin (2 * p) → Fin (2 * p) // IsCanonicalShape s})
    (heven : Matrix.IsEvenWalk (shapeVertexIndex s))
    (φ : Fin (Finset.univ.image s.val).card ↪ Fin n) :
    ∏ e ∈ Matrix.walkEdgeFinset (shapeVertexIndex s),
        m (Sym2.map φ e) (Matrix.walkEdgeMult (shapeVertexIndex s) e) ≤
      (∏ e ∈ Matrix.walkEdgeFinset (shapeVertexIndex s),
        c (Matrix.walkEdgeMult (shapeVertexIndex s) e / 2)) *
      (∏ j : Fin ((Finset.univ.image s.val).card - 1),
        v (φ (shapeParent (by omega) s j))
          (φ ⟨j.val + 1, by have := card_image_pos_of_pos (by omega : 1 ≤ 2 * p) s.val; omega⟩)) *
      K ^ (2 * p - 2 * ((Finset.univ.image s.val).card - 1)) := by
  have hr : 1 ≤ 2 * p := by omega
  let k := (Finset.univ.image s.val).card
  have hk_pos : 1 ≤ k := card_image_pos_of_pos hr s.val
  let d := k - 1
  let E := Matrix.walkEdgeFinset (shapeVertexIndex s)
  let T : Finset (Sym2 (Fin k)) := Finset.univ.image (shapeTreeEdge hr s)
  have hT_sub : T ⊆ E := fun e he ↦
    let ⟨j, _, hj⟩ := Finset.mem_image.mp he; hj ▸ (shapeParent_lt_succ hr s j).2
  have hT_card : T.card = d := by
    rw [Finset.card_image_of_injective _ (shapeTreeEdge_injective hr s),
      Finset.card_univ, Fintype.card_fin]
  have hv_eval_nn (e : Sym2 (Fin n)) : 0 ≤ Sym2.lift ⟨v, hv_symm⟩ e :=
    Sym2.ind (fun i j ↦ hv_nn i j) e
  have hv_eval_le (e : Sym2 (Fin n)) : Sym2.lift ⟨v, hv_symm⟩ e ≤ K ^ 2 :=
    Sym2.ind (fun i j ↦ hv_le i j) e
  have hedge_le (e : Sym2 (Fin k)) (he : e ∈ E) :
      m (Sym2.map φ e) (Matrix.walkEdgeMult (shapeVertexIndex s) e) ≤
        c (Matrix.walkEdgeMult (shapeVertexIndex s) e / 2) *
          Sym2.lift ⟨v, hv_symm⟩ (Sym2.map φ e) *
          K ^ (Matrix.walkEdgeMult (shapeVertexIndex s) e - 2) := by
    obtain ⟨q, hq1, h2q, hdiv⟩ := even_edgeMult_exists heven he
    rw [hdiv, h2q]; exact (hm_even (Sym2.map φ e) q hq1).2
  have hedge_nn (e : Sym2 (Fin k)) (he : e ∈ E) :
      0 ≤ m (Sym2.map φ e) (Matrix.walkEdgeMult (shapeVertexIndex s) e) := by
    obtain ⟨q, hq1, h2q, _⟩ := even_edgeMult_exists heven he
    rw [h2q]; exact (hm_even (Sym2.map φ e) q hq1).1
  calc ∏ e ∈ E, m (Sym2.map φ e) (Matrix.walkEdgeMult (shapeVertexIndex s) e)
      ≤ (∏ e ∈ E, c (Matrix.walkEdgeMult (shapeVertexIndex s) e / 2)) *
          (∏ e ∈ E, Sym2.lift ⟨v, hv_symm⟩ (Sym2.map φ e)) *
          (∏ e ∈ E, K ^ (Matrix.walkEdgeMult (shapeVertexIndex s) e - 2)) := by
        simpa only [Finset.prod_mul_distrib] using Finset.prod_le_prod₀ hedge_nn hedge_le
    _ ≤ (∏ e ∈ E, c (Matrix.walkEdgeMult (shapeVertexIndex s) e / 2)) *
          ((∏ e ∈ T, Sym2.lift ⟨v, hv_symm⟩ (Sym2.map φ e)) * (∏ _e ∈ E \ T, K ^ 2)) *
          (∏ e ∈ E, K ^ (Matrix.walkEdgeMult (shapeVertexIndex s) e - 2)) := by
        have hsplit : ∏ e ∈ E, Sym2.lift ⟨v, hv_symm⟩ (Sym2.map φ e) =
            (∏ e ∈ T, Sym2.lift ⟨v, hv_symm⟩ (Sym2.map φ e)) *
              ∏ e ∈ E \ T, Sym2.lift ⟨v, hv_symm⟩ (Sym2.map φ e) := by
          rw [← Finset.prod_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hT_sub]
        have hmid_le : ∏ e ∈ E, Sym2.lift ⟨v, hv_symm⟩ (Sym2.map φ e) ≤
            (∏ e ∈ T, Sym2.lift ⟨v, hv_symm⟩ (Sym2.map φ e)) * (∏ _e ∈ E \ T, K ^ 2) := by
          rw [hsplit]
          exact mul_le_mul_of_nonneg_left
            (Finset.prod_le_prod₀ (fun _ _ ↦ hv_eval_nn _) fun _ _ ↦ hv_eval_le _)
            (Finset.prod_nonneg fun _ _ ↦ hv_eval_nn _)
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hmid_le (Finset.prod_nonneg fun _ _ ↦ hc _))
          (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hK.le _)
    _ = (∏ e ∈ E, c (Matrix.walkEdgeMult (shapeVertexIndex s) e / 2)) *
          (∏ j : Fin d, v (φ (shapeParent hr s j)) (φ ⟨j.val + 1, by omega⟩)) *
          K ^ (2 * p - 2 * d) := by
        have hT_prod : ∏ e ∈ T, Sym2.lift ⟨v, hv_symm⟩ (Sym2.map φ e) =
            ∏ j : Fin d, v (φ (shapeParent hr s j)) (φ ⟨j.val + 1, by omega⟩) := by
          rw [Finset.prod_image fun _ _ _ _ heq ↦ shapeTreeEdge_injective hr s heq]
          exact Finset.prod_congr rfl fun _ _ ↦ by simp [shapeTreeEdge]
        have hK_sdiff : (∏ _e ∈ E \ T, K ^ 2) = K ^ (2 * (E.card - d)) := by
          rw [Finset.prod_const, Finset.card_sdiff_of_subset hT_sub, hT_card, ← pow_mul]
        have hK_mult : (∏ e ∈ E, K ^ (Matrix.walkEdgeMult (shapeVertexIndex s) e - 2)) =
            K ^ (2 * p - 2 * E.card) := by
          rw [Finset.prod_pow_eq_pow_sum]; congr 1
          have hsum_add :
              (∑ e ∈ E, (Matrix.walkEdgeMult (shapeVertexIndex s) e - 2)) + 2 * E.card = 2 * p := by
            rw [show 2 * E.card = ∑ _e ∈ E, 2 by simp [mul_comm], ← Finset.sum_add_distrib,
              Finset.sum_congr rfl fun e he ↦ Nat.sub_add_cancel
                (let ⟨q, hq1, h2q, _⟩ := even_edgeMult_exists heven he; by omega)]
            exact Matrix.sum_walkEdgeMult (shapeVertexIndex s)
          omega
        have hd_le_E : d ≤ E.card := shape_vertices_sub_one_le_edges hr s
        have hE_le_p : E.card ≤ p := even_shape_edges_le heven
        rw [hT_prod, hK_sdiff, hK_mult, mul_assoc, mul_assoc, ← pow_add,
          show 2 * (E.card - d) + (2 * p - 2 * E.card) = 2 * p - 2 * d by omega]
        ring

/-- **Bandeira–van Handel even-walk moment comparison theorem**: if `v` is a nonnegative symmetric
`n × n` variance profile with row sums at most `σ2` and entries at most `K ^ 2`, `1 ≤ p`,
`p + 1 ≤ M`, and `σ2 / K ^ 2 ≤ M - p`, then for any nonnegativity/comparison moment kernels `m` on
`Sym2 (Fin n)` and `g` on `Sym2 (Fin M)` vanishing at odd multiplicities with
`m e (2 * k) ≤ c k * Sym2.lift ⟨v, hv_symm⟩ e * K ^ (2 * k - 2)` and `c k ≤ g e (2 * k)` for
`1 ≤ k`, the closed-walk moment sum of length `2 * p` over `Fin n` is bounded by
`(n * K ^ (2 * p) / M)` times the closed-walk moment sum over `Fin M`. -/
theorem sum_walk_prod_le_div_card_mul_sum_walk_prod {n M p : ℕ} (hp : 1 ≤ p) (hpM : p + 1 ≤ M)
    {v : Fin n → Fin n → ℝ} (hv_nn : ∀ i j, 0 ≤ v i j) (hv_symm : ∀ i j, v i j = v j i)
    {σ2 K : ℝ} (hσ2 : 0 ≤ σ2) (hK : 0 < K)
    (hrow : ∀ i, ∑ j : Fin n, v i j ≤ σ2) (hv_le : ∀ i j, v i j ≤ K ^ 2)
    (hM : σ2 / K ^ 2 ≤ (M : ℝ) - (p : ℝ)) {c : ℕ → ℝ} (hc : ∀ k, 0 ≤ c k)
    {m : Sym2 (Fin n) → ℕ → ℝ} {g : Sym2 (Fin M) → ℕ → ℝ}
    (hm_odd : ∀ e k, m e (2 * k + 1) = 0) (hg_odd : ∀ e k, g e (2 * k + 1) = 0)
    (hm_even : ∀ e k, 1 ≤ k →
      0 ≤ m e (2 * k) ∧ m e (2 * k) ≤ c k * Sym2.lift ⟨v, hv_symm⟩ e * K ^ (2 * k - 2))
    (hg_even : ∀ e k, 1 ≤ k → c k ≤ g e (2 * k)) :
    ∑ u : Fin (2 * p) → Fin n,
        ∏ e ∈ Matrix.walkEdgeFinset u, m e (Matrix.walkEdgeMult u e) ≤
      (n : ℝ) * K ^ (2 * p) / (M : ℝ) *
        ∑ w : Fin (2 * p) → Fin M,
          ∏ e ∈ Matrix.walkEdgeFinset w, g e (Matrix.walkEdgeMult w e) := by
  have hr : 1 ≤ 2 * p := by omega
  rw [← (walkShapeEquiv (Fin n) (2 * p)).sum_comp, ← (walkShapeEquiv (Fin M) (2 * p)).sum_comp,
    Fintype.sum_sigma, Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_le_sum fun s _ ↦ ?_
  by_cases heven : Matrix.IsEvenWalk (shapeVertexIndex s)
  · let k := (Finset.univ.image s.val).card
    have hk_pos : 1 ≤ k := card_image_pos_of_pos hr s.val
    let d := k - 1
    have hk_eq : k = d + 1 := by omega
    have hd_le_p : d ≤ p := (shape_vertices_sub_one_le_edges hr s).trans (even_shape_edges_le heven)
    let C_s : ℝ := ∏ e ∈ Matrix.walkEdgeFinset (shapeVertexIndex s),
      c (Matrix.walkEdgeMult (shapeVertexIndex s) e / 2)
    have hC_nn : 0 ≤ C_s := Finset.prod_nonneg fun _ _ ↦ hc _
    have hlhs_step :
        (∑ φ : Fin k ↪ Fin n,
          ∏ e ∈ Matrix.walkEdgeFinset (walkShapeEquiv (Fin n) (2 * p) ⟨s, φ⟩),
            m e (Matrix.walkEdgeMult (walkShapeEquiv (Fin n) (2 * p) ⟨s, φ⟩) e)) ≤
        C_s * (n : ℝ) * σ2 ^ d * K ^ (2 * p - 2 * d) := by
      have hterm (φ : Fin k ↪ Fin n) :
          ∏ e ∈ Matrix.walkEdgeFinset (walkShapeEquiv (Fin n) (2 * p) ⟨s, φ⟩),
              m e (Matrix.walkEdgeMult (walkShapeEquiv (Fin n) (2 * p) ⟨s, φ⟩) e) ≤
            C_s * (∏ j : Fin d, v (φ (shapeParent hr s j)) (φ ⟨j.val + 1, by omega⟩)) *
              K ^ (2 * p - 2 * d) := by
        rw [walkShapeEquiv_apply, prod_walkEdgeFinset_comp φ.injective (shapeVertexIndex s) m]
        exact shape_embedding_prod_le hp hv_nn hv_symm hK hv_le hc hm_even s heven φ
      let embToFun : (Fin k ↪ Fin n) ↪ (Fin (d + 1) → Fin n) :=
        ⟨fun φ i ↦ φ ⟨i.val, by omega⟩,
          fun _ _ h ↦ DFunLike.ext _ _ fun i ↦ congrFun h ⟨i.val, by omega⟩⟩
      let par : Fin d → ℕ := fun j ↦ (shapeParent hr s j).val
      have hpar (j : Fin d) : par j < j.val + 1 := (shapeParent_lt_succ hr s j).1
      calc ∑ φ : Fin k ↪ Fin n,
            ∏ e ∈ Matrix.walkEdgeFinset (walkShapeEquiv (Fin n) (2 * p) ⟨s, φ⟩),
              m e (Matrix.walkEdgeMult (walkShapeEquiv (Fin n) (2 * p) ⟨s, φ⟩) e)
          ≤ C_s * K ^ (2 * p - 2 * d) *
              ∑ φ : Fin k ↪ Fin n,
                ∏ j : Fin d, v (φ (shapeParent hr s j)) (φ ⟨j.val + 1, by omega⟩) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum fun φ _ ↦ (hterm φ).trans_eq (by ring)
        _ ≤ C_s * K ^ (2 * p - 2 * d) * ((n : ℝ) * σ2 ^ d) := by
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC_nn (pow_nonneg hK.le _))
            calc ∑ φ : Fin k ↪ Fin n,
                  ∏ j : Fin d, v (φ (shapeParent hr s j)) (φ ⟨j.val + 1, by omega⟩)
                = ∑ φ ∈ Finset.univ.map embToFun,
                    ∏ j : Fin d, v (φ ⟨par j, (hpar j).trans_le (by omega)⟩) (φ j.succ) := by
                  rw [Finset.sum_map]; rfl
              _ ≤ ∑ φ : Fin (d + 1) → Fin n,
                    ∏ j : Fin d, v (φ ⟨par j, (hpar j).trans_le (by omega)⟩) (φ j.succ) :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                    fun _ _ _ ↦ Finset.prod_nonneg fun _ _ ↦ hv_nn _ _
              _ ≤ (n : ℝ) * σ2 ^ d := sum_tree_prod_le hv_nn hσ2 hrow d par hpar
        _ = C_s * (n : ℝ) * σ2 ^ d * K ^ (2 * p - 2 * d) := by ring
    have hrhs_step :
        (M.descFactorial (d + 1) : ℝ) * C_s ≤
          ∑ ψ : Fin k ↪ Fin M,
            ∏ e ∈ Matrix.walkEdgeFinset (walkShapeEquiv (Fin M) (2 * p) ⟨s, ψ⟩),
              g e (Matrix.walkEdgeMult (walkShapeEquiv (Fin M) (2 * p) ⟨s, ψ⟩) e) := by
      have hterm_ge (ψ : Fin k ↪ Fin M) :
          C_s ≤ ∏ e ∈ Matrix.walkEdgeFinset (walkShapeEquiv (Fin M) (2 * p) ⟨s, ψ⟩),
            g e (Matrix.walkEdgeMult (walkShapeEquiv (Fin M) (2 * p) ⟨s, ψ⟩) e) := by
        rw [walkShapeEquiv_apply, prod_walkEdgeFinset_comp ψ.injective (shapeVertexIndex s) g]
        refine Finset.prod_le_prod₀ (fun _ _ ↦ hc _) fun e he ↦ ?_
        obtain ⟨q, hq1, h2q, hdiv⟩ := even_edgeMult_exists heven he
        rw [hdiv, h2q]; exact hg_even (Sym2.map ψ e) q hq1
      have hcard_emb : Fintype.card (Fin k ↪ Fin M) = M.descFactorial (d + 1) := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, hk_eq]
      simpa [hcard_emb] using Finset.sum_le_sum fun ψ (_ : ψ ∈ Finset.univ) ↦ hterm_ge ψ
    have hK2_pos : 0 < K ^ 2 := pow_pos hK 2
    have hpow_sigma : σ2 ^ d * K ^ (2 * p - 2 * d) = (σ2 / K ^ 2) ^ d * K ^ (2 * p) := by
      have hK_split : K ^ (2 * p) = (K ^ 2) ^ d * K ^ (2 * p - 2 * d) := by
        rw [← pow_mul, ← pow_add, show 2 * d + (2 * p - 2 * d) = 2 * p by omega]
      rw [div_pow, hK_split]; field_simp [pow_ne_zero d hK2_pos.ne']
    have hdesc_ineq : (σ2 / K ^ 2) ^ d ≤ (M.descFactorial (d + 1) : ℝ) / (M : ℝ) :=
      pow_le_descFactorial_div (div_nonneg hσ2 hK2_pos.le) hd_le_p hpM hM
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
    calc ∑ φ : Fin k ↪ Fin n,
          ∏ e ∈ Matrix.walkEdgeFinset (walkShapeEquiv (Fin n) (2 * p) ⟨s, φ⟩),
            m e (Matrix.walkEdgeMult (walkShapeEquiv (Fin n) (2 * p) ⟨s, φ⟩) e)
        ≤ (n : ℝ) * K ^ (2 * p) * C_s * (σ2 / K ^ 2) ^ d := by
          refine hlhs_step.trans_eq ?_; rw [mul_assoc (C_s * (n : ℝ)), hpow_sigma]; ring
      _ ≤ (n : ℝ) * K ^ (2 * p) / (M : ℝ) * ((M.descFactorial (d + 1) : ℝ) * C_s) :=
          (mul_le_mul_of_nonneg_left hdesc_ineq (by positivity)).trans_eq (by ring)
      _ ≤ (n : ℝ) * K ^ (2 * p) / (M : ℝ) *
            ∑ ψ : Fin k ↪ Fin M,
              ∏ e ∈ Matrix.walkEdgeFinset (walkShapeEquiv (Fin M) (2 * p) ⟨s, ψ⟩),
                g e (Matrix.walkEdgeMult (walkShapeEquiv (Fin M) (2 * p) ⟨s, ψ⟩) e) :=
          mul_le_mul_of_nonneg_left hrhs_step (by positivity)
  · rw [Finset.sum_eq_zero fun φ _ ↦ shape_walk_prod_eq_zero_of_not_even hm_odd
        (by rwa [walkShapeEquiv_apply, isEvenWalk_comp_iff φ.injective]),
      Finset.sum_eq_zero fun ψ _ ↦ shape_walk_prod_eq_zero_of_not_even hg_odd
        (by rwa [walkShapeEquiv_apply, isEvenWalk_comp_iff ψ.injective]),
      mul_zero]

/-- **Intended-domain non-vacuity witness**: concrete non-degenerate `2 × 2` structured variance
profile (`v i j = 1 / 2`, `σ2 = 1`, `K = 1`) compared against `M = 3` at `p = 1` with unit
comparison constants (`c k = 1`), even moments `m _ (2 * k) = 1 / 2` and `g _ (2 * k) = 1`,
vanishing odd moments, and strictly positive walk sums satisfying all hypotheses of
`ProbabilityTheory.sum_walk_prod_le_div_card_mul_sum_walk_prod`. -/
theorem exists_evenWalkComparison_witness :
    ∃ (v : Fin 2 → Fin 2 → ℝ) (hv_symm : ∀ i j, v i j = v j i)
      (m : Sym2 (Fin 2) → ℕ → ℝ) (g : Sym2 (Fin 3) → ℕ → ℝ),
      (∀ i j, 0 ≤ v i j) ∧
      (∀ i, ∑ j : Fin 2, v i j ≤ 1) ∧
      (∀ i j, v i j ≤ (1 : ℝ) ^ 2) ∧
      (∀ e k, m e (2 * k + 1) = 0) ∧
      (∀ e k, g e (2 * k + 1) = 0) ∧
      (∀ e k, 1 ≤ k → 0 ≤ m e (2 * k) ∧
        m e (2 * k) ≤ 1 * Sym2.lift ⟨v, hv_symm⟩ e * (1 : ℝ) ^ (2 * k - 2)) ∧
      (∀ e k, 1 ≤ k → 1 ≤ g e (2 * k)) ∧
      0 < ∑ u : Fin (2 * 1) → Fin 2,
            ∏ e ∈ Matrix.walkEdgeFinset u, m e (Matrix.walkEdgeMult u e) ∧
      ∑ u : Fin (2 * 1) → Fin 2,
          ∏ e ∈ Matrix.walkEdgeFinset u, m e (Matrix.walkEdgeMult u e) ≤
        (2 : ℝ) * (1 : ℝ) ^ (2 * 1) / (3 : ℝ) *
          ∑ w : Fin (2 * 1) → Fin 3,
            ∏ e ∈ Matrix.walkEdgeFinset w, g e (Matrix.walkEdgeMult w e) := by
  let v : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hv_symm : ∀ i j : Fin 2, v i j = v j i := fun _ _ ↦ rfl
  let m : Sym2 (Fin 2) → ℕ → ℝ := fun _ k ↦ if k % 2 = 0 then 1 / 2 else 0
  let g : Sym2 (Fin 3) → ℕ → ℝ := fun _ k ↦ if k % 2 = 0 then 1 else 0
  have hv_nn : ∀ i j : Fin 2, 0 ≤ v i j := fun _ _ ↦ by norm_num [v]
  have hrow : ∀ i : Fin 2, ∑ j : Fin 2, v i j ≤ 1 := fun _ ↦ by
    rw [Fin.sum_univ_two]; norm_num [v]
  have hv_le : ∀ i j : Fin 2, v i j ≤ (1 : ℝ) ^ 2 := fun _ _ ↦ by norm_num [v]
  have hm_odd : ∀ e k, m e (2 * k + 1) = 0 := fun _ k ↦ by simp [m, Nat.add_mod]
  have hg_odd : ∀ e k, g e (2 * k + 1) = 0 := fun _ k ↦ by simp [g, Nat.add_mod]
  have hm_even : ∀ e k, 1 ≤ k → 0 ≤ m e (2 * k) ∧
      m e (2 * k) ≤ 1 * Sym2.lift ⟨v, hv_symm⟩ e * (1 : ℝ) ^ (2 * k - 2) := fun e k _ ↦ by
    have hv_half : Sym2.lift ⟨v, hv_symm⟩ e = 1 / 2 := Sym2.ind (fun _ _ ↦ rfl) e
    rw [hv_half]; norm_num [m]
  have hg_even : ∀ e k, 1 ≤ k → 1 ≤ g e (2 * k) := fun _ k _ ↦ by simp [g]
  refine ⟨v, hv_symm, m, g, hv_nn, hrow, hv_le, hm_odd, hg_odd, hm_even, hg_even, ?_, ?_⟩
  · have hnn (u : Fin 2 → Fin 2) :
        0 ≤ ∏ e ∈ Matrix.walkEdgeFinset u, m e (Matrix.walkEdgeMult u e) :=
      Finset.prod_nonneg fun _ _ ↦ by dsimp [m]; split_ifs <;> norm_num
    have hsub : Matrix.walkEdgeFinset (fun _ : Fin 2 ↦ (0 : Fin 2)) = {s(0, 0)} := by
      ext e; simp [Matrix.walkEdgeFinset_def, Matrix.walkEdge_def, eq_comm]
    have hmult : Matrix.walkEdgeMult (fun _ : Fin 2 ↦ (0 : Fin 2)) s(0, 0) = 2 := by decide
    have hpos : 0 < ∏ e ∈ Matrix.walkEdgeFinset (fun _ : Fin 2 ↦ (0 : Fin 2)),
        m e (Matrix.walkEdgeMult (fun _ : Fin 2 ↦ (0 : Fin 2)) e) := by
      rw [hsub, Finset.prod_singleton, hmult]; norm_num [m]
    exact lt_of_lt_of_le hpos
      (Finset.single_le_sum (fun u _ ↦ hnn u) (Finset.mem_univ (fun _ : Fin 2 ↦ (0 : Fin 2))))
  · exact sum_walk_prod_le_div_card_mul_sum_walk_prod (n := 2) (M := 3) (p := 1) (c := fun _ ↦ 1)
      le_rfl (by omega) hv_nn hv_symm zero_le_one zero_lt_one hrow hv_le (by norm_num)
      (fun _ ↦ zero_le_one) hm_odd hg_odd hm_even hg_even

end EvenWalkComparison

end ProbabilityTheory

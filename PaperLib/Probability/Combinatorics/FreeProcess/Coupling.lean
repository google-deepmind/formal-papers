module

public import PaperLib.Probability.Combinatorics.FreeProcess.Basic
public import Mathlib.Probability.ProductMeasure
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Combinatorics.SimpleGraph.Measurable.Basic
import TauCeti.Combinatorics.SimpleGraph.Measurable.Realize
import TauCeti.Probability.Distributions.Uniform.Permutation
import TauCeti.Probability.Independence.DisjointBlocks

/-!
# Edge-Permutation and Continuous Arrival-Time Couplings of the $(H, F)$-Free Process

Discrete edge-ordering scan and continuous `Unif(0, 1)` arrival-time probability models of the
$(H, F)$-free random graph process on `SimpleGraph V`, with exact terminal-law equivalence to
`SimpleGraph.freeProcessLaw` and local non-last-arrival inclusion criteria:
1. **Greedy edge-list scan**: `freeProcessGreedyStep`, `freeProcessGreedyScan`, saturation, and
   closed-edge filtering invariance (`freeProcessGreedyScan_filter`).
2. **Edge orderings, prefixes, and accepted chain**: `EdgeOrdering`, `edgeOrderingUniformMeasure`,
   `unconstrainedPrefix` (and hypergeometric disjointness), `freeProcessGreedyPrefix`,
   `freeProcessGreedy`, `freeProcessAcceptedCount`, `freeProcessTerminalCount`, and
   `freeProcessAcceptedGraph` with its step-`i` terminal sandwich.
3. **Continuous arrival-time coupling**: `edgeArrivalMeasure`, `injEdgeArrivalSet`,
   `arrivalEdgeOrdering`, `freeProcessArrival`, and pushforward equivalences to `freeProcessLaw`.
4. **Local non-last-arrival criterion**: `IsLocalGoodEdge`, prefix and terminal inclusion,
   `forbiddenCopyNeighborhood`, and disjoint-neighborhood indicator independence.

## Main declarations

- `SimpleGraph.freeProcessGreedyStep`, `SimpleGraph.freeProcessGreedyScan`,
  `SimpleGraph.isHostSaturated_freeProcessGreedyScan`, `SimpleGraph.freeProcessGreedyScan_filter`,
  `SimpleGraph.EdgeOrdering`, `SimpleGraph.edgeOrderingUniformMeasure`,
  `SimpleGraph.unconstrainedPrefix`,
  `SimpleGraph.edgeOrderingUniformMeasure_real_disjoint_unconstrainedPrefix`,
  `SimpleGraph.freeProcessGreedyPrefix`, `SimpleGraph.freeProcessGreedy`,
  `SimpleGraph.freeProcessAcceptedCount`, `SimpleGraph.freeProcessTerminalCount`,
  `SimpleGraph.freeProcessAcceptedGraph`, `SimpleGraph.freeProcessAcceptedGraph_acceptedCount`,
  `SimpleGraph.strictMonoOn_freeProcessAcceptedGraph`,
  `SimpleGraph.isHostSaturated_freeProcessGreedy`,
  `SimpleGraph.freeProcessTerminalCount_le_add_ncard_openEdgeSet`.
- `SimpleGraph.edgeArrivalMeasure`, `SimpleGraph.iIndepFun_eval_edgeArrivalMeasure`,
  `SimpleGraph.hasLaw_eval_edgeArrivalMeasure`, `SimpleGraph.injEdgeArrivalSet`,
  `SimpleGraph.arrivalEdgeOrdering`, `SimpleGraph.freeProcessArrival`,
  `SimpleGraph.map_freeProcessGreedyScan_edgeOrderingUniformMeasure`,
  `SimpleGraph.map_freeProcessGreedy_edgeOrderingUniformMeasure`,
  `SimpleGraph.map_freeProcessGreedy_perm_uniformOn`, `SimpleGraph.measurable_freeProcessArrival`,
  `SimpleGraph.edgeArrivalMeasure_injEdgeArrivalSet`,
  `SimpleGraph.map_freeProcessArrival_edgeArrivalMeasure`,
  `SimpleGraph.map_freeProcessGreedyPrefix_arrivalEdgeOrdering`.
- `SimpleGraph.IsLocalGoodEdge`, `SimpleGraph.mem_edgeSet_freeProcessArrival_of_isLocalGoodEdge`,
  `SimpleGraph.mem_edgeSet_freeProcessGreedyPrefix_of_isLocalGoodEdge`,
  `SimpleGraph.mem_edgeSet_freeProcessGreedyPrefix_of_isLocalGoodEdge_of_le`,
  `SimpleGraph.forbiddenCopyNeighborhood`, `SimpleGraph.isLocalGoodEdge_congr_on_neighborhood`,
  `SimpleGraph.measurableSet_setOf_isLocalGoodEdge`,
  `SimpleGraph.indepFun_indicator_isLocalGoodEdge_of_disjoint`,
  `SimpleGraph.edgeArrivalMeasure_real_inter_isLocalGoodEdge_of_disjoint`.

## References

* J. Robert Johnson, Trevor Pinto, *The $Q_2$-free process in the hypercube*, arXiv:1804.09029
  (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace SimpleGraph
open MeasureTheory Measure ProbabilityTheory
open scoped ENNReal Finset

/-! ### 1. Greedy edge-list scan and closed-edge filtering invariance -/
section GreedyScan
variable {V W : Type*}
private lemma sup_fromEdgeSet_singleton_le_of_mem {H G : SimpleGraph V} {e : Sym2 V}
    (hGH : G ≤ H) (he : e ∈ H.edgeSet) : G ⊔ fromEdgeSet {e} ≤ H := by
  refine sup_le hGH fun u v huv ↦ ?_
  rw [fromEdgeSet_adj, Set.mem_singleton_iff] at huv; rw [← mem_edgeSet, huv.1]; exact he
section ExplicitScan
variable (H : SimpleGraph V) (F : SimpleGraph W)

/-- Single greedy step of the $(H, F)$-free process on a candidate edge `e : Sym2 V`. -/
noncomputable def freeProcessGreedyStep (G : SimpleGraph V) (e : Sym2 V) : SimpleGraph V :=
  by classical exact if e ∈ H.openEdgeSet F G then G ⊔ fromEdgeSet {e} else G
theorem freeProcessGreedyStep_def (G : SimpleGraph V) (e : Sym2 V) :
    H.freeProcessGreedyStep F G e =
      @ite _ (e ∈ H.openEdgeSet F G) (Classical.propDecidable _) (G ⊔ fromEdgeSet {e}) G := rfl

/-- Greedy scan of the $(H, F)$-free process from `G₀` along an ordered list `l : List (Sym2 V)`. -/
noncomputable def freeProcessGreedyScan (G₀ : SimpleGraph V) (l : List (Sym2 V)) : SimpleGraph V :=
  l.foldl (H.freeProcessGreedyStep F) G₀
theorem freeProcessGreedyScan_def (G₀ : SimpleGraph V) (l : List (Sym2 V)) :
    H.freeProcessGreedyScan F G₀ l = l.foldl (H.freeProcessGreedyStep F) G₀ := rfl
@[simp, grind =] theorem freeProcessGreedyScan_nil (G₀ : SimpleGraph V) :
    H.freeProcessGreedyScan F G₀ [] = G₀ := rfl
@[simp, grind =] theorem freeProcessGreedyScan_cons (G₀ : SimpleGraph V) (e : Sym2 V)
    (l : List (Sym2 V)) : H.freeProcessGreedyScan F G₀ (e :: l) =
      H.freeProcessGreedyScan F (H.freeProcessGreedyStep F G₀ e) l := rfl

/-- Concatenation identity for `SimpleGraph.freeProcessGreedyScan`. -/
theorem freeProcessGreedyScan_append (G₀ : SimpleGraph V) (l₁ l₂ : List (Sym2 V)) :
    H.freeProcessGreedyScan F G₀ (l₁ ++ l₂) =
      H.freeProcessGreedyScan F (H.freeProcessGreedyScan F G₀ l₁) l₂ := by
  simp only [freeProcessGreedyScan_def, List.foldl_append]
end ExplicitScan

/-- When `e ∈ H.openEdgeSet F G`, `freeProcessGreedyStep` adjoins `e` to `G`. -/
theorem freeProcessGreedyStep_of_mem {H : SimpleGraph V} {F : SimpleGraph W} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∈ H.openEdgeSet F G) :
    H.freeProcessGreedyStep F G e = G ⊔ fromEdgeSet {e} := by
  rw [freeProcessGreedyStep_def, ite_eq_left he]

/-- When `e ∉ H.openEdgeSet F G`, `freeProcessGreedyStep` leaves `G` unchanged. -/
theorem freeProcessGreedyStep_of_notMem {H : SimpleGraph V} {F : SimpleGraph W} {G : SimpleGraph V}
    {e : Sym2 V} (he : e ∉ H.openEdgeSet F G) : H.freeProcessGreedyStep F G e = G := by
  rw [freeProcessGreedyStep_def, ite_eq_right he]

/-- `freeProcessGreedyStep` preserves the host subgraph bound `G ≤ H`. -/
theorem freeProcessGreedyStep_le {H : SimpleGraph V} (F : SimpleGraph W) {G : SimpleGraph V}
    (hGH : G ≤ H) (e : Sym2 V) : H.freeProcessGreedyStep F G e ≤ H := by
  by_cases he : e ∈ H.openEdgeSet F G
  · rw [freeProcessGreedyStep_of_mem he]
    exact sup_fromEdgeSet_singleton_le_of_mem hGH (H.openEdgeSet_subset_edgeSet F G he)
  · rw [freeProcessGreedyStep_of_notMem he]; exact hGH

/-- `freeProcessGreedyStep` preserves `F`-freeness. -/
theorem free_freeProcessGreedyStep (H : SimpleGraph V) {F : SimpleGraph W} {G : SimpleGraph V}
    (hFree : F.Free G) (e : Sym2 V) : F.Free (H.freeProcessGreedyStep F G e) := by
  by_cases he : e ∈ H.openEdgeSet F G
  · rw [freeProcessGreedyStep_of_mem he]; exact (mem_openEdgeSet.mp he).2.2
  · rw [freeProcessGreedyStep_of_notMem he]; exact hFree

/-- `freeProcessGreedyScan` preserves `G₀ ≤ H`. -/
theorem freeProcessGreedyScan_le {H : SimpleGraph V} (F : SimpleGraph W) {G₀ : SimpleGraph V}
    (hGH : G₀ ≤ H) (l : List (Sym2 V)) : H.freeProcessGreedyScan F G₀ l ≤ H := by
  induction l generalizing G₀ with
  | nil => exact hGH
  | cons e _ ih => exact ih (H.freeProcessGreedyStep_le F hGH e)

/-- `freeProcessGreedyScan` preserves `F`-freeness of `G₀`. -/
theorem free_freeProcessGreedyScan (H : SimpleGraph V) {F : SimpleGraph W} {G₀ : SimpleGraph V}
    (hFree : F.Free G₀) (l : List (Sym2 V)) : F.Free (H.freeProcessGreedyScan F G₀ l) := by
  induction l generalizing G₀ with
  | nil => exact hFree
  | cons e _ ih => exact ih (H.free_freeProcessGreedyStep hFree e)
section ExplicitScanLemmas
variable (H : SimpleGraph V) (F : SimpleGraph W)

/-- `freeProcessGreedyStep` is inflationary (`G ≤ H.freeProcessGreedyStep F G e`). -/
theorem le_freeProcessGreedyStep (G : SimpleGraph V) (e : Sym2 V) :
    G ≤ H.freeProcessGreedyStep F G e := by
  by_cases he : e ∈ H.openEdgeSet F G
  · rw [freeProcessGreedyStep_of_mem he]; exact le_sup_left
  · rw [freeProcessGreedyStep_of_notMem he]
private lemma edgeSet_freeProcessGreedyStep_subset_insert (G : SimpleGraph V) (e : Sym2 V) :
    (H.freeProcessGreedyStep F G e).edgeSet ⊆ insert e G.edgeSet := by
  by_cases he : e ∈ H.openEdgeSet F G
  · rw [freeProcessGreedyStep_of_mem he,
      edgeSet_sup_fromEdgeSet_of_mem_diff (H.openEdgeSet_subset_diff_edgeSet F G he)]
  · rw [freeProcessGreedyStep_of_notMem he]; exact Set.subset_insert e G.edgeSet
private lemma edgeSet_freeProcessGreedyStep_subset_union_openEdgeSet (G : SimpleGraph V)
    (e : Sym2 V) : (H.freeProcessGreedyStep F G e).edgeSet ⊆ G.edgeSet ∪ H.openEdgeSet F G := by
  by_cases he : e ∈ H.openEdgeSet F G
  · rw [freeProcessGreedyStep_of_mem he,
      edgeSet_sup_fromEdgeSet_of_mem_diff (H.openEdgeSet_subset_diff_edgeSet F G he)]
    exact Set.insert_subset (Or.inr he) Set.subset_union_left
  · rw [freeProcessGreedyStep_of_notMem he]; exact Set.subset_union_left

/-- `freeProcessGreedyScan` contains its initial graph `G₀`. -/
theorem le_freeProcessGreedyScan (G₀ : SimpleGraph V) (l : List (Sym2 V)) :
    G₀ ≤ H.freeProcessGreedyScan F G₀ l := by
  induction l generalizing G₀ with
  | nil => exact le_rfl
  | cons e _ ih => exact (H.le_freeProcessGreedyStep F G₀ e).trans (ih _)
private lemma edgeSet_freeProcessGreedyScan_subset_list (G₀ : SimpleGraph V) (l : List (Sym2 V)) :
    (H.freeProcessGreedyScan F G₀ l).edgeSet ⊆ G₀.edgeSet ∪ {e | e ∈ l} := by
  induction l generalizing G₀ with
  | nil => simp
  | cons e _ ih =>
    refine (ih (H.freeProcessGreedyStep F G₀ e)).trans fun _ hx ↦ hx.elim
      (fun h ↦ (H.edgeSet_freeProcessGreedyStep_subset_insert F G₀ e h).elim
        (fun hxe ↦ hxe ▸ Or.inr List.mem_cons_self) Or.inl) (Or.inr ∘ List.mem_cons_of_mem e)
private lemma edgeSet_freeProcessGreedyScan_subset_union_openEdgeSet (G₀ : SimpleGraph V)
    (l : List (Sym2 V)) :
    (H.freeProcessGreedyScan F G₀ l).edgeSet ⊆ G₀.edgeSet ∪ H.openEdgeSet F G₀ := by
  induction l generalizing G₀ with
  | nil => exact Set.subset_union_left
  | cons e _ ih =>
    refine (ih (H.freeProcessGreedyStep F G₀ e)).trans fun _ hx ↦ hx.elim
      (fun h ↦ H.edgeSet_freeProcessGreedyStep_subset_union_openEdgeSet F G₀ e h)
      (fun h ↦ Or.inr (openEdgeSet_anti_of_le (H.le_freeProcessGreedyStep F G₀ e) h).1)
end ExplicitScanLemmas

/-- If every open edge over `G₀` appears in `l`, `freeProcessGreedyScan` leaves no open edges. -/
theorem openEdgeSet_freeProcessGreedyScan_eq_empty {H : SimpleGraph V} {F : SimpleGraph W}
    {G₀ : SimpleGraph V} {l : List (Sym2 V)} (hl : H.openEdgeSet F G₀ ⊆ {e | e ∈ l}) :
    H.openEdgeSet F (H.freeProcessGreedyScan F G₀ l) = ∅ := by
  induction l generalizing G₀ with
  | nil => simpa only [freeProcessGreedyScan_nil] using Set.eq_empty_of_subset hl (by ext; simp)
  | cons e _ ih =>
    rw [freeProcessGreedyScan_cons]; refine ih fun x hx ↦ ?_
    have hx' := openEdgeSet_anti_of_le (H.le_freeProcessGreedyStep F G₀ e) hx
    rcases List.mem_cons.mp (hl hx'.1) with rfl | hxl
    · rw [freeProcessGreedyStep_of_mem hx'.1,
        edgeSet_sup_fromEdgeSet_of_mem_diff (H.openEdgeSet_subset_diff_edgeSet F G₀ hx'.1)] at hx'
      exact (hx'.2 (Set.mem_insert x G₀.edgeSet)).elim
    · exact hxl

/-- Scanning any list `l` covering `H.openEdgeSet F G₀` from `F`-free `G₀ ≤ H` yields saturation. -/
theorem isHostSaturated_freeProcessGreedyScan {H : SimpleGraph V} {F : SimpleGraph W}
    {G₀ : SimpleGraph V} {l : List (Sym2 V)} (hGH : G₀ ≤ H) (hFree : F.Free G₀)
    (hl : H.openEdgeSet F G₀ ⊆ {e | e ∈ l}) :
    H.IsHostSaturated F (H.freeProcessGreedyScan F G₀ l) :=
  ⟨H.freeProcessGreedyScan_le F hGH l, H.free_freeProcessGreedyScan hFree l,
    openEdgeSet_freeProcessGreedyScan_eq_empty hl⟩

/-- Closed-edge filtering invariance of `SimpleGraph.freeProcessGreedyScan`. -/
theorem freeProcessGreedyScan_filter {H : SimpleGraph V} {F : SimpleGraph W} {G₀ : SimpleGraph V}
    {l : List (Sym2 V)} {p : Sym2 V → Bool} (hp : H.openEdgeSet F G₀ ⊆ {e | p e = true}) :
    H.freeProcessGreedyScan F G₀ (l.filter p) = H.freeProcessGreedyScan F G₀ l := by
  induction l generalizing G₀ with
  | nil => rfl
  | cons e _ ih =>
    cases hpe : p e
    · rw [List.filter_cons_of_neg (Bool.eq_false_iff.mp hpe), freeProcessGreedyScan_cons,
        freeProcessGreedyStep_of_notMem fun he ↦ by have := hp he; simp [hpe] at this]
      exact ih hp
    · rw [List.filter_cons_of_pos hpe, freeProcessGreedyScan_cons]
      exact ih fun _ hx ↦ hp (openEdgeSet_anti_of_le (H.le_freeProcessGreedyStep F G₀ e) hx).1
end GreedyScan

/-! ### 2. Bijective edge orderings, prefixes, and strictly nested accepted chain -/

/-- A bijective enumeration `Fin S.ncard ≃ S` of a set of candidate edges `S : Set (Sym2 V)`. -/
structure EdgeOrdering {V : Type*} (S : Set (Sym2 V)) extends Fin S.ncard ≃ S
namespace EdgeOrdering
section ExplicitSet
variable {V : Type*} (S : Set (Sym2 V))
/-- Coercion of `EdgeOrdering S` to `Fin S.ncard → S`. -/
instance instCoeFun : CoeFun (EdgeOrdering S) (fun _ ↦ Fin S.ncard → S) := ⟨fun π ↦ π.toEquiv⟩
/-- Canonical equivalence between `EdgeOrdering S` and `Fin S.ncard ≃ S`. -/
def equivFinEquiv : EdgeOrdering S ≃ (Fin S.ncard ≃ S) :=
  ⟨fun π ↦ π.toEquiv, fun e ↦ ⟨e⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
/-- Discrete measurable space on `EdgeOrdering S`. -/
instance instMeasurableSpace : MeasurableSpace (EdgeOrdering S) := ⊤
/-- Singleton sets in `EdgeOrdering S` are measurable. -/
instance instMeasurableSingletonClass : MeasurableSingletonClass (EdgeOrdering S) :=
  ⟨fun _ ↦ trivial⟩
/-- `EdgeOrdering S` is always finite since its domain `Fin S.ncard` is finite. -/
instance instFinite : Finite (EdgeOrdering S) :=
  Finite.of_equiv (Fin S.ncard ≃ S) (equivFinEquiv S).symm
/-- Left action of `Equiv.Perm S` on `EdgeOrdering S` by post-composition (`σ • π = σ ∘ π`). -/
instance instMulActionPerm : MulAction (Equiv.Perm S) (EdgeOrdering S) where
  smul σ π := ⟨π.toEquiv.trans σ⟩
  one_smul := fun ⟨_⟩ ↦ rfl
  mul_smul := fun _ _ ⟨_⟩ ↦ rfl
end ExplicitSet
section ImplicitSet
variable {V : Type*} {S : Set (Sym2 V)}

@[ext] theorem ext {π₁ π₂ : EdgeOrdering S} (h : ∀ k, π₁ k = π₂ k) : π₁ = π₂ := by
  cases π₁; cases π₂; congr 1; exact Equiv.ext h
@[simp, grind =] theorem coe_mk (e : Fin S.ncard ≃ S) (k : Fin S.ncard) :
    (⟨e⟩ : EdgeOrdering S) k = e k := rfl
@[simp, grind =] theorem equivFinEquiv_apply (π : EdgeOrdering S) :
    equivFinEquiv S π = π.toEquiv := rfl
@[simp, grind =] theorem equivFinEquiv_symm_apply (e : Fin S.ncard ≃ S) :
    (equivFinEquiv S).symm e = ⟨e⟩ := rfl

/-- Inverse bijection `S ≃ Fin S.ncard` assigning to each `e : S` its index in `π`. -/
def symm (π : EdgeOrdering S) : S ≃ Fin S.ncard := π.toEquiv.symm
@[simp, grind =] theorem symm_apply_apply (π : EdgeOrdering S) (k : Fin S.ncard) :
    π.symm (π k) = k := π.toEquiv.symm_apply_apply k
@[simp, grind =] theorem apply_symm_apply (π : EdgeOrdering S) (e : S) : π (π.symm e) = e :=
  π.toEquiv.apply_symm_apply e

/-- Every `π : EdgeOrdering S` is injective. -/
theorem injective (π : EdgeOrdering S) : Function.Injective π := π.toEquiv.injective

/-- Every `π : EdgeOrdering S` is surjective. -/
theorem surjective (π : EdgeOrdering S) : Function.Surjective π := π.toEquiv.surjective

/-- Every finite set `S : Set (Sym2 V)` admits at least one `EdgeOrdering S`. -/
theorem nonempty_of_finite (hS : S.Finite) : Nonempty (EdgeOrdering S) := by
  have : Finite S := hS.to_subtype
  exact ⟨⟨(finCongr (Nat.card_coe_set_eq S).symm).trans (Finite.equivFin S).symm⟩⟩
@[simp, grind =] theorem smul_apply (σ : Equiv.Perm S) (π : EdgeOrdering S) (k : Fin S.ncard) :
    (σ • π) k = σ (π k) := rfl

/-- Ordered candidate edge list `[π 0, ..., π (S.ncard - 1)]` induced by `π : EdgeOrdering S`. -/
noncomputable def edgeList (π : EdgeOrdering S) : List (Sym2 V) := List.ofFn fun k ↦ (π k).val
theorem edgeList_def (π : EdgeOrdering S) : π.edgeList = List.ofFn fun k ↦ (π k).val := rfl
@[simp, grind =] theorem length_edgeList (π : EdgeOrdering S) : π.edgeList.length = S.ncard :=
  List.length_ofFn

/-- `π.edgeList` has no duplicate entries. -/
theorem nodup_edgeList (π : EdgeOrdering S) : π.edgeList.Nodup :=
  List.nodup_ofFn.mpr (fun _ _ h ↦ π.injective (Subtype.ext h))
@[simp, grind =] theorem mem_edgeList_iff (π : EdgeOrdering S) {e : Sym2 V} :
    e ∈ π.edgeList ↔ e ∈ S := by
  rw [edgeList_def, List.mem_ofFn]
  exact ⟨fun ⟨k, hk⟩ ↦ hk ▸ (π k).property, fun he ↦ ⟨π.symm ⟨e, he⟩, by simp⟩⟩
end ImplicitSet

/-- When `S` is finite, `EdgeOrdering S` is nonempty. -/
instance instNonempty {V : Type*} (S : Set (Sym2 V)) [Finite S] : Nonempty (EdgeOrdering S) :=
  nonempty_of_finite (Set.toFinite S)

/-- `Equiv.Perm S` acts transitively on `EdgeOrdering S`. -/
instance instIsPretransitivePerm {V : Type*} (S : Set (Sym2 V)) :
    MulAction.IsPretransitive (Equiv.Perm S) (EdgeOrdering S) :=
  ⟨fun π₁ π₂ ↦ ⟨π₁.symm.trans π₂.toEquiv, by ext k; simp [symm]⟩⟩
end EdgeOrdering

/-- Uniform probability measure on `EdgeOrdering S`. -/
noncomputable def edgeOrderingUniformMeasure {V : Type*} (S : Set (Sym2 V)) :
    Measure (EdgeOrdering S) := ProbabilityTheory.uniformOn Set.univ
theorem edgeOrderingUniformMeasure_def {V : Type*} (S : Set (Sym2 V)) :
    edgeOrderingUniformMeasure S = ProbabilityTheory.uniformOn Set.univ := rfl

/-- When `S : Set (Sym2 V)` is finite, `edgeOrderingUniformMeasure S` is a probability measure. -/
theorem isProbabilityMeasure_edgeOrderingUniformMeasure {V : Type*} {S : Set (Sym2 V)}
    (hS : S.Finite) : IsProbabilityMeasure (edgeOrderingUniformMeasure S) := by
  have : Finite S := hS.to_subtype
  have : Nonempty (EdgeOrdering S) := EdgeOrdering.nonempty_of_finite hS
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty

/-- Typeclass synthesis of `IsProbabilityMeasure (edgeOrderingUniformMeasure S)` on finite `S`. -/
instance instIsProbabilityMeasureEdgeOrderingUniformMeasure {V : Type*} (S : Set (Sym2 V))
    [Finite S] : IsProbabilityMeasure (edgeOrderingUniformMeasure S) :=
  isProbabilityMeasure_edgeOrderingUniformMeasure (Set.toFinite S)
section UnconstrainedPrefix
variable {V : Type*} (H : SimpleGraph V) (π : EdgeOrdering H.edgeSet)

/-- Unconstrained prefix graph `H_π(j)` formed by the first `j` edges of `H` along `π`. -/
def unconstrainedPrefix (j : ℕ) : SimpleGraph V :=
  fromEdgeSet {e | ∃ k : Fin H.edgeSet.ncard, (k : ℕ) < j ∧ (π k).val = e}
theorem unconstrainedPrefix_def (j : ℕ) : H.unconstrainedPrefix π j =
    fromEdgeSet {e | ∃ k : Fin H.edgeSet.ncard, (k : ℕ) < j ∧ (π k).val = e} := rfl
@[simp, grind =] theorem unconstrainedPrefix_zero : H.unconstrainedPrefix π 0 = ⊥ := by
  have hempty : {e | ∃ k : Fin H.edgeSet.ncard, (k : ℕ) < 0 ∧ (π k).val = e} = ∅ := by ext e; simp
  rw [unconstrainedPrefix_def, hempty, fromEdgeSet_empty]

/-- Every unconstrained prefix `H.unconstrainedPrefix π j` is a subgraph of `H`. -/
theorem unconstrainedPrefix_le (j : ℕ) : H.unconstrainedPrefix π j ≤ H := by
  rw [unconstrainedPrefix_def]; intro u v huv; rw [fromEdgeSet_adj] at huv
  rcases huv.1 with ⟨k, _, hke⟩; rw [← mem_edgeSet, ← hke]; exact (π k).property

/-- Exact edge set of `H.unconstrainedPrefix π j`. -/
theorem edgeSet_unconstrainedPrefix (j : ℕ) : (H.unconstrainedPrefix π j).edgeSet =
    {e | ∃ k : Fin H.edgeSet.ncard, (k : ℕ) < j ∧ (π k).val = e} := by
  rw [unconstrainedPrefix_def, edgeSet_fromEdgeSet, sdiff_eq_left]
  exact Set.disjoint_left.mpr fun _ ⟨k, _, h⟩ ↦ h ▸ H.not_isDiag_of_mem_edgeSet (π k).property

/-- `H.unconstrainedPrefix π` is monotone in the prefix length `j`. -/
theorem unconstrainedPrefix_mono : Monotone (H.unconstrainedPrefix π) := fun _ _ hj ↦ by
  rw [← edgeSet_subset_edgeSet, edgeSet_unconstrainedPrefix, edgeSet_unconstrainedPrefix]
  exact fun _ ⟨k, hk, hke⟩ ↦ ⟨k, hk.trans_le hj, hke⟩

/-- The unconstrained prefix `H.unconstrainedPrefix π j` has `min j H.edgeSet.ncard` edges. -/
@[simp, grind =] theorem ncard_edgeSet_unconstrainedPrefix (j : ℕ) :
    (H.unconstrainedPrefix π j).edgeSet.ncard = min j H.edgeSet.ncard := by
  rw [edgeSet_unconstrainedPrefix, show {e | ∃ k : Fin H.edgeSet.ncard, (k : ℕ) < j ∧
    (π k).val = e} =
    (fun k : Fin H.edgeSet.ncard ↦ (π k).val) '' {k : Fin H.edgeSet.ncard | (k : ℕ) < j} by
      ext e; simp, Set.ncard_image_of_injective _ (fun _ _ h ↦ π.injective (Subtype.ext h))]
  let eFin : Fin (min j H.edgeSet.ncard) ≃ {k : Fin H.edgeSet.ncard | (k : ℕ) < j} :=
    ⟨fun i ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt (min_le_right _ _)⟩,
      lt_of_lt_of_le i.isLt (min_le_left _ _)⟩,
     fun k ↦ ⟨k.val.val, lt_min k.property k.val.isLt⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Nat.card_coe_set_eq, Nat.card_congr eFin.symm, Nat.card_fin]
end UnconstrainedPrefix

/-- Once `H.edgeSet.ncard ≤ j`, `H.unconstrainedPrefix π j` equals `H`. -/
theorem unconstrainedPrefix_of_ge {V : Type*} {H : SimpleGraph V} (π : EdgeOrdering H.edgeSet)
    {j : ℕ} (hj : H.edgeSet.ncard ≤ j) : H.unconstrainedPrefix π j = H := by
  rw [← edgeSet_inj, edgeSet_unconstrainedPrefix]; ext e
  exact ⟨fun ⟨k, _, hke⟩ ↦ hke ▸ (π k).property,
    fun he ↦ ⟨π.symm ⟨e, he⟩, (π.symm ⟨e, he⟩).isLt.trans_le hj, by simp⟩⟩
section GreedyChain
variable {V W : Type*}
private lemma finite_edgeSet_of_edgeOrdering {H : SimpleGraph V} (π : EdgeOrdering H.edgeSet) :
    H.edgeSet.Finite :=
  @Set.toFinite _ H.edgeSet (Finite.of_equiv (Fin H.edgeSet.ncard) π.toEquiv)
section ExplicitChain
variable (H : SimpleGraph V) (F : SimpleGraph W) (π : EdgeOrdering H.edgeSet)

/-- Greedy prefix graph `G^{(j)}(π)` obtained after inspecting the first `j` edges of `π`. -/
noncomputable def freeProcessGreedyPrefix (j : ℕ) : SimpleGraph V :=
  H.freeProcessGreedyScan F ⊥ (π.edgeList.take j)
theorem freeProcessGreedyPrefix_def (j : ℕ) :
    H.freeProcessGreedyPrefix F π j = H.freeProcessGreedyScan F ⊥ (π.edgeList.take j) := rfl
@[simp, grind =] theorem freeProcessGreedyPrefix_zero : H.freeProcessGreedyPrefix F π 0 = ⊥ := by
  simp [freeProcessGreedyPrefix_def]

/-- One-step recursion for `freeProcessGreedyPrefix` at index `k : Fin H.edgeSet.ncard`. -/
theorem freeProcessGreedyPrefix_succ (k : Fin H.edgeSet.ncard) :
    H.freeProcessGreedyPrefix F π ((k : ℕ) + 1) =
      H.freeProcessGreedyStep F (H.freeProcessGreedyPrefix F π k) (π k).val := by
  have hlt : (k : ℕ) < π.edgeList.length := by simp
  rw [freeProcessGreedyPrefix_def, List.take_add_one, List.getElem?_eq_getElem hlt,
    Option.toList_some, show π.edgeList[k.val]'hlt = (π k).val by simp [EdgeOrdering.edgeList_def],
    freeProcessGreedyScan_append, ← freeProcessGreedyPrefix_def, freeProcessGreedyScan_cons,
    freeProcessGreedyScan_nil]

/-- Terminal greedy graph `G_greedy(π)` obtained after scanning `π.edgeList` from `⊥`. -/
noncomputable def freeProcessGreedy : SimpleGraph V := H.freeProcessGreedyScan F ⊥ π.edgeList
theorem freeProcessGreedy_def :
    H.freeProcessGreedy F π = H.freeProcessGreedyScan F ⊥ π.edgeList := rfl

/-- Once `H.edgeSet.ncard ≤ j`, `H.freeProcessGreedyPrefix F π j = H.freeProcessGreedy F π`. -/
theorem freeProcessGreedyPrefix_of_ge {j : ℕ} (hj : H.edgeSet.ncard ≤ j) :
    H.freeProcessGreedyPrefix F π j = H.freeProcessGreedy F π := by
  rw [freeProcessGreedyPrefix_def, freeProcessGreedy_def,
    List.take_of_length_le (by simpa using hj)]
@[simp, grind =] theorem freeProcessGreedyPrefix_ncard :
    H.freeProcessGreedyPrefix F π H.edgeSet.ncard = H.freeProcessGreedy F π :=
  H.freeProcessGreedyPrefix_of_ge F π le_rfl

/-- `H.freeProcessGreedyPrefix F π` is monotone in `j`. -/
theorem freeProcessGreedyPrefix_mono : Monotone (H.freeProcessGreedyPrefix F π) := fun _ _ hj ↦ by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [freeProcessGreedyPrefix_def, freeProcessGreedyPrefix_def, List.take_add,
    freeProcessGreedyScan_append]; exact H.le_freeProcessGreedyScan F _ _

/-- Every greedy prefix `H.freeProcessGreedyPrefix F π j` is contained in
`H.unconstrainedPrefix π j`. -/
theorem freeProcessGreedyPrefix_le_unconstrainedPrefix (j : ℕ) :
    H.freeProcessGreedyPrefix F π j ≤ H.unconstrainedPrefix π j := by
  rw [← edgeSet_subset_edgeSet, edgeSet_unconstrainedPrefix, freeProcessGreedyPrefix_def]
  refine (H.edgeSet_freeProcessGreedyScan_subset_list F ⊥ (π.edgeList.take j)).trans ?_
  rintro e (he | he)
  · simp at he
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp (Set.mem_ofPred_eq.mp he)
    have hi' : i < min j H.edgeSet.ncard := by
      simpa only [List.length_take, EdgeOrdering.length_edgeList] using hi
    refine ⟨⟨i, lt_of_lt_of_le hi' (min_le_right _ _)⟩, lt_of_lt_of_le hi' (min_le_left _ _), ?_⟩
    simp [EdgeOrdering.edgeList_def]

/-- Every greedy prefix `H.freeProcessGreedyPrefix F π j` is a subgraph of `H`. -/
theorem freeProcessGreedyPrefix_le (j : ℕ) : H.freeProcessGreedyPrefix F π j ≤ H :=
  (H.freeProcessGreedyPrefix_le_unconstrainedPrefix F π j).trans (H.unconstrainedPrefix_le π j)

/-- `H.freeProcessGreedy F π` is a subgraph of `H`. -/
theorem freeProcessGreedy_le : H.freeProcessGreedy F π ≤ H :=
  H.freeProcessGreedyScan_le F bot_le π.edgeList
@[simp, grind =] theorem openEdgeSet_freeProcessGreedy_eq_empty :
    H.openEdgeSet F (H.freeProcessGreedy F π) = ∅ :=
  openEdgeSet_freeProcessGreedyScan_eq_empty fun _ he ↦
    (π.mem_edgeList_iff).mpr (H.openEdgeSet_subset_edgeSet F ⊥ he)

/-- Number of accepted edges `i_π(j)` among the first `j` edges of `π`. -/
noncomputable def freeProcessAcceptedCount (j : ℕ) : ℕ :=
  (H.freeProcessGreedyPrefix F π j).edgeSet.ncard
theorem freeProcessAcceptedCount_def (j : ℕ) :
    H.freeProcessAcceptedCount F π j = (H.freeProcessGreedyPrefix F π j).edgeSet.ncard := rfl
@[simp, grind =] theorem freeProcessAcceptedCount_zero : H.freeProcessAcceptedCount F π 0 = 0 := by
  simp [freeProcessAcceptedCount_def]

/-- Total number of accepted edges `M(π)` in `H.freeProcessGreedy F π`. -/
noncomputable def freeProcessTerminalCount : ℕ := (H.freeProcessGreedy F π).edgeSet.ncard
theorem freeProcessTerminalCount_def :
    H.freeProcessTerminalCount F π = (H.freeProcessGreedy F π).edgeSet.ncard := rfl

/-- Once `H.edgeSet.ncard ≤ j`, `freeProcessAcceptedCount` equals `freeProcessTerminalCount`. -/
theorem freeProcessAcceptedCount_of_ge {j : ℕ} (hj : H.edgeSet.ncard ≤ j) :
    H.freeProcessAcceptedCount F π j = H.freeProcessTerminalCount F π := by
  rw [freeProcessAcceptedCount_def, freeProcessGreedyPrefix_of_ge H F π hj,
    freeProcessTerminalCount_def]
@[simp, grind =] theorem freeProcessAcceptedCount_ncard :
    H.freeProcessAcceptedCount F π H.edgeSet.ncard = H.freeProcessTerminalCount F π :=
  H.freeProcessAcceptedCount_of_ge F π le_rfl

/-- Strictly nested accepted subgraph chain `G_i(π)` along `π : EdgeOrdering H.edgeSet`. -/
noncomputable def freeProcessAcceptedGraph (i : ℕ) : SimpleGraph V := by
  classical
  exact if h : ∃ j, H.freeProcessAcceptedCount F π j = i then
    H.freeProcessGreedyPrefix F π (Nat.find h) else H.freeProcessGreedy F π
theorem freeProcessAcceptedGraph_def (i : ℕ) : H.freeProcessAcceptedGraph F π i =
    @dite _ (∃ j, H.freeProcessAcceptedCount F π j = i) (Classical.propDecidable _)
      (fun h ↦ H.freeProcessGreedyPrefix F π (Nat.find h)) (fun _ ↦ H.freeProcessGreedy F π) := rfl

/-- `H.freeProcessAcceptedCount F π` is monotone in `j`. -/
theorem freeProcessAcceptedCount_mono : Monotone (H.freeProcessAcceptedCount F π) := fun _ j₂ hj ↦
  Set.ncard_le_ncard (edgeSet_mono (H.freeProcessGreedyPrefix_mono F π hj))
    ((finite_edgeSet_of_edgeOrdering π).subset (edgeSet_mono (H.freeProcessGreedyPrefix_le F π j₂)))

/-- For every `j`, `H.freeProcessAcceptedCount F π j ≤ H.freeProcessTerminalCount F π`. -/
theorem freeProcessAcceptedCount_le_terminalCount (j : ℕ) :
    H.freeProcessAcceptedCount F π j ≤ H.freeProcessTerminalCount F π := by
  rcases le_total j H.edgeSet.ncard with hj | hj
  · rw [← freeProcessAcceptedCount_ncard]; exact H.freeProcessAcceptedCount_mono F π hj
  · rw [freeProcessAcceptedCount_of_ge H F π hj]
private lemma freeProcessAcceptedCount_succ_le (j : ℕ) :
    H.freeProcessAcceptedCount F π (j + 1) ≤ H.freeProcessAcceptedCount F π j + 1 := by
  by_cases hj : j < H.edgeSet.ncard
  · let k : Fin H.edgeSet.ncard := ⟨j, hj⟩
    change (H.freeProcessGreedyPrefix F π ((k : ℕ) + 1)).edgeSet.ncard ≤
      (H.freeProcessGreedyPrefix F π k).edgeSet.ncard + 1
    rw [freeProcessGreedyPrefix_succ]
    refine (Set.ncard_le_ncard (H.edgeSet_freeProcessGreedyStep_subset_insert F _ _) ?_).trans
      (Set.ncard_insert_le _ _)
    exact ((finite_edgeSet_of_edgeOrdering π).subset
      (edgeSet_mono (H.freeProcessGreedyPrefix_le F π k))).insert _
  · have hge := le_of_not_gt hj
    rw [freeProcessAcceptedCount_of_ge H F π (Nat.le_succ_of_le hge),
      freeProcessAcceptedCount_of_ge H F π hge]; exact Nat.le_succ _
end ExplicitChain

/-- When `⊥` is `F`-free, every greedy prefix `H.freeProcessGreedyPrefix F π j` is `F`-free. -/
theorem free_freeProcessGreedyPrefix (H : SimpleGraph V) {F : SimpleGraph W}
    (hFree : F.Free (⊥ : SimpleGraph V)) (π : EdgeOrdering H.edgeSet) (j : ℕ) :
    F.Free (H.freeProcessGreedyPrefix F π j) := H.free_freeProcessGreedyScan hFree _

/-- When `⊥ : SimpleGraph V` is `F`-free, `H.freeProcessGreedy F π` is `(H, F)`-saturated. -/
theorem isHostSaturated_freeProcessGreedy (H : SimpleGraph V) {F : SimpleGraph W}
    (hFree : F.Free (⊥ : SimpleGraph V)) (π : EdgeOrdering H.edgeSet) :
    H.IsHostSaturated F (H.freeProcessGreedy F π) :=
  isHostSaturated_freeProcessGreedyScan bot_le hFree fun _ he ↦
    (π.mem_edgeList_iff).mpr (H.openEdgeSet_subset_edgeSet F ⊥ he)
private lemma freeProcessGreedyPrefix_eq_of_acceptedCount_eq {H : SimpleGraph V}
    {F : SimpleGraph W} {π : EdgeOrdering H.edgeSet} {j₁ j₂ : ℕ}
    (h : H.freeProcessAcceptedCount F π j₁ = H.freeProcessAcceptedCount F π j₂) :
    H.freeProcessGreedyPrefix F π j₁ = H.freeProcessGreedyPrefix F π j₂ := by
  have hfin : ∀ j, (H.freeProcessGreedyPrefix F π j).edgeSet.Finite := fun j ↦
    (finite_edgeSet_of_edgeOrdering π).subset (edgeSet_mono (H.freeProcessGreedyPrefix_le F π j))
  rcases le_total j₁ j₂ with hle | hle <;> rw [← edgeSet_inj]
  · exact Set.eq_of_subset_of_ncard_le
      (edgeSet_mono (H.freeProcessGreedyPrefix_mono F π hle)) h.ge (hfin j₂)
  · exact (Set.eq_of_subset_of_ncard_le
      (edgeSet_mono (H.freeProcessGreedyPrefix_mono F π hle)) h.le (hfin j₁)).symm
private lemma exists_acceptedCount_eq_of_le {H : SimpleGraph V} {F : SimpleGraph W}
    {π : EdgeOrdering H.edgeSet} {i : ℕ} (hi : i ≤ H.freeProcessTerminalCount F π) :
    ∃ j ≤ H.edgeSet.ncard, H.freeProcessAcceptedCount F π j = i := by
  suffices ∀ n, ∀ i ≤ H.freeProcessAcceptedCount F π n,
      ∃ j ≤ n, H.freeProcessAcceptedCount F π j = i from
    this H.edgeSet.ncard i (by rwa [freeProcessAcceptedCount_ncard])
  intro n; induction n with
  | zero =>
    intro i hi; rw [freeProcessAcceptedCount_zero, Nat.le_zero] at hi
    exact ⟨0, le_rfl, by simp [hi]⟩
  | succ n ih =>
    intro i hi; by_cases hin : i ≤ H.freeProcessAcceptedCount F π n
    · obtain ⟨j, hjn, hj⟩ := ih i hin; exact ⟨j, Nat.le_succ_of_le hjn, hj⟩
    · have := H.freeProcessAcceptedCount_succ_le F π n; exact ⟨n + 1, le_rfl, by omega⟩
/-- For `i ≤ H.freeProcessTerminalCount F π`, `H.freeProcessAcceptedGraph F π i` has `i` edges. -/
theorem ncard_edgeSet_freeProcessAcceptedGraph {H : SimpleGraph V} {F : SimpleGraph W}
    {π : EdgeOrdering H.edgeSet} {i : ℕ} (hi : i ≤ H.freeProcessTerminalCount F π) :
    (H.freeProcessAcceptedGraph F π i).edgeSet.ncard = i := by
  classical
  obtain ⟨j, _, rfl⟩ := exists_acceptedCount_eq_of_le hi
  have hex : ∃ j', H.freeProcessAcceptedCount F π j' = H.freeProcessAcceptedCount F π j := ⟨j, rfl⟩
  rw [freeProcessAcceptedGraph_def, dite_eq_left hex,
    freeProcessGreedyPrefix_eq_of_acceptedCount_eq (Nat.find_spec hex),
    ← freeProcessAcceptedCount_def]
section ExplicitAcceptedGraph
variable (H : SimpleGraph V) (F : SimpleGraph W) (π : EdgeOrdering H.edgeSet)

/-- Reparametrization identity `G_{i(j)}(π) = G^{(j)}(π)`. -/
@[simp, grind =] theorem freeProcessAcceptedGraph_acceptedCount (j : ℕ) :
    H.freeProcessAcceptedGraph F π (H.freeProcessAcceptedCount F π j) =
      H.freeProcessGreedyPrefix F π j := by
  classical
  have hex : ∃ j', H.freeProcessAcceptedCount F π j' = H.freeProcessAcceptedCount F π j := ⟨j, rfl⟩
  rw [freeProcessAcceptedGraph_def, dite_eq_left hex]
  exact freeProcessGreedyPrefix_eq_of_acceptedCount_eq (Nat.find_spec hex)
@[simp, grind =] theorem freeProcessAcceptedGraph_zero : H.freeProcessAcceptedGraph F π 0 = ⊥ := by
  simpa using H.freeProcessAcceptedGraph_acceptedCount F π 0
@[simp, grind =] theorem freeProcessAcceptedGraph_terminalCount :
    H.freeProcessAcceptedGraph F π (H.freeProcessTerminalCount F π) = H.freeProcessGreedy F π := by
  simpa using H.freeProcessAcceptedGraph_acceptedCount F π H.edgeSet.ncard

/-- For `i ≥ H.freeProcessTerminalCount F π`, `freeProcessAcceptedGraph` stabilizes at
`H.freeProcessGreedy F π`. -/
theorem freeProcessAcceptedGraph_of_ge {i : ℕ} (hi : H.freeProcessTerminalCount F π ≤ i) :
    H.freeProcessAcceptedGraph F π i = H.freeProcessGreedy F π := by
  rcases hi.eq_or_lt with rfl | hlt
  · exact H.freeProcessAcceptedGraph_terminalCount F π
  · classical
    rw [freeProcessAcceptedGraph_def, dite_eq_right fun ⟨j, hj⟩ ↦
      (hj ▸ H.freeProcessAcceptedCount_le_terminalCount F π j).not_gt hlt]

/-- `H.freeProcessAcceptedGraph F π` is monotone on `ℕ`. -/
theorem monotone_freeProcessAcceptedGraph : Monotone (H.freeProcessAcceptedGraph F π) := by
  have hle : ∀ i, H.freeProcessAcceptedGraph F π i ≤ H.freeProcessGreedy F π := fun i ↦ by
    by_cases hi : i ≤ H.freeProcessTerminalCount F π
    · obtain ⟨j, hj, rfl⟩ := exists_acceptedCount_eq_of_le hi
      rw [freeProcessAcceptedGraph_acceptedCount, ← freeProcessGreedyPrefix_ncard]
      exact H.freeProcessGreedyPrefix_mono F π hj
    · rw [H.freeProcessAcceptedGraph_of_ge F π (le_of_not_ge hi)]
  intro i₁ i₂ hi; by_cases hi₂ : i₂ ≤ H.freeProcessTerminalCount F π
  · obtain ⟨j₁, _, rfl⟩ := exists_acceptedCount_eq_of_le (hi.trans hi₂)
    obtain ⟨j₂, _, rfl⟩ := exists_acceptedCount_eq_of_le hi₂
    rw [freeProcessAcceptedGraph_acceptedCount, freeProcessAcceptedGraph_acceptedCount]
    exact (le_total j₁ j₂).elim (fun hj ↦ H.freeProcessGreedyPrefix_mono F π hj) fun hj ↦
      (freeProcessGreedyPrefix_eq_of_acceptedCount_eq
        (le_antisymm hi (H.freeProcessAcceptedCount_mono F π hj))).le
  · rw [H.freeProcessAcceptedGraph_of_ge F π (le_of_not_ge hi₂)]; exact hle i₁

/-- Strict nesting of `freeProcessAcceptedGraph` on `Set.Iic (H.freeProcessTerminalCount F π)`. -/
theorem strictMonoOn_freeProcessAcceptedGraph :
    StrictMonoOn (H.freeProcessAcceptedGraph F π) (Set.Iic (H.freeProcessTerminalCount F π)) :=
  fun _ hi₁ _ hi₂ hlt ↦ lt_of_le_of_ne (H.monotone_freeProcessAcceptedGraph F π hlt.le) fun hEq ↦
    hlt.ne (ncard_edgeSet_freeProcessAcceptedGraph hi₁ ▸
      ncard_edgeSet_freeProcessAcceptedGraph hi₂ ▸
      congrArg (fun G : SimpleGraph V ↦ G.edgeSet.ncard) hEq)
end ExplicitAcceptedGraph

/-- Deterministic step-`i` terminal edge-count upper bound after `G_i(π)`. -/
theorem freeProcessTerminalCount_le_add_ncard_openEdgeSet {H : SimpleGraph V} {F : SimpleGraph W}
    {π : EdgeOrdering H.edgeSet} {i : ℕ} (hi : i ≤ H.freeProcessTerminalCount F π) :
    H.freeProcessTerminalCount F π ≤
      i + (H.openEdgeSet F (H.freeProcessAcceptedGraph F π i)).ncard := by
  obtain ⟨j, _, rfl⟩ := exists_acceptedCount_eq_of_le hi
  rw [freeProcessAcceptedGraph_acceptedCount, freeProcessTerminalCount_def,
    freeProcessAcceptedCount_def]
  let Gi := H.freeProcessGreedyPrefix F π j
  have hsub : (H.freeProcessGreedy F π).edgeSet ⊆ Gi.edgeSet ∪ H.openEdgeSet F Gi := by
    rw [show H.freeProcessGreedy F π = H.freeProcessGreedyScan F Gi (π.edgeList.drop j) by
      conv_lhs => rw [freeProcessGreedy_def, ← List.take_append_drop j π.edgeList,
        freeProcessGreedyScan_append, ← freeProcessGreedyPrefix_def]]
    exact H.edgeSet_freeProcessGreedyScan_subset_union_openEdgeSet F Gi _
  exact (Set.ncard_le_ncard hsub (((finite_edgeSet_of_edgeOrdering π).subset
    (edgeSet_mono (H.freeProcessGreedyPrefix_le F π j))).union
    ((finite_edgeSet_of_edgeOrdering π).subset (H.openEdgeSet_subset_edgeSet F Gi)))).trans
    (Set.ncard_union_le _ _)

/-- Deterministic step-`i` terminal sandwich on `H.freeProcessTerminalCount F π`. -/
theorem le_freeProcessTerminalCount_and_le_add_ncard_openEdgeSet {H : SimpleGraph V}
    {F : SimpleGraph W} {π : EdgeOrdering H.edgeSet} {i : ℕ}
    (hi : i ≤ H.freeProcessTerminalCount F π) :
    i ≤ H.freeProcessTerminalCount F π ∧ H.freeProcessTerminalCount F π ≤
      i + (H.openEdgeSet F (H.freeProcessAcceptedGraph F π i)).ncard :=
  ⟨hi, freeProcessTerminalCount_le_add_ncard_openEdgeSet hi⟩
end GreedyChain
section HypergeometricPrefix
variable {V : Type*} [Finite V]

/-- Hypergeometric disjointness formula for `H.unconstrainedPrefix π j`: for `B ⊆ H.edgeSet` and
`j ≤ H.edgeSet.ncard`, the uniform ordering probability that the first `j` edges avoid `B` equals
`((H.edgeSet.ncard - B.ncard).choose j : ℝ) / (H.edgeSet.ncard.choose j : ℝ)`. -/
theorem edgeOrderingUniformMeasure_real_disjoint_unconstrainedPrefix {H : SimpleGraph V}
    {B : Set (Sym2 V)} (hB : B ⊆ H.edgeSet) {j : ℕ} (hj : j ≤ H.edgeSet.ncard) :
    (edgeOrderingUniformMeasure H.edgeSet).real
        {π | Disjoint (H.unconstrainedPrefix π j).edgeSet B} =
      ((H.edgeSet.ncard - B.ncard).choose j : ℝ) / (H.edgeSet.ncard.choose j : ℝ) := by
  classical
  let _ : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  let _ : MeasurableSpace (Equiv.Perm H.edgeSet) := ⊤
  let _ : MeasurableSingletonClass (Equiv.Perm H.edgeSet) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (Finset H.edgeSet) := ⊤
  let _ : MeasurableSingletonClass (Finset H.edgeSet) := ⟨fun _ ↦ trivial⟩
  obtain ⟨π₀⟩ := (inferInstance : Nonempty (EdgeOrdering H.edgeSet))
  let J₀ : Finset (Fin H.edgeSet.ncard) := Finset.univ.filter fun k ↦ (k : ℕ) < j
  have hJ₀_card : #J₀ = j := by
    have h1 := H.ncard_edgeSet_unconstrainedPrefix π₀ j
    have himg : {e | ∃ k : Fin H.edgeSet.ncard, (k : ℕ) < j ∧ (π₀ k).val = e} =
        (fun k : Fin H.edgeSet.ncard ↦ (π₀ k).val) '' (J₀ : Set (Fin H.edgeSet.ncard)) := by
      ext e; simp [J₀]
    rw [edgeSet_unconstrainedPrefix, himg,
      Set.ncard_image_of_injective _ (fun _ _ h ↦ π₀.injective (Subtype.ext h)),
      Set.ncard_coe_finset, min_eq_left hj] at h1; exact h1
  let prefFinset : EdgeOrdering H.edgeSet → Finset H.edgeSet := fun π ↦ J₀.map π.toEquiv.toEmbedding
  have hsmul_map : (uniformOn (Set.univ : Set (Equiv.Perm H.edgeSet))).map (· • π₀) =
      edgeOrderingUniformMeasure H.edgeSet := TauCeti.Probability.map_smul_uniformOn_univ π₀
  have hpref_law : (edgeOrderingUniformMeasure H.edgeSet).map prefFinset =
      uniformOn (Set.powersetCard H.edgeSet j) := by
    rw [← hsmul_map, Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
    have hcomp : prefFinset ∘ (· • π₀) = fun σ : Equiv.Perm H.edgeSet ↦
        (J₀.map π₀.toEquiv.toEmbedding).map σ.toEmbedding := by
      funext σ; ext x; simp only [Function.comp_apply, prefFinset, Finset.mem_map,
        Equiv.coe_toEmbedding]
      exact ⟨fun ⟨k, hk, hkx⟩ ↦ ⟨π₀ k, ⟨k, hk, rfl⟩, hkx⟩,
        fun ⟨_, ⟨k, hk, rfl⟩, hyx⟩ ↦ ⟨k, hk, hyx⟩⟩
    rw [hcomp, Finset.map_uniformOn_perm, Finset.card_map, hJ₀_card]
  let B' : Finset H.edgeSet := Finset.univ.filter fun x : H.edgeSet ↦ x.val ∈ B
  have hB'_card : #B' = B.ncard := by
    have himg : Subtype.val '' (B' : Set H.edgeSet) = B := by
      ext e; simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and, B']
      exact ⟨fun ⟨x, hx, hxe⟩ ↦ hxe ▸ hx, fun he ↦ ⟨⟨e, hB he⟩, he, rfl⟩⟩
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
  let E : Set (Finset H.edgeSet) := {T : Finset H.edgeSet | Disjoint T B'}
  have hpre : prefFinset ⁻¹' E = {π | Disjoint (H.unconstrainedPrefix π j).edgeSet B} := by
    ext π; simp only [Set.mem_preimage, E, Set.mem_ofPred_eq, Finset.disjoint_left,
      Set.disjoint_left, edgeSet_unconstrainedPrefix]
    refine ⟨fun h _ ⟨k, hk, hke⟩ heB ↦ h (Finset.mem_map.mpr ⟨k,
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩, rfl⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hke ▸ heB⟩), fun h x hx₁ hx₂ ↦ ?_⟩
    obtain ⟨k, hk, rfl⟩ := Finset.mem_map.mp hx₁
    exact h ⟨k, (Finset.mem_filter.mp hk).2, rfl⟩ (Finset.mem_filter.mp hx₂).2
  have hS_all : ((Finset.univ.powersetCard j : Finset (Finset H.edgeSet)) :
      Set (Finset H.edgeSet)) = Set.powersetCard H.edgeSet j := by ext T; simp [Set.powersetCard]
  have hinter : Finset.univ.powersetCard j ∩ E.toFinite.toFinset = B'ᶜ.powersetCard j := by
    ext T; simp only [Finset.mem_inter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Set.Finite.mem_toFinset, E, Set.mem_ofPred_eq, Finset.subset_compl_iff_disjoint_right]
    exact and_comm
  rw [← hpre, measureReal_def,
    ← Measure.map_apply (measurable_of_countable prefFinset) .of_discrete, hpref_law, ← hS_all,
    ← (Set.toFinite E).coe_toFinset, ProbabilityTheory.uniformOn_apply_finset, hinter,
    ENNReal.toReal_div]
  simp only [Finset.card_powersetCard, Finset.card_univ, Finset.card_compl,
    Set.fintypeCard_eq_ncard H.edgeSet, hB'_card, ENNReal.toReal_natCast]
end HypergeometricPrefix

/-! ### 3. Continuous `Unif(0, 1)` arrival-time coupling and law equivalence -/
section ContinuousArrivalDefs
variable {V : Type*}

/-- Product probability measure `⨂_{e ∈ H.edgeSet} Unif(0, 1)` on `H.edgeSet → ℝ`. -/
noncomputable def edgeArrivalMeasure (H : SimpleGraph V) : Measure (H.edgeSet → ℝ) :=
  Measure.infinitePi fun _ : H.edgeSet ↦ TauCeti.Probability.uniformMeasure 0 1
theorem edgeArrivalMeasure_def (H : SimpleGraph V) : H.edgeArrivalMeasure =
    Measure.infinitePi fun _ : H.edgeSet ↦ TauCeti.Probability.uniformMeasure 0 1 := rfl

/-- `H.edgeArrivalMeasure` is a probability measure for every graph `H : SimpleGraph V`. -/
instance instIsProbabilityMeasureEdgeArrivalMeasure (H : SimpleGraph V) :
    IsProbabilityMeasure H.edgeArrivalMeasure := by rw [edgeArrivalMeasure_def]; infer_instance

/-- When `H.edgeSet` is a `Fintype`, `H.edgeArrivalMeasure` coincides with `Measure.pi`. -/
theorem edgeArrivalMeasure_eq_pi (H : SimpleGraph V) [Fintype H.edgeSet] :
    H.edgeArrivalMeasure = Measure.pi fun _ : H.edgeSet ↦ TauCeti.Probability.uniformMeasure 0 1 :=
  Measure.infinitePi_eq_pi _

/-- Coordinate arrival times `ω ↦ ω e` are mutually independent under `H.edgeArrivalMeasure`. -/
theorem iIndepFun_eval_edgeArrivalMeasure (H : SimpleGraph V) :
    ProbabilityTheory.iIndepFun (fun (e : H.edgeSet) (ω : H.edgeSet → ℝ) ↦ ω e)
      H.edgeArrivalMeasure :=
  ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)

/-- Each coordinate evaluation `ω ↦ ω e` has law `TauCeti.Probability.uniformMeasure 0 1`. -/
theorem hasLaw_eval_edgeArrivalMeasure (H : SimpleGraph V) (e : H.edgeSet) :
    ProbabilityTheory.HasLaw (fun ω : H.edgeSet → ℝ ↦ ω e)
      (TauCeti.Probability.uniformMeasure 0 1) H.edgeArrivalMeasure :=
  ⟨(measurable_pi_apply e).aemeasurable, Measure.infinitePi_map_eval _ e⟩

/-- The injective (tie-free) arrival locus `{ω : H.edgeSet → ℝ | Function.Injective ω}`. -/
def injEdgeArrivalSet (H : SimpleGraph V) : Set (H.edgeSet → ℝ) := {ω | Function.Injective ω}
theorem injEdgeArrivalSet_def (H : SimpleGraph V) :
    H.injEdgeArrivalSet = {ω | Function.Injective ω} := rfl
@[simp, grind =] theorem mem_injEdgeArrivalSet {H : SimpleGraph V} {ω : H.edgeSet → ℝ} :
    ω ∈ H.injEdgeArrivalSet ↔ Function.Injective ω := Iff.rfl
private lemma card_filter_edgeOrdering_mem {U S : Set (Sym2 V)} (hUS : U ⊆ S)
    (π : EdgeOrdering S) [DecidablePred (· ∈ U)] :
    #(Finset.univ.filter fun k : Fin S.ncard ↦ (π k).val ∈ U) = U.ncard := by
  let I : Finset (Fin S.ncard) := Finset.univ.filter fun k ↦ (π k).val ∈ U
  have himg : (fun k : Fin S.ncard ↦ (π k).val) '' (I : Set (Fin S.ncard)) = U := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, I]
    exact ⟨fun ⟨k, hk, hke⟩ ↦ hke ▸ hk, fun he ↦ ⟨π.symm ⟨e, hUS he⟩, by simp [he], by simp⟩⟩
  rw [← Set.ncard_coe_finset,
    ← Set.ncard_image_of_injective _ (fun _ _ h ↦ π.injective (Subtype.ext h)), himg]
private lemma filter_finRange_eq_sort {n : ℕ} (I : Finset (Fin n)) (p : Fin n → Bool)
    (hp : ∀ k, p k = true ↔ k ∈ I) : (List.finRange n).filter p = I.sort := by
  have hperm : ((List.finRange n).filter p).Perm I.sort := by
    rw [List.perm_ext_iff_of_nodup ((List.nodup_finRange n).filter _) (I.sort_nodup (· ≤ ·))]
    intro k; simp [hp k]
  exact hperm.eq_of_pairwise'
    ((List.pairwise_lt_finRange n).filter _ |>.imp le_of_lt) (I.pairwise_sort (· ≤ ·))
private noncomputable def restrictEdgeOrdering {U S : Set (Sym2 V)} (hUS : U ⊆ S)
    (π : EdgeOrdering S) : EdgeOrdering U := by
  classical
  let I : Finset (Fin S.ncard) := Finset.univ.filter fun k ↦ (π k).val ∈ U
  have hI_card : #I = U.ncard := card_filter_edgeOrdering_mem hUS π
  let emb := I.orderEmbOfFin hI_card
  exact
    { toFun := fun r ↦ ⟨(π (emb r)).val, (Finset.mem_filter.mp (I.orderEmbOfFin_mem hI_card r)).2⟩
      invFun := fun u ↦ (I.orderIsoOfFin hI_card).symm
        ⟨π.symm ⟨u.val, hUS u.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by simp [u.property]⟩⟩
      left_inv := fun r ↦ (I.orderIsoOfFin hI_card).injective (Subtype.ext (by simp [emb]))
      right_inv := fun u ↦ by
        apply Subtype.ext
        have hcoe : ↑(I.orderIsoOfFin hI_card ((I.orderIsoOfFin hI_card).symm
          ⟨π.symm ⟨u.val, hUS u.property⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simp [u.property]⟩⟩)) =
            π.symm ⟨u.val, hUS u.property⟩ := by simp
        change (π ↑(I.orderIsoOfFin hI_card _)).val = u.val; rw [hcoe]; simp }
private lemma edgeList_restrictEdgeOrdering {U S : Set (Sym2 V)} (hUS : U ⊆ S)
    (π : EdgeOrdering S) (p : Sym2 V → Bool) (hp : ∀ e, p e = true ↔ e ∈ U) :
    (restrictEdgeOrdering hUS π).edgeList = π.edgeList.filter p := by
  classical
  let I : Finset (Fin S.ncard) := Finset.univ.filter fun k ↦ (π k).val ∈ U
  rw [EdgeOrdering.edgeList_def, EdgeOrdering.edgeList_def, List.ofFn_eq_map, List.ofFn_eq_map,
    List.filter_map, filter_finRange_eq_sort I _ fun k ↦ by simp [I, hp],
    ← I.listMap_orderEmbOfFin_finRange (card_filter_edgeOrdering_mem hUS π), List.map_map]; rfl
private noncomputable def extendSubPerm {U S : Set (Sym2 V)} (hUS : U ⊆ S) (τ : Equiv.Perm U) :
    Equiv.Perm S := by
  classical
  exact
    { toFun := fun x ↦ if hx : x.val ∈ U then ⟨(τ ⟨x.val, hx⟩).val, hUS (τ ⟨x.val,
      hx⟩).property⟩ else x
      invFun := fun x ↦
        if hx : x.val ∈ U then ⟨(τ.symm ⟨x.val, hx⟩).val, hUS (τ.symm ⟨x.val, hx⟩).property⟩ else x
      left_inv := fun x ↦ by
        by_cases hx : x.val ∈ U
        · apply Subtype.ext; simp [hx, (τ ⟨x.val, hx⟩).property]
        · simp [hx]
      right_inv := fun x ↦ by
        by_cases hx : x.val ∈ U
        · apply Subtype.ext; simp [hx, (τ.symm ⟨x.val, hx⟩).property]
        · simp [hx] }
private lemma restrictEdgeOrdering_smul {U S : Set (Sym2 V)} (hUS : U ⊆ S) (τ : Equiv.Perm U)
    (π : EdgeOrdering S) :
    restrictEdgeOrdering hUS (extendSubPerm hUS τ • π) = τ • restrictEdgeOrdering hUS π := by
  classical
  let p : Sym2 V → Bool := fun e ↦ decide (e ∈ U)
  have hmem_iff : ∀ k : Fin S.ncard, ((extendSubPerm hUS τ (π k)).val ∈ U) ↔ ((π k).val ∈ U) := by
    intro k; by_cases hk : (π k).val ∈ U <;> simp [extendSubPerm, hk, (τ ⟨(π k).val, _⟩).property]
  have hlist : (restrictEdgeOrdering hUS (extendSubPerm hUS τ • π)).edgeList =
      (τ • restrictEdgeOrdering hUS π).edgeList := by
    let I : Finset (Fin S.ncard) := Finset.univ.filter fun k ↦ (π k).val ∈ U
    have hI_card : #I = U.ncard := card_filter_edgeOrdering_mem hUS π
    rw [edgeList_restrictEdgeOrdering hUS _ p (fun _ ↦ decide_eq_true_iff),
      EdgeOrdering.edgeList_def, List.ofFn_eq_map, List.filter_map,
      filter_finRange_eq_sort I _ fun k ↦ by simp [I, p, hmem_iff k],
      ← I.listMap_orderEmbOfFin_finRange hI_card, List.map_map,
      EdgeOrdering.edgeList_def, List.ofFn_eq_map]
    refine List.map_congr_left fun r _ ↦ ?_
    simp only [Function.comp_apply, EdgeOrdering.smul_apply, extendSubPerm, Equiv.coe_fn_mk,
      dite_eq_left (Finset.mem_filter.mp (I.orderEmbOfFin_mem hI_card r)).2]; rfl
  refine EdgeOrdering.ext fun r ↦ Subtype.ext ?_
  simpa only [EdgeOrdering.edgeList_def, List.getElem?_ofFn, r.isLt, dite_true, Option.some.injEq]
    using congrArg (fun l : List (Sym2 V) ↦ l[r.val]?) hlist
private def arrivalChamber (H : SimpleGraph V) (π : EdgeOrdering H.edgeSet) :
    Set (H.edgeSet → ℝ) := {ω | StrictMono (ω ∘ π)}
private lemma measurableSet_arrivalChamber (H : SimpleGraph V) (π : EdgeOrdering H.edgeSet) :
    MeasurableSet (arrivalChamber H π) := by
  rw [show arrivalChamber H π = ⋂ k₁ : Fin H.edgeSet.ncard, ⋂ k₂ : Fin H.edgeSet.ncard,
    ⋂ (_ : k₁ < k₂), {ω : H.edgeSet → ℝ | ω (π k₁) < ω (π k₂)} by
      ext ω; simp [arrivalChamber, StrictMono]]
  exact MeasurableSet.iInter fun k₁ ↦ MeasurableSet.iInter fun k₂ ↦ MeasurableSet.iInter fun _ ↦
    measurableSet_lt (measurable_pi_apply (π k₁)) (measurable_pi_apply (π k₂))
private lemma uniformMeasure_zero_one_singleton (x : ℝ) :
    TauCeti.Probability.uniformMeasure 0 1 {x} = 0 := by
  rw [TauCeti.Probability.uniformMeasure_apply,
    measure_mono_null Set.inter_subset_left Real.volume_singleton, mul_zero]
end ContinuousArrivalDefs
section ArrivalOrderingAndEquivalence
variable {V W : Type*} [Finite V]
section ExplicitHostArrival
variable (H : SimpleGraph V)

/-- Every injective `ω : H.edgeSet → ℝ` admits a strictly increasing `EdgeOrdering H.edgeSet`. -/
theorem exists_strictMono_edgeOrdering {ω : H.edgeSet → ℝ} (hω : Function.Injective ω) :
    ∃ π : EdgeOrdering H.edgeSet, StrictMono (ω ∘ π) := by
  obtain ⟨π₀⟩ := (inferInstance : Nonempty (EdgeOrdering H.edgeSet))
  let π : EdgeOrdering H.edgeSet := ⟨(Tuple.sort (ω ∘ π₀)).trans π₀.toEquiv⟩
  have hmono : Monotone (ω ∘ π) := Tuple.monotone_sort (ω ∘ π₀)
  exact ⟨π, hmono.strictMono_of_injective (hω.comp π.injective)⟩

/-- Unique edge ordering `π_ω : EdgeOrdering H.edgeSet` induced by `hω : Function.Injective ω`. -/
noncomputable def arrivalEdgeOrdering {ω : H.edgeSet → ℝ} (hω : Function.Injective ω) :
    EdgeOrdering H.edgeSet := (H.exists_strictMono_edgeOrdering hω).choose

/-- `ω ∘ H.arrivalEdgeOrdering hω` is strictly monotone on `Fin H.edgeSet.ncard`. -/
theorem strictMono_comp_arrivalEdgeOrdering {ω : H.edgeSet → ℝ} (hω : Function.Injective ω) :
    StrictMono (ω ∘ H.arrivalEdgeOrdering hω) := (H.exists_strictMono_edgeOrdering hω).choose_spec

/-- Order characterization of `SimpleGraph.arrivalEdgeOrdering`: `k₁ < k₂` iff
`ω (H.arrivalEdgeOrdering hω k₁) < ω (H.arrivalEdgeOrdering hω k₂)`. -/
theorem lt_iff_arrivalEdgeOrdering_lt {ω : H.edgeSet → ℝ} (hω : Function.Injective ω)
    {k₁ k₂ : Fin H.edgeSet.ncard} :
    k₁ < k₂ ↔ ω (H.arrivalEdgeOrdering hω k₁) < ω (H.arrivalEdgeOrdering hω k₂) :=
  (H.strictMono_comp_arrivalEdgeOrdering hω).lt_iff_lt.symm
end ExplicitHostArrival

/-- Uniqueness of `SimpleGraph.arrivalEdgeOrdering` among strictly monotone edge orderings. -/
theorem eq_arrivalEdgeOrdering_of_strictMono {H : SimpleGraph V} {ω : H.edgeSet → ℝ}
    (hω : Function.Injective ω) {π : EdgeOrdering H.edgeSet} (hπ : StrictMono (ω ∘ π)) :
    π = H.arrivalEdgeOrdering hω := by
  have hπ₁ := H.strictMono_comp_arrivalEdgeOrdering hω
  let σ : Fin H.edgeSet.ncard ≃o Fin H.edgeSet.ncard :=
    { toEquiv := π.toEquiv.trans (H.arrivalEdgeOrdering hω).symm,
      map_rel_iff' := fun {k₁ k₂} ↦ by
        rw [Equiv.trans_apply, Equiv.trans_apply, ← hπ₁.le_iff_le]
        change ω (H.arrivalEdgeOrdering hω ((H.arrivalEdgeOrdering hω).symm (π k₁))) ≤
          ω (H.arrivalEdgeOrdering hω ((H.arrivalEdgeOrdering hω).symm (π k₂))) ↔ k₁ ≤ k₂
        rw [EdgeOrdering.apply_symm_apply, EdgeOrdering.apply_symm_apply]
        exact hπ.le_iff_le }
  refine EdgeOrdering.ext fun k ↦ ?_
  have hk : (H.arrivalEdgeOrdering hω).symm (π k) = k :=
    congrArg (fun f : Fin H.edgeSet.ncard ≃o Fin H.edgeSet.ncard ↦ f k)
      (Subsingleton.elim σ (OrderIso.refl _))
  exact ((H.arrivalEdgeOrdering hω).apply_symm_apply (π k)).symm.trans (congrArg _ hk)

/-- Every injective `ω : H.edgeSet → ℝ` admits a unique strictly increasing `EdgeOrdering`. -/
theorem existsUnique_edgeOrdering_arrival (H : SimpleGraph V) {ω : H.edgeSet → ℝ}
    (hω : Function.Injective ω) :
    ∃! π : EdgeOrdering H.edgeSet, ∀ k₁ k₂ : Fin H.edgeSet.ncard, k₁ < k₂ ↔ ω (π k₁) < ω (π k₂) :=
  ⟨H.arrivalEdgeOrdering hω, fun _ _ ↦ H.lt_iff_arrivalEdgeOrdering_lt hω,
    fun _ hπ ↦ eq_arrivalEdgeOrdering_of_strictMono hω fun _ _ hk ↦ (hπ _ _).mp hk⟩

/-- Continuous arrival-time terminal graph: `H.freeProcessGreedy F (H.arrivalEdgeOrdering hω)` on
injective arrival vectors `ω`, and `⊥` on the null tie set. -/
noncomputable def freeProcessArrival (H : SimpleGraph V) (F : SimpleGraph W) (ω : H.edgeSet → ℝ) :
    SimpleGraph V := by
  classical
  exact if hω : Function.Injective ω then H.freeProcessGreedy F (H.arrivalEdgeOrdering hω) else ⊥
theorem freeProcessArrival_def (H : SimpleGraph V) (F : SimpleGraph W) (ω : H.edgeSet → ℝ) :
    H.freeProcessArrival F ω = @dite _ (Function.Injective ω) (Classical.propDecidable _)
      (fun hω ↦ H.freeProcessGreedy F (H.arrivalEdgeOrdering hω)) (fun _ ↦ ⊥) := rfl

/-- On injective arrival vectors `hω`, `freeProcessArrival` runs `freeProcessGreedy` along
`H.arrivalEdgeOrdering hω`. -/
theorem freeProcessArrival_of_injective {H : SimpleGraph V} (F : SimpleGraph W)
    {ω : H.edgeSet → ℝ} (hω : Function.Injective ω) :
    H.freeProcessArrival F ω = H.freeProcessGreedy F (H.arrivalEdgeOrdering hω) := by
  rw [freeProcessArrival_def, dite_eq_left hω]

/-- Outside `H.injEdgeArrivalSet`, `H.freeProcessArrival F ω` defaults to `⊥`. -/
theorem freeProcessArrival_of_not_injective {H : SimpleGraph V} (F : SimpleGraph W)
    {ω : H.edgeSet → ℝ} (hω : ¬ Function.Injective ω) : H.freeProcessArrival F ω = ⊥ := by
  rw [freeProcessArrival_def, dite_eq_right hω]
private lemma eq_edgeOrderingUniformMeasure_of_perm_invariant {U : Set (Sym2 V)}
    {μ : Measure (EdgeOrdering U)} [IsProbabilityMeasure μ]
    (hinv : ∀ τ : Equiv.Perm U, μ.map (τ • ·) = μ) : μ = edgeOrderingUniformMeasure U := by
  classical
  let _ : Fintype (EdgeOrdering U) := Fintype.ofFinite (EdgeOrdering U)
  obtain ⟨σ₀⟩ := (inferInstance : Nonempty (EdgeOrdering U))
  have hmass : ∀ σ : EdgeOrdering U, μ {σ} = μ {σ₀} := fun σ ↦ by
    obtain ⟨τ, rfl⟩ := MulAction.exists_smul_eq (Equiv.Perm U) σ₀ σ
    conv_lhs =>
      rw [← hinv τ, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
    congr 1; ext x; simp [(MulAction.injective τ).eq_iff]
  have hatom : μ {σ₀} = (Fintype.card (EdgeOrdering U) : ℝ≥0∞)⁻¹ := by
    apply ENNReal.eq_inv_of_mul_eq_one_left
    calc μ {σ₀} * Fintype.card (EdgeOrdering U)
        = ∑ σ : EdgeOrdering U, μ {σ} := by simp [hmass, mul_comm]
      _ = 1 := by simp
  apply Measure.ext_of_singleton; intro σ
  rw [hmass σ, hatom, edgeOrderingUniformMeasure_def, ProbabilityTheory.uniformOn_univ,
    Measure.count_singleton, one_div]
private lemma map_restrictEdgeOrdering_uniformOn {U S : Set (Sym2 V)} (hUS : U ⊆ S)
    {A : Set (EdgeOrdering S)} (hne : A.Nonempty)
    (hbij : ∀ τ : Equiv.Perm U, Set.BijOn (extendSubPerm hUS τ • ·) A A) :
    (uniformOn A).map (restrictEdgeOrdering hUS) = edgeOrderingUniformMeasure U := by
  have : IsProbabilityMeasure (uniformOn A) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite A) hne
  let μ := (uniformOn A).map (restrictEdgeOrdering hUS)
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply (measurable_of_countable _) .univ, Set.preimage_univ, measure_univ]⟩
  refine eq_edgeOrderingUniformMeasure_of_perm_invariant fun τ ↦ ?_
  calc μ.map (τ • ·)
      = (uniformOn A).map ((τ • ·) ∘ restrictEdgeOrdering hUS) :=
        Measure.map_map (measurable_of_countable _) (measurable_of_countable _)
    _ = (uniformOn A).map (restrictEdgeOrdering hUS ∘ (extendSubPerm hUS τ • ·)) := by
        congr 1; funext π; exact (restrictEdgeOrdering_smul hUS τ π).symm
    _ = ((uniformOn A).map (extendSubPerm hUS τ • ·)).map (restrictEdgeOrdering hUS) :=
        (Measure.map_map (measurable_of_countable _) (measurable_of_countable _)).symm
    _ = μ := by rw [(hbij τ).map_uniformOn]
private lemma map_restrictEdgeOrdering_edgeOrderingUniformMeasure {U S : Set (Sym2 V)}
    (hUS : U ⊆ S) : (edgeOrderingUniformMeasure S).map (restrictEdgeOrdering hUS) =
      edgeOrderingUniformMeasure U :=
  map_restrictEdgeOrdering_uniformOn hUS Set.univ_nonempty fun τ ↦
    ⟨fun _ _ ↦ trivial, (MulAction.injective _).injOn,
      fun σ _ ↦ ⟨(extendSubPerm hUS τ)⁻¹ • σ, trivial, smul_inv_smul _ _⟩⟩
private lemma map_freeProcessGreedyScan_openEdgeSet_step {H : SimpleGraph V} {F : SimpleGraph W}
    {G : SimpleGraph V} (hne : (H.openEdgeSet F G).Nonempty) :
    let U := H.openEdgeSet F G
    (edgeOrderingUniformMeasure U).map (fun σ ↦ H.freeProcessGreedyScan F G σ.edgeList) =
      (H.freeProcessStepMeasure F G).bind (fun G₁ ↦
        (edgeOrderingUniformMeasure (H.openEdgeSet F G₁)).map
          (fun σ₁ ↦ H.freeProcessGreedyScan F G₁ σ₁.edgeList)) := by
  classical
  intro U; have hpos : 0 < U.ncard := (Set.ncard_pos (Set.toFinite U)).mpr hne
  let z : Fin U.ncard := ⟨0, hpos⟩
  let fiber : U → Set (EdgeOrdering U) := fun e ↦ {σ | σ z = e}
  let _ : MeasurableSpace U := ⊤
  let _ : MeasurableSingletonClass U := ⟨fun _ ↦ trivial⟩
  have : Nonempty U := hne.to_subtype
  obtain ⟨σ_base⟩ := (inferInstance : Nonempty (EdgeOrdering U))
  have hfiber_ne : ∀ e : U, (fiber e).Nonempty := fun e ↦
    ⟨Equiv.swap (σ_base z) e • σ_base, by simp [fiber]⟩
  have : ∀ e : U, IsProbabilityMeasure (uniformOn (fiber e)) := fun e ↦
    ProbabilityTheory.isProbabilityMeasure_uniformOn (Set.toFinite _) (hfiber_ne e)
  have : IsProbabilityMeasure (uniformOn (Set.univ : Set U)) :=
    ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ Set.univ_nonempty
  have hdisint : edgeOrderingUniformMeasure U =
      (uniformOn (Set.univ : Set U)).bind (fun e : U ↦ uniformOn (fiber e)) := by
    let ν := (uniformOn (Set.univ : Set U)).bind (fun e : U ↦ uniformOn (fiber e))
    have : IsProbabilityMeasure ν :=
      ⟨by rw [Measure.bind_apply .univ (measurable_of_countable _).aemeasurable]; simp⟩
    symm; refine eq_edgeOrderingUniformMeasure_of_perm_invariant fun τ ↦ ?_
    have hbij_τ : ∀ e : U, Set.BijOn (τ • ·) (fiber e) (fiber (τ e)) := fun e ↦
      ⟨fun σ hσ ↦ by simp [fiber, show σ z = e from hσ], (MulAction.injective τ).injOn,
        fun σ hσ ↦ ⟨τ⁻¹ • σ, by simp [fiber, show σ z = τ e from hσ], smul_inv_smul _ _⟩⟩
    change ((uniformOn (Set.univ : Set U)).bind (fun e : U ↦ uniformOn (fiber e))).map (τ • ·) = ν
    rw [Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
    have hstep : (fun e : U ↦ (uniformOn (fiber e)).map (τ • ·)) =
        fun e : U ↦ uniformOn (fiber (τ e)) := funext fun e ↦ (hbij_τ e).map_uniformOn
    rw [hstep, ← Measure.bind_map (f := τ) (g := fun e : U ↦ uniformOn (fiber e))
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable,
      τ.map_uniformOn_univ]
  have htail_law : ∀ e : U,
      (uniformOn (fiber e)).map (restrictEdgeOrdering (Set.sdiff_subset : U \ {e.val} ⊆ U)) =
        edgeOrderingUniformMeasure (U \ {e.val}) := fun e ↦ by
    let hsub_e : U \ {e.val} ⊆ U := Set.sdiff_subset
    refine map_restrictEdgeOrdering_uniformOn hsub_e (hfiber_ne e) fun τ ↦ ?_
    have hfix : extendSubPerm hsub_e τ e = e := by simp [extendSubPerm]
    have hfix_inv : (extendSubPerm hsub_e τ)⁻¹ e = e := by
      simpa [Equiv.Perm.inv_def] using (extendSubPerm hsub_e τ).symm_apply_eq.mpr hfix.symm
    exact ⟨fun σ hσ ↦ by simp [fiber, show σ z = e from hσ, hfix], (MulAction.injective _).injOn,
      fun σ hσ ↦ ⟨(extendSubPerm hsub_e τ)⁻¹ • σ,
        by simp [fiber, show σ z = e from hσ, hfix_inv], smul_inv_smul _ _⟩⟩
  have hbij_next : Set.BijOn (fun e : U ↦ G ⊔ fromEdgeSet {e.val}) Set.univ
      (H.freeProcessNextGraphs F G) :=
    ⟨fun e _ ↦ ⟨e.val, e.property, rfl⟩,
      fun e₁ _ e₂ _ hEq ↦
        Subtype.ext (H.injOn_sup_fromEdgeSet_openEdgeSet F G e₁.property e₂.property hEq),
      fun _ hG₁ ↦ let ⟨e, he, hEq⟩ := mem_freeProcessNextGraphs.mp hG₁
        ⟨⟨e, he⟩, Set.mem_univ _, hEq⟩⟩
  rw [hdisint, Measure.map_bind (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable, freeProcessStepMeasure_of_nonempty hne,
    ← hbij_next.map_uniformOn, Measure.bind_map (measurable_of_countable _).aemeasurable
      (measurable_of_countable _).aemeasurable]
  congr 1; funext e
  let hsub_e : U \ {e.val} ⊆ U := Set.sdiff_subset
  let scanNext : EdgeOrdering (U \ {e.val}) → SimpleGraph V := fun σ₁ ↦
    H.freeProcessGreedyScan F (G ⊔ fromEdgeSet {e.val}) σ₁.edgeList
  have hlist_on_fib : ∀ σ ∈ fiber e,
      σ.edgeList = e.val :: (restrictEdgeOrdering hsub_e σ).edgeList := fun σ hσ ↦ by
    have hlen : 0 < σ.edgeList.length := by simpa using hpos
    have hhead : σ.edgeList.head (List.ne_nil_of_length_pos hlen) = e.val := by
      rw [← List.getElem_zero hlen]; simp [EdgeOrdering.edgeList_def, ← show σ z = e from hσ, z]
    have hcons : σ.edgeList = e.val :: σ.edgeList.tail := by rw [← hhead, List.cons_head_tail]
    have he_not_tail : e.val ∉ σ.edgeList.tail := (List.nodup_cons.mp (hcons ▸ σ.nodup_edgeList)).1
    rw [edgeList_restrictEdgeOrdering hsub_e σ (fun x ↦ decide (x ∈ U \ {e.val}))
      (fun _ ↦ decide_eq_true_iff), hcons, List.filter_cons_of_neg (by simp),
      List.filter_eq_self.mpr fun x hx ↦ decide_eq_true_eq.mpr
        ⟨(σ.mem_edgeList_iff).mp (hcons ▸ List.mem_cons_of_mem e.val hx),
          fun hxe ↦ he_not_tail (hxe ▸ hx)⟩]
  have hae_fib : (fun σ : EdgeOrdering U ↦ H.freeProcessGreedyScan F G σ.edgeList) =ᵐ[
      uniformOn (fiber e)] (scanNext ∘ restrictEdgeOrdering hsub_e) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := (fiber e)ᶜ) (fun σ hσ hmem ↦ hσ ?_) ?_
    · dsimp only [Function.comp_apply, scanNext]
      rw [hlist_on_fib σ hmem, freeProcessGreedyScan_cons, freeProcessGreedyStep_of_mem e.property]
    · rw [ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)]; exact Set.inter_compl_self _
  have hsub_open : H.openEdgeSet F (G ⊔ fromEdgeSet {e.val}) ⊆ U \ {e.val} := fun x hx ↦ by
    have hx' := openEdgeSet_anti_of_le (le_sup_left : G ≤ G ⊔ fromEdgeSet {e.val}) hx
    rw [edgeSet_sup_fromEdgeSet_of_mem_diff
      (H.openEdgeSet_subset_diff_edgeSet F G e.property)] at hx'
    exact ⟨hx'.1, fun hxe ↦ hx'.2 (Set.mem_insert_iff.mpr (Or.inl hxe))⟩
  rw [Measure.map_congr hae_fib,
    ← Measure.map_map (measurable_of_countable scanNext) (measurable_of_countable _), htail_law e,
    ← map_restrictEdgeOrdering_edgeOrderingUniformMeasure hsub_open,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1; funext σ'; dsimp only [Function.comp_apply, scanNext]
  rw [edgeList_restrictEdgeOrdering hsub_open σ'
      (fun x ↦ decide (x ∈ H.openEdgeSet F (G ⊔ fromEdgeSet {e.val}))) (fun _ ↦ decide_eq_true_iff),
    freeProcessGreedyScan_filter (fun _ hx ↦ decide_eq_true_eq.mpr hx)]
private lemma map_freeProcessGreedyScan_empty (H : SimpleGraph V) (F : SimpleGraph W)
    (G₀ : SimpleGraph V) : (edgeOrderingUniformMeasure (∅ : Set (Sym2 V))).map
      (fun σ ↦ H.freeProcessGreedyScan F G₀ σ.edgeList) = Measure.dirac G₀ := by
  rw [show (fun σ : EdgeOrdering (∅ : Set (Sym2 V)) ↦ H.freeProcessGreedyScan F G₀ σ.edgeList) =
    fun _ ↦ G₀ from funext fun σ ↦ by
      rw [List.eq_nil_of_length_eq_zero (l := σ.edgeList) (by simp), freeProcessGreedyScan_nil],
    Measure.map_const, measure_univ, one_smul]
private lemma map_freeProcessGreedyScan_openEdgeSet_aux (H : SimpleGraph V) (F : SimpleGraph W) :
    ∀ (n : ℕ) {G₀ : SimpleGraph V}, (H.edgeSet \ G₀.edgeSet).ncard = n →
      (edgeOrderingUniformMeasure (H.openEdgeSet F G₀)).map
        (fun σ ↦ H.freeProcessGreedyScan F G₀ σ.edgeList) = H.freeProcessLawFrom F G₀
  | 0, G₀, hn => by
    have hopen := Set.eq_empty_of_subset (H.openEdgeSet_subset_diff_edgeSet F G₀)
      ((Set.ncard_eq_zero (Set.toFinite _)).mp hn)
    rw [freeProcessLawFrom_of_openEdgeSet_eq_empty hopen, hopen, map_freeProcessGreedyScan_empty]
  | n + 1, G₀, hn => by
    by_cases hne : (H.openEdgeSet F G₀).Nonempty
    · rw [map_freeProcessGreedyScan_openEdgeSet_step hne, freeProcessLawFrom_eq_bind_step,
        freeProcessStepMeasure_of_nonempty hne]
      refine Measure.bind_congr_right ?_; rw [Filter.EventuallyEq, ae_iff]
      refine measure_mono_null (t := (H.freeProcessNextGraphs F G₀)ᶜ) (fun G₁ hG₁ hmem ↦ hG₁ ?_) ?_
      · obtain ⟨e, he, rfl⟩ := mem_freeProcessNextGraphs.mp hmem
        have := ncard_diff_edgeSet_sup_fromEdgeSet_add_one
          (H.openEdgeSet_subset_diff_edgeSet F G₀ he)
        exact map_freeProcessGreedyScan_openEdgeSet_aux H F n (by omega)
      · rw [ProbabilityTheory.uniformOn_eq_zero_iff (Set.toFinite _)]; exact Set.inter_compl_self _
    · have hopen := Set.not_nonempty_iff_eq_empty.mp hne
      rw [freeProcessLawFrom_of_openEdgeSet_eq_empty hopen, hopen, map_freeProcessGreedyScan_empty]

/-- General candidate-ordering coupling from an arbitrary initial state `G₀`. -/
theorem map_freeProcessGreedyScan_edgeOrderingUniformMeasure {H : SimpleGraph V}
    {F : SimpleGraph W} {G₀ : SimpleGraph V} {S : Set (Sym2 V)} (hS : H.openEdgeSet F G₀ ⊆ S) :
    (edgeOrderingUniformMeasure S).map (fun π : EdgeOrdering S ↦
      H.freeProcessGreedyScan F G₀ π.edgeList) = H.freeProcessLawFrom F G₀ := by
  classical
  rw [← map_freeProcessGreedyScan_openEdgeSet_aux H F (H.edgeSet \ G₀.edgeSet).ncard rfl,
    ← map_restrictEdgeOrdering_edgeOrderingUniformMeasure hS,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]
  congr 1; funext π; rw [Function.comp_apply,
    edgeList_restrictEdgeOrdering hS π (fun x ↦ decide (x ∈ H.openEdgeSet F G₀))
      (fun _ ↦ decide_eq_true_iff),
    freeProcessGreedyScan_filter (fun _ hx ↦ decide_eq_true_eq.mpr hx)]

/-- Uniform edge-ordering terminal law equivalence with `H.freeProcessLaw F`. -/
theorem map_freeProcessGreedy_edgeOrderingUniformMeasure (H : SimpleGraph V) (F : SimpleGraph W) :
    (edgeOrderingUniformMeasure H.edgeSet).map (H.freeProcessGreedy F) = H.freeProcessLaw F := by
  rw [freeProcessLaw_def]
  exact map_freeProcessGreedyScan_edgeOrderingUniformMeasure (H.openEdgeSet_subset_edgeSet F ⊥)

/-- Permutation-group terminal law equivalence on `Equiv.Perm H.edgeSet`. -/
theorem map_freeProcessGreedy_perm_uniformOn (H : SimpleGraph V) (F : SimpleGraph W)
    [MeasurableSpace (Equiv.Perm H.edgeSet)] [MeasurableSingletonClass (Equiv.Perm H.edgeSet)]
    (π₀ : EdgeOrdering H.edgeSet) :
    (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm H.edgeSet))).map
        (fun σ ↦ H.freeProcessGreedy F (σ • π₀)) = H.freeProcessLaw F := by
  have hsmul : (ProbabilityTheory.uniformOn (Set.univ : Set (Equiv.Perm H.edgeSet))).map (· • π₀) =
      edgeOrderingUniformMeasure H.edgeSet :=
    TauCeti.Probability.map_smul_uniformOn_univ (G := Equiv.Perm H.edgeSet) π₀
  rw [← H.map_freeProcessGreedy_edgeOrderingUniformMeasure F, ← hsmul,
    Measure.map_map (measurable_of_countable _) (measurable_of_countable _)]; rfl
private lemma mem_arrivalChamber_iff {H : SimpleGraph V} {π : EdgeOrdering H.edgeSet}
    {ω : H.edgeSet → ℝ} :
    ω ∈ arrivalChamber H π ↔ ∃ hω : Function.Injective ω, H.arrivalEdgeOrdering hω = π := by
  refine ⟨fun hπ ↦ ?_, fun ⟨hω, hEq⟩ ↦ hEq ▸ H.strictMono_comp_arrivalEdgeOrdering hω⟩
  have hω : Function.Injective ω := fun e₁ e₂ heq ↦ by
    have hcomp : (ω ∘ π) (π.symm e₁) = (ω ∘ π) (π.symm e₂) := by
      simp only [Function.comp_apply, EdgeOrdering.apply_symm_apply, heq]
    simpa only [EdgeOrdering.apply_symm_apply] using congrArg π (hπ.injective hcomp)
  exact ⟨hω, (eq_arrivalEdgeOrdering_of_strictMono hω hπ).symm⟩

/-- The injective arrival locus `H.injEdgeArrivalSet` is Borel measurable. -/
theorem measurableSet_injEdgeArrivalSet (H : SimpleGraph V) :
    MeasurableSet H.injEdgeArrivalSet := by
  have heq : H.injEdgeArrivalSet = ⋃ π : EdgeOrdering H.edgeSet, arrivalChamber H π := by
    ext ω; simp only [Set.mem_iUnion, mem_arrivalChamber_iff, mem_injEdgeArrivalSet]
    exact ⟨fun hω ↦ ⟨H.arrivalEdgeOrdering hω, hω, rfl⟩, fun ⟨_, hω, _⟩ ↦ hω⟩
  rw [heq]; exact MeasurableSet.iUnion (measurableSet_arrivalChamber H)
private lemma measurable_dite_arrivalEdgeOrdering {β : Type*} [Countable β] [MeasurableSpace β]
    (H : SimpleGraph V) (g : EdgeOrdering H.edgeSet → β) (b₀ : β) :
    Measurable (fun ω : H.edgeSet → ℝ ↦
      @dite _ (Function.Injective ω) (Classical.propDecidable _)
        (fun hω ↦ g (H.arrivalEdgeOrdering hω)) (fun _ ↦ b₀)) := by
  classical
  refine measurable_to_countable' fun b ↦ ?_
  have hpre : (fun ω : H.edgeSet → ℝ ↦
      if hω : Function.Injective ω then g (H.arrivalEdgeOrdering hω) else b₀) ⁻¹' {b} =
      (⋃ π : EdgeOrdering H.edgeSet, ⋃ (_ : g π = b), arrivalChamber H π) ∪
        (if b₀ = b then H.injEdgeArrivalSetᶜ else ∅) := by
    ext ω; by_cases hω : Function.Injective ω
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        mem_arrivalChamber_iff, dite_eq_left hω]
      exact ⟨fun h ↦ Or.inl ⟨H.arrivalEdgeOrdering hω, h, hω, rfl⟩,
        fun h ↦ h.elim (fun ⟨_, hg, _, hπ⟩ ↦ hπ ▸ hg) fun h2 ↦ by
          split_ifs at h2 <;> simp [mem_injEdgeArrivalSet, hω] at h2⟩
    · simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_iUnion,
        mem_arrivalChamber_iff, dite_eq_right hω]
      split_ifs with hb
      · exact ⟨fun _ ↦ Or.inr hω, fun _ ↦ hb⟩
      · exact ⟨fun h ↦ (hb h).elim, fun h ↦ h.elim (fun ⟨_, _, hω', _⟩ ↦ (hω hω').elim) False.elim⟩
  rw [hpre]; refine (MeasurableSet.iUnion fun π ↦ MeasurableSet.iUnion fun _ ↦
    measurableSet_arrivalChamber H π).union ?_
  split_ifs
  · exact H.measurableSet_injEdgeArrivalSet.compl
  · exact MeasurableSet.empty

/-- `H.freeProcessArrival F` is measurable from `H.edgeSet → ℝ` to `SimpleGraph V`. -/
@[fun_prop] theorem measurable_freeProcessArrival (H : SimpleGraph V) (F : SimpleGraph W) :
    Measurable (H.freeProcessArrival F) :=
  measurable_dite_arrivalEdgeOrdering H (H.freeProcessGreedy F) ⊥

/-- Arrival times under `H.edgeArrivalMeasure` are almost surely pairwise distinct. -/
theorem edgeArrivalMeasure_injEdgeArrivalSet (H : SimpleGraph V) :
    H.edgeArrivalMeasure H.injEdgeArrivalSet = 1 := by
  have hcompl_eq : H.injEdgeArrivalSetᶜ =
      ⋃ e : H.edgeSet, ⋃ f : H.edgeSet, ⋃ (_ : e ≠ f), {ω : H.edgeSet → ℝ | ω e = ω f} := by
    ext ω; simp only [Set.mem_compl_iff, mem_injEdgeArrivalSet, Function.Injective, Set.mem_iUnion,
      Set.mem_ofPred_eq]; push Not
    exact ⟨fun ⟨e, f, hef, hne⟩ ↦ ⟨e, f, hne, hef⟩, fun ⟨e, f, hne, hef⟩ ↦ ⟨e, f, hef, hne⟩⟩
  have hpair_zero : ∀ (e f : H.edgeSet), e ≠ f →
      H.edgeArrivalMeasure {ω : H.edgeSet → ℝ | ω e = ω f} = 0 := fun e f hne ↦ by
    let D : Set (ℝ × ℝ) := {p | p.1 = p.2}
    have hD : MeasurableSet D := measurableSet_eq_fun measurable_fst measurable_snd
    rw [show {ω : H.edgeSet → ℝ | ω e = ω f} = (fun ω : H.edgeSet → ℝ ↦ (ω e, ω f)) ⁻¹' D from rfl,
      ← Measure.map_apply ((measurable_pi_apply e).prodMk (measurable_pi_apply f)) hD,
      edgeArrivalMeasure_def, Measure.infinitePi_map_eval_prod hne, Measure.prod_apply hD]
    have hslice : ∀ x : ℝ,
        TauCeti.Probability.uniformMeasure 0 1 (Prod.mk x ⁻¹' D) = 0 := fun x ↦ by
      rw [show Prod.mk x ⁻¹' D = {x} by ext y; simp [D, eq_comm], uniformMeasure_zero_one_singleton]
    simp [hslice]
  rw [← prob_compl_eq_zero_iff H.measurableSet_injEdgeArrivalSet, hcompl_eq]
  exact measure_iUnion_null_iff.mpr fun e ↦ measure_iUnion_null_iff.mpr fun f ↦
    measure_iUnion_null_iff.mpr (hpair_zero e f)
private lemma map_arrivalEdgeOrdering_dite_eq_edgeOrderingUniformMeasure (H : SimpleGraph V)
    (π₀ : EdgeOrdering H.edgeSet) : (H.edgeArrivalMeasure.map fun ω : H.edgeSet → ℝ ↦
      by classical exact if hω : Function.Injective ω then H.arrivalEdgeOrdering hω else π₀) =
      edgeOrderingUniformMeasure H.edgeSet := by
  classical
  let Φ : (H.edgeSet → ℝ) → EdgeOrdering H.edgeSet :=
    fun ω ↦ if hω : Function.Injective ω then H.arrivalEdgeOrdering hω else π₀
  have hmeasΦ : Measurable Φ := measurable_dite_arrivalEdgeOrdering H id π₀
  let μ := H.edgeArrivalMeasure.map Φ
  have : IsProbabilityMeasure μ :=
    ⟨by rw [Measure.map_apply hmeasΦ .univ, Set.preimage_univ, measure_univ]⟩
  have hcompl_zero : H.edgeArrivalMeasure H.injEdgeArrivalSetᶜ = 0 :=
    (prob_compl_eq_zero_iff H.measurableSet_injEdgeArrivalSet).mpr
      H.edgeArrivalMeasure_injEdgeArrivalSet
  have hμ_sing : ∀ π : EdgeOrdering H.edgeSet,
      μ {π} = H.edgeArrivalMeasure (arrivalChamber H π) := fun π ↦ by
    rw [Measure.map_apply hmeasΦ (measurableSet_singleton π), ← Set.inter_union_compl (Φ ⁻¹' {π})
      H.injEdgeArrivalSet]
    have hcham : Φ ⁻¹' {π} ∩ H.injEdgeArrivalSet = arrivalChamber H π := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff,
        mem_injEdgeArrivalSet, mem_arrivalChamber_iff, Φ]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by simpa [dite_eq_left h2] using h1⟩,
        fun ⟨h2, h1⟩ ↦ ⟨by simp [dite_eq_left h2, h1], h2⟩⟩
    have hnull := measure_mono_null (Set.inter_subset_right (s := Φ ⁻¹' {π})) hcompl_zero
    rw [hcham]
    exact le_antisymm ((measure_union_le _ _).trans (by simp [hnull]))
      (measure_mono Set.subset_union_left)
  have hcham_perm : ∀ (σ : Equiv.Perm H.edgeSet) (π : EdgeOrdering H.edgeSet),
      H.edgeArrivalMeasure (arrivalChamber H (σ • π)) =
        H.edgeArrivalMeasure (arrivalChamber H π) := fun σ π ↦ by
    let θ : (H.edgeSet → ℝ) → (H.edgeSet → ℝ) := fun ω e ↦ ω (σ.symm e)
    have hpres : H.edgeArrivalMeasure.map θ = H.edgeArrivalMeasure := by
      rw [edgeArrivalMeasure_def]; exact Measure.map_infinitePi_infinitePi_of_inj σ.symm.injective
    conv_lhs => rw [← hpres, Measure.map_apply
      (measurable_pi_iff.mpr fun e ↦ measurable_pi_apply (σ.symm e))
      (measurableSet_arrivalChamber H (σ • π))]
    congr 1; ext ω; simp only [Set.mem_preimage, arrivalChamber, Set.mem_ofPred_eq]
    have hcomp : θ ω ∘ ⇑(σ • π).toEquiv = ω ∘ ⇑π.toEquiv := funext fun k ↦ by
      simp [θ, EdgeOrdering.smul_apply]
    rw [hcomp]
  refine eq_edgeOrderingUniformMeasure_of_perm_invariant fun σ ↦ ?_
  apply Measure.ext_of_singleton; intro π
  rw [Measure.map_apply (measurable_of_countable _) (measurableSet_singleton π)]
  have hpre : (σ • ·) ⁻¹' ({π} : Set (EdgeOrdering H.edgeSet)) = {σ⁻¹ • π} := by
    ext x; simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h ↦ by rw [← h, inv_smul_smul], fun h ↦ by rw [h, smul_inv_smul]⟩
  rw [hpre, hμ_sing (σ⁻¹ • π), hμ_sing π, hcham_perm]
private lemma map_dite_arrivalEdgeOrdering_eq_map_edgeOrderingUniformMeasure
    (H : SimpleGraph V) (g : EdgeOrdering H.edgeSet → SimpleGraph V) (G₀ : SimpleGraph V) :
    (H.edgeArrivalMeasure.map fun ω : H.edgeSet → ℝ ↦
      @dite _ (Function.Injective ω) (Classical.propDecidable _)
        (fun hω ↦ g (H.arrivalEdgeOrdering hω)) (fun _ ↦ G₀)) =
      (edgeOrderingUniformMeasure H.edgeSet).map g := by
  classical
  obtain ⟨π₀⟩ := (inferInstance : Nonempty (EdgeOrdering H.edgeSet))
  let Φ : (H.edgeSet → ℝ) → EdgeOrdering H.edgeSet :=
    fun ω ↦ if hω : Function.Injective ω then H.arrivalEdgeOrdering hω else π₀
  have hmeasΦ : Measurable Φ := measurable_dite_arrivalEdgeOrdering H id π₀
  have hae : (fun ω : H.edgeSet → ℝ ↦
      if hω : Function.Injective ω then g (H.arrivalEdgeOrdering hω) else G₀) =ᵐ[
        H.edgeArrivalMeasure] (g ∘ Φ) := by
    rw [Filter.EventuallyEq, ae_iff]
    refine measure_mono_null (t := H.injEdgeArrivalSetᶜ)
      (fun ω hω hinj ↦ hω (by simp [Φ, dite_eq_left (mem_injEdgeArrivalSet.mp hinj)]))
      ((prob_compl_eq_zero_iff H.measurableSet_injEdgeArrivalSet).mpr
        H.edgeArrivalMeasure_injEdgeArrivalSet)
  rw [Measure.map_congr hae, ← Measure.map_map (measurable_of_countable g) hmeasΦ,
    map_arrivalEdgeOrdering_dite_eq_edgeOrderingUniformMeasure H π₀]

/-- Continuous `Unif(0, 1)` arrival-time terminal law equivalence with `H.freeProcessLaw F`. -/
theorem map_freeProcessArrival_edgeArrivalMeasure (H : SimpleGraph V) (F : SimpleGraph W) :
    H.edgeArrivalMeasure.map (H.freeProcessArrival F) = H.freeProcessLaw F := by
  rw [← H.map_freeProcessGreedy_edgeOrderingUniformMeasure F]
  exact map_dite_arrivalEdgeOrdering_eq_map_edgeOrderingUniformMeasure H (H.freeProcessGreedy F) ⊥

/-- Prefix pushforward equivalence between `H.edgeArrivalMeasure` and
`edgeOrderingUniformMeasure H.edgeSet` at any prefix length `j : ℕ`. -/
theorem map_freeProcessGreedyPrefix_arrivalEdgeOrdering (H : SimpleGraph V) (F : SimpleGraph W)
    (j : ℕ) : (H.edgeArrivalMeasure.map fun ω : H.edgeSet → ℝ ↦ by
      classical
      exact if hω : Function.Injective ω then
        H.freeProcessGreedyPrefix F (H.arrivalEdgeOrdering hω) j else ⊥) =
      (edgeOrderingUniformMeasure H.edgeSet).map
        (fun π : EdgeOrdering H.edgeSet ↦ H.freeProcessGreedyPrefix F π j) :=
  map_dite_arrivalEdgeOrdering_eq_map_edgeOrderingUniformMeasure H
    (fun π ↦ H.freeProcessGreedyPrefix F π j) ⊥
end ArrivalOrderingAndEquivalence

/-! ### 4. Local non-last-arrival criterion and copy-neighborhood independence -/
section LocalGoodDefs
variable {V W : Type*}
section ExplicitLocalGood
variable (H : SimpleGraph V) (F : SimpleGraph W)

/-- Local non-last-arrival criterion: `e : H.edgeSet` is locally good for `F` under `ω` if every
copy `c : F.Copy H` whose mapped edge set `Sym2.map c '' F.edgeSet` contains `e.1` also contains
another edge `f ≠ e` of `H` with `ω e < ω f`. -/
def IsLocalGoodEdge (ω : H.edgeSet → ℝ) (e : H.edgeSet) : Prop :=
  ∀ c : F.Copy H, e.val ∈ Sym2.map c '' F.edgeSet →
    ∃ f : H.edgeSet, f.val ∈ Sym2.map c '' F.edgeSet ∧ f ≠ e ∧ ω e < ω f
theorem isLocalGoodEdge_def (ω : H.edgeSet → ℝ) (e : H.edgeSet) : H.IsLocalGoodEdge F ω e =
    (∀ c : F.Copy H, e.val ∈ Sym2.map c '' F.edgeSet →
      ∃ f : H.edgeSet, f.val ∈ Sym2.map c '' F.edgeSet ∧ f ≠ e ∧ ω e < ω f) := rfl

/-- Forbidden copy neighborhood of `e : H.edgeSet` in `H` relative to `F`. -/
def forbiddenCopyNeighborhood (e : H.edgeSet) : Set H.edgeSet :=
  insert e {f : H.edgeSet | ∃ c : F.Copy H,
    e.val ∈ Sym2.map c '' F.edgeSet ∧ f.val ∈ Sym2.map c '' F.edgeSet}
theorem forbiddenCopyNeighborhood_def (e : H.edgeSet) : H.forbiddenCopyNeighborhood F e =
    insert e {f : H.edgeSet | ∃ c : F.Copy H,
      e.val ∈ Sym2.map c '' F.edgeSet ∧ f.val ∈ Sym2.map c '' F.edgeSet} := rfl

/-- Every host edge `e` belongs to `H.forbiddenCopyNeighborhood F e`. -/
theorem mem_self_forbiddenCopyNeighborhood (e : H.edgeSet) :
    e ∈ H.forbiddenCopyNeighborhood F e := Set.mem_insert e _
end ExplicitLocalGood
@[simp, grind =] theorem isLocalGoodEdge_iff {H : SimpleGraph V} {F : SimpleGraph W}
    {ω : H.edgeSet → ℝ} {e : H.edgeSet} : H.IsLocalGoodEdge F ω e ↔
      ∀ c : F.Copy H, e.val ∈ Sym2.map c '' F.edgeSet →
        ∃ f : H.edgeSet, f.val ∈ Sym2.map c '' F.edgeSet ∧ f ≠ e ∧ ω e < ω f := Iff.rfl
@[simp, grind =] theorem mem_forbiddenCopyNeighborhood {H : SimpleGraph V} {F : SimpleGraph W}
    {e f : H.edgeSet} : f ∈ H.forbiddenCopyNeighborhood F e ↔ f = e ∨ ∃ c : F.Copy H,
        e.val ∈ Sym2.map c '' F.edgeSet ∧ f.val ∈ Sym2.map c '' F.edgeSet := Iff.rfl

/-- `H.IsLocalGoodEdge F ω e` depends on `ω` only through `H.forbiddenCopyNeighborhood F e`. -/
theorem isLocalGoodEdge_congr_on_neighborhood {H : SimpleGraph V} {F : SimpleGraph W}
    {e : H.edgeSet} {ω₁ ω₂ : H.edgeSet → ℝ}
    (h : ∀ f ∈ H.forbiddenCopyNeighborhood F e, ω₁ f = ω₂ f) :
    H.IsLocalGoodEdge F ω₁ e ↔ H.IsLocalGoodEdge F ω₂ e := by
  have he : ω₁ e = ω₂ e := h e (H.mem_self_forbiddenCopyNeighborhood F e)
  refine ⟨fun h₁ c hc ↦ ?_, fun h₂ c hc ↦ ?_⟩
  · obtain ⟨f, hf, hne, hlt⟩ := h₁ c hc
    exact ⟨f, hf, hne, by rwa [← he, ← h f (Or.inr ⟨c, hc, hf⟩)]⟩
  · obtain ⟨f, hf, hne, hlt⟩ := h₂ c hc
    exact ⟨f, hf, hne, by rwa [he, h f (Or.inr ⟨c, hc, hf⟩)]⟩
end LocalGoodDefs
section LocalGoodInclusion
variable {V W : Type*} [Finite V]

/-- Prefix inclusion for locally good edges once `((H.arrivalEdgeOrdering hω).symm e : ℕ) < j`. -/
theorem mem_edgeSet_freeProcessGreedyPrefix_of_isLocalGoodEdge {H : SimpleGraph V}
    {F : SimpleGraph W} {ω : H.edgeSet → ℝ} {e : H.edgeSet} {j : ℕ}
    (hFree : F.Free (⊥ : SimpleGraph V)) (hω : Function.Injective ω)
    (hgood : H.IsLocalGoodEdge F ω e) (hj : ((H.arrivalEdgeOrdering hω).symm e : ℕ) < j) :
    e.val ∈ (H.freeProcessGreedyPrefix F (H.arrivalEdgeOrdering hω) j).edgeSet := by
  let π := H.arrivalEdgeOrdering hω
  let k : Fin H.edgeSet.ncard := π.symm e
  let G := H.freeProcessGreedyPrefix F π k
  have hearlier : ∀ g : H.edgeSet, g.val ∈ G.edgeSet → ω g < ω e := fun g hg ↦ by
    have hg_pre := edgeSet_mono (H.freeProcessGreedyPrefix_le_unconstrainedPrefix F π k) hg
    rw [edgeSet_unconstrainedPrefix] at hg_pre; obtain ⟨s, hs, hsg⟩ := hg_pre
    have hslt : s < k := hs
    rw [← Subtype.ext hsg, ← π.apply_symm_apply e]
    exact (H.lt_iff_arrivalEdgeOrdering_lt hω).mp hslt
  have he_notG : e.val ∉ G.edgeSet := fun heG ↦ (hearlier e heG).false
  have he_open : e.val ∈ H.openEdgeSet F G := by
    rw [mem_openEdgeSet]; refine ⟨e.property, he_notG, fun ⟨c₀⟩ ↦ ?_⟩
    have hsup_le : G ⊔ fromEdgeSet {e.val} ≤ H := by
      refine sup_le (H.freeProcessGreedyPrefix_le F π k) fun u v huv ↦ ?_
      rw [fromEdgeSet_adj, Set.mem_singleton_iff] at huv; rw [← mem_edgeSet,
        huv.1]; exact e.property
    let c : F.Copy H := Copy.mk ⟨c₀, fun huv ↦ hsup_le (c₀.toHom.map_adj huv)⟩ c₀.injective
    have hmap_sub : Sym2.map c '' F.edgeSet ⊆ insert e.val G.edgeSet := by
      rintro _ ⟨x, hx, rfl⟩; induction x using Sym2.ind with | _ u v =>
      have hmem : s(c u, c v) ∈ (G ⊔ fromEdgeSet {e.val}).edgeSet := by
        rw [mem_edgeSet]; exact c₀.toHom.map_adj (by rwa [← mem_edgeSet])
      rwa [edgeSet_sup_fromEdgeSet_of_mem_diff ⟨e.property, he_notG⟩] at hmem
    by_cases he_in : e.val ∈ Sym2.map c '' F.edgeSet
    · obtain ⟨f, hf_in, hfe, hlt⟩ := hgood c he_in
      exact (hearlier f ((Set.mem_insert_iff.mp (hmap_sub hf_in)).resolve_left
        (fun hval ↦ hfe (Subtype.ext hval)))).not_gt hlt
    · refine H.free_freeProcessGreedyPrefix hFree π k ⟨Copy.mk ⟨c, fun {u v} huv ↦ ?_⟩ c.injective⟩
      have hmem : Sym2.map c s(u, v) ∈ Sym2.map c '' F.edgeSet :=
        ⟨s(u, v), by rwa [mem_edgeSet], rfl⟩
      exact G.mem_edgeSet.mp ((Set.mem_insert_iff.mp (hmap_sub hmem)).resolve_left
        (fun hEq ↦ he_in (hEq ▸ hmem)))
  have he_step : e.val ∈ (H.freeProcessGreedyPrefix F π ((k : ℕ) + 1)).edgeSet := by
    rw [freeProcessGreedyPrefix_succ, π.apply_symm_apply e, freeProcessGreedyStep_of_mem he_open,
      edgeSet_sup_fromEdgeSet_of_mem_diff ⟨e.property,
        he_notG⟩]; exact Set.mem_insert e.val G.edgeSet
  exact edgeSet_mono (H.freeProcessGreedyPrefix_mono F π (Nat.succ_le_of_lt hj)) he_step

/-- Threshold-count prefix inclusion for locally good edges with `ω e ≤ t` and
`{f : H.edgeSet | ω f ≤ t}.ncard ≤ j`. -/
theorem mem_edgeSet_freeProcessGreedyPrefix_of_isLocalGoodEdge_of_le {H : SimpleGraph V}
    {F : SimpleGraph W} {ω : H.edgeSet → ℝ} {e : H.edgeSet} {t : ℝ} {j : ℕ}
    (hFree : F.Free (⊥ : SimpleGraph V)) (hω : Function.Injective ω)
    (hgood : H.IsLocalGoodEdge F ω e) (ht : ω e ≤ t)
    (hcard : {f : H.edgeSet | ω f ≤ t}.ncard ≤ j) :
    e.val ∈ (H.freeProcessGreedyPrefix F (H.arrivalEdgeOrdering hω) j).edgeSet := by
  classical
  let π := H.arrivalEdgeOrdering hω
  have hk_lt_fin : (π.symm e : ℕ) < #{i : Fin H.edgeSet.ncard | (ω ∘ π) i ≤ t} :=
    (Tuple.lt_card_le_iff_apply_le_of_monotone
      (H.strictMono_comp_arrivalEdgeOrdering hω).monotone).mpr (by simpa [π] using ht)
  have hcard_eq : #{i : Fin H.edgeSet.ncard | (ω ∘ π) i ≤ t} =
      {f : H.edgeSet | ω f ≤ t}.ncard := by
    have himg : π '' {i : Fin H.edgeSet.ncard | (ω ∘ π) i ≤ t} = {f : H.edgeSet | ω f ≤ t} := by
      ext f; simp only [Set.mem_image, Set.mem_ofPred_eq, Function.comp_apply]
      exact ⟨fun ⟨i, hi, hif⟩ ↦ hif ▸ hi, fun hf ↦ ⟨π.symm f, by simpa using hf, by simp⟩⟩
    rw [← himg, Set.ncard_image_of_injective _ π.injective, ← Set.ncard_coe_finset]
    congr 1; ext i; simp
  exact mem_edgeSet_freeProcessGreedyPrefix_of_isLocalGoodEdge hFree hω hgood
    ((hk_lt_fin.trans_eq hcard_eq).trans_le hcard)

/-- Local non-last-arrival criterion for terminal edge inclusion in `H.freeProcessArrival F ω`. -/
theorem mem_edgeSet_freeProcessArrival_of_isLocalGoodEdge {H : SimpleGraph V}
    {F : SimpleGraph W} {ω : H.edgeSet → ℝ} {e : H.edgeSet}
    (hFree : F.Free (⊥ : SimpleGraph V)) (hω : Function.Injective ω)
    (hgood : H.IsLocalGoodEdge F ω e) : e.val ∈ (H.freeProcessArrival F ω).edgeSet :=
  freeProcessArrival_of_injective F hω ▸ freeProcessGreedyPrefix_ncard H F _ ▸
    mem_edgeSet_freeProcessGreedyPrefix_of_isLocalGoodEdge hFree hω hgood
      ((H.arrivalEdgeOrdering hω).symm e).isLt

/-- Deterministic lower bound on the terminal edge count from locally good edges. -/
theorem ncard_isLocalGoodEdge_le_freeProcessArrival {H : SimpleGraph V} {F : SimpleGraph W}
    {ω : H.edgeSet → ℝ} (hFree : F.Free (⊥ : SimpleGraph V)) (hω : Function.Injective ω) :
    {e : H.edgeSet | H.IsLocalGoodEdge F ω e}.ncard ≤ (H.freeProcessArrival F ω).edgeSet.ncard := by
  rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
  exact Set.ncard_le_ncard (fun _ ⟨e, he, hEq⟩ ↦
    hEq ▸ mem_edgeSet_freeProcessArrival_of_isLocalGoodEdge hFree hω he) (Set.toFinite _)
end LocalGoodInclusion
section LocalGoodIndependence
variable {V W : Type*} [Finite V] [Finite W]
private lemma measurableSet_blockSigma_isLocalGoodEdge (H : SimpleGraph V) (F : SimpleGraph W)
    (e : H.edgeSet) : MeasurableSet[TauCeti.Probability.blockSigma
      (fun (f : H.edgeSet) (ω : H.edgeSet → ℝ) ↦ ω f) (H.forbiddenCopyNeighborhood F e)]
      {ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e} := by
  let Z : H.edgeSet → (H.edgeSet → ℝ) → ℝ := fun f ω ↦ ω f
  let 𝔪 := TauCeti.Probability.blockSigma Z (H.forbiddenCopyNeighborhood F e)
  have : Finite (F.Copy H) := Finite.of_injective (fun c : F.Copy H ↦ (c : W → V))
    DFunLike.coe_injective
  have heq : {ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e} =
      ⋂ (c : F.Copy H) (_ : e.val ∈ Sym2.map c '' F.edgeSet),
        ⋃ (f : H.edgeSet) (_ : f.val ∈ Sym2.map c '' F.edgeSet ∧ f ≠ e),
          {ω : H.edgeSet → ℝ | ω e < ω f} := by
    ext ω; simp only [Set.mem_ofPred_eq, isLocalGoodEdge_iff, Set.mem_iInter, Set.mem_iUnion,
      exists_prop, and_assoc]
  rw [heq]
  refine @MeasurableSet.iInter _ _ 𝔪 _ _ fun c ↦ @MeasurableSet.iInter _ _ 𝔪 _ _ fun hc ↦
    @MeasurableSet.iUnion _ _ 𝔪 _ _ fun f ↦ @MeasurableSet.iUnion _ _ 𝔪 _ _ fun hf ↦ ?_
  exact (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z)
    (H.mem_self_forbiddenCopyNeighborhood F e)).prodMk
    (TauCeti.Probability.measurable_blockSigma_of_mem (Z := Z) (Or.inr ⟨c, hc, hf.1⟩))
    measurableSet_lt'

/-- On finite vertex types `V` and `W`, `{ω | H.IsLocalGoodEdge F ω e}` is Borel measurable. -/
theorem measurableSet_setOf_isLocalGoodEdge (H : SimpleGraph V) (F : SimpleGraph W)
    (e : H.edgeSet) : MeasurableSet {ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e} :=
  TauCeti.Probability.blockSigma_le (H.forbiddenCopyNeighborhood F e)
    (fun f _ ↦ measurable_pi_apply f) _ (measurableSet_blockSigma_isLocalGoodEdge H F e)

/-- Disjoint forbidden-copy neighborhoods imply `IndepSet` of the local-good-edge events. -/
theorem indepSet_isLocalGoodEdge_of_disjoint {H : SimpleGraph V} {F : SimpleGraph W}
    {e₁ e₂ : H.edgeSet}
    (hdisj : Disjoint (H.forbiddenCopyNeighborhood F e₁) (H.forbiddenCopyNeighborhood F e₂)) :
    ProbabilityTheory.IndepSet {ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e₁}
      {ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e₂} H.edgeArrivalMeasure :=
  (TauCeti.Probability.indep_blockSigma_of_disjoint H.iIndepFun_eval_edgeArrivalMeasure
    (fun f ↦ measurable_pi_apply f) hdisj).indepSet_of_measurableSet
    (measurableSet_blockSigma_isLocalGoodEdge H F e₁)
    (measurableSet_blockSigma_isLocalGoodEdge H F e₂)
/-- Disjoint forbidden-copy neighborhoods imply independence of the local-good indicators. -/
theorem indepFun_indicator_isLocalGoodEdge_of_disjoint {H : SimpleGraph V} {F : SimpleGraph W}
    {e₁ e₂ : H.edgeSet}
    (hdisj : Disjoint (H.forbiddenCopyNeighborhood F e₁) (H.forbiddenCopyNeighborhood F e₂)) :
    ProbabilityTheory.IndepFun
      ({ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e₁}.indicator (1 : (H.edgeSet → ℝ) → ℝ))
      ({ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e₂}.indicator (1 : (H.edgeSet → ℝ) → ℝ))
      H.edgeArrivalMeasure := by
  let Z := fun (f : H.edgeSet) (ω : H.edgeSet → ℝ) ↦ ω f
  refine TauCeti.Probability.indepFun_of_measurable_blockSigma
    (H.iIndepFun_eval_edgeArrivalMeasure.precomp Subtype.val_injective)
    (fun f _ ↦ measurable_pi_apply f) hdisj
    ((@measurable_const ℝ (H.edgeSet → ℝ) _
      (TauCeti.Probability.blockSigma Z (H.forbiddenCopyNeighborhood F e₁)) 1).indicator
      (measurableSet_blockSigma_isLocalGoodEdge H F e₁))
    ((@measurable_const ℝ (H.edgeSet → ℝ) _
      (TauCeti.Probability.blockSigma Z (H.forbiddenCopyNeighborhood F e₂)) 1).indicator
      (measurableSet_blockSigma_isLocalGoodEdge H F e₂))
/-- Real-valued probability factorization for local-good-edge events on disjoint neighborhoods. -/
theorem edgeArrivalMeasure_real_inter_isLocalGoodEdge_of_disjoint {H : SimpleGraph V}
    {F : SimpleGraph W} {e₁ e₂ : H.edgeSet}
    (hdisj : Disjoint (H.forbiddenCopyNeighborhood F e₁) (H.forbiddenCopyNeighborhood F e₂)) :
    H.edgeArrivalMeasure.real ({ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e₁} ∩
        {ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e₂}) =
      H.edgeArrivalMeasure.real {ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e₁} *
        H.edgeArrivalMeasure.real {ω : H.edgeSet → ℝ | H.IsLocalGoodEdge F ω e₂} := by
  rw [measureReal_def, (indepSet_isLocalGoodEdge_of_disjoint hdisj).measure_inter_eq_mul,
    ENNReal.toReal_mul, ← measureReal_def, ← measureReal_def]
end LocalGoodIndependence
end SimpleGraph

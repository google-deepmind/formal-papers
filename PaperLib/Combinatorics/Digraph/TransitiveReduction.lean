module

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.Components
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Cover

/-!
# Transitive Reductions of Partial Orders and Directed Graphs

This module develops the order-theoretic and digraph-theoretic theory of transitive reductions on
arbitrary, interval-finite, countable, and finite carriers, together with computable finite
approximations and stabilization on monotone exhaustions:

1. **Transitive reductions on partial orders (`Order.IsTransitiveReduction`)**:
   characterization `Order.isTransitiveReduction_iff_covBy_and_transGen` showing that any transitive
   reduction of `(· < ·)` equals the cover relation `(· ⋖ ·)`; existence and uniqueness
   `Order.existsUnique_isTransitiveReduction_of_isIntervalFinite` on interval-finite partial orders
   (`Order.IsIntervalFinite`); nonexistence
   `Order.not_exists_isTransitiveReduction_of_denselyOrdered` on nontrivial densely ordered partial
   orders; and existence of maximal cover chains
   `Order.exists_maximal_covBy_chain_of_isIntervalFinite`.
2. **Digraph reachability and transitive reductions (`Digraph.IsDigraphTransitiveReduction`)**:
   reflexive-transitive reachability `Digraph.Reachable` and positive-length reachability
   `Digraph.StrictReach`; subdigraph transitive reductions `Digraph.IsDigraphTransitiveReduction`,
   converse invariance `Digraph.isDigraphTransitiveReduction_reverse`, uniqueness of the cover
   digraph `Digraph.isDigraphTransitiveReduction_lt_covBy_of_isIntervalFinite`, and the
   edge-removability characterization `Digraph.reachable_deleteEdge_iff_exists_between` for
   `Digraph.deleteEdge`.
3. **Bounded walk lengths, minimal edges, and countable topological sorting**:
   uniform walk-length bounds `Digraph.IsBoundedWalkLength`, acyclicity and maximal walks
   `Digraph.exists_maximal_arrowWalk_of_boundedWalkLength`, unique transitive reductions via
   non-bypassable arcs `Digraph.minimalEdges`, pointwise stabilization on monotone exhaustions
   `Digraph.adj_minimalEdges_iff_eventually_of_iSup`, and rational topological labelings
   `Digraph.exists_rat_labeling_of_isAcyclic` on countable acyclic digraphs.
4. **Computable finite reduction and stabilization**:
   Boolean bounded-step reachability `Digraph.reachBool`, the computable candidate subdigraph
   `Digraph.finiteCandidateReduction` coinciding with `Digraph.minimalEdges`, finiteness reflection
   `Digraph.arcSet_finite_of_isDigraphTransitiveReduction_of_arcSet_finite`, and finite-stage
   stabilization `Digraph.stabilization_of_iSup_of_finite_transitiveReduction` and
   `Digraph.stabilization_finiteCandidateReduction_of_exhaustion`.

## Main declarations

- `Order.IsTransitiveReduction`, `Order.IsIntervalFinite`,
  `Order.isTransitiveReduction_iff_covBy_and_transGen`,
  `Order.transGen_covBy_eq_lt_of_isIntervalFinite`,
  `Order.existsUnique_isTransitiveReduction_of_isIntervalFinite`,
  `Order.not_exists_isTransitiveReduction_of_denselyOrdered`,
  `Order.exists_maximal_covBy_chain_of_isIntervalFinite`
- `Digraph.Reachable`, `Digraph.StrictReach`, `Digraph.IsDigraphTransitiveReduction`,
  `Digraph.isDigraphTransitiveReduction_reverse`,
  `Digraph.isDigraphTransitiveReduction_lt_covBy_of_isIntervalFinite`
- `Digraph.deleteEdge`, `Digraph.reachable_deleteEdge_iff_exists_between`
- `Digraph.IsBoundedWalkLength`, `Digraph.isAcyclic_of_isBoundedWalkLength`,
  `Digraph.exists_maximal_arrowWalk_of_boundedWalkLength`
- `Digraph.minimalEdges`, `Digraph.minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength`,
  `Digraph.existsUnique_isDigraphTransitiveReduction_of_boundedWalkLength`
- `Digraph.reachable_iSup_iff_exists`,
  `Digraph.existsUnique_isDigraphTransitiveReduction_of_iSup_of_boundedWalkLength`,
  `Digraph.adj_minimalEdges_iff_eventually_of_iSup`
- `Digraph.exists_rat_labeling_of_isAcyclic`
- `Digraph.reachBool`, `Digraph.reachBool_card_iff_reachable`,
  `Digraph.finiteCandidateReduction`, `Digraph.finiteCandidateReduction_eq_minimalEdges`,
  `Digraph.finiteCandidateReduction_isDigraphTransitiveReduction`,
  `Digraph.arcSet_finite_of_isDigraphTransitiveReduction_of_arcSet_finite`,
  `Digraph.stabilization_of_iSup_of_finite_transitiveReduction`,
  `Digraph.stabilization_finiteCandidateReduction_of_exhaustion`

## References

* Shravan Luckraz, *Time Structure in Infinite Extensive Games*, arXiv:2606.26582 (2026) (source
  licensed under CC BY 4.0).
-/

public section

open Function Relation

namespace Order

section TransitiveReductionPosets

variable {X : Type*}

/-- A binary relation `F` on `X` is a transitive reduction of `r` if the positive transitive
closure `Relation.TransGen F` equals `r` and `F` is minimal among all relations on `X` with this
property. -/
def IsTransitiveReduction (r F : X → X → Prop) : Prop :=
  TransGen F = r ∧ ∀ F' : X → X → Prop, F' ≤ F → TransGen F' = r → F' = F

/-- Definitional expansion of `Order.IsTransitiveReduction`. -/
lemma isTransitiveReduction_def (r F : X → X → Prop) :
    IsTransitiveReduction r F =
      (TransGen F = r ∧ ∀ F' : X → X → Prop, F' ≤ F → TransGen F' = r → F' = F) := by
  unfold IsTransitiveReduction; rfl

/-- Characterization of `Order.IsTransitiveReduction`. -/
@[simp, grind =]
theorem isTransitiveReduction_iff {r F : X → X → Prop} :
    IsTransitiveReduction r F ↔
      TransGen F = r ∧ ∀ F' : X → X → Prop, F' ≤ F → TransGen F' = r → F' = F := by
  unfold IsTransitiveReduction; rfl

/-- A partial order `X` is interval-finite if every closed interval `Set.Icc x y` with `x < y`
is finite. -/
def IsIntervalFinite (X : Type*) [PartialOrder X] : Prop :=
  ∀ x y : X, x < y → (Set.Icc x y).Finite

/-- Definitional expansion of `Order.IsIntervalFinite`. -/
lemma isIntervalFinite_def (X : Type*) [PartialOrder X] :
    IsIntervalFinite X = ∀ x y : X, x < y → (Set.Icc x y).Finite := by
  unfold IsIntervalFinite; rfl

/-- Characterization of `Order.IsIntervalFinite`. -/
@[simp, grind =]
theorem isIntervalFinite_iff (X : Type*) [PartialOrder X] :
    IsIntervalFinite X ↔ ∀ x y : X, x < y → (Set.Icc x y).Finite := by
  unfold IsIntervalFinite; rfl

/-- Every finite partial order is interval-finite. -/
theorem isIntervalFinite_of_finite (X : Type*) [PartialOrder X] [Finite X] :
    IsIntervalFinite X :=
  fun x y _ ↦ Set.toFinite (Set.Icc x y)

/-- Every relation on a partial order whose positive transitive closure equals `(· < ·)`
contains the cover relation `(· ⋖ ·)`. -/
theorem covBy_le_of_transGen_eq_lt [PartialOrder X] {F : X → X → Prop}
    (hF : TransGen F = (· < ·)) : (· ⋖ ·) ≤ F := by
  have hlt : ∀ a b : X, TransGen F a b ↔ a < b :=
    fun a b ↦ iff_of_eq (congrFun (congrFun hF a) b)
  intro x y hxy
  obtain ⟨z, hxz, hzy⟩ := TransGen.head'_iff.mp ((hlt x y).mpr hxy.lt)
  rcases eq_or_ne z y with rfl | hne
  · exact hxz
  · have hlt₁ : x < z := (hlt x z).mp (TransGen.single hxz)
    have hlt₂ : z < y :=
      (hlt z y).mp ((reflTransGen_iff_eq_or_transGen.mp hzy).resolve_left hne.symm)
    exact (hxy.2 hlt₁ hlt₂).elim

private lemma transGen_deletePair_of_lt_right [PartialOrder X] {F : X → X → Prop}
    (hF : TransGen F = (· < ·)) {x y a b : X} (hab : TransGen F a b) (hby : b < y) :
    TransGen (fun u v ↦ F u v ∧ ¬ (u = x ∧ v = y)) a b := by
  have hlt : ∀ u v : X, TransGen F u v ↔ u < v :=
    fun u v ↦ iff_of_eq (congrFun (congrFun hF u) v)
  induction hab with
  | single huv => exact TransGen.single ⟨huv, fun h ↦ (h.2 ▸ hby).false⟩
  | @tail c d _ hcd ih =>
    exact (ih (((hlt c d).mp (TransGen.single hcd)).trans hby)).tail
      ⟨hcd, fun h ↦ (h.2 ▸ hby).false⟩

private lemma transGen_deletePair_of_lt_left [PartialOrder X] {F : X → X → Prop}
    (hF : TransGen F = (· < ·)) {x y a b : X} (hab : TransGen F a b) (hxa : x < a) :
    TransGen (fun u v ↦ F u v ∧ ¬ (u = x ∧ v = y)) a b := by
  have hlt : ∀ u v : X, TransGen F u v ↔ u < v :=
    fun u v ↦ iff_of_eq (congrFun (congrFun hF u) v)
  suffices haux : ∀ z : X, TransGen F z b → x < z →
      TransGen (fun u v ↦ F u v ∧ ¬ (u = x ∧ v = y)) z b from haux a hab hxa
  intro z hzb
  refine TransGen.head_induction_on hzb ?_ ?_
  · intro u hu hxu; exact TransGen.single ⟨hu, fun h ↦ (h.1 ▸ hxu).false⟩
  · intro u v huv _ ih hxu
    exact TransGen.head ⟨huv, fun h ↦ (h.1 ▸ hxu).false⟩
      (ih (hxu.trans ((hlt u v).mp (TransGen.single huv))))

/-- Every transitive reduction of `(· < ·)` on a partial order is contained in `(· ⋖ ·)`. -/
theorem le_covBy_of_isTransitiveReduction [PartialOrder X] {F : X → X → Prop}
    (hTR : IsTransitiveReduction (· < ·) F) : F ≤ (· ⋖ ·) := by
  rw [isTransitiveReduction_iff] at hTR
  have hlt : ∀ u v : X, TransGen F u v ↔ u < v :=
    fun u v ↦ iff_of_eq (congrFun (congrFun hTR.1 u) v)
  intro x y hxy
  by_contra hncov
  obtain ⟨z, hxz, hzy⟩ := exists_lt_lt_of_not_covBy ((hlt x y).mp (TransGen.single hxy)) hncov
  let F' : X → X → Prop := fun u v ↦ F u v ∧ ¬ (u = x ∧ v = y)
  have hle : F' ≤ F := fun _ _ h ↦ h.1
  have hbridge : TransGen F' x y :=
    (transGen_deletePair_of_lt_right hTR.1 ((hlt x z).mpr hxz) hzy).trans
      (transGen_deletePair_of_lt_left hTR.1 ((hlt z y).mpr hzy) hxz)
  have htr' : TransGen F' = (· < ·) := by
    ext a b
    refine ⟨fun h ↦ (hlt a b).mp (TransGen.mono hle a b h), fun hab ↦ ?_⟩
    have hF : TransGen F a b := (hlt a b).mpr hab
    induction hF with
    | @single c huv =>
      by_cases heq : a = x ∧ c = y
      · rcases heq with ⟨rfl, rfl⟩; exact hbridge
      · exact TransGen.single ⟨huv, heq⟩
    | @tail c d hcd hde ih =>
      have hcd' := ih ((hlt a c).mp hcd)
      by_cases heq : c = x ∧ d = y
      · rcases heq with ⟨rfl, rfl⟩; exact hcd'.trans hbridge
      · exact hcd'.tail ⟨hde, heq⟩
  have hnot : ¬ F' x y := fun h ↦ h.2 ⟨rfl, rfl⟩
  rw [hTR.2 F' hle htr'] at hnot
  exact hnot hxy

/-- Characterization of transitive reductions on any partial order: `F` is a transitive
reduction of `(· < ·)` if and only if `F = (· ⋖ ·)` and `TransGen (· ⋖ ·) = (· < ·)`. -/
theorem isTransitiveReduction_iff_covBy_and_transGen [PartialOrder X] {F : X → X → Prop} :
    IsTransitiveReduction (· < ·) F ↔
      F = (· ⋖ ·) ∧ TransGen (· ⋖ · : X → X → Prop) = (· < ·) := by
  constructor
  · intro hTR
    have h₁ : (· ⋖ ·) ≤ F := covBy_le_of_transGen_eq_lt (isTransitiveReduction_iff.mp hTR).1
    have heq : F = (· ⋖ ·) := le_antisymm (le_covBy_of_isTransitiveReduction hTR) h₁
    exact ⟨heq, heq ▸ (isTransitiveReduction_iff.mp hTR).1⟩
  · rintro ⟨rfl, hcov⟩
    rw [isTransitiveReduction_iff]
    exact ⟨hcov, fun F' hle hF' ↦ le_antisymm hle (covBy_le_of_transGen_eq_lt hF')⟩

/-- On any partial order, every transitive reduction of `(· < ·)` equals `(· ⋖ ·)`. -/
theorem eq_covBy_of_isTransitiveReduction [PartialOrder X] {F : X → X → Prop}
    (hTR : IsTransitiveReduction (· < ·) F) : F = (· ⋖ ·) :=
  (isTransitiveReduction_iff_covBy_and_transGen.mp hTR).1

/-- In an interval-finite partial order, the positive transitive closure of `(· ⋖ ·)` equals
`(· < ·)`. -/
theorem transGen_covBy_eq_lt_of_isIntervalFinite [PartialOrder X]
    (hfin : IsIntervalFinite X) :
    TransGen (· ⋖ · : X → X → Prop) = (· < ·) := by
  classical
  rw [isIntervalFinite_iff] at hfin
  ext x y
  refine ⟨fun h ↦ ?_, fun hxy ↦ ?_⟩
  · induction h with
    | single hcov => exact hcov.lt
    | tail _ hbc ih => exact ih.trans hbc.lt
  · have hmain : ∀ n (a b : X) (hab : a < b), (hfin a b hab).toFinset.card ≤ n →
        TransGen (· ⋖ ·) a b := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
        intro a b hab hcard
        by_cases hcov : a ⋖ b
        · exact TransGen.single hcov
        · obtain ⟨z, haz, hzb⟩ := exists_lt_lt_of_not_covBy hab hcov
          have hss₁ : (hfin a z haz).toFinset ⊂ (hfin a b hab).toFinset :=
            (Finset.ssubset_iff_of_subset fun w hw ↦ by
              simp only [Set.Finite.mem_toFinset, Set.mem_Icc] at hw ⊢
              exact ⟨hw.1, hw.2.trans hzb.le⟩).mpr
              ⟨b, by simp [Set.Finite.mem_toFinset, hab.le],
                by simp [Set.Finite.mem_toFinset, hzb.not_ge]⟩
          have hss₂ : (hfin z b hzb).toFinset ⊂ (hfin a b hab).toFinset :=
            (Finset.ssubset_iff_of_subset fun w hw ↦ by
              simp only [Set.Finite.mem_toFinset, Set.mem_Icc] at hw ⊢
              exact ⟨haz.le.trans hw.1, hw.2⟩).mpr
              ⟨a, by simp [Set.Finite.mem_toFinset, hab.le],
                by simp [Set.Finite.mem_toFinset, haz.not_ge]⟩
          exact (ih _ (lt_of_lt_of_le (Finset.card_lt_card hss₁) hcard) a z haz le_rfl).trans
            (ih _ (lt_of_lt_of_le (Finset.card_lt_card hss₂) hcard) z b hzb le_rfl)
    exact hmain _ x y hxy le_rfl

/-- In an interval-finite partial order, `(· ⋖ ·)` is a transitive reduction of `(· < ·)`. -/
theorem covBy_isTransitiveReduction_of_isIntervalFinite [PartialOrder X]
    (hfin : IsIntervalFinite X) :
    IsTransitiveReduction (· < · : X → X → Prop) (· ⋖ ·) :=
  isTransitiveReduction_iff_covBy_and_transGen.mpr
    ⟨rfl, transGen_covBy_eq_lt_of_isIntervalFinite hfin⟩

/-- In an interval-finite partial order, `(· < ·)` admits a unique transitive reduction, namely
`(· ⋖ ·)`. -/
theorem existsUnique_isTransitiveReduction_of_isIntervalFinite [PartialOrder X]
    (hfin : IsIntervalFinite X) :
    ∃! F : X → X → Prop, IsTransitiveReduction (· < ·) F :=
  ⟨(· ⋖ ·), covBy_isTransitiveReduction_of_isIntervalFinite hfin,
    fun _ hF ↦ eq_covBy_of_isTransitiveReduction hF⟩

/-- Any densely ordered partial order with at least one strict pair `x < y` admits no transitive
reduction of `(· < ·)`. -/
theorem not_exists_isTransitiveReduction_of_denselyOrdered [PartialOrder X] [DenselyOrdered X]
    {x y : X} (hxy : x < y) :
    ¬ ∃ F : X → X → Prop, IsTransitiveReduction (· < ·) F := by
  rintro ⟨F, hTR⟩
  have hcov := (isTransitiveReduction_iff_covBy_and_transGen.mp hTR).2
  have htr : TransGen (· ⋖ · : X → X → Prop) x y :=
    (iff_of_eq (congrFun (congrFun hcov x) y)).mpr hxy
  obtain ⟨z, hxz, -⟩ := TransGen.head'_iff.mp htr
  exact not_covBy_of_denselyOrdered hxz

private lemma sublist_eq_of_isChain_covBy [PartialOrder X] :
    ∀ (l l' : List X), l.IsChain (· ⋖ ·) → l'.IsChain (· < ·) →
      l.head? = l'.head? → l.getLast? = l'.getLast? → List.Sublist l l' → l = l' := by
  intro l
  induction l with
  | nil =>
    intro l' _ _ hhead _ _
    cases l' with
    | nil => rfl
    | cons _ _ => simp at hhead
  | cons a t ih =>
    intro l' hl hl' hhead hlast hsub
    cases l' with
    | nil => simp at hhead
    | cons b t' =>
      simp only [List.head?_cons, Option.some.injEq] at hhead
      subst hhead
      have ht : List.Sublist t t' := by
        cases hsub with
        | cons _ hsub' =>
          have hlt : a < a := (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hl')).1 a
            (hsub'.mem List.mem_cons_self)
          exact (lt_irrefl a hlt).elim
        | cons_cons _ hsub' => exact hsub'
      cases t with
      | nil =>
        cases t' with
        | nil => rfl
        | cons c t'' =>
          have hlast_a : a = (a :: c :: t'').getLast (by simp) := by
            simpa [List.getLast?_eq_some_getLast] using Option.some.inj hlast
          have hlt_mem : a < (a :: c :: t'').getLast (by simp) :=
            (List.pairwise_cons.mp (List.isChain_iff_pairwise.mp hl')).1 _ (by simp)
          exact (lt_irrefl a (hlast_a ▸ hlt_mem)).elim
      | cons c t₁ =>
        cases t' with
        | nil => simp at ht
        | cons d t₂ =>
          have hac : a ⋖ c := (List.isChain_cons_cons.mp hl).1
          have hcd : c = d := by
            by_contra hne
            cases ht with
            | cons _ hsub'' =>
              have had : a < d := (List.isChain_cons_cons.mp hl').1
              have hmem : c ∈ d :: t₂ :=
                (List.Sublist.cons _ hsub'').mem List.mem_cons_self
              rcases List.mem_cons.mp hmem with rfl | hmem'
              · exact hne rfl
              · exact hac.2 had ((List.pairwise_cons.mp (List.isChain_iff_pairwise.mp
                  (List.isChain_cons.mp hl').2)).1 c hmem')
            | cons_cons _ _ => exact hne rfl
          subst hcd
          exact congrArg (a :: ·) (ih (c :: t₂) (List.isChain_cons.mp hl).2
            (List.isChain_cons.mp hl').2 rfl
            (by simpa [List.getLast?_cons_cons] using hlast) ht)

/-- For any `x ≤ y` in an interval-finite partial order `X`, there exists a finite cover chain
from `x` to `y` that is maximal among all strictly increasing chains from `x` to `y` under
subsequence inclusion (`List.Sublist`). -/
theorem exists_maximal_covBy_chain_of_isIntervalFinite [PartialOrder X]
    (hfin : IsIntervalFinite X) {x y : X} (hxy : x ≤ y) :
    ∃ l : List X, l.head? = some x ∧ l.getLast? = some y ∧ l.IsChain (· ⋖ ·) ∧
      ∀ l' : List X, l'.IsChain (· < ·) → l'.head? = some x → l'.getLast? = some y →
        List.Sublist l l' → l = l' := by
  rcases hxy.eq_or_lt with rfl | hlt
  · exact ⟨[x], rfl, rfl, List.isChain_singleton x, fun l' hl' h1 h2 hsub ↦
      sublist_eq_of_isChain_covBy [x] l' (List.isChain_singleton x) hl' h1.symm h2.symm hsub⟩
  · have htr : TransGen (· ⋖ ·) x y := transGen_covBy_eq_lt_of_isIntervalFinite hfin ▸ hlt
    have hchain : ∀ {a b : X}, TransGen (· ⋖ ·) a b →
        ∃ l : List X, l.head? = some a ∧ l.getLast? = some b ∧ l.IsChain (· ⋖ ·) := by
      intro a b hab
      induction hab with
      | @single b' hcov => exact ⟨[a, b'], rfl, rfl, List.isChain_pair.mpr hcov⟩
      | @tail b c _ hbc ih =>
        obtain ⟨l, hlh, hll, hlc⟩ := ih
        refine ⟨l ++ [c], by cases l <;> simp_all, List.getLast?_concat, ?_⟩
        rw [List.isChain_append]
        exact ⟨hlc, List.isChain_singleton _, fun u hu v hv ↦ by
          rw [hll, Option.mem_some_iff] at hu
          simp only [List.head?_cons, Option.mem_some_iff] at hv
          exact hu ▸ hv ▸ hbc⟩
    obtain ⟨l, hlh, hll, hlc⟩ := hchain htr
    exact ⟨l, hlh, hll, hlc, fun l' hl' h1 h2 hsub ↦
      sublist_eq_of_isChain_covBy l l' hlc hl' (hlh.trans h1.symm) (hll.trans h2.symm) hsub⟩

end TransitiveReductionPosets

end Order

namespace Digraph

section ReachabilityAndReduction

variable {V : Type*}

/-- Reflexive-transitive reachability in a digraph `D`: `Reachable D u v` holds when there is a
directed walk of zero or more arcs from `u` to `v`. -/
def Reachable (D : Digraph V) (u v : V) : Prop :=
  ReflTransGen D.Adj u v

/-- Definitional expansion of `Digraph.Reachable`. -/
lemma reachable_def (D : Digraph V) (u v : V) :
    Reachable D u v = ReflTransGen D.Adj u v := by
  unfold Reachable; rfl

/-- Characterization of `Digraph.Reachable` via `Relation.ReflTransGen`. -/
@[simp, grind =]
theorem reachable_iff {D : Digraph V} {u v : V} :
    Reachable D u v ↔ ReflTransGen D.Adj u v := by
  unfold Reachable; rfl

/-- Every vertex reaches itself in zero directed steps. -/
@[refl]
theorem reachable_refl (D : Digraph V) (u : V) : Reachable D u u := by
  rw [reachable_iff]

/-- Directed reachability in a digraph is transitive. -/
theorem Reachable.trans {D : Digraph V} {u v w : V} (huv : Reachable D u v)
    (hvw : Reachable D v w) : Reachable D u w := by
  rw [reachable_iff] at huv hvw ⊢
  exact ReflTransGen.trans huv hvw

/-- A single directed arc yields directed reachability. -/
theorem Reachable.single {D : Digraph V} {u v : V} (h : D.Adj u v) : Reachable D u v := by
  rw [reachable_iff]; exact ReflTransGen.single h

/-- Directed reachability is monotone with respect to spanning subdigraph inclusion. -/
theorem Reachable.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {u v : V}
    (h : Reachable D₁ u v) : Reachable D₂ u v := by
  rw [reachable_iff] at h ⊢
  exact ReflTransGen.mono hle _ _ h

/-- Positive-length reachability in a digraph `D`: `StrictReach D u v` holds when there is a
directed walk of one or more arcs from `u` to `v`. -/
def StrictReach (D : Digraph V) (u v : V) : Prop :=
  TransGen D.Adj u v

/-- Definitional expansion of `Digraph.StrictReach`. -/
lemma strictReach_def (D : Digraph V) (u v : V) :
    StrictReach D u v = TransGen D.Adj u v := by
  unfold StrictReach; rfl

/-- Characterization of `Digraph.StrictReach` via `Relation.TransGen`. -/
@[simp, grind =]
theorem strictReach_iff {D : Digraph V} {u v : V} :
    StrictReach D u v ↔ TransGen D.Adj u v := by
  unfold StrictReach; rfl

/-- A single directed arc yields positive-length reachability. -/
theorem StrictReach.single {D : Digraph V} {u v : V} (h : D.Adj u v) : StrictReach D u v := by
  rw [strictReach_iff]; exact TransGen.single h

/-- Positive-length reachability in a digraph is transitive. -/
theorem StrictReach.trans {D : Digraph V} {u v w : V} (huv : StrictReach D u v)
    (hvw : StrictReach D v w) : StrictReach D u w := by
  rw [strictReach_iff] at huv hvw ⊢
  exact TransGen.trans huv hvw

/-- Positive-length reachability implies reflexive-transitive reachability. -/
theorem StrictReach.toReachable {D : Digraph V} {u v : V} (h : StrictReach D u v) :
    Reachable D u v := by
  rw [strictReach_iff] at h
  rw [reachable_iff]
  exact h.to_reflTransGen

/-- A spanning subdigraph `H` of `D` is a digraph transitive reduction of `D` if `H` preserves all
reflexive-transitive reachability relations of `D` and is minimal among spanning subdigraphs of `H`
with this property. -/
def IsDigraphTransitiveReduction {X : Type*} (D H : Digraph X) : Prop :=
  H ≤ D ∧ (∀ u v : X, Reachable H u v ↔ Reachable D u v) ∧
    ∀ H' : Digraph X, H' ≤ H → (∀ u v : X, Reachable H' u v ↔ Reachable D u v) → H' = H

/-- Definitional expansion of `Digraph.IsDigraphTransitiveReduction`. -/
lemma isDigraphTransitiveReduction_def {X : Type*} (D H : Digraph X) :
    IsDigraphTransitiveReduction D H =
      (H ≤ D ∧ (∀ u v : X, Reachable H u v ↔ Reachable D u v) ∧
        ∀ H' : Digraph X, H' ≤ H → (∀ u v : X, Reachable H' u v ↔ Reachable D u v) → H' = H) := by
  unfold IsDigraphTransitiveReduction; rfl

/-- Characterization of `Digraph.IsDigraphTransitiveReduction`. -/
@[simp, grind =]
theorem isDigraphTransitiveReduction_iff {X : Type*} {D H : Digraph X} :
    IsDigraphTransitiveReduction D H ↔
      H ≤ D ∧ (∀ u v : X, Reachable H u v ↔ Reachable D u v) ∧
        ∀ H' : Digraph X, H' ≤ H → (∀ u v : X, Reachable H' u v ↔ Reachable D u v) → H' = H := by
  unfold IsDigraphTransitiveReduction; rfl

/-- Arc reversal preserves digraph transitive reductions. -/
theorem isDigraphTransitiveReduction_reverse {X : Type*} {D H : Digraph X}
    (h : IsDigraphTransitiveReduction D H) :
    IsDigraphTransitiveReduction D.reverse H.reverse := by
  rw [isDigraphTransitiveReduction_iff] at h ⊢
  refine ⟨Digraph.reverse_mono h.1, fun u v ↦ ?_, fun H' hH' hreach' ↦ ?_⟩
  · simpa only [reachable_iff, Digraph.reflTransGen_reverse_iff] using h.2.1 v u
  · have hH'r : H'.reverse ≤ H := fun a b hab ↦ hH' hab
    have hreach'' : ∀ u v : X, Reachable H'.reverse u v ↔ Reachable D u v := fun u v ↦ by
      simpa only [reachable_iff, Digraph.reflTransGen_reverse_iff] using hreach' v u
    exact Digraph.reverse_injective (by simpa using h.2.2 H'.reverse hH'r hreach'')

/-- In an interval-finite partial order `X`, the cover digraph `⟨(· ⋖ ·)⟩` is a digraph transitive
reduction of the strict-order digraph `⟨(· < ·)⟩`, and is unique among all subdigraphs of
`⟨(· < ·)⟩`. -/
theorem isDigraphTransitiveReduction_lt_covBy_of_isIntervalFinite {X : Type*} [PartialOrder X]
    (hfin : Order.IsIntervalFinite X) :
    IsDigraphTransitiveReduction (⟨(· < ·)⟩ : Digraph X) ⟨(· ⋖ ·)⟩ ∧
      ∀ H : Digraph X, IsDigraphTransitiveReduction (⟨(· < ·)⟩ : Digraph X) H →
        H = ⟨(· ⋖ ·)⟩ := by
  let D : Digraph X := ⟨(· < ·)⟩
  let C : Digraph X := ⟨(· ⋖ ·)⟩
  have hCD : C ≤ D := fun _ _ h ↦ h.lt
  have hle_cov : ∀ {x y : X}, ReflTransGen C.Adj x y → x ≤ y := by
    intro x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail _ hcd ih => exact le_trans ih hcd.le
  have hle_lt : ∀ {x y : X}, ReflTransGen D.Adj x y → x ≤ y := by
    intro x y hxy
    induction hxy with
    | refl => exact le_rfl
    | tail _ hcd ih => exact le_trans ih hcd.le
  have hcov_eq := Order.transGen_covBy_eq_lt_of_isIntervalFinite hfin
  have hreach : ∀ u v : X, Reachable C u v ↔ Reachable D u v := by
    intro u v
    refine ⟨Reachable.mono hCD, fun huv ↦ ?_⟩
    rw [reachable_iff] at huv ⊢
    rcases reflTransGen_iff_eq_or_transGen.mp huv with rfl | htr
    · exact ReflTransGen.refl
    · have hlt : ∀ {a b : X}, TransGen D.Adj a b → a < b := by
        intro a b hab
        induction hab with
        | single h => exact h
        | tail _ h ih => exact lt_trans ih h
      exact ((iff_of_eq (congrFun (congrFun hcov_eq u) v)).mpr (hlt htr)).to_reflTransGen
  have hC_TR : IsDigraphTransitiveReduction D C := by
    rw [isDigraphTransitiveReduction_iff]
    refine ⟨hCD, hreach, fun H' hH' hreach' ↦ le_antisymm hH' fun a b hab ↦ ?_⟩
    have hr' := (hreach' a b).mpr (Reachable.single (hCD hab))
    rcases ReflTransGen.cases_head (reachable_iff.mp hr') with rfl | ⟨z, haz, hzb⟩
    · exact (hab.ne rfl).elim
    · have hza : a ⋖ z := hH' haz
      rcases eq_or_lt_of_le (hle_cov (ReflTransGen.mono hH' _ _ hzb)) with rfl | hlt
      · exact haz
      · exact (hab.2 hza.lt hlt).elim
  refine ⟨hC_TR, fun H hH ↦ ?_⟩
  rw [isDigraphTransitiveReduction_iff] at hH
  have hCH : C ≤ H := by
    intro a b hab
    have hr := (hH.2.1 a b).mpr (Reachable.single (hCD hab))
    rcases ReflTransGen.cases_head (reachable_iff.mp hr) with rfl | ⟨z, haz, hzb⟩
    · exact (hab.ne rfl).elim
    · have hza : a < z := hH.1 haz
      rcases eq_or_lt_of_le (hle_lt (ReflTransGen.mono hH.1 _ _ hzb)) with rfl | hlt
      · exact haz
      · exact (hab.2 hza hlt).elim
  exact (hH.2.2 C hCH hreach).symm

/-- Digraph obtained from `D` by deleting a single directed arc `(u, v)`. -/
def deleteEdge (D : Digraph V) (u v : V) : Digraph V where
  Adj a b := D.Adj a b ∧ ¬ (a = u ∧ b = v)

/-- Definitional expansion of `Digraph.deleteEdge`. -/
lemma deleteEdge_def (D : Digraph V) (u v : V) :
    deleteEdge D u v = ⟨fun a b ↦ D.Adj a b ∧ ¬ (a = u ∧ b = v)⟩ := by
  unfold deleteEdge; rfl

/-- Adjacency characterization for `Digraph.deleteEdge`. -/
@[simp, grind =]
theorem deleteEdge_adj (D : Digraph V) (u v a b : V) :
    (deleteEdge D u v).Adj a b ↔ D.Adj a b ∧ ¬ (a = u ∧ b = v) := by
  unfold deleteEdge; rfl

/-- Deleting an arc yields a spanning subdigraph of `D`. -/
theorem deleteEdge_le (D : Digraph V) (u v : V) : deleteEdge D u v ≤ D :=
  fun _ _ h ↦ h.1

private lemma reachable_deleteEdge_of_not_reach_right {D : Digraph V} {u v a b : V}
    (hab : Reachable D a b) (hnot : ¬ Reachable D v b) :
    Reachable (deleteEdge D u v) a b := by
  rw [reachable_iff] at hab ⊢
  induction hab with
  | refl => exact ReflTransGen.refl
  | @tail c d _ hcd ih =>
    have hcnot : ¬ Reachable D v c := fun hvc ↦ hnot (hvc.trans (Reachable.single hcd))
    exact (ih hcnot).tail ⟨hcd, fun ⟨_, heq⟩ ↦ hnot (heq ▸ reachable_refl D d)⟩

private lemma reachable_deleteEdge_of_not_reach_left {D : Digraph V} {u v a b : V}
    (hab : Reachable D a b) (hnot : ¬ Reachable D a u) :
    Reachable (deleteEdge D u v) a b := by
  suffices haux : ∀ x : V, ReflTransGen D.Adj x b → ¬ Reachable D x u →
      ReflTransGen (deleteEdge D u v).Adj x b from
    reachable_iff.mpr (haux a (reachable_iff.mp hab) hnot)
  intro x hxb
  refine ReflTransGen.head_induction_on hxb (fun _ ↦ ReflTransGen.refl) ?_
  intro c d hcd _ ih hcnot
  have hdnot : ¬ Reachable D d u := fun hdu ↦ hcnot ((Reachable.single hcd).trans hdu)
  exact ReflTransGen.head ⟨hcd, fun ⟨heq, _⟩ ↦ hcnot (heq ▸ reachable_refl D c)⟩ (ih hdnot)

private lemma reachable_deleteEdge_of_bypass {D : Digraph V} {u v : V}
    (hdel_uv : Reachable (deleteEdge D u v) u v) (x y : V) :
    Reachable (deleteEdge D u v) x y ↔ Reachable D x y := by
  refine ⟨Reachable.mono (deleteEdge_le D u v), fun hxy ↦ ?_⟩
  rw [reachable_iff] at hxy ⊢
  induction hxy with
  | refl => exact ReflTransGen.refl
  | @tail a b _ hab ih =>
    by_cases heq : a = u ∧ b = v
    · rcases heq with ⟨rfl, rfl⟩; exact ih.trans (reachable_iff.mp hdel_uv)
    · exact ih.tail ⟨hab, heq⟩

/-- Edge-removability theorem: in an acyclic digraph `D`, deleting an arc `(u, v)` preserves all
reachability relations if and only if there is an intermediate vertex `w ≠ u, v` reachable from
`u` and reaching `v`. -/
theorem reachable_deleteEdge_iff_exists_between {D : Digraph V} (hacyc : D.IsAcyclic)
    {u v : V} (huv : D.Adj u v) :
    (∀ x y : V, Reachable (deleteEdge D u v) x y ↔ Reachable D x y) ↔
      ∃ w : V, w ≠ u ∧ w ≠ v ∧ Reachable D u w ∧ Reachable D w v := by
  constructor
  · intro h
    have hdel := (h u v).mpr (Reachable.single huv)
    rcases ReflTransGen.cases_head (reachable_iff.mp hdel) with rfl | ⟨w, huw, hwv⟩
    · exact (hacyc.isLoopless.ne_of_adj huv rfl).elim
    · rw [deleteEdge_adj] at huw
      exact ⟨w, (hacyc.isLoopless.ne_of_adj huw.1).symm, fun heq ↦ huw.2 ⟨rfl, heq⟩,
        Reachable.single huw.1, Reachable.mono (deleteEdge_le D u v) (reachable_iff.mpr hwv)⟩
  · rintro ⟨w, hwu, hwv, huw, hwv_reach⟩
    have hnot₁ : ¬ Reachable D v w := fun hvw ↦
      hwv (hacyc.eq_of_reflTransGen (reachable_iff.mp hwv_reach) (reachable_iff.mp hvw))
    have hnot₂ : ¬ Reachable D w u := fun hwu' ↦
      hwu (hacyc.eq_of_reflTransGen (reachable_iff.mp hwu') (reachable_iff.mp huw))
    exact reachable_deleteEdge_of_bypass
      ((reachable_deleteEdge_of_not_reach_right huw hnot₁).trans
        (reachable_deleteEdge_of_not_reach_left hwv_reach hnot₂))

end ReachabilityAndReduction

section BoundedWalkAndMinimalEdges

variable {V : Type*}

/-- A digraph `D` has walk length bounded by `L` if every directed walk in `D` has length at
most `L`. -/
def IsBoundedWalkLength (D : Digraph V) (L : ℕ) : Prop :=
  ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length ≤ L

/-- Definitional expansion of `Digraph.IsBoundedWalkLength`. -/
lemma isBoundedWalkLength_def (D : Digraph V) (L : ℕ) :
    IsBoundedWalkLength D L =
      ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length ≤ L := by
  unfold IsBoundedWalkLength; rfl

/-- Characterization of `Digraph.IsBoundedWalkLength`. -/
@[simp, grind =]
theorem isBoundedWalkLength_iff {D : Digraph V} {L : ℕ} :
    IsBoundedWalkLength D L ↔
      ∀ (u v : V) (p : TauCeti.ArrowWalk D.AdjHom u v), p.length ≤ L := by
  unfold IsBoundedWalkLength; rfl

private def iterArrowWalk {D : Digraph V} {v : V} (p : TauCeti.ArrowWalk D.AdjHom v v) :
    ℕ → TauCeti.ArrowWalk D.AdjHom v v
  | 0 => TauCeti.ArrowWalk.nil v
  | n + 1 => (iterArrowWalk p n).comp p

private lemma iterArrowWalk_length {D : Digraph V} {v : V}
    (p : TauCeti.ArrowWalk D.AdjHom v v) (n : ℕ) :
    (iterArrowWalk p n).length = n * p.length := by
  induction n with
  | zero => simp [iterArrowWalk]
  | succ n ih => simp [iterArrowWalk, ih, Nat.succ_mul]

/-- Every digraph with uniformly bounded walk length is acyclic. -/
theorem isAcyclic_of_isBoundedWalkLength {D : Digraph V} {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) : D.IsAcyclic := by
  rw [Digraph.isAcyclic_iff]
  intro v hvv
  obtain ⟨u, hvu, huv⟩ := TransGen.tail'_iff.mp hvv
  obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hvu
  let c : TauCeti.ArrowWalk D.AdjHom v v := q.cons ⟨huv⟩
  have hle : (iterArrowWalk c (L + 1)).length ≤ L := hbdd v v _
  rw [iterArrowWalk_length] at hle
  have hge : L + 1 ≤ (L + 1) * c.length := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

/-- Maximal walks under bounded walk length: if `D` has walk length bounded by `L` and
`Reachable D u v`, then there exists a walk `p` from `u` to `v` of maximum length, maximal under
vertex-subsequence inclusion, with no intermediate reachable vertex between any consecutive
endpoints of `p`. -/
theorem exists_maximal_arrowWalk_of_boundedWalkLength {D : Digraph V} {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) {u v : V} (huv : Reachable D u v) :
    ∃ p : TauCeti.ArrowWalk D.AdjHom u v,
      (∀ q : TauCeti.ArrowWalk D.AdjHom u v, q.length ≤ p.length) ∧
      (∀ q : TauCeti.ArrowWalk D.AdjHom u v,
        List.Sublist p.vertices q.vertices → p.vertices = q.vertices) ∧
      (∀ a ∈ p.arrows,
        ¬ ∃ w : V, w ≠ a.1 ∧ w ≠ a.2.1 ∧ Reachable D a.1 w ∧ Reachable D w a.2.1) := by
  classical
  let S : Set ℕ := {n : ℕ | ∃ p : TauCeti.ArrowWalk D.AdjHom u v, p.length = n}
  obtain ⟨p₀⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (reachable_iff.mp huv)
  have hSne : S.Nonempty := ⟨p₀.length, ⟨p₀, rfl⟩⟩
  have hSbdd : BddAbove S := ⟨L, fun _ ⟨p, hp⟩ ↦ hp ▸ hbdd u v p⟩
  obtain ⟨p, hp⟩ := Nat.sSup_mem hSne hSbdd
  have hmax : ∀ q : TauCeti.ArrowWalk D.AdjHom u v, q.length ≤ p.length := fun q ↦
    hp ▸ le_csSup hSbdd ⟨q, rfl⟩
  refine ⟨p, hmax, fun q hsub ↦ ?_, fun ⟨x, y, e⟩ ha ⟨w, hwx, hwy, hxw, hwy_r⟩ ↦ ?_⟩
  · have hlen_sub := hsub.length_le
    have hqle := hmax q
    have hpv : p.vertices.length = p.length + 1 := by simp
    have hqv : q.vertices.length = q.length + 1 := by simp
    exact hsub.eq_of_length (by omega)
  · obtain ⟨p₁, p₂, rfl⟩ :=
      TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows ha
    obtain ⟨q₁⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (reachable_iff.mp hxw)
    obtain ⟨q₂⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (reachable_iff.mp hwy_r)
    have hq₁ : 0 < q₁.length := Nat.pos_of_ne_zero fun hz ↦
      hwx (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ x w q₁ hz).symm
    have hq₂ : 0 < q₂.length := Nat.pos_of_ne_zero fun hz ↦
      hwy (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ w y q₂ hz)
    have hle := hmax ((p₁.comp (q₁.comp q₂)).comp p₂)
    change @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ ((p₁.comp (q₁.comp q₂)).comp p₂) ≤
      @Quiver.Path.length V ⟨D.AdjHom⟩ _ _
        (p₁.comp (((TauCeti.ArrowWalk.nil x).cons e).comp p₂)) at hle
    simp only [Quiver.Path.length_comp, Quiver.Path.length_cons, Quiver.Path.length_nil,
      zero_add] at hle
    dsimp only [TauCeti.ArrowWalk.length] at hq₁ hq₂
    omega

/-- The non-bypassable (minimal) arc subdigraph `minimalEdges D` of `D`, retaining arcs `(u, v)`
for which no intermediate vertex `w ≠ u, v` satisfies `Reachable D u w` and `Reachable D w v`. -/
def minimalEdges (D : Digraph V) : Digraph V where
  Adj u v := D.Adj u v ∧ ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧ Reachable D u w ∧ Reachable D w v

/-- Definitional expansion of `Digraph.minimalEdges`. -/
lemma minimalEdges_def (D : Digraph V) :
    minimalEdges D =
      ⟨fun u v ↦ D.Adj u v ∧
        ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧ Reachable D u w ∧ Reachable D w v⟩ := by
  unfold minimalEdges; rfl

/-- Adjacency characterization for `Digraph.minimalEdges`. -/
@[simp, grind =]
theorem minimalEdges_adj (D : Digraph V) (u v : V) :
    (minimalEdges D).Adj u v ↔
      D.Adj u v ∧ ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧ Reachable D u w ∧ Reachable D w v := by
  unfold minimalEdges; rfl

/-- `Digraph.minimalEdges D` is a spanning subdigraph of `D`. -/
theorem minimalEdges_le (D : Digraph V) : minimalEdges D ≤ D :=
  fun _ _ h ↦ h.1

/-- In any acyclic digraph `D`, every reachability-preserving spanning subdigraph `H ≤ D` contains
`minimalEdges D`. -/
theorem minimalEdges_le_of_reachable_iff {D H : Digraph V} (hacyc : D.IsAcyclic) (hle : H ≤ D)
    (hreach : ∀ u v : V, Reachable H u v ↔ Reachable D u v) :
    minimalEdges D ≤ H := by
  intro u v huv
  rw [minimalEdges_adj] at huv
  rcases ReflTransGen.cases_head
      (reachable_iff.mp ((hreach u v).mpr (Reachable.single huv.1))) with
    heq | ⟨w, huw, hwv⟩
  · exact (hacyc.isLoopless.ne_of_adj huv.1 heq).elim
  · by_cases hwv_eq : w = v
    · exact hwv_eq ▸ huw
    · exact (huv.2 ⟨w, (hacyc.isLoopless.ne_of_adj (hle huw)).symm, hwv_eq,
        Reachable.single (hle huw), Reachable.mono hle (reachable_iff.mpr hwv)⟩).elim

/-- Under uniformly bounded walk length, `minimalEdges D` is a digraph transitive reduction of
`D`. -/
theorem minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength {D : Digraph V} {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) :
    IsDigraphTransitiveReduction D (minimalEdges D) := by
  have hacyc := isAcyclic_of_isBoundedWalkLength hbdd
  rw [isDigraphTransitiveReduction_iff]
  have hreach : ∀ u v : V, Reachable (minimalEdges D) u v ↔ Reachable D u v := by
    intro u v
    refine ⟨Reachable.mono (minimalEdges_le D), fun h ↦ ?_⟩
    obtain ⟨p, -, -, hmin⟩ := exists_maximal_arrowWalk_of_boundedWalkLength hbdd h
    have hp : ∀ {a b : V} (q : TauCeti.ArrowWalk D.AdjHom a b),
        (∀ arr ∈ q.arrows,
          ¬ ∃ w : V, w ≠ arr.1 ∧ w ≠ arr.2.1 ∧ Reachable D arr.1 w ∧ Reachable D w arr.2.1) →
        Reachable (minimalEdges D) a b := by
      intro a b q hq
      induction q with
      | nil => exact reachable_refl _ _
      | @cons c d q' e ih =>
        exact (ih fun arr harr ↦
            hq arr (by simp [TauCeti.ArrowWalk.arrows_cons, harr])).trans
          (Reachable.single ⟨e.down,
            hq ⟨c, d, e⟩ (by simp [TauCeti.ArrowWalk.arrows_cons])⟩)
    exact hp p hmin
  exact ⟨minimalEdges_le D, hreach, fun H' hH' hreach' ↦ le_antisymm hH'
    (minimalEdges_le_of_reachable_iff hacyc (hH'.trans (minimalEdges_le D)) hreach')⟩

/-- Under uniformly bounded walk length, every digraph transitive reduction of `D` equals
`minimalEdges D`. -/
theorem eq_minimalEdges_of_isDigraphTransitiveReduction_of_boundedWalkLength {D H : Digraph V}
    {L : ℕ} (hbdd : IsBoundedWalkLength D L) (hH : IsDigraphTransitiveReduction D H) :
    H = minimalEdges D := by
  have hacyc := isAcyclic_of_isBoundedWalkLength hbdd
  have hminD := minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength hbdd
  rw [isDigraphTransitiveReduction_iff] at hH hminD
  have hle := minimalEdges_le_of_reachable_iff hacyc hH.1 hH.2.1
  exact le_antisymm ((hH.2.2 (minimalEdges D) hle hminD.2.1) ▸ le_rfl) hle

/-- Uniqueness of digraph transitive reduction under bounded walk length. -/
theorem existsUnique_isDigraphTransitiveReduction_of_boundedWalkLength {D : Digraph V} {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) :
    ∃! H : Digraph V, IsDigraphTransitiveReduction D H :=
  ⟨minimalEdges D, minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength hbdd,
    fun _ hH ↦ eq_minimalEdges_of_isDigraphTransitiveReduction_of_boundedWalkLength hbdd hH⟩

/-- In an increasing exhaustion `⨆ n, D_seq n`, reachability in the supremum holds iff
reachability holds at some finite stage `n`. -/
theorem reachable_iSup_iff_exists (D_seq : ℕ → Digraph V)
    (hmono : ∀ n, D_seq n ≤ D_seq (n + 1)) {u v : V} :
    Reachable (⨆ n, D_seq n) u v ↔ ∃ n : ℕ, Reachable (D_seq n) u v := by
  have hmon : Monotone D_seq := monotone_nat_of_le_succ hmono
  constructor
  · intro huv
    rw [reachable_iff] at huv
    induction huv with
    | refl => exact ⟨0, reachable_refl _ _⟩
    | @tail a b _ hab ih =>
      obtain ⟨n₁, hn₁⟩ := ih
      obtain ⟨n₂, hn₂⟩ := Digraph.iSup_adj.mp hab
      exact ⟨max n₁ n₂, (Reachable.mono (hmon (le_max_left n₁ n₂)) hn₁).trans
        (Reachable.single (hmon (le_max_right n₁ n₂) hn₂))⟩
  · rintro ⟨n, hn⟩
    exact Reachable.mono (le_iSup D_seq n) hn

/-- Finite approximation and limit uniqueness: for an exhaustion `D = ⨆ n, D_seq n` with walk
lengths bounded by `L`, every stage `D_seq n` and the limit `D` admit unique digraph transitive
reductions, given by `minimalEdges`. -/
theorem existsUnique_isDigraphTransitiveReduction_of_iSup_of_boundedWalkLength {D : Digraph V}
    (D_seq : ℕ → Digraph V) (hsup : D = ⨆ n, D_seq n) {L : ℕ}
    (hbdd : IsBoundedWalkLength D L) :
    (∀ n, ∃! H : Digraph V, IsDigraphTransitiveReduction (D_seq n) H) ∧
      (∃! H : Digraph V, IsDigraphTransitiveReduction D H) ∧
      IsDigraphTransitiveReduction D (minimalEdges D) := by
  have hbdd_n : ∀ n, IsBoundedWalkLength (D_seq n) L := fun n u v p ↦ by
    let φ : (D_seq n).Hom D := ⟨id, fun h ↦ (hsup ▸ le_iSup D_seq n) h⟩
    simpa only [φ.length_mapArrowWalk] using hbdd u v (φ.mapArrowWalk p)
  exact ⟨fun n ↦ existsUnique_isDigraphTransitiveReduction_of_boundedWalkLength (hbdd_n n),
    existsUnique_isDigraphTransitiveReduction_of_boundedWalkLength hbdd,
    minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength hbdd⟩

/-- Pointwise stabilization of finite-stage minimal edge sets along a monotone exhaustion
`D = ⨆ n, D_seq n` with bounded walk length. -/
theorem adj_minimalEdges_iff_eventually_of_iSup {D : Digraph V} (D_seq H_seq : ℕ → Digraph V)
    (hmono : ∀ n, D_seq n ≤ D_seq (n + 1)) (hsup : D = ⨆ n, D_seq n)
    (hTR : ∀ n, IsDigraphTransitiveReduction (D_seq n) (H_seq n))
    {L : ℕ} (hbdd : IsBoundedWalkLength D L) (u v : V) :
    (minimalEdges D).Adj u v ↔ ∃ N : ℕ, ∀ n ≥ N, (H_seq n).Adj u v := by
  have hmon : Monotone D_seq := monotone_nat_of_le_succ hmono
  have hHeq : ∀ n, H_seq n = minimalEdges (D_seq n) := fun n ↦ by
    let φ : (D_seq n).Hom D := ⟨id, fun h ↦ (hsup ▸ le_iSup D_seq n) h⟩
    have hbdd_n : IsBoundedWalkLength (D_seq n) L := fun a b p ↦ by
      simpa only [φ.length_mapArrowWalk] using hbdd a b (φ.mapArrowWalk p)
    exact eq_minimalEdges_of_isDigraphTransitiveReduction_of_boundedWalkLength hbdd_n (hTR n)
  simp only [hHeq, minimalEdges_adj]
  constructor
  · rintro ⟨hD, hnot⟩
    obtain ⟨N, hN⟩ := Digraph.iSup_adj.mp (hsup ▸ hD)
    refine ⟨N, fun n hn ↦ ⟨hmon hn hN, fun ⟨w, hwu, hwv, huw, hwv_r⟩ ↦ hnot ?_⟩⟩
    have hle : D_seq n ≤ D := hsup ▸ le_iSup D_seq n
    exact ⟨w, hwu, hwv, Reachable.mono hle huw, Reachable.mono hle hwv_r⟩
  · rintro ⟨N, hN⟩
    refine ⟨(hsup ▸ le_iSup D_seq N) (hN N le_rfl).1, fun ⟨w, hwu, hwv, huw, hwv_r⟩ ↦ ?_⟩
    obtain ⟨N₁, hN₁⟩ := (reachable_iSup_iff_exists D_seq hmono).mp (hsup ▸ huw)
    obtain ⟨N₂, hN₂⟩ := (reachable_iSup_iff_exists D_seq hmono).mp (hsup ▸ hwv_r)
    exact (hN (max N (max N₁ N₂)) (le_max_left _ _)).2 ⟨w, hwu, hwv,
      Reachable.mono (hmon ((le_max_left _ _).trans (le_max_right _ _))) hN₁,
      Reachable.mono (hmon ((le_max_right _ _).trans (le_max_right _ _))) hN₂⟩

end BoundedWalkAndMinimalEdges

section CountableSorting

variable {V : Type*}

/-- Topological sorting into `ℚ`: every countable acyclic digraph admits a strictly increasing
labeling `f : V → ℚ`. -/
theorem exists_rat_labeling_of_isAcyclic [Countable V] {D : Digraph V} (h : D.IsAcyclic) :
    ∃ f : V → ℚ, ∀ u v : V, D.Adj u v → f u < f v := by
  obtain ⟨l, hl⟩ := Digraph.isAcyclic_iff_exists_linearOrder.mp h
  obtain ⟨e⟩ := @Order.embedding_from_countable_to_dense V ℚ l _ _ _ _
  exact ⟨e, fun u v huv ↦ e.lt_iff_lt.mpr (hl huv)⟩

end CountableSorting

section FiniteReductionAndStabilization

variable {V : Type*}

/-- Computable bounded-step Boolean reachability in a finite digraph `D`. -/
def reachBool [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj] :
    ℕ → V → V → Bool
  | 0, u, v => decide (u = v)
  | k + 1, u, v =>
    reachBool D k u v || decide (∃ z : V, reachBool D k u z = true ∧ D.Adj z v)

/-- Base case `k = 0` for `Digraph.reachBool`. -/
@[simp]
theorem reachBool_zero [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (u v : V) : reachBool D 0 u v = decide (u = v) := by
  simp [reachBool]

/-- Recursive step for `Digraph.reachBool`. -/
@[simp]
theorem reachBool_succ [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) (u v : V) :
    reachBool D (k + 1) u v =
      (reachBool D k u v || decide (∃ z : V, reachBool D k u z = true ∧ D.Adj z v)) := by
  simp [reachBool]

private lemma reachBool_mono [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    {k m : ℕ} (hkm : k ≤ m) {u v : V} (h : reachBool D k u v = true) :
    reachBool D m u v = true := by
  induction hkm with
  | refl => exact h
  | step _ ih => simp [ih]

private lemma reachable_of_reachBool [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {k : ℕ} {u v : V} (h : reachBool D k u v = true) :
    Reachable D u v := by
  induction k generalizing v with
  | zero => rw [reachBool_zero, decide_eq_true_eq] at h; exact h ▸ reachable_refl D u
  | succ k ih =>
    rw [reachBool_succ, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | ⟨z, hz, hzv⟩
    · exact ih h
    · exact (ih hz).trans (Reachable.single hzv)

private lemma reachBool_of_arrowWalk [Fintype V] [DecidableEq V] {D : Digraph V}
    [DecidableRel D.Adj] {u v : V} (p : TauCeti.ArrowWalk D.AdjHom u v) :
    reachBool D p.length u v = true := by
  induction p with
  | nil => simp
  | @cons w z q e ih =>
    dsimp only [TauCeti.ArrowWalk.length, TauCeti.ArrowWalk.cons]
    rw [@Quiver.Path.length_cons V ⟨D.AdjHom⟩ _ _ _ q e, reachBool_succ, Bool.or_eq_true,
      decide_eq_true_eq]
    exact Or.inr ⟨w, ih, e.down⟩

/-- Computable reachability equivalence: `reachBool D (Fintype.card V) u v = true` iff
`Reachable D u v`. -/
theorem reachBool_card_iff_reachable [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (u v : V) :
    reachBool D (Fintype.card V) u v = true ↔ Reachable D u v := by
  refine ⟨reachable_of_reachBool, fun huv ↦ ?_⟩
  obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr (reachable_iff.mp huv)
  obtain ⟨q, hq, -⟩ := TauCeti.ArrowWalk.exists_isPath_arrows_subset p
  have h1 : q.vertices.length ≤ Fintype.card V :=
    ((TauCeti.ArrowWalk.isPath_def q).mp hq).length_le_card
  have h2 : q.vertices.length = q.length + 1 := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
      List.length_map, TauCeti.ArrowWalk.length_arrows]
  exact reachBool_mono D (by omega) (reachBool_of_arrowWalk q)

/-- Computable transitive-reduction candidate digraph on a finite vertex type, retaining edges
`(u, v)` of `D` with no intermediate reachable vertex `w ≠ u, v`. -/
def finiteCandidateReduction [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] : Digraph V where
  Adj u v := D.Adj u v ∧
    ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧
      reachBool D (Fintype.card V) u w = true ∧
      reachBool D (Fintype.card V) w v = true

/-- Definitional expansion of `Digraph.finiteCandidateReduction`. -/
lemma finiteCandidateReduction_def [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    finiteCandidateReduction D =
      ⟨fun u v ↦ D.Adj u v ∧
        ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧
          reachBool D (Fintype.card V) u w = true ∧
          reachBool D (Fintype.card V) w v = true⟩ := by
  unfold finiteCandidateReduction; rfl

/-- Adjacency characterization for `Digraph.finiteCandidateReduction`. -/
@[simp, grind =]
theorem finiteCandidateReduction_adj [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (u v : V) :
    (finiteCandidateReduction D).Adj u v ↔
      D.Adj u v ∧
        ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧
          reachBool D (Fintype.card V) u w = true ∧
          reachBool D (Fintype.card V) w v = true := by
  unfold finiteCandidateReduction; rfl

/-- Computable decidability instance for adjacency in `Digraph.finiteCandidateReduction D`. -/
instance instDecidableRelFiniteCandidateReduction [Fintype V] [DecidableEq V]
    (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel (finiteCandidateReduction D).Adj :=
  fun u v ↦ inferInstanceAs <| Decidable
    (D.Adj u v ∧
      ¬ ∃ w : V, w ≠ u ∧ w ≠ v ∧
        reachBool D (Fintype.card V) u w = true ∧
        reachBool D (Fintype.card V) w v = true)

/-- The computable candidate `finiteCandidateReduction D` coincides identically with
`minimalEdges D`. -/
theorem finiteCandidateReduction_eq_minimalEdges [Fintype V] [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] :
    finiteCandidateReduction D = minimalEdges D := by
  ext u v
  simp only [finiteCandidateReduction_adj, minimalEdges_adj, reachBool_card_iff_reachable]

/-- Every walk in a finite acyclic digraph has length at most `Fintype.card V`. -/
theorem isBoundedWalkLength_card_of_finite_of_isAcyclic [Fintype V] {D : Digraph V}
    (hacyc : D.IsAcyclic) :
    IsBoundedWalkLength D (Fintype.card V) := by
  intro u v p
  have h1 : p.vertices.length ≤ Fintype.card V :=
    ((TauCeti.ArrowWalk.isPath_def p).mp (hacyc.isPath_arrowWalk p)).length_le_card
  have h2 : p.vertices.length = p.length + 1 := by
    rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, List.length_cons,
      List.length_map, TauCeti.ArrowWalk.length_arrows]
  omega

/-- For any finite acyclic digraph `D`, `finiteCandidateReduction D` is the unique digraph
transitive reduction of `D`. -/
theorem finiteCandidateReduction_isDigraphTransitiveReduction [Fintype V] [DecidableEq V]
    {D : Digraph V} [DecidableRel D.Adj] (hacyc : D.IsAcyclic) :
    IsDigraphTransitiveReduction D (finiteCandidateReduction D) ∧
      ∀ H : Digraph V, IsDigraphTransitiveReduction D H → H = finiteCandidateReduction D := by
  rw [finiteCandidateReduction_eq_minimalEdges]
  have hbdd := isBoundedWalkLength_card_of_finite_of_isAcyclic hacyc
  exact ⟨minimalEdges_isDigraphTransitiveReduction_of_boundedWalkLength hbdd,
    fun H hH ↦ eq_minimalEdges_of_isDigraphTransitiveReduction_of_boundedWalkLength hbdd hH⟩

/-- If an acyclic digraph `D` admits a digraph transitive reduction `H` with finite arc set, then
`D.arcSet` itself is finite and `H = minimalEdges D`. -/
theorem arcSet_finite_of_isDigraphTransitiveReduction_of_arcSet_finite
    {D H : Digraph V} (hacyc : D.IsAcyclic) (hTR : IsDigraphTransitiveReduction D H)
    (hfin : H.arcSet.Finite) :
    D.arcSet.Finite ∧ H = minimalEdges D := by
  classical
  have hTR' := isDigraphTransitiveReduction_iff.mp hTR
  let S : Set V := Prod.fst '' H.arcSet ∪ Prod.snd '' H.arcSet
  have hSfin : S.Finite := (hfin.image Prod.fst).union (hfin.image Prod.snd)
  have hDsub : D.arcSet ⊆ S ×ˢ S := by
    rintro ⟨u, v⟩ huv
    rw [Digraph.mem_arcSet_iff] at huv
    have hne : u ≠ v := hacyc.isLoopless.ne_of_adj huv
    have hHuv := reachable_iff.mp ((hTR'.2.1 u v).mpr (Reachable.single huv))
    have huS : u ∈ S := by
      rcases ReflTransGen.cases_head hHuv with heq | ⟨w, huw, -⟩
      · exact (hne heq).elim
      · exact Or.inl ⟨(u, w), huw, rfl⟩
    have hvS : v ∈ S := by
      rcases ReflTransGen.cases_tail hHuv with heq | ⟨w, -, hwv⟩
      · exact (hne heq.symm).elim
      · exact Or.inr ⟨(w, v), hwv, rfl⟩
    exact ⟨huS, hvS⟩
  have hDfin : D.arcSet.Finite := (hSfin.prod hSfin).subset hDsub
  have hbdd : IsBoundedWalkLength D hDfin.toFinset.card := by
    intro u v p
    have hinj : Function.Injective (fun a : Σ x y, D.AdjHom x y ↦ (a.1, a.2.1)) := by
      rintro ⟨x₁, y₁, ⟨h₁⟩⟩ ⟨x₂, y₂, ⟨h₂⟩⟩ heq
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      rfl
    have hnodup : (p.arrows.map fun a ↦ (a.1, a.2.1)).Nodup :=
      (hacyc.isPath_arrowWalk p).nodup_arrows.map hinj
    have hsub : (p.arrows.map fun a ↦ (a.1, a.2.1)).toFinset ⊆ hDfin.toFinset := by
      rintro ⟨x, y⟩ hmem
      rw [List.mem_toFinset, List.mem_map] at hmem
      obtain ⟨⟨a, b, ⟨hab⟩⟩, -, heq⟩ := hmem
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact hDfin.mem_toFinset.mpr (Digraph.mem_arcSet_iff.mpr hab)
    have hlen : p.length = (p.arrows.map fun a ↦ (a.1, a.2.1)).length := by simp
    rw [hlen, ← List.toFinset_card_of_nodup hnodup]
    exact Finset.card_le_card hsub
  exact ⟨hDfin, eq_minimalEdges_of_isDigraphTransitiveReduction_of_boundedWalkLength hbdd hTR⟩

/-- Stabilization on monotone exhaustions: if `D` is acyclic and admits a digraph transitive
reduction `H` with finite arc set, then any increasing exhaustion `D_seq n ↑ D` stabilizes to
`D` and `minimalEdges (D_seq n) = H` for all sufficiently large `n`. -/
theorem stabilization_of_iSup_of_finite_transitiveReduction {D H : Digraph V}
    (D_seq : ℕ → Digraph V) (hmono : ∀ n, D_seq n ≤ D_seq (n + 1)) (hsup : D = ⨆ n, D_seq n)
    (hacyc : D.IsAcyclic) (hTR : IsDigraphTransitiveReduction D H) (hfin : H.arcSet.Finite) :
    ∃ N : ℕ, ∀ n ≥ N, D_seq n = D ∧ minimalEdges (D_seq n) = H := by
  classical
  have hmon : Monotone D_seq := monotone_nat_of_le_succ hmono
  obtain ⟨hDfin, rfl⟩ := arcSet_finite_of_isDigraphTransitiveReduction_of_arcSet_finite
    hacyc hTR hfin
  have hex : ∀ p ∈ hDfin.toFinset, ∃ n, (D_seq n).Adj p.1 p.2 := fun ⟨u, v⟩ hp ↦
    Digraph.iSup_adj.mp
      (hsup ▸ (Digraph.mem_arcSet_iff (p := (u, v))).mp (hDfin.mem_toFinset.mp hp))
  choose f hf using hex
  let N : ℕ := hDfin.toFinset.attach.sup fun p ↦ f p.val p.property
  refine ⟨N, fun n hn ↦ ?_⟩
  have hDeq : D_seq n = D := by
    refine le_antisymm (hsup ▸ le_iSup D_seq n) fun u v huv ↦ ?_
    have hmem := hDfin.mem_toFinset.mpr ((Digraph.mem_arcSet_iff (p := (u, v))).mpr huv)
    have hleN : f (u, v) hmem ≤ N := Finset.le_sup
      (f := fun p : {x // x ∈ hDfin.toFinset} ↦ f p.val p.property)
          (Finset.mem_attach _ ⟨(u, v), hmem⟩)
    exact hmon (hleN.trans hn) (hf (u, v) hmem)
  exact ⟨hDeq, hDeq ▸ rfl⟩

/-- Computable finite-stage candidate stabilization along an increasing exhaustion
`V_seq n ↑ univ` of finite vertex subsets when `D` is acyclic and has a finite digraph
transitive reduction `H`. -/
theorem stabilization_finiteCandidateReduction_of_exhaustion [DecidableEq V]
    {D H : Digraph V} [DecidableRel D.Adj] (V_seq : ℕ → Finset V)
    (hmono : Monotone V_seq) (hcov : (⋃ n, (V_seq n : Set V)) = Set.univ)
    (hacyc : D.IsAcyclic) (hTR : IsDigraphTransitiveReduction D H) (hfin : H.arcSet.Finite) :
    ∃ N : ℕ, ∀ n ≥ N,
      (∀ u v : V_seq n,
        @Digraph.Adj (V_seq n)
          (@finiteCandidateReduction (V_seq n) _ _ (D.induce (V_seq n : Set V))
            (fun a b ↦ decidable_of_iff (D.Adj a.val b.val) Digraph.induce_adj.symm)) u v ↔
          (minimalEdges D).Adj u.val v.val) ∧
      (∀ u v : V, (u ∉ V_seq n ∨ v ∉ V_seq n) → ¬ (minimalEdges D).Adj u v) := by
  classical
  obtain ⟨hDfin, -⟩ := arcSet_finite_of_isDigraphTransitiveReduction_of_arcSet_finite
    hacyc hTR hfin
  let S₀ : Finset V := hDfin.toFinset.image Prod.fst ∪ hDfin.toFinset.image Prod.snd
  have hS₀ : ∀ u v : V, D.Adj u v → u ∈ S₀ ∧ v ∈ S₀ := fun u v huv ↦ by
    have hmem := hDfin.mem_toFinset.mpr ((Digraph.mem_arcSet_iff (p := (u, v))).mpr huv)
    exact ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩),
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩)⟩
  have hex : ∀ x ∈ S₀, ∃ n, x ∈ V_seq n := fun x _ ↦ by
    have hx : x ∈ (⋃ n, (V_seq n : Set V)) := by rw [hcov]; trivial
    simpa [Set.mem_iUnion, Finset.mem_coe] using hx
  choose g hg using hex
  let N : ℕ := S₀.attach.sup fun x ↦ g x.val x.property
  refine ⟨N, fun n hn ↦ ?_⟩
  have hsub : ∀ x ∈ S₀, x ∈ V_seq n := fun x hx ↦ by
    have hleN : g x hx ≤ N :=
      Finset.le_sup (f := fun y : {z // z ∈ S₀} ↦ g y.val y.property) (Finset.mem_attach _ ⟨x, hx⟩)
    exact hmono (hleN.trans hn) (hg x hx)
  have hreach_induce : ∀ a b : V_seq n,
      Reachable (D.induce (V_seq n : Set V)) a b ↔ Reachable D a.val b.val := by
    intro a b
    refine ⟨fun hab ↦ ?_, fun hab ↦ ?_⟩
    · rw [reachable_iff] at hab ⊢
      induction hab with
      | refl => exact ReflTransGen.refl
      | @tail c d _ hcd ih => exact ih.tail (Digraph.induce_adj.mp hcd)
    · rw [reachable_iff] at hab ⊢
      suffices haux : ∀ {x y : V}, ReflTransGen D.Adj x y → (hx : x ∈ V_seq n) →
          (hy : y ∈ V_seq n) →
          ReflTransGen (D.induce (V_seq n : Set V)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from
        haux hab a.property b.property
      intro x y hxy hx _
      induction hxy with
      | refl => exact ReflTransGen.refl
      | @tail c d _ hcd ih =>
        exact (ih (hsub c (hS₀ c d hcd).1)).tail (Digraph.induce_adj.mpr hcd)
  refine ⟨fun u v ↦ ?_, fun u v huv hadj ↦ huv.elim
    (fun hu ↦ hu (hsub u (hS₀ u v hadj.1).1)) (fun hv ↦ hv (hsub v (hS₀ u v hadj.1).2))⟩
  let _ : DecidableRel (D.induce (V_seq n : Set V)).Adj :=
    fun a b ↦ decidable_of_iff (D.Adj a.val b.val) Digraph.induce_adj.symm
  rw [finiteCandidateReduction_eq_minimalEdges, minimalEdges_adj, minimalEdges_adj,
    Digraph.induce_adj]
  refine and_congr Iff.rfl (not_congr ⟨?_, ?_⟩)
  · rintro ⟨w, hwu, hwv, huw, hwv_r⟩
    exact ⟨w.val, fun heq ↦ hwu (Subtype.ext heq), fun heq ↦ hwv (Subtype.ext heq),
      (hreach_induce u w).mp huw, (hreach_induce w v).mp hwv_r⟩
  · rintro ⟨w, hwu, hwv, huw, hwv_r⟩
    have hw_mem : w ∈ V_seq n := by
      rcases ReflTransGen.cases_tail (reachable_iff.mp huw) with heq | ⟨c, -, hcw⟩
      · exact (hwu heq).elim
      · exact hsub w (hS₀ c w hcw).2
    exact ⟨⟨w, hw_mem⟩, fun heq ↦ hwu (congrArg Subtype.val heq),
      fun heq ↦ hwv (congrArg Subtype.val heq),
      (hreach_induce u ⟨w, hw_mem⟩).mpr huw, (hreach_induce ⟨w, hw_mem⟩ v).mpr hwv_r⟩

end FiniteReductionAndStabilization

end Digraph

end

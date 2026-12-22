module

public import PaperLib.Statistics.Causal.DSeparation
public import PaperLib.Probability.GraphicalModel.BayesianNetwork

import Mathlib.Data.Fintype.Option

/-!
# Back-Door Adjustment in Finite Causal Bayesian Networks

Causal intervention surgery on conditional probability tables, interventional joint
distributions, graph-structural $d$-separation properties under subdigraph inclusion, vertex
induction, and Pearl's regime-augmented digraph `Digraph.augDigraph`, culminating in Pearl's
(1995, Theorem 1) back-door adjustment formula (`ProbabilityTheory.backdoor_adjustment`) and
non-vacuity and confounding-bias witnesses on `Fin 3`.

## Main declarations

- `Digraph.isDSeparated_anti`, `Digraph.IsBackDoorSet.anti`,
  `Digraph.deleteInEdges_isDSeparated_anti`, `Digraph.isDSeparated_induce`,
  `Digraph.IsBackDoorSet.induce`, `Digraph.IsAcyclic.isDSeparated_iff_dSeparated`
- `Digraph.augDigraph`, `Digraph.augDigraph_isAcyclic`,
  `Digraph.augDigraph_isDSeparated_none_of_isBackDoorSet`
- `ProbabilityTheory.interveneCPT`, `ProbabilityTheory.interventionalJointDist`,
  `ProbabilityTheory.isCondProbTableFamily_interveneCPT`,
  `ProbabilityTheory.isProbDist_interventionalJointDist`
- `ProbabilityTheory.nonAncestor_interventional_eq`, `ProbabilityTheory.backdoorConfig`,
  `ProbabilityTheory.backdoor_adjustment`
- `ProbabilityTheory.exists_fin_three_backdoor_adjustment_witness`,
  `ProbabilityTheory.exists_fin_three_not_backdoor_adjustment_counterexample`
-/

public section

open Function Relation
open scoped BigOperators

namespace Digraph
section MonotonicityAndInduction
variable {V : Type*}

private def SignedWalk.mapOfLe {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) :
    ∀ {u v : V}, SignedWalk D₁ u v → SignedWalk D₂ u v
  | _, _, .nil => .nil
  | _, _, .consFwd h rest => .consFwd (hle h) (mapOfLe hle rest)
  | _, _, .consBwd h rest => .consBwd (hle h) (mapOfLe hle rest)

private lemma SignedWalk.isActive_mapOfLe {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {Z : Set V} :
    ∀ {u v : V} (w : SignedWalk D₁ u v), w.IsActive Z → (w.mapOfLe hle).IsActive Z := by
  intro u v w
  induction w using SignedWalk.IsActive.induct with
  | case1 => exact id
  | case2 => exact id
  | case3 _ _ _ _ _ _ _ ih => intro hw; exact ⟨hw.1, ih hw.2⟩
  | case4 _ _ _ _ _ _ _ ih =>
    intro hw; exact ⟨hw.1, D₁.ancestorSet_mono_digraph hle Z hw.2.1, ih hw.2.2⟩
  | case5 _ _ _ _ _ ih => intro hw; exact ⟨hw.1, ih hw.2⟩

/-- $d$-separation is antitone with respect to spanning subdigraph inclusion. -/
theorem isDSeparated_anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {X Y Z : Set V}
    (h : D₂.IsDSeparated X Y Z) : D₁.IsDSeparated X Y Z :=
  fun ⟨x, hx, y, hy, w, hw⟩ ↦ h ⟨x, hx, y, hy, w.mapOfLe hle, w.isActive_mapOfLe hle hw⟩

private lemma descendantSet_mono_digraph {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) (S : Set V) :
    D₁.descendantSet S ⊆ D₂.descendantSet S := by
  rw [descendantSet_eq_ancestorSet_reverse, descendantSet_eq_ancestorSet_reverse]
  exact ancestorSet_mono_digraph (reverse_mono hle) S

/-- Back-door admissibility is antitone with respect to spanning subdigraph inclusion. -/
theorem IsBackDoorSet.anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {X Y Z : Set V}
    (h : D₂.IsBackDoorSet X Y Z) : D₁.IsBackDoorSet X Y Z :=
  ⟨h.1.mono_right (descendantSet_mono_digraph hle X),
    isDSeparated_anti (fun _ _ huv ↦ (deleteOutEdges_adj _ _ _ _).mpr
      ⟨((deleteOutEdges_adj _ _ _ _).mp huv).1, hle ((deleteOutEdges_adj _ _ _ _).mp huv).2⟩)
      h.2⟩

/-- $d$-separation in the incoming-deleted surgical digraph `D.deleteInEdges X` is antitone in
`D`. -/
theorem deleteInEdges_isDSeparated_anti {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {X Y Z : Set V}
    (h : (D₂.deleteInEdges X).IsDSeparated X Y Z) : (D₁.deleteInEdges X).IsDSeparated X Y Z :=
  isDSeparated_anti (fun _ _ huv ↦ (deleteInEdges_adj _ _ _ _).mpr
    ⟨((deleteInEdges_adj _ _ _ _).mp huv).1, hle ((deleteInEdges_adj _ _ _ _).mp huv).2⟩)
    h

private def SignedWalk.mapVal {D : Digraph V} {S : Set V} :
    ∀ {u v : S}, SignedWalk (D.induce S) u v → SignedWalk D u.val v.val
  | _, _, .nil => .nil
  | _, _, .consFwd h rest => .consFwd (induce_adj.mp h) (mapVal rest)
  | _, _, .consBwd h rest => .consBwd (induce_adj.mp h) (mapVal rest)

private lemma reflTransGen_induce_val {D : Digraph V} {S : Set V} {a b : S}
    (hab : ReflTransGen (D.induce S).Adj a b) : ReflTransGen D.Adj a.val b.val := by
  induction hab with
  | refl => exact .refl
  | tail _ hadj ih => exact ih.tail (induce_adj.mp hadj)

private lemma SignedWalk.isActive_mapVal {D : Digraph V} {S Z : Set V} :
    ∀ {u v : S} (w : SignedWalk (D.induce S) u v),
      w.IsActive (Subtype.val ⁻¹' Z) → w.mapVal.IsActive Z := by
  intro u v w
  induction w using SignedWalk.IsActive.induct with
  | case1 => exact id
  | case2 => exact id
  | case3 _ _ _ _ _ _ _ ih => intro hw; exact ⟨hw.1, ih hw.2⟩
  | case4 _ _ _ _ _ _ _ ih =>
    intro hw
    obtain ⟨z, hz, hmz⟩ := hw.2.1
    exact ⟨hw.1, ⟨z.val, hz, reflTransGen_induce_val hmz⟩, ih hw.2.2⟩
  | case5 _ _ _ _ _ ih => intro hw; exact ⟨hw.1, ih hw.2⟩

/-- $d$-separation passes from a digraph `D` to any induced subdigraph `D.induce S`. -/
theorem isDSeparated_induce {D : Digraph V} {S X Y Z : Set V} (h : D.IsDSeparated X Y Z) :
    (D.induce S).IsDSeparated (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' Z) :=
  fun ⟨x, hx, y, hy, w, hw⟩ ↦ h ⟨x.val, hx, y.val, hy, w.mapVal, w.isActive_mapVal hw⟩

/-- Back-door admissibility passes from a digraph `D` to any induced subdigraph `D.induce S`. -/
theorem IsBackDoorSet.induce {D : Digraph V} {S X Y Z : Set V}
    (hbd : D.IsBackDoorSet X Y Z) :
    (D.induce S).IsBackDoorSet
      (Subtype.val ⁻¹' X) (Subtype.val ⁻¹' Y) (Subtype.val ⁻¹' Z) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z hz ⟨x, hx, hxz⟩
    exact hbd.1.le_bot ⟨hz, ⟨x.val, hx, reflTransGen_induce_val hxz⟩⟩
  · have hle :
        (D.induce S).deleteOutEdges (Subtype.val ⁻¹' X) ≤ (D.deleteOutEdges X).induce S :=
      fun _ _ hadj ↦ induce_adj.mpr ⟨hadj.1, induce_adj.mp hadj.2⟩
    exact isDSeparated_anti hle (isDSeparated_induce hbd.2)

/-- For any acyclic digraph `D`, `D.IsDSeparated` agrees with `D.DSeparated`. -/
theorem IsAcyclic.isDSeparated_iff_dSeparated {D : Digraph V} (hD : D.IsAcyclic)
    (A B C : Set V) : D.IsDSeparated A B C ↔ D.DSeparated A B C := by
  rw [isDSeparated_iff_isMoralSeparated,
    hD.dSeparated_iff_separates_moralGraph_induce_ancestralClosure]
  refine ⟨fun hM a ha b hb p ↦ hM ha hb a.property b.property p, fun hS x hx y hy hxA hyA p ↦ ?_⟩
  exact hS (a := ⟨x, hxA⟩) hx (b := ⟨y, hyA⟩) hy p

end MonotonicityAndInduction

section AugmentedDigraph
variable {V : Type*}

/-- Pearl's intervention-augmented digraph on `Option V`, adjoining a single root regime vertex
`none` with sole outgoing arc `none → some x₀` and keeping all original arcs of `D` on `some`. -/
def augDigraph (D : Digraph V) (x₀ : V) : Digraph (Option V) where
  Adj a b := match a, b with
    | none, some v => v = x₀
    | some u, some v => D.Adj u v
    | _, none => False

/-- Definitional unfolding of `Digraph.augDigraph`. -/
lemma augDigraph_def (D : Digraph V) (x₀ : V) :
    augDigraph D x₀ = ⟨fun a b ↦ match a, b with
      | none, some v => v = x₀
      | some u, some v => D.Adj u v
      | _, none => False⟩ := by rfl

/-- Adjacency characterization in Pearl's augmented digraph `augDigraph D x₀`. -/
@[simp, grind =] theorem augDigraph_adj (D : Digraph V) (x₀ : V) (a b : Option V) :
    (augDigraph D x₀).Adj a b ↔
      (a = none ∧ b = some x₀) ∨ ∃ u v : V, a = some u ∧ b = some v ∧ D.Adj u v := by
  cases a <;> cases b <;> simp [augDigraph, eq_comm]

private lemma augDigraph_adj_some_iff {D : Digraph V} {x₀ u v : V} :
    (augDigraph D x₀).Adj (some u) (some v) ↔ D.Adj u v := by simp

private lemma augDigraph_adj_none_iff {D : Digraph V} {x₀ : V} {b : Option V} :
    (augDigraph D x₀).Adj none b ↔ b = some x₀ := by cases b <;> simp

private lemma not_augDigraph_adj_none {D : Digraph V} {x₀ : V} {a : Option V} :
    ¬ (augDigraph D x₀).Adj a none := by cases a <;> simp

private lemma augDigraph_transGen_aux {D : Digraph V} {x₀ : V} :
    ∀ {a b : Option V}, TransGen (augDigraph D x₀).Adj a b →
      b ≠ none ∧ ∀ u v : V, a = some u → b = some v → TransGen D.Adj u v := by
  intro a b h
  induction h with
  | @single c hab =>
    cases c with
    | none => exact (not_augDigraph_adj_none hab).elim
    | some v =>
      refine ⟨Option.some_ne_none _, fun u v' hu hv ↦ ?_⟩
      cases hu; cases hv
      exact .single (augDigraph_adj_some_iff.mp hab)
  | @tail y z _ hzy ih =>
    cases z with
    | none => exact (not_augDigraph_adj_none hzy).elim
    | some v =>
      cases y with
      | none => exact (ih.1 rfl).elim
      | some w =>
        refine ⟨Option.some_ne_none _, fun u v' hu hv ↦ ?_⟩
        cases hv
        exact (ih.2 u w hu rfl).tail (augDigraph_adj_some_iff.mp hzy)

/-- Augmenting an acyclic digraph `D` by a root intervention vertex preserves acyclicity. -/
theorem augDigraph_isAcyclic {D : Digraph V} (hD : D.IsAcyclic) (x₀ : V) :
    (augDigraph D x₀).IsAcyclic := by
  intro a haa
  have haux := augDigraph_transGen_aux haa
  cases a with
  | none => exact haux.1 rfl
  | some u => exact hD u (haux.2 u u rfl rfl)

private lemma augDigraph_mem_ancestorSet_some_iff {D : Digraph V} {x₀ : V} {S : Set V}
    {m : V} : (some m : Option V) ∈ (augDigraph D x₀).ancestorSet (some '' S) ↔
      m ∈ D.ancestorSet S := by
  constructor
  · rintro ⟨z, ⟨s, hs, rfl⟩, hmz⟩
    refine ⟨s, hs, ?_⟩
    rcases reflTransGen_iff_eq_or_transGen.mp hmz with heq | htr
    · cases heq; exact .refl
    · exact ((augDigraph_transGen_aux htr).2 m s rfl rfl).to_reflTransGen
  · rintro ⟨s, hs, hms⟩
    have hlift : ReflTransGen (augDigraph D x₀).Adj (some m) (some s) := by
      clear hs
      induction hms with
      | refl => exact .refl
      | tail _ huv ih => exact ih.tail (augDigraph_adj_some_iff.mpr huv)
    exact ⟨some s, ⟨s, hs, rfl⟩, hlift⟩

private lemma augDigraph_consFwd_empty_descendant {D : Digraph V} {x₀ : V} :
    ∀ {a b : Option V} (rest : SignedWalk (augDigraph D x₀) a b)
      {p : Option V} (h₁ : (augDigraph D x₀).Adj p a),
      (SignedWalk.consFwd h₁ rest).IsActive ∅ →
      ∀ {u : V}, a = some u → ∃ z : V, b = some z ∧ ReflTransGen D.Adj u z := by
  intro a b rest
  induction rest with
  | nil => intro _ _ _ u ha; subst ha; exact ⟨u, rfl, .refl⟩
  | @consFwd a m b h₂ r ih =>
    intro _ _ hw u ha; subst ha
    cases m with
    | none => exact (not_augDigraph_adj_none h₂).elim
    | some m' =>
      obtain ⟨z, rfl, hmz⟩ := ih h₂ hw.2 rfl
      exact ⟨z, rfl, .head (augDigraph_adj_some_iff.mp h₂) hmz⟩
  | consBwd _ _ => intro _ _ hw _ _; obtain ⟨_, hz, _⟩ := hw.2.1; exact hz.elim

private lemma exists_bwd_walk_isActive_of_reflTransGen {D : Digraph V} {Z : Set V} {c y₀ x₀ : V}
    (hcZ : c ∉ D.ancestorSet Z) (s : SignedWalk D c y₀) (hs : s.IsActive Z)
    (hnofwd : ¬ s.HasFwdStepFrom {x₀}) :
    ∀ {b : V}, ReflTransGen D.Adj c b →
      ∃ w : SignedWalk D b y₀, w.IsActive Z ∧ ¬ w.HasFwdStepFrom {x₀} := by
  intro b hcb
  induction hcb with
  | refl => exact ⟨s, hs, hnofwd⟩
  | @tail a b hca hab ih =>
    obtain ⟨w, hw_act, hw_nofwd⟩ := ih
    exact ⟨.consBwd hab w, ⟨fun hbZ ↦ hcZ ⟨b, hbZ, hca.tail hab⟩, hw_act⟩,
      by simpa using hw_nofwd⟩

private lemma split_active_insert_walk {D : Digraph V} {x₀ y₀ : V} {Z : Set V} :
    ∀ {u : V} (p : SignedWalk D u y₀), p.IsActive (insert x₀ Z) →
      (p.IsActive Z ∧ ¬ p.HasFwdStepFrom {x₀}) ∨
        ∃ c : V, c ∈ D.ancestorSet {x₀} ∧ c ∉ D.ancestorSet Z ∧
          ∃ s : SignedWalk D c y₀, s.IsActive Z ∧ ¬ s.HasFwdStepFrom {x₀} := by
  intro u p
  induction p using SignedWalk.IsActive.induct with
  | case1 u => intro hp; exact .inl ⟨fun h ↦ hp (.inr h), by simp⟩
  | case2 u v h =>
    intro hp
    have hu_ne : u ≠ x₀ := fun heq ↦ hp.1 (.inl heq)
    exact .inl ⟨⟨fun hu ↦ hp.1 (.inr hu), fun hv ↦ hp.2 (.inr hv)⟩, by simp [hu_ne]⟩
  | case3 u _ _ _ _ _ _ ih =>
    intro hp
    have hu_ne : u ≠ x₀ := fun heq ↦ hp.1 (.inl heq)
    rcases ih hp.2 with ⟨hr_act, hr_nofwd⟩ | hcol
    · exact .inl ⟨⟨fun hu ↦ hp.1 (.inr hu), hr_act⟩, by simp [hu_ne, hr_nofwd]⟩
    · exact .inr hcol
  | case4 u _ m _ _ h₂ r ih =>
    intro hp
    have hu_ne : u ≠ x₀ := fun heq ↦ hp.1 (.inl heq)
    rcases ih hp.2.2 with ⟨hr_act, hr_nofwd⟩ | hcol
    · classical
      by_cases hmZ : m ∈ D.ancestorSet Z
      · exact .inl ⟨⟨fun hu ↦ hp.1 (.inr hu), hmZ, hr_act⟩, by simp [hu_ne, hr_nofwd]⟩
      · have hm_x₀ : m ∈ D.ancestorSet {x₀} := by
          have hm_anc := hp.2.1
          rw [← Set.singleton_union, ancestorSet_union] at hm_anc
          exact hm_anc.resolve_right hmZ
        exact .inr ⟨m, hm_x₀, hmZ, .consBwd h₂ r,
          (SignedWalk.isActive_consBwd h₂ r).mpr ⟨fun h ↦ hmZ (D.subset_ancestorSet Z h), hr_act⟩,
          by simpa using hr_nofwd⟩
    · exact .inr hcol
  | case5 u _ _ _ _ ih =>
    intro hp
    rcases ih hp.2 with ⟨hr_act, hr_nofwd⟩ | hcol
    · exact .inl ⟨⟨fun hu ↦ hp.1 (.inr hu), hr_act⟩, by simpa using hr_nofwd⟩
    · exact .inr hcol

private lemma augDigraph_split_none {D : Digraph V} {x₀ : V} {Z' : Set (Option V)} :
    ∀ {a b : Option V} (p : SignedWalk (augDigraph D x₀) a b), p.IsActive Z' →
      (∀ z ∈ p.support, z ≠ none) ∨
        ∃ q : SignedWalk (augDigraph D x₀) none b, q.IsActive Z' ∧ q.length ≤ p.length := by
  intro a b p
  induction p using SignedWalk.IsActive.induct with
  | case1 a =>
    intro hp
    cases a with
    | none => exact .inr ⟨.nil, hp, le_rfl⟩
    | some _ => exact .inl (by simp)
  | case2 a b h =>
    intro hp
    cases a with
    | none => exact .inr ⟨.consFwd h .nil, hp, le_rfl⟩
    | some _ =>
      cases b with
      | none => exact (not_augDigraph_adj_none h).elim
      | some _ => exact .inl (by simp)
  | case3 a _ _ h₁ _ h₂ r ih =>
    intro hp
    cases a with
    | none => exact .inr ⟨.consFwd h₁ (.consFwd h₂ r), hp, le_rfl⟩
    | some _ =>
      rcases ih hp.2 with hsome | ⟨q, hq, hqlen⟩
      · refine .inl fun z hz ↦ ?_
        rw [SignedWalk.support_consFwd, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Option.some_ne_none _
        · exact hsome z hz
      · exact .inr ⟨q, hq, hqlen.trans (Nat.le_succ _)⟩
  | case4 a _ m h₁ _ h₂ r ih =>
    intro hp
    cases a with
    | none => exact .inr ⟨.consFwd h₁ (.consBwd h₂ r), hp, le_rfl⟩
    | some _ =>
      cases m with
      | none => exact (not_augDigraph_adj_none h₁).elim
      | some _ =>
        rcases ih hp.2.2 with hsome | ⟨q, hq, hqlen⟩
        · refine .inl fun z hz ↦ ?_
          rw [SignedWalk.support_consFwd, SignedWalk.support_consBwd,
            List.mem_cons, List.mem_cons] at hz
          rcases hz with rfl | rfl | hz
          · exact Option.some_ne_none _
          · exact Option.some_ne_none _
          · exact hsome z hz
        · exact .inr ⟨q, hq, hqlen.trans (by
            rw [SignedWalk.length_consFwd, SignedWalk.length_consBwd]; omega)⟩
  | case5 a _ _ h₁ r ih =>
    intro hp
    cases a with
    | none => exact .inr ⟨.consBwd h₁ r, hp, le_rfl⟩
    | some _ =>
      rcases ih hp.2 with hsome | ⟨q, hq, hqlen⟩
      · refine .inl fun z hz ↦ ?_
        rw [SignedWalk.support_consBwd, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact Option.some_ne_none _
        · exact hsome z hz
      · exact .inr ⟨q, hq, hqlen.trans (Nat.le_succ _)⟩

private lemma augDigraph_lift_walk {D : Digraph V} {x₀ : V} {Z : Set V} :
    ∀ {a b : Option V} (p : SignedWalk (augDigraph D x₀) a b),
      (∀ z ∈ p.support, z ≠ none) → p.IsActive (insert (some x₀) (some '' Z)) →
      ∀ {u v : V}, a = some u → b = some v →
        ∃ p₀ : SignedWalk D u v, p₀.IsActive (insert x₀ Z) ∧
          ((∀ {w : Option V} (h : (augDigraph D x₀).Adj w a)
            (r : SignedWalk (augDigraph D x₀) w b), p ≠ .consBwd h r) →
            ∀ {w' : V} (h' : D.Adj w' u) (r' : SignedWalk D w' v), p₀ ≠ .consBwd h' r') := by
  have hmem : ∀ {y : V}, (some y : Option V) ∉ insert (some x₀) (some '' Z) →
      y ∉ insert x₀ Z := by
    rintro y hy (rfl | hyZ)
    · exact hy (Set.mem_insert _ _)
    · exact hy (Set.mem_insert_of_mem _ ⟨y, hyZ, rfl⟩)
  intro a b p
  induction p using SignedWalk.IsActive.induct with
  | case1 a =>
    intro _ hp u v ha hb; subst ha; cases hb
    exact ⟨.nil, hmem hp, by rintro _ _ _ _ ⟨⟩⟩
  | case2 a b h =>
    intro _ hp u v ha hb; subst ha hb
    exact ⟨.consFwd (augDigraph_adj_some_iff.mp h) .nil, ⟨hmem hp.1, hmem hp.2⟩,
      by rintro _ _ _ _ ⟨⟩⟩
  | case3 a _ m h₁ _ h₂ r ih =>
    intro hne hp u v ha hb; subst ha hb
    have hm_ne : m ≠ none := hne m (List.mem_cons_of_mem _ (SignedWalk.start_mem_support _))
    cases m with
    | none => exact (hm_ne rfl).elim
    | some m' =>
      obtain ⟨p₀, hp₀, hnobwd⟩ := ih
        (fun z hz ↦ hne z (List.mem_cons_of_mem _ hz)) hp.2 rfl rfl
      have hp₀_nb : ∀ {w' : V} (h' : D.Adj w' m') (r' : SignedWalk D w' v),
          p₀ ≠ .consBwd h' r' := hnobwd (by rintro _ _ _ ⟨⟩)
      refine ⟨.consFwd (augDigraph_adj_some_iff.mp h₁) p₀, ?_, by rintro _ _ _ _ ⟨⟩⟩
      cases p₀ with
      | nil => exact ⟨hmem hp.1, hp₀⟩
      | consFwd _ _ => exact ⟨hmem hp.1, hp₀⟩
      | consBwd h' r' => exact (hp₀_nb h' r' rfl).elim
  | case4 a _ m h₁ v₂ h₂ r ih =>
    intro hne hp u v ha hb; subst ha hb
    have hm_ne : m ≠ none := hne m (List.mem_cons_of_mem _ (SignedWalk.start_mem_support _))
    cases m with
    | none => exact (hm_ne rfl).elim
    | some m' =>
      have hv₂_ne : v₂ ≠ none :=
        hne v₂ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (SignedWalk.start_mem_support r)))
      cases v₂ with
      | none => exact (hv₂_ne rfl).elim
      | some v₂' =>
        obtain ⟨p₀, hp₀, -⟩ := ih
          (fun z hz ↦ hne z (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hz))) hp.2.2 rfl rfl
        have hm_anc : m' ∈ D.ancestorSet (insert x₀ Z) := by
          have hanc := hp.2.1
          have heq : insert (some x₀) (some '' Z) = some '' insert x₀ Z := by ext; simp
          rw [heq] at hanc
          exact augDigraph_mem_ancestorSet_some_iff.mp hanc
        exact ⟨.consFwd (augDigraph_adj_some_iff.mp h₁)
          (.consBwd (augDigraph_adj_some_iff.mp h₂) p₀),
          ⟨hmem hp.1, hm_anc, hp₀⟩, by rintro _ _ _ _ ⟨⟩⟩
  | case5 a _ m h₁ r ih =>
    intro hne hp u v ha hb; subst ha hb
    have hm_ne : m ≠ none := hne m (List.mem_cons_of_mem _ (SignedWalk.start_mem_support r))
    cases m with
    | none => exact (hm_ne rfl).elim
    | some m' =>
      obtain ⟨p₀, hp₀, -⟩ := ih
        (fun z hz ↦ hne z (List.mem_cons_of_mem _ hz)) hp.2 rfl rfl
      exact ⟨.consBwd (augDigraph_adj_some_iff.mp h₁) p₀,
        ⟨hmem hp.1, hp₀⟩, fun hno ↦ (hno h₁ r rfl).elim⟩

private lemma augDigraph_no_active_none_aux {D : Digraph V} {x₀ y₀ : V} {Z : Set V}
    (hbd : D.IsBackDoorSet {x₀} {y₀} Z) :
    ∀ (n : ℕ) (w : SignedWalk (augDigraph D x₀) none (some y₀)),
      w.length = n → ¬ w.IsActive (insert (some x₀) (some '' Z)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hw
    have hx₀Z : x₀ ∉ Z := fun hx ↦ hbd.1.le_bot ⟨hx, ⟨x₀, rfl, .refl⟩⟩
    cases w with
    | consBwd h _ => exact (not_augDigraph_adj_none h).elim
    | @consFwd _ m _ h₁ rest =>
      obtain rfl : m = some x₀ := augDigraph_adj_none_iff.mp h₁
      cases rest with
      | nil => exact hw.2 (Set.mem_insert _ _)
      | consFwd _ _ => exact hw.2.start_notMem (Set.mem_insert _ _)
      | @consBwd _ v _ h₂ r =>
        rcases augDigraph_split_none r hw.2.2 with hsome | ⟨q, hq, hqlen⟩
        · have hv_ne : v ≠ none := hsome v (SignedWalk.start_mem_support r)
          cases v with
          | none => exact (hv_ne rfl).elim
          | some u =>
            obtain ⟨p₀, hp₀, -⟩ := augDigraph_lift_walk r hsome hw.2.2 rfl rfl
            rcases split_active_insert_walk p₀ hp₀ with
              ⟨hp₀_act, hp₀_nofwd⟩ | ⟨c, ⟨_, hc, hcx₀⟩, hcZ, s, hs_act, hs_nofwd⟩
            · have hw' : (SignedWalk.consBwd (augDigraph_adj_some_iff.mp h₂) p₀).IsActive Z :=
                ⟨hx₀Z, hp₀_act⟩
              have hnofwd : ¬ (SignedWalk.consBwd
                  (augDigraph_adj_some_iff.mp h₂) p₀).HasFwdStepFrom {x₀} := by
                simpa using hp₀_nofwd
              exact hnofwd (hbd.hasFwdStepFrom_of_isActive rfl rfl hw').2
            · rw [Set.mem_singleton_iff] at hc; subst hc
              obtain ⟨w', hw'_act, hw'_nofwd⟩ :=
                exists_bwd_walk_isActive_of_reflTransGen hcZ s hs_act hs_nofwd hcx₀
              exact hw'_nofwd (hbd.hasFwdStepFrom_of_isActive rfl rfl hw'_act).2
        · have hlt : q.length < n := by
            rw [← hlen]; simp only [SignedWalk.length_consFwd, SignedWalk.length_consBwd]
            omega
          exact ih q.length hlt q rfl hq

/-- In Pearl's augmented digraph `augDigraph D x₀`, if `Z` is back-door admissible for
`({x₀}, {y₀})` in `D`, then `{none}` is $d$-separated from `{some y₀}` given
`insert (some x₀) (some '' Z)` and `{none}` is $d$-separated from `some '' Z` given `∅`. -/
theorem augDigraph_isDSeparated_none_of_isBackDoorSet {D : Digraph V} {x₀ y₀ : V} {Z : Set V}
    (hbd : D.IsBackDoorSet {x₀} {y₀} Z) :
    (augDigraph D x₀).IsDSeparated {none} {some y₀} (insert (some x₀) (some '' Z)) ∧
      (augDigraph D x₀).IsDSeparated {none} (some '' Z) ∅ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨a, ha, b, hb, w, hw⟩
    rw [Set.mem_singleton_iff] at ha hb; subst ha hb
    exact augDigraph_no_active_none_aux hbd w.length w rfl hw
  · rintro ⟨a, ha, b, ⟨z, hz, rfl⟩, w, hw⟩
    rw [Set.mem_singleton_iff] at ha; subst ha
    cases w with
    | consBwd h _ => exact (not_augDigraph_adj_none h).elim
    | @consFwd _ m _ h₁ rest =>
      obtain rfl : m = some x₀ := augDigraph_adj_none_iff.mp h₁
      obtain ⟨z', hz', hxz⟩ := augDigraph_consFwd_empty_descendant rest h₁ hw rfl
      cases hz'
      exact hbd.1.le_bot ⟨hz, ⟨x₀, rfl, hxz⟩⟩

end AugmentedDigraph
end Digraph

namespace ProbabilityTheory
universe u
section InterventionalCPT
variable {V : Type*} {α : V → Type*}

/-- Interventional conditional probability table family on `D.deleteInEdges {x₀}` replacing the
mechanism at `x₀` by the point mass at `a₀` and retaining `K v` for all `v ≠ x₀`. -/
noncomputable def interveneCPT (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) (v : V)
    (u : ∀ w : (D.deleteInEdges {x₀}).inNeighborSet v, α w.val) (a : α v) : ℝ := by
  classical
  exact if hv : v = x₀ then
    if hv ▸ a = a₀ then 1 else 0
  else
    K v (fun w ↦ u ⟨w.val, Digraph.mem_inNeighborSet_iff.mpr
      ⟨hv, Digraph.mem_inNeighborSet_iff.mp w.property⟩⟩) a

/-- Definitional unfolding of `ProbabilityTheory.interveneCPT`. -/
lemma interveneCPT_def (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) :
    interveneCPT D K x₀ a₀ = fun v u a ↦ by
      classical
      exact if hv : v = x₀ then
        if hv ▸ a = a₀ then 1 else 0
      else
        K v (fun w ↦ u ⟨w.val, Digraph.mem_inNeighborSet_iff.mpr
          ⟨hv, Digraph.mem_inNeighborSet_iff.mp w.property⟩⟩) a := by rfl

/-- At the intervened vertex `x₀`, `interveneCPT D K x₀ a₀` assigns mass `1` to `a₀`. -/
@[simp] theorem interveneCPT_self_apply (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀)
    (u : ∀ w : (D.deleteInEdges {x₀}).inNeighborSet x₀, α w.val) :
    interveneCPT D K x₀ a₀ x₀ u a₀ = 1 := by
  classical simp [interveneCPT]

/-- At the intervened vertex `x₀`, `interveneCPT D K x₀ a₀` assigns mass `0` to `a ≠ a₀`. -/
@[simp] theorem interveneCPT_self_of_ne (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) {a₀ a : α x₀} (ha : a ≠ a₀)
    (u : ∀ w : (D.deleteInEdges {x₀}).inNeighborSet x₀, α w.val) :
    interveneCPT D K x₀ a₀ x₀ u a = 0 := by
  classical simp [interveneCPT, ha]

/-- At any vertex `v ≠ x₀`, `interveneCPT D K x₀ a₀` agrees with the original table `K v`. -/
@[simp] theorem interveneCPT_of_ne (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    {x₀ v : V} (hv : v ≠ x₀) (a₀ : α x₀)
    (u : ∀ w : (D.deleteInEdges {x₀}).inNeighborSet v, α w.val) (a : α v) :
    interveneCPT D K x₀ a₀ v u a =
      K v (fun w ↦ u ⟨w.val, Digraph.mem_inNeighborSet_iff.mpr
        ⟨hv, Digraph.mem_inNeighborSet_iff.mp w.property⟩⟩) a := by
  classical simp [interveneCPT, hv]

/-- Intervening on a valid CPT family produces a valid CPT family on `D.deleteInEdges {x₀}`. -/
theorem isCondProbTableFamily_interveneCPT [∀ v, Fintype (α v)] {D : Digraph V}
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (x₀ : V) (a₀ : α x₀) :
    IsCondProbTableFamily (D.deleteInEdges {x₀}) (interveneCPT D K x₀ a₀) := by
  classical
  intro v u
  by_cases hv : v = x₀
  · subst hv; rw [isProbDist_iff]
    refine ⟨fun a ↦ ?_, ?_⟩
    · by_cases ha : a = a₀ <;> simp [ha]
    · rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; simp [ha]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · simpa [hv] using hK v _

/-- The interventional joint distribution induced by `do(x₀ := a₀)` on `D`. -/
noncomputable def interventionalJointDist [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) (x : ∀ v, α v) : ℝ :=
  bayesianJointDist (D.deleteInEdges {x₀}) (interveneCPT D K x₀ a₀) x

/-- Definitional unfolding of `ProbabilityTheory.interventionalJointDist`. -/
lemma interventionalJointDist_def [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) :
    interventionalJointDist D K x₀ a₀ =
      bayesianJointDist (D.deleteInEdges {x₀}) (interveneCPT D K x₀ a₀) := by rfl

/-- Pointwise evaluation of `ProbabilityTheory.interventionalJointDist`. -/
@[simp, grind =] theorem interventionalJointDist_apply [Fintype V] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) (x : ∀ v, α v) :
    interventionalJointDist D K x₀ a₀ x =
      bayesianJointDist (D.deleteInEdges {x₀}) (interveneCPT D K x₀ a₀) x := by rfl

/-- On an acyclic digraph over finite nonempty coordinate spaces, `interventionalJointDist` is a
valid probability distribution. -/
theorem isProbDist_interventionalJointDist [Fintype V] [∀ v, Fintype (α v)]
    [∀ v, Nonempty (α v)] [Fintype (∀ v, α v)] {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (x₀ : V) (a₀ : α x₀) :
    IsProbDist (interventionalJointDist D K x₀ a₀) :=
  isProbDist_bayesianJointDist (hD.deleteInEdges {x₀})
    (isCondProbTableFamily_interveneCPT hK x₀ a₀)

end InterventionalCPT

section BackdoorFormula

private lemma cylinderMarginal_subset_eq_of_eq_on_superset
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    {p q : (∀ v, α v) → ℝ} {S U : Set V} (hSU : S ⊆ U)
    (heq : ∀ y : ∀ v, α v, cylinderMarginal p U y = cylinderMarginal q U y)
    (x : ∀ v, α v) :
    cylinderMarginal p S x = cylinderMarginal q S x := by
  classical
  let ext : (∀ u : U, α u.val) → ∀ v : V, α v :=
    fun z v ↦ if hv : v ∈ U then z ⟨v, hv⟩ else x v
  have hrep : ∀ r : (∀ v, α v) → ℝ, cylinderMarginal r S x =
      ∑ z : ∀ u : U, α u.val,
        if ∀ u : U, u.val ∈ S → z u = x u.val then cylinderMarginal r U (ext z) else 0 := by
    intro r; simp_rw [cylinderMarginal_eq_sum]
    have hswap : (∑ z : ∀ u : U, α u.val,
          if ∀ u : U, u.val ∈ S → z u = x u.val then
            ∑ y : ∀ v, α v, if ∀ v ∈ U, y v = ext z v then r y else 0
          else 0) =
        ∑ y : ∀ v, α v, ∑ z : ∀ u : U, α u.val,
          if (∀ u : U, u.val ∈ S → z u = x u.val) ∧ (∀ v ∈ U, y v = ext z v) then r y else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      by_cases hz : ∀ u : U, u.val ∈ S → z u = x u.val
      · rw [ite_eq_left hz]
        refine Finset.sum_congr rfl fun y _ ↦
          ite_congr (propext ⟨fun hyU ↦ ⟨fun a b ↦ hz a b, hyU⟩, fun h ↦ h.2⟩)
            (fun _ ↦ rfl) (fun _ ↦ rfl)
      · rw [ite_eq_right hz]
        exact (Finset.sum_eq_zero fun y _ ↦ ite_eq_right_iff.mpr fun h ↦ (hz h.1).elim).symm
    have hinner : ∀ y : ∀ v, α v,
        (∑ z : ∀ u : U, α u.val,
          if (∀ u : U, u.val ∈ S → z u = x u.val) ∧ (∀ v ∈ U, y v = ext z v) then r y else 0) =
        if ∀ v ∈ S, y v = x v then r y else 0 := by
      intro y
      let zy : ∀ u : U, α u.val := fun u ↦ y u.val
      rw [Finset.sum_eq_single zy]
      · have hyU : ∀ v ∈ U, y v = ext zy v := fun v hv ↦ by simp [ext, zy, hv]
        have heqS : ((∀ u : U, u.val ∈ S → zy u = x u.val) ∧ ∀ v ∈ U, y v = ext zy v) ↔
            ∀ v ∈ S, y v = x v :=
          ⟨fun h v hv ↦ h.1 ⟨v, hSU hv⟩ hv, fun h ↦ ⟨fun u hu ↦ h u.val hu, hyU⟩⟩
        exact ite_congr (propext heqS) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · intro z _ hne
        refine ite_eq_right_iff.mpr fun h ↦ (hne (funext fun u ↦ ?_)).elim
        simpa [ext, u.property] using (h.2 u.val u.property).symm
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    rw [hswap]
    exact Finset.sum_congr rfl fun y _ ↦ (hinner y).symm
  rw [hrep p, hrep q]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  split_ifs with hz; exacts [heq (ext z), rfl]

private lemma cylinderMarginal_interventionalJointDist_eq_of_disjoint
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) {x₀ : V} (a₀ : α x₀)
    {S : Set V} (hdisj : Disjoint S (D.descendantSet {x₀})) (x : ∀ v, α v) :
    cylinderMarginal (interventionalJointDist D K x₀ a₀) S x =
      cylinderMarginal (bayesianJointDist D K) S x := by
  classical
  let U : Set V := D.ancestralClosure S
  have hU_anc : D.IsAncestral U := D.isAncestral_ancestralClosure S
  have hU_anc' : (D.deleteInEdges {x₀}).IsAncestral U :=
    fun _ _ huv hv ↦ hU_anc (D.deleteInEdges_le {x₀} huv) hv
  have hx₀U : x₀ ∉ U := fun ⟨s, hs, hxs⟩ ↦ hdisj.le_bot ⟨hs, ⟨x₀, rfl, hxs⟩⟩
  refine cylinderMarginal_subset_eq_of_eq_on_superset (D.subset_ancestralClosure S) ?_ x
  intro y
  rw [interventionalJointDist_def,
    cylinderMarginal_bayesianJointDist_of_isAncestral (hD.deleteInEdges {x₀})
      (isCondProbTableFamily_interveneCPT hK x₀ a₀) hU_anc' y,
    cylinderMarginal_bayesianJointDist_of_isAncestral hD hK hU_anc y]
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  have hvne : v.val ≠ x₀ := fun h ↦ hx₀U (h ▸ v.property)
  exact interveneCPT_of_ne D K hvne a₀ _ (y v.val)

/-- Non-descendants of the intervened variable `x₀` have identical marginal distributions in the
interventional and observational joint distributions. -/
theorem nonAncestor_interventional_eq
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) {x₀ y₀ : V} (hy₀ : y₀ ∉ D.descendantSet {x₀})
    (a₀ : α x₀) (x : ∀ v, α v) :
    cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} x =
      cylinderMarginal (bayesianJointDist D K) {y₀} x :=
  cylinderMarginal_interventionalJointDist_eq_of_disjoint hD hK a₀
    (Set.disjoint_singleton_left.mpr hy₀) x

/-- Canonical extension of `(x₀ ↦ a₀, y₀ ↦ b₀, w ∈ Z ↦ z w)` to a full configuration on `V`. -/
noncomputable def backdoorConfig {V : Type*} {α : V → Type*} [∀ v, Nonempty (α v)]
    (x₀ : V) (a₀ : α x₀) (y₀ : V) (b₀ : α y₀) (Z : Set V)
    (z : ∀ w : Z, α w.val) (v : V) : α v := by
  classical
  exact if hx : v = x₀ then hx ▸ a₀
    else if hy : v = y₀ then hy ▸ b₀
    else if hz : v ∈ Z then z ⟨v, hz⟩
    else Classical.arbitrary (α v)

/-- Definitional unfolding of `ProbabilityTheory.backdoorConfig`. -/
lemma backdoorConfig_def {V : Type*} {α : V → Type*} [∀ v, Nonempty (α v)]
    (x₀ : V) (a₀ : α x₀) (y₀ : V) (b₀ : α y₀) (Z : Set V)
    (z : ∀ w : Z, α w.val) :
    backdoorConfig x₀ a₀ y₀ b₀ Z z = fun v ↦ by
      classical
      exact if hx : v = x₀ then hx ▸ a₀
        else if hy : v = y₀ then hy ▸ b₀
        else if hz : v ∈ Z then z ⟨v, hz⟩
        else Classical.arbitrary (α v) := by rfl

/-- `backdoorConfig` evaluates to `a₀` at `x₀`. -/
@[simp] theorem backdoorConfig_self_left {V : Type*} {α : V → Type*} [∀ v, Nonempty (α v)]
    (x₀ : V) (a₀ : α x₀) (y₀ : V) (b₀ : α y₀) (Z : Set V)
    (z : ∀ w : Z, α w.val) :
    backdoorConfig x₀ a₀ y₀ b₀ Z z x₀ = a₀ := by
  classical simp [backdoorConfig]

/-- For `y₀ ≠ x₀`, `backdoorConfig` evaluates to `b₀` at `y₀`. -/
@[simp] theorem backdoorConfig_self_right {V : Type*} {α : V → Type*} [∀ v, Nonempty (α v)]
    (x₀ : V) (a₀ : α x₀) {y₀ : V} (hyx : y₀ ≠ x₀) (b₀ : α y₀) (Z : Set V)
    (z : ∀ w : Z, α w.val) :
    backdoorConfig x₀ a₀ y₀ b₀ Z z y₀ = b₀ := by
  classical simp [backdoorConfig, hyx]

/-- On `w : Z` with `w.1 ≠ x₀` and `w.1 ≠ y₀`, `backdoorConfig` evaluates to `z w`. -/
@[simp] theorem backdoorConfig_mem {V : Type*} {α : V → Type*} [∀ v, Nonempty (α v)]
    (x₀ : V) (a₀ : α x₀) (y₀ : V) (b₀ : α y₀) {Z : Set V}
    (z : ∀ w : Z, α w.val) (w : Z) (hwx : w.val ≠ x₀) (hwy : w.val ≠ y₀) :
    backdoorConfig x₀ a₀ y₀ b₀ Z z w.val = z w := by
  classical simp [backdoorConfig, hwx, hwy, w.property]

private abbrev augFiberType {V : Type*} (α : V → Type u) : Option V → Type u
  | none => ULift Bool
  | some v => α v

@[instance_reducible]
private def instFintypeAugFiberType {V : Type*} {α : V → Type u} [∀ v, Fintype (α v)] :
    ∀ o : Option V, Fintype (augFiberType α o)
  | none => inferInstanceAs (Fintype (ULift Bool))
  | some _ => inferInstanceAs (Fintype (α _))

attribute [local instance] instFintypeAugFiberType

private noncomputable def augCPT {V : Type*} {α : V → Type u} (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) :
    ∀ o : Option V,
      (∀ w : (D.augDigraph x₀).inNeighborSet o, augFiberType α w.val) →
        augFiberType α o → ℝ
  | none, _, _ => 1 / 2
  | some v, pa, a => by
    classical
    exact if hv : v = x₀ then
      if (pa ⟨none, by simp [hv]⟩).down then (if hv ▸ a = a₀ then 1 else 0)
      else K v (fun w ↦ pa ⟨some w.val, by simp [Digraph.mem_inNeighborSet_iff.mp w.property]⟩) a
    else
      K v (fun w ↦ pa ⟨some w.val, by simp [Digraph.mem_inNeighborSet_iff.mp w.property]⟩) a

private lemma isCondProbTableFamily_augCPT {V : Type*} {α : V → Type u} [∀ v, Fintype (α v)]
    {D : Digraph V} {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K) (x₀ : V) (a₀ : α x₀) :
    IsCondProbTableFamily (α := augFiberType α) (D.augDigraph x₀) (augCPT D K x₀ a₀) := by
  classical
  intro o pa
  cases o with
  | none =>
    rw [isProbDist_iff]
    refine ⟨fun _ ↦ by dsimp only [augCPT]; norm_num, ?_⟩
    change ∑ _ : ULift Bool, (1 / 2 : ℝ) = 1
    rw [Equiv.ulift.sum_comp (fun _ : Bool ↦ (1 / 2 : ℝ)), Fintype.sum_bool]
    norm_num
  | some v =>
    by_cases hv : v = x₀
    · subst hv
      by_cases hb : (pa ⟨none, by simp⟩).down
      · rw [isProbDist_iff]
        refine ⟨fun a ↦ ?_, ?_⟩
        · dsimp only [augCPT]; simp [hb]; split_ifs <;> norm_num
        · rw [Finset.sum_eq_single a₀]
          · simp [augCPT, hb]
          · intro a _ ha; simp [augCPT, hb, ha]
          · intro hmem; exact (hmem (Finset.mem_univ _)).elim
      · have hrow : (augCPT D K v a₀ (some v) pa : α v → ℝ) =
            K v (fun w ↦ pa ⟨some w.val, by simp [Digraph.mem_inNeighborSet_iff.mp w.property]⟩) :=
          funext fun a ↦ by simp [augCPT, hb]
        dsimp only [augFiberType]
        rw [hrow]
        exact hK v _
    · have hrow : (augCPT D K x₀ a₀ (some v) pa : α v → ℝ) =
          K v (fun w ↦ pa ⟨some w.val, by simp [Digraph.mem_inNeighborSet_iff.mp w.property]⟩) :=
        funext fun a ↦ by simp [augCPT, hv]
      dsimp only [augFiberType]
      rw [hrow]
      exact hK v _

private noncomputable def optionConfigEquiv {V : Type*} {α : V → Type u} :
    (∀ o : Option V, augFiberType α o) ≃ Bool × (∀ v : V, α v) where
  toFun y := ((y none).down, fun v ↦ y (some v))
  invFun p o := match o with | none => ULift.up p.1 | some v => p.2 v
  left_inv y := funext fun o ↦ by cases o <;> rfl
  right_inv p := by ext <;> rfl

private lemma bayesianJointDist_augCPT_apply {V : Type*} [Fintype V] {α : V → Type u}
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) (b : Bool) (x : ∀ v, α v) :
    bayesianJointDist (α := augFiberType α)
        (D.augDigraph x₀) (augCPT D K x₀ a₀) (optionConfigEquiv.symm (b, x)) =
      (1 / 2) * (if b then interventionalJointDist D K x₀ a₀ x else bayesianJointDist D K x) := by
  classical
  rw [bayesianJointDist_apply, Fintype.prod_option]
  have hnone : augCPT D K x₀ a₀ none
      (fun w ↦ optionConfigEquiv.symm (b, x) w.val)
      (optionConfigEquiv.symm (b, x) none) = 1 / 2 := rfl
  rw [hnone]
  congr 1
  cases b
  · rw [ite_eq_right Bool.false_ne_true, bayesianJointDist_apply]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v = x₀
    · subst hv; simp [augCPT, optionConfigEquiv]
    · simp [augCPT, hv, optionConfigEquiv]
  · rw [ite_eq_left rfl, interventionalJointDist_apply, bayesianJointDist_apply]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    by_cases hv : v = x₀
    · subst hv
      by_cases ha : x v = a₀
      · subst ha; simp [augCPT, optionConfigEquiv]
      · simp [augCPT, ha, optionConfigEquiv]
    · simp [augCPT, hv, optionConfigEquiv]

private lemma cylinderMarginal_aug_insert_none {V : Type*} [Fintype V] {α : V → Type u}
    [∀ v, Fintype (α v)] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) (S : Set V) (b : Bool) (x : ∀ v, α v) :
    cylinderMarginal (α := augFiberType α)
        (bayesianJointDist (α := augFiberType α) (D.augDigraph x₀) (augCPT D K x₀ a₀))
        (insert none (some '' S)) (optionConfigEquiv.symm (b, x)) =
      (1 / 2) * (if b then cylinderMarginal (interventionalJointDist D K x₀ a₀) S x
          else cylinderMarginal (bayesianJointDist D K) S x) := by
  classical
  let q := bayesianJointDist (α := augFiberType α) (D.augDigraph x₀) (augCPT D K x₀ a₀)
  rw [cylinderMarginal_eq_sum]
  have hsum_eq : (∑ y : ∀ o : Option V, augFiberType α o,
        if ∀ o ∈ insert none (some '' S), y o = optionConfigEquiv.symm (b, x) o then q y else 0) =
      ∑ p : Bool × (∀ v, α v),
        if ∀ o ∈ insert none (some '' S),
            optionConfigEquiv.symm p o = optionConfigEquiv.symm (b, x) o
          then q (optionConfigEquiv.symm p) else 0 :=
    (congrArg (fun i : Fintype (∀ o : Option V, augFiberType α o) ↦
        @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ Pi.instFintype)).trans (optionConfigEquiv.symm.sum_comp _).symm
  rw [hsum_eq, Fintype.sum_prod_type, Finset.sum_eq_single b]
  · simp only [bayesianJointDist_augCPT_apply, q]
    have hcond : ∀ z : ∀ v, α v,
        (∀ o ∈ insert (none : Option V) (some '' S),
          optionConfigEquiv.symm (b, z) o = optionConfigEquiv.symm (b, x) o) ↔
        (∀ v ∈ S, z v = x v) := fun z ↦ by simp [optionConfigEquiv]
    have hres : (∑ z : ∀ v, α v,
          if ∀ v ∈ S, z v = x v then (1 / 2) *
              (if b then interventionalJointDist D K x₀ a₀ z else bayesianJointDist D K z)
          else 0) =
        (1 / 2) * (if b then cylinderMarginal (interventionalJointDist D K x₀ a₀) S x
          else cylinderMarginal (bayesianJointDist D K) S x) := by
      cases b <;> simp [cylinderMarginal_eq_sum, Finset.mul_sum]
    rw [← hres]
    exact Finset.sum_congr rfl fun z _ ↦ ite_congr (propext (hcond z)) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · intro b' _ hb'
    refine Finset.sum_eq_zero fun z _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    exact (hb' (by simpa [optionConfigEquiv] using h none (Set.mem_insert _ _))).elim
  · intro hmem; exact (hmem (Finset.mem_univ _)).elim

private lemma cylinderMarginal_aug_some {V : Type*} [Fintype V] {α : V → Type u}
    [∀ v, Fintype (α v)] (D : Digraph V)
    (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) (S : Set V) (b : Bool) (x : ∀ v, α v) :
    cylinderMarginal (α := augFiberType α)
        (bayesianJointDist (α := augFiberType α) (D.augDigraph x₀) (augCPT D K x₀ a₀))
        (some '' S) (optionConfigEquiv.symm (b, x)) =
      (1 / 2) * (cylinderMarginal (bayesianJointDist D K) S x +
        cylinderMarginal (interventionalJointDist D K x₀ a₀) S x) := by
  classical
  let q := bayesianJointDist (α := augFiberType α) (D.augDigraph x₀) (augCPT D K x₀ a₀)
  rw [cylinderMarginal_eq_sum]
  have hsum_eq : (∑ y : ∀ o : Option V, augFiberType α o,
        if ∀ o ∈ some '' S, y o = optionConfigEquiv.symm (b, x) o then q y else 0) =
      ∑ p : Bool × (∀ v, α v),
        if ∀ o ∈ some '' S, optionConfigEquiv.symm p o = optionConfigEquiv.symm (b, x) o
          then q (optionConfigEquiv.symm p) else 0 :=
    (congrArg (fun i : Fintype (∀ o : Option V, augFiberType α o) ↦
        @Finset.sum _ ℝ _ (@Finset.univ _ i) _)
      (Subsingleton.elim _ Pi.instFintype)).trans (optionConfigEquiv.symm.sum_comp _).symm
  rw [hsum_eq, Fintype.sum_prod_type, Fintype.sum_bool]
  have hterm : ∀ b' : Bool, (∑ z : ∀ v, α v,
        if ∀ o ∈ some '' S, optionConfigEquiv.symm (b', z) o = optionConfigEquiv.symm (b, x) o
          then q (optionConfigEquiv.symm (b', z)) else 0) =
      (1 / 2) * (if b' then cylinderMarginal (interventionalJointDist D K x₀ a₀) S x
        else cylinderMarginal (bayesianJointDist D K) S x) := fun b' ↦ by
    simp only [bayesianJointDist_augCPT_apply, q]
    have hcond : ∀ z : ∀ v, α v,
        (∀ o ∈ (some '' S : Set (Option V)),
          optionConfigEquiv.symm (b', z) o = optionConfigEquiv.symm (b, x) o) ↔
        (∀ v ∈ S, z v = x v) := fun z ↦ by simp [optionConfigEquiv]
    simp_rw [hcond]
    cases b' <;> simp [cylinderMarginal_eq_sum, Finset.mul_sum]
  rw [hterm true, hterm false]
  simp; ring

private lemma cylinderMarginal_interventional_insert_self
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    (D : Digraph V) (K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ)
    (x₀ : V) (a₀ : α x₀) (S : Set V) {x : ∀ v, α v} (hx : x x₀ = a₀) :
    cylinderMarginal (interventionalJointDist D K x₀ a₀) (insert x₀ S) x =
      cylinderMarginal (interventionalJointDist D K x₀ a₀) S x := by
  classical
  rw [cylinderMarginal_eq_sum, cylinderMarginal_eq_sum]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hyx : y x₀ = a₀
  · have heq : (∀ v ∈ insert x₀ S, y v = x v) ↔ (∀ v ∈ S, y v = x v) :=
      ⟨fun h v hv ↦ h v (Set.mem_insert_of_mem _ hv), fun h v hv ↦ by
        rcases Set.mem_insert_iff.mp hv with rfl | hvS
        exacts [hyx.trans hx.symm, h v hvS]⟩
    exact ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)
  · have hzero : interventionalJointDist D K x₀ a₀ y = 0 := by
      rw [interventionalJointDist_apply, bayesianJointDist_apply]
      exact Finset.prod_eq_zero (Finset.mem_univ x₀) (interveneCPT_self_of_ne D K x₀ hyx _)
    rw [hzero]; split_ifs <;> rfl

private lemma cylinderMarginal_pos_of_forall_pos
    {V : Type*} [Fintype V] {α : V → Type*} [∀ v, Fintype (α v)]
    {p : (∀ v, α v) → ℝ} (hpos : ∀ x, 0 < p x) (S : Set V) (x : ∀ v, α v) :
    0 < cylinderMarginal p S x := by
  classical
  rw [cylinderMarginal_eq_sum]
  refine Finset.sum_pos' (fun y _ ↦ ?_) ⟨x, Finset.mem_univ _, ?_⟩
  · split_ifs; exacts [(hpos y).le, le_rfl]
  · simp [hpos x]

private lemma backdoor_adjustment_of_extend
    {V : Type*} [Fintype V] {α : V → Type u} [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K)
    (hpos : ∀ x, 0 < bayesianJointDist D K x)
    {x₀ y₀ : V} {Z : Set V} [DecidableEq Z] [Fintype Z]
    (hbd : D.IsBackDoorSet {x₀} {y₀} Z)
    (a₀ : α x₀) (b₀ : α y₀) {y_cfg : ∀ v, α v} (hy_cfg : y_cfg y₀ = b₀)
    {cfg : (∀ w : Z, α w.val) → ∀ v, α v}
    (hcfg_x : ∀ z, cfg z x₀ = a₀) (hcfg_y : ∀ z, cfg z y₀ = b₀)
    (hcfg_Z : ∀ z (w : Z), cfg z w.val = z w) :
    cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} y_cfg =
      ∑ z : (∀ w : Z, α w.val),
        (cylinderMarginal (bayesianJointDist D K) (insert y₀ (insert x₀ Z)) (cfg z) /
          cylinderMarginal (bayesianJointDist D K) (insert x₀ Z) (cfg z)) *
          cylinderMarginal (bayesianJointDist D K) Z (cfg z) := by
  classical
  let _ : ∀ o, Nonempty (augFiberType α o) := fun
    | none => ⟨ULift.up true⟩
    | some _ => inferInstance
  let q := bayesianJointDist (α := augFiberType α) (D.augDigraph x₀) (augCPT D K x₀ a₀)
  have hq_cpt := isCondProbTableFamily_augCPT hK x₀ a₀
  have hq_prob : IsProbDist q :=
    isProbDist_bayesianJointDist (Digraph.augDigraph_isAcyclic hD x₀) hq_cpt
  have hq_gm : IsDirectedGlobalMarkov (D.augDigraph x₀) (configCondIndep hq_prob) :=
    HasBayesianFactorization.isDirectedGlobalMarkov hq_prob
      (Digraph.augDigraph_isAcyclic hD x₀) ⟨augCPT D K x₀ a₀, hq_cpt, rfl⟩
  have hdsep := (Digraph.augDigraph_isAcyclic hD x₀).isDSeparated_iff_dSeparated
    {none} {some y₀} (insert (some x₀) (some '' Z)) |>.mp
    (Digraph.augDigraph_isDSeparated_none_of_isBackDoorSet hbd).1
  have hci : configCondIndep hq_prob {none} {some y₀} (insert (some x₀) (some '' Z)) :=
    (isDirectedGlobalMarkov_configCondIndep_iff_forall_dSeparated hq_prob
      (D.augDigraph x₀)).mp hq_gm hdsep
  have hmarg := (configCondIndep_iff_cylinderMarginal_of_disjoint hq_prob
    (by simp : Disjoint ({none} : Set (Option V)) {some y₀})).mp hci
  have hterm : ∀ z : ∀ w : Z, α w.val,
      cylinderMarginal (interventionalJointDist D K x₀ a₀) (insert y₀ Z) (cfg z) =
        (cylinderMarginal (bayesianJointDist D K) (insert y₀ (insert x₀ Z)) (cfg z) /
          cylinderMarginal (bayesianJointDist D K) (insert x₀ Z) (cfg z)) *
          cylinderMarginal (bayesianJointDist D K) Z (cfg z) := by
    intro z
    have hm := hmarg (optionConfigEquiv.symm (true, cfg z))
    have h1 : ({none} : Set (Option V)) ∪ {some y₀} ∪ insert (some x₀) (some '' Z) =
        insert none (some '' insert y₀ (insert x₀ Z)) := by
      ext o; rcases o with _ | v <;> simp; tauto
    have h2 : insert (some x₀) (some '' Z) = some '' insert x₀ Z := by
      ext o; rcases o with _ | v <;> simp
    have h3 : ({none} : Set (Option V)) ∪ insert (some x₀) (some '' Z) =
        insert none (some '' insert x₀ Z) := by
      ext o; rcases o with _ | v <;> simp
    have h4 : ({some y₀} : Set (Option V)) ∪ insert (some x₀) (some '' Z) =
        some '' insert y₀ (insert x₀ Z) := by
      ext o; rcases o with _ | v <;> simp; tauto
    rw [h1, h3, h4, h2] at hm
    rw [cylinderMarginal_aug_insert_none, cylinderMarginal_aug_some,
      cylinderMarginal_aug_insert_none, cylinderMarginal_aug_some] at hm
    simp only [↓reduceIte] at hm
    have h1_int : cylinderMarginal (interventionalJointDist D K x₀ a₀)
        (insert y₀ (insert x₀ Z)) (cfg z) =
        cylinderMarginal (interventionalJointDist D K x₀ a₀) (insert y₀ Z) (cfg z) := by
      rw [Set.insert_comm]
      exact cylinderMarginal_interventional_insert_self D K x₀ a₀ (insert y₀ Z) (hcfg_x z)
    rw [h1_int, cylinderMarginal_interventional_insert_self D K x₀ a₀ Z (hcfg_x z)] at hm
    rw [cylinderMarginal_interventionalJointDist_eq_of_disjoint hD hK a₀ hbd.1 (cfg z)] at hm
    have hB_pos : 0 < cylinderMarginal (bayesianJointDist D K) (insert x₀ Z) (cfg z) :=
      cylinderMarginal_pos_of_forall_pos hpos (insert x₀ Z) (cfg z)
    rw [div_mul_eq_mul_div, eq_div_iff hB_pos.ne']
    linarith
  have hsum_z : (∑ z : ∀ w : Z, α w.val,
        cylinderMarginal (interventionalJointDist D K x₀ a₀) (insert y₀ Z) (cfg z)) =
      cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} y_cfg := by
    let p_do := interventionalJointDist D K x₀ a₀
    change (∑ z : ∀ w : Z, α w.val, cylinderMarginal p_do (insert y₀ Z) (cfg z)) =
      cylinderMarginal p_do {y₀} y_cfg
    simp_rw [cylinderMarginal_eq_sum]
    have hinst : (∑ z : ∀ w : Z, α w.val,
          ∑ y : ∀ v, α v, if ∀ v ∈ insert y₀ Z, y v = cfg z v then p_do y else 0) =
        ∑ y : ∀ v, α v, ∑ z : ∀ w : Z, α w.val,
          if ∀ v ∈ insert y₀ Z, y v = cfg z v then p_do y else 0 := Finset.sum_comm
    rw [hinst]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    by_cases hy : y y₀ = b₀
    · rw [Finset.sum_eq_single (fun w : Z ↦ y w.val)]
      · have heq : (∀ v ∈ insert y₀ Z, y v = cfg (fun w : Z ↦ y w.val) v) ↔
            (∀ v ∈ ({y₀} : Set V), y v = y_cfg v) := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp,
            hcfg_y, hy, true_and]
          refine ⟨fun _ _ hv ↦ by subst hv; exact hy.trans hy_cfg.symm, fun _ v hv ↦ ?_⟩
          exact (hcfg_Z (fun w : Z ↦ y w.val) ⟨v, hv⟩).symm
        exact ite_congr (propext heq) (fun _ ↦ rfl) (fun _ ↦ rfl)
      · intro z _ hne_z
        refine ite_eq_right_iff.mpr fun h ↦ (hne_z (funext fun w ↦ ?_)).elim
        have hw := h w.val (Set.mem_insert_of_mem _ w.property)
        rw [hcfg_Z z w] at hw
        exact hw.symm
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
    · have hzero_y : (if ∀ v ∈ ({y₀} : Set V), y v = y_cfg v then p_do y else 0) = 0 :=
        ite_eq_right_iff.mpr fun h ↦ (hy (by simpa [hy_cfg] using h y₀ rfl)).elim
      rw [hzero_y]
      refine Finset.sum_eq_zero fun z _ ↦ ite_eq_right_iff.mpr fun h ↦ (hy ?_).elim
      have := h y₀ (Set.mem_insert _ _)
      rwa [hcfg_y z] at this
  calc
    cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} y_cfg
      = ∑ z : ∀ w : Z, α w.val,
          cylinderMarginal (interventionalJointDist D K x₀ a₀) (insert y₀ Z) (cfg z) :=
        hsum_z.symm
    _ = ∑ z : ∀ w : Z, α w.val,
          (cylinderMarginal (bayesianJointDist D K) (insert y₀ (insert x₀ Z)) (cfg z) /
            cylinderMarginal (bayesianJointDist D K) (insert x₀ Z) (cfg z)) *
            cylinderMarginal (bayesianJointDist D K) Z (cfg z) :=
        Finset.sum_congr rfl fun z _ ↦ hterm z

/-- **Pearl's Back-Door Adjustment Theorem** (Pearl 1995, Theorem 1): when `Z` satisfies the
back-door criterion relative to `(x₀, y₀)` in a finite acyclic Bayesian network with strictly
positive joint distribution, and `x₀ ≠ y₀`, `y₀ ∉ Z`, the interventional marginal at `y₀` under
`do(x₀ := a₀)` is identified from the observational distribution by stratifying on `Z`. -/
theorem backdoor_adjustment
    {V : Type*} [Fintype V] {α : V → Type u} [∀ v, Fintype (α v)] [∀ v, Nonempty (α v)]
    {D : Digraph V} (hD : D.IsAcyclic)
    {K : ∀ v : V, (∀ w : D.inNeighborSet v, α w.val) → α v → ℝ}
    (hK : IsCondProbTableFamily D K)
    (hpos : ∀ x, 0 < bayesianJointDist D K x)
    {x₀ y₀ : V} (hne : x₀ ≠ y₀) {Z : Set V} [DecidableEq Z] [Fintype Z]
    (hbd : D.IsBackDoorSet {x₀} {y₀} Z) (hyZ : y₀ ∉ Z)
    (a₀ : α x₀) (b₀ : α y₀) {y_cfg : ∀ v, α v} (hy_cfg : y_cfg y₀ = b₀) :
    cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} y_cfg =
      ∑ z : (∀ w : Z, α w.val),
        (cylinderMarginal (bayesianJointDist D K) (insert y₀ (insert x₀ Z))
            (backdoorConfig x₀ a₀ y₀ b₀ Z z) /
          cylinderMarginal (bayesianJointDist D K) (insert x₀ Z)
            (backdoorConfig x₀ a₀ y₀ b₀ Z z)) *
          cylinderMarginal (bayesianJointDist D K) Z (backdoorConfig x₀ a₀ y₀ b₀ Z z) := by
  have hxZ : x₀ ∉ Z := fun hx ↦ hbd.1.le_bot ⟨hx, ⟨x₀, rfl, .refl⟩⟩
  exact backdoor_adjustment_of_extend hD hK hpos hbd a₀ b₀ hy_cfg
    (fun z ↦ backdoorConfig_self_left x₀ a₀ y₀ b₀ Z z)
    (fun z ↦ backdoorConfig_self_right x₀ a₀ hne.symm b₀ Z z)
    (fun z w ↦ backdoorConfig_mem x₀ a₀ y₀ b₀ z w
      (fun h ↦ hxZ (h ▸ w.property)) (fun h ↦ hyZ (h ▸ w.property)))

end BackdoorFormula

section Witnesses

private def confoundedForkDigraph : Digraph (Fin 3) where
  Adj u v := (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

private lemma isAcyclic_confoundedForkDigraph : confoundedForkDigraph.IsAcyclic := by
  let f : Fin 3 → ℕ := fun | 1 => 0 | 0 => 1 | 2 => 2
  have hstep : ∀ {a b : Fin 3}, confoundedForkDigraph.Adj a b → f a < f b := by
    rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have hlt : ∀ {u v : Fin 3}, TransGen confoundedForkDigraph.Adj u v → f u < f v := by
    intro u v ht
    induction ht with
    | single h => exact hstep h
    | tail _ h ih => exact ih.trans (hstep h)
  exact fun v hv ↦ Nat.lt_irrefl (f v) (hlt hv)

private lemma isBackDoorSet_confoundedForkDigraph :
    confoundedForkDigraph.IsBackDoorSet {0} {2} {1} := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro z hz ⟨x, hx, hxz⟩
    rw [Set.mem_singleton_iff] at hz hx; subst hz hx
    let f : Fin 3 → ℕ := fun | 1 => 0 | 0 => 1 | 2 => 2
    have hstep : ∀ {a b : Fin 3}, confoundedForkDigraph.Adj a b → f a < f b := by
      rintro a b (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    have hle : ∀ {a b : Fin 3}, ReflTransGen confoundedForkDigraph.Adj a b → f a ≤ f b := by
      intro a b hab
      induction hab with
      | refl => exact le_rfl
      | tail _ h ih => exact ih.trans (hstep h).le
    exact absurd (hle hxz) (by decide)
  · rintro ⟨x, hx, y, hy, w, hw⟩
    rw [Set.mem_singleton_iff] at hx hy; subst hx hy
    cases w with
    | consFwd h₁ _ => exact h₁.1 rfl
    | consBwd h₁ _ =>
      rcases h₁.2 with ⟨rfl, _⟩ | ⟨_, h20⟩ | ⟨_, h20⟩
      exacts [hw.2.start_notMem rfl, absurd h20 (by decide), absurd h20 (by decide)]

private lemma not_isBackDoorSet_confoundedForkDigraph_empty :
    ¬ confoundedForkDigraph.IsBackDoorSet {0} {2} ∅ := by
  intro hbd
  have h10 : (confoundedForkDigraph.deleteOutEdges {0}).Adj 1 0 := ⟨by decide, .inl ⟨rfl, rfl⟩⟩
  have h12 : (confoundedForkDigraph.deleteOutEdges {0}).Adj 1 2 :=
    ⟨by decide, .inr (.inl ⟨rfl, rfl⟩)⟩
  exact hbd.2 ⟨0, rfl, 2, rfl, .consBwd h10 (.consFwd h12 .nil), ⟨by simp, by simp, by simp⟩⟩

private noncomputable def confoundedForkCPT :
    ∀ v : Fin 3, (confoundedForkDigraph.inNeighborSet v → Bool) → Bool → ℝ
  | 1, _, _ => 1 / 2
  | 0, u, a =>
    let z := u ⟨1, by simp [confoundedForkDigraph]⟩
    if z then (if a then 3 / 4 else 1 / 4) else (if a then 1 / 4 else 3 / 4)
  | 2, u, a =>
    let z := u ⟨1, by simp [confoundedForkDigraph]⟩
    let x := u ⟨0, by simp [confoundedForkDigraph]⟩
    if z then
      (if x then (if a then 7 / 8 else 1 / 8) else (if a then 3 / 4 else 1 / 4))
    else
      (if x then (if a then 1 / 2 else 1 / 2) else (if a then 1 / 4 else 3 / 4))

private lemma isCondProbTableFamily_confoundedForkCPT :
    IsCondProbTableFamily (α := fun _ ↦ Bool) confoundedForkDigraph confoundedForkCPT := by
  intro v u
  rw [isProbDist_iff]
  fin_cases v
  · refine ⟨fun a ↦ ?_, ?_⟩
    · dsimp only [confoundedForkCPT]; split_ifs <;> norm_num
    · rw [Fintype.sum_bool]; dsimp only [confoundedForkCPT]
      cases u ⟨1, by simp [confoundedForkDigraph]⟩ <;> simp <;> norm_num
  · refine ⟨fun _ ↦ by dsimp only [confoundedForkCPT]; norm_num, ?_⟩
    rw [Fintype.sum_bool]; dsimp only [confoundedForkCPT]; norm_num
  · refine ⟨fun a ↦ ?_, ?_⟩
    · dsimp only [confoundedForkCPT]; split_ifs <;> norm_num
    · rw [Fintype.sum_bool]; dsimp only [confoundedForkCPT]
      cases u ⟨1, by simp [confoundedForkDigraph]⟩ <;>
        cases u ⟨0, by simp [confoundedForkDigraph]⟩ <;> simp <;> norm_num

private lemma bayesianJointDist_confoundedForkCPT_pos (x : Fin 3 → Bool) :
    0 < bayesianJointDist (α := fun _ ↦ Bool) confoundedForkDigraph confoundedForkCPT x := by
  rw [bayesianJointDist_apply, Fin.prod_univ_three]
  cases h0 : x 0 <;> cases h1 : x 1 <;> cases h2 : x 2 <;>
    simp [confoundedForkCPT, h0, h1]

/-- Non-vacuous witness on `Fin 3` establishing `backdoor_adjustment` on the confounded DAG
`1 → 0`, `1 → 2`, `0 → 2` with strictly positive joint distribution and back-door set `{1}`. -/
theorem exists_fin_three_backdoor_adjustment_witness :
    ∃ (D : Digraph (Fin 3))
      (K : ∀ v : Fin 3, (D.inNeighborSet v → Bool) → Bool → ℝ)
      (x₀ y₀ : Fin 3) (Z : Finset (Fin 3)) (a₀ b₀ : Bool),
      D ≠ ⊥ ∧ D.IsAcyclic ∧ IsCondProbTableFamily (α := fun _ ↦ Bool) D K ∧
        (∀ x, 0 < bayesianJointDist (α := fun _ ↦ Bool) D K x) ∧ x₀ ≠ y₀ ∧
        D.IsBackDoorSet {x₀} {y₀} (Z : Set (Fin 3)) ∧ y₀ ∉ (Z : Set (Fin 3)) ∧
        cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} (fun _ ↦ b₀) =
          ∑ z : (↥(Z : Set (Fin 3)) → Bool),
            (cylinderMarginal (bayesianJointDist (α := fun _ ↦ Bool) D K)
                (insert y₀ (insert x₀ (Z : Set (Fin 3))))
                (backdoorConfig (α := fun _ ↦ Bool) x₀ a₀ y₀ b₀ (Z : Set (Fin 3)) z) /
              cylinderMarginal (bayesianJointDist (α := fun _ ↦ Bool) D K)
                (insert x₀ (Z : Set (Fin 3)))
                (backdoorConfig (α := fun _ ↦ Bool) x₀ a₀ y₀ b₀ (Z : Set (Fin 3)) z)) *
              cylinderMarginal (bayesianJointDist (α := fun _ ↦ Bool) D K) (Z : Set (Fin 3))
                (backdoorConfig (α := fun _ ↦ Bool) x₀ a₀ y₀ b₀ (Z : Set (Fin 3)) z) := by
  refine ⟨confoundedForkDigraph, confoundedForkCPT, 0, 2, {1}, true, true,
    ?_, isAcyclic_confoundedForkDigraph, isCondProbTableFamily_confoundedForkCPT,
    bayesianJointDist_confoundedForkCPT_pos, by decide,
    by simpa using isBackDoorSet_confoundedForkDigraph, by decide, ?_⟩
  · intro h
    have hadj : confoundedForkDigraph.Adj 1 0 := .inl ⟨rfl, rfl⟩
    rw [h] at hadj; exact hadj
  · exact backdoor_adjustment (α := fun _ ↦ Bool) isAcyclic_confoundedForkDigraph
      isCondProbTableFamily_confoundedForkCPT bayesianJointDist_confoundedForkCPT_pos
      (by decide : (0 : Fin 3) ≠ 2)
      (by simpa using isBackDoorSet_confoundedForkDigraph)
      (by decide : (2 : Fin 3) ∉ (({1} : Finset (Fin 3)) : Set (Fin 3)))
      true true rfl

/-- Sharpness counterexample on `Fin 3`: omitting the confounder `Z = {1}` (conditioning on `∅`,
which fails `IsBackDoorSet`) yields a strictly biased adjustment sum `25 / 32 ≠ 11 / 16`. -/
theorem exists_fin_three_not_backdoor_adjustment_counterexample :
    ∃ (D : Digraph (Fin 3))
      (K : ∀ v : Fin 3, (D.inNeighborSet v → Bool) → Bool → ℝ)
      (x₀ y₀ : Fin 3) (a₀ b₀ : Bool),
      D.IsAcyclic ∧ IsCondProbTableFamily (α := fun _ ↦ Bool) D K ∧
        (∀ x, 0 < bayesianJointDist (α := fun _ ↦ Bool) D K x) ∧ x₀ ≠ y₀ ∧
        ¬ D.IsBackDoorSet {x₀} {y₀} ∅ ∧
        cylinderMarginal (interventionalJointDist D K x₀ a₀) {y₀} (fun _ ↦ b₀) ≠
          ∑ z : ((∅ : Set (Fin 3)) → Bool),
            (cylinderMarginal (bayesianJointDist (α := fun _ ↦ Bool) D K)
                (insert y₀ (insert x₀ ∅))
                (backdoorConfig (α := fun _ ↦ Bool) x₀ a₀ y₀ b₀ ∅ z) /
              cylinderMarginal (bayesianJointDist (α := fun _ ↦ Bool) D K) (insert x₀ ∅)
                (backdoorConfig (α := fun _ ↦ Bool) x₀ a₀ y₀ b₀ ∅ z)) *
              cylinderMarginal (bayesianJointDist (α := fun _ ↦ Bool) D K) ∅
                (backdoorConfig (α := fun _ ↦ Bool) x₀ a₀ y₀ b₀ ∅ z) := by
  refine ⟨confoundedForkDigraph, confoundedForkCPT, 0, 2, true, true,
    isAcyclic_confoundedForkDigraph, isCondProbTableFamily_confoundedForkCPT,
    bayesianJointDist_confoundedForkCPT_pos, by decide,
    not_isBackDoorSet_confoundedForkDigraph_empty, ?_⟩
  have hL : cylinderMarginal (interventionalJointDist (α := fun _ ↦ Bool)
      confoundedForkDigraph confoundedForkCPT 0 true) {2} (fun _ ↦ true) = 11 / 16 := by
    classical
    simp only [cylinderMarginal_fin_three_set, interventionalJointDist_apply,
      bayesianJointDist_apply, Fin.prod_univ_three, finThreeBoolEquiv_apply,
      Set.mem_singleton_iff, Fintype.sum_bool]
    have h0t : ∀ u, interveneCPT (α := fun _ ↦ Bool)
        confoundedForkDigraph confoundedForkCPT 0 true 0 u true = 1 :=
      fun u ↦ interveneCPT_self_apply (α := fun _ ↦ Bool) _ _ _ _ u
    have h0f : ∀ u, interveneCPT (α := fun _ ↦ Bool)
        confoundedForkDigraph confoundedForkCPT 0 true 0 u false = 0 :=
      fun u ↦ interveneCPT_self_of_ne (α := fun _ ↦ Bool) _ _ _ Bool.false_ne_true u
    have h1 : ∀ u a, interveneCPT (α := fun _ ↦ Bool)
        confoundedForkDigraph confoundedForkCPT 0 true 1 u a = 1 / 2 :=
      fun u a ↦ by rw [interveneCPT_of_ne (α := fun _ ↦ Bool) _ _ (by decide)]; rfl
    have h2 : ∀ u a, interveneCPT (α := fun _ ↦ Bool)
        confoundedForkDigraph confoundedForkCPT 0 true 2 u a =
        confoundedForkCPT 2 (fun w ↦ u ⟨w.val, Digraph.mem_inNeighborSet_iff.mpr
          ⟨by decide, Digraph.mem_inNeighborSet_iff.mp w.property⟩⟩) a :=
      fun u a ↦ interveneCPT_of_ne (α := fun _ ↦ Bool) _ _ (by decide) true u a
    simp only [h0t, h0f, h1, h2, confoundedForkCPT]
    norm_num
  have huniq : Unique ((∅ : Set (Fin 3)) → Bool) :=
    ⟨⟨fun w ↦ absurd w.property (Set.notMem_empty _)⟩,
      fun _ ↦ funext fun w ↦ absurd w.property (Set.notMem_empty _)⟩
  have hR : (∑ z : ((∅ : Set (Fin 3)) → Bool),
        (cylinderMarginal (bayesianJointDist (α := fun _ ↦ Bool)
            confoundedForkDigraph confoundedForkCPT)
            (insert 2 (insert 0 ∅)) (backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true ∅ z) /
          cylinderMarginal (bayesianJointDist (α := fun _ ↦ Bool)
            confoundedForkDigraph confoundedForkCPT)
            (insert 0 ∅) (backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true ∅ z)) *
          cylinderMarginal (bayesianJointDist (α := fun _ ↦ Bool)
            confoundedForkDigraph confoundedForkCPT) ∅
            (backdoorConfig (α := fun _ ↦ Bool) 0 true 2 true ∅ z)) = 25 / 32 := by
    classical
    rw [Fintype.sum_unique]
    simp only [cylinderMarginal_fin_three_set, bayesianJointDist_apply, Fin.prod_univ_three,
      finThreeBoolEquiv_apply, Set.mem_insert_iff, Set.mem_empty_iff_false, or_false,
      Fintype.sum_bool, backdoorConfig_self_left, confoundedForkCPT]
    norm_num
  rw [hL, hR]
  norm_num

end Witnesses
end ProbabilityTheory

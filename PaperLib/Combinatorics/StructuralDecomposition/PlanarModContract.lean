module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarChopping
public import PaperLib.Combinatorics.StructuralDecomposition.PlanarArcContract

/-!
# Contraction Circuit Preservation and Modified Contraction Path Lifting

This module connects the geometric disk-collapse and arc-collapse constructions in
`CyPlanarContract` and `PlanarArcContract` to `OuterBlockDecomp`, proving circuit preservation and
path lifting for both contracted graphs used in the Chen--Yu induction:

* `contractGraph_circuit`, `card_contractGraph_lt`, `contractGraph_lift_path`: Case 1 disk
  collapse of `s.B` to `none`.
* `modContractGraph_circuit`, `card_modVertex_lt`: Case 2 modified arc collapse of `s.B \ {s.aT}`
  to `.star` with pinned vertex `.atPt` and degree-$2$ outer vertex `.zL`.
* `modContractGraph_lift_via_zL`, `modContractGraph_lift_via_atPt` (containing the no-reentry
  argument via `s.hNoExt` and `exists_mem_support_of_alternating`),
  `modContractGraph_lift_avoiding_atPt_zL`, and `modContractGraph_embed_to_atPt`.
-/

@[expose] public section

namespace ChenYuPlanar

open Complex Function Metric Real Set SimpleGraph TauCeti
open PaperLib.Combinatorics.StructuralDecomposition (OuterBlockDecomp)
open scoped unitInterval

section ModContractHelpers

private lemma list_getElem_eq {α : Type*} {L : List α} {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (h : i = j) : L[i]'hi = L[j]'hj := by
  subst h; rfl

variable {V : Type*}

/-- Equivalence exhibiting `ModVertex V B` as `{w // w ∉ B} ⊕ Fin 3`. -/
def modVertexEquiv (V : Type*) (B : Set V) :
    ModVertex V B ≃ Sum {w : V // w ∉ B} (Fin 3) where
  toFun
    | .out x => Sum.inl x
    | .atPt => Sum.inr 0
    | .star => Sum.inr 1
    | .zL => Sum.inr 2
  invFun
    | Sum.inl x => .out x
    | Sum.inr ⟨0, _⟩ => .atPt
    | Sum.inr ⟨1, _⟩ => .star
    | Sum.inr ⟨2, _⟩ => .zL
  left_inv := fun x ↦ by cases x <;> rfl
  right_inv := fun x ↦ by
    rcases x with x | k
    · rfl
    · fin_cases k <;> rfl

instance [Finite V] {B : Set V} : Finite (ModVertex V B) :=
  Finite.of_equiv _ (modVertexEquiv V B).symm

private lemma not_isCutVertex_of_star_reach {α : Type*} {H : SimpleGraph α} {v a : α}
    (_hav : a ≠ v) (h : ∀ u : α, u ≠ v → ∃ p : H.Walk u a, v ∉ p.support) :
    ¬ H.IsCutVertex v := by
  refine not_isCutVertex_of_forall_avoid fun u w huv hwv ↦ ?_
  obtain ⟨pu, hpu⟩ := h u huv
  obtain ⟨pw, hpw⟩ := h w hwv
  refine ⟨pu.append pw.reverse, fun hm ↦ ?_⟩
  rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
  · exact hpu h1
  · rw [Walk.support_reverse, List.mem_reverse] at h2
    exact hpw h2

private lemma exists_walk_on_cycle_avoiding {α : Type*} {H : SimpleGraph α} {C : List α}
    (hC : IsSimpleCycle H C) {a b x : α} (ha : a ∈ C) (hb : b ∈ C)
    (hax : a ≠ x) (hbx : b ≠ x) :
    ∃ p : H.Walk a b, x ∉ p.support := by
  by_cases hab : a = b
  · subst hab
    exact ⟨Walk.nil, fun hm ↦ hax (List.mem_singleton.mp hm).symm⟩
  · obtain ⟨P₁, P₂, -, -, hdisj, -, -, -⟩ := hC.split_at ha hb hab
    by_cases hx1 : x ∈ P₁.support
    · refine ⟨P₂, fun hx2 ↦ ?_⟩
      rcases hdisj x hx1 hx2 with rfl | rfl
      · exact hax rfl
      · exact hbx rfl
    · exact ⟨P₁, hx1⟩

private lemma walk_prefix_before_set {G : SimpleGraph V} {B : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∉ B) :
    (∀ z ∈ p.support, z ∉ B) ∨
      ∃ x y : V, x ∉ B ∧ y ∈ B ∧ G.Adj x y ∧
        ∃ q : G.Walk a x, (∀ z ∈ q.support, z ∉ B) ∧ (∀ z ∈ q.support, z ∈ p.support) := by
  induction p with
  | nil =>
    exact Or.inl fun z hz ↦ (List.mem_singleton.mp hz) ▸ ha
  | @cons a₁ a₂ b₀ hadj p' ih =>
    by_cases ha₂ : a₂ ∈ B
    · exact Or.inr ⟨a₁, a₂, ha, ha₂, hadj, Walk.nil,
        fun z hz ↦ (List.mem_singleton.mp hz) ▸ ha,
        fun z hz ↦ by rw [List.mem_singleton.mp hz]; exact Walk.start_mem_support _⟩
    · rcases ih ha₂ with hall | ⟨x, y, hxB, hyB, hxy, q, hqB, hqsub⟩
      · refine Or.inl fun z hz ↦ ?_
        rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact ha
        · exact hall z hz'
      · refine Or.inr ⟨x, y, hxB, hyB, hxy, Walk.cons hadj q,
          fun z hz ↦ ?_, fun z hz ↦ ?_⟩
        · rw [Walk.support_cons, List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact ha
          · exact hqB z hz'
        · rw [Walk.support_cons, List.mem_cons] at hz ⊢
          rcases hz with rfl | hz'
          · exact Or.inl rfl
          · exact Or.inr (hqsub z hz')

private lemma mem_takeUntil_notMem_dropUntil [DecidableEq V] {G : SimpleGraph V}
    {a b c x : V} {p : G.Walk a b} (hp : p.IsPath) (hc : c ∈ p.support)
    (hx1 : x ∈ (p.takeUntil c hc).support) (hx2 : x ∈ (p.dropUntil c hc).support) :
    x = c := by
  have hnd : ((p.takeUntil c hc).support ++ (p.dropUntil c hc).support.tail).Nodup := by
    rw [← Walk.support_append, Walk.take_spec]
    exact hp.support_nodup
  have hdisj := (List.nodup_append.mp hnd).2.2
  cases hq : p.dropUntil c hc with
  | nil =>
    rw [hq, Walk.support_nil, List.mem_singleton] at hx2
    exact hx2
  | cons _ r =>
    rw [hq, Walk.support_cons, List.mem_cons] at hx2
    rcases hx2 with rfl | htail
    · rfl
    · exact (hdisj x hx1 x (by rwa [hq, Walk.support_cons, List.tail_cons]) rfl).elim

private lemma walk_init_last_edge {α : Type*} {H : SimpleGraph α} {a b : α}
    (p : H.Walk a b) (hp : p.IsPath) (hab : a ≠ b) :
    ∃ (c : α) (_ : H.Adj c b) (q : H.Walk a c),
      q.IsPath ∧ b ∉ q.support ∧
      p.support = q.support ++ [b] ∧ p.edges = q.edges ++ [s(c, b)] := by
  have hrev_path : p.reverse.IsPath := hp.reverse
  cases hrev : p.reverse with
  | nil => exact (hab rfl).elim
  | @cons b0 c a0 hadj r =>
    rw [hrev] at hrev_path
    have ⟨hr_path, hb_not_r⟩ := (Walk.cons_isPath_iff hadj r).mp hrev_path
    refine ⟨c, hadj.symm, r.reverse, hr_path.reverse, ?_, ?_, ?_⟩
    · rwa [Walk.support_reverse, List.mem_reverse]
    · have h1 : p = (Walk.cons hadj r).reverse := by rw [← hrev, Walk.reverse_reverse]
      rw [h1, Walk.support_reverse, Walk.support_cons, List.reverse_cons, Walk.support_reverse]
    · have h1 : p = (Walk.cons hadj r).reverse := by rw [← hrev, Walk.reverse_reverse]
      rw [h1, Walk.edges_reverse, Walk.edges_cons, List.reverse_cons, Walk.edges_reverse,
        Sym2.eq_swap]

private lemma lift_walk_to_contractGraph {G : SimpleGraph V} {B : Set V} {a b : V}
    (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∉ B) :
    ∃ q : (contractGraph G B).Walk (some ⟨a, hp a p.start_mem_support⟩)
        (some ⟨b, hp b p.end_mem_support⟩),
      ∀ w ∈ q.support, ∃ x : {z : V // z ∉ B}, w = some x ∧ x.val ∈ p.support := by
  induction p with
  | nil =>
    exact ⟨Walk.nil, fun w hw ↦
      ⟨⟨_, hp _ (Walk.start_mem_support _)⟩, List.mem_singleton.mp hw, Walk.start_mem_support _⟩⟩
  | @cons a₁ a₂ b₀ hadj p' ih =>
    have hp' : ∀ z ∈ p'.support, z ∉ B := fun z hz ↦
      hp z (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hz)
    obtain ⟨q', hq'⟩ := ih hp'
    have hadj' : (contractGraph G B).Adj (some ⟨a₁, hp a₁ (Walk.start_mem_support _)⟩)
        (some ⟨a₂, hp' a₂ p'.start_mem_support⟩) := hadj
    refine ⟨Walk.cons hadj' q', fun w hw ↦ ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hw
    rcases hw with rfl | hw'
    · exact ⟨⟨a₁, hp a₁ (Walk.start_mem_support _)⟩, rfl, Walk.start_mem_support _⟩
    · obtain ⟨x, rfl, hx⟩ := hq' w hw'
      exact ⟨x, rfl, by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hx⟩

private lemma lift_walk_to_modContractGraph {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V}
    {a b : V} (p : G.Walk a b) (hp : ∀ z ∈ p.support, z ∉ B) :
    ∃ q : (modContractGraph G B a_t S_R).Walk (.out ⟨a, hp a p.start_mem_support⟩)
        (.out ⟨b, hp b p.end_mem_support⟩),
      (p.IsPath → q.IsPath) ∧
      (∀ w ∈ q.support, ∃ x : {z : V // z ∉ B}, w = .out x ∧ x.val ∈ p.support) ∧
      (∀ x : {z : V // z ∉ B}, ModVertex.out x ∈ q.support ↔ x.val ∈ p.support) := by
  induction p with
  | nil =>
    refine ⟨Walk.nil, fun _ ↦ Walk.IsPath.nil, fun w hw ↦
      ⟨⟨_, hp _ (Walk.start_mem_support _)⟩, List.mem_singleton.mp hw, Walk.start_mem_support _⟩,
      fun x ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton, ModVertex.out.injEq, Subtype.ext_iff]
  | @cons a₁ a₂ b₀ hadj p' ih =>
    have hp' : ∀ z ∈ p'.support, z ∉ B := fun z hz ↦
      hp z (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hz)
    obtain ⟨q', hq'path, hq'sub, hq'iff⟩ := ih hp'
    have hadj' : (modContractGraph G B a_t S_R).Adj
        (.out ⟨a₁, hp a₁ (Walk.start_mem_support _)⟩)
        (.out ⟨a₂, hp' a₂ p'.start_mem_support⟩) := hadj
    refine ⟨Walk.cons hadj' q', fun hpath ↦ ?_, fun w hw ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨hp'path, ha1_not⟩ := (Walk.cons_isPath_iff hadj p').mp hpath
      refine (Walk.cons_isPath_iff hadj' q').mpr ⟨hq'path hp'path, fun hm ↦ ?_⟩
      exact ha1_not ((hq'iff _).mp hm)
    · rw [Walk.support_cons, List.mem_cons] at hw
      rcases hw with rfl | hw'
      · exact ⟨⟨a₁, hp a₁ (Walk.start_mem_support _)⟩, rfl, Walk.start_mem_support _⟩
      · obtain ⟨x, rfl, hx⟩ := hq'sub w hw'
        exact ⟨x, rfl, by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hx⟩
    · rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons, hq'iff]
      simp only [ModVertex.out.injEq, Subtype.ext_iff]

private lemma project_contractGraph_walk {G : SimpleGraph V} {B : Set V}
    {a b : {w : V // w ∉ B}} (q : (contractGraph G B).Walk (some a) (some b))
    (hnone : none ∉ q.support) :
    ∃ p : G.Walk a.val b.val,
      (q.IsPath → p.IsPath) ∧
      (∀ z ∈ p.support, z ∉ B) ∧
      (∀ x : {w : V // w ∉ B}, x.val ∈ p.support ↔ some x ∈ q.support) := by
  generalize hu : (some a : Option {w : V // w ∉ B}) = u at q hnone
  generalize hv : (some b : Option {w : V // w ∉ B}) = v at q hnone
  induction q generalizing a b with
  | nil =>
    have hab : a = b := Option.some.inj (hu.trans hv.symm)
    subst hab
    refine ⟨Walk.nil, fun _ ↦ Walk.IsPath.nil,
      fun z hz ↦ (List.mem_singleton.mp hz) ▸ a.property, fun x ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton, ← hu, Option.some.injEq, Subtype.ext_iff]
  | @cons u₁ u₂ v₀ hadj q' ih =>
    subst hu
    cases u₂ with
    | none =>
      exfalso
      apply hnone
      rw [Walk.support_cons, List.mem_cons]
      exact Or.inr q'.start_mem_support
    | some a₂ =>
      have hnone' : none ∉ q'.support := fun hm ↦
        hnone (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm)
      obtain ⟨p', hp'path, hp'B, hp'iff⟩ := ih rfl hv hnone'
      have hadjG : G.Adj a.val a₂.val := hadj
      refine ⟨Walk.cons hadjG p', fun hqpath ↦ ?_, fun z hz ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨hq'path, ha_not⟩ := (Walk.cons_isPath_iff hadj q').mp hqpath
        refine (Walk.cons_isPath_iff hadjG p').mpr ⟨hp'path hq'path, fun hm ↦ ?_⟩
        exact ha_not ((hp'iff a).mp hm)
      · rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact a.property
        · exact hp'B z hz'
      · rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons, hp'iff]
        simp only [Option.some.injEq, Subtype.ext_iff]

private lemma project_modContractGraph_walk {G : SimpleGraph V} {B : Set V} {a_t : V} {S_R : Set V}
    {a b : {w : V // w ∉ B}}
    (q : (modContractGraph G B a_t S_R).Walk (.out a) (.out b))
    (hat : .atPt ∉ q.support) (hzL : .zL ∉ q.support) (hstar : .star ∉ q.support) :
    ∃ p : G.Walk a.val b.val,
      (q.IsPath → p.IsPath) ∧
      (∀ z ∈ p.support, z ∉ B) ∧
      (∀ x : {w : V // w ∉ B}, x.val ∈ p.support ↔ ModVertex.out x ∈ q.support) := by
  generalize hu : (ModVertex.out a : ModVertex V B) = u at q hat hzL hstar
  generalize hv : (ModVertex.out b : ModVertex V B) = v at q hat hzL hstar
  induction q generalizing a b with
  | nil =>
    have hab : a = b := ModVertex.out.inj (hu.trans hv.symm)
    subst hab
    refine ⟨Walk.nil, fun _ ↦ Walk.IsPath.nil,
      fun z hz ↦ (List.mem_singleton.mp hz) ▸ a.property, fun x ↦ ?_⟩
    simp only [Walk.support_nil, List.mem_singleton, ← hu, ModVertex.out.injEq, Subtype.ext_iff]
  | @cons u₁ u₂ v₀ hadj q' ih =>
    subst hu
    cases u₂ with
    | atPt =>
      exact (hat (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr q'.start_mem_support)).elim
    | zL =>
      exact (hzL (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr q'.start_mem_support)).elim
    | star =>
      exact (hstar (by rw [Walk.support_cons, List.mem_cons]
                       exact Or.inr q'.start_mem_support)).elim
    | out a₂ =>
      have hat' : .atPt ∉ q'.support := fun hm ↦
        hat (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm)
      have hzL' : .zL ∉ q'.support := fun hm ↦
        hzL (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm)
      have hstar' : .star ∉ q'.support := fun hm ↦
        hstar (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm)
      obtain ⟨p', hp'path, hp'B, hp'iff⟩ := ih rfl hv hat' hzL' hstar'
      have hadjG : G.Adj a.val a₂.val := hadj
      refine ⟨Walk.cons hadjG p', fun hqpath ↦ ?_, fun z hz ↦ ?_, fun x ↦ ?_⟩
      · obtain ⟨hq'path, ha_not⟩ := (Walk.cons_isPath_iff hadj q').mp hqpath
        refine (Walk.cons_isPath_iff hadjG p').mpr ⟨hp'path hq'path, fun hm ↦ ?_⟩
        exact ha_not ((hp'iff a).mp hm)
      · rw [Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz'
        · exact a.property
        · exact hp'B z hz'
      · rw [Walk.support_cons, Walk.support_cons, List.mem_cons, List.mem_cons, hp'iff]
        simp only [ModVertex.out.injEq, Subtype.ext_iff]

end ModContractHelpers

/-! ### 1. Disk-collapse contraction `contractGraph G s.B` -/

section ContractGraphCircuit

variable {V : Type*}

/-- Contracting `s.B` (which has at least $2$ distinct vertices `s.aT ≠ v`) strictly reduces
vertex cardinality. -/
theorem card_contractGraph_lt [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (s : OuterBlockDecomp G ν γ C u v) :
    Nat.card (Option {w : V // w ∉ s.B}) < Nat.card V := by
  let f : Option {w : V // w ∉ s.B} → ({w : V | w ≠ v} : Set V)
    | none => ⟨s.aT, s.hav⟩
    | some x => ⟨x.val, fun hEq ↦ x.property (by rw [hEq]; exact s.v_mem_B)⟩
  have hf : Function.Injective f := by
    intro a b hEq
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some y =>
        have hv : s.aT = y.val := congrArg Subtype.val hEq
        exact (y.property (hv ▸ s.aT_mem_B)).elim
    | some x =>
      cases b with
      | none =>
        have hv : x.val = s.aT := congrArg Subtype.val hEq
        exact (x.property (hv.symm ▸ s.aT_mem_B)).elim
      | some y =>
        have hv : (f (some x)).val = (f (some y)).val := congrArg Subtype.val hEq
        exact congrArg some (Subtype.ext hv)
  have hle : Nat.card (Option {w : V // w ∉ s.B}) ≤ Nat.card ({w : V | w ≠ v} : Set V) :=
    Nat.card_le_card_of_injective f hf
  have hlt : Nat.card ({w : V | w ≠ v} : Set V) < Nat.card V := by
    rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard
      (ssubset_iff_subset_ne.mpr ⟨subset_univ _, fun hEq ↦ by
        have hv : v ∈ ({w : V | w ≠ v} : Set V) := hEq.symm ▸ mem_univ v
        exact hv rfl⟩)
      (Set.toFinite univ)
  exact lt_of_le_of_lt hle hlt

/-- **Case 1 circuit preservation**: when `2 ≤ s.cOut.length`, contracting `s.B` in
`contractGraph G s.B` yields a circuit graph with outer cycle `C_out' ++ [none]` and outer edge
`s(some ⟨u, _⟩, none)`. -/
theorem contractGraph_circuit [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v)
    (hCout_len : 2 ≤ s.cOut.length) :
    ∃ (ν' : Option {w : V // w ∉ s.B} → ℂ)
      (γ' : ∀ ⦃a b : Option {w : V // w ∉ s.B}⦄,
        (contractGraph G s.B).Adj a b → _root_.Path (ν' a) (ν' b))
      (C' : List (Option {w : V // w ∉ s.B})),
      IsCircuitGraph (contractGraph G s.B) ν' γ' C' ∧
      C' = (s.cOut.attach.map fun ⟨w, hw⟩ ↦ some ⟨w, s.hCout_out w hw⟩) ++ [none] ∧
      s(some ⟨u, s.u_notMem_B⟩, (none : Option {w : V // w ∉ s.B})) ∈ cycleEdgeSet C' := by
  classical
  obtain ⟨ν', γ', C', houter, hC'_eq⟩ :=
    diskCollapse_outerCycle hG.outer s.hB_circ.outer s.h_out s.hC_eq hCout_len s.hCin_ne
      s.hCout_out s.hCin_in
  let u' : {w : V // w ∉ s.B} := ⟨u, s.u_notMem_B⟩
  have hmem_C' : ∀ x : {w : V // w ∉ s.B}, some x ∈ C' ↔ x.val ∈ s.cOut := fun x ↦ by
    rw [hC'_eq, List.mem_append, List.mem_singleton, List.mem_map]
    constructor
    · rintro (⟨⟨w, hw⟩, -, hEq⟩ | hEq)
      · have : w = x.val := congrArg Subtype.val (Option.some.inj hEq)
        exact this ▸ hw
      · cases hEq
    · intro hx
      exact Or.inl ⟨⟨x.val, hx⟩, List.mem_attach _ _, rfl⟩
  have hnone_C' : (none : Option {w : V // w ∉ s.B}) ∈ C' := by rw [hC'_eq]; simp
  have hu'_adj_none : (contractGraph G s.B).Adj (some u') none :=
    ⟨v, s.v_mem_B, s.adj_u_v hG⟩
  have hconn : (contractGraph G s.B).Connected := by
    refine @SimpleGraph.Connected.mk _ (contractGraph G s.B) (fun a b ↦ ?_) ⟨none⟩
    have hreach_none : ∀ z : Option {w : V // w ∉ s.B}, (contractGraph G s.B).Reachable z none := by
      intro z
      cases z with
      | none => exact Reachable.refl _
      | some x =>
        obtain ⟨p, hpB⟩ := s.hB_out_reach x.val x.property
        obtain ⟨q, -⟩ := lift_walk_to_contractGraph p.reverse
          (fun w hw ↦ hpB w (by rwa [Walk.support_reverse, List.mem_reverse] at hw))
        exact ⟨q.concat hu'_adj_none⟩
    exact (hreach_none a).trans (hreach_none b).symm
  have h3 : 3 ≤ Nat.card (Option {w : V // w ∉ s.B}) := by
    have hnd := houter.cycle.1
    have hlen := houter.cycle.2.1
    have hle : C'.toFinset.card ≤ Nat.card (Option {w : V // w ∉ s.B}) := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (subset_univ _) (Set.toFinite univ)
    rw [List.toFinset_card_of_nodup hnd] at hle
    omega
  have hncut : ∀ x : Option {w : V // w ∉ s.B}, ¬ (contractGraph G s.B).IsCutVertex x := by
    intro x
    cases x with
    | none =>
      refine not_isCutVertex_of_star_reach (a := some u') (by simp) fun y hy ↦ ?_
      cases y with
      | none => exact (hy rfl).elim
      | some y₀ =>
        obtain ⟨p, hpB⟩ := s.hB_out_reach y₀.val y₀.property
        obtain ⟨q, hq⟩ := lift_walk_to_contractGraph p.reverse
          (fun w hw ↦ hpB w (by rwa [Walk.support_reverse, List.mem_reverse] at hw))
        exact ⟨q, fun hm ↦ by obtain ⟨z, hz, -⟩ := hq none hm; cases hz⟩
    | some x₀ =>
      refine not_isCutVertex_of_star_reach (a := none) (by simp) fun y hy ↦ ?_
      cases y with
      | none => exact ⟨Walk.nil, fun hm ↦ by simp at hm⟩
      | some y₀ =>
        by_cases hyC : y₀.val ∈ s.cOut
        · exact exists_walk_on_cycle_avoiding houter.cycle ((hmem_C' y₀).mpr hyC) hnone_C'
            hy (by simp)
        · have hyx : y₀.val ≠ x₀.val := fun hEq ↦ hy (congrArg some (Subtype.ext hEq))
          obtain ⟨w, hwC, hwx, p, hpB, hpx⟩ :=
            s.exists_walk_to_cOut_avoiding hG y₀.property hyC hyx
          obtain ⟨q1, hq1⟩ := lift_walk_to_contractGraph p hpB
          let w' : {z : V // z ∉ s.B} := ⟨w, s.hCout_out w hwC⟩
          have hw'ne : some w' ≠ some x₀ :=
            fun hEq ↦ hwx (congrArg Subtype.val (Option.some.inj hEq))
          obtain ⟨q2, hq2⟩ := exists_walk_on_cycle_avoiding houter.cycle
            ((hmem_C' w').mpr hwC) hnone_C' hw'ne (by simp)
          refine ⟨q1.append q2, fun hm ↦ ?_⟩
          rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
          · obtain ⟨z, hzEq, hzp⟩ := hq1 _ h1
            have : x₀.val = z.val := congrArg Subtype.val (Option.some.inj hzEq)
            exact hpx (this ▸ hzp)
          · exact hq2 h2
  have hno2 : ∀ a b z : Option {w : V // w ∉ s.B}, z ≠ a → z ≠ b →
      ∃ w ∈ C', w ≠ a ∧ w ≠ b ∧
        ∃ p : (contractGraph G s.B).Walk z w, a ∉ p.support ∧ b ∉ p.support := by
    intro a b z hza hzb
    by_cases hzC' : z ∈ C'
    · exact ⟨z, hzC', hza, hzb, Walk.nil,
        fun hm ↦ hza (List.mem_singleton.mp hm).symm,
        fun hm ↦ hzb (List.mem_singleton.mp hm).symm⟩
    · cases z with
      | none => exact (hzC' hnone_C').elim
      | some z₀ =>
        have hzCout : z₀.val ∉ s.cOut := fun hm ↦ hzC' ((hmem_C' z₀).mpr hm)
        cases a with
        | none =>
          cases b with
          | none =>
            obtain ⟨p, hpB⟩ := s.hB_out_reach z₀.val z₀.property
            obtain ⟨q, hq⟩ := lift_walk_to_contractGraph p.reverse
              (fun w hw ↦ hpB w (by rwa [Walk.support_reverse, List.mem_reverse] at hw))
            have hq_none : none ∉ q.support := fun hm ↦ by
              obtain ⟨t, ht, -⟩ := hq none hm; cases ht
            exact ⟨some u', (hmem_C' u').mpr s.u_mem_cOut, by simp, by simp, q, hq_none, hq_none⟩
          | some b₀ =>
            have hzb' : z₀.val ≠ b₀.val := fun hEq ↦ hzb (congrArg some (Subtype.ext hEq))
            obtain ⟨w, hwC, hwb, p, hpB, hpb⟩ :=
              s.exists_walk_to_cOut_avoiding hG z₀.property hzCout hzb'
            obtain ⟨q, hq⟩ := lift_walk_to_contractGraph p hpB
            let w' : {t : V // t ∉ s.B} := ⟨w, s.hCout_out w hwC⟩
            refine ⟨some w', (hmem_C' w').mpr hwC, by simp,
              fun hEq ↦ hwb (congrArg Subtype.val (Option.some.inj hEq)), q,
              (fun hm ↦ by obtain ⟨t, ht, -⟩ := hq none hm; cases ht),
              (fun hm ↦ by
                obtain ⟨t, htEq, htp⟩ := hq _ hm
                exact hpb ((congrArg Subtype.val (Option.some.inj htEq)) ▸ htp))⟩
        | some a₀ =>
          cases b with
          | none =>
            have hza' : z₀.val ≠ a₀.val := fun hEq ↦ hza (congrArg some (Subtype.ext hEq))
            obtain ⟨w, hwC, hwa, p, hpB, hpa⟩ :=
              s.exists_walk_to_cOut_avoiding hG z₀.property hzCout hza'
            obtain ⟨q, hq⟩ := lift_walk_to_contractGraph p hpB
            let w' : {t : V // t ∉ s.B} := ⟨w, s.hCout_out w hwC⟩
            refine ⟨some w', (hmem_C' w').mpr hwC,
              fun hEq ↦ hwa (congrArg Subtype.val (Option.some.inj hEq)), by simp, q,
              (fun hm ↦ by
                obtain ⟨t, htEq, htp⟩ := hq _ hm
                exact hpa ((congrArg Subtype.val (Option.some.inj htEq)) ▸ htp)),
              (fun hm ↦ by obtain ⟨t, ht, -⟩ := hq none hm; cases ht)⟩
          | some b₀ =>
            have hza' : z₀.val ≠ a₀.val := fun hEq ↦ hza (congrArg some (Subtype.ext hEq))
            have hzb' : z₀.val ≠ b₀.val := fun hEq ↦ hzb (congrArg some (Subtype.ext hEq))
            obtain ⟨w, hwC, hwa, hwb, p, hpa, hpb⟩ :=
                hG.noInnerTwoCut a₀.val b₀.val z₀.val hza' hzb'
            rcases walk_prefix_before_set p z₀.property with
                hallB | ⟨x, y, hxB, hyB, hxy, q0, hq0B, hq0sub⟩
            · have hwB : w ∉ s.B := hallB w p.end_mem_support
              have hwCout : w ∈ s.cOut := by
                rw [s.hC_eq, List.mem_append] at hwC
                exact hwC.resolve_right fun hm ↦ hwB (s.hCin_in w hm)
              obtain ⟨q, hq⟩ := lift_walk_to_contractGraph p hallB
              let w' : {t : V // t ∉ s.B} := ⟨w, hwB⟩
              refine ⟨some w', (hmem_C' w').mpr hwCout,
                fun hEq ↦ hwa (congrArg Subtype.val (Option.some.inj hEq)),
                fun hEq ↦ hwb (congrArg Subtype.val (Option.some.inj hEq)), q,
                (fun hm ↦ by
                  obtain ⟨t, htEq, htp⟩ := hq _ hm
                  exact hpa ((congrArg Subtype.val (Option.some.inj htEq)) ▸ htp)),
                (fun hm ↦ by
                  obtain ⟨t, htEq, htp⟩ := hq _ hm
                  exact hpb ((congrArg Subtype.val (Option.some.inj htEq)) ▸ htp))⟩
            · obtain ⟨q, hq⟩ := lift_walk_to_contractGraph q0 hq0B
              have hadj : (contractGraph G s.B).Adj
                  (some ⟨x, hq0B x q0.end_mem_support⟩) none := ⟨y, hyB, hxy⟩
              refine ⟨none, hnone_C', by simp, by simp, q.concat hadj,
                (fun hm ↦ by
                  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
                  rcases hm with h1 | h2
                  · obtain ⟨t, htEq, htp⟩ := hq _ h1
                    exact hpa (hq0sub _ ((congrArg Subtype.val (Option.some.inj htEq)) ▸ htp))
                  · cases h2),
                (fun hm ↦ by
                  rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
                  rcases hm with h1 | h2
                  · obtain ⟨t, htEq, htp⟩ := hq _ h1
                    exact hpb (hq0sub _ ((congrArg Subtype.val (Option.some.inj htEq)) ▸ htp))
                  · cases h2)⟩
  have hedge : s(some u', (none : Option {w : V // w ∉ s.B})) ∈ cycleEdgeSet C' := by
    have hlen : C'.length = s.cOut.length + 1 := by simp [hC'_eq]
    refine ⟨C'.length - 1, by omega, ?_⟩
    have hmod : (C'.length - 1 + 1) % C'.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    have h0 : C'[0]'(by omega) = some u' := by
      have hpos : 0 < s.cOut.length := List.length_pos_of_ne_nil s.hCout_ne
      let pref : List (Option {w : V // w ∉ s.B}) :=
        s.cOut.attach.map fun ⟨w, hw⟩ ↦ some ⟨w, s.hCout_out w hw⟩
      have hpref_len : pref.length = s.cOut.length := by simp [pref]
      have hC'_pref : C' = pref ++ [none] := hC'_eq
      have h1 : (pref ++ [none])[0]'(by simp [hpref_len]) = pref[0]'(by omega) :=
        List.getElem_append_left (by omega)
      have h2 : C'[0]'(by omega) = (pref ++ [none])[0]'(by simp [hpref_len]) := by
        simp only [hC'_pref]
      rw [h2, h1]
      simp only [pref, List.getElem_map, List.getElem_attach]
      congr 1; apply Subtype.ext; dsimp only
      rw [← List.head_eq_getElem_zero s.hCout_ne, s.hCout_head]
    have hlast : C'[C'.length - 1]'(by omega) = none := by
      simp only [hC'_eq, List.length_append, List.length_map, List.length_attach,
        List.length_singleton, Nat.add_sub_cancel]
      rw [List.getElem_append_right (by simp)]
      simp
    have hnext : C'[(C'.length - 1 + 1) % C'.length]'(Nat.mod_lt _ houter.cycle.length_pos) =
        some u' := (list_getElem_eq _ _ hmod).trans h0
    rw [hlast, hnext, Sym2.eq_swap]
  exact ⟨ν', γ', C', ⟨houter, isVertexConnected_two_of_natCard h3 hconn hncut, hno2⟩,
    hC'_eq, hedge⟩

/-- Lifting a simple path in `contractGraph G s.B` from `some ⟨u, _⟩` to `none` avoiding the
outer edge `s(some ⟨u, _⟩, none)` to a simple path `P : G.Walk u r` ending on `s.pBot \ {v}`
whose vertices other than `r` all lie outside `s.B`. -/
theorem contractGraph_lift_path {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v)
    (Q : (contractGraph G s.B).Walk (some ⟨u, s.u_notMem_B⟩) none)
    (hQ : Q.IsPath) (hnoE : s(some ⟨u, s.u_notMem_B⟩, none) ∉ Q.edges) :
    ∃ (r : V) (P : G.Walk u r),
      r ∈ s.pBot.support ∧ r ∈ s.B ∧ r ≠ v ∧
      P.IsPath ∧
      (∀ z ∈ P.support, z ≠ r → z ∉ s.B) ∧
      (∀ x : {w : V // w ∉ s.B}, x.val ∈ P.support ↔ some x ∈ Q.support) := by
  obtain ⟨c, hadj, Qpre, hQpre_path, hnone_pre, hsupp_eq, hedges_eq⟩ :=
    walk_init_last_edge Q hQ (by simp)
  cases c with
  | none => exact (hnone_pre Qpre.end_mem_support).elim
  | some x₀ =>
    have hx₀_ne_u : x₀.val ≠ u := fun hEq ↦ by
      apply hnoE
      rw [hedges_eq, List.mem_append, List.mem_singleton]
      right
      have : x₀ = ⟨u, s.u_notMem_B⟩ := Subtype.ext hEq
      rw [this]
    obtain ⟨r, hrB, hxr⟩ := hadj
    have hrv : r ≠ v := fun hEq ↦ hx₀_ne_u (s.hv_out_adj x₀.val x₀.property (hEq ▸ hxr))
    have hr_pBot : r ∈ s.pBot.support := s.adj_out_mem_pBot hG x₀.val x₀.property r hrB hxr
    obtain ⟨Ppre, hPpre_path, hPpre_B, hPpre_iff⟩ := project_contractGraph_walk Qpre hnone_pre
    have hPpre_p : Ppre.IsPath := hPpre_path hQpre_path
    let P : G.Walk u r := Ppre.concat hxr
    refine ⟨r, P, hr_pBot, hrB, hrv, ?_, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      refine ⟨hPpre_p.support_nodup, List.nodup_singleton _, fun a ha b hb hEq ↦ ?_⟩
      rw [List.mem_singleton.mp hb] at hEq
      exact hPpre_B r (hEq ▸ ha) hrB
    · intro z hz hzr
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      exact hPpre_B z (hz.resolve_right hzr)
    · intro x
      rw [Walk.support_concat, List.mem_append, List.mem_singleton, hsupp_eq, List.mem_append,
        List.mem_singleton, hPpre_iff]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact (x.property (h2 ▸ hrB)).elim
      · rintro (h1 | h2)
        · exact Or.inl h1
        · cases h2

end ContractGraphCircuit

/-! ### 2. Modified arc contraction `modContractGraph G s.B s.aT (s.B \ {s.aT})` -/

section ModContractCircuit

variable {V : Type*}

/-- When `4 ≤ Nat.card s.B`, the modified contraction graph on `ModVertex V s.B` has strictly
fewer vertices than `V`. -/
theorem card_modVertex_lt [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (s : OuterBlockDecomp G ν γ C u v) (h4B : 4 ≤ Nat.card s.B) :
    Nat.card (ModVertex V s.B) < Nat.card V := by
  have h1 : Nat.card (ModVertex V s.B) = Nat.card {w : V // w ∉ s.B} + 3 := by
    rw [Nat.card_congr (modVertexEquiv V s.B), Nat.card_sum, Nat.card_fin]
  have h2 : Nat.card s.B + Nat.card {w : V // w ∉ s.B} = Nat.card V := by
    rw [Nat.card_coe_set_eq, show ({w : V // w ∉ s.B}) = (s.Bᶜ : Set V) from rfl,
      Nat.card_coe_set_eq, Set.ncard_add_ncard_compl s.B]
  omega

/-- **Case 2 circuit preservation**: for any `OuterBlockDecomp s`, the modified contraction
graph `modContractGraph G s.B s.aT (s.B \ {s.aT})` is a circuit graph with outer cycle
`C_out' ++ [.atPt, .zL, .star]` and outer edge `s(.out ⟨u, _⟩, .star)`. -/
theorem modContractGraph_circuit [Finite V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v) :
    let M : SimpleGraph (ModVertex V s.B) := modContractGraph G s.B s.aT (s.B \ {s.aT})
    ∃ (ν' : ModVertex V s.B → ℂ)
      (γ' : ∀ ⦃a b : ModVertex V s.B⦄, M.Adj a b → _root_.Path (ν' a) (ν' b))
      (C' : List (ModVertex V s.B)),
      IsCircuitGraph M ν' γ' C' ∧
      C' = (s.cOut.attach.map fun ⟨w, hw⟩ ↦ ModVertex.out ⟨w, s.hCout_out w hw⟩) ++
        [.atPt, .zL, .star] ∧
      s(ModVertex.out ⟨u, s.u_notMem_B⟩, (ModVertex.star : ModVertex V s.B)) ∈ cycleEdgeSet C' := by
  classical
  intro M
  have hv_SR : v ∈ s.B \ {s.aT} := ⟨s.v_mem_B, s.hav.symm⟩
  have hSR_adj : ∀ x ∉ s.B, ∀ r ∈ s.B \ {s.aT}, G.Adj x r → r ∈ s.pBot.support ∧ r ≠ s.aT :=
    fun x hxB r hr hxr ↦ ⟨s.adj_out_mem_pBot hG x hxB r hr.1 hxr, hr.2⟩
  obtain ⟨ν', γ', C', houter, hC'_eq⟩ :=
    contractArcAddOuterVertex_outerCycle hG.outer s.hB_circ.outer s.h_out s.hC_eq
      s.hCout_ne s.hCin_ne s.hCout_out s.hCin_in s.hCin_head s.hCin_last s.hav
      s.hpTop s.hpBot s.hpTop_supp s.hCB_inter s.hCB_edges s.hCB_disjE hv_SR hSR_adj
  let u' : {w : V // w ∉ s.B} := ⟨u, s.u_notMem_B⟩
  let ulast : V := s.cOut.getLast s.hCout_ne
  have hulast_B : ulast ∉ s.B := s.hCout_out ulast (List.getLast_mem s.hCout_ne)
  let ulast' : {w : V // w ∉ s.B} := ⟨ulast, hulast_B⟩
  have hmem_C' : ∀ x : {w : V // w ∉ s.B}, ModVertex.out x ∈ C' ↔ x.val ∈ s.cOut := fun x ↦ by
    rw [hC'_eq, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨⟨w, hw⟩, -, hEq⟩ | h2)
      · have : w = x.val := congrArg Subtype.val (ModVertex.out.inj hEq)
        exact this ▸ hw
      · simp at h2
    · intro hx
      exact Or.inl ⟨⟨x.val, hx⟩, List.mem_attach _ _, rfl⟩
  have hat_C' : (ModVertex.atPt : ModVertex V s.B) ∈ C' := by rw [hC'_eq]; simp
  have hzL_C' : (ModVertex.zL : ModVertex V s.B) ∈ C' := by rw [hC'_eq]; simp
  have hstar_C' : (ModVertex.star : ModVertex V s.B) ∈ C' := by rw [hC'_eq]; simp
  have hu'_star : M.Adj (.out u') .star := ⟨v, hv_SR, s.adj_u_v hG⟩
  have hulast_at : M.Adj (.out ulast') .atPt := s.adj_last_out_aT hG
  have hreach_star_out : ∀ y₀ : {w : V // w ∉ s.B},
      ∃ p : M.Walk (.out y₀) .star, .atPt ∉ p.support ∧ .zL ∉ p.support := by
    intro y₀
    obtain ⟨p, hpB⟩ := s.hB_out_reach y₀.val y₀.property
    obtain ⟨q, -, hqsub, -⟩ := lift_walk_to_modContractGraph (a_t := s.aT)
      (S_R := s.B \ {s.aT}) p.reverse
      (fun w hw ↦ hpB w (by rwa [Walk.support_reverse, List.mem_reverse] at hw))
    refine ⟨q.concat hu'_star, fun hm ↦ ?_, fun hm ↦ ?_⟩
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
      rcases hm with h1 | h2
      · obtain ⟨t, ht, -⟩ := hqsub _ h1; cases ht
      · cases h2
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
      rcases hm with h1 | h2
      · obtain ⟨t, ht, -⟩ := hqsub _ h1; cases ht
      · cases h2
  have hconn : M.Connected := by
    refine @SimpleGraph.Connected.mk _ M (fun a b ↦ ?_) ⟨.star⟩
    have hto_star : ∀ z : ModVertex V s.B, M.Reachable z .star := by
      intro z
      cases z with
      | star => exact Reachable.refl _
      | atPt => exact ⟨Walk.cons (modContractGraph_adj_atPt_star) Walk.nil⟩
      | zL => exact ⟨Walk.cons (modContractGraph_adj_zL_star) Walk.nil⟩
      | out y₀ => obtain ⟨p, -, -⟩ := hreach_star_out y₀; exact ⟨p⟩
    exact (hto_star a).trans (hto_star b).symm
  have h3 : 3 ≤ Nat.card (ModVertex V s.B) := by
    have hnd := houter.cycle.1
    have hlen := houter.cycle.2.1
    have hle : C'.toFinset.card ≤ Nat.card (ModVertex V s.B) := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_univ]
      exact Set.ncard_le_ncard (subset_univ _) (Set.toFinite univ)
    rw [List.toFinset_card_of_nodup hnd] at hle
    omega
  have hncut : ∀ x : ModVertex V s.B, ¬ M.IsCutVertex x := by
    intro x
    cases x with
    | zL =>
      refine not_isCutVertex_of_star_reach (a := .star) (by simp) fun y hy ↦ ?_
      cases y with
      | zL => exact (hy rfl).elim
      | star => exact ⟨Walk.nil, by simp⟩
      | atPt => exact ⟨Walk.cons modContractGraph_adj_atPt_star Walk.nil, by simp⟩
      | out y₀ => obtain ⟨p, -, hzL⟩ := hreach_star_out y₀; exact ⟨p, hzL⟩
    | atPt =>
      refine not_isCutVertex_of_star_reach (a := .star) (by simp) fun y hy ↦ ?_
      cases y with
      | atPt => exact (hy rfl).elim
      | star => exact ⟨Walk.nil, by simp⟩
      | zL => exact ⟨Walk.cons modContractGraph_adj_zL_star Walk.nil, by simp⟩
      | out y₀ => obtain ⟨p, hat, -⟩ := hreach_star_out y₀; exact ⟨p, hat⟩
    | star =>
      refine not_isCutVertex_of_star_reach (a := .atPt) (by simp) fun y hy ↦ ?_
      cases y with
      | star => exact (hy rfl).elim
      | atPt => exact ⟨Walk.nil, by simp⟩
      | zL => exact ⟨Walk.cons modContractGraph_adj_atPt_zL.symm Walk.nil, by simp⟩
      | out y₀ =>
        obtain ⟨p1, hp1⟩ := s.hB_out_reach y₀.val y₀.property
        obtain ⟨p2, hp2⟩ := s.hB_out_reach ulast hulast_B
        let p : G.Walk y₀.val ulast := p1.reverse.append p2
        have hpB : ∀ z ∈ p.support, z ∉ s.B := fun z hz ↦ by
          rcases (Walk.mem_support_append_iff _ _).mp hz with h1 | h2
          · exact hp1 z (by rwa [Walk.support_reverse, List.mem_reverse] at h1)
          · exact hp2 z h2
        obtain ⟨q, -, hqsub, -⟩ := lift_walk_to_modContractGraph (a_t := s.aT)
          (S_R := s.B \ {s.aT}) p hpB
        refine ⟨q.concat hulast_at, fun hm ↦ ?_⟩
        rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
        rcases hm with h1 | h2
        · obtain ⟨t, ht, -⟩ := hqsub _ h1; cases ht
        · cases h2
    | out x₀ =>
      refine not_isCutVertex_of_star_reach (a := .star) (by simp) fun y hy ↦ ?_
      cases y with
      | star => exact ⟨Walk.nil, by simp⟩
      | atPt => exact ⟨Walk.cons modContractGraph_adj_atPt_star Walk.nil, by simp⟩
      | zL => exact ⟨Walk.cons modContractGraph_adj_zL_star Walk.nil, by simp⟩
      | out y₀ =>
        by_cases hyC : y₀.val ∈ s.cOut
        · exact exists_walk_on_cycle_avoiding houter.cycle ((hmem_C' y₀).mpr hyC) hstar_C'
            hy (by simp)
        · have hyx : y₀.val ≠ x₀.val := fun hEq ↦ hy (congrArg ModVertex.out (Subtype.ext hEq))
          obtain ⟨w, hwC, hwx, p, hpB, hpx⟩ :=
            s.exists_walk_to_cOut_avoiding hG y₀.property hyC hyx
          obtain ⟨q1, -, hq1sub, -⟩ := lift_walk_to_modContractGraph (a_t := s.aT)
            (S_R := s.B \ {s.aT}) p hpB
          let w' : {z : V // z ∉ s.B} := ⟨w, s.hCout_out w hwC⟩
          have hw'ne : ModVertex.out w' ≠ ModVertex.out x₀ :=
            fun hEq ↦ hwx (congrArg Subtype.val (ModVertex.out.inj hEq))
          obtain ⟨q2, hq2⟩ := exists_walk_on_cycle_avoiding houter.cycle
            ((hmem_C' w').mpr hwC) hstar_C' hw'ne (by simp)
          refine ⟨q1.append q2, fun hm ↦ ?_⟩
          rcases (Walk.mem_support_append_iff _ _).mp hm with h1 | h2
          · obtain ⟨t, htEq, htp⟩ := hq1sub _ h1
            exact hpx ((congrArg Subtype.val (ModVertex.out.inj htEq)) ▸ htp)
          · exact hq2 h2
  have hno2 : ∀ a b z : ModVertex V s.B, z ≠ a → z ≠ b →
      ∃ w ∈ C', w ≠ a ∧ w ≠ b ∧
        ∃ p : M.Walk z w, a ∉ p.support ∧ b ∉ p.support := by
    intro a b z hza hzb
    by_cases hzC' : z ∈ C'
    · exact ⟨z, hzC', hza, hzb, Walk.nil,
        fun hm ↦ hza (List.mem_singleton.mp hm).symm,
        fun hm ↦ hzb (List.mem_singleton.mp hm).symm⟩
    · cases z with
      | atPt => exact (hzC' hat_C').elim
      | zL => exact (hzC' hzL_C').elim
      | star => exact (hzC' hstar_C').elim
      | out z₀ =>
        have hzCout : z₀.val ∉ s.cOut := fun hm ↦ hzC' ((hmem_C' z₀).mpr hm)
        have hlift_avoid_one : ∀ (c : ModVertex V s.B) (b₀ : {t : V // t ∉ s.B}),
            (∀ t : {t : V // t ∉ s.B}, c ≠ .out t) →
            z₀.val ≠ b₀.val →
            ∃ w ∈ C', w ≠ c ∧ w ≠ .out b₀ ∧
              ∃ p : M.Walk (.out z₀) w, c ∉ p.support ∧ .out b₀ ∉ p.support := by
          intro c b₀ hc hzb'
          obtain ⟨w, hwC, hwb, p, hpB, hpb⟩ :=
            s.exists_walk_to_cOut_avoiding hG z₀.property hzCout hzb'
          obtain ⟨q, -, hqsub, -⟩ := lift_walk_to_modContractGraph (a_t := s.aT)
            (S_R := s.B \ {s.aT}) p hpB
          let w' : {t : V // t ∉ s.B} := ⟨w, s.hCout_out w hwC⟩
          refine ⟨.out w', (hmem_C' w').mpr hwC, (hc w').symm,
            fun hEq ↦ hwb (congrArg Subtype.val (ModVertex.out.inj hEq)), q,
            (fun hm ↦ by obtain ⟨t, htEq, -⟩ := hqsub c hm; exact hc t htEq),
            (fun hm ↦ by
              obtain ⟨t, htEq, htp⟩ := hqsub _ hm
              exact hpb ((congrArg Subtype.val (ModVertex.out.inj htEq)) ▸ htp))⟩
        have hlift_avoid_nonout : ∀ a' b' : ModVertex V s.B,
            (∀ t : {t : V // t ∉ s.B}, a' ≠ .out t) →
            (∀ t : {t : V // t ∉ s.B}, b' ≠ .out t) →
            ∃ w ∈ C', w ≠ a' ∧ w ≠ b' ∧
              ∃ p : M.Walk (.out z₀) w, a' ∉ p.support ∧ b' ∉ p.support := by
          intro a' b' ha' hb'
          obtain ⟨p, hpB⟩ := s.hB_out_reach z₀.val z₀.property
          obtain ⟨q, -, hqsub, -⟩ := lift_walk_to_modContractGraph (a_t := s.aT)
            (S_R := s.B \ {s.aT}) p.reverse
            (fun w hw ↦ hpB w (by rwa [Walk.support_reverse, List.mem_reverse] at hw))
          exact ⟨.out u', (hmem_C' u').mpr s.u_mem_cOut, (ha' u').symm, (hb' u').symm, q,
            (fun hm ↦ by obtain ⟨t, htEq, -⟩ := hqsub a' hm; exact ha' t htEq),
            (fun hm ↦ by obtain ⟨t, htEq, -⟩ := hqsub b' hm; exact hb' t htEq)⟩
        cases a with
        | out a₀ =>
          cases b with
          | out b₀ =>
            have hza' : z₀.val ≠ a₀.val := fun hEq ↦ hza (congrArg ModVertex.out (Subtype.ext hEq))
            have hzb' : z₀.val ≠ b₀.val := fun hEq ↦ hzb (congrArg ModVertex.out (Subtype.ext hEq))
            obtain ⟨w, hwC, hwa, hwb, p, hpa, hpb⟩ :=
                hG.noInnerTwoCut a₀.val b₀.val z₀.val hza' hzb'
            rcases walk_prefix_before_set p z₀.property with
                hallB | ⟨x, y, hxB, hyB, hxy, q0, hq0B, hq0sub⟩
            · have hwB : w ∉ s.B := hallB w p.end_mem_support
              have hwCout : w ∈ s.cOut := by
                rw [s.hC_eq, List.mem_append] at hwC
                exact hwC.resolve_right fun hm ↦ hwB (s.hCin_in w hm)
              obtain ⟨q, -, hqsub, -⟩ := lift_walk_to_modContractGraph (a_t := s.aT)
                (S_R := s.B \ {s.aT}) p hallB
              let w' : {t : V // t ∉ s.B} := ⟨w, hwB⟩
              refine ⟨.out w', (hmem_C' w').mpr hwCout,
                fun hEq ↦ hwa (congrArg Subtype.val (ModVertex.out.inj hEq)),
                fun hEq ↦ hwb (congrArg Subtype.val (ModVertex.out.inj hEq)), q,
                (fun hm ↦ by
                  obtain ⟨t, htEq, htp⟩ := hqsub _ hm
                  exact hpa ((congrArg Subtype.val (ModVertex.out.inj htEq)) ▸ htp)),
                (fun hm ↦ by
                  obtain ⟨t, htEq, htp⟩ := hqsub _ hm
                  exact hpb ((congrArg Subtype.val (ModVertex.out.inj htEq)) ▸ htp))⟩
            · obtain ⟨q, -, hqsub, -⟩ := lift_walk_to_modContractGraph (a_t := s.aT)
                (S_R := s.B \ {s.aT}) q0 hq0B
              by_cases hyat : y = s.aT
              · subst hyat
                have hadj : M.Adj (.out ⟨x, hq0B x q0.end_mem_support⟩) .atPt := hxy
                refine ⟨.atPt, hat_C', by simp, by simp, q.concat hadj,
                  (fun hm ↦ by
                    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
                    rcases hm with h1 | h2
                    · obtain ⟨t, htEq, htp⟩ := hqsub _ h1
                      exact hpa (hq0sub _ ((congrArg Subtype.val (ModVertex.out.inj htEq)) ▸ htp))
                    · cases h2),
                  (fun hm ↦ by
                    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
                    rcases hm with h1 | h2
                    · obtain ⟨t, htEq, htp⟩ := hqsub _ h1
                      exact hpb (hq0sub _ ((congrArg Subtype.val (ModVertex.out.inj htEq)) ▸ htp))
                    · cases h2)⟩
              · have hadj : M.Adj (.out ⟨x, hq0B x q0.end_mem_support⟩) .star :=
                  ⟨y, ⟨hyB, hyat⟩, hxy⟩
                refine ⟨.star, hstar_C', by simp, by simp, q.concat hadj,
                  (fun hm ↦ by
                    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
                    rcases hm with h1 | h2
                    · obtain ⟨t, htEq, htp⟩ := hqsub _ h1
                      exact hpa (hq0sub _ ((congrArg Subtype.val (ModVertex.out.inj htEq)) ▸ htp))
                    · cases h2),
                  (fun hm ↦ by
                    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
                    rcases hm with h1 | h2
                    · obtain ⟨t, htEq, htp⟩ := hqsub _ h1
                      exact hpb (hq0sub _ ((congrArg Subtype.val (ModVertex.out.inj htEq)) ▸ htp))
                    · cases h2)⟩
          | atPt =>
            have hza' : z₀.val ≠ a₀.val := fun hEq ↦ hza (congrArg ModVertex.out (Subtype.ext hEq))
            obtain ⟨w, hw, h1, h2, p, hp1, hp2⟩ := hlift_avoid_one .atPt a₀ (by simp) hza'
            exact ⟨w, hw, h2, h1, p, hp2, hp1⟩
          | zL =>
            have hza' : z₀.val ≠ a₀.val := fun hEq ↦ hza (congrArg ModVertex.out (Subtype.ext hEq))
            obtain ⟨w, hw, h1, h2, p, hp1, hp2⟩ := hlift_avoid_one .zL a₀ (by simp) hza'
            exact ⟨w, hw, h2, h1, p, hp2, hp1⟩
          | star =>
            have hza' : z₀.val ≠ a₀.val := fun hEq ↦ hza (congrArg ModVertex.out (Subtype.ext hEq))
            obtain ⟨w, hw, h1, h2, p, hp1, hp2⟩ := hlift_avoid_one .star a₀ (by simp) hza'
            exact ⟨w, hw, h2, h1, p, hp2, hp1⟩
        | atPt =>
          cases b with
          | out b₀ =>
            exact hlift_avoid_one .atPt b₀ (by simp)
              (fun hEq ↦ hzb (congrArg ModVertex.out (Subtype.ext hEq)))
          | _ => exact hlift_avoid_nonout _ _ (by simp) (by simp)
        | zL =>
          cases b with
          | out b₀ =>
            exact hlift_avoid_one .zL b₀ (by simp)
              (fun hEq ↦ hzb (congrArg ModVertex.out (Subtype.ext hEq)))
          | _ => exact hlift_avoid_nonout _ _ (by simp) (by simp)
        | star =>
          cases b with
          | out b₀ =>
            exact hlift_avoid_one .star b₀ (by simp)
              (fun hEq ↦ hzb (congrArg ModVertex.out (Subtype.ext hEq)))
          | _ => exact hlift_avoid_nonout _ _ (by simp) (by simp)
  have hedge : s(ModVertex.out u', (ModVertex.star : ModVertex V s.B)) ∈ cycleEdgeSet C' := by
    have hlen : C'.length = s.cOut.length + 3 := by simp [hC'_eq]
    have hpos : 0 < s.cOut.length := List.length_pos_of_ne_nil s.hCout_ne
    refine ⟨C'.length - 1, by omega, ?_⟩
    have hmod : (C'.length - 1 + 1) % C'.length = 0 := by
      rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
    let pref : List (ModVertex V s.B) :=
      s.cOut.attach.map fun ⟨w, hw⟩ ↦ ModVertex.out ⟨w, s.hCout_out w hw⟩
    have hpref_len : pref.length = s.cOut.length := by simp [pref]
    have hC'_pref : C' = pref ++ [.atPt, .zL, .star] := hC'_eq
    have h0 : C'[0]'(by omega) = .out u' := by
      have h1 : (pref ++ [.atPt, .zL, .star])[0]'(by simp [hpref_len]) =
          pref[0]'(by omega) := List.getElem_append_left (by omega)
      have h2 : C'[0]'(by omega) = (pref ++ [.atPt, .zL, .star])[0]'(by simp [hpref_len]) := by
        simp only [hC'_pref]
      rw [h2, h1]
      simp only [pref, List.getElem_map, List.getElem_attach]
      congr 1; apply Subtype.ext; dsimp only
      rw [← List.head_eq_getElem_zero s.hCout_ne, s.hCout_head]
    have hlast : C'[C'.length - 1]'(by omega) = .star := by
      have h2 : C'[C'.length - 1]'(by omega) =
          (pref ++ [.atPt, .zL, .star])[C'.length - 1]'(by simp [hpref_len, hlen]) := by
        simp only [hC'_pref]
      rw [h2, List.getElem_append_right (by omega)]
      have hidx : C'.length - 1 - pref.length = 2 := by omega
      simp [hidx]
    have hnext : C'[(C'.length - 1 + 1) % C'.length]'(Nat.mod_lt _ houter.cycle.length_pos) =
        .out u' := (list_getElem_eq _ _ hmod).trans h0
    rw [hlast, hnext, Sym2.eq_swap]
  exact ⟨ν', γ', C', ⟨houter, isVertexConnected_two_of_natCard h3 hconn hncut, hno2⟩,
    hC'_eq, hedge⟩

/-- Helper lifting any simple path in `modContractGraph` from `.out u'` to `.atPt` avoiding `.zL`
and `.star` directly to a simple path `P : G.Walk u s.aT` staying in `s.Bᶜ ∪ {s.aT}`. -/
private lemma lift_modPath_to_atPt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (s : OuterBlockDecomp G ν γ C u v)
    (Q1 : (modContractGraph G s.B s.aT (s.B \ {s.aT})).Walk (.out ⟨u, s.u_notMem_B⟩) .atPt)
    (hQ1 : Q1.IsPath) (hzL : .zL ∉ Q1.support) (hstar : .star ∉ Q1.support) :
    ∃ P : G.Walk u s.aT,
      P.IsPath ∧
      (∀ z ∈ P.support, z ≠ s.aT → z ∉ s.B) ∧
      (∀ x : {w : V // w ∉ s.B}, x.val ∈ P.support ↔ ModVertex.out x ∈ Q1.support) := by
  obtain ⟨c, hadj, Qpre, hQpre_path, hat_pre, hsupp_eq, -⟩ :=
    walk_init_last_edge Q1 hQ1 (by simp)
  have hzL_pre : .zL ∉ Qpre.support := fun hm ↦
    hzL (hsupp_eq ▸ List.mem_append_left _ hm)
  have hstar_pre : .star ∉ Qpre.support := fun hm ↦
    hstar (hsupp_eq ▸ List.mem_append_left _ hm)
  cases c with
  | atPt => exact (hat_pre Qpre.end_mem_support).elim
  | zL => exact (hzL_pre Qpre.end_mem_support).elim
  | star => exact (hstar_pre Qpre.end_mem_support).elim
  | out x₀ =>
    have hxat : G.Adj x₀.val s.aT := hadj
    obtain ⟨Ppre, hPpre_path, hPpre_B, hPpre_iff⟩ :=
      project_modContractGraph_walk Qpre hat_pre hzL_pre hstar_pre
    have hPpre_p : Ppre.IsPath := hPpre_path hQpre_path
    refine ⟨Ppre.concat hxat, ?_, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      refine ⟨hPpre_p.support_nodup, List.nodup_singleton _, fun a ha b hb hEq ↦ ?_⟩
      rw [List.mem_singleton.mp hb] at hEq
      exact hPpre_B s.aT (hEq ▸ ha) s.aT_mem_B
    · intro z hz hzat
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      exact hPpre_B z (hz.resolve_right hzat)
    · intro x
      rw [Walk.support_concat, List.mem_append, List.mem_singleton, hsupp_eq, List.mem_append,
        List.mem_singleton, hPpre_iff]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact (x.property (h2 ▸ s.aT_mem_B)).elim
      · rintro (h1 | h2)
        · exact Or.inl h1
        · cases h2

/-- **Case 2 lifting (branch `.zL ∈ Q.support`)**: because `.zL` has degree $2$ with neighbors
`.atPt` and `.star`, any simple path `Q` from `.out u'` to `.star` passing through `.zL` ends
with `.atPt — .zL — .star` and lifts to a simple path `P : G.Walk u s.aT` staying outside `s.B`
except at `s.aT`. -/
theorem modContractGraph_lift_via_zL {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (s : OuterBlockDecomp G ν γ C u v)
    (Q : (modContractGraph G s.B s.aT (s.B \ {s.aT})).Walk (.out ⟨u, s.u_notMem_B⟩) .star)
    (hQ : Q.IsPath) (hzL : .zL ∈ Q.support) :
    .atPt ∈ Q.support ∧
    ∃ P : G.Walk u s.aT,
      P.IsPath ∧
      (∀ z ∈ P.support, z ≠ s.aT → z ∉ s.B) ∧
      (∀ x : {w : V // w ∉ s.B}, x.val ∈ P.support ↔ ModVertex.out x ∈ Q.support) := by
  classical
  let QpreZ := Q.takeUntil .zL hzL
  let QsufZ := Q.dropUntil .zL hzL
  have hQpreZ_path : QpreZ.IsPath := hQ.takeUntil hzL
  have hQsufZ_path : QsufZ.IsPath := hQ.dropUntil hzL
  obtain ⟨c1, hc1zL, Q1, hQ1_path, hzL_Q1, hsupp_preZ, -⟩ :=
    walk_init_last_edge QpreZ hQpreZ_path (by simp)
  have hstar_not_preZ : .star ∉ QpreZ.support := fun hm ↦ by
    have hEq := mem_takeUntil_notMem_dropUntil hQ hzL hm QsufZ.end_mem_support
    cases hEq
  have hc1_eq : c1 = .atPt := by
    cases c1 with
    | atPt => rfl
    | zL => exact (hzL_Q1 Q1.end_mem_support).elim
    | star => exact (hstar_not_preZ (hsupp_preZ ▸ List.mem_append_left _ Q1.end_mem_support)).elim
    | out y => exact (modContractGraph_not_adj_out_zL hc1zL).elim
  subst hc1_eq
  have hQsufZ_supp : QsufZ.support = [.zL, .star] := by
    cases h : QsufZ with
    | @cons a c2 b hadj r =>
      have hc2_eq : c2 = .star := by
        cases c2 with
        | star => rfl
        | zL => exact hadj.elim
        | out y => exact (modContractGraph_not_adj_out_zL hadj.symm).elim
        | atPt =>
          exfalso
          have hat_pre : .atPt ∈ QpreZ.support :=
            hsupp_preZ ▸ List.mem_append_left _ Q1.end_mem_support
          have hat_suf : .atPt ∈ QsufZ.support := by
            rw [h, Walk.support_cons, List.mem_cons]
            exact Or.inr r.start_mem_support
          have hEq := mem_takeUntil_notMem_dropUntil hQ hzL hat_pre hat_suf
          cases hEq
      subst hc2_eq
      cases hr : r with
      | nil => simp [Walk.support_cons, Walk.support_nil]
      | cons hadj' r' =>
        exfalso
        rw [h, hr] at hQsufZ_path
        have h1 := (Walk.cons_isPath_iff hadj _).mp hQsufZ_path
        have h2 := (Walk.cons_isPath_iff hadj' r').mp h1.1
        exact h2.2 r'.end_mem_support
  have hstar_Q1 : .star ∉ Q1.support := fun hm ↦
    hstar_not_preZ (hsupp_preZ ▸ List.mem_append_left _ hm)
  obtain ⟨P, hP_path, hP_B, hP_iff⟩ := lift_modPath_to_atPt s Q1 hQ1_path hzL_Q1 hstar_Q1
  have hat_in_Q : .atPt ∈ Q.support :=
    Q.support_takeUntil_subset_support hzL
      (hsupp_preZ ▸ List.mem_append_left _ Q1.end_mem_support)
  refine ⟨hat_in_Q, P, hP_path, hP_B, fun x ↦ ?_⟩
  rw [hP_iff]
  have hQ_supp : Q.support = QpreZ.support ++ QsufZ.support.tail := by
    rw [← Walk.support_append, Walk.take_spec]
  rw [hQ_supp, hsupp_preZ, hQsufZ_supp]
  simp

/-- **Case 2 lifting (branch `.atPt ∈ Q.support`, `.zL ∉ Q.support`)**: by `s.hNoExt` and planarity
(`exists_mem_support_of_alternating`), a simple path `Q` avoiding `.zL` cannot re-enter `.out _`
after visiting `.atPt`; hence `Q` takes the direct edge `.atPt — .star` and lifts to a simple path
`P : G.Walk u s.aT` staying outside `s.B` except at `s.aT`. -/
theorem modContractGraph_lift_via_atPt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v)
    (Q : (modContractGraph G s.B s.aT (s.B \ {s.aT})).Walk (.out ⟨u, s.u_notMem_B⟩) .star)
    (hQ : Q.IsPath) (hzL : .zL ∉ Q.support) (hat : .atPt ∈ Q.support) :
    ∃ P : G.Walk u s.aT,
      P.IsPath ∧
      (∀ z ∈ P.support, z ≠ s.aT → z ∉ s.B) ∧
      (∀ x : {w : V // w ∉ s.B}, x.val ∈ P.support ↔ ModVertex.out x ∈ Q.support) := by
  classical
  let Q1 := Q.takeUntil .atPt hat
  let Q2 := Q.dropUntil .atPt hat
  have hQ1_path : Q1.IsPath := hQ.takeUntil hat
  have hQ2_path : Q2.IsPath := hQ.dropUntil hat
  have hzL1 : .zL ∉ Q1.support := fun hm ↦ hzL (Q.support_takeUntil_subset_support hat hm)
  have hzL2 : .zL ∉ Q2.support := fun hm ↦ hzL (Q.support_dropUntil_subset_support hat hm)
  have hstar1 : .star ∉ Q1.support := fun hm ↦ by
    have hEq := mem_takeUntil_notMem_dropUntil hQ hat hm Q2.end_mem_support
    cases hEq
  obtain ⟨P1, hP1_path, hP1_B, hP1_iff⟩ := lift_modPath_to_atPt s Q1 hQ1_path hzL1 hstar1
  have hQ2_len : Q2.length = 1 := by
    by_contra hne1
    have h2 : 2 ≤ Q2.length := by
      cases h : Q2 with
      | cons _ r =>
        cases r with
        | nil => simp [h] at hne1
        | cons _ _ => simp
    cases hQ2_eq : Q2 with
    | @cons a c2 b hfirst Q2rest =>
      rw [hQ2_eq] at hQ2_path hzL2 h2
      have ⟨hQ2rest_path, hat_rest⟩ := (Walk.cons_isPath_iff hfirst Q2rest).mp hQ2_path
      have hzL_rest : .zL ∉ Q2rest.support := fun hm ↦
        hzL2 (by rw [Walk.support_cons, List.mem_cons]; exact Or.inr hm)
      cases c2 with
      | atPt => exact hfirst.elim
      | zL => exact (hzL_rest Q2rest.start_mem_support).elim
      | star =>
        cases hr : Q2rest with
        | nil => simp [hr] at h2
        | cons hadj' r' =>
          rw [hr] at hQ2rest_path
          exact ((Walk.cons_isPath_iff hadj' r').mp hQ2rest_path).2 r'.end_mem_support
      | out y1 =>
        obtain ⟨c3, hlast, Q2mid, hQ2mid_path, hstar_mid, hsupp_rest, -⟩ :=
          walk_init_last_edge Q2rest hQ2rest_path (by simp)
        have hat_mid : .atPt ∉ Q2mid.support := fun hm ↦
          hat_rest (hsupp_rest ▸ List.mem_append_left _ hm)
        have hzL_mid : .zL ∉ Q2mid.support := fun hm ↦
          hzL_rest (hsupp_rest ▸ List.mem_append_left _ hm)
        cases c3 with
        | atPt => exact (hat_mid Q2mid.end_mem_support).elim
        | zL => exact (hzL_mid Q2mid.end_mem_support).elim
        | star => exact (hstar_mid Q2mid.end_mem_support).elim
        | out y2 =>
          obtain ⟨r, hrSR, hy2r⟩ := hlast
          have hrB : r ∈ s.B := hrSR.1
          have hrat : r ≠ s.aT := hrSR.2
          have hr_pBot : r ∈ s.pBot.support := s.adj_out_mem_pBot hG y2.val y2.property r hrB hy2r
          have hat_y1 : G.Adj s.aT y1.val := hfirst
          obtain ⟨P2mid, hP2mid_p, hP2mid_B, hP2mid_iff⟩ :=
            project_modContractGraph_walk Q2mid hat_mid hzL_mid hstar_mid
          have hP2mid_path : P2mid.IsPath := hP2mid_p hQ2mid_path
          let P2_1 : G.Walk y1.val r := P2mid.concat hy2r
          have hP2_1_path : P2_1.IsPath := by
            rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
            refine ⟨hP2mid_path.support_nodup, List.nodup_singleton _, fun z hz b0 hb0 hEq ↦ ?_⟩
            rw [List.mem_singleton.mp hb0] at hEq
            exact hP2mid_B r (hEq ▸ hz) hrB
          let P2 : G.Walk s.aT r := Walk.cons hat_y1 P2_1
          have hP2_path : P2.IsPath := by
            refine (Walk.cons_isPath_iff hat_y1 P2_1).mpr ⟨hP2_1_path, fun hm ↦ ?_⟩
            rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
            rcases hm with h1 | h2
            · exact hP2mid_B s.aT h1 s.aT_mem_B
            · exact hrat h2.symm
          have hP2_len : 2 ≤ P2.length := by
            simp only [P2, P2_1, Walk.length_cons, Walk.length_concat]; omega
          have hP2_int : ∀ z ∈ P2.support, z ≠ s.aT → z ≠ r → z ∈ P2mid.support := by
            intro z hz hzat hzr
            rw [Walk.support_cons, List.mem_cons] at hz
            have hz1 := hz.resolve_left hzat
            rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz1
            exact hz1.resolve_right hzr
          have hP1_disj_mid : ∀ z ∈ P2mid.support, z ∉ P1.support := by
            intro z hz hzP1
            have hzB : z ∉ s.B := hP2mid_B z hz
            have hzQ1 : ModVertex.out ⟨z, hzB⟩ ∈ Q1.support := (hP1_iff ⟨z, hzB⟩).mp hzP1
            have hzQ2 : ModVertex.out ⟨z, hzB⟩ ∈ Q2.support := by
              rw [hQ2_eq, Walk.support_cons, List.mem_cons]
              right
              rw [hsupp_rest]
              exact List.mem_append_left _ ((hP2mid_iff ⟨z, hzB⟩).mp hz)
            have hEq := mem_takeUntil_notMem_dropUntil hQ hat hzQ1 hzQ2
            cases hEq
          have hexA : ∃ a ∈ s.A, a ∈ P2.support := by
            by_contra hno; push Not at hno
            exact s.hNoExt s.aT s.aT_mem_B r hrB P2 hP2_path hP2_len hno
              fun z hz hzat hzr ↦ hP2mid_B z (hP2_int z hz hzat hzr)
          obtain ⟨a, haA, haP2⟩ := hexA
          have haCout : a ∈ s.cOut := s.hA_sub a haA
          have haB : a ∉ s.B := s.hCout_out a haCout
          have ha_ne_at : a ≠ s.aT := fun hEq ↦ haB (hEq ▸ s.aT_mem_B)
          have ha_ne_r : a ≠ r := fun hEq ↦ haB (hEq ▸ hrB)
          have ha_ne_u : a ≠ u := fun hEq ↦
            hP1_disj_mid a (hP2_int a haP2 ha_ne_at ha_ne_r) (hEq ▸ P1.start_mem_support)
          obtain ⟨j, hj, haj⟩ := List.mem_iff_getElem.mp haCout
          have hj_pos : 0 < j := by
            by_contra hle
            have hj0 : j = 0 := by omega
            subst hj0
            rw [← List.head_eq_getElem_zero s.hCout_ne, s.hCout_head] at haj
            exact ha_ne_u haj.symm
          have hC_len : C.length = s.cOut.length + s.cIn.length := by simp [s.hC_eq]
          have hCin_len : 2 ≤ s.cIn.length := s.two_le_cIn_length
          let W2 : G.Walk a v := (P2.dropUntil a haP2).append (s.pBot.dropUntil r hr_pBot)
          have hC0 : C[0]'(by omega) = u := by
            simp only [s.hC_eq]
            rw [List.getElem_append_left (by omega), ← List.head_eq_getElem_zero s.hCout_ne,
              s.hCout_head]
          have hCj : C[j]'(by omega) = a := by
            simp only [s.hC_eq, List.getElem_append_left hj, haj]
          have hCat : C[s.cOut.length]'(by omega) = s.aT := by
            simp only [s.hC_eq, List.getElem_append_right (le_refl _), Nat.sub_self]
            rw [← List.head_eq_getElem_zero s.hCin_ne, s.hCin_head]
          have hCv : C[C.length - 1]'(by omega) = v := by
            rw [← List.getLast_eq_getElem (fun h0 ↦ by simp [h0] at hC_len; omega)]
            simp only [s.hC_eq, List.getLast_append_of_ne_nil _ s.hCin_ne, s.hCin_last]
          obtain ⟨w, hw1, hw2⟩ := hG.outer.exists_mem_support_of_alternating
            (i := 0) (j := j) (k := s.cOut.length) (l := C.length - 1)
            hj_pos hj (by omega) (by omega)
            (P1.copy hC0.symm hCat.symm) (W2.copy hCj.symm hCv.symm)
          rw [Walk.support_copy] at hw1 hw2
          have hw_ne_at : w ≠ s.aT := by
            intro hEq
            subst hEq
            rcases (Walk.mem_support_append_iff _ _).mp hw2 with hL | hR
            · have := mem_takeUntil_notMem_dropUntil hP2_path haP2
                (P2.takeUntil a haP2).start_mem_support hL
              exact ha_ne_at this.symm
            · have := mem_takeUntil_notMem_dropUntil s.hpBot hr_pBot
                (s.pBot.takeUntil r hr_pBot).start_mem_support hR
              exact hrat this.symm
          have hwB : w ∉ s.B := hP1_B w hw1 hw_ne_at
          rcases (Walk.mem_support_append_iff _ _).mp hw2 with hL | hR
          · have hwP2 : w ∈ P2.support := P2.support_dropUntil_subset_support haP2 hL
            have hw_ne_r : w ≠ r := fun hEq ↦ hwB (hEq ▸ hrB)
            exact hP1_disj_mid w (hP2_int w hwP2 hw_ne_at hw_ne_r) hw1
          · exact hwB (s.hpBot_sub w (s.pBot.support_dropUntil_subset_support hr_pBot hR))
  have hQ2_supp : Q2.support = [.atPt, .star] := by
    cases h : Q2 with
    | cons _ r =>
      cases r with
      | nil => simp
      | cons _ _ => simp [h] at hQ2_len
  refine ⟨P1, hP1_path, hP1_B, fun x ↦ ?_⟩
  rw [hP1_iff]
  have hQ_supp : Q.support = Q1.support ++ Q2.support.tail := by
    rw [← Walk.support_append, Walk.take_spec]
  rw [hQ_supp, hQ2_supp]
  simp

/-- **Case 2 lifting (branch `.atPt ∉ Q.support`, `.zL ∉ Q.support`)**: any simple path `Q` from
`.out u'` to `.star` avoiding `.atPt`, `.zL`, and the outer edge `s(.out u', .star)` lifts to a
simple path `P : G.Walk u r` ending on `s.pBot \ {s.aT, v}` whose vertices other than `r` all
lie outside `s.B`. -/
theorem modContractGraph_lift_avoiding_atPt_zL {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (hG : IsCircuitGraph G ν γ C) (s : OuterBlockDecomp G ν γ C u v)
    (Q : (modContractGraph G s.B s.aT (s.B \ {s.aT})).Walk (.out ⟨u, s.u_notMem_B⟩) .star)
    (hQ : Q.IsPath) (hzL : .zL ∉ Q.support) (hat : .atPt ∉ Q.support)
    (hnoE : s(ModVertex.out ⟨u, s.u_notMem_B⟩, (ModVertex.star : ModVertex V s.B)) ∉ Q.edges) :
    ∃ (r : V) (P : G.Walk u r),
      r ∈ s.pBot.support ∧ r ∈ s.B ∧ r ≠ s.aT ∧ r ≠ v ∧
      P.IsPath ∧
      (∀ z ∈ P.support, z ≠ r → z ∉ s.B) ∧
      (∀ x : {w : V // w ∉ s.B}, x.val ∈ P.support ↔ ModVertex.out x ∈ Q.support) := by
  obtain ⟨c, hadj, Qpre, hQpre_path, hstar_pre, hsupp_eq, hedges_eq⟩ :=
    walk_init_last_edge Q hQ (by simp)
  have hat_pre : .atPt ∉ Qpre.support := fun hm ↦
    hat (hsupp_eq ▸ List.mem_append_left _ hm)
  have hzL_pre : .zL ∉ Qpre.support := fun hm ↦
    hzL (hsupp_eq ▸ List.mem_append_left _ hm)
  cases c with
  | atPt => exact (hat_pre Qpre.end_mem_support).elim
  | zL => exact (hzL_pre Qpre.end_mem_support).elim
  | star => exact (hstar_pre Qpre.end_mem_support).elim
  | out x₀ =>
    have hx₀_ne_u : x₀.val ≠ u := fun hEq ↦ by
      apply hnoE
      rw [hedges_eq, List.mem_append, List.mem_singleton]
      right
      have : x₀ = ⟨u, s.u_notMem_B⟩ := Subtype.ext hEq
      rw [this]
    obtain ⟨r, hrSR, hxr⟩ := hadj
    have hrB : r ∈ s.B := hrSR.1
    have hrat : r ≠ s.aT := hrSR.2
    have hrv : r ≠ v := fun hEq ↦ hx₀_ne_u (s.hv_out_adj x₀.val x₀.property (hEq ▸ hxr))
    have hr_pBot : r ∈ s.pBot.support := s.adj_out_mem_pBot hG x₀.val x₀.property r hrB hxr
    obtain ⟨Ppre, hPpre_p, hPpre_B, hPpre_iff⟩ :=
      project_modContractGraph_walk Qpre hat_pre hzL_pre hstar_pre
    have hPpre_path : Ppre.IsPath := hPpre_p hQpre_path
    refine ⟨r, Ppre.concat hxr, hr_pBot, hrB, hrat, hrv, ?_, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
      refine ⟨hPpre_path.support_nodup, List.nodup_singleton _, fun a ha b hb hEq ↦ ?_⟩
      rw [List.mem_singleton.mp hb] at hEq
      exact hPpre_B r (hEq ▸ ha) hrB
    · intro z hz hzr
      rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hz
      exact hPpre_B z (hz.resolve_right hzr)
    · intro x
      rw [Walk.support_concat, List.mem_append, List.mem_singleton, hsupp_eq, List.mem_append,
        List.mem_singleton, hPpre_iff]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact (x.property (h2 ▸ hrB)).elim
      · rintro (h1 | h2)
        · exact Or.inl h1
        · cases h2

/-- **Forward embedding for `p0 ≤ q0`**: any simple path `P : G.Walk u s.aT` staying in
`s.Bᶜ ∪ {s.aT}` embeds into `modContractGraph` as a simple path `Q : M.Walk (.out u') .star`
avoiding `.zL` and the outer edge `s(.out u', .star)`, visiting the same `.out _` vertices. -/
theorem modContractGraph_embed_to_atPt {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃x y : V⦄, G.Adj x y → _root_.Path (ν x) (ν y)} {C : List V} {u v : V}
    (s : OuterBlockDecomp G ν γ C u v) (P : G.Walk u s.aT)
    (hP : P.IsPath) (hP_B : ∀ z ∈ P.support, z ≠ s.aT → z ∉ s.B) :
    ∃ Q : (modContractGraph G s.B s.aT (s.B \ {s.aT})).Walk (.out ⟨u, s.u_notMem_B⟩) .star,
      Q.IsPath ∧ .zL ∉ Q.support ∧
      s(ModVertex.out ⟨u, s.u_notMem_B⟩, (ModVertex.star : ModVertex V s.B)) ∉ Q.edges ∧
      (∀ x : {w : V // w ∉ s.B}, ModVertex.out x ∈ Q.support ↔ x.val ∈ P.support) := by
  have hu_ne_at : u ≠ s.aT := fun hEq ↦ s.u_notMem_B (Eq.mpr (congrArg (· ∈ s.B) hEq) s.aT_mem_B)
  obtain ⟨x₀, hxat, Ppre, hPpre_path, hat_pre, hsupp_eq, -⟩ :=
    walk_init_last_edge P hP hu_ne_at
  have hPpre_B : ∀ z ∈ Ppre.support, z ∉ s.B := fun z hz ↦
    hP_B z (hsupp_eq ▸ List.mem_append_left _ hz) (fun hEq ↦ hat_pre (hEq ▸ hz))
  obtain ⟨Qpre, hQpre_p, hQpre_sub, hQpre_iff⟩ :=
    lift_walk_to_modContractGraph (a_t := s.aT) (S_R := s.B \ {s.aT}) Ppre hPpre_B
  have hQpre_path : Qpre.IsPath := hQpre_p hPpre_path
  have hadj1 : (modContractGraph G s.B s.aT (s.B \ {s.aT})).Adj
      (.out ⟨x₀, hPpre_B x₀ Ppre.end_mem_support⟩) .atPt := hxat
  let Q1 := Qpre.concat hadj1
  have hQ1_path : Q1.IsPath := by
    rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
    refine ⟨hQpre_path.support_nodup, List.nodup_singleton _, fun a ha b hb hEq ↦ ?_⟩
    rw [List.mem_singleton.mp hb] at hEq
    obtain ⟨t, ht, -⟩ := hQpre_sub .atPt (hEq ▸ ha)
    cases ht
  let Q := Q1.concat modContractGraph_adj_atPt_star
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · rw [Walk.isPath_def, Walk.support_concat, List.nodup_append]
    refine ⟨hQ1_path.support_nodup, List.nodup_singleton _, fun a ha b hb hEq ↦ ?_⟩
    rw [List.mem_singleton.mp hb] at hEq
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at ha
    rcases ha with h1 | h2
    · obtain ⟨t, ht, -⟩ := hQpre_sub .star (hEq ▸ h1)
      cases ht
    · rw [h2] at hEq; cases hEq
  · intro hm
    rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hm
    rcases hm with h1 | h2
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at h1
      rcases h1 with h1' | h2'
      · obtain ⟨t, ht, -⟩ := hQpre_sub .zL h1'; cases ht
      · cases h2'
    · cases h2
  · intro hm
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at hm
    rcases hm with h1 | h2
    · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton] at h1
      rcases h1 with h1' | h2'
      · have hstar_mem : (ModVertex.star : ModVertex V s.B) ∈ Qpre.support :=
          Walk.fst_mem_support_of_mem_edges _ (by rw [Sym2.eq_swap]; exact h1')
        obtain ⟨t, ht, -⟩ := hQpre_sub .star hstar_mem; cases ht
      · rw [Sym2.eq_iff] at h2'
        rcases h2' with ⟨-, h⟩ | ⟨h, -⟩ <;> cases h
    · rw [Sym2.eq_iff] at h2
      rcases h2 with ⟨h, -⟩ | ⟨h, -⟩ <;> cases h
  · intro x
    rw [Walk.support_concat, List.mem_append, List.mem_singleton,
      Walk.support_concat, List.mem_append, List.mem_singleton, hQpre_iff,
      hsupp_eq, List.mem_append, List.mem_singleton]
    constructor
    · rintro ((h1 | h2) | h3)
      · exact Or.inl h1
      · cases h2
      · cases h3
    · rintro (h1 | h2)
      · exact Or.inl (Or.inl h1)
      · exact (x.property (h2 ▸ s.aT_mem_B)).elim

end ModContractCircuit

end ChenYuPlanar

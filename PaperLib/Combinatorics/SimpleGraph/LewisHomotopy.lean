module

public import PaperLib.Combinatorics.SimpleGraph.CoTreeBridge
public import PaperLib.Topology.SurfaceMappingClass.WalkHomotopy

/-!
# Lewis Walk Homotopy, Cyclic Reduction, and Fundamental Groups of Graphs

Under standard Lean axioms, combinatorial homotopy theory for $1$-dimensional graph complexes
following Lewis's
walk-reduction framework: backtrack extensions and admissible sequences, canonical stack reduction,
unique cyclically reduced decomposition and essential length in $\pi_1(G, \emptyset, x)$,
Lewis normal subgroups and quotient presentations
$\pi_1(G, \emptyset, x) / N_i(G, x) \cong \pi_1(G, \mathcal{C}_{\le i}, x)$, the co-tree
free-group isomorphism $\pi_1(G, \emptyset, x) \cong F(E(G) \setminus E(T))$, and basepoint cost.

## Main declarations

- Backtrack extensions and unique reduction: `Walk.Extends`, `Walk.extends_def`,
  `Walk.relHomotopic_of_extends`, `Walk.AdmissibleSeq`, `Walk.admissibleSeq_def`,
  `Walk.relHomotopic_false_iff_exists_admissibleSeq`, `Walk.IsReduced`, `Walk.isReduced_nil`,
  `Walk.isReduced_iff_not_extends`, `Walk.reduce`, `Walk.reduce_relHomotopic`,
  `Walk.isReduced_reduce`, `Walk.length_reduce_le`, `Walk.reduce_eq_self_of_isReduced`,
  `Walk.reduce_eq_of_relHomotopic`, `Walk.eq_reduce_of_isReduced_of_relHomotopic`,
  `Walk.length_reduce_lt_of_not_isReduced`.
- Cyclic reduction and essential length: `Walk.IsCyclicallyReduced`, `Walk.isCyclicallyReduced_nil`,
  `Walk.isCyclicallyReduced_iff`, `Walk.IsCycle.isCyclicallyReduced`,
  `Walk.existsUnique_cyclicallyReduced_decomp`, `Walk.cyclicallyReducedVertex`,
  `Walk.cyclicallyReducedStem`, `Walk.cyclicallyReducedCore`,
  `RelFundamentalGroup.essentialLength`, `RelFundamentalGroup.essentialLength_one`,
  `RelFundamentalGroup.essentialLength_inv`, `RelFundamentalGroup.essentialLength_conj`,
  `RelFundamentalGroup.essentialLength_mk_le`,
  `RelFundamentalGroup.essentialLength_mk_of_isCyclicallyReduced`,
  `RelFundamentalGroup.essentialLength_ne_one`.
- Lewis normal subgroups and quotients: `SimpleGraph.lewisSubgroup`,
  `SimpleGraph.instNormalLewisSubgroup`, `SimpleGraph.lewisSubgroup_mono`,
  `SimpleGraph.lewisSubgroup_eq_bot_of_le_two`, `SimpleGraph.lewisSubgroup_eq_normalClosure_cycles`,
  `SimpleGraph.lewisSubgroup_eq_top_iff_isRelSimplyConnected`,
  `SimpleGraph.lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le`,
  `SimpleGraph.relFundamentalGroupQuotientEquiv`.
- Co-tree free-group isomorphism: `SimpleGraph.IsTree.isRelSimplyConnected_false`,
  `RelFundamentalGroup.coTreeMulEquiv`, `RelFundamentalGroup.nonempty_mulEquiv_freeGroup_fin`.
- Basepoint cost and witnesses: `Walk.baseCost`, `Walk.baseCost_nil`, `Walk.baseCost_cons`,
  `Walk.baseCost_append`, `Walk.baseCost_eq_zero_iff`, `Walk.baseCost_replace_middle`,
  `SimpleGraph.lewis_witness_completeThree`, `SimpleGraph.lewis_witness_cycleFour`,
  `SimpleGraph.lewis_witness_pathThree`.
-/

public section

namespace SimpleGraph

/-! ### 1. Backtrack Extensions, Admissible Sequences, and Unique Reduction -/

section WalkReduction

variable {V : Type*} {G : SimpleGraph V}

/-- `q` is a single-backtrack extension of `p` if `q` inserts `x → y → x` inside `p`. -/
@[expose] def Walk.Extends {u v : V} (q p : G.Walk u v) : Prop :=
  ∃ (x y : V) (p₁ : G.Walk u x) (h : G.Adj x y) (p₂ : G.Walk x v),
    p = p₁.append p₂ ∧ q = p₁.append (.cons h (.cons h.symm p₂))

/-- Definitional unfolding of `Walk.Extends`. -/
theorem Walk.extends_def {u v : V} (q p : G.Walk u v) :
    q.Extends p ↔ ∃ (x y : V) (p₁ : G.Walk u x) (h : G.Adj x y) (p₂ : G.Walk x v),
      p = p₁.append p₂ ∧ q = p₁.append (.cons h (.cons h.symm p₂)) := Iff.rfl

/-- A single-backtrack extension adds `2` to walk length. -/
theorem Walk.Extends.length_eq {u v : V} {q p : G.Walk u v} (h : q.Extends p) :
    q.length = p.length + 2 := by
  obtain ⟨_, _, p₁, _, p₂, rfl, rfl⟩ := h; simp [Walk.length_append]; omega

/-- Prepending a walk preserves `Walk.Extends`. -/
theorem Walk.Extends.append_left {s u v : V} (r : G.Walk s u) {q p : G.Walk u v}
    (h : q.Extends p) : (r.append q).Extends (r.append p) := by
  obtain ⟨x, y, p₁, hadj, p₂, rfl, rfl⟩ := h
  exact ⟨x, y, r.append p₁, hadj, p₂, Walk.append_assoc r p₁ p₂,
    Walk.append_assoc r p₁ (.cons hadj (.cons hadj.symm p₂))⟩

/-- Appending a walk on the right preserves `Walk.Extends`. -/
theorem Walk.Extends.append_right {u v t : V} {q p : G.Walk u v} (h : q.Extends p)
    (r : G.Walk v t) : (q.append r).Extends (p.append r) := by
  obtain ⟨x, y, p₁, hadj, p₂, rfl, rfl⟩ := h
  refine ⟨x, y, p₁, hadj, p₂.append r, (Walk.append_assoc p₁ p₂ r).symm, ?_⟩
  rw [← Walk.append_assoc p₁ _ r, Walk.cons_append, Walk.cons_append]

/-- Reversing walks preserves `Walk.Extends`. -/
theorem Walk.Extends.reverse {u v : V} {q p : G.Walk u v} (h : q.Extends p) :
    q.reverse.Extends p.reverse := by
  obtain ⟨x, y, p₁, hadj, p₂, rfl, rfl⟩ := h
  exact ⟨x, y, p₂.reverse, hadj, p₁.reverse, Walk.reverse_append p₁ p₂,
    by simp [← Walk.append_assoc]⟩

/-- Any single-backtrack extension is homotopic to the original walk in the $1$-skeleton. -/
theorem Walk.relHomotopic_of_extends {u v : V} {q p : G.Walk u v} (h : q.Extends p) :
    q.RelHomotopic (fun _ ↦ False) p := by
  obtain ⟨_, _, p₁, hadj, p₂, rfl, rfl⟩ := h; exact Walk.RelHomotopic.cancel_backtrack p₁ hadj p₂

/-- An admissible sequence of walks: consecutive walks differ by a single backtrack step. -/
@[expose] def Walk.AdmissibleSeq {u v : V} (L : List (G.Walk u v)) : Prop :=
  L.IsChain (fun a b ↦ a.Extends b ∨ b.Extends a)

/-- Definitional characterization of `Walk.AdmissibleSeq`. -/
theorem Walk.admissibleSeq_def {u v : V} (L : List (G.Walk u v)) :
    Walk.AdmissibleSeq L ↔ L.IsChain (fun a b ↦ a.Extends b ∨ b.Extends a) := Iff.rfl

private lemma admissibleSeq_append_tail {u v : V} {w : G.Walk u v} :
    ∀ {L₁ t₂ : List (G.Walk u v)}, Walk.AdmissibleSeq L₁ → Walk.AdmissibleSeq (w :: t₂) →
      L₁.getLast? = some w → Walk.AdmissibleSeq (L₁ ++ t₂)
  | [], _, _, _, h => by simp at h
  | [_], _, _, h₂, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h; subst h; simpa using h₂
  | _ :: _ :: s, t₂, h₁, h₂, h => by
    rw [Walk.admissibleSeq_def, List.isChain_cons_cons] at h₁
    have ih := admissibleSeq_append_tail h₁.2 h₂ (by simpa using h)
    rw [List.cons_append, Walk.admissibleSeq_def]
    cases s with
    | nil => cases t₂ <;> exact List.isChain_cons_cons.mpr ⟨h₁.1, ih⟩
    | cons _ _ => exact List.isChain_cons_cons.mpr ⟨h₁.1, ih⟩

/-- Equivalence between walk homotopy in the faceless $1$-skeleton and Lewis admissible
sequences. -/
theorem Walk.relHomotopic_false_iff_exists_admissibleSeq {u v : V} (w₁ w₂ : G.Walk u v) :
    w₁.RelHomotopic (fun _ ↦ False) w₂ ↔
      ∃ L : List (G.Walk u v),
        Walk.AdmissibleSeq L ∧ L.head? = some w₁ ∧ L.getLast? = some w₂ := by
  constructor
  · intro h; induction h with
    | refl w => exact ⟨[w], List.isChain_singleton w, rfl, rfl⟩
    | symm _ ih =>
      obtain ⟨L, hL, hh, hl⟩ := ih
      refine ⟨L.reverse, ?_, by simpa [List.head?_reverse] using hl,
        by simpa [List.getLast?_reverse] using hh⟩
      rw [Walk.admissibleSeq_def, List.isChain_reverse]; exact hL.imp fun _ _ h ↦ h.symm
    | @trans a b c _ _ ih₁ ih₂ =>
      obtain ⟨L₁, hL₁, hh₁, hl₁⟩ := ih₁; obtain ⟨L₂, hL₂, hh₂, hl₂⟩ := ih₂
      match L₂ with
      | [] => simp at hh₂
      | d :: t₂ =>
        obtain rfl : d = b := Option.some.inj (by simpa using hh₂)
        refine ⟨L₁ ++ t₂, admissibleSeq_append_tail hL₁ hL₂ hl₁, ?_, ?_⟩
        · cases L₁ with | nil => simp at hl₁ | cons _ _ => simpa using hh₁
        · match t₂ with
          | [] => obtain rfl : d = c := Option.some.inj (by simpa using hl₂); simpa using hl₁
          | e :: t₂' =>
            simpa [List.getLast?_append_of_ne_nil _ (by simp : (e :: t₂') ≠ [])] using hl₂
    | cancel_backtrack p hadj q =>
      exact ⟨[p.append (.cons hadj (.cons hadj.symm q)), p.append q],
        List.isChain_pair.mpr (Or.inl ⟨_, _, p, hadj, q, rfl, rfl⟩), rfl, rfl⟩
    | cell _ hc _ => exact hc.elim
  · rintro ⟨L, hL, hhead, hlast⟩; induction L generalizing w₁ with
    | nil => simp at hhead
    | cons a t ih =>
      obtain rfl : a = w₁ := Option.some.inj (by simpa using hhead)
      match t with
      | [] => obtain rfl : a = w₂ := Option.some.inj (by simpa using hlast); exact .refl _
      | b :: _ =>
        rw [Walk.admissibleSeq_def, List.isChain_cons_cons] at hL
        exact (hL.1.elim Walk.relHomotopic_of_extends fun h ↦
          (Walk.relHomotopic_of_extends h).symm).trans (ih b hL.2 rfl hlast)

/-- A walk is *reduced* if it admits no single-backtrack extension. -/
@[expose] def Walk.IsReduced {u v : V} (p : G.Walk u v) : Prop := ¬∃ q, p.Extends q

/-- Characterization of `Walk.IsReduced` as absence of backtrack extensions. -/
theorem Walk.isReduced_iff_not_extends {u v : V} (p : G.Walk u v) :
    p.IsReduced ↔ ¬∃ q, p.Extends q := Iff.rfl

/-- Every trivial walk is reduced. -/
@[simp] theorem Walk.isReduced_nil (u : V) : (Walk.nil : G.Walk u u).IsReduced := by
  rintro ⟨q, h⟩; have := h.length_eq; simp at this

/-- Every single-edge walk is reduced. -/
@[simp] theorem Walk.isReduced_cons_nil {u v : V} (h : G.Adj u v) :
    (Walk.cons h .nil).IsReduced := by rintro ⟨q, hq⟩; have := hq.length_eq; simp at this

private lemma walk_cons_inj {u v w : V} {h₁ h₂ : G.Adj u v} {p₁ p₂ : G.Walk v w}
    (heq : Walk.cons h₁ p₁ = Walk.cons h₂ p₂) : p₁ = p₂ := by cases heq; rfl

/-- Characterization of `Walk.IsReduced` on a two-step prefix `u → v → w`. -/
theorem Walk.isReduced_cons_cons_iff {u v w z : V} (h₁ : G.Adj u v) (h₂ : G.Adj v w)
    (p : G.Walk w z) :
    (Walk.cons h₁ (.cons h₂ p)).IsReduced ↔ u ≠ w ∧ (Walk.cons h₂ p).IsReduced := by
  constructor
  · intro hr; refine ⟨fun heq ↦ by subst heq; exact hr ⟨p, u, v, .nil, h₁, p, rfl, rfl⟩, ?_⟩
    rintro ⟨_, x, y, p₁, hadj, p₂, rfl, hq⟩
    exact hr ⟨(Walk.cons h₁ p₁).append p₂, x, y, .cons h₁ p₁, hadj, p₂, rfl,
      by rw [Walk.cons_append, hq]⟩
  · rintro ⟨hne, hr⟩ ⟨_, x, y, p₁, hadj, p₂, rfl, hq⟩
    cases p₁ with
    | nil =>
      have h2 := congrArg (fun r : G.Walk u z ↦ r.getVert 2) hq; simp at h2; exact hne h2.symm
    | @cons _ v' _ _ p₁' =>
      have hv' : v = v' := by simpa using congrArg (fun r : G.Walk u z ↦ r.getVert 1) hq
      subst hv'; exact hr ⟨p₁'.append p₂, x, y, p₁', hadj, p₂, rfl, walk_cons_inj hq⟩

/-- Every prefix of a reduced walk is reduced. -/
theorem Walk.IsReduced.of_append_left {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (h : (p.append q).IsReduced) : p.IsReduced :=
  fun ⟨p', hp'⟩ ↦ h ⟨p'.append q, hp'.append_right q⟩

/-- Every suffix of a reduced walk is reduced. -/
theorem Walk.IsReduced.of_append_right {u v w : V} {p : G.Walk u v} {q : G.Walk v w}
    (h : (p.append q).IsReduced) : q.IsReduced :=
  fun ⟨q', hq'⟩ ↦ h ⟨p.append q', hq'.append_left p⟩

/-- Reversal preserves `Walk.IsReduced`. -/
@[simp, grind =] theorem Walk.isReduced_reverse_iff {u v : V} (p : G.Walk u v) :
    p.reverse.IsReduced ↔ p.IsReduced :=
  ⟨fun h ⟨q, hq⟩ ↦ h ⟨q.reverse, hq.reverse⟩,
    fun h ⟨q, hq⟩ ↦ h ⟨q.reverse, by simpa using hq.reverse⟩⟩

private noncomputable def reduceCons {u v w : V} (h : G.Adj u v) : G.Walk v w → G.Walk u w
  | .nil => .cons h .nil
  | .cons (v := u') h' r => by
    classical exact if hu : u = u' then hu ▸ r else .cons h (.cons h' r)

private lemma reduceCons_cons_eq {u v w : V} (h : G.Adj u v) (h' : G.Adj v u) (r : G.Walk u w) :
    reduceCons h (.cons h' r) = r := by classical simp [reduceCons]

private lemma reduceCons_cons_ne {u v u' w : V} (h : G.Adj u v) (h' : G.Adj v u')
    (r : G.Walk u' w) (hne : u ≠ u') : reduceCons h (.cons h' r) = .cons h (.cons h' r) := by
  classical simp [reduceCons, hne]

private lemma reduceCons_relHomotopic {u v w : V} (h : G.Adj u v) :
    ∀ (r : G.Walk v w), (reduceCons h r).RelHomotopic (fun _ ↦ False) (.cons h r)
  | .nil => .refl _
  | .cons (v := u') _ r' => by
    by_cases hu : u = u'
    · subst hu; rw [reduceCons_cons_eq]; exact (Walk.RelHomotopic.cancel_backtrack .nil h r').symm
    · rw [reduceCons_cons_ne _ _ _ hu]; exact .refl _

private lemma isReduced_reduceCons {u v w : V} (h : G.Adj u v) :
    ∀ {r : G.Walk v w}, r.IsReduced → (reduceCons h r).IsReduced
  | .nil, _ => Walk.isReduced_cons_nil h
  | .cons (v := u') h' r', hr => by
    by_cases hu : u = u'
    · subst hu; rw [reduceCons_cons_eq]; exact hr.of_append_right (p := .cons h' .nil)
    · rw [reduceCons_cons_ne _ _ _ hu]; exact (Walk.isReduced_cons_cons_iff h h' r').mpr ⟨hu, hr⟩

private lemma length_reduceCons_le {u v w : V} (h : G.Adj u v) :
    ∀ (r : G.Walk v w), (reduceCons h r).length ≤ r.length + 1
  | .nil => by simp [reduceCons]
  | .cons (v := u') _ _ => by
    by_cases hu : u = u'
    · subst hu; rw [reduceCons_cons_eq]; simp; omega
    · rw [reduceCons_cons_ne _ _ _ hu]; simp

private lemma reduceCons_cancel {u y v : V} (h : G.Adj u y) :
    ∀ {r : G.Walk u v}, r.IsReduced → reduceCons h (reduceCons h.symm r) = r
  | .nil, _ => by rw [reduceCons, reduceCons_cons_eq]
  | .cons (v := w) h' r', hr => by
    by_cases hyw : y = w
    · subst hyw; rw [reduceCons_cons_eq]
      match r' with
      | .nil => rfl
      | .cons h'' r'' =>
        exact reduceCons_cons_ne h h'' r'' ((Walk.isReduced_cons_cons_iff h' h'' r'').mp hr).1
    · rw [reduceCons_cons_ne h.symm h' r' hyw, reduceCons_cons_eq]

/-- Canonical backtrack-reduced representative of a walk. -/
noncomputable def Walk.reduce {u v : V} : G.Walk u v → G.Walk u v
  | .nil => .nil
  | .cons h p => reduceCons h p.reduce

@[simp, grind =] theorem Walk.reduce_nil (u : V) : (Walk.nil : G.Walk u u).reduce = .nil := by rfl

/-- Every walk is homotopic in the faceless $1$-skeleton to `p.reduce`. -/
theorem Walk.reduce_relHomotopic {u v : V} :
    ∀ p : G.Walk u v, p.reduce.RelHomotopic (fun _ ↦ False) p
  | .nil => .refl .nil
  | .cons h p =>
    (reduceCons_relHomotopic h p.reduce).trans (p.reduce_relHomotopic.append_left (.cons h .nil))

/-- `p.reduce` is always reduced. -/
@[simp] theorem Walk.isReduced_reduce {u v : V} : ∀ p : G.Walk u v, p.reduce.IsReduced
  | .nil => Walk.isReduced_nil _
  | .cons h p => isReduced_reduceCons h p.isReduced_reduce

/-- Reduction does not increase walk length. -/
theorem Walk.length_reduce_le {u v : V} : ∀ p : G.Walk u v, p.reduce.length ≤ p.length
  | .nil => le_rfl
  | .cons h p => (length_reduceCons_le h p.reduce).trans (Nat.succ_le_succ p.length_reduce_le)

/-- Reduction fixes every already-reduced walk. -/
theorem Walk.reduce_eq_self_of_isReduced {u v : V} :
    ∀ {p : G.Walk u v}, p.IsReduced → p.reduce = p
  | .nil, _ => rfl
  | .cons _ .nil, _ => rfl
  | .cons h (.cons h' p'), hp => by
    obtain ⟨hne, htail⟩ := (Walk.isReduced_cons_cons_iff h h' p').mp hp
    change reduceCons h (Walk.cons h' p').reduce = .cons h (.cons h' p')
    rw [Walk.reduce_eq_self_of_isReduced htail, reduceCons_cons_ne h h' p' hne]

@[simp, grind =] theorem Walk.reduce_idem {u v : V} (p : G.Walk u v) :
    p.reduce.reduce = p.reduce :=
  Walk.reduce_eq_self_of_isReduced p.isReduced_reduce

private lemma reduce_cancel_backtrack {u v x y : V} :
    ∀ (p : G.Walk u x) (h : G.Adj x y) (q : G.Walk x v),
      (p.append (.cons h (.cons h.symm q))).reduce = (p.append q).reduce
  | .nil, h, q => reduceCons_cancel h q.isReduced_reduce
  | .cons h' p', h, q => by
    change reduceCons h' (p'.append (.cons h (.cons h.symm q))).reduce =
      reduceCons h' (p'.append q).reduce
    rw [reduce_cancel_backtrack p' h q]

/-- Confluence of `Walk.reduce`: homotopic walks have equal canonical reductions. -/
theorem Walk.reduce_eq_of_relHomotopic {u v : V} {p q : G.Walk u v}
    (h : p.RelHomotopic (fun _ ↦ False) q) : p.reduce = q.reduce := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cancel_backtrack p hadj q => exact reduce_cancel_backtrack p hadj q
  | cell _ hc _ => exact hc.elim

/-- Uniqueness of reduced representatives: any reduced walk homotopic to `q` equals `q.reduce`. -/
theorem Walk.eq_reduce_of_isReduced_of_relHomotopic {u v : V} {p q : G.Walk u v}
    (hp : p.IsReduced) (h : p.RelHomotopic (fun _ ↦ False) q) : p = q.reduce :=
  (Walk.reduce_eq_self_of_isReduced hp).symm.trans (Walk.reduce_eq_of_relHomotopic h)

/-- Any non-reduced walk strictly shortens under `Walk.reduce`. -/
theorem Walk.length_reduce_lt_of_not_isReduced {u v : V} {p : G.Walk u v}
    (hp : ¬p.IsReduced) : p.reduce.length < p.length := by
  rw [Walk.isReduced_iff_not_extends, not_not] at hp; obtain ⟨q, hq⟩ := hp
  have := congrArg Walk.length (Walk.reduce_eq_of_relHomotopic (Walk.relHomotopic_of_extends hq))
  have := hq.length_eq; have := q.length_reduce_le; omega

/-- Reduction commutes with walk reversal. -/
theorem Walk.reduce_reverse {u v : V} (p : G.Walk u v) : p.reverse.reduce = p.reduce.reverse :=
  (Walk.eq_reduce_of_isReduced_of_relHomotopic
    ((Walk.isReduced_reverse_iff _).mpr p.isReduced_reduce) p.reduce_relHomotopic.reverse).symm

/-- Reduction is invariant under reducing factors of a concatenation. -/
theorem Walk.reduce_append_reduce {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    (p.reduce.append q.reduce).reduce = (p.append q).reduce :=
  Walk.reduce_eq_of_relHomotopic (p.reduce_relHomotopic.append q.reduce_relHomotopic)

end WalkReduction

/-! ### 2. Cyclically Reduced Decomposition and Essential Length -/

section CyclicallyReduced

variable {V : Type*} {G : SimpleGraph V}

/-- A closed walk `p : G.Walk v v` is *cyclically reduced* if it is reduced and either trivial
or `p.snd ≠ p.penultimate`. -/
@[expose] def Walk.IsCyclicallyReduced {v : V} (p : G.Walk v v) : Prop :=
  p.IsReduced ∧ (p = .nil ∨ p.snd ≠ p.penultimate)

/-- Trivial closed walks are cyclically reduced. -/
@[simp] theorem Walk.isCyclicallyReduced_nil (v : V) :
    (Walk.nil : G.Walk v v).IsCyclicallyReduced := ⟨Walk.isReduced_nil v, Or.inl rfl⟩

/-- Characterization of `Walk.IsCyclicallyReduced`. -/
theorem Walk.isCyclicallyReduced_iff {v : V} (p : G.Walk v v) :
    p.IsCyclicallyReduced ↔ p.IsReduced ∧ (p = .nil ∨ p.snd ≠ p.penultimate) := Iff.rfl

/-- Every reduced non-nil closed walk has length at least `3`. -/
theorem Walk.IsReduced.three_le_length_of_ne_nil {v : V} {p : G.Walk v v}
    (hp : p.IsReduced) (hne : p ≠ .nil) : 3 ≤ p.length :=
  match p with
  | .nil => (hne rfl).elim
  | .cons h₁ .nil => (G.ne_of_adj h₁ rfl).elim
  | .cons h₁ (.cons h₂ .nil) => (((Walk.isReduced_cons_cons_iff h₁ h₂ .nil).mp hp).1 rfl).elim
  | .cons _ (.cons _ (.cons _ _)) => by simp

/-- Reversal preserves `Walk.IsCyclicallyReduced`. -/
@[simp] theorem Walk.isCyclicallyReduced_reverse_iff {v : V} (p : G.Walk v v) :
    p.reverse.IsCyclicallyReduced ↔ p.IsCyclicallyReduced := by
  have hnil : p.reverse = .nil ↔ p = .nil :=
    ⟨fun h ↦ by simpa using congrArg Walk.reverse h, fun h ↦ by simp [h]⟩
  rw [Walk.isCyclicallyReduced_iff, Walk.isCyclicallyReduced_iff, Walk.isReduced_reverse_iff,
    hnil, Walk.snd_reverse, Walk.penultimate_reverse, ne_comm]

/-- Every simple cycle is cyclically reduced. -/
theorem Walk.IsCycle.isCyclicallyReduced {v : V} {c : G.Walk v v} (hc : c.IsCycle) :
    c.IsCyclicallyReduced := by
  refine ⟨?_, Or.inr hc.snd_ne_penultimate⟩
  rintro ⟨_, x, y, p₁, _, p₂, rfl, hq⟩
  have he := hc.isTrail.edges_nodup
  rw [hq, Walk.edges_append, Walk.edges_cons, Walk.edges_cons, List.nodup_append] at he
  exact (by rw [Sym2.eq_swap]; simp : ¬(s(x, y) :: s(y, x) :: p₂.edges).Nodup) he.2.1

/-- Concatenation of two reduced walks is reduced if their junction does not backtrack. -/
theorem Walk.isReduced_append_of_isReduced {u v w : V} :
    ∀ {p₁ : G.Walk u v} {p₂ : G.Walk v w}, p₁.IsReduced → p₂.IsReduced →
      (¬p₁.Nil → ¬p₂.Nil → p₁.penultimate ≠ p₂.snd) → (p₁.append p₂).IsReduced
  | .nil, _, _, hp₂, _ => hp₂
  | .cons h₁ .nil, .nil, _, _, _ => Walk.isReduced_cons_nil h₁
  | .cons h₁ .nil, .cons h₂ p₂', _, hp₂, hjunc => by
    rw [Walk.cons_append, Walk.nil_append]
    exact (Walk.isReduced_cons_cons_iff h₁ h₂ p₂').mpr
      ⟨by simpa [Walk.penultimate] using hjunc (by simp) (by simp), hp₂⟩
  | .cons h₁ (.cons h₁' p₁'), p₂, hp₁, hp₂, hjunc => by
    obtain ⟨hne, htail⟩ := (Walk.isReduced_cons_cons_iff h₁ h₁' p₁').mp hp₁
    rw [Walk.cons_append, Walk.cons_append]
    exact (Walk.isReduced_cons_cons_iff h₁ h₁' (p₁'.append p₂)).mpr
      ⟨hne, Walk.isReduced_append_of_isReduced htail hp₂ fun _ h₂ ↦ hjunc (by simp) h₂⟩

private lemma walk_concat_inj_right {u v w : V} {p₁ p₂ : G.Walk u v} {h₁ h₂ : G.Adj v w}
    (heq : p₁.concat h₁ = p₂.concat h₂) : p₁ = p₂ := by
  have hrev := congrArg Walk.reverse heq; rw [Walk.reverse_concat, Walk.reverse_concat] at hrev
  exact Walk.reverse_injective (walk_cons_inj hrev)

private lemma walk_cons_concat_append_eq {v y z : V} (h : G.Adj v y) (r : G.Walk y z)
    (q : G.Walk z z) :
    (Walk.cons h r).append (q.append (Walk.cons h r).reverse) =
      Walk.cons h ((r.append (q.append r.reverse)).concat h.symm) := by
  simp only [Walk.cons_append, Walk.reverse_cons, Walk.concat_eq_append, Walk.append_assoc]

private lemma exists_cyclicallyReduced_decomp_aux :
    ∀ n : ℕ, ∀ {x : V} (p : G.Walk x x), p.length ≤ n → p.IsReduced →
      ∃ (y : V) (r : G.Walk x y) (q : G.Walk y y),
        q.IsCyclicallyReduced ∧ p = r.append (q.append r.reverse)
  | 0, x, p, hlen, _ => match p with
    | .nil => ⟨x, .nil, .nil, Walk.isCyclicallyReduced_nil x, rfl⟩
    | .cons _ _ => by simp at hlen
  | n + 1, x, p, hlen, hp => by
    by_cases hnil : p = .nil
    · subst hnil; exact ⟨x, .nil, .nil, Walk.isCyclicallyReduced_nil x, rfl⟩
    · by_cases hcr : p.snd ≠ p.penultimate
      · exact ⟨x, .nil, p, ⟨hp, Or.inr hcr⟩, by simp⟩
      · rw [not_not] at hcr
        match p with
        | .nil => exact (hnil rfl).elim
        | .cons h₁ .nil => exact (G.ne_of_adj h₁ rfl).elim
        | .cons (v := u) h₁ (.cons h₁' p₁') =>
          obtain ⟨w, m, h₂, hm⟩ := Walk.exists_cons_eq_concat h₁' p₁'
          have hp_eq : Walk.cons h₁ (.cons h₁' p₁') = Walk.cons h₁ (m.concat h₂) := by rw [hm]
          have hpen : (Walk.cons h₁ (.cons h₁' p₁')).penultimate = w := by
            rw [hp_eq, ← Walk.concat_cons, Walk.penultimate_concat]
          obtain rfl : u = w := by simpa [hpen] using hcr
          have hm_red : m.IsReduced := by
            rw [hp_eq, Walk.concat_eq_append] at hp
            exact (hp.of_append_right (p := .cons h₁ .nil)).of_append_left
          have hm_len : m.length ≤ n := by
            have : (Walk.cons h₁ (.cons h₁' p₁')).length = m.length + 2 := by
              rw [hp_eq, Walk.length_cons, Walk.length_concat]
            omega
          obtain ⟨y, r, q, hq, hm_d⟩ := exists_cyclicallyReduced_decomp_aux n m hm_len hm_red
          exact ⟨y, .cons h₁ r, q, hq,
            by rw [walk_cons_concat_append_eq h₁ r q, ← hm_d, hp_eq]⟩

private lemma not_decomp_nil_cons {x y z : V} {q₁ : G.Walk x x} {h₂ : G.Adj x y} {r₂ : G.Walk y z}
    {q₂ : G.Walk z z} (hq₁ : q₁.IsCyclicallyReduced)
    (heq : q₁ = (Walk.cons h₂ r₂).append (q₂.append (Walk.cons h₂ r₂).reverse)) : False := by
  cases q₁ with
  | nil => exact absurd (congrArg Walk.length heq) (by simp)
  | cons _ _ =>
    have hcr := hq₁.2.resolve_left (by simp)
    rw [heq, walk_cons_concat_append_eq, Walk.snd_cons, ← Walk.concat_cons,
      Walk.penultimate_concat] at hcr; exact hcr rfl

private lemma cyclicallyReduced_decomp_unique_aux :
    ∀ {x y₁ y₂ : V} (r₁ : G.Walk x y₁) (r₂ : G.Walk x y₂)
      (q₁ : G.Walk y₁ y₁) (q₂ : G.Walk y₂ y₂),
      (r₁.append (q₁.append r₁.reverse)).IsReduced →
      q₁.IsCyclicallyReduced → q₂.IsCyclicallyReduced →
      r₁.append (q₁.append r₁.reverse) = r₂.append (q₂.append r₂.reverse) →
      (⟨y₁, r₁, q₁⟩ : Σ y : V, G.Walk x y × G.Walk y y) = ⟨y₂, r₂, q₂⟩
  | _, _, _, .nil, .nil, _, _, _, _, _, heq => by
    simp only [Walk.nil_append, Walk.reverse_nil, Walk.append_nil] at heq; subst heq; rfl
  | _, _, _, .nil, .cons _ _, _, _, _, hq₁, _, heq => by
    simp only [Walk.nil_append, Walk.reverse_nil, Walk.append_nil] at heq
    exact (not_decomp_nil_cons hq₁ heq).elim
  | _, _, _, .cons _ _, .nil, _, _, _, _, hq₂, heq => by
    simp only [Walk.nil_append, Walk.reverse_nil, Walk.append_nil] at heq
    exact (not_decomp_nil_cons hq₂ heq.symm).elim
  | _, _, _, .cons h₁ r₁', .cons h₂ r₂', q₁, q₂, hp, hq₁, hq₂, heq => by
    have hv := congrArg Walk.snd heq
    rw [walk_cons_concat_append_eq h₁ r₁' q₁, walk_cons_concat_append_eq h₂ r₂' q₂] at heq
    rw [Walk.cons_append, Walk.cons_append, Walk.snd_cons, Walk.snd_cons] at hv; subst hv
    have hp' : (r₁'.append (q₁.append r₁'.reverse)).IsReduced := by
      rw [walk_cons_concat_append_eq, Walk.concat_eq_append] at hp
      exact (hp.of_append_right (p := .cons h₁ .nil)).of_append_left
    cases cyclicallyReduced_decomp_unique_aux r₁' r₂' q₁ q₂ hp' hq₁ hq₂
      (walk_concat_inj_right (walk_cons_inj heq)); rfl

/-- **Unique Cyclically Reduced Decomposition**: every reduced closed walk `p : G.Walk x x`
factorizes uniquely as `p = r.append (q.append r.reverse)` with `q` cyclically reduced. -/
theorem Walk.existsUnique_cyclicallyReduced_decomp {x : V} {p : G.Walk x x} (hp : p.IsReduced) :
    ∃! d : Σ y : V, G.Walk x y × G.Walk y y,
      d.2.2.IsCyclicallyReduced ∧ p = d.2.1.append (d.2.2.append d.2.1.reverse) := by
  obtain ⟨y, r, q, hq, hdecomp⟩ := exists_cyclicallyReduced_decomp_aux p.length p le_rfl hp
  exact ⟨⟨y, r, q⟩, ⟨hq, hdecomp⟩, fun ⟨_, r', q'⟩ ⟨hq', hdecomp'⟩ ↦
    cyclicallyReduced_decomp_unique_aux r' r q' q (hdecomp' ▸ hp) hq' hq
      (hdecomp'.symm.trans hdecomp)⟩

/-- Base vertex `y` of the unique cyclically reduced decomposition of `p`. -/
noncomputable def Walk.cyclicallyReducedVertex {x : V} {p : G.Walk x x} (hp : p.IsReduced) : V :=
  (Classical.choose (Walk.existsUnique_cyclicallyReduced_decomp hp)).1

/-- Conjugating stem walk `r : G.Walk x y` of the unique cyclically reduced decomposition of `p`. -/
noncomputable def Walk.cyclicallyReducedStem {x : V} {p : G.Walk x x} (hp : p.IsReduced) :
    G.Walk x (p.cyclicallyReducedVertex hp) :=
  (Classical.choose (Walk.existsUnique_cyclicallyReduced_decomp hp)).2.1

/-- Cyclically reduced core `q : G.Walk y y` of the unique cyclically reduced decomposition of `p`.
-/
noncomputable def Walk.cyclicallyReducedCore {x : V} {p : G.Walk x x} (hp : p.IsReduced) :
    G.Walk (p.cyclicallyReducedVertex hp) (p.cyclicallyReducedVertex hp) :=
  (Classical.choose (Walk.existsUnique_cyclicallyReduced_decomp hp)).2.2

/-- The extracted core `p.cyclicallyReducedCore hp` is cyclically reduced. -/
theorem Walk.cyclicallyReducedCore_isCyclicallyReduced {x : V} {p : G.Walk x x}
    (hp : p.IsReduced) : (p.cyclicallyReducedCore hp).IsCyclicallyReduced :=
  (Classical.choose_spec (Walk.existsUnique_cyclicallyReduced_decomp hp)).1.1

/-- A reduced closed walk equals its stem–core–reverse-stem decomposition. -/
theorem Walk.eq_cyclicallyReduced_decomp {x : V} {p : G.Walk x x} (hp : p.IsReduced) :
    p = (p.cyclicallyReducedStem hp).append
      ((p.cyclicallyReducedCore hp).append (p.cyclicallyReducedStem hp).reverse) :=
  (Classical.choose_spec (Walk.existsUnique_cyclicallyReduced_decomp hp)).1.2

/-- Uniqueness of any stem–core–reverse-stem factorization of a reduced closed walk. -/
theorem Walk.cyclicallyReduced_decomp_unique {x y : V} {p : G.Walk x x} (hp : p.IsReduced)
    {r : G.Walk x y} {q : G.Walk y y} (hq : q.IsCyclicallyReduced)
    (heq : p = r.append (q.append r.reverse)) :
    (⟨y, r, q⟩ : Σ y : V, G.Walk x y × G.Walk y y) =
      ⟨p.cyclicallyReducedVertex hp, p.cyclicallyReducedStem hp, p.cyclicallyReducedCore hp⟩ :=
  (Classical.choose_spec (Walk.existsUnique_cyclicallyReduced_decomp hp)).2 ⟨y, r, q⟩ ⟨hq, heq⟩

private lemma cyclicallyReducedCore_length_eq {x y : V} {p : G.Walk x x} (hp : p.IsReduced)
    (r : G.Walk x y) {q : G.Walk y y} (hq : q.IsCyclicallyReduced)
    (heq : p = r.append (q.append r.reverse)) : (p.cyclicallyReducedCore hp).length = q.length := by
  have huniq := (Walk.cyclicallyReduced_decomp_unique hp hq heq).symm; cases huniq; rfl

private lemma isCyclicallyReduced_rotate_left {y z : V} (h : G.Adj y z) (m : G.Walk z y)
    (hc : (Walk.cons h m).IsCyclicallyReduced) : (m.concat h).IsCyclicallyReduced := by
  have hcr := hc.1
  have hne : z ≠ (Walk.cons h m).penultimate := by simpa using hc.2.resolve_left (by simp)
  cases m with
  | nil => exact (G.ne_of_adj h rfl).elim
  | @cons _ _ _ h₂ m₂ =>
    have hm_red := hcr.of_append_right (p := .cons h .nil)
    have hpen : (Walk.cons h (Walk.cons h₂ m₂)).penultimate = (Walk.cons h₂ m₂).penultimate := by
      cases m₂ <;> simp [Walk.penultimate]
    refine ⟨?_, Or.inr ?_⟩
    · rw [Walk.concat_eq_append]
      exact Walk.isReduced_append_of_isReduced hm_red (Walk.isReduced_cons_nil h)
        fun _ _ ↦ by rw [← hpen, Walk.snd_cons]; exact hne.symm
    · rw [Walk.penultimate_concat, Walk.concat_cons, Walk.snd_cons]
      exact ((Walk.isReduced_cons_cons_iff h h₂ m₂).mp hcr).1.symm

private lemma isCyclicallyReduced_rotate_right {y z : V} (m : G.Walk y z) (h : G.Adj z y)
    (hc : (m.concat h).IsCyclicallyReduced) : (Walk.cons h m).IsCyclicallyReduced := by
  have hrev := (Walk.isCyclicallyReduced_reverse_iff _).mpr hc; rw [Walk.reverse_concat] at hrev
  rw [← Walk.isCyclicallyReduced_reverse_iff, Walk.reverse_cons]
  exact isCyclicallyReduced_rotate_left h.symm m.reverse hrev

private lemma penultimate_append_cons {u v w z : V} :
    ∀ (p : G.Walk u v) (h : G.Adj v w) (q : G.Walk w z),
      (p.append (.cons h q)).penultimate = (Walk.cons h q).penultimate
  | .nil, _, _ => rfl | .cons _ .nil, _, _ => by simp [Walk.penultimate]
  | .cons _ (.cons h' p'), h, q => by
    simpa [Walk.cons_append, Walk.penultimate] using penultimate_append_cons (.cons h' p') h q

private lemma relFundamentalGroup_ind {x : V} {C : ∀ {v : V}, G.Walk v v → Prop}
    {motive : RelFundamentalGroup G C x → Prop}
    (h : ∀ w : G.Walk x x, motive (RelHomotopyClass.mk w)) (u : RelFundamentalGroup G C x) :
    motive u := Quotient.inductionOn u fun w ↦ by rw [← RelHomotopyClass.mk_def]; exact h w

/-- Canonical backtrack-reduced representative of a homotopy class in `RelFundamentalGroup`. -/
noncomputable def RelFundamentalGroup.reducedWalk {x : V}
    (u : RelFundamentalGroup G (fun _ ↦ False) x) : G.Walk x x :=
  Quotient.liftOn u Walk.reduce fun _ _ h ↦ Walk.reduce_eq_of_relHomotopic h

@[simp, grind =] theorem RelFundamentalGroup.reducedWalk_mk {x : V} (w : G.Walk x x) :
    RelFundamentalGroup.reducedWalk (RelHomotopyClass.mk (C := fun _ ↦ False) w :
      RelFundamentalGroup G (fun _ ↦ False) x) = w.reduce := by
  rw [RelFundamentalGroup.reducedWalk, RelHomotopyClass.mk_def]; rfl

theorem RelFundamentalGroup.isReduced_reducedWalk {x : V}
    (u : RelFundamentalGroup G (fun _ ↦ False) x) : u.reducedWalk.IsReduced := by
  induction u using relFundamentalGroup_ind with
  | h w => rw [RelFundamentalGroup.reducedWalk_mk]; exact w.isReduced_reduce

@[simp, grind =] theorem RelFundamentalGroup.mk_reducedWalk {x : V}
    (u : RelFundamentalGroup G (fun _ ↦ False) x) : RelHomotopyClass.mk u.reducedWalk = u := by
  induction u using relFundamentalGroup_ind with
  | h w =>
    rw [RelFundamentalGroup.reducedWalk_mk, RelHomotopyClass.mk_eq_mk_iff]
    exact w.reduce_relHomotopic

/-- The *essential length* (cyclically reduced length) of an element of
`RelFundamentalGroup G (fun _ ↦ False) x`. -/
@[expose] noncomputable def RelFundamentalGroup.essentialLength {x : V}
    (u : RelFundamentalGroup G (fun _ ↦ False) x) : ℕ :=
  (u.reducedWalk.cyclicallyReducedCore u.isReduced_reducedWalk).length

/-- Definitional unfolding of `RelFundamentalGroup.essentialLength`. -/
theorem RelFundamentalGroup.essentialLength_def {x : V}
    (u : RelFundamentalGroup G (fun _ ↦ False) x) :
    u.essentialLength = (u.reducedWalk.cyclicallyReducedCore u.isReduced_reducedWalk).length := rfl

private lemma essentialLength_mk_of_isReduced {x : V} {w : G.Walk x x} (hw : w.IsReduced) :
    RelFundamentalGroup.essentialLength (RelHomotopyClass.mk (C := fun _ ↦ False) w) =
      (w.cyclicallyReducedCore hw).length := by
  rw [RelFundamentalGroup.essentialLength_def]
  exact cyclicallyReducedCore_length_eq _ (w.cyclicallyReducedStem hw)
    (Walk.cyclicallyReducedCore_isCyclicallyReduced hw)
    (by rw [RelFundamentalGroup.reducedWalk_mk, Walk.reduce_eq_self_of_isReduced hw];
        exact Walk.eq_cyclicallyReduced_decomp hw)

-- `@[simp]` omitted: `relFundamentalGroup_one` rewrites `1` (`simpNF`).
/-- Essential length of `1` is `0`. -/
@[grind =] theorem RelFundamentalGroup.essentialLength_one (x : V) :
    (1 : RelFundamentalGroup G (fun _ ↦ False) x).essentialLength = 0 := by
  rw [relFundamentalGroup_one, essentialLength_mk_of_isReduced (Walk.isReduced_nil x)]
  exact cyclicallyReducedCore_length_eq _ .nil (Walk.isCyclicallyReduced_nil x) rfl

/-- Essential length characterizes triviality: `u.essentialLength = 0 ↔ u = 1`. -/
@[simp, grind =] theorem RelFundamentalGroup.essentialLength_eq_zero_iff {x : V}
    (u : RelFundamentalGroup G (fun _ ↦ False) x) : u.essentialLength = 0 ↔ u = 1 := by
  constructor
  · intro h0; have hdecomp := Walk.eq_cyclicallyReduced_decomp u.isReduced_reducedWalk
    have hnil : u.reducedWalk.cyclicallyReducedCore u.isReduced_reducedWalk = .nil := by
      cases hc : u.reducedWalk.cyclicallyReducedCore u.isReduced_reducedWalk with
      | nil => rfl
      | cons _ _ => simp [RelFundamentalGroup.essentialLength_def, hc] at h0
    rw [hnil, Walk.nil_append] at hdecomp
    rw [← u.mk_reducedWalk, hdecomp, relFundamentalGroup_one, RelHomotopyClass.mk_eq_mk_iff]
    exact Walk.RelHomotopic.self_append_reverse _
  · rintro rfl; exact RelFundamentalGroup.essentialLength_one x

private lemma essentialLength_conj_reduced_aux :
    ∀ n : ℕ, ∀ {x y : V} (r : G.Walk x y) (q : G.Walk y y),
      r.length ≤ n → r.IsReduced → q.IsCyclicallyReduced →
        RelFundamentalGroup.essentialLength
          (RelHomotopyClass.mk (C := fun _ ↦ False) (r.append (q.append r.reverse))) = q.length
  | 0, _, _, .nil, q, _, _, hq => by
    rw [Walk.nil_append, Walk.reverse_nil, Walk.append_nil, essentialLength_mk_of_isReduced hq.1]
    exact cyclicallyReducedCore_length_eq hq.1 .nil hq (by simp)
  | 0, _, _, .cons _ _, _, hlen, _, _ => by simp at hlen
  | n + 1, _, _, .nil, q, _, hr, hq =>
    essentialLength_conj_reduced_aux 0 .nil q (by simp) hr hq
  | n + 1, _, _, r, .nil, _, _, _ => by
    rw [Walk.nil_append, show (RelHomotopyClass.mk (C := fun _ ↦ False) (r.append r.reverse) :
        RelFundamentalGroup G (fun _ ↦ False) _) = 1 from by
      rw [relFundamentalGroup_one, RelHomotopyClass.mk_eq_mk_iff]
      exact Walk.RelHomotopic.self_append_reverse r, RelFundamentalGroup.essentialLength_one]; rfl
  | n + 1, _, _, .cons h₀ r₀, .cons (v := u) h₁ m', hlen, hr, hq => by
    obtain ⟨y', r', hlast, hr_eq⟩ := Walk.exists_cons_eq_concat h₀ r₀
    have hr'_red : r'.IsReduced := (hr_eq ▸ hr : (r'.concat hlast).IsReduced).of_append_left
    have hlen' : r'.length ≤ n := by
      have : (Walk.cons h₀ r₀).length = r'.length + 1 := by rw [hr_eq, Walk.length_concat]
      omega
    by_cases hleft : y' = u
    · subst hleft
      have hw_hom : ((Walk.cons h₀ r₀).append ((Walk.cons h₁ m').append
          (Walk.cons h₀ r₀).reverse)).RelHomotopic (fun _ ↦ False)
          (r'.append ((m'.concat h₁).append r'.reverse)) := by
        rw [hr_eq, Walk.concat_eq_append, Walk.reverse_append, Walk.reverse_singleton]
        simpa [← Walk.append_assoc, Walk.cons_append, Walk.concat_eq_append] using
          Walk.RelHomotopic.cancel_backtrack (C := fun _ ↦ False) r' hlast
            (m'.append (.cons hlast.symm r'.reverse))
      rw [RelHomotopyClass.mk_eq_mk_iff.mpr hw_hom, essentialLength_conj_reduced_aux n r'
        (m'.concat h₁) hlen' hr'_red (isCyclicallyReduced_rotate_left h₁ m' hq)]
      simp [Walk.length_concat]
    · obtain ⟨z, m'', h₂, hq_eq⟩ := Walk.exists_cons_eq_concat h₁ m'
      have hq_pen : (Walk.cons h₁ m').penultimate = z := by rw [hq_eq, Walk.penultimate_concat]
      by_cases hright : y' = z
      · subst hright
        have hw_hom : ((Walk.cons h₀ r₀).append ((Walk.cons h₁ m').append
            (Walk.cons h₀ r₀).reverse)).RelHomotopic (fun _ ↦ False)
            (r'.append ((Walk.cons h₂ m'').append r'.reverse)) := by
          rw [hr_eq, hq_eq, Walk.concat_eq_append, Walk.concat_eq_append,
            Walk.reverse_append, Walk.reverse_singleton]
          simpa [← Walk.append_assoc, Walk.cons_append] using
            Walk.RelHomotopic.cancel_backtrack (C := fun _ ↦ False)
              (r'.append (.cons hlast m'')) h₂ r'.reverse
        rw [RelHomotopyClass.mk_eq_mk_iff.mpr hw_hom, essentialLength_conj_reduced_aux n r'
          (Walk.cons h₂ m'') hlen' hr'_red (isCyclicallyReduced_rotate_right m'' h₂ (hq_eq ▸ hq)),
          hq_eq, Walk.length_cons, Walk.length_concat]
      · have hr_pen : (Walk.cons h₀ r₀).penultimate = y' := by rw [hr_eq, Walk.penultimate_concat]
        have hrq_red : ((Walk.cons h₀ r₀).append (.cons h₁ m')).IsReduced :=
          Walk.isReduced_append_of_isReduced hr hq.1 fun _ _ ↦ by
            rw [hr_pen, Walk.snd_cons]; exact hleft
        have hw_red : ((Walk.cons h₀ r₀).append
            ((Walk.cons h₁ m').append (Walk.cons h₀ r₀).reverse)).IsReduced := by
          rw [Walk.append_assoc]
          refine Walk.isReduced_append_of_isReduced hrq_red
            ((Walk.isReduced_reverse_iff _).mpr hr) fun _ _ ↦ ?_
          rw [penultimate_append_cons, hq_pen, Walk.snd_reverse, hr_pen]; exact Ne.symm hright
        rw [essentialLength_mk_of_isReduced hw_red]
        exact cyclicallyReducedCore_length_eq hw_red (Walk.cons h₀ r₀) hq rfl

/-- Essential length of `r.append (q.append r.reverse)` with cyclically reduced `q` is
`q.length`. -/
theorem RelFundamentalGroup.essentialLength_mk_conj_of_isCyclicallyReduced {x y : V}
    (r : G.Walk x y) {q : G.Walk y y} (hq : q.IsCyclicallyReduced) :
    RelFundamentalGroup.essentialLength
      (RelHomotopyClass.mk (C := fun _ ↦ False) (r.append (q.append r.reverse))) = q.length := by
  have hhom : (r.append (q.append r.reverse)).RelHomotopic (fun _ ↦ False)
      (r.reduce.append (q.append r.reduce.reverse)) :=
    r.reduce_relHomotopic.symm.append
      ((Walk.RelHomotopic.refl q).append r.reduce_relHomotopic.symm.reverse)
  rw [RelHomotopyClass.mk_eq_mk_iff.mpr hhom]
  exact essentialLength_conj_reduced_aux r.reduce.length r.reduce q le_rfl r.isReduced_reduce hq

private lemma RelFundamentalGroup.eq_mk_cyclicallyReduced_decomp {x : V}
    (u : RelFundamentalGroup G (fun _ ↦ False) x) :
    u = RelHomotopyClass.mk ((u.reducedWalk.cyclicallyReducedStem u.isReduced_reducedWalk).append
      ((u.reducedWalk.cyclicallyReducedCore u.isReduced_reducedWalk).append
        (u.reducedWalk.cyclicallyReducedStem u.isReduced_reducedWalk).reverse)) := by
  rw [← Walk.eq_cyclicallyReduced_decomp u.isReduced_reducedWalk, u.mk_reducedWalk]

/-- Essential length is invariant under inversion. -/
@[simp, grind =] theorem RelFundamentalGroup.essentialLength_inv {x : V}
    (u : RelFundamentalGroup G (fun _ ↦ False) x) : u⁻¹.essentialLength = u.essentialLength := by
  conv_lhs => rw [u.eq_mk_cyclicallyReduced_decomp, relFundamentalGroup_inv_mk]
  simp only [Walk.reverse_append, Walk.reverse_reverse, Walk.append_assoc]
  rw [← Walk.append_assoc, RelFundamentalGroup.essentialLength_mk_conj_of_isCyclicallyReduced _
    ((Walk.isCyclicallyReduced_reverse_iff _).mpr
      (Walk.cyclicallyReducedCore_isCyclicallyReduced u.isReduced_reducedWalk)),
    Walk.length_reverse]; rfl

/-- Essential length is invariant under conjugation in `RelFundamentalGroup`. -/
theorem RelFundamentalGroup.essentialLength_conj {x : V}
    (g u : RelFundamentalGroup G (fun _ ↦ False) x) :
    (g * u * g⁻¹).essentialLength = u.essentialLength := by
  induction g using relFundamentalGroup_ind with | h p =>
  set r := u.reducedWalk.cyclicallyReducedStem u.isReduced_reducedWalk
  set q := u.reducedWalk.cyclicallyReducedCore u.isReduced_reducedWalk
  conv_lhs =>
    rw [u.eq_mk_cyclicallyReduced_decomp, relFundamentalGroup_mul_mk,
      relFundamentalGroup_inv_mk, relFundamentalGroup_mul_mk]
  have hconj : (p.append (r.append (q.append r.reverse))).append p.reverse =
      (p.append r).append (q.append (p.append r).reverse) := by simp [Walk.append_assoc]
  rw [hconj, RelFundamentalGroup.essentialLength_mk_conj_of_isCyclicallyReduced _
    (Walk.cyclicallyReducedCore_isCyclicallyReduced u.isReduced_reducedWalk)]; rfl

/-- Essential length of the homotopy class of a closed walk is bounded by its length. -/
theorem RelFundamentalGroup.essentialLength_mk_le {x : V} (w : G.Walk x x) :
    RelFundamentalGroup.essentialLength (RelHomotopyClass.mk (C := fun _ ↦ False) w) ≤
      w.length := by
  rw [← RelHomotopyClass.mk_eq_mk_iff.mpr w.reduce_relHomotopic,
    essentialLength_mk_of_isReduced w.isReduced_reduce]
  have hlen : (w.reduce.cyclicallyReducedCore w.isReduced_reduce).length ≤ w.reduce.length := by
    conv_rhs => rw [Walk.eq_cyclicallyReduced_decomp w.isReduced_reduce]
    simp only [Walk.length_append]; omega
  exact hlen.trans w.length_reduce_le

/-- Essential length of a cyclically reduced closed walk equals its length. -/
theorem RelFundamentalGroup.essentialLength_mk_of_isCyclicallyReduced {x : V}
    {q : G.Walk x x} (hq : q.IsCyclicallyReduced) :
    RelFundamentalGroup.essentialLength (RelHomotopyClass.mk (C := fun _ ↦ False) q) =
      q.length := by
  simpa using RelFundamentalGroup.essentialLength_mk_conj_of_isCyclicallyReduced .nil hq

/-- Every nontrivial element of `RelFundamentalGroup G (fun _ ↦ False) x` has essential length
at least `3`. -/
theorem RelFundamentalGroup.three_le_essentialLength_of_ne_one {x : V}
    {u : RelFundamentalGroup G (fun _ ↦ False) x} (hu : u ≠ 1) : 3 ≤ u.essentialLength :=
  (Walk.cyclicallyReducedCore_isCyclicallyReduced
    u.isReduced_reducedWalk).1.three_le_length_of_ne_nil fun hnil ↦
    hu (u.essentialLength_eq_zero_iff.mp
      (by rw [RelFundamentalGroup.essentialLength_def, hnil]; rfl))

/-- Essential length is never equal to `1`. -/
theorem RelFundamentalGroup.essentialLength_ne_one {x : V}
    (u : RelFundamentalGroup G (fun _ ↦ False) x) : u.essentialLength ≠ 1 := by
  by_cases hu : u = 1
  · subst hu; rw [RelFundamentalGroup.essentialLength_one]; decide
  · have := RelFundamentalGroup.three_le_essentialLength_of_ne_one hu; omega

end CyclicallyReduced

/-! ### 3. Lewis Normal Subgroups and Quotient Presentations -/

section LewisSubgroup

variable {V : Type*}

/-- The *Lewis normal subgroup* of order `i` at basepoint `x`, generated by elements of
essential length at most `i`. -/
@[expose] noncomputable def lewisSubgroup (G : SimpleGraph V) (x : V) (i : ℕ) :
    Subgroup (RelFundamentalGroup G (fun _ ↦ False) x) :=
  Subgroup.closure { u | u.essentialLength ≤ i }

/-- Definitional unfolding of `SimpleGraph.lewisSubgroup`. -/
theorem lewisSubgroup_def (G : SimpleGraph V) (x : V) (i : ℕ) :
    G.lewisSubgroup x i = Subgroup.closure { u | u.essentialLength ≤ i } := rfl

/-- Every Lewis subgroup `G.lewisSubgroup x i` is normal in
`RelFundamentalGroup G (fun _ ↦ False) x`. -/
instance instNormalLewisSubgroup (G : SimpleGraph V) (x : V) (i : ℕ) :
    (G.lewisSubgroup x i).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩; rw [lewisSubgroup_def] at hn ⊢
  induction hn using Subgroup.closure_induction with
  | mem u hu =>
    refine Subgroup.subset_closure ?_; change (g * u * g⁻¹).essentialLength ≤ i
    rw [RelFundamentalGroup.essentialLength_conj]; exact hu
  | one => rw [mul_one, mul_inv_cancel]; exact Subgroup.one_mem _
  | mul u v _ _ ihu ihv =>
    rw [show g * (u * v) * g⁻¹ = (g * u * g⁻¹) * (g * v * g⁻¹) by group]
    exact Subgroup.mul_mem _ ihu ihv
  | inv u _ ihu =>
    rw [show g * u⁻¹ * g⁻¹ = (g * u * g⁻¹)⁻¹ by group]; exact Subgroup.inv_mem _ ihu

/-- Monotonicity of `SimpleGraph.lewisSubgroup` in the length bound `i`. -/
theorem lewisSubgroup_mono (G : SimpleGraph V) (x : V) {i j : ℕ} (hij : i ≤ j) :
    G.lewisSubgroup x i ≤ G.lewisSubgroup x j := Subgroup.closure_mono fun _ hu ↦ le_trans hu hij

/-- For `i ≤ 2`, the Lewis subgroup `G.lewisSubgroup x i` is trivial. -/
theorem lewisSubgroup_eq_bot_of_le_two (G : SimpleGraph V) (x : V) {i : ℕ} (hi : i ≤ 2) :
    G.lewisSubgroup x i = ⊥ := by
  rw [lewisSubgroup_def, Subgroup.closure_eq_bot_iff]; intro u hu; by_contra hne
  have := RelFundamentalGroup.three_le_essentialLength_of_ne_one hne
  have : u.essentialLength ≤ i := hu; omega

private lemma exists_closed_subwalk_of_not_nodup_support {G : SimpleGraph V} :
    ∀ {u v : V} (w : G.Walk u v), ¬w.support.Nodup →
      ∃ (z : V) (a : G.Walk u z) (c : G.Walk z z) (b : G.Walk z v),
        c ≠ .nil ∧ w = a.append (c.append b)
  | _, _, .nil, hnd => by simp at hnd
  | u, _, .cons h w', hnd => by
    classical
    rw [Walk.support_cons, List.nodup_cons, not_and] at hnd
    by_cases hu : u ∈ w'.support
    · exact ⟨u, .nil, .cons h (w'.takeUntil u hu), w'.dropUntil u hu, by simp,
        by simp [Walk.take_spec]⟩
    · obtain ⟨z, a, c, b, hc, hw'⟩ := exists_closed_subwalk_of_not_nodup_support w' (hnd hu)
      exact ⟨z, .cons h a, c, b, hc, by rw [Walk.cons_append, hw']⟩

private lemma closed_walk_split_noncycle {G : SimpleGraph V} {y : V} (w : G.Walk y y)
    (hcyc : ¬w.IsCycle) (h3 : 3 ≤ w.length) :
    ∃ (z : V) (p₁ : G.Walk y z) (c : G.Walk z z) (b : G.Walk z y),
      w = p₁.append (c.append b) ∧ 0 < p₁.length ∧ 0 < c.length ∧
        c.length < w.length ∧ (p₁.append b).length < w.length := by
  have hnt : ¬w.tail.IsPath :=
    fun hp ↦ hcyc (Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨hp, h3⟩)
  rw [Walk.isPath_def] at hnt
  cases w with
  | nil => simp at h3
  | @cons _ _ _ h₁ w₁ =>
    obtain ⟨z, a, c, b, hc_nil, hw₁⟩ :=
      exists_closed_subwalk_of_not_nodup_support w₁ (by simpa using hnt)
    have hc_pos : 0 < c.length := by cases c <;> simp at hc_nil ⊢
    have hw_len : (Walk.cons h₁ w₁).length = (Walk.cons h₁ a).length + c.length + b.length := by
      rw [hw₁, Walk.length_cons, Walk.length_append, Walk.length_append, Walk.length_cons]; omega
    refine ⟨z, .cons h₁ a, c, b, by rw [hw₁]; rfl, by simp, hc_pos, ?_, ?_⟩ <;>
      · simp only [Walk.length_cons, Walk.length_append] at hw_len ⊢; omega

private lemma closed_walk_lt_three_backtrack {G : SimpleGraph V} {y : V} (w : G.Walk y y)
    (hne : w ≠ .nil) (h3 : w.length < 3) :
    ∃ (v : V) (h₁ : G.Adj y v) (h₂ : G.Adj v y), w = .cons h₁ (.cons h₂ .nil) :=
  match w with
  | .nil => (hne rfl).elim
  | .cons h₁ .nil => (G.ne_of_adj h₁ rfl).elim
  | .cons h₁ (.cons h₂ .nil) => ⟨_, h₁, h₂, rfl⟩
  | .cons _ (.cons _ (.cons _ _)) => by simp at h3; omega

private lemma relHomotopic_nil_of_cycle_length_le {G : SimpleGraph V} (i : ℕ) :
    ∀ n : ℕ, ∀ {y : V} (w : G.Walk y y), w.length ≤ n → w.length ≤ i →
      w.RelHomotopic (fun c ↦ c.IsCycle ∧ c.length ≤ i) .nil
  | n, y, w, hn, hi => by
    by_cases hnil : w = .nil
    · subst hnil; exact .refl .nil
    · by_cases hcyc : w.IsCycle
      · exact Walk.relHomotopic_nil_of_cell ⟨hcyc, hi⟩
      · by_cases h3 : w.length < 3
        · obtain ⟨_, h₁, _, rfl⟩ := closed_walk_lt_three_backtrack w hnil h3
          simpa using Walk.RelHomotopic.cancel_backtrack
            (C := fun c ↦ c.IsCycle ∧ c.length ≤ i) .nil h₁ .nil
        · obtain ⟨_, p₁, c, b, hw_eq, _, _, _, _⟩ := closed_walk_split_noncycle w hcyc (by omega)
          have ih_c := relHomotopic_nil_of_cycle_length_le i (n - 1) c (by omega) (by omega)
          have ih_w := relHomotopic_nil_of_cycle_length_le i (n - 1)
            (p₁.append b) (by omega) (by omega)
          rw [hw_eq]; exact ((ih_c.append_right b).append_left p₁).trans (by simpa using ih_w)

private lemma mk_append_conj_eq_mul {G : SimpleGraph V} {x u v u' : V}
    (p : G.Walk x u) (a : G.Walk u v) (c : G.Walk v v) (b : G.Walk v u') (q : G.Walk u' x) :
    (RelHomotopyClass.mk (C := fun _ ↦ False) (p.append ((a.append (c.append b)).append q)) :
        RelFundamentalGroup G (fun _ ↦ False) x) =
      RelHomotopyClass.mk ((p.append a).append (c.append (p.append a).reverse)) *
        RelHomotopyClass.mk (p.append ((a.append b).append q)) := by
  rw [relFundamentalGroup_mul_mk, RelHomotopyClass.mk_eq_mk_iff]
  have hcan := ((Walk.RelHomotopic.reverse_append_self (C := fun _ ↦ False)
    (p.append a)).symm.append_right (b.append q)).append_left c
  simpa [Walk.append_assoc] using hcan.append_left (p.append a)

private lemma mk_conj_mem_normalClosure_cycles {G : SimpleGraph V} (x : V) (i : ℕ) :
    ∀ n : ℕ, ∀ {y : V} (r : G.Walk x y) (w : G.Walk y y), w.length ≤ n → w.length ≤ i →
      (RelHomotopyClass.mk (C := fun _ ↦ False) (r.append (w.append r.reverse)) :
        RelFundamentalGroup G (fun _ ↦ False) x) ∈
        Subgroup.normalClosure { u | ∃ (y₀ : V) (r₀ : G.Walk x y₀) (c : G.Walk y₀ y₀),
          c.IsCycle ∧ c.length ≤ i ∧
          u = RelHomotopyClass.mk (C := fun _ ↦ False) (r₀.append (c.append r₀.reverse)) }
  | n, y, r, w, hn, hi => by
    by_cases hnil : w = .nil
    · subst hnil
      rw [show (RelHomotopyClass.mk (C := fun _ ↦ False)
          (r.append ((Walk.nil : G.Walk y y).append r.reverse)) :
          RelFundamentalGroup G (fun _ ↦ False) x) = 1 from by
        rw [relFundamentalGroup_one, RelHomotopyClass.mk_eq_mk_iff]
        exact Walk.RelHomotopic.self_append_reverse r]; exact Subgroup.one_mem _
    · by_cases hcyc : w.IsCycle
      · exact Subgroup.subset_normalClosure ⟨y, r, w, hcyc, hi, rfl⟩
      · by_cases h3 : w.length < 3
        · obtain ⟨_, h₁, _, rfl⟩ := closed_walk_lt_three_backtrack w hnil h3
          rw [show (RelHomotopyClass.mk (C := fun _ ↦ False)
              (r.append ((Walk.cons h₁ (.cons h₁.symm .nil)).append r.reverse)) :
              RelFundamentalGroup G (fun _ ↦ False) x) = 1 from by
            rw [relFundamentalGroup_one, RelHomotopyClass.mk_eq_mk_iff]
            exact (Walk.RelHomotopic.cancel_backtrack r h₁ r.reverse).trans
              (Walk.RelHomotopic.self_append_reverse r)]; exact Subgroup.one_mem _
        · obtain ⟨_, p₁, c, b, hw_eq, _, _, _, _⟩ := closed_walk_split_noncycle w hcyc (by omega)
          rw [show (RelHomotopyClass.mk (C := fun _ ↦ False) (r.append (w.append r.reverse)) :
              RelFundamentalGroup G (fun _ ↦ False) x) =
              RelHomotopyClass.mk ((r.append p₁).append (c.append (r.append p₁).reverse)) *
              RelHomotopyClass.mk (r.append ((p₁.append b).append r.reverse)) from by
            simpa [hw_eq] using mk_append_conj_eq_mul r p₁ c b r.reverse]
          exact Subgroup.mul_mem _
            (mk_conj_mem_normalClosure_cycles x i (n - 1) (r.append p₁) c (by omega) (by omega))
            (mk_conj_mem_normalClosure_cycles x i (n - 1) r (p₁.append b) (by omega) (by omega))

/-- **Cycle-Generator Presentation**: `G.lewisSubgroup x i` equals the normal closure of all
conjugated simple cycles of length at most `i`. -/
theorem lewisSubgroup_eq_normalClosure_cycles (G : SimpleGraph V) (x : V) (i : ℕ) :
    G.lewisSubgroup x i = Subgroup.normalClosure
      { u : RelFundamentalGroup G (fun _ ↦ False) x |
        ∃ (y : V) (r : G.Walk x y) (c : G.Walk y y), c.IsCycle ∧ c.length ≤ i ∧
          u = RelHomotopyClass.mk (r.append (c.append r.reverse)) } := by
  refine le_antisymm ?_ ?_
  · rw [lewisSubgroup_def, Subgroup.closure_le]; intro u hu
    induction u using relFundamentalGroup_ind with | h w =>
    set r := w.reduce.cyclicallyReducedStem w.isReduced_reduce
    set q := w.reduce.cyclicallyReducedCore w.isReduced_reduce
    have hu_eq : (RelHomotopyClass.mk (C := fun _ ↦ False) w :
        RelFundamentalGroup G (fun _ ↦ False) x) =
        RelHomotopyClass.mk (r.append (q.append r.reverse)) := by
      rw [← Walk.eq_cyclicallyReduced_decomp w.isReduced_reduce, RelHomotopyClass.mk_eq_mk_iff]
      exact w.reduce_relHomotopic.symm
    have hu' : q.length ≤ i := by
      rw [← RelFundamentalGroup.essentialLength_mk_conj_of_isCyclicallyReduced r
        (Walk.cyclicallyReducedCore_isCyclicallyReduced w.isReduced_reduce), ← hu_eq]; exact hu
    rw [hu_eq]; exact mk_conj_mem_normalClosure_cycles x i _ _ _ le_rfl hu'
  · refine Subgroup.normalClosure_le_normal ?_; rintro u ⟨y, r, c, hc, hlen, rfl⟩
    refine Subgroup.subset_closure ?_
    change RelFundamentalGroup.essentialLength
      (RelHomotopyClass.mk (C := fun _ ↦ False) (r.append (c.append r.reverse))) ≤ i
    rw [RelFundamentalGroup.essentialLength_mk_conj_of_isCyclicallyReduced r hc.isCyclicallyReduced]
    exact hlen

private def ofEmptyFun (G : SimpleGraph V) (C : ∀ {v : V}, G.Walk v v → Prop) (x : V) :
    RelFundamentalGroup G (fun _ ↦ False) x → RelFundamentalGroup G C x :=
  Quotient.lift (fun w ↦ RelHomotopyClass.mk (C := C) w)
    fun _ _ h ↦ RelHomotopyClass.mk_eq_mk_iff.mpr (h.mono fun _ hc ↦ hc.elim)

private lemma ofEmptyFun_mk (G : SimpleGraph V) (C : ∀ {v : V}, G.Walk v v → Prop)
    {x : V} (w : G.Walk x x) :
    ofEmptyFun G C x (RelHomotopyClass.mk w) = RelHomotopyClass.mk w := by
  rw [ofEmptyFun, RelHomotopyClass.mk_def]; rfl

/-- Canonical surjective homomorphism from `RelFundamentalGroup G (fun _ ↦ False) x` onto
`RelFundamentalGroup G C x` for any $2$-cell family `C`. -/
def RelFundamentalGroup.ofEmpty (G : SimpleGraph V) (C : ∀ {v : V}, G.Walk v v → Prop)
    (x : V) : RelFundamentalGroup G (fun _ ↦ False) x →* RelFundamentalGroup G C x where
  toFun := ofEmptyFun G C x
  map_one' := by rw [relFundamentalGroup_one, ofEmptyFun_mk, relFundamentalGroup_one]
  map_mul' a b := by
    induction a using relFundamentalGroup_ind with | h _ =>
    induction b using relFundamentalGroup_ind with | h _ =>
    simp only [relFundamentalGroup_mul_mk, ofEmptyFun_mk]

@[simp, grind =] theorem RelFundamentalGroup.ofEmpty_mk (G : SimpleGraph V)
    (C : ∀ {v : V}, G.Walk v v → Prop) {x : V} (w : G.Walk x x) :
    RelFundamentalGroup.ofEmpty G C x (RelHomotopyClass.mk (C := fun _ ↦ False) w) =
      RelHomotopyClass.mk (C := C) w := by
  rw [RelFundamentalGroup.ofEmpty, MonoidHom.coe_mk, OneHom.coe_mk, ofEmptyFun_mk]

theorem RelFundamentalGroup.ofEmpty_surjective (G : SimpleGraph V)
    (C : ∀ {v : V}, G.Walk v v → Prop) (x : V) :
    Function.Surjective (RelFundamentalGroup.ofEmpty G C x) := by
  intro y; induction y using relFundamentalGroup_ind with
  | h w => exact ⟨RelHomotopyClass.mk w, RelFundamentalGroup.ofEmpty_mk G C w⟩

private lemma ker_ofEmpty_cycles_eq_lewisSubgroup (G : SimpleGraph V) (x : V) (i : ℕ) :
    MonoidHom.ker (RelFundamentalGroup.ofEmpty G (fun c ↦ c.IsCycle ∧ c.length ≤ i) x) =
      G.lewisSubgroup x i := by
  refine le_antisymm ?_ ?_
  · intro u hu; induction u using relFundamentalGroup_ind with | h w =>
    rw [MonoidHom.mem_ker, RelFundamentalGroup.ofEmpty_mk, relFundamentalGroup_one,
      RelHomotopyClass.mk_eq_mk_iff] at hu
    have hgen : ∀ {u' v' : V} {w₁ w₂ : G.Walk u' v'},
        w₁.RelHomotopic (fun c ↦ c.IsCycle ∧ c.length ≤ i) w₂ →
        ∀ (p : G.Walk x u') (q : G.Walk v' x),
          (QuotientGroup.mk (RelHomotopyClass.mk (C := fun _ ↦ False)
            (p.append (w₁.append q))) :
            RelFundamentalGroup G (fun _ ↦ False) x ⧸ G.lewisSubgroup x i) =
          QuotientGroup.mk (RelHomotopyClass.mk (C := fun _ ↦ False)
            (p.append (w₂.append q))) := by
      intro u' v' w₁ w₂ h p q; induction h generalizing p q with
      | refl _ => rfl | symm _ ih => exact (ih p q).symm
      | trans _ _ ih₁ ih₂ => exact (ih₁ p q).trans (ih₂ p q)
      | cancel_backtrack a hadj b =>
        refine congrArg QuotientGroup.mk (RelHomotopyClass.mk_eq_mk_iff.mpr ?_)
        rw [← Walk.append_assoc a _ q, Walk.cons_append, Walk.cons_append, Walk.append_assoc p a,
          ← Walk.append_assoc a b q, Walk.append_assoc p a]
        exact Walk.RelHomotopic.cancel_backtrack (C := fun _ ↦ False) (p.append a) hadj (b.append q)
      | @cell z a c hc b =>
        rw [mk_append_conj_eq_mul p a c b q, QuotientGroup.mk_mul,
          (QuotientGroup.eq_one_iff _).mpr (by
            rw [lewisSubgroup_eq_normalClosure_cycles]
            exact Subgroup.subset_normalClosure ⟨z, p.append a, c, hc.1, hc.2, rfl⟩), one_mul]
    have hq := hgen hu .nil .nil; simp only [Walk.nil_append, Walk.append_nil] at hq
    rw [← relFundamentalGroup_one, QuotientGroup.mk_one, QuotientGroup.eq_one_iff] at hq; exact hq
  · rw [lewisSubgroup_eq_normalClosure_cycles]; refine Subgroup.normalClosure_le_normal ?_
    rintro u ⟨y, r, c, hc, hlen, rfl⟩
    rw [SetLike.mem_coe, MonoidHom.mem_ker, RelFundamentalGroup.ofEmpty_mk, relFundamentalGroup_one,
      RelHomotopyClass.mk_eq_mk_iff]; exact Walk.relHomotopic_nil_of_conj_cell r ⟨hc, hlen⟩

/-- **Quotient Presentation Theorem**: the quotient of $\pi_1(G, \emptyset, x)$ by the Lewis
subgroup $N_i(G, x)$ is canonically isomorphic to $\pi_1(G, \mathcal{C}_{\le i}, x)$. -/
noncomputable def relFundamentalGroupQuotientEquiv (G : SimpleGraph V) (x : V) (i : ℕ) :
    RelFundamentalGroup G (fun _ ↦ False) x ⧸ G.lewisSubgroup x i ≃*
      RelFundamentalGroup G (fun c ↦ c.IsCycle ∧ c.length ≤ i) x :=
  (QuotientGroup.quotientMulEquivOfEq (ker_ofEmpty_cycles_eq_lewisSubgroup G x i).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (RelFundamentalGroup.ofEmpty_surjective G _ x))

private lemma relHomotopic_cycles_of_length_le {G : SimpleGraph V} {i : ℕ} {u v : V}
    {w₁ w₂ : G.Walk u v} (h : w₁.RelHomotopic (fun c ↦ c.length ≤ i) w₂) :
    w₁.RelHomotopic (fun c ↦ c.IsCycle ∧ c.length ≤ i) w₂ := by
  induction h with
  | refl _ => exact .refl _ | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cancel_backtrack p hadj q => exact .cancel_backtrack p hadj q
  | @cell _ p c hc q =>
    simpa using
      ((relHomotopic_nil_of_cycle_length_le i c.length c le_rfl hc).append_right q).append_left p

/-- Equivalence of relative simple connectivity for simple cycles of length `≤ i` vs all closed
walks of length `≤ i`. -/
theorem isRelSimplyConnected_cycles_length_le_iff (G : SimpleGraph V) (i : ℕ) :
    G.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ i) ↔
      G.IsRelSimplyConnected (fun c ↦ c.length ≤ i) := by
  rw [isRelSimplyConnected_iff, isRelSimplyConnected_iff]
  exact ⟨fun ⟨hc, hn⟩ ↦ ⟨hc, fun w ↦ (hn w).mono fun _ h ↦ h.2⟩,
    fun ⟨hc, hn⟩ ↦ ⟨hc, fun w ↦ relHomotopic_cycles_of_length_le (hn w)⟩⟩

/-- In a connected graph, `G.lewisSubgroup x i = ⊤` if and only if attaching all cycles of
length at most `i` makes `G` simply connected. -/
theorem lewisSubgroup_eq_top_iff_isRelSimplyConnected {G : SimpleGraph V} (hG : G.Connected)
    (x : V) (i : ℕ) :
    G.lewisSubgroup x i = ⊤ ↔ G.IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ i) := by
  constructor
  · intro htop; refine isRelSimplyConnected_of_connected_basepoint G _ hG x fun w ↦ ?_
    have hmem : (RelHomotopyClass.mk (C := fun _ ↦ False) w :
        RelFundamentalGroup G (fun _ ↦ False) x) ∈
        MonoidHom.ker (RelFundamentalGroup.ofEmpty G (fun c ↦ c.IsCycle ∧ c.length ≤ i) x) := by
      rw [ker_ofEmpty_cycles_eq_lewisSubgroup, htop]; exact Subgroup.mem_top _
    rwa [MonoidHom.mem_ker, RelFundamentalGroup.ofEmpty_mk, relFundamentalGroup_one,
      RelHomotopyClass.mk_eq_mk_iff] at hmem
  · intro hsc; rw [eq_top_iff]; intro u _
    rw [← ker_ofEmpty_cycles_eq_lewisSubgroup, MonoidHom.mem_ker]
    have := hsc.subsingleton_relFundamentalGroup x; exact Subsingleton.elim _ _

/-- Variant of `lewisSubgroup_eq_top_iff_isRelSimplyConnected` for all closed walks of length
`≤ i`. -/
theorem lewisSubgroup_eq_top_iff_isRelSimplyConnected_length_le {G : SimpleGraph V}
    (hG : G.Connected) (x : V) (i : ℕ) :
    G.lewisSubgroup x i = ⊤ ↔ G.IsRelSimplyConnected (fun c ↦ c.length ≤ i) :=
  (lewisSubgroup_eq_top_iff_isRelSimplyConnected hG x i).trans
    (isRelSimplyConnected_cycles_length_le_iff G i)

end LewisSubgroup

/-! ### 4. Co-Tree Free-Group Isomorphism -/

section CoTreeFreeGroup

variable {V : Type*}

/-- Every tree has a combinatorially simply connected $1$-skeleton. -/
theorem IsTree.isRelSimplyConnected_false {T : SimpleGraph V} (hT : T.IsTree) :
    T.IsRelSimplyConnected (fun _ ↦ False) := by
  obtain ⟨o⟩ := hT.connected.nonempty
  refine isRelSimplyConnected_of_connected_basepoint T _ hT.connected o fun w ↦ ?_
  have hwalk : ∀ {u v : V} (p : T.Walk u v),
      p.RelHomotopic (fun _ ↦ False) ((hT.uniquePath o u).reverse.append (hT.uniquePath o v)) := by
    intro u v p; induction p with
    | nil => exact (Walk.RelHomotopic.reverse_append_self _).symm
    | @cons u z v h _ ih =>
      have hstep : (Walk.cons h (.nil : T.Walk z z)).RelHomotopic (fun _ ↦ False)
          ((hT.uniquePath o u).reverse.append (hT.uniquePath o z)) := by
        rcases (hT.adj_iff_isChild_or_isChild (o := o)).mp h with hc | hc
        · rw [hT.isAcyclic.path_concat (hT.uniquePath_isPath o u) (hT.uniquePath_isPath o z) h
            hc.isAncestor, Walk.concat_eq_append]
          simpa [Walk.append_assoc] using (Walk.RelHomotopic.reverse_append_self
            (C := fun _ ↦ False) (hT.uniquePath o u)).symm.append_right (Walk.cons h .nil)
        · rw [hT.isAcyclic.path_concat (hT.uniquePath_isPath o z) (hT.uniquePath_isPath o u)
            h.symm hc.isAncestor, Walk.reverse_concat, Walk.cons_append]
          simpa using (Walk.RelHomotopic.reverse_append_self (C := fun _ ↦ False)
            (hT.uniquePath o z)).symm.append_left (Walk.cons h .nil)
      have hmid : (((hT.uniquePath o u).reverse.append (hT.uniquePath o z)).append
          ((hT.uniquePath o z).reverse.append (hT.uniquePath o v))).RelHomotopic (fun _ ↦ False)
          ((hT.uniquePath o u).reverse.append (hT.uniquePath o v)) := by
        simpa [Walk.append_assoc] using ((Walk.RelHomotopic.self_append_reverse
          (C := fun _ ↦ False) (hT.uniquePath o z)).append_right
          (hT.uniquePath o v)).append_left (hT.uniquePath o u).reverse
      exact (hstep.append ih).trans hmid
  simpa [hT.uniquePath_self] using hwalk w

private noncomputable def dartToFree {G T : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    FreeGroup ((G.coTree T).edgeSet) := by
  classical exact if hT : T.Adj u v then 1 else
    let e : (G.coTree T).edgeSet := ⟨s(u, v), (coTree_adj G T u v).mpr ⟨h, hT⟩⟩
    if u = e.val.out.1 then FreeGroup.of e else (FreeGroup.of e)⁻¹

private lemma dartToFree_of_tree {G T : SimpleGraph V} {u v : V} (h : G.Adj u v) (hT : T.Adj u v) :
    dartToFree (T := T) h = 1 := by classical simp [dartToFree, hT]

private lemma dartToFree_mul_symm {G T : SimpleGraph V} {u v : V} (h : G.Adj u v) :
    dartToFree (T := T) h * dartToFree (T := T) h.symm = 1 := by
  classical
  by_cases hT : T.Adj u v
  · rw [dartToFree_of_tree h hT, dartToFree_of_tree h.symm hT.symm, mul_one]
  · have hT' : ¬T.Adj v u := fun hvu ↦ hT hvu.symm
    let e : (G.coTree T).edgeSet := ⟨s(u, v), (coTree_adj G T u v).mpr ⟨h, hT⟩⟩
    let e' : (G.coTree T).edgeSet := ⟨s(v, u), (coTree_adj G T v u).mpr ⟨h.symm, hT'⟩⟩
    have he_eq : e = e' := Subtype.ext Sym2.eq_swap
    simp only [dartToFree, hT, hT', ↓reduceDIte]
    change (if u = e.val.out.1 then FreeGroup.of e else (FreeGroup.of e)⁻¹) *
      (if v = e'.val.out.1 then FreeGroup.of e' else (FreeGroup.of e')⁻¹) = 1
    simp only [← he_eq]
    rcases Sym2.eq_iff.mp (Sym2.mk_fst_out_snd_out e.val) with ⟨h1, _⟩ | ⟨h1, _⟩ <;>
      simp [h1, h.ne, h.ne.symm]

private noncomputable def walkToFree {G T : SimpleGraph V} :
    ∀ {u v : V}, G.Walk u v → FreeGroup ((G.coTree T).edgeSet)
  | _, _, .nil => 1 | _, _, .cons h p => dartToFree (T := T) h * walkToFree p

private lemma walkToFree_append {G T : SimpleGraph V} {u v w : V} :
    ∀ (p : G.Walk u v) (q : G.Walk v w),
      walkToFree (T := T) (p.append q) = walkToFree (T := T) p * walkToFree (T := T) q
  | .nil, _ => by simp [walkToFree]
  | .cons _ p', q => by simp [walkToFree, walkToFree_append p' q, mul_assoc]

private lemma walkToFree_reverse {G T : SimpleGraph V} {u v : V} :
    ∀ (p : G.Walk u v), walkToFree (T := T) p.reverse = (walkToFree (T := T) p)⁻¹
  | .nil => by simp [walkToFree]
  | .cons h p' => by
    simp only [Walk.reverse_cons, walkToFree_append, walkToFree, mul_one,
      walkToFree_reverse p', mul_inv_rev]
    congr 1; exact eq_inv_of_mul_eq_one_right (dartToFree_mul_symm h)

private lemma walkToFree_mapLe {G T : SimpleGraph V} (hTG : T ≤ G) {u v : V} :
    ∀ (p : T.Walk u v), walkToFree (T := T) (p.mapLe hTG) = 1
  | .nil => rfl
  | .cons h p' => by
    simp only [Walk.mapLe, Walk.map_cons, Hom.ofLE_apply]
    change dartToFree (hTG h) * walkToFree (p'.mapLe hTG) = 1
    rw [dartToFree_of_tree (hTG h) h, walkToFree_mapLe hTG p', mul_one]

private lemma walkToFree_eq_of_relHomotopic {G T : SimpleGraph V} {u v : V}
    {w₁ w₂ : G.Walk u v} (h : w₁.RelHomotopic (fun _ ↦ False) w₂) :
    walkToFree (T := T) w₁ = walkToFree (T := T) w₂ := by
  induction h with
  | refl _ => rfl | symm _ ih => exact ih.symm | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cancel_backtrack p hadj q =>
    simp only [walkToFree_append, walkToFree]
    rw [← mul_assoc (dartToFree hadj), dartToFree_mul_symm hadj, one_mul]
  | cell _ hc _ => exact hc.elim

private noncomputable def toFreeFun (G T : SimpleGraph V) (x : V) :
    RelFundamentalGroup G (fun _ ↦ False) x → FreeGroup ((G.coTree T).edgeSet) :=
  Quotient.lift (walkToFree (T := T)) fun _ _ h ↦ walkToFree_eq_of_relHomotopic h

private lemma toFreeFun_mk (G T : SimpleGraph V) {x : V} (w : G.Walk x x) :
    toFreeFun G T x (RelHomotopyClass.mk w) = walkToFree (T := T) w := by
  rw [toFreeFun, RelHomotopyClass.mk_def]; rfl

private noncomputable def chordLoop {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    (x : V) (e : (G.coTree T).edgeSet) : G.Walk x x :=
  have he : (G.coTree T).Adj e.val.out.1 e.val.out.2 := by
    rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact e.property
  ((hT.uniquePath x e.val.out.1).mapLe hTG).append
    (.cons he.1 ((hT.uniquePath x e.val.out.2).mapLe hTG).reverse)

private lemma chordLoop_eq {G T : SimpleGraph V} (hTG : T ≤ G) (hT : T.IsTree)
    {x u v a z : V} (hu : u = a) (hv : v = z) (hadj : G.Adj u v) (h : G.Adj a z) :
    ((hT.uniquePath x u).mapLe hTG).append (.cons hadj ((hT.uniquePath x v).mapLe hTG).reverse) =
      ((hT.uniquePath x a).mapLe hTG).append (.cons h ((hT.uniquePath x z).mapLe hTG).reverse) := by
  subst hu; subst hv; rfl

/-- **Co-Tree Free-Group Isomorphism**: for any spanning tree `T ≤ G`, $\pi_1(G, \emptyset, x)$
is canonically isomorphic to the free group on the co-tree edge set `(G.coTree T).edgeSet`. -/
noncomputable def RelFundamentalGroup.coTreeMulEquiv {G T : SimpleGraph V}
    (hTG : T ≤ G) (hT : T.IsTree) (x : V) :
    RelFundamentalGroup G (fun _ ↦ False) x ≃* FreeGroup ((G.coTree T).edgeSet) := by
  let toFree : RelFundamentalGroup G (fun _ ↦ False) x →* FreeGroup ((G.coTree T).edgeSet) :=
    MonoidHom.mk' (toFreeFun G T x) fun a b ↦ by
      induction a using relFundamentalGroup_ind with | h _ =>
      induction b using relFundamentalGroup_ind with | h _ =>
      simp only [relFundamentalGroup_mul_mk, toFreeFun_mk, walkToFree_append]
  let fromFree : FreeGroup ((G.coTree T).edgeSet) →* RelFundamentalGroup G (fun _ ↦ False) x :=
    FreeGroup.lift fun e ↦ RelHomotopyClass.mk (chordLoop hTG hT x e)
  have hto_mk : ∀ w : G.Walk x x, toFree (RelHomotopyClass.mk w) = walkToFree (T := T) w :=
    fun w ↦ by rw [MonoidHom.mk'_apply, toFreeFun_mk]
  refine MonoidHom.toMulEquiv toFree fromFree ?_ ?_
  · ext u; induction u using relFundamentalGroup_ind with | h w =>
    have hwalk : ∀ {a b : V} (p : G.Walk a b),
        fromFree (walkToFree (T := T) p) =
          RelHomotopyClass.mk (((hT.uniquePath x a).mapLe hTG).append
            (p.append ((hT.uniquePath x b).mapLe hTG).reverse)) := by
      intro a b p; induction p with
      | nil =>
        rw [walkToFree, map_one, relFundamentalGroup_one, RelHomotopyClass.mk_eq_mk_iff]
        exact (Walk.RelHomotopic.self_append_reverse _).symm
      | @cons a z b h p' ih =>
        rw [walkToFree, map_mul, ih]
        have hstep : fromFree (dartToFree (T := T) h) =
            RelHomotopyClass.mk (((hT.uniquePath x a).mapLe hTG).append
              (.cons h ((hT.uniquePath x z).mapLe hTG).reverse)) := by
          classical
          by_cases hTadj : T.Adj a z
          · rw [dartToFree_of_tree h hTadj, map_one, relFundamentalGroup_one,
              RelHomotopyClass.mk_eq_mk_iff]
            have hG := (hT.isRelSimplyConnected_false.relHomotopic_nil
              ((hT.uniquePath x a).append (.cons hTadj (hT.uniquePath x z).reverse))).map
              (D := fun _ ↦ False) (Hom.ofLE hTG) fun _ hc ↦ hc.elim
            simpa [Walk.map_append, Walk.mapLe, Walk.reverse_mapLe] using hG.symm
          · let e : (G.coTree T).edgeSet := ⟨s(a, z), (coTree_adj G T a z).mpr ⟨h, hTadj⟩⟩
            have hout : s(e.val.out.1, e.val.out.2) = s(a, z) := Sym2.mk_fst_out_snd_out _
            simp only [dartToFree, hTadj, ↓reduceDIte]; split_ifs with ha
            · have hz : z = e.val.out.2 := (Sym2.eq_iff.mp hout).elim
                (fun h' ↦ h'.2.symm) fun h' ↦ (h.ne (ha.trans h'.1)).elim
              change fromFree (FreeGroup.of e) = _; dsimp only [fromFree]
              rw [FreeGroup.lift_apply_of]
              exact congrArg RelHomotopyClass.mk (chordLoop_eq hTG hT ha.symm hz.symm _ h)
            · rcases Sym2.eq_iff.mp hout with ⟨h1, _⟩ | ⟨h1, h2⟩
              · exact (ha h1.symm).elim
              · change fromFree (FreeGroup.of e)⁻¹ = _; dsimp only [fromFree]
                rw [map_inv, FreeGroup.lift_apply_of, relFundamentalGroup_inv_mk]
                refine congrArg RelHomotopyClass.mk ?_
                simp only [chordLoop, Walk.reverse_append, Walk.reverse_cons,
                  Walk.reverse_reverse, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
                exact chordLoop_eq hTG hT h2 h1 _ h
        rw [hstep, relFundamentalGroup_mul_mk, RelHomotopyClass.mk_eq_mk_iff]
        have hcan := ((Walk.RelHomotopic.reverse_append_self (C := fun _ ↦ False)
          ((hT.uniquePath x z).mapLe hTG)).append_right
          (p'.append ((hT.uniquePath x b).mapLe hTG).reverse)).append_left
          (((hT.uniquePath x a).mapLe hTG).append (.cons h .nil))
        simpa [← Walk.append_assoc, Walk.cons_append] using hcan
    simpa [hto_mk, hT.uniquePath_self, Walk.mapLe] using hwalk w
  · ext e
    have he : (G.coTree T).Adj e.val.out.1 e.val.out.2 := by
      rw [← mem_edgeSet, Sym2.mk_fst_out_snd_out]; exact e.property
    have hnotT : ¬T.Adj e.val.out.1 e.val.out.2 := ((coTree_adj G T _ _).mp he).2
    have hd : dartToFree (T := T) he.1 = FreeGroup.of e := by
      classical
      let e' : (G.coTree T).edgeSet :=
        ⟨s(e.val.out.1, e.val.out.2), (coTree_adj G T _ _).mpr ⟨he.1, hnotT⟩⟩
      have he_eq : e' = e := Subtype.ext (Sym2.mk_fst_out_snd_out e.val)
      simp only [dartToFree, hnotT, ↓reduceDIte]
      change (if e.val.out.1 = e'.val.out.1 then FreeGroup.of e' else (FreeGroup.of e')⁻¹) = _
      simp [congrArg (fun z : (G.coTree T).edgeSet ↦ z.val.out.1) he_eq.symm, he_eq]
    rw [MonoidHom.comp_apply]; dsimp only [fromFree]; rw [FreeGroup.lift_apply_of, hto_mk]
    simp only [chordLoop, walkToFree_append, walkToFree, walkToFree_reverse, walkToFree_mapLe,
      inv_one, one_mul, mul_one, hd, MonoidHom.id_apply]

/-- **Cyclomatic Rank Presentation**: for a finite connected simple graph `G`,
$\pi_1(G, \emptyset, x)$ is isomorphic to a free group on $|E(G)| + 1 - |V|$ generators. -/
theorem RelFundamentalGroup.nonempty_mulEquiv_freeGroup_fin {G : SimpleGraph V}
    [Fintype V] [Fintype G.edgeSet] (hG : G.Connected) (x : V) :
    Nonempty (RelFundamentalGroup G (fun _ ↦ False) x ≃*
      FreeGroup (Fin (G.edgeFinset.card + 1 - Fintype.card V))) := by
  classical
  obtain ⟨T, hTG, hT⟩ := hG.exists_spanning_tree
  have hcard : Fintype.card (G.coTree T).edgeSet = G.edgeFinset.card + 1 - Fintype.card V := by
    have := card_edgeFinset_coTree_add_card_verts hTG hT; rw [card_edgeSet]; omega
  exact ⟨(RelFundamentalGroup.coTreeMulEquiv hTG hT x).trans
    (FreeGroup.freeGroupCongr (Fintype.equivFinOfCardEq hcard))⟩

end CoTreeFreeGroup

/-! ### 5. Walk Basepoint Cost Function -/

section BaseCost

variable {V : Type*} {G : SimpleGraph V}

/-- Basepoint distance cost of a walk `w`: sum of `G.dist x y` over non-initial vertices `y`. -/
@[expose] noncomputable def Walk.baseCost {u v : V} (w : G.Walk u v) (x : V) : ℕ :=
  match w with | .nil => 0 | .cons (v := y) _ p => G.dist x y + p.baseCost x

/-- The basepoint cost of a trivial walk is `0`. -/
@[simp, grind =] theorem Walk.baseCost_nil (u x : V) :
    (Walk.nil : G.Walk u u).baseCost x = 0 := rfl

/-- Recurrence for `Walk.baseCost` along `Walk.cons`. -/
@[simp, grind =] theorem Walk.baseCost_cons {u v w : V} (h : G.Adj u v) (p : G.Walk v w)
    (x : V) : (Walk.cons h p).baseCost x = G.dist x v + p.baseCost x := rfl

/-- Additivity of `Walk.baseCost` under walk concatenation. -/
@[simp, grind =] theorem Walk.baseCost_append {u v w : V} (p : G.Walk u v) (q : G.Walk v w)
    (x : V) : (p.append q).baseCost x = p.baseCost x + q.baseCost x := by
  induction p with | nil => simp | cons _ _ ih => simp [ih, Nat.add_assoc]

/-- In a connected graph, a closed walk has zero basepoint cost if and only if it is trivial. -/
theorem Walk.baseCost_eq_zero_iff (hG : G.Connected) {u : V} (w : G.Walk u u) (x : V) :
    w.baseCost x = 0 ↔ w = .nil := by
  refine ⟨fun h0 ↦ ?_, fun hnil ↦ by subst hnil; rfl⟩
  match w with
  | .nil => rfl | .cons h₁ .nil => exact (G.ne_of_adj h₁ rfl).elim
  | .cons _ (.cons h₂ _) =>
    exfalso; simp only [Walk.baseCost_cons, Nat.add_eq_zero_iff] at h0
    exact h₂.ne ((hG.dist_eq_zero_iff.mp h0.1).symm.trans (hG.dist_eq_zero_iff.mp h0.2.1))

/-- Replacing a middle subwalk by one of strictly smaller basepoint cost strictly reduces cost. -/
theorem Walk.baseCost_replace_middle {x u a b v : V} (p : G.Walk u a)
    {m m' : G.Walk a b} (q : G.Walk b v) (hm : m'.baseCost x < m.baseCost x) :
    (p.append (m'.append q)).baseCost x < (p.append (m.append q)).baseCost x := by
  simp only [Walk.baseCost_append]; omega

end BaseCost

/-! ### 6. Concrete Non-Vacuity and Separation Witnesses -/

section Witnesses

private lemma isCycle_of_length_eq_three {V : Type*} {G : SimpleGraph V} {v : V}
    (c : G.Walk v v) (hlen : c.length = 3) : c.IsCycle :=
  match c with
  | .cons h₁ (.cons h₂ (.cons h₃ .nil)) => Walk.isCycle_iff_isPath_tail_and_le_length.mpr
      ⟨by simp [Walk.isPath_def, h₂.ne, h₃.ne, h₁.ne.symm], by simp⟩
  | .nil | .cons _ .nil | .cons _ (.cons _ .nil)
  | .cons _ (.cons _ (.cons _ (.cons _ _))) => by simp at hlen

private lemma relHomotopic_of_append_reverse_eq_cell {V : Type*} {G : SimpleGraph V}
    {C : ∀ {v : V}, G.Walk v v → Prop} {u v : V} {w r : G.Walk u v} {c : G.Walk u u}
    (heq : w.append r.reverse = c) (hc : C c) : w.RelHomotopic C r :=
  have h1 : w.RelHomotopic C (c.append r) := by
    rw [← heq, ← Walk.append_assoc]
    simpa using (Walk.RelHomotopic.reverse_append_self (C := C) r).symm.append_left w
  h1.trans (by simpa using Walk.RelHomotopic.cell (C := C) .nil hc r)

private lemma isRelSimplyConnected_of_spanning_tree_step {V : Type*} {G : SimpleGraph V}
    {C : ∀ {v : V}, G.Walk v v → Prop} (hG : G.Connected) (x : V) (p₀ : ∀ v : V, G.Walk x v)
    (hp₀ : p₀ x = .nil)
    (hstep : ∀ {u z : V} (h : G.Adj u z), ((p₀ u).append (.cons h .nil)).RelHomotopic C (p₀ z)) :
    G.IsRelSimplyConnected C := by
  refine isRelSimplyConnected_of_connected_basepoint G C hG x fun w ↦ ?_
  suffices h : ∀ {u v : V} (q : G.Walk u v), ((p₀ u).append q).RelHomotopic C (p₀ v) by
    simpa [hp₀] using h w
  intro u v q; induction q with
  | nil => simpa using Walk.RelHomotopic.refl _
  | @cons u z v hadj q' ih =>
    rw [show (p₀ u).append (.cons hadj q') = ((p₀ u).append (.cons hadj .nil)).append q' from
      by rw [← Walk.append_assoc, Walk.cons_append, Walk.nil_append]]
    exact ((hstep hadj).append_right q').trans ih

private lemma completeThree_isRelSimplyConnected :
    (⊤ : SimpleGraph (Fin 3)).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 3) := by
  let G : SimpleGraph (Fin 3) := ⊤
  let C : ∀ {v : Fin 3}, G.Walk v v → Prop := fun c ↦ c.IsCycle ∧ c.length ≤ 3
  let p₀ : ∀ v : Fin 3, G.Walk 0 v := fun
    | 0 => .nil | 1 => .cons (by decide) .nil | 2 => .cons (by decide) .nil
  let c₃ : G.Walk 0 0 := .cons (by decide : G.Adj 0 1)
    (.cons (by decide : G.Adj 1 2) (.cons (by decide : G.Adj 2 0) .nil))
  have hc₃ : C c₃ := ⟨isCycle_of_length_eq_three c₃ rfl, by simp [c₃]⟩
  refine isRelSimplyConnected_of_spanning_tree_step (connected_top (V := Fin 3)) 0 p₀ rfl ?_
  intro u z hadj; fin_cases u <;> fin_cases z <;> dsimp at hadj ⊢
  all_goals first
    | exact (G.loopless.irrefl _ hadj).elim | exact .refl _
    | exact Walk.RelHomotopic.cancel_backtrack (C := C) .nil _ .nil
    | exact relHomotopic_of_append_reverse_eq_cell rfl hc₃
    | exact relHomotopic_of_append_reverse_eq_cell (c := c₃.reverse) rfl
        ⟨hc₃.1.reverse, by simp [c₃]⟩

private lemma cycleFour_isRelSimplyConnected :
    (cycleGraph 4).IsRelSimplyConnected (fun c ↦ c.IsCycle ∧ c.length ≤ 4) := by
  let G := cycleGraph 4
  let C : ∀ {v : Fin 4}, G.Walk v v → Prop := fun c ↦ c.IsCycle ∧ c.length ≤ 4
  have h01 : G.Adj 0 1 := cycleGraph_adj.mpr (Or.inr rfl)
  have h12 : G.Adj 1 2 := cycleGraph_adj.mpr (Or.inr rfl)
  have h23 : G.Adj 2 3 := cycleGraph_adj.mpr (Or.inr rfl)
  have h30 : G.Adj 3 0 := cycleGraph_adj.mpr (Or.inr rfl)
  let p₀ : ∀ v : Fin 4, G.Walk 0 v := fun
    | 0 => .nil | 1 => .cons h01 .nil | 2 => .cons h01 (.cons h12 .nil) | 3 => .cons h30.symm .nil
  let c₄ : G.Walk 0 0 := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have hc₄ : C c₄ := ⟨Walk.isCycle_iff_isPath_tail_and_le_length.mpr
    ⟨by rw [Walk.isPath_def]; simp [c₄], by simp [c₄]⟩, by simp [c₄]⟩
  refine isRelSimplyConnected_of_spanning_tree_step
    (connected_cycleGraph_add_one (n := 3)) 0 p₀ rfl ?_
  intro u z hadj; fin_cases u <;> fin_cases z <;> dsimp at hadj ⊢
  all_goals first
    | (exfalso; rw [cycleGraph_adj] at hadj; revert hadj; decide) | exact .refl _
    | exact Walk.RelHomotopic.cancel_backtrack (C := C) .nil _ .nil
    | exact Walk.RelHomotopic.cancel_backtrack (C := C) (.cons h01 .nil) h12 .nil
    | exact relHomotopic_of_append_reverse_eq_cell rfl hc₄
    | exact relHomotopic_of_append_reverse_eq_cell
        (by simp [p₀, c₄, Walk.reverse_cons, Walk.cons_append]) ⟨hc₄.1.reverse, by simp [c₄]⟩

private lemma walk_parity_cycleFour {u v : Fin 4} :
    ∀ w : (cycleGraph 4).Walk u v, (w.length + u.val + v.val) % 2 = 0
  | .nil => by simp; omega
  | .cons (v := b) h w' => by
    have hab : (u.val + b.val) % 2 = 1 := by
      fin_cases u <;> fin_cases b <;> rw [cycleGraph_adj] at h <;> revert h <;> decide
    have := walk_parity_cycleFour w'; simp only [Walk.length_cons]; omega

/-- **Complete Graph $K_3$ Witness**: the triangle `0 → 1 → 2 → 0` separates
`lewisSubgroup (⊤ : SimpleGraph (Fin 3)) 0 2 = ⊥` from
`lewisSubgroup (⊤ : SimpleGraph (Fin 3)) 0 3 = ⊤`, while `0 → 1 → 0` reduces to `.nil`. -/
theorem lewis_witness_completeThree :
    let G : SimpleGraph (Fin 3) := ⊤
    ∃ (c : G.Walk 0 0) (w : G.Walk 0 0),
      c.IsCycle ∧ c.IsCyclicallyReduced ∧
        RelFundamentalGroup.essentialLength (RelHomotopyClass.mk (C := fun _ ↦ False) c) = 3 ∧
        G.lewisSubgroup 0 2 = ⊥ ∧ G.lewisSubgroup 0 3 = ⊤ ∧
        (RelHomotopyClass.mk (C := fun _ ↦ False) c :
          RelFundamentalGroup G (fun _ ↦ False) 0) ∉ G.lewisSubgroup 0 2 ∧
        w.Extends .nil ∧ ¬w.IsReduced ∧ w.reduce = .nil ∧ 0 < w.baseCost 0 := by
  let G : SimpleGraph (Fin 3) := ⊤
  let c : G.Walk 0 0 := .cons (by decide : G.Adj 0 1)
    (.cons (by decide : G.Adj 1 2) (.cons (by decide : G.Adj 2 0) .nil))
  let w : G.Walk 0 0 := .cons (by decide : G.Adj 0 1) (.cons (by decide : G.Adj 1 0) .nil)
  have hc_cyc := isCycle_of_length_eq_three c rfl
  have hbot : G.lewisSubgroup 0 2 = ⊥ := lewisSubgroup_eq_bot_of_le_two G 0 le_rfl
  have hnotmem : (RelHomotopyClass.mk (C := fun _ ↦ False) c :
      RelFundamentalGroup G (fun _ ↦ False) 0) ∉ G.lewisSubgroup 0 2 := by
    rw [hbot, Subgroup.mem_bot, ← RelFundamentalGroup.essentialLength_eq_zero_iff,
      RelFundamentalGroup.essentialLength_mk_of_isCyclicallyReduced hc_cyc.isCyclicallyReduced]
    decide
  have hw_ext : w.Extends .nil := ⟨0, 1, .nil, by decide, .nil, rfl, rfl⟩
  have hw_cost : 0 < w.baseCost 0 := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [Walk.baseCost_eq_zero_iff (connected_top (V := Fin 3)) w 0] at h0; simp [w] at h0
  exact ⟨c, w, hc_cyc, hc_cyc.isCyclicallyReduced,
    RelFundamentalGroup.essentialLength_mk_of_isCyclicallyReduced hc_cyc.isCyclicallyReduced, hbot,
    (lewisSubgroup_eq_top_iff_isRelSimplyConnected (connected_top (V := Fin 3)) 0 3).mpr
      completeThree_isRelSimplyConnected, hnotmem, hw_ext, fun h ↦ h ⟨.nil, hw_ext⟩,
    (Walk.eq_reduce_of_isReduced_of_relHomotopic (Walk.isReduced_nil 0)
      (Walk.relHomotopic_of_extends hw_ext).symm).symm, hw_cost⟩

/-- **Cycle Graph $C_4$ Witness**: `cycleGraph.cycle 1` has essential length `4`, separating
`lewisSubgroup (cycleGraph 4) 0 3 = ⊥` from `lewisSubgroup (cycleGraph 4) 0 4 = ⊤`. -/
theorem lewis_witness_cycleFour :
    let G := cycleGraph 4; let c : G.Walk 0 0 := cycleGraph.cycle 1
    c.IsCycle ∧ c.IsCyclicallyReduced ∧
      RelFundamentalGroup.essentialLength (RelHomotopyClass.mk (C := fun _ ↦ False) c) = 4 ∧
      G.lewisSubgroup 0 3 = ⊥ ∧ G.lewisSubgroup 0 4 = ⊤ ∧
      (RelHomotopyClass.mk (C := fun _ ↦ False) c :
        RelFundamentalGroup G (fun _ ↦ False) 0) ∉ G.lewisSubgroup 0 3 := by
  intro G c; have hc_cyc : c.IsCycle := cycleGraph.isCycle_cycle
  have hlen4 : c.length = 4 := cycleGraph.length_cycle
  have hbot : G.lewisSubgroup 0 3 = ⊥ := by
    rw [lewisSubgroup_eq_normalClosure_cycles, Subgroup.normalClosure_eq_bot_iff]
    rintro u ⟨_, _, d, hd_cyc, _, rfl⟩
    exfalso; have := hd_cyc.three_le_length; have := walk_parity_cycleFour d; omega
  have hnotmem : (RelHomotopyClass.mk (C := fun _ ↦ False) c :
      RelFundamentalGroup G (fun _ ↦ False) 0) ∉ G.lewisSubgroup 0 3 := by
    rw [hbot, Subgroup.mem_bot, ← RelFundamentalGroup.essentialLength_eq_zero_iff,
      RelFundamentalGroup.essentialLength_mk_of_isCyclicallyReduced hc_cyc.isCyclicallyReduced,
      hlen4]
    decide
  exact ⟨hc_cyc, hc_cyc.isCyclicallyReduced,
    (RelFundamentalGroup.essentialLength_mk_of_isCyclicallyReduced
      hc_cyc.isCyclicallyReduced).trans hlen4, hbot,
    (lewisSubgroup_eq_top_iff_isRelSimplyConnected
      (connected_cycleGraph_add_one (n := 3)) 0 4).mpr cycleFour_isRelSimplyConnected, hnotmem⟩

/-- **Path Graph $P_3$ Witness**: `pathGraph 3` is a tree with trivial fundamental group and
`lewisSubgroup (pathGraph 3) 0 0 = ⊤`, while `0 → 1 → 2 → 1 → 0` reduces to `.nil`. -/
theorem lewis_witness_pathThree :
    let G := pathGraph 3
    ∃ w : G.Walk 0 0, G.IsTree ∧ G.IsRelSimplyConnected (fun _ ↦ False) ∧
      Subsingleton (RelFundamentalGroup G (fun _ ↦ False) 0) ∧ G.lewisSubgroup 0 0 = ⊤ ∧
      w ≠ .nil ∧ w.reduce = .nil ∧ 0 < w.baseCost 0 := by
  let G := pathGraph 3
  have htree : G.IsTree := isTree_iff_connected_and_card.mpr
    ⟨connected_pathGraph_add_one (n := 2), by
      have hcard : G.edgeFinset.card = 2 := by decide
      rw [Nat.card_coe_set_eq, ← coe_edgeFinset, Set.ncard_coe_finset, hcard,
        Nat.card_eq_fintype_card]; decide⟩
  have hsc := htree.isRelSimplyConnected_false
  let w : G.Walk 0 0 := .cons (by decide : G.Adj 0 1) (.cons (by decide : G.Adj 1 2)
    (.cons (by decide : G.Adj 2 1) (.cons (by decide : G.Adj 1 0) .nil)))
  have hw_cost : 0 < w.baseCost 0 := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [Walk.baseCost_eq_zero_iff (connected_pathGraph_add_one (n := 2)) w 0] at h0; simp [w] at h0
  exact ⟨w, htree, hsc, hsc.subsingleton_relFundamentalGroup 0,
    (lewisSubgroup_eq_top_iff_isRelSimplyConnected (connected_pathGraph_add_one (n := 2)) 0 0).mpr
      (hsc.mono fun _ hc ↦ hc.elim), by simp [w],
    (Walk.eq_reduce_of_isReduced_of_relHomotopic (Walk.isReduced_nil 0)
      (hsc.relHomotopic_nil w).symm).symm, hw_cost⟩

end Witnesses

end SimpleGraph

end

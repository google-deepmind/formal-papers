/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar's Lean formalization in lefttosolve2/open-math-agents, PR 88555,
including components by yuka30240, dk8827 and AttaQ. Changes include generalization to
arbitrary universes, cardinal bounds, modularization and adaptation to Lean 4.36.
Authors: Chunqing Liu, Chuyu Liu
Authorship is for the adaptation and new contributions in this revision,
not the pre-existing formalization credited above.
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.CardinalInduction
import Mathlib.Tactic.Choose

/-!
# Halfway linkages and the ladder construction

Part of the proof of the undirected infinite Menger theorem of Aharoni and Berger
(*Inventiones Mathematicae* 176 (2009), 1–62). For the statement see
`PaperLib.SimpleGraph.infiniteMenger` in `InfiniteMatching.InfiniteMenger`.
-/

universe z

public section

noncomputable section
open Function (Injective Surjective)
open Subtype (val val_injective)
open SimpleGraph

namespace PaperLib.Menger
variable {V : Type z} {G : SimpleGraph V} {A B : Set V}

namespace Web

section
open Set

open scoped Classical in
lemma IsFree.restrict_to_roof {T : Set V} (k : IsFree G A B) (l : A ⊆ roofSet G B T) :
    IsFree (G.induce (roofSet G B T)) (Set.preimage val A) (Set.preimage val T) := by
  let R := roofSet G B T
  let h : G.induce R ↪g G := SimpleGraph.Embedding.induce _
  intro K s q F H clean Ae sep x E
  let w (i : K) : SimpleGraph.Walk G (s i).1 i.1.1 := (q i).map h.toHom
  have c (i) : SimpleGraph.Walk.support (w i) = (SimpleGraph.Walk.support (q i)).map val :=
    SimpleGraph.Walk.support_map ..
  apply Exists.imp (fun i e => Subtype.ext e)
  apply k.exists_start_eq_of_wave _ _ w F (fun i => (H i).map h.injective) _ _ _ x.1 E
  · intro i
    rw [c, ← List.map_tail, ← List.map_dropLast]
    constructor
    · grind
    · rintro _ n hb
      obtain ⟨v, m, rfl⟩ := List.mem_map.mp n
      have ⟨u, D, o⟩ := v.2 v.1 hb .nil
      exact (clean i).2 v m (show v.1 ∈ T from List.mem_singleton.1 D ▸ o)
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi J
    obtain ⟨u, D, rfl⟩ := List.mem_map.mp (c i ▸ hi)
    have ⟨v, m, eq⟩ := List.mem_map.mp (c j ▸ J)
    exact Set.disjoint_left.mp (Ae ne) D (Subtype.ext eq ▸ m)
  · intro a ha b hb p simple
    have ⟨t, o, mem, only⟩ := CardinalInduction.exists_first_hit_takeUntil p (l ha b hb p)
    let r := p.takeUntil t mem
    have f (z) (n : z ∈ SimpleGraph.Walk.support r) : z ∈ R := by
      by_cases eq : z = t
      · exact eq ▸ subset_roof o
      exact fun y C q =>
        (CardinalInduction.separates_from_nonterminal_of_path (dir := fun _ _ => True) r
              (simple.takeUntil mem) (fun _ _ => trivial) only (fun y C q _ => l ha y C q) z
              n eq).2
          y C q (fun _ _ => trivial)
    have ⟨v, m, I⟩ :=
      sep _ ha _ o (r.induce R f) (isPath_induce_of_support (simple.takeUntil mem) f)
    exact
      ⟨v.1, p.support_takeUntil_subset_support mem (val_mem_support_of_mem_induce m),
        ⟨v, I⟩, rfl⟩
end

namespace CardinalInduction
open Set Cardinal

open scoped Classical in
private lemma exists_disjoint_repair_off_small_set {κ : Cardinal.{z}} (q : Cardinal.aleph0 ≤ κ)
    (E : Set A) (o : #E ≤ κ) (l : A → V → Prop) (c : A → V)
    (r : ∀ a : A, SimpleGraph.Walk G a.1 (c a)) (y : ∀ a, l a (c a)) (x : (DisjointWalks r))
    (b : A → V) (w : ∀ a : A, SimpleGraph.Walk G a.1 (b a))
    (u : ∀ a ∉ E, l a (b a) ∧ (w a).IsPath) (n : (DisjointWalks w)) :
    ∃ (D : Set A) (d : A → V) (p : ∀ a : A, SimpleGraph.Walk G a.1 (d a)),
      E ⊆ D ∧
        #D ≤ κ ∧
          (∀ a, l a (d a) ∧ (p a).IsPath) ∧
            (DisjointWalks p) ∧
              (∀ a ∈ D, SimpleGraph.Walk.support (p a) ⊆ SimpleGraph.Walk.support (r a)) ∧
                ∀ a ∉ D, SimpleGraph.Walk.support (p a) = SimpleGraph.Walk.support (w a) := by
  let P (a : A) := {z | z ∈ SimpleGraph.Walk.support (r a)}
  let Q (a : A) := {z | z ∈ SimpleGraph.Walk.support (w a)}
  have ⟨D, s, t, m⟩ :=
    exists_small_closure_of_intersections q P Q
      (fun a =>
        (Cardinal.le_aleph0_iff_set_countable.2
              (SimpleGraph.Walk.support (r a)).finite_toSet.countable).trans
          q)
      (fun a =>
        (Cardinal.le_aleph0_iff_set_countable.2
              (SimpleGraph.Walk.support (w a)).finite_toSet.countable).trans
          q)
      x n E o
  let f (a : A) : (z : V) × SimpleGraph.Walk G a.1 z :=
    if a ∈ D then ⟨c a, (r a).toPath.1⟩ else ⟨b a, w a⟩
  have e a (ha : a ∈ D) : f a = ⟨c a, (r a).toPath.1⟩ := ite_eq_left ha
  have g a (ha : a ∉ D) : f a = ⟨b a, w a⟩ := ite_eq_right ha
  refine ⟨D, fun a => (f a).1, fun a => (f a).2, s, t, ?_, ?_, ?_, ?_⟩
  · grind (splits := 3)
  · intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi v
    change z ∈ SimpleGraph.Walk.support (f i).2 at hi
    change z ∈ SimpleGraph.Walk.support (f j).2 at v
    by_cases h : i ∈ D <;> by_cases k : j ∈ D
    · rw [e i h] at hi
      rw [e j k] at v
      exact
        Set.disjoint_left.mp (x ne) ((r i).support_toPath_subset_support hi)
          ((r j).support_toPath_subset_support v)
    · rw [e i h] at hi
      rw [g j k] at v
      exact
        Set.disjoint_left.mp (m i h j k) (Or.inl ((r i).support_toPath_subset_support hi))
          (Or.inr v)
    · rw [g i h] at hi
      rw [e j k] at v
      exact
        Set.disjoint_left.mp (m j k i h) (Or.inl ((r j).support_toPath_subset_support v))
          (Or.inr hi)
    · rw [g i h] at hi
      rw [g j k] at v
      exact Set.disjoint_left.mp (n ne) hi v
  · intro a ha
    change SimpleGraph.Walk.support (f a).2 ⊆ _
    rw [e a ha]
    exact (r a).support_toPath_subset_support
  · grind
open Order

open scoped Classical in
lemma stationaryLinkage_of_countable_multiplicity {α : Type z} [LinearOrder α]
    [WellFoundedLT α] [IsRegularCardinalOrder α] (r : Cardinal.aleph0 < cof α)
    {dir : VertexRelation V} {X : α → Set V} {C : Set V} {I : Set α} (u : IsStationary I)
    (s t : I → V) (q : ∀ i, SimpleGraph.Walk G (s i) (t i))
    (c : ∀ i, s i ∈ X i.1 ∧ t i ∈ C ∧ Follows dir (q i))
    (w : ∀ z, {i : I | z ∈ SimpleGraph.Walk.support (q i)}.Countable) :
    HasStationaryLinkage G dir X C := by
  let x (i : I) :=
    ⋃ z ∈ ((SimpleGraph.Walk.support (q i)).toFinset : Set V),
      {j : I | z ∈ SimpleGraph.Walk.support (q j)}
  have p i : ¬IsCofinal (val '' x i) := fun h =>
    r.not_ge
      ((Order.cof_le h).trans
        (Cardinal.le_aleph0_iff_set_countable.2
          ((((SimpleGraph.Walk.support (q i)).toFinset.finite_toSet.countable.biUnion
                (fun z _ => w z))).image
            _)))
  choose v below using fun i => not_isCofinal_iff.1 (p i)
  let o (l : α) := if h : l ∈ I then v ⟨l, h⟩ else l
  let D := {l : α | ∀ k < l, l ∈ Ici (o k)}
  have y : IsClub D := isClub_diagonalInter r _ (fun _ => isClub_Ici _)
  let J := I ∩ D
  have B : IsStationary J := by
    intro E K
    have ⟨l, hi, H, F⟩ := u (y.inter r.ne' K)
    exact ⟨l, ⟨hi, H⟩, F⟩
  let a (i : J) : I := ⟨i.1, i.2.1⟩
  have b (i j : J) (lt : i.1 < j.1) {z} (hi : z ∈ SimpleGraph.Walk.support (q (a i)))
    (A : z ∈ SimpleGraph.Walk.support (q (a j))) : False := by
    have m : a j ∈ x (a i) :=
      Set.mem_iUnion.2 ⟨z, Set.mem_iUnion.2 ⟨List.mem_toFinset.2 hi, A⟩⟩
    have d := below _ j.1 ⟨a j, m, rfl⟩
    grind (splits := 3)
  refine ⟨J, B, _, _, _, fun i => c (a i), ?_⟩
  intro i j ne
  exact
    Set.disjoint_left.mpr fun _ hi A =>
      (lt_or_gt_of_ne (fun e => ne (Subtype.ext e))).elim (fun lt => b i j lt hi A)
        (fun lt => b j i lt A hi)

open scoped Classical in
lemma not_stationary_of_countable_detours {α J : Type z} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (D : Cardinal.aleph0 < cof α) {dir : VertexRelation V}
    {X : α → Set V} {C : Set V} (n : ¬HasStationaryLinkage G dir X C) {I : Set α} {c : V}
    (a : I → V) (p : ∀ i, SimpleGraph.Walk G (a i) c) (src : ∀ i, a i ∈ X i.1)
    (u : ∀ i, (p i).IsPath) (L : ∀ i, Follows dir (p i))
    (x :
      ∀ i j,
        i ≠ j →
          ∀ z ∈ SimpleGraph.Walk.support (p i), z ∈ SimpleGraph.Walk.support (p j) → z = c)
    (W : J → Set V) (s : ∀ j, (W j).Countable)
    (m : Pairwise fun j k => Disjoint (W j) (W k))
    (w :
      ∀ i,
        ∃ j,
          ∃ v ∈ SimpleGraph.Walk.support (p i),
            v ≠ c ∧
              v ∈ W j ∧
                ∃ t ∈ C,
                  ∃ r : SimpleGraph.Walk G v t,
                    Follows dir r ∧ ∀ z ∈ SimpleGraph.Walk.support r, z ∈ W j) :
    ¬IsStationary I := by
  intro H
  choose e v hit away ins t ends r fwd stays using w
  let g (i : I) := (p i).takeUntil _ (hit i)
  let q (i : I) := (g i).append (r i)
  have l (j : J) : {i | e i = j}.Countable := by
    let f (i : { i // e i = j }) : W j :=
      ⟨_, Eq.subst (motive := fun k => v i.1 ∈ W k) i.2 (ins i.1)⟩
    have B : Function.Injective f := by
      intro i k eq
      grind (splits := 3)
    exact
      Cardinal.le_aleph0_iff_set_countable.1
        ((Cardinal.mk_le_of_injective B).trans
          (Cardinal.le_aleph0_iff_set_countable.2 (s j)))
  apply
    n
      (stationaryLinkage_of_countable_multiplicity D H a t q
        (fun i =>
          ⟨src i, ends i,
            (by
              intro d K
              rcases List.mem_append.1 (SimpleGraph.Walk.darts_append .. ▸ K) with h | h
              · exact L i d ((p i).darts_takeUntil_subset_darts _ h)
              · exact fwd i d h)⟩)
        ?_)
  · intro z
    have A : {i : I | z ∈ SimpleGraph.Walk.support (g i)}.Subsingleton := by
      intro i hi j E
      by_contra ne
      exact
        Walk.endpoint_notMem_support_takeUntil (u i) _ (away i).symm
          (Eq.subst (motive := fun y => y ∈ SimpleGraph.Walk.support (g i))
            (x i j ne z ((p i).support_takeUntil_subset_support _ hi)
              ((p j).support_takeUntil_subset_support _ E))
            hi)
    exact
      (A.countable.union
            (show {i : I | z ∈ SimpleGraph.Walk.support (r i)}.Countable from
              by
              by_cases F : ∃ j, z ∈ W j
              · have ⟨j, E⟩ := F
                exact
                  (l j).mono fun i hi =>
                    Classical.byContradiction fun ne =>
                      Set.disjoint_left.mp (m ne) (stays i z hi) E
              · exact countable_empty.mono fun i hi => (F ⟨e i, stays i z hi⟩).elim)).mono
        fun i hi => (SimpleGraph.Walk.mem_support_append_iff ..).1 hi
end CardinalInduction

section
open Set

private lemma IsFree.exists_mem_support_of_roofed_sources {K : Set V} (m : IsFree G A B)
    (f : A ⊆ roofSet G B K) (s : K → V) (p : ∀ i, SimpleGraph.Walk G (s i) i.1)
    (src : ∀ i, s i ∈ A) (d : (DisjointWalks p)) (a : A) :
    ∃ i, a.1 ∈ SimpleGraph.Walk.support (p i) :=
  m.exists_mem_support_of_separating_walks p src d
    (fun _ h b hb q _ => by
      have ⟨v, j, k⟩ := f h b hb q
      exact ⟨v, j, ⟨v, k⟩, rfl⟩)
    a.2

private lemma exists_induced_walk_to_boundary {R C : Set V}
    (a : ∀ u ∈ R, u ∉ C → ∀ v, G.Adj u v → v ∈ R) {u v : V} (p : SimpleGraph.Walk G u v)
    (d : u ∈ R) (g : v ∈ C) :
    ∃ c : R,
      c.1 ∈ C ∧
        ∃ q : (G.induce R).Walk ⟨u, d⟩ c,
          ∀ z ∈ SimpleGraph.Walk.support q, z.1 ∈ SimpleGraph.Walk.support p := by
  induction p with
  | nil =>
    refine ⟨_, g, .nil, fun z hz => ?_⟩
    exact List.mem_singleton.2 (congrArg (fun t : R => t.1) (List.mem_singleton.1 hz))
  | @cons u w v adj p ih =>
    by_cases e : u ∈ C
    · refine ⟨_, e, .nil, fun z hz => ?_⟩
      exact (congrArg val (List.mem_singleton.1 hz)).symm ▸ (p.cons adj).start_mem_support
    have f := a u d e w adj
    have ⟨c, e, q, b⟩ := ih f g
    refine ⟨c, e, .cons (show (G.induce R).Adj ⟨u, d⟩ ⟨w, f⟩ from adj) q, fun z hz => ?_⟩
    obtain eq | mem := List.mem_cons.1 hz
    · grind
    · exact List.mem_cons_of_mem _ (b z mem)

open scoped Classical in
private lemma unhindered_of_closed_region {C R : Set V} (l : A ⊆ C) (f : C ⊆ R)
    (n : ∀ u ∈ R, u ∉ C → ∀ v, G.Adj u v → v ∈ R)
    (D : IsFree (G.induce R) (Set.preimage val C) (Set.preimage val B)) : IsFree G A B := by
  intro T s p U X clean Ae cut x P
  let H := G.induce R
  let I : Set R := val ⁻¹' T ∪ val ⁻¹' (C \ roofSet G B T)
  have o : A ⊆ roofSet G B T := by
    intro a ha b hb q
    have ⟨z, M, S⟩ := cut _ ha b hb _ q.toPath.2
    exact ⟨z, q.support_toPath_subset_support M, S⟩
  have F : val ⁻¹' C ⊆ roofSet H (Set.preimage val B) I := by
    intro a ha b hb q
    by_cases h : a.1 ∈ roofSet G B T
    · have ⟨z, M, S⟩ := h b.1 hb (q.map (SimpleGraph.Embedding.induce _).toHom)
      obtain ⟨v, W, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ M)
      exact ⟨v, W, Or.inl S⟩
    · exact ⟨a, q.start_mem_support, Or.inr ⟨ha, h⟩⟩
  let d (k : I) (z : R) :=
    if h : k.1.1 ∈ T then z.1 ∈ SimpleGraph.Walk.support (p ⟨k.1.1, h⟩) else z = k.1
  have r (k : I) :
    ∃ c : R,
      c.1 ∈ C ∧ ∃ q : SimpleGraph.Walk H c k.1, ∀ z ∈ SimpleGraph.Walk.support q, d k z := by
    by_cases h : k.1.1 ∈ T
    · let i : T := ⟨k.1.1, h⟩
      have ⟨c, Q, q, E⟩ := exists_induced_walk_to_boundary n (p i).reverse k.1.2 (l (U i))
      refine ⟨c, Q, q.reverse, fun z M => ?_⟩
      simpa [d, h, i] using E z (by simpa using M)
    · exact ⟨k.1, (k.2.resolve_left h).1, .nil, fun z M => by simpa [d, h] using M⟩
  choose c Q q hq using r
  let y : R := ⟨x, f (l P)⟩
  have ⟨k, K⟩ :=
    D.exists_mem_support_of_roofed_sources F c q Q
      (by
        intro i j ne
        apply Set.disjoint_left.mpr
        intro z hi Y
        have w (k : I) (h : k.1.1 ∈ T) (mem : d k z) : z.1 ∈ roofSet G B T :=
          mem_roof_of_mem_wave_path U X Ae cut ⟨_, h⟩ (by simpa [d, h] using mem)
        by_cases a : i.1.1 ∈ T <;> by_cases b : j.1.1 ∈ T
        · exact
            Set.disjoint_left.mp
              (Ae (fun e => ne (Subtype.ext (Subtype.ext (congrArg (fun t : T => t.1) e)))))
              (by simpa [d, a] using hq i z hi) (by simpa [d, b] using hq j z Y)
        · grind
        · grind
        · grind)
      ⟨y, l P⟩
  by_cases h : k.1.1 ∈ T
  · let i : T := ⟨_, h⟩
    have m : x ∈ SimpleGraph.Walk.support (p i) := by simpa [d, h, i, y] using hq k y K
    rw [← (p i).cons_tail_support] at m
    exact ⟨i, ((List.mem_cons.1 m).resolve_right (fun ht => (clean i).1 x ht P)).symm⟩
  · grind

private lemma unhindered_between_roofs {C T U D : Set V} (j : U ⊆ C)
    (d : roofSet G B C ⊆ roofSet G B T) (m : roofSet G B T ∩ (roofSet G B C \ C)ᶜ ⊆ D)
    (o : D ⊆ roofSet G B T)
    (l : IsFree (G.induce (roofSet G B C \ C)ᶜ) (Set.preimage val C) (Set.preimage val B)) :
    IsFree (G.induce D) (Set.preimage val U) (Set.preimage val T) := by
  let Q := (roofSet G B C \ C)ᶜ
  let S := roofSet (G.induce Q) (Set.preimage val B) (Set.preimage val T)
  let R : Set D := Set.preimage val Q
  have c (v : Q) : v ∈ S ↔ v.1 ∈ roofSet G B T :=
    mem_roof_delete_iff (X := roofSet G B C \ C) (T := T) (G := G) (B := B)
      (fun _ h => d h.1) v
  have f := l.restrict_to_roof (fun v q => (c v).2 (d (subset_roof q)))
  let e : R ≃ S :=
    { toFun := fun z => ⟨⟨_, z.2⟩, (c _).2 (o z.1.2)⟩
      invFun := fun z => ⟨⟨z.1.1, m ⟨(c _).1 z.2, z.1.2⟩⟩, z.1.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  apply
    unhindered_of_closed_region (C := Set.preimage val C) (R := R) (fun _ r => j r)
      (fun _ hc h => h.2 hc) _ (f.preimage_iso ⟨e, Iff.rfl⟩)
  intro u r p v adj q
  apply r
  refine ⟨?_, p⟩
  intro b hb w
  have ⟨z, s, k⟩ := q.1 b hb (.cons adj.symm w)
  exact ⟨z, (List.mem_cons.1 s).resolve_left (fun eq => q.2 (eq ▸ k)), k⟩
end

namespace CardinalInduction

section
open Set Cardinal

private lemma HalfwayLinkage.unhindered_residual_between_roofs {T : Set V} {S : Set A}
    {κ : Cardinal.{z}} (h : HalfwayLinkage G A B S κ)
    (c : roofSet G B (h.boundary ∪ batchSupport h.path h.batch) ⊆ roofSet G B T) :
    let X := batchSupport h.path h.batch;
    let H := G.induce Xᶜ;
    let C := val ⁻¹' h.boundary;
    let j := Set.preimage val B;
    let k := Set.preimage val T;
    let U : Set ↥(Xᶜ) := {z | ∃ a ∉ h.batch, h.endpoint a = z.1}
    ∀ F ⊆ roofSet H j k,
      let D := (roofSet H j k \ (roofSet H j C \ C)) ∪ F
      IsFree (H.induce D) (Set.preimage val U) (Set.preimage val k) := by
  intro X H C j k U F i D
  apply unhindered_between_roofs (C := C) (B := j) _ _ _ _ h.free
  · rintro z ⟨a, out, eq⟩
    exact Eq.subst (motive := fun v => v ∈ h.boundary) eq (h.endpoint_mem_boundary a out)
  · intro z m
    apply (mem_roof_delete_iff (fun _ hx => c (subset_roof (Or.inr hx))) z).2
    apply c
    intro b hb w
    by_cases l : ∃ v ∈ SimpleGraph.Walk.support w, v ∈ X
    · grind
    · have ⟨v, g, f⟩ := (mem_roofAfter_iff z).2 m b hb w (fun v g hx => l ⟨v, g, hx⟩)
      exact ⟨v, g, Or.inl f⟩
  · exact fun _ g => Or.inl g
  · exact fun _ g => g.elim And.left (fun hF => i hF)

lemma mem_darts_of_snd_notMem_suffix {a b u v : V} (p : SimpleGraph.Walk G a b)
    (q : SimpleGraph.Walk G u v) {l : List V}
    (eq : SimpleGraph.Walk.support q = SimpleGraph.Walk.support p ++ l) {d : G.Dart}
    (h : d ∈ q.darts) (c : d.snd ∉ l) : d ∈ p.darts := by
  apply Walk.mem_darts_iff_fst_snd_infix_support.2
  have inf := Walk.mem_darts_iff_fst_snd_infix_support.1 h
  rw [eq] at inf
  rcases List.infix_append_iff_ne_nil.1 inf with yes | no | ⟨f, g, _, ng, split, _, pre⟩
  · exact yes
  · exact (c (no.sublist.subset (by simp))).elim
  · have i : [d.snd] <:+ g := by
      exact
        List.suffix_of_suffix_length_le
          (split ▸ (show [d.snd] <:+ [d.fst, d.snd] from ⟨[d.fst], rfl⟩))
          (List.suffix_append ..) (by cases g <;> simp_all)
    exact (c (pre.sublist.subset (i.sublist.subset (by simp)))).elim

/-- An auxiliary vertex represents a source, a sink, a vertex, or a dart. -/
inductive AuxiliaryVertex (X Y U E : Type z) where
  | source (x : X)
  | sink (y : Y)
  | bare (v : U)
  | dart (e : E)

namespace AuxiliaryVertex
variable {X Y U E : Type z}

/-- A step can leave this auxiliary vertex from any of these graph vertices. -/
@[expose]
def exits (b : X → Set V) (a : U → V) (edge : E → G.Dart) : AuxiliaryVertex X Y U E → Set V
  | .source x => b x
  | .sink _ => ∅
  | .bare u => {a u}
  | .dart e => {(edge e).fst}

/-- A step can enter this auxiliary vertex at any of these graph vertices. -/
@[expose] def entries (b : Y → V) (a : U → V) (edge : E → G.Dart) : AuxiliaryVertex X Y U E → Set V
  | .source _ => ∅
  | .sink y => {b y}
  | .bare u => {a u}
  | .dart e => {(edge e).snd}

/-- An exit of the first vertex equals or is adjacent to an entry of the second. -/
@[expose] def CanStep (b : X → Set V) (c : Y → V) (a : U → V) (edge : E → G.Dart)
    (p q : AuxiliaryVertex X Y U E) : Prop :=
  ∃ u ∈ exits b a edge p, ∃ v ∈ entries c a edge q, u = v ∨ G.Adj u v

lemma sink_index_lt_source_index {α : Type z} [LinearOrder α] (B : Set V) (T : α → Set V)
    (F : Monotone fun i => roofSet G B (T i)) (k : X → α) (A : Y → α) (g : X → Set V)
    (h : Y → V) (c : U → V) (j : E → G.Dart)
    (s : ∀ x, g x ⊆ roofSet G B (T (k x)) \ T (k x)) (H : ∀ y, h y ∉ roofSet G B (T (A y)))
    (o : ∀ i u, c u ∉ T i)
    (I : ∀ i e, (j e).snd ∈ roofSet G B (T i) → (j e).fst ∈ roofSet G B (T i) \ T i)
    (P : SimpleGraph (AuxiliaryVertex X Y U E)) {x : X} {y : Y}
    (p : SimpleGraph.Walk P (.source x) (.sink y)) (O : Follows (CanStep g h c j) p) :
    A y < k x := by
  let i := k x
  let R := roofSet G B (T i)
  let m : AuxiliaryVertex X Y U E → Prop
    | .source a => g a ⊆ R \ T i
    | .sink b => h b ∈ R
    | .bare u => c u ∈ R \ T i
    | .dart e => (j e).fst ∈ R \ T i
  have r (a b) (ha : m a) (step : CanStep g h c j a b) : m b := by
    have ⟨u, K, v, J, D⟩ := step
    have n : u ∈ R \ T i := by
      cases a with
      | source a => exact ha K
      | sink _ => exact K.elim
      | bare _ => exact (Set.mem_singleton_iff.1 K).symm ▸ ha
      | dart _ => exact (Set.mem_singleton_iff.1 K).symm ▸ ha
    have C : v ∈ R := by
      rcases D with rfl | adj
      · exact n.1
      intro z M q
      have ⟨t, N, L⟩ := n.1 z M (.cons adj q)
      exact ⟨t, (List.mem_cons.1 N).resolve_left (fun eq => n.2 (eq ▸ L)), L⟩
    cases b with
    | source _ => exact J.elim
    | sink y => exact show h y ∈ R from Set.mem_singleton_iff.1 J ▸ C
    | bare u => exact ⟨Set.mem_singleton_iff.1 J ▸ C, o i u⟩
    | dart e => exact I i e (Set.mem_singleton_iff.1 J ▸ C)
  have l {a b} (w : SimpleGraph.Walk P a b) (ha : m a) (f : Follows (CanStep g h c j) w) :
    m b := by
    induction w with
    | nil => exact ha
    | @cons u v z adj w ih =>
      exact
        ih (r u v ha (f _ (List.mem_cons_self ..)))
          (fun d hd => f d (List.mem_cons_of_mem _ hd))
  exact lt_of_not_ge fun le => H y (F le (l p (s x) O))
end AuxiliaryVertex
end

section
open Set Cardinal Order

lemma exists_disjoint_choice_of_stationary_sets {α I J : Type z} [LinearOrder α]
    (v : Cardinal.aleph0 < cof α) (p : #I ≤ cof α) (b : I → Set α)
    (o : ∀ i, IsStationary (b i)) (d : ∀ i, b i → Finset J)
    (x : ∀ i j, {a : b i | j ∈ d i a}.Countable) :
    ∃ z : ∀ i, b i, Pairwise fun i j => Disjoint (d i (z i)) (d j (z j)) := by
  have ⟨w, B, s⟩ := Cardinal.exists_ord_eq_type_lt I
  let := w
  let := B
  let e (i : I) (f : ∀ j, j < i → b j) := ⋃ j : Iio i, (d j.1 (f j.1 j.2) : Set J)
  have m i f : #(e i f) < cof α := mk_iUnion_finset_lt v ((mk_Iio_lt i s).trans_le p) _
  have z (i : I) (D : Set J) (small : #D < cof α) : ∃ a : b i, ∀ j ∈ d i a, j ∉ D := by
    by_contra! t
    let K := max Cardinal.aleph0 (#D)
    have r : K < cof α := max_lt v small
    have y : (univ : Set (b i)) ⊆ ⋃ j : D, {a | j.1 ∈ d i a} := by
      intro a _
      have ⟨j, A, E⟩ := t a
      exact Set.mem_iUnion.2 ⟨⟨j, E⟩, A⟩
    exact
      r.not_ge
        ((cof_le_mk_of_stationary (o i)).trans
          (by
            simpa using
              ((Cardinal.mk_le_mk_of_subset y).trans
                (mk_iUnion_le_of_bounded (κ := K) (le_max_left ..) (le_max_right ..) _
                  (fun j =>
                    (Cardinal.le_aleph0_iff_set_countable.2 (x i j.1)).trans
                      (le_max_left ..))))))
  choose n rule using z
  let g (i : I) (f : ∀ j, j < i → b j) := n i (e i f) (m i f)
  let c := wellFounded_lt.fix (C := fun i => ↥(b i)) g
  have q (i : I) (j : J) (h : j ∈ d i (c i)) : j ∉ e i (fun k _ => c k) := by
    let l := fun k (_ : k < i) => c k
    have eq := wellFounded_lt.fix_eq g i
    grind (splits := 3)
  have u (i j : I) (lt : i < j) :=
    Finset.disjoint_left.2 fun _ hi A => q j _ A (Set.mem_iUnion.2 ⟨⟨i, lt⟩, hi⟩)
  exact ⟨c, fun {i j} ne => (lt_or_gt_of_ne ne).elim (u i j) (fun lt => (u j i lt).symm)⟩

private lemma HalfwayLinkage.exists_residual_linkage_to_separator {T : Set V} {S : Set A}
    {κ : Cardinal.{z}} (h : HalfwayLinkage G A B S κ) (big : Cardinal.aleph0 ≤ κ)
    (P : ∀ ν, Cardinal.aleph0 ≤ ν → ν ≤ κ → BatchRepair ν)
    (I : roofSet G B (h.boundary ∪ batchSupport h.path h.batch) ⊆ roofSet G B T)
    (trim : T = essential G B T) (b : A → V) (w : ∀ a : A, SimpleGraph.Walk G a.1 (b a))
    (N : ∀ a, (w a).IsPath) (M : (DisjointWalks w))
    (O : ∀ a, b a ∈ T → ∀ z ∈ SimpleGraph.Walk.support (w a), z ∈ roofSet G B T)
    (s : #({a : A | b a ∉ T} : Set A) ≤ κ) :
    ∃ (g : HalfwayLinkage G A B S κ) (R : Set V),
      (∀ a ∈ g.batch, g.endpoint a ∈ T) ∧
        Disjoint R (batchSupport g.path g.batch) ∧
          (∀ a ∉ g.batch, g.endpoint a ∈ R) ∧
            (∀ a z, z ∈ SimpleGraph.Walk.support (g.path a) → z ∈ R → z = g.endpoint a) ∧
              (∀ a z, z ∈ SimpleGraph.Walk.support (g.path a) → z ∈ roofSet G B T) ∧
                R ⊆ roofSet G B T ∧
                  HasLinkage (G.induce R) (val ⁻¹' (g.endpoint '' g.batchᶜ))
                    (Set.preimage val T) := by
  have ⟨g, E, _, bc, xc, sm, inc, q, eq, n⟩ :=
    (show
      ∃ (i : HalfwayLinkage G A B S κ) (E : Set A),
        i.batch = h.batch ∧
          i.boundary = h.boundary ∧
            batchSupport i.path i.batch = batchSupport h.path h.batch ∧
              #E ≤ κ ∧
                i.batch ⊆ E ∧
                  ∃ q : ∀ a : ↥(Eᶜ), SimpleGraph.Walk G (i.endpoint a.1) (b a.1),
                    (∀ a, b a.1 ∈ T ∧ (i.path a.1).append (q a) = w a.1) ∧
                      ∀ a j z,
                        z ∈ SimpleGraph.Walk.support (q a) →
                          z ∈ SimpleGraph.Walk.support (i.path j) →
                            j = a.1 ∧ z = i.endpoint j
      from
      by
      have ⟨i, batch, boundary, c, E, o, p, s, g⟩ :=
        h.exists_rerouting_agreeing_off_small_set big I trim b w N M s
      choose q eq using fun a : ↥(Eᶜ) => (s a.1 a.2).2
      have k (a : ↥(Eᶜ)) {z} (u : z ∈ SimpleGraph.Walk.support (q a)) :=
        eq a ▸ (SimpleGraph.Walk.mem_support_append_iff ..).2 (Or.inr u)
      have n (a : ↥(Eᶜ)) {z} (u : z ∈ SimpleGraph.Walk.support (i.path a.1)) :=
        eq a ▸ (SimpleGraph.Walk.mem_support_append_iff ..).2 (Or.inl u)
      refine ⟨i, E, batch, boundary, c, o, p, q, fun a => ⟨(s _ a.2).1, eq a⟩, ?_⟩
      intro a j z t v
      have x : j = a.1 := by
        by_contra ne
        by_cases y : j ∈ E
        · exact Set.disjoint_left.mp (g j y a.1 a.2) v (k a t)
        · exact Set.disjoint_left.mp (M ne) (n ⟨j, y⟩ v) (k a t)
      subst j
      refine ⟨rfl, ?_⟩
      rw [← (q a).cons_tail_support] at t
      apply (List.mem_cons.1 t).resolve_right
      have nd := (N a.1).support_nodup
      rw [← eq a, SimpleGraph.Walk.support_append] at nd
      exact List.disjoint_of_nodup_append nd v)
  let X := batchSupport g.path g.batch
  have l : roofSet G B (g.boundary ∪ X) ⊆ roofSet G B T := by simpa [X, bc, xc] using I
  have c : X ⊆ roofSet G B T := fun _ hx => l (subset_roof (Or.inr hx))
  let H := G.induce Xᶜ
  let C : Set ↥(Xᶜ) := val ⁻¹' g.boundary
  let B' : Set ↥(Xᶜ) := Set.preimage val B
  let F : Set ↥(Xᶜ) := {z | ∃ i, z.1 ∈ SimpleGraph.Walk.support (q i)}
  have sub (i : ↥(Eᶜ)) {z} (hz : z ∈ SimpleGraph.Walk.support (q i)) :
    z ∈ SimpleGraph.Walk.support (w i.1) :=
    (eq i).2 ▸ (SimpleGraph.Walk.mem_support_append_iff ..).2 (Or.inr hz)
  have W : F ⊆ roofSet H B' (Set.preimage val T) := by
    rintro z ⟨i, hit⟩
    exact (mem_roof_delete_iff c z).2 (O i.1 (eq i).1 _ (sub i hit))
  let D := (roofSet H B' (Set.preimage val T) \ (roofSet H B' C \ C)) ∪ F
  let R : Set V := {z | ∃ hz : z ∉ X, (⟨z, hz⟩ : ↥(Xᶜ)) ∈ D}
  let L : Set R := Set.preimage val (g.endpoint '' g.batchᶜ)
  let iso : G.induce R ≃g H.induce D :=
    ⟨({ toFun := fun z => ⟨_, z.2.choose_spec⟩
        invFun := fun z => ⟨_, _, z.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }), Iff.rfl⟩
  have o (i : ↥(Eᶜ)) (z) (hit : z ∈ SimpleGraph.Walk.support (q i)) : z ∈ R := by
    exact
      ⟨(by
          rintro ins
          have ⟨a, ha⟩ := Set.mem_iUnion.1 ins
          exact i.2 ((n i a.1 z hit ha).1 ▸ inc a.2)), Or.inr ⟨i, hit⟩⟩
  choose J out Aa using fun u : L => u.2
  let Q := {u : L | J u ∈ E}
  let d := L \ (val '' Q)
  let u (x : d) : L := ⟨x.1, x.2.1⟩
  let i (x : d) : ↥(Eᶜ) := ⟨_, fun h => x.2.2 ⟨u x, h, rfl⟩⟩
  let path (x : d) := ((q (i x)).induce R (o _)).copy (Subtype.ext (Aa _)) rfl
  have mem (x : d) {z : R} (hit : z ∈ SimpleGraph.Walk.support (path x)) :=
    sub _ (val_mem_support_of_mem_induce (SimpleGraph.Walk.support_copy .. ▸ hit))
  refine
    ⟨g, R, ?_, Set.disjoint_left.mpr (fun z hz => hz.choose), ?_, ?_, ?_, ?_,
      P _ (le_max_left ..)
        (max_le big
          (by
            let f (u : Q) : E := ⟨_, u.2⟩
            have inj : Function.Injective f := by
              intro u v ee
              exact
                Subtype.ext
                  (Subtype.ext
                    (Subtype.ext
                      ((Aa u.1).symm.trans
                        ((congrArg g.endpoint (congrArg (fun i : E => i.1) ee)).trans
                          (Aa v.1)))))
            exact (Cardinal.mk_le_of_injective inj).trans sm))
        R _ L _ ((g.unhindered_residual_between_roofs l F W).preimage_iso iso) Q rfl
        (by
          refine
            ⟨fun (x : d) => ⟨_, o _ _ (q (i x)).end_mem_support⟩, path, fun x =>
              (eq (i x)).1, fun {x y} ne => Set.disjoint_left.mpr fun z hx hy => ?_⟩
          exact
            Set.disjoint_left.mp
              (M
                (fun r =>
                  ne
                    (Subtype.ext
                      (Subtype.ext
                        ((Aa (u x)).symm.trans ((congrArg g.endpoint r).trans (Aa _)))))))
              (mem x hx) (mem y hy))⟩
  · intro a ha
    have ⟨t, ht, hT⟩ :=
      c (Set.mem_iUnion.2 ⟨⟨a, ha⟩, (g.path a).end_mem_support⟩) _ (g.done a ha) .nil
    exact List.mem_singleton.1 ht ▸ hT
  · intro a ha
    have hX := g.notMem_batchSupport_of_notMem_batch ha (g.path a).end_mem_support
    exact
      ⟨hX,
        Or.inl
          ⟨(mem_roof_delete_iff c ⟨_, hX⟩).2
              (l (subset_roof (Or.inl (g.endpoint_mem_boundary a ha)))),
            fun bad => bad.2 (g.endpoint_mem_boundary a ha)⟩⟩
  · rintro a z hz ⟨outX, core | ⟨j, hj⟩⟩
    · have K := g.clean a (fun h => outX (Set.mem_iUnion.2 ⟨⟨a, h⟩, hz⟩)) z hz
      exact
        K.2
          (Classical.byContradiction fun hn =>
            core.2 ⟨(mem_roofAfter_iff ⟨z, outX⟩).1 K.1, hn⟩)
    · exact (n j a z hj hz).2
  · intro a z hz
    by_cases ha : a ∈ g.batch
    · exact c (Set.mem_iUnion.2 ⟨⟨a, ha⟩, hz⟩)
    apply l
    intro b hb p
    by_cases m : ∃ x ∈ SimpleGraph.Walk.support p, x ∈ X
    · grind
    have ⟨x, hx, mem⟩ := (g.clean a ha z hz).1 b hb p (fun x hx h => m ⟨x, hx, h⟩)
    exact ⟨x, hx, Or.inl mem⟩
  · rintro z ⟨k, hz⟩
    exact (mem_roof_delete_iff c ⟨z, k⟩).1 (hz.elim And.left (fun h => W h))

open scoped Classical in
lemma HalfwayLinkage.exists_linkage_agreeing_off_small_set {T : Set V} {S : Set A}
    {κ : Cardinal.{z}} (h : HalfwayLinkage G A B S κ) (O : Cardinal.aleph0 ≤ κ)
    (y : ∀ ν, Cardinal.aleph0 ≤ ν → ν ≤ κ → BatchRepair ν)
    (M : roofSet G B (h.boundary ∪ batchSupport h.path h.batch) ⊆ roofSet G B T)
    (P : T = essential G B T) (b : A → V) (w : ∀ a : A, SimpleGraph.Walk G a.1 (b a))
    (n : ∀ a, (w a).IsPath)
    (x :
      (Pairwise fun i j =>
        Disjoint {z | z ∈ SimpleGraph.Walk.support (w i)}
          {z | z ∈ SimpleGraph.Walk.support (w j)}))
    (o : ∀ a, b a ∈ T → ∀ z ∈ SimpleGraph.Walk.support (w a), z ∈ roofSet G B T)
    (l : #({a : A | b a ∉ T} : Set A) ≤ κ) :
    ∃ (E : Set A) (d : A → V) (p : ∀ a, SimpleGraph.Walk G a.1 (d a)),
      #E ≤ κ ∧
        (∀ a, d a ∈ T ∧ (a ∈ S → d a ∈ B) ∧ (p a).IsPath) ∧
          (Pairwise fun i j =>
              Disjoint {z | z ∈ SimpleGraph.Walk.support (p i)}
                {z | z ∈ SimpleGraph.Walk.support (p j)}) ∧
            (∀ a z, z ∈ SimpleGraph.Walk.support (p a) → z ∈ roofSet G B T) ∧
              ∀ a ∉ E, SimpleGraph.Walk.support (p a) = SimpleGraph.Walk.support (w a) := by
  have ⟨g, R, done, N, Q, Y, ins, W, c, r, hc, hr⟩ :=
    h.exists_residual_linkage_to_separator O y M P b w n x o l
  let L : Set R := val ⁻¹' (g.endpoint '' g.batchᶜ)
  let f (a : A) (ha : a ∉ g.batch) : L := ⟨⟨g.endpoint a, Q a ha⟩, a, ha, rfl⟩
  have Z {a j : A} {ha hj} (e : f a ha = f j hj) : a = j := by
    by_contra ne
    exact
      Set.disjoint_left.mp (g.disjoint ne) (g.path a).end_mem_support
        (Eq.subst (motive := fun z => z ∈ SimpleGraph.Walk.support (g.path j))
          (congrArg (fun i : L => i.1.1) e).symm (g.path j).end_mem_support)
  let k (a : A) : (z : V) × SimpleGraph.Walk G a.1 z :=
    if ha : a ∈ g.batch then ⟨g.endpoint a, g.path a⟩
    else ⟨_, (g.path a).append ((r (f a ha)).map (SimpleGraph.Embedding.induce R).toHom)⟩
  let s (a : A) (z : V) :=
    ∃ ha : a ∉ g.batch, ∃ u ∈ SimpleGraph.Walk.support (r (f a ha)), (u : R).1 = z
  have m (a : A) {z} (hz : z ∈ SimpleGraph.Walk.support (k a).2) :
    z ∈ SimpleGraph.Walk.support (g.path a) ∨ s a z := by
    by_cases ha : a ∈ g.batch
    · grind (splits := 3)
    · let ext := (r (f a ha)).map (SimpleGraph.Embedding.induce R).toHom
      have eq : k a = ⟨_, (g.path a).append ext⟩ := dite_eq_right ha
      rw [eq] at hz
      rcases (SimpleGraph.Walk.mem_support_append_iff ..).1 hz with h | h
      · exact Or.inl h
      · have U : SimpleGraph.Walk.support ext = (SimpleGraph.Walk.support (r _)).map val :=
          SimpleGraph.Walk.support_map ..
        exact Or.inr ⟨ha, List.mem_map.mp (U ▸ h)⟩
  have t {a j : A} (ne : a ≠ j) {z} (ha : z ∈ SimpleGraph.Walk.support (g.path a)) :
    ¬s j z := by
    rintro ⟨hj, u, hu, rfl⟩
    have C : a ∉ g.batch := fun h =>
      Set.disjoint_left.mp N u.2 (Set.mem_iUnion.2 ⟨⟨a, h⟩, ha⟩)
    exact
      Set.disjoint_left.mp (hr (show f a C ≠ f j hj from fun e => ne (@Z a j C hj e)))
        (r (f a C)).start_mem_support
        (Eq.subst (motive := fun v => v ∈ SimpleGraph.Walk.support (r _))
          (Subtype.ext (Y a u.1 ha u.2).symm).symm hu)
  have dis :
    Pairwise fun i j =>
      Disjoint {z | z ∈ SimpleGraph.Walk.support (k i).2}
        {z | z ∈ SimpleGraph.Walk.support (k j).2} := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro z hi hj
    rcases m i hi with pi | qi <;> rcases m j hj with pj | qj
    · exact Set.disjoint_left.mp (g.disjoint ne) pi pj
    · exact t ne pi qj
    · exact t ne.symm pj qi
    · obtain ⟨oi, u, hu, rfl⟩ := qi
      have ⟨oj, v, hv, eq⟩ := qj
      exact
        Set.disjoint_left.mp (hr (fun e => ne (@Z i j oi oj e))) hu (Subtype.ext eq ▸ hv)
  let H (a : A) (v : V) := v ∈ T ∧ (a ∈ S → v ∈ B)
  have ⟨D, d, p, inc, K, I, q, sub, F⟩ :=
    exists_disjoint_repair_off_small_set O (S ∪ {a : A | b a ∉ T})
      (mk_union_le_of_bounded O ((Cardinal.mk_le_mk_of_subset h.contains).trans h.small) l)
      H _ _
      (fun (a : A) => by
        by_cases ha : a ∈ g.batch
        · have eq : k a = ⟨_, g.path a⟩ := dite_eq_left ha
          rw [eq]
          exact ⟨done a ha, fun _ => g.done a ha⟩
        · have eq :
            k a =
              ⟨_,
                (g.path a).append
                  ((r (f a ha)).map (SimpleGraph.Embedding.induce R).toHom)⟩ :=
            dite_eq_right ha
          rw [eq]
          exact ⟨hc _, fun hs => (ha (g.contains hs)).elim⟩)
      dis b w
      (fun a ha =>
        ⟨⟨Classical.byContradiction (fun hn => ha (Or.inr hn)), fun hs =>
            (ha (Or.inl hs)).elim⟩,
          n a⟩)
      x
  refine ⟨D, d, p, K, fun a => ⟨(I a).1.1, (I a).1.2, (I a).2⟩, q, ?_, F⟩
  intro a z hz
  by_cases ha : a ∈ D
  · rcases m a (sub a ha hz) with old | ⟨_, u, _, rfl⟩
    · exact ins a z old
    · exact W u.2
  · exact o a (Classical.byContradiction fun no => ha (inc (Or.inr no))) z ((F a ha) ▸ hz)

/-- The selected subfamily has pairwise disjoint interiors. -/
@[expose] def DisjointInteriors {P : Type z} (a : Set P) (inner : P → Set V) (H : Set P) : Prop :=
  H ⊆ a ∧ H.PairwiseDisjoint inner

lemma exists_bounded_disjoint_reserve {P : Type z} (a : Set P) (b : P → Set V)
    (κ : Cardinal.{z}) :
    ∃ K : Set P,
      DisjointInteriors a b K ∧
        #K ≤ κ ∧
          ∀ μ ≤ κ,
            ∃ H ⊆ K,
              DisjointInteriors a b H ∧
                #H ≤ μ ∧
                  (Maximal (DisjointInteriors a b) H ∨
                    (#H = μ ∧ ∃ W, DisjointInteriors a b W ∧ #W = succ μ)) := by
  have ⟨M, o⟩ :=
    zorn_subset {H | DisjointInteriors a b H}
      (fun c sub chain =>
        ⟨⋃₀ c,
          ⟨sUnion_subset (fun i hi => (sub hi).1),
            (chain.pairwiseDisjoint_sUnion b).2 (fun i hi => (sub hi).2)⟩,
          fun _ hi => Set.subset_sUnion_of_mem hi⟩)
  have f := o.1
  have d {H : Set P} (h : H ⊆ M) : DisjointInteriors a b H := ⟨h.trans f.1, f.2.subset h⟩
  have ⟨K, n, m⟩ := Cardinal.le_mk_iff_exists_subset.1 (min_le_left (#M) κ)
  let e := if #M ≤ κ then M else K
  have g : e ⊆ M := by by_cases h : #M ≤ κ <;> simp [e, h, n]
  have j : #e = min (#M) κ := by grind (splits := 4)
  refine ⟨e, d g, j.le.trans (min_le_right ..), fun μ small => ?_⟩
  by_cases k : #M ≤ μ
  · exact ⟨M, by simp [e, k.trans small], f, k, Or.inl o⟩
  have lt := lt_of_not_ge k
  have ⟨H, p, eq⟩ := Cardinal.le_mk_iff_exists_subset.1 (j ▸ le_min lt.le small)
  have ⟨W, q, l⟩ := Cardinal.le_mk_iff_exists_subset.1 (succ_le_of_lt lt)
  exact ⟨H, p, d (p.trans g), eq.le, Or.inr ⟨eq, W, d q, l⟩⟩

lemma DisjointInteriors.exists_disjoint_of_mk_lt {P : Type z} {a : Set P} {b : P → Set V}
    {H : Set P} (h : DisjointInteriors a b H) (c : Set V) (d : #c < #H) :
    ∃ p ∈ H, Disjoint (b p) c := by
  by_contra! k
  choose v ins taken using fun p : H => Set.not_disjoint_iff.1 (k p.1 p.2)
  let f (p : H) : c := ⟨v p, taken p⟩
  have l : Function.Injective f := by
    intro i j eq
    by_contra ne
    exact
      Set.disjoint_left.mp (h.2 i.2 j.2 (fun e => ne (Subtype.ext e))) (ins i)
        (Eq.subst (motive := fun z => z ∈ b j.1) (congrArg (fun z : c => z.1) eq).symm
          (ins j))
  exact d.not_ge (Cardinal.mk_le_of_injective l)

/-- These vertices belong to every set from some index onward. -/
@[expose] def eventualSet {I : Type z} [LinearOrder I] (T : I → Set V) : Set V :=
  {z | ∃ i, ∀ j ≥ i, z ∈ T j}

lemma roof_subset_roof_eventualSet {I : Type z} [LinearOrder I] (T : I → Set V)
    (d : Monotone fun i => roofSet G B (T i)) (i : I) :
    roofSet G B (T i) ⊆ roofSet G B (eventualSet T) := by
  intro x m b hb p
  have a : x ∈ roofSet G B (⋃ j, T j) := fun c h q =>
    by
    have ⟨v, g, f⟩ := m c h q
    exact ⟨v, g, Set.mem_iUnion.2 ⟨i, f⟩⟩
  have ⟨v, g, e, c, h, q, only⟩ := roof_subset_roof_essential a b hb p
  have ⟨j, n⟩ := Set.mem_iUnion.1 e
  refine ⟨v, g, j, fun k le => ?_⟩
  have ⟨z, l, f⟩ := d le (subset_roof n) c h q
  exact only z l (Set.mem_iUnion.2 ⟨k, f⟩) ▸ f

/-- An ordered family of compatible waves has increasing roofs and essential ends. -/
structure Ladder {I : Type z} [LinearOrder I] (G : SimpleGraph V) (A B : Set V)
    (y : I → V) where
  /-- The separator at each stage consists of the endpoints of its paths. -/
  ends : I → Set V
  /-- Each path starts at an original source or an earlier added vertex. -/
  start : ∀ i, ends i → V
  /-- Each stage has a path from its designated source to each endpoint. -/
  path : ∀ i (k : ends i), SimpleGraph.Walk G (start i k) k.1
  wave : ∀ i, IsWave G (A ∪ y '' Iio i) B (ends i)
  trim : ∀ i, ends i = essential G B (ends i)
  mono : Monotone fun i => roofSet G B (ends i)
  src : ∀ i k, start i k ∈ A ∪ y '' Iio i
  simple : ∀ i k, (path i k).IsPath
  disjoint :
    ∀ i,
      Pairwise fun j k =>
        Disjoint {z | z ∈ SimpleGraph.Walk.support (path i j)}
          {z | z ∈ SimpleGraph.Walk.support (path i k)}
  agree :
    ∀ i j,
      i ≤ j →
        ∀ z (h : z ∈ ends i) (a : z ∈ ends j),
          (SimpleGraph.Walk.support (path i ⟨z, h⟩)) =
            (SimpleGraph.Walk.support (path j ⟨z, a⟩))
  extends_path :
    ∀ i j,
      i ≤ j →
        ∀ k,
          (∀ z ∈ SimpleGraph.Walk.support (path j k), z ∉ roofSet G B (ends i)) ∨
            ∃ t l,
              (SimpleGraph.Walk.support (path j k)) =
                  (SimpleGraph.Walk.support (path i t)) ++ l ∧
                ∀ z ∈ l, z ∉ roofSet G B (ends i)

namespace Ladder
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y)

/-- The track of a vertex consists of all vertices on ladder paths starting there. -/
@[expose] def track (u : V) : Set V :=
  {z | ∃ i k, L.start i k = u ∧ z ∈ SimpleGraph.Walk.support (L.path i k)}

lemma start_mem_roof (i) (k : L.ends i) : L.start i k ∈ roofSet G B (L.ends i) :=
  (L.wave i).sources_subset_roof (L.src i k)

lemma mem_roof_of_mem_path (i) (k : L.ends i) {z}
    (a : z ∈ SimpleGraph.Walk.support (L.path i k)) : z ∈ roofSet G B (L.ends i) :=
  mem_roof_of_mem_wave_path (L.start_mem_roof i) (L.simple i) (L.disjoint i)
    (fun _ h _ hb q _ => h _ hb q) k a

lemma fst_mem_roof_sdiff_of_snd_mem_roof {i j : I} (k : L.ends j) {d : G.Dart}
    (b : d ∈ (L.path j k).darts) (o : d.snd ∈ roofSet G B (L.ends i)) :
    d.fst ∈ roofSet G B (L.ends i) \ L.ends i := by
  have e (n : I) (t : L.ends n) (C : d ∈ (L.path n t).darts) :
    d.fst ∈ roofSet G B (L.ends n) \ L.ends n := by
    have mem := (L.path n t).dart_fst_mem_support_of_mem_darts C
    refine
      ⟨mem_roof_of_mem_wave_path (L.start_mem_roof n) (L.simple n) (L.disjoint n)
          (fun _ h _ hb q _ => h _ hb q) t mem,
        ?_⟩
    intro A
    exact
      List.disjoint_of_nodup_append (by simpa using (L.simple n t).support_nodup)
        ((L.path n t).map_fst_darts ▸ List.mem_map.mpr ⟨d, C, rfl⟩)
        (List.mem_singleton.2
          (congrArg val
            (Classical.byContradiction fun ne =>
              Set.disjoint_left.mp (L.disjoint n ne) (L.path n ⟨_, A⟩).end_mem_support
                mem)))
  rcases le_total i j with le | le
  · have ⟨t, l, eq, D⟩ :=
      (L.extends_path i j le k).resolve_left
        (fun w => w _ ((L.path j k).dart_snd_mem_support_of_mem_darts b) o)
    exact e i t (mem_darts_of_snd_notMem_suffix _ _ eq b (fun h => D _ h o))
  · have A := L.trim i
    have v : roofSet G B (L.ends j) ⊆ roofSet G B (essential G B (L.ends i)) :=
      A ▸ L.mono le
    have x := roof_sdiff_subset_of_essential v (e j k b)
    rwa [← A] at x

lemma start_eq_of_support_append {i j} {t : L.ends i} {k : L.ends j} {l : List V}
    (eq :
      SimpleGraph.Walk.support (L.path j k) = SimpleGraph.Walk.support (L.path i t) ++ l) :
    L.start j k = L.start i t := by
  rw [← (L.path j k).cons_tail_support, ← (L.path i t).cons_tail_support,
    List.cons_append] at eq
  exact (List.cons.inj eq).1

lemma exists_support_append_of_inter {i j} (le : i ≤ j) {t : L.ends i} {k : L.ends j} {z}
    (hi : z ∈ SimpleGraph.Walk.support (L.path i t))
    (e : z ∈ SimpleGraph.Walk.support (L.path j k)) :
    ∃ l,
      SimpleGraph.Walk.support (L.path j k) = SimpleGraph.Walk.support (L.path i t) ++ l := by
  have d := L.mem_roof_of_mem_path i t hi
  have ⟨u, l, eq, f⟩ := (L.extends_path i j le k).resolve_left (fun b => b z e d)
  exact
    ⟨l,
      (Classical.byContradiction fun ne =>
          Set.disjoint_left.mp (L.disjoint i ne)
            ((List.mem_append.1 (eq ▸ e)).resolve_right (fun hl => f z hl d)) hi) ▸
        eq⟩

lemma pairwise_disjoint_track : Pairwise fun u v => Disjoint (L.track u) (L.track v) := by
  intro u v ne
  apply Set.disjoint_left.mpr
  rintro z ⟨i, t, rfl, hi⟩ ⟨j, k, rfl, hj⟩
  rcases le_total i j with le | le
  · have ⟨_, eq⟩ := L.exists_support_append_of_inter le hi hj
    exact ne (L.start_eq_of_support_append eq).symm
  · have ⟨_, eq⟩ := L.exists_support_append_of_inter le hj hi
    exact ne (L.start_eq_of_support_append eq)

lemma countable_track (u : V) : (L.track u).Countable := by
  let e := { t : (i : I) × L.ends i // L.start t.1 t.2 = u }
  let c (t : e) := SimpleGraph.Walk.support (L.path t.1.1 t.1.2)
  have d (a b : e) (le : a.1.1 ≤ b.1.1) : ∃ l, c b = c a ++ l := by
    apply L.exists_support_append_of_inter le (L.path _ a.1.2).start_mem_support
    exact (a.2.trans b.2.symm).symm ▸ (L.path _ b.1.2).start_mem_support
  have g (a b : e) (m : (c a).length = (c b).length) : c a = c b := by
    have j (x w : e) (le : x.1.1 ≤ w.1.1) (eq : (c x).length = (c w).length) : c x = c w := by
      have ⟨l, h⟩ := d x w le
      rw [h, List.length_append] at eq
      grind (splits := 3)
    grind (splits := 3)
  let length (t : e) := (c t).length
  have eq (n : Set.range length) : length n.2.choose = n.1 := n.2.choose_spec
  apply
    (countable_iUnion
        (fun n : Set.range length => (c n.2.choose).finite_toSet.countable)).mono
  rintro z ⟨i, k, src, hz⟩
  let t : e := ⟨⟨i, k⟩, src⟩
  let n : Set.range length := ⟨_, t, rfl⟩
  exact Set.mem_iUnion.2 ⟨n, g t _ (eq n).symm ▸ hz⟩

lemma notMem_range_start_of_le {u : V} {i j : I} (le : i ≤ j)
    (c : u ∈ roofSet G B (L.ends i)) (a : u ∉ Set.range (L.start i)) :
    u ∉ Set.range (L.start j) := by
  rintro ⟨k, rfl⟩
  have ⟨t, l, eq, _⟩ :=
    (L.extends_path i j le k).resolve_left (fun b => b _ (L.path j k).start_mem_support c)
  exact a ⟨t, (L.start_eq_of_support_append eq).symm⟩
end Ladder

open scoped Classical in
lemma sources_subset_range_of_disjoint_paths {K : Set V} (f : IsFree G A B)
    (g : A ⊆ roofSet G B K) (s : K → V) (p : ∀ k, SimpleGraph.Walk G (s k) k.1)
    (src : ∀ k, s k ∈ A) (d : ∀ k, (p k).IsPath) (c : (DisjointWalks p)) :
    A ⊆ Set.range s := by
  choose x hx mem last using fun k : K =>
    exists_last_hit_dropUntil (S := A) (p k) (d k) ⟨_, (p k).start_mem_support, src k⟩
  let q (k : K) := (p k).dropUntil (x k) (mem k)
  have b :=
    f.exists_mem_support_of_roofed_sources g x q hx
      (fun {k t} ne =>
        Set.disjoint_left.mpr fun _ h h' =>
          Set.disjoint_left.mp (c ne) ((p k).support_dropUntil_subset_support _ h)
            ((p t).support_dropUntil_subset_support _ h'))
  have eq (k : K) : s k = x k := by
    have ⟨t, i⟩ := b ⟨_, src k⟩
    have e :=
      Classical.byContradiction fun ne =>
        Set.disjoint_left.mp (c ne) ((p t).support_dropUntil_subset_support _ i)
          (p k).start_mem_support
    subst t
    exact last k _ i (src k)
  intro a ha
  have ⟨k, h⟩ := b ⟨a, ha⟩
  exact ⟨k, (eq k).trans (last k a h ha).symm⟩

namespace Ladder
variable {I : Type z} [LinearOrder I] {y : I → V}
variable (L : Ladder G A B y)

lemma sources_subset_range_start_bot [OrderBot I] (a : IsFree G A B) :
    A ⊆ Set.range (L.start ⊥) := by
  apply
    sources_subset_range_of_disjoint_paths a
      (Set.subset_union_left.trans (L.wave ⊥).sources_subset_roof) (L.start ⊥) (L.path ⊥) _
      (L.simple ⊥) (L.disjoint ⊥)
  intro k
  exact
    (L.src ⊥ k).elim id
      (by
        rintro ⟨j, h, _⟩
        exact (not_lt_bot h).elim)

lemma track_subset_roof_sdiff_of_notMem_range {u : V} (b : u ∈ A) {i : I}
    (a : u ∉ Set.range (L.start i)) : L.track u ⊆ roofSet G B (L.ends i) \ L.ends i := by
  rintro z ⟨j, k, eq, hz⟩
  by_cases le : j ≤ i
  · refine ⟨L.mono le (L.mem_roof_of_mem_path j k hz), fun ht => ?_⟩
    let t : L.ends i := ⟨z, ht⟩
    have ⟨_, p⟩ := L.exists_support_append_of_inter le hz (L.path i t).end_mem_support
    exact a ⟨t, (L.start_eq_of_support_append p).trans eq⟩
  · exact
      (L.notMem_range_start_of_le (le_of_not_ge le)
          ((L.wave i).sources_subset_roof (Or.inl b)) a ⟨k, eq⟩).elim
end Ladder
end

end CardinalInduction
end Web
end PaperLib.Menger
end

end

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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.Waves
import Mathlib.Tactic.Choose

/-!
# Cardinal bounds and linkages at singular cardinals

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

namespace CardinalInduction
open Cardinal Set Compactness

lemma mk_iUnion_le_of_bounded {κ : Cardinal.{z}} (a : Cardinal.aleph0 ≤ κ) {I : Type z}
    (b : #I ≤ κ) (D : I → Set V) (c : ∀ i, #(D i) ≤ κ) : #(⋃ i, D i) ≤ κ :=
  (mk_iUnion_le D).trans ((mul_le_mul' b (ciSup_le' c)).trans_eq (mul_eq_self a))

lemma mk_iUnion_nat_le_of_bounded {κ : Cardinal.{z}} (hκ : Cardinal.aleph0 ≤ κ)
    (D : ℕ → Set V) (hD : ∀ i, #(D i) ≤ κ) : #(⋃ i, D i) ≤ κ := by
  have h : (⋃ i, D i) ⊆ ⋃ j : Set.range D, j.val := by
    intro x hx
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion.mpr ⟨⟨_, i, rfl⟩, hi⟩
  apply (Cardinal.mk_le_mk_of_subset h).trans
  apply
    mk_iUnion_le_of_bounded hκ
      ((Cardinal.le_aleph0_iff_set_countable.2 (Set.countable_range D)).trans hκ)
      (fun j : Set.range D => j.val)
  rintro ⟨_, i, rfl⟩
  exact hD i

lemma mk_union_le_of_bounded {κ : Cardinal.{z}} (a : Cardinal.aleph0 ≤ κ) {S T : Set V}
    (c : #S ≤ κ) (b : #T ≤ κ) : #(S ∪ T : Set V) ≤ κ :=
  (Cardinal.mk_union_le S T).trans ((add_le_add c b).trans_eq (add_eq_self a))

lemma mk_iUnion_finset_lt {κ : Cardinal.{z}} (c : Cardinal.aleph0 < κ) {I : Type z}
    (a : #I < κ) (s : I → Finset V) : #(⋃ i, (↑(s i) : Set V)) < κ := by
  apply lt_of_le_of_lt (b := max Cardinal.aleph0 (#I)) _ (max_lt c a)
  apply mk_iUnion_le_of_bounded (le_max_left _ _) (le_max_right _ _)
  intro i
  exact
    (Cardinal.le_aleph0_iff_set_countable.2 (s i).finite_toSet.countable).trans
      (le_max_left _ _)
end CardinalInduction

section
open Set

open scoped Classical in
lemma isWaveEnd_union_of_delete {D : Set V} {K : Set ↥(Dᶜ)}
    (l : IsWave (G.induce Dᶜ) (Set.preimage val A) (Set.preimage val B) K) :
    IsWave G (A ∪ D) B (D ∪ val '' K) := by
  have ⟨b, q, hb, _, _, O, o⟩ := l
  let R := Dᶜ
  let L := D ∪ val '' K
  let d : G.induce R ↪g G := SimpleGraph.Embedding.induce _
  let c (i : L) (h : i.1 ∉ D) : K := ⟨⟨i.1, h⟩, (by grind (splits := 4))⟩
  let C (i : L) := if h : _ then i.1 else (b (c i h)).1
  let p (i : L) : SimpleGraph.Walk G i.1 (C i) :=
    if h : _ then SimpleGraph.Walk.nil.copy rfl (by simp [C, h])
    else
      ((q (c i h)).map d.toHom).reverse.copy rfl
        (by
          simp [C, h]
          rfl)
  have e (i : L) {z} (u : z ∈ SimpleGraph.Walk.support (p i)) :
    (z = i.1 ∧ i.1 ∈ D) ∨
      ∃ h : i.1 ∉ D, ∃ v ∈ SimpleGraph.Walk.support (q (c i h)), v.1 = z := by
    by_cases h : i.1 ∈ D
    · left
      exact ⟨by simpa [p, h, SimpleGraph.Walk.support_copy] using u, h⟩
    · right
      refine ⟨h, ?_⟩
      have eq :
        SimpleGraph.Walk.support (p i) =
          SimpleGraph.Walk.support ((q (c i h)).map d.toHom).reverse := by
        dsimp only [p]
        rw [dite_eq_right h]
        exact SimpleGraph.Walk.support_copy _ _ _
      have I := eq ▸ u
      exact
        List.mem_map.mp
          ((show
              SimpleGraph.Walk.support ((q (c i h)).map d.toHom) =
                (SimpleGraph.Walk.support (q _)).map val
              from SimpleGraph.Walk.support_map ..) ▸
            (by simpa using I))
  apply isWaveEnd_of_reverse_linkage
  · intro a ha v H w _
    by_cases n : ∃ z ∈ SimpleGraph.Walk.support w, z ∈ D
    · grind
    have m (z) (u : z ∈ SimpleGraph.Walk.support w) : z ∈ R := fun h => n ⟨z, u, h⟩
    let r := w.induce R m
    have ⟨x, F, J⟩ := o _ (ha.resolve_right (m a w.start_mem_support)) _ H _ r.toPath.2
    exact
      ⟨x.1, val_mem_support_of_mem_induce (r.support_toPath_subset_support F),
        Or.inr ⟨x, J, rfl⟩⟩
  · refine ⟨C, p, fun i => ?_, ?_⟩
    · by_cases h : i.1 ∈ D
      · exact Or.inr (by simp [C, h])
      · grind
    · intro i j E
      apply Set.disjoint_left.mpr
      intro z hi M
      rcases e i hi with ⟨ei, di⟩ | ⟨ni, x, F, ex⟩ <;>
        rcases e j M with ⟨ej, dj⟩ | ⟨nj, y, hy, ey⟩
      · grind
      · grind
      · grind
      · exact
          Set.disjoint_left.mp
            (O (fun eq => E (Subtype.ext (congrArg (fun k : K => k.1.1) eq)))) F
            (Subtype.ext (ey.trans ex.symm) ▸ hy)

lemma IsWave.join_of_added_sources {T E L : Set V} (a : IsWave G A B T)
    (c : E ⊆ roofSet G B T) (b : IsWave G (A ∪ E) B L) :
    IsWave G A B (essential G B (T ∪ L)) :=
  a.join_of_sources_subset_roof (Set.union_subset a.sources_subset_roof c) b

open scoped Classical in
lemma IsWave.ground_of_linkable_inter {D : Set V} {T L : Set ↥(Dᶜ)}
    (ht : IsWave (G.induce Dᶜ) (Set.preimage val A) (Set.preimage val B) T)
    (C :
      ∀ a ∈ A ∪ D,
        ∀ b ∈ B,
          ∀ p : SimpleGraph.Walk G a b,
            p.IsPath → ∃ z ∈ SimpleGraph.Walk.support p, z ∈ val '' L)
    (I :
      HasLinkage (G.induce Dᶜ) L
        (roofSet (G.induce Dᶜ) (Set.preimage val B) T ∩
          roofSet (G.induce Dᶜ) (Set.preimage val B) L)) :
    let J := essential (G.induce Dᶜ) (Set.preimage val B) (T ∪ L)
    IsWave G A B (val '' J) := by
  let R := Dᶜ
  let H := G.induce R
  let Y : Set R := Set.preimage val B
  let E := roofSet H Y T ∩ roofSet H Y L
  let m : H ↪g G := SimpleGraph.Embedding.induce _
  let J := essential H Y (T ∪ L)
  obtain ⟨s, q, hs, _, _, hd, _⟩ :=
    ht.join_of_added_sources (E := E) Set.inter_subset_left
      (by
        apply isWaveEnd_of_reverse_linkage
        · intro x hx b hb p hp
          rcases hx with hx | he
          · obtain ⟨z, hz, v, Z, rfl⟩ :=
              C _ (Or.inl hx) _ hb (p.map m.toHom) (hp.map m.injective)
            have ⟨u, hu, eq⟩ :=
              List.mem_map.mp
                ((show
                    SimpleGraph.Walk.support (p.map m.toHom) =
                      (SimpleGraph.Walk.support p).map val
                    from SimpleGraph.Walk.support_map ..) ▸
                  hz)
            exact ⟨v, Subtype.ext eq ▸ hu, Z⟩
          · exact he.2 _ hb p
        · obtain ⟨s, p, hs, hd⟩ := I
          exact ⟨s, p, fun i => Or.inr (hs i), hd⟩)
  have t {v : R} (Z : v ∈ L) : v ∈ roofSet H Y J :=
    roof_subset_roof_essential (subset_roof (Or.inr Z : v ∈ T ∪ L))
  let K : Set V := val '' J
  have y (k : K) : ∃ j : J, j.1.1 = k.1 := by
    have ⟨v, Z, e⟩ := k.2
    exact ⟨⟨v, Z⟩, e⟩
  choose d eq using y
  let w (k : K) := ((q (d k)).map m.toHom).copy rfl (eq k)
  have n (k : K) :
    SimpleGraph.Walk.support (w k) = (SimpleGraph.Walk.support (q _)).map val :=
    (SimpleGraph.Walk.support_copy ..).trans (SimpleGraph.Walk.support_map ..)
  apply isWaveEnd_of_reverse_linkage
  · intro a ha b hb p hp
    have ⟨l, hl, O⟩ := C a (Or.inl ha) b hb p hp
    let W := p.reverse
    have o : l ∈ SimpleGraph.Walk.support W := by simpa [W] using hl
    let F := W.takeUntil l o
    have ⟨c, hc, r, M, only⟩ := exists_first_hit (S := D ∪ val '' L) F (Or.inr O)
    have Q : c ∈ val '' L := by
      rcases hc with hc | hc
      · have ⟨v, Z, hL⟩ := C c (Or.inr hc) b hb _ r.reverse.toPath.2
        exact
          only v (by simpa using r.reverse.support_toPath_subset_support Z) (Or.inr hL) ▸ hL
      · exact hc
    obtain ⟨c', U, rfl⟩ := Q
    have ⟨z, hz, hJ⟩ :=
      t U _ hb
        (r.reverse.induce R
          (fun v (Z : v ∈ SimpleGraph.Walk.support r.reverse) =>
            by
            intro hD
            exact c'.2 (only v (by simpa using Z) (Or.inl hD) ▸ hD)))
    exact
      ⟨z.1, by
        simpa [W] using
          W.support_takeUntil_subset_support o
            (M (by simpa using val_mem_support_of_mem_induce hz)),
        z, hJ, rfl⟩
  · refine ⟨fun k => (s (d k)).1, fun k => (w k).reverse, fun k => hs _, ?_⟩
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    change z ∈ SimpleGraph.Walk.support (w i).reverse at hi
    change z ∈ SimpleGraph.Walk.support (w j).reverse at hj
    obtain ⟨u, hu, rfl⟩ :=
      List.mem_map.mp (n i ▸ (show z ∈ SimpleGraph.Walk.support (w i) by simpa using hi))
    obtain ⟨v, Z, e⟩ :=
      List.mem_map.mp (n j ▸ (show u.1 ∈ SimpleGraph.Walk.support (w j) by simpa using hj))
    exact
      Set.disjoint_left.mp
        (hd
          (fun h =>
            hij
              (Subtype.ext
                ((eq i).symm.trans ((congrArg (fun k : J => k.1.1) h).trans (eq j))))))
        hu (Subtype.ext e ▸ Z)
open Cardinal Order

lemma exists_choice_stationary_range {α I : Type z} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (p : Cardinal.aleph0 < cof α) (F : I → Set α)
    (ne : ∀ i, (F i).Nonempty) (l : ∀ i, ¬IsStationary (F i))
    (m : IsStationary (⋃ i, F i)) :
    ∃ g : I → α, (∀ i, g i ∈ F i) ∧ IsStationary (Set.range g) := by
  let S := ⋃ i, F i
  choose a belongs using (fun (x : S) => Set.mem_iUnion.1 x.2)
  let b (i : I) : Set α := {x | ∃ h : x ∈ S, a ⟨x, h⟩ = i}
  have o (i) : ∃ z ∈ F i, ∀ x ∈ b i, z ∈ b i ∧ z ≤ x := by
    by_cases h : (b i).Nonempty
    · let z := wellFounded_lt.min (b i) h
      have s : z ∈ b i := wellFounded_lt.min_mem _ _
      have ⟨u, eq⟩ := s
      exact
        ⟨z, eq ▸ belongs _, fun x r =>
          ⟨⟨u, eq⟩, le_of_not_gt (wellFounded_lt.not_lt_min _ r)⟩⟩
    · have ⟨z, s⟩ := ne i
      exact ⟨z, s, fun x r => (h ⟨x, r⟩).elim⟩
  choose g hg spec using o
  refine ⟨g, hg, ?_⟩
  intro C G
  by_contra k
  let c (x : ↥(S ∩ C)) : S := ⟨x.1, x.2.1⟩
  let f (x : ↥(S ∩ C)) := g (a (c x))
  have j (x : ↥(S ∩ C)) := spec (a (c x)) x.1 ⟨x.2.1, rfl⟩
  have ⟨β, t⟩ :=
    exists_stationary_fiber_of_regressive p
      (by
        intro D E
        have ⟨x, r, B, A⟩ := m (G.inter p.ne' E)
        exact ⟨x, ⟨r, B⟩, A⟩)
      f (fun (x : ↥(S ∩ C)) => lt_of_le_of_ne (j x).2 (fun e => k ⟨x.1, ⟨_, e⟩, x.2.2⟩))
  have ⟨_, x, _, H⟩ := t.nonempty
  have ⟨K, w⟩ := (j x).1
  apply l (a (c x)) (t.mono ?_)
  rintro _ ⟨y, rfl, ey⟩
  have ⟨J, v⟩ := (j y).1
  grind (splits := 3)
end

namespace CardinalInduction
open Cardinal Set Order

lemma isClub_Ici {α : Type z} [LinearOrder α] (i : α) : IsClub (Ici i) :=
  ⟨fun _ hs hn _ _ lub => by
    have ⟨x, b⟩ := hn
    exact (hs b).trans (lub.1 b), fun a => ⟨_, le_max_left _ _, le_max_right _ _⟩⟩

private lemma exists_disjoint_selection_of_coherent_stages {I A : Type z} [LinearOrder I]
    [WellFoundedLT I] (D : I → ℕ → Set A) (s : ∀ i, Monotone (D i))
    (c : ∀ i n, D i n → Finset V)
    (u : ∀ i n, Pairwise fun a b => Disjoint (c i n a) (c i n b))
    (f : ∀ i n m (h : n ≤ m) (a : D i n), c i n a ⊆ c i m ⟨a.1, s i h a.2⟩)
    (g :
      ∀ i j n (a : D i n) (b : D j n), ¬Disjoint (c i n a) (c j n b) → b.1 ∈ D i (n + 1)) :
    ∃ w : { a : A // ∃ i n, a ∈ D i n } → Finset V,
      (∀ a : { a : A // ∃ i n, a ∈ D i n },
          ∃ i n, ∃ h : a.1 ∈ D i n, w a = c i n ⟨a.1, h⟩) ∧
        Pairwise fun a b => Disjoint (w a) (w b) := by
  let k (a : A) := {i | ∃ n, a ∈ D i n}
  let C := {a : A | (k a).Nonempty}
  let v (a : C) := wellFounded_lt.min _ a.2
  choose d atStage using (fun (a : C) => wellFounded_lt.min_mem _ a.2)
  let w (a : C) := c _ _ ⟨a.1, atStage a⟩
  have l (a b : C) (B : v a ≤ v b) (ne : a ≠ b) : Disjoint (w a) (w b) := by
    let n := max (d a) (d b)
    let x : D (v a) n := ⟨a.1, s _ (le_max_left _ _) (atStage a)⟩
    let y : D (v b) n := ⟨b.1, s _ (le_max_right _ _) (atStage b)⟩
    apply Disjoint.mono (f _ _ _ (le_max_left _ _) _) (f _ _ _ (le_max_right _ _) _)
    change Disjoint (c _ n x) (c _ n y)
    by_contra p
    have eq :=
      le_antisymm B
        ((fun (a : C) {i} (hi : i ∈ k a.1) => le_of_not_gt (wellFounded_lt.not_lt_min _ hi))
          b ⟨n + 1, g _ _ n x y p⟩)
    have o (i j : I) (e : i = j) (x) (y) (z : x.1 ≠ y.1) : Disjoint (c i n x) (c j n y) := by
      subst j
      exact u _ _ (fun h => z (congrArg val h))
    exact p (o _ _ eq x y (fun e => ne (Subtype.ext e)))
  refine ⟨w, fun a => ⟨v a, d a, _, rfl⟩, fun {a b} ne => ?_⟩
  exact (le_total (v a) (v b)).elim (fun h => l a b h ne) (fun h => (l b a h ne.symm).symm)

open scoped Classical in
private lemma linkable_of_disjoint_extension [DecidableEq V] {C : Set A} (f : C → Finset V)
    (l :
      ∀ a : C,
        ∃ b ∈ B,
          ∃ p : SimpleGraph.Walk G a.1.1 b, (SimpleGraph.Walk.support p).toFinset = f a)
    (o : Pairwise fun a b => Disjoint (f a) (f b)) {X : Set V}
    (m : ∀ a : A, a ∉ C → a.1 ∈ X) (b : X → V) (p : ∀ x : X, SimpleGraph.Walk G x.1 (b x))
    (hb : ∀ x, b x ∈ B) (s : (DisjointWalks p))
    (k :
      ∀ (a : C) (x : X),
        (∃ v ∈ f a, v ∈ SimpleGraph.Walk.support (p x)) → ∀ y : A, y.1 = x.1 → y ∈ C) :
    HasLinkage G A B := by
  choose r hd w hw using l
  let x (a : A) (ha : a ∉ C) : X := ⟨a.1, m a ha⟩
  let d (a : A) := if h : a ∈ C then r ⟨a, h⟩ else b (x a h)
  let q (a : A) : SimpleGraph.Walk G a.1 (d a) :=
    if h : a ∈ C then (w ⟨a, h⟩).copy rfl (by simp [d, h])
    else (p (x a h)).copy rfl (by simp [d, h])
  have g (a : A) (ha : a ∈ C) {v} (j : v ∈ SimpleGraph.Walk.support (q a)) :
    v ∈ f ⟨a, ha⟩ := by
    rw [← hw]
    exact List.mem_toFinset.2 (by simpa [q, ha, SimpleGraph.Walk.support_copy] using j)
  have n (a : A) (ha : a ∉ C) {v} (j : v ∈ SimpleGraph.Walk.support (q a)) :
    v ∈ SimpleGraph.Walk.support (p (x a ha)) := by
    simpa [q, ha, SimpleGraph.Walk.support_copy] using j
  refine ⟨d, q, fun a => ?_, fun {a c} ne => Set.disjoint_left.mpr fun v va vc => ?_⟩
  · by_cases h : a ∈ C
    · grind
    · simpa [d, h] using hb (x a h)
  by_cases ha : a ∈ C <;> by_cases i : c ∈ C
  · exact Finset.disjoint_left.1 (o (fun e => ne (congrArg val e))) (g a ha va) (g c i vc)
  · exact i (k _ _ ⟨v, g a ha va, n c i vc⟩ c rfl)
  · exact ha (k _ _ ⟨v, g c i vc, n a ha va⟩ a rfl)
  · exact
      Set.disjoint_left.mp (s (fun e => ne (Subtype.ext (congrArg (fun z : X => z.1) e))))
        (n a ha va) (n c i vc)

private lemma subsingleton_sources_through_vertex (A : Set V) {X : Set V} {b : X → V}
    {p : ∀ x : X, SimpleGraph.Walk G x.1 (b x)} (d : (DisjointWalks p)) (v : V) :
    {a : A | ∃ h : a.1 ∈ X, v ∈ SimpleGraph.Walk.support (p ⟨a.1, h⟩)}.Subsingleton := by
  rintro a ⟨ha, va⟩ c ⟨hc, vc⟩
  by_contra ne
  exact
    Set.disjoint_left.mp (d (fun e => ne (Subtype.ext (congrArg (fun z : X => z.1) e)))) va
      vc

lemma linkable_sdiff_all_sources (G : SimpleGraph V) (A B : Set V) :
    HasLinkage G (A \ (val '' (univ : Set A))) B := by
  have b : A \ (val '' (univ : Set A)) = ∅ := by
    ext v
    simp
  rw [b]
  exact ⟨fun a => a.1, fun _ => .nil, fun a => a.2.elim, fun {a} => a.2.elim⟩

private lemma linkable_of_extendable_batches {I : Type z} [DecidableEq V] [LinearOrder I]
    [WellFoundedLT I] (μ : I → Cardinal.{z}) (d : ∀ i, Cardinal.aleph0 ≤ μ i)
    (M : ∀ i, #I ≤ μ i) (L : I → Set A) (S : Set A) (J : ∀ a ∈ S, ∃ i, a ∈ L i)
    (W : HasLinkage G (A \ (val '' S)) B) {Q : Type*} (c : Q → Set A)
    (f : ∀ q (a : c q), pathOptions G A B a.1)
    (E : ∀ q, Pairwise fun a b => Disjoint (f q a).1 (f q b).1)
    (N : ∀ i, ∃ q, L i ⊆ c q ∧ #(c q) ≤ μ i)
    (H :
      ∀ i q (T : Set A),
        c q ⊆ T →
          #T ≤ μ i →
            ∃ r,
              T ⊆ c r ∧
                #(c r) ≤ μ i ∧ ∀ a : c q, ∃ h : a.1 ∈ c r, (f q a).1 ⊆ (f r ⟨a.1, h⟩).1) :
    HasLinkage G A B := by
  let K := (i : I) → { q : Q // #(c q) ≤ μ i }
  let l (q : Q) := ⋃ a : c q, ((f q a).1 : Set V)
  let u (q : Q) (v : V) := {a : A | ∃ h : a ∈ c q, v ∈ (f q ⟨a, h⟩).1}
  have F (q : Q) (v : V) : (u q v).Subsingleton := by
    rintro a ⟨ha, va⟩ b ⟨hb, vb⟩
    by_contra ne
    exact Finset.disjoint_left.1 (E q (fun e => ne (congrArg val e))) va vb
  have ⟨b, p, hb, hp⟩ := W
  let X := A \ (val '' S)
  let g (v : V) := {a : A | ∃ h : a.1 ∈ X, v ∈ SimpleGraph.Walk.support (p ⟨a.1, h⟩)}
  have t (v : V) : (g v).Subsingleton := subsingleton_sources_through_vertex A hp v
  let C (R : K) (i : I) := c (R i).1 ∪ ⋃ v : l (R i).1, (⋃ j, u (R j).1 v.1) ∪ g v.1
  choose initial contains initialSize using N
  choose next takes nextSize keeps using fun (R : K) i =>
    H i (R i).1 _ Set.subset_union_left
      ((by
        exact
          mk_union_le_of_bounded (d i) (R i).2
            (mk_iUnion_le_of_bounded (d i)
              (mk_iUnion_le_of_bounded (d i) (R i).2 _
                (fun a =>
                  (Cardinal.le_aleph0_iff_set_countable.2
                        (f _ a).1.finite_toSet.countable).trans
                    (d i)))
              _
              (fun v =>
                mk_union_le_of_bounded (d i)
                  (mk_iUnion_le_of_bounded (d i) (M i) _
                    (fun j =>
                      (Cardinal.le_aleph0_iff_set_countable.2
                            (F (R j).1 v.1).countable).trans
                        (d i)))
                  ((Cardinal.le_aleph0_iff_set_countable.2 (t v.1).countable).trans
                    (d i))))))
  let k : ℕ → K := Nat.rec (fun i => ⟨_, initialSize i⟩) (fun _ R i => ⟨_, nextSize R i⟩)
  let q (i : I) (n : ℕ) := (k n i).1
  let D (i : I) (n : ℕ) := c (q i n)
  have Z (i : I) (n : ℕ) : D i n ⊆ D i (n + 1) := fun _ ha => takes (k n) i (Or.inl ha)
  have O (i : I) := monotone_nat_of_le_succ (Z i)
  have s (i : I) (n m : ℕ) (h : n ≤ m) (a) : (f _ a).1 ⊆ (f _ ⟨a.1, O i h a.2⟩).1 := by
    induction m, h using Nat.le_induction with
    | base => exact Finset.Subset.refl _
    | succ m h ih =>
      have ⟨_, sub⟩ := keeps (k m) i ⟨a.1, O i h a.2⟩
      exact ih.trans sub
  have o (i j : I) (n : ℕ) (a) (b) (clash : ¬Disjoint (f (q i n) a).1 (f (q j n) b).1) :
    b.1 ∈ D i (n + 1) := by
    have ⟨v, va, vb⟩ := Finset.not_disjoint_iff.1 clash
    exact
      takes (k n) i
        (Or.inr
          (Set.mem_iUnion.2
            ⟨⟨v, Set.mem_iUnion.2 ⟨a, va⟩⟩, Or.inl (Set.mem_iUnion.2 ⟨j, b.2, vb⟩)⟩))
  have ⟨Y, mem, dis⟩ :=
    exists_disjoint_selection_of_coherent_stages D O _ (fun i n => E _) s o
  refine
    linkable_of_disjoint_extension (C := {a : A | ∃ i n, a ∈ D i n}) Y ?_ dis ?_ b p hb hp
      ?_
  · intro a
    have ⟨i, n, h, e⟩ := mem a
    have ⟨z, hz, w, _, hw, _⟩ := (f _ ⟨a.1, h⟩).2
    exact ⟨z, hz, w, hw.trans e.symm⟩
  · intro a ha
    refine ⟨a.2, ?_⟩
    rintro ⟨z, hz, eq⟩
    have ⟨i, hi⟩ := J a (Subtype.ext eq ▸ hz)
    exact ha ⟨i, 0, contains i hi⟩
  · rintro a x ⟨v, hv, hw⟩ y e
    have ⟨i, n, h, eq⟩ := mem a
    exact
      ⟨i, n + 1,
        takes (k n) i
          (Or.inr
            (Set.mem_iUnion.2
              ⟨⟨v, Set.mem_iUnion.2 ⟨_, eq ▸ hv⟩⟩,
                Or.inr
                  (⟨_, by
                    have eqx : (⟨y.1, e ▸ x.2⟩ : X) = x := Subtype.ext e
                    rw [eqx]
                    exact hw⟩)⟩))⟩

/-- Disjoint walks enter a region where their endpoints form an unhindered web. -/
structure PartialLinkage (G : SimpleGraph V) (A B : Set V) where
  /-- The induced subgraph on this region carries the residual web. -/
  region : Set V
  /-- Each source has an assigned endpoint in the residual region. -/
  endpoint : A → region
  /-- Each walk runs from a source to its endpoint in the region. -/
  walk : ∀ a : A, SimpleGraph.Walk G a.1 (endpoint a).1
  disjoint : (DisjointWalks walk)
  last : ∀ a : A, ∀ v ∈ SimpleGraph.Walk.support (walk a), v ∈ region → v = (endpoint a).1
  free : IsFree (G.induce region) (Set.range endpoint) (Set.preimage val B)

namespace PartialLinkage

/-- View the endpoint of a source as an element of the endpoint range. -/
def front (s : PartialLinkage G A B) (a : A) : Set.range s.endpoint :=
  ⟨_, a, rfl⟩

private lemma endpoint_injective (s : PartialLinkage G A B) : Function.Injective s.endpoint := by
  intro a b d
  by_contra c
  exact
    Set.disjoint_left.mp (s.disjoint c) (s.walk a).end_mem_support
      (by
        rw [d]
        exact (s.walk b).end_mem_support)

lemma front_injective (s : PartialLinkage G A B) : Function.Injective s.front :=
  fun _ _ e => s.endpoint_injective (congrArg val e)

lemma front_surjective (s : PartialLinkage G A B) : Surjective s.front := by
  rintro ⟨_, a, rfl⟩
  exact ⟨a, rfl⟩
variable (s : PartialLinkage G A B)
  (t : PartialLinkage (G.induce s.region) (Set.range s.endpoint) (Set.preimage val B))

/-- Concatenate the two successive walks from a given source. -/
def appendWalk (a : A) : SimpleGraph.Walk G a.1 (t.endpoint (s.front a)).1.1 :=
  (s.walk a).append ((t.walk (s.front a)).map (SimpleGraph.Embedding.induce s.region).toHom)

lemma mem_support_appendWalk_iff (a : A) (v : V) :
    v ∈ SimpleGraph.Walk.support (s.appendWalk t a) ↔
      v ∈ SimpleGraph.Walk.support (s.walk a) ∨
        ∃ z ∈ SimpleGraph.Walk.support (t.walk (s.front a)), z.1 = v := by
  exact
    (SimpleGraph.Walk.mem_support_append_iff (s.walk a)
          ((t.walk (s.front a)).map (SimpleGraph.Embedding.induce s.region).toHom)).trans
      (or_congr Iff.rfl (SimpleGraph.Walk.support_map .. ▸ List.mem_map))

/-- Compose successive linkage steps inside nested regions. -/
def compose : PartialLinkage G A B := by
  let R := val '' t.region
  let f (a : A) : R := ⟨(t.endpoint (s.front a)).1.1, _, (t.endpoint (s.front a)).2, rfl⟩
  let l : G.induce R ≃g (G.induce s.region).induce t.region :=
    ⟨({ toFun := fun z =>
          ⟨⟨z.1, by
              have ⟨v, _, eq⟩ := z.2
              exact eq ▸ v.2⟩,
            by
            have ⟨v, o, eq⟩ := z.2
            exact (show v = ⟨z.1, _⟩ from Subtype.ext eq) ▸ o⟩
        invFun := fun z => ⟨_, _, z.2, rfl⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }), Iff.rfl⟩
  have q : l ⁻¹' Set.range t.endpoint = Set.range f := by
    ext z
    constructor
    · rintro ⟨w, m⟩
      obtain ⟨a, rfl⟩ := s.front_surjective w
      exact ⟨a, Subtype.ext (congrArg (fun u : t.region => u.1.1) m)⟩
    · rintro ⟨a, rfl⟩
      exact ⟨_, rfl⟩
  have d := IsFree.preimage_iso t.free l
  rw [q] at d
  refine ⟨R, f, s.appendWalk t, ?_, ?_, d⟩
  · intro a b p
    apply Set.disjoint_left.mpr
    intro v ha hb
    have c (i j : A) (ne : i ≠ j) (o : v ∈ SimpleGraph.Walk.support (s.walk i)) (w)
      (m : w ∈ SimpleGraph.Walk.support (t.walk (s.front j))) (n : w.1 = v) : False := by
      exact
        Set.disjoint_left.mp (t.disjoint (s.front_injective.ne ne))
          (t.walk (s.front i)).start_mem_support
          (show s.endpoint i ∈ SimpleGraph.Walk.support (t.walk _) from
            Subtype.ext (n.trans (s.last i v o (n ▸ w.2))) ▸ m)
    rcases (s.mem_support_appendWalk_iff t a v).1 ha with h | ⟨w, m, n⟩
    · rcases (s.mem_support_appendWalk_iff t b v).1 hb with h' | ⟨w, m, n⟩
      · exact Set.disjoint_left.mp (s.disjoint p) h h'
      · exact c a b p h w m n
    · rcases (s.mem_support_appendWalk_iff t b v).1 hb with h' | ⟨z, hz, hzv⟩
      · exact c b a p.symm h' w m n
      · exact
          Set.disjoint_left.mp (t.disjoint (s.front_injective.ne p)) m
            (Subtype.ext (hzv.trans n.symm) ▸ hz)
  · rintro a _ o ⟨w, m, rfl⟩
    exact
      congrArg val
        (t.last _ _
          (by
            rcases (s.mem_support_appendWalk_iff t a w.1).1 o with old | ⟨z, hz, n⟩
            · exact
                Subtype.ext (s.last a _ old w.2) ▸ (t.walk (s.front a)).start_mem_support
            · exact Subtype.ext n ▸ hz)
          m)

private lemma exists_pathOption_of_endpoint_mem [DecidableEq V] (a : A)
    (hb : (s.endpoint a).1 ∈ B) :
    ∃ o : pathOptions G A B a, ∀ v ∈ o.1, v ∈ SimpleGraph.Walk.support (s.walk a) := by
  let p := (s.walk a).toPath
  have b (v) (f : v ∈ (SimpleGraph.Walk.support p.1).toFinset) :=
    (s.walk a).support_toPath_subset_support (List.mem_toFinset.1 f)
  refine ⟨⟨_, _, hb, p.1, p.2, rfl, ?_⟩, b⟩
  intro x d c
  by_contra g
  exact
    Set.disjoint_left.mp (s.disjoint (fun e => g (congrArg val e).symm)) (b _ d)
      (s.walk ⟨x, c⟩).start_mem_support
end PartialLinkage

/-- Under the given size bounds, one step can link any small batch to targets. -/
@[expose] def PartialLinkageBound (b κ c : Cardinal.{z}) : Prop :=
  ∀ (V) (G) (A B : Set V),
    #V ≤ c →
      #A = κ →
        IsFree G A B →
          ∀ D : Set A, #D < b → ∃ s : PartialLinkage G A B, ∀ a ∈ D, (s.endpoint a).1 ∈ B

/-- A linkage step records a path support for each marked source. -/
structure MarkedStep [DecidableEq V] (G : SimpleGraph V) (A B : Set V) extends
    PartialLinkage G A B where
  /-- These sources have a chosen path to a target. -/
  domain : Set A
  /-- The chosen path support lies within the walk for the marked source. -/
  path : ∀ a : domain, pathOptions G A B a.1
  subset_support : ∀ a : domain, ∀ v ∈ (path a).1, v ∈ SimpleGraph.Walk.support (walk a.1)

open scoped Classical in
private lemma MarkedStep.exists_extension_preserving_paths [DecidableEq V] {i κ n : Cardinal.{z}}
    (l : #V ≤ n) (m : #A = κ) (c : PartialLinkageBound i κ n) (q : MarkedStep G A B)
    (T : Set A) (b : q.domain ⊆ T) (d : #T < i) :
    ∃ r : MarkedStep G A B,
      r.domain = T ∧
        ∀ a : q.domain, ∃ h : a.1 ∈ r.domain, (r.path ⟨a.1, h⟩).1 = (q.path a).1 := by
  let s := q.toPartialLinkage
  have f :=
    (mk_congr (Equiv.ofBijective _ ⟨s.front_injective, s.front_surjective⟩)).symm.trans m
  have ⟨t, e⟩ :=
    c _ _ _ _ ((Cardinal.mk_set_le _).trans l) f s.free (s.front '' T)
      (Cardinal.mk_image_le.trans_lt d)
  let u := s.compose t
  choose g ins using fun a : T =>
    u.exists_pathOption_of_endpoint_mem a.1 (e (s.front a.1) ⟨a.1, a.2, rfl⟩)
  let p (a : T) := if h : a.1 ∈ q.domain then q.path ⟨a.1, h⟩ else g a
  exact
    ⟨⟨u, T, p,
        (fun (a : T) (v : V) (j : v ∈ (p a).1) =>
          by
          by_cases h : a.1 ∈ q.domain
          · exact
              (s.mem_support_appendWalk_iff t _ _).2
                (Or.inl (q.subset_support _ v (by simpa [p, h] using j)))
          · grind)⟩,
      rfl, fun a => ⟨b a.2, by simp [p, a.2]⟩⟩

open scoped Classical in
lemma linkable_of_singular_batch (z : IsFree G A B) (S : Set A)
    (d : (#S).IsSingular) (m : HasLinkage G (A \ (val '' S)) B)
    (c : PartialLinkageBound (#S) (#A) (#V)) : HasLinkage G A B := by
  let κ := #S
  have l := d.aleph0_le.lt_of_ne (fun h => not_isSingular_aleph0 (h ▸ d))
  have ⟨n, u, g⟩ := Cardinal.exists_ord_eq_type_lt S
  let := n
  let := u
  have ⟨I, j, E⟩ := Order.exists_cof_eq S
  let F (i : I) := max (max Cardinal.aleph0 (#I)) (#(Iic i.1))
  let f (i : I) : Set A := val '' Iic i.1
  apply
    linkable_of_extendable_batches F (fun i => (le_max_left ..).trans (le_max_left ..))
      (fun i => (le_max_right ..).trans (le_max_left ..)) f S
      (fun a ha => by
        have ⟨i, hi, w⟩ := j ⟨a, ha⟩
        exact ⟨⟨i, hi⟩, ⟨a, ha⟩, w, rfl⟩)
      m (fun q : MarkedStep G A B => q.domain) (fun q => q.path)
  · intro q a b ne
    exact
      Finset.disjoint_left.2 fun v ha hb =>
        Set.disjoint_left.mp (q.disjoint (fun e => ne (Subtype.ext e)))
          (q.subset_support a v ha) (q.subset_support b v hb)
  · intro i
    let D := f i
    have ⟨s, t⟩ :=
      c _ _ _ _ le_rfl rfl z D (Cardinal.mk_image_le.trans_lt (mk_Iic_lt i.1 g l.le))
    choose p hp using fun a : D => s.exists_pathOption_of_endpoint_mem a.1 (t _ a.2)
    exact ⟨⟨s, D, p, hp⟩, subset_rfl, Cardinal.mk_image_le.trans (le_max_right ..)⟩
  · intro i q T contains bound
    have ⟨r, eq, o⟩ :=
      q.exists_extension_preserving_paths le_rfl rfl c T contains
        (bound.trans_lt
          ((max_lt
            (max_lt l
              (by
                rw [E, ← Ordinal.cof_type, ← g]
                exact d.cof_ord_lt))
            (mk_Iic_lt i.1 g l.le))))
    refine ⟨r, eq ▸ subset_rfl, eq ▸ bound, ?_⟩
    intro a
    have ⟨h, C⟩ := o a
    exact ⟨h, C.ge⟩

/-- A finite partial linkage leaves an embedded unhindered web for other sources. -/
structure FiniteLinkage [DecidableEq V] (G : SimpleGraph V) (A B : Set V) where
  /-- This finite set records the sources already linked to targets. -/
  domain : Set A
  finite : domain.Finite
  /-- Each linked source has a chosen path support. -/
  path : ∀ a : domain, pathOptions G A B a.1
  disjoint : Pairwise fun a c => Disjoint (path a).1 (path c).1
  /-- This type indexes the vertices of the remaining web. -/
  vertices : Type z
  /-- The residual graph carries all sources still to be linked. -/
  graph : SimpleGraph vertices
  /-- The embedding places the residual graph away from the selected paths. -/
  embedding : graph ↪g G
  free : IsFree graph (embedding ⁻¹' A) (embedding ⁻¹' B)
  survives : ∀ a : A, a ∉ domain → a.1 ∈ Set.range embedding
  away : ∀ a : domain, ∀ u, embedding u ∉ (path a).1

/-- The second partial linkage retains every previously chosen path support. -/
def FiniteLinkage.PreservedBy [DecidableEq V] (r s : FiniteLinkage G A B) :=
  ∀ a : r.domain, ∃ h : a.1 ∈ s.domain, (r.path a).1 = (s.path ⟨a.1, h⟩).1

private lemma FiniteLinkage.exists_extension_add_source [DecidableEq V] (r : FiniteLinkage G A B)
    (a : A) (ha : a ∉ r.domain)
    (f :
      ∀ (U : Type z) (H : SimpleGraph U) (X Y : Set U),
        IsFree H X Y → ∀ x : X, HasRemovablePath H X Y x) :
    ∃ s : FiniteLinkage G A B, a ∈ s.domain ∧ r.PreservedBy s := by
  have ⟨u, o⟩ := r.survives a ha
  have ⟨v, y, w, q, only, k⟩ :=
    f _ r.graph _ _ r.free ⟨u, show r.embedding u ∈ A from o ▸ a.2⟩
  let R := {z | z ∉ SimpleGraph.Walk.support w}
  let p := (w.map r.embedding.toHom).copy o rfl
  have support :
    SimpleGraph.Walk.support p = (SimpleGraph.Walk.support w).map r.embedding :=
    (SimpleGraph.Walk.support_copy ..).trans (SimpleGraph.Walk.support_map ..)
  have mem {z} (m : z ∈ (SimpleGraph.Walk.support p).toFinset) :
    ∃ t ∈ SimpleGraph.Walk.support w, r.embedding t = z :=
    List.mem_map.mp (support ▸ List.mem_toFinset.1 m)
  let c : pathOptions G A B a :=
    ⟨_, _, y, p,
      Walk.IsPath.mk'
        (by
          rw [support]
          exact q.support_nodup.map r.embedding.injective),
      rfl, fun z m hA => by
      obtain ⟨t, n, rfl⟩ := mem m
      exact (congrArg r.embedding (only t n hA)).trans o⟩
  let D := insert a r.domain
  let b (j : D) : pathOptions G A B j.1 :=
    ⟨if h : _ then c.1 else (r.path ⟨j.1, j.2.resolve_left h⟩).1, by grind (splits := 3)⟩
  have d (j) : Disjoint c.1 (r.path j).1 := by
    apply Finset.disjoint_left.2
    rintro z m l
    obtain ⟨t, _, rfl⟩ := mem m
    exact r.away j t l
  refine
    ⟨⟨D, r.finite.insert a, b, ?_, R, _,
        r.embedding.comp (SimpleGraph.Embedding.induce (G := r.graph) R), k, ?_, ?_⟩,
      Set.mem_insert _ _, ?_⟩
  · intro i j ne
    by_cases hi : i.1 = a <;> by_cases l : j.1 = a
    · grind
    · grind
    · grind
    · simpa [b, hi, l] using
        r.disjoint (fun e => ne (Subtype.ext (congrArg (fun z : r.domain => z.1) e)))
  · intro j l
    have ⟨t, n⟩ := r.survives j (fun h => l (Or.inr h))
    refine ⟨⟨t, fun h => l (Or.inl (Subtype.ext ?_))⟩, n⟩
    grind (splits := 3)
  · intro j t
    change r.embedding t.1 ∉ (b j).1
    by_cases l : j.1 = a
    · intro h
      have ⟨z, m, C⟩ := mem (by simpa [b, l] using h : r.embedding t.1 ∈ c.1)
      exact t.2 ((show z = t.1 from r.embedding.injective C) ▸ m)
    · simpa [b, l] using r.away ⟨j.1, j.2.resolve_left l⟩ t.1
  · intro j
    grind (splits := 3)

private lemma FiniteLinkage.exists_extension_covering_finite_set [DecidableEq V]
    (r : FiniteLinkage G A B) {T : Set A} (f : T.Finite)
    (c :
      ∀ (U : Type z) (H : SimpleGraph U) (X Y : Set U),
        IsFree H X Y → ∀ x : X, HasRemovablePath H X Y x) :
    ∃ s : FiniteLinkage G A B, T ⊆ s.domain ∧ r.PreservedBy s := by
  induction T, f using Set.Finite.induction_on with
  | empty => exact ⟨r, Set.empty_subset _, fun j => ⟨j.2, rfl⟩⟩
  | @insert a T _ _ ih =>
    have ⟨s, e, b⟩ := ih
    by_cases ha : a ∈ s.domain
    · exact ⟨s, Set.insert_subset ha e, b⟩
    have ⟨t, d, next⟩ := s.exists_extension_add_source a ha c
    refine ⟨t, Set.insert_subset d (fun j hj => (next ⟨j, e hj⟩).choose), ?_⟩
    intro j
    have ⟨g, i⟩ := b j
    have ⟨h, eq⟩ := next ⟨j.1, g⟩
    exact ⟨h, i.trans eq⟩

open scoped Classical in
lemma linkable_of_countable_batch (W : IsFree G A B) (S : Set A)
    (Z : S.Countable) (I : HasLinkage G (A \ (val '' S)) B)
    (F :
      ∀ (U : Type z) (H : SimpleGraph U) (X Y : Set U),
        IsFree H X Y → ∀ x : X, HasRemovablePath H X Y x) :
    HasLinkage G A B := by
  have := Z.to_subtype
  have ⟨l, L⟩ := exists_injective_nat S
  have ⟨b, p, hb, R⟩ := I
  let X := A \ (val '' S)
  let q (n : ℕ) := {a : A | ∃ j : S, l j = n ∧ j.1 = a}
  have K (n) : (q n).Subsingleton := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact congrArg val (L (hx.trans hy.symm))
  let f (r : FiniteLinkage G A B) := ⋃ a : r.domain, ((r.path a).1 : Set V)
  have Q (r : FiniteLinkage G A B) : (f r).Finite := by
    have := r.finite.to_subtype
    exact finite_iUnion (fun a => (r.path a).1.finite_toSet)
  have t (n r) :
    (q n ∪
        ⋃ v : f r,
          ({a : A | ∃ h : a.1 ∈ X, v.1 ∈ SimpleGraph.Walk.support (p ⟨a.1, h⟩)})).Finite := by
    have := (Q r).to_subtype
    exact
      (K n).finite.union
        (finite_iUnion fun v => (subsingleton_sources_through_vertex A R v.1).finite)
  choose next takes keeps using fun n (r : FiniteLinkage G A B) =>
    r.exists_extension_covering_finite_set (t n r) F
  let c : ℕ → FiniteLinkage G A B :=
    Nat.rec
      (⟨∅, Set.finite_empty, fun a => a.2.elim, fun {a} => a.2.elim, V, G, Embedding.refl,
        W, fun a _ => ⟨a.1, rfl⟩, fun a => a.2.elim⟩)
      next
  let D (n : ℕ) := (c n).domain
  have J : Monotone D :=
    monotone_nat_of_le_succ (fun n a ha => (keeps n (c n) ⟨a, ha⟩).choose)
  have k {n m} (h : n ≤ m) (a) : ((c n).path a).1 = ((c m).path ⟨a.1, J h a.2⟩).1 := by
    induction m, h using Nat.le_induction with
    | base => rfl
    | succ m h ih => exact ih.trans (keeps m _ ⟨a.1, J h a.2⟩).choose_spec
  let C := ⋃ n, D n
  choose d ins using fun a : C => Set.mem_iUnion.1 a.2
  let s (a : C) := (c (d a)).path ⟨a.1, ins a⟩
  refine linkable_of_disjoint_extension (fun a => (s a).1) ?_ ?_ ?_ b p hb R ?_
  · intro a
    have ⟨z, T, w, _, N, _⟩ := (s a).2
    exact ⟨z, T, w, N⟩
  · intro i j ne
    let n := max (d i) (d j)
    exact
      Disjoint.mono (k (le_max_left ..) ⟨i.1, ins i⟩).le
        (k (le_max_right ..) ⟨j.1, ins j⟩).le
        ((c n).disjoint (fun e => ne (Subtype.ext (congrArg (fun z : D n => z.1) e))))
  · intro a ha
    refine ⟨a.2, ?_⟩
    rintro ⟨j, P, N⟩
    let x : S := ⟨j, P⟩
    exact ha (Set.mem_iUnion.2 ⟨l x + 1, takes _ _ (Or.inl ⟨x, rfl, Subtype.ext N⟩)⟩)
  · rintro a x ⟨v, hv, hp'⟩ j N
    let n := d a
    exact
      Set.mem_iUnion.2
        ⟨n + 1,
          takes n _
            (Or.inr
              (Set.mem_iUnion.2
                ⟨⟨v, Set.mem_iUnion.2 ⟨_, hv⟩⟩,
                  (⟨_, by
                    have M : (⟨j.1, N ▸ x.2⟩ : X) = x := Subtype.ext N
                    rw [M]
                    exact hp'⟩)⟩))⟩

/-- In unhindered webs a linkage missing a batch of the given size can be repaired. -/
@[expose] def BatchRepair (κ : Cardinal.{z}) : Prop :=
  ∀ (V) (G) (A B : Set V),
    IsFree G A B →
      ∀ S : Set A,
        max Cardinal.aleph0 (#S) = κ → HasLinkage G (A \ (val '' S)) B → HasLinkage G A B
end CardinalInduction
end Web
end PaperLib.Menger
end

end

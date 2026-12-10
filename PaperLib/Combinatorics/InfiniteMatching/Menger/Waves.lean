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

public import PaperLib.Combinatorics.InfiniteMatching.Menger.FiniteSeparators
import Mathlib.Tactic.Choose

/-!
# Wave extensions and their roofs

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
open Compactness

open scoped Classical in
private lemma IsFree.linkable_reverse_of_packing_missing_one (hu : IsFree G A B) {v : V}
    (a : (B \ { v } : Set V) → V) (p : ∀ i, SimpleGraph.Walk G (a i) i.1)
    (ha : ∀ i, a i ∈ A) (hp : ∀ i, (p i).IsPath) (hd : (DisjointWalks p)) {x : V}
    (hx : x ∈ A) (P : ∀ i, x ∉ SimpleGraph.Walk.support (p i)) : HasLinkage G B A := by
  let Y := (B \ { v } : Set V)
  let s (i : Y) := (SimpleGraph.Walk.support (p i)).toFinset
  have E {i j : Y} (h : i ≠ j) : Disjoint (s i) (s j) :=
    Finset.disjoint_left.2 fun _ h₁ h₂ =>
      Set.disjoint_left.mp (hd h) (List.mem_toFinset.1 h₁) (List.mem_toFinset.1 h₂)
  have L (i : Y) : i.1 ∈ s i := List.mem_toFinset.2 (p i).end_mem_support
  have R : Function.Injective s := by
    intro i j h
    by_contra M
    exact Finset.disjoint_left.1 (E M) (L i) (h ▸ L i)
  have ⟨D, F, hD, hF, S, m, r⟩ :=
    hu.exists_augmentation_of_missed_source (Set.range s)
      (by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ha i, i.1, i.2.1, p i, hp i, rfl⟩)
      (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
        exact E (fun e => h (congrArg s e)))
      hx
      (by
        rintro _ ⟨i, rfl⟩
        exact fun h => P i (List.mem_toFinset.1 h))
  choose g hold using fun d : D => hD d.2
  have J (j : F) := hF j.2
  choose w hw z hz q _ hq using J
  have b (j : F) := hq j ▸ List.mem_toFinset.2 (q j).end_mem_support
  let K := insert v (D.attach.image fun d => (g d).1)
  have Q (j : F) : z j ∈ K := by
    by_cases he : z j = v
    · exact he ▸ Finset.mem_insert_self _ _
    let i : Y := ⟨z j, hz j, he⟩
    let d : D :=
      ⟨s i,
        (by
          by_contra h
          exact Finset.disjoint_left.1 (m _ ⟨i, rfl⟩ h _ j.2) (L i) (b j))⟩
    exact
      Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨d, Finset.mem_attach _ _, congrArg val (R (hold d))⟩)
  have O : ∀ y ∈ K, ∃ k, ∃ Z : k ∈ F, y = z ⟨k, Z⟩ := by
    apply Finset.surj_on_of_inj_on_of_card_le _ (fun _ Z => Q _)
    · intro i j hi W he
      by_contra M
      exact Finset.disjoint_left.1 (S hi W M) (b _) (he ▸ b ⟨j, W⟩)
    · grind
  let I := { i : Y // s i ∉ D } ⊕ ↥F
  let H : I → V := Sum.elim (fun i => a i.1) w
  let N : I → V := Sum.elim (fun i => i.1.1) z
  let path : ∀ i, SimpleGraph.Walk G (H i) (N i)
    | .inl i => p i.1
    | .inr j => q j
  have o (i : I) : H i ∈ A := by
    cases i with
    | inl i => exact ha i.1
    | inr j => exact hw j
  have C (y : B) : ∃ i, N i = y.1 := by
    by_cases hy : y.1 ∈ K
    · have ⟨k, Z, he⟩ := O y.1 hy
      exact ⟨.inr ⟨k, Z⟩, he.symm⟩
    let i : Y := ⟨y.1, y.2, fun h => hy (h ▸ Finset.mem_insert_self _ _)⟩
    refine ⟨.inl ⟨i, ?_⟩, rfl⟩
    intro h
    let d : D := ⟨s i, h⟩
    exact
      hy
        (Finset.mem_insert_of_mem
          (Finset.mem_image.2 ⟨d, Finset.mem_attach _ _, congrArg val (R (hold d))⟩))
  have c :
    Pairwise fun i j =>
      Disjoint {u | u ∈ SimpleGraph.Walk.support (path i)}
        {u | u ∈ SimpleGraph.Walk.support (path j)} := by
    have l (j : F) {u} (h : u ∈ SimpleGraph.Walk.support (q j)) :=
      hq j ▸ List.mem_toFinset.2 h
    have n (i : { i : Y // s i ∉ D }) (j : F) {u} (h : u ∈ SimpleGraph.Walk.support (p i.1))
      (k : u ∈ SimpleGraph.Walk.support (q j)) :=
      Finset.disjoint_left.1 (m _ ⟨i.1, rfl⟩ i.2 _ j.2) (List.mem_toFinset.2 h) (l j k)
    intro i j h
    apply Set.disjoint_left.mpr
    intro u hi W
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        exact Set.disjoint_left.mp (hd (fun e => h (congrArg Sum.inl (Subtype.ext e)))) hi W
      | inr j => exact n i j hi W
    | inr i =>
      cases j with
      | inl j => exact n j i W hi
      | inr j =>
        exact
          Finset.disjoint_left.1 (S i.2 j.2 (fun e => h (congrArg Sum.inr (Subtype.ext e))))
            (l i hi) (l j W)
  choose idx eqn using C
  have t : Function.Injective idx := fun i j h =>
    Subtype.ext ((eqn i).symm.trans ((congrArg N h).trans (eqn j)))
  let X (y : B) := (path (idx y)).reverse.copy (eqn y) rfl
  refine ⟨_, X, fun y => o _, ?_⟩
  intro i j hij
  apply Set.disjoint_left.mpr
  intro u hi W
  exact Set.disjoint_left.mp (c (t.ne hij)) (by simpa [X] using hi) (by simpa [X] using W)
open Set

lemma exists_first_hit_with_darts {S : Set V} {a b : V} (p : SimpleGraph.Walk G a b)
    (hb : b ∈ S) :
    ∃ c ∈ S,
      ∃ q : SimpleGraph.Walk G a c,
        SimpleGraph.Walk.support q ⊆ SimpleGraph.Walk.support p ∧
          q.darts ⊆ p.darts ∧ ∀ z ∈ SimpleGraph.Walk.support q, z ∈ S → z = c := by
  induction p with
  | nil => exact ⟨_, hb, .nil, List.Subset.refl _, List.Subset.refl _, by simp⟩
  | @cons u v b h w ih =>
    by_cases f : u ∈ S
    · exact ⟨u, f, .nil, by simp, by simp, by simp⟩
    have ⟨c, k, q, i, d, j⟩ := ih hb
    exact
      ⟨c, k, q.cons h, List.cons_subset_cons _ i, List.cons_subset_cons _ d, by
        first
        | omega
        | grind (splits := 2)⟩

lemma exists_first_hit {S : Set V} {a b : V} (p : SimpleGraph.Walk G a b) (hb : b ∈ S) :
    ∃ c ∈ S,
      ∃ q : SimpleGraph.Walk G a c,
        SimpleGraph.Walk.support q ⊆ SimpleGraph.Walk.support p ∧
          ∀ z ∈ SimpleGraph.Walk.support q, z ∈ S → z = c := by
  have ⟨c, e, q, d, _, only⟩ := exists_first_hit_with_darts p hb
  exact ⟨c, e, q, d, only⟩

open scoped Classical in
private lemma IsFree.restrict_to_separator {K : Set V} (M : IsFree G A B)
    (X :
      ∀ a ∈ A,
        ∀ b ∈ B,
          ∀ w : SimpleGraph.Walk G a b,
            w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ K) :
    let R := (B \ K)ᶜ
    IsFree (G.induce R) (Set.preimage val A) (Set.preimage val K) := by
  let R := (B \ K)ᶜ
  let e : G.induce R ↪g G := SimpleGraph.Embedding.induce _
  change IsFree (G.induce R) (Set.preimage val A) (Set.preimage val K)
  intro T s q O Q H W C x L
  let a (i : T) := (s i).1
  let t (i : T) := i.1.1
  let p (i : T) : SimpleGraph.Walk G (a i) (t i) := (q i).map e.toHom
  have d (i) : SimpleGraph.Walk.support (p i) = (SimpleGraph.Walk.support (q i)).map val :=
    SimpleGraph.Walk.support_map ..
  apply Exists.imp (fun i h => Subtype.ext h)
  apply M.exists_start_eq_of_wave a t p O (fun i => (Q i).map e.injective) _ _ _ x.1 L
  · intro i
    rw [d, ← List.map_tail, ← List.map_dropLast]
    constructor
    · intro y h
      obtain ⟨z, n, rfl⟩ := List.mem_map.mp h
      exact (H i).1 z n
    · intro y h
      obtain ⟨z, n, rfl⟩ := List.mem_map.mp h
      exact fun E => z.2 ⟨E, (H i).2 z n⟩
  · intro i j D
    apply Set.disjoint_left.mpr
    intro z hi U
    obtain ⟨y, J, rfl⟩ := List.mem_map.mp (d i ▸ hi)
    have ⟨v, o, h⟩ := List.mem_map.mp (d j ▸ U)
    exact Set.disjoint_left.mp (W D) J (Subtype.ext h ▸ o)
  · intro u I b E w _
    have ⟨v, o, r, P, only⟩ := exists_first_hit (S := K ∪ B) w (.inr E)
    have F : v ∈ K := by
      rcases o with o | o
      · exact o
      have ⟨z, n, l⟩ := X u I v o _ r.toPath.2
      exact only z (r.support_toPath_subset_support n) (.inl l) ▸ l
    have f (z) (n : z ∈ SimpleGraph.Walk.support r) : z ∈ R := by grind (splits := 4)
    let c := r.induce R f
    have ⟨z, n, N⟩ := C _ I _ F _ c.toPath.2
    exact
      ⟨z.1,
        P
          ((congrArg (fun k : SimpleGraph.Walk G u v => SimpleGraph.Walk.support k)
                  (r.map_induce f).symm).trans
              (SimpleGraph.Walk.support_map ..) ▸
            List.mem_map.mpr ⟨z, c.support_toPath_subset_support n, rfl⟩),
        ⟨z, N⟩, rfl⟩

/-- Disjoint paths from sources end exactly on the given separator. -/
@[expose] def IsWave (G : SimpleGraph V) (A B K : Set V) : Prop :=
  ∃ (s : K → V) (q : ∀ k, SimpleGraph.Walk G (s k) k.1),
    (∀ k, s k ∈ A) ∧
      (∀ k, (q k).IsPath) ∧
        (∀ k,
            (∀ z ∈ (SimpleGraph.Walk.support (q k)).tail, z ∉ A) ∧
              ∀ z ∈ (SimpleGraph.Walk.support (q k)).dropLast, z ∉ B) ∧
          (DisjointWalks q) ∧
            ∀ a ∈ A,
              ∀ b ∈ B,
                ∀ w : SimpleGraph.Walk G a b,
                  w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ K

open scoped Classical in
private lemma isWaveEnd_of_restricted_linkage {K : Set V}
    (o :
      ∀ a ∈ A,
        ∀ b ∈ B,
          ∀ w : SimpleGraph.Walk G a b, w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ K)
    (m :
      let R := (B \ K)ᶜ;
      HasLinkage (G.induce R) (Set.preimage val K) (Set.preimage val A)) :
    IsWave G A B K := by
  let R := (B \ K)ᶜ
  let e (k : K) : (val ⁻¹' K : Set R) := ⟨⟨k.1, fun h => h.2 k.2⟩, k.2⟩
  have ⟨b, p, hb, M⟩ := m
  have r : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun z => z.1.1) h)
  let w (k : K) := ((p (e k)).reverse.map (SimpleGraph.Embedding.induce _).toHom).toPath
  have n (k : K) {z} (u : z ∈ SimpleGraph.Walk.support (w k).1) :
    ∃ y ∈ SimpleGraph.Walk.support (p (e k)), y.1 = z := by
    have D :=
      ((p (e k)).reverse.map
            (SimpleGraph.Embedding.induce _).toHom).support_toPath_subset_support
        u
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_reverse] at D
    obtain ⟨y, C, rfl⟩ := List.mem_map.mp D
    exact ⟨y, List.mem_reverse.1 C, rfl⟩
  have l (k : K) :
    ∃ x ∈ A,
      ∃ q : SimpleGraph.Walk G x k.1,
        q.IsPath ∧
          SimpleGraph.Walk.support q ⊆ SimpleGraph.Walk.support (w k).1 ∧
            ∀ z ∈ (SimpleGraph.Walk.support q).tail, z ∉ A :=
    exists_path_avoiding_other_sources _ (hb _) (w k).2
  choose x hx q hq hs ht using l
  have c (k : K) {z} (u : z ∈ SimpleGraph.Walk.support (q k)) := n k (hs k u)
  have d : DisjointWalks q := by
    intro i j E
    apply Set.disjoint_left.mpr
    intro z hi L
    obtain ⟨y, C, rfl⟩ := c i hi
    have ⟨v, I, F⟩ := c j L
    exact Set.disjoint_left.mp (M (r.ne E)) C (Subtype.ext F ▸ I)
  refine ⟨x, q, hx, hq, fun k => ⟨ht k, ?_⟩, d, o⟩
  intro z u N
  have D := List.dropLast_subset _ u
  have ⟨y, _, C⟩ := c k D
  have H : z ∈ K := by
    by_contra J
    exact y.2 (C ▸ ⟨N, J⟩)
  have F : k = ⟨z, H⟩ := by
    by_contra s
    exact Set.disjoint_left.mp (d s) D (q ⟨z, H⟩).end_mem_support
  have t : ((SimpleGraph.Walk.support (q k)).dropLast ++ [k.1]).Nodup := by
    simpa using (hq k).support_nodup
  exact List.disjoint_of_nodup_append t u (List.mem_singleton.2 (congrArg val F).symm)

open scoped Classical in
lemma IsFree.exists_waveEnd_of_not_removable (hu : IsFree G A B) (v : V)
    (m : ¬IsFreeAfterDeleting G A B { v }) : ∃ K, v ∈ K ∧ IsWave G A B K := by
  let U := ({ v } : Set V)ᶜ
  change ¬IsFree (G.induce U) (Set.preimage val A) (Set.preimage val B) at m
  unfold IsFree at m
  push Not at m
  have ⟨T, l, q, ha, hp, g, hd, D, x, P, t⟩ := m
  let e (i : T) := i.1.1
  let K := insert v (Set.range e)
  let R := (B \ K)ᶜ
  let Y := (val ⁻¹' K : Set R)
  have C (z : V) (L : z ∈ K) : z ∈ R := fun h => h.2 L
  let X : R := ⟨v, C v (Set.mem_insert _ _)⟩
  have u :
    ∀ a ∈ A,
      ∀ y ∈ B,
        ∀ w : SimpleGraph.Walk G a y, w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ K := by
    intro a hA y W w _
    by_cases h : v ∈ SimpleGraph.Walk.support w
    · exact ⟨v, h, Set.mem_insert _ _⟩
    have ins (z) (L : z ∈ SimpleGraph.Walk.support w) : z ∈ U := fun M =>
      h ((show z = v from M) ▸ L)
    let r := w.induce U ins
    have ⟨z, L, ht⟩ := D _ hA _ W _ r.toPath.2
    have hs : SimpleGraph.Walk.support w = (SimpleGraph.Walk.support r).map val :=
      (congrArg (fun k : SimpleGraph.Walk G a y => SimpleGraph.Walk.support k)
            (w.map_induce ins).symm).trans
        (SimpleGraph.Walk.support_map ..)
    exact
      ⟨z.1, hs ▸ List.mem_map.mpr ⟨z, r.support_toPath_subset_support L, rfl⟩,
        Or.inr ⟨⟨z, ht⟩, rfl⟩⟩
  have o : A ⊆ R := by
    intro z L Z
    have ⟨w, N, hk⟩ := u z L z Z.1 .nil Walk.IsPath.nil
    exact Z.2 (List.mem_singleton.1 N ▸ hk)
  let b (i : T) := (q i).map (SimpleGraph.Embedding.induce (G := G) U).toHom
  have n (i) : SimpleGraph.Walk.support (b i) = (SimpleGraph.Walk.support (q i)).map val :=
    SimpleGraph.Walk.support_map ..
  have ins (i : T) (z) (L : z ∈ SimpleGraph.Walk.support (b i)) : z ∈ R := by
    obtain ⟨w, N, rfl⟩ := List.mem_map.mp (n i ▸ L)
    rw [← (q i).dropLast_support_concat, List.mem_append] at N
    rcases N with h | h
    · exact fun W => (g i).2 w h W.1
    · obtain rfl := List.mem_singleton.1 h
      exact C _ (Or.inr ⟨i, rfl⟩)
  let I := (Y \ { X })
  have E (j : I) : ∃ i : T, e i = j.1.1 := by
    rcases j.2.1 with h | h
    · exact (j.2.2 (Subtype.ext h)).elim
    · exact h
  choose c eqn using E
  have inj : Function.Injective c := fun i j h =>
    Subtype.ext (Subtype.ext ((eqn i).symm.trans ((congrArg e h).trans (eqn j))))
  let s (j : I) : R := ⟨(l (c j)).1, o (ha _)⟩
  let p (j : I) := ((b (c j)).induce R (ins _)).copy rfl (Subtype.ext (eqn j))
  have d (j : I) {z : R} (L : z ∈ SimpleGraph.Walk.support (p j)) :
    ∃ y ∈ SimpleGraph.Walk.support (q (c j)), y.1 = z.1 := by
    exact
      List.mem_map.mp
        (n _ ▸
          ((congrArg
                  (fun k : SimpleGraph.Walk G (l (c j)).1 (e (c j)) =>
                    SimpleGraph.Walk.support k)
                  ((b (c j)).map_induce (ins _)).symm).trans
              (SimpleGraph.Walk.support_map ..)) ▸
            List.mem_map.mpr ⟨z, SimpleGraph.Walk.support_copy .. ▸ L, rfl⟩)
  refine ⟨K, Set.mem_insert _ _, isWaveEnd_of_restricted_linkage u ?_⟩
  apply
    (hu.restrict_to_separator u).linkable_reverse_of_packing_missing_one (v := X) s p
      (fun j => ha _)
  · intro j
    have H : ((b (c j)).induce R (ins _)).IsPath :=
      (SimpleGraph.Walk.isPath_map_iff_of_injective (f :=
            (SimpleGraph.Embedding.induce (G := G) R).toHom)
            (SimpleGraph.Embedding.induce (G := G) R).injective).1
        (((b (c j)).map_induce (ins _)).symm ▸
          (hp (c j)).map (SimpleGraph.Embedding.induce (G := G) U).injective)
    exact (SimpleGraph.Walk.isPath_copy _ _ _).2 H
  · intro i j S
    apply Set.disjoint_left.mpr
    intro z hi Q
    obtain ⟨y, O, M⟩ := d i hi
    obtain ⟨w, N, J⟩ := d j Q
    exact Set.disjoint_left.mp (hd (inj.ne S)) O (Subtype.ext (J.trans M.symm) ▸ N)
  · exact show (⟨x.1, o P⟩ : R).1 ∈ A from P
  · intro j Q
    obtain ⟨y, O, M⟩ := d j Q
    have hyx : y = x := Subtype.ext M
    subst y
    rw [← (q (c j)).cons_tail_support, List.mem_cons] at O
    exact O.elim (fun h => t _ h.symm) (fun h => (g _).1 _ h P)

lemma IsFree.preimage_iso {W : Type z} {H : SimpleGraph W} {A B : Set W} (I : IsFree H A B)
    (e : G ≃g H) : IsFree G (e ⁻¹' A) (e ⁻¹' B) := by
  intro T s q K L t N n x D
  let a (i : T) := e (s i)
  let b (i : T) := e i.1
  let p (i : T) : SimpleGraph.Walk H (a i) (b i) := (q i).map e.toHom
  have c (i) : SimpleGraph.Walk.support (p i) = (SimpleGraph.Walk.support (q i)).map e :=
    SimpleGraph.Walk.support_map ..
  apply Exists.imp (fun i h => e.injective h)
  apply I.exists_start_eq_of_wave a b p K (fun i => (L i).map e.injective) _ _ _ _ D
  · intro i
    rw [c, ← List.map_tail, ← List.map_dropLast]
    constructor
    · grind
    · grind
  · intro i j o
    apply Set.disjoint_left.mpr
    intro y hi M
    obtain ⟨z, l, rfl⟩ := List.mem_map.mp (c i ▸ hi)
    have ⟨v, F, r⟩ := List.mem_map.mp (c j ▸ M)
    exact Set.disjoint_left.mp (N o) l (e.injective r ▸ F)
  · intro u P v O w E
    let z := w.map e.symm.toHom
    have d : SimpleGraph.Walk.support z = (SimpleGraph.Walk.support w).map e.symm :=
      SimpleGraph.Walk.support_map ..
    have ⟨y, m, J⟩ := n _ (by simpa using P) _ (by simpa using O) z (E.map e.symm.injective)
    have ⟨C, f, r⟩ := List.mem_map.mp (d ▸ m)
    have k : e y = C := by
      rw [← r]
      exact e.apply_symm_apply _
    exact ⟨e y, k ▸ f, ⟨y, J⟩, rfl⟩

lemma unhinderedAfter_singleton_iff_insert {D : Set V} {x : V} (c : x ∉ D) :
    IsFreeAfterDeleting (G.induce Dᶜ) (Set.preimage val A) (Set.preimage val B) {⟨x, c⟩} ↔
      IsFreeAfterDeleting G A B (insert x D) := by
  let a : G.induce ((insert x D)ᶜ) ≃g (G.induce Dᶜ).induce (({⟨x, c⟩} : Set ↥(Dᶜ))ᶜ) :=
    ⟨({ toFun := fun v =>
          ⟨⟨v.1, fun hv => v.2 (Or.inr hv)⟩, fun he => v.2 (Or.inl (congrArg val (he)))⟩
        invFun := fun v =>
          ⟨v.1.1, fun h => h.elim (fun e => v.2 (Subtype.ext e)) (fun hv => v.1.2 hv)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }), Iff.rfl⟩
  exact ⟨fun h => IsFree.preimage_iso h a, fun h => IsFree.preimage_iso h a.symm⟩

open scoped Classical in
lemma IsFree.removablePath_or_maximal_safeRegion (m : IsFree G A B) (a : A) :
    HasRemovablePath G A B a ∨
      ∃ T,
        Maximal (IsSafeRegion G A B a) T ∧
          Disjoint T B ∧
            ∀ u ∈ T,
              ∀ x ∉ T,
                x ∉ A →
                  G.Adj u x →
                    ∃ F ⊆ T,
                      F.Finite ∧
                        a.1 ∈ F ∧
                          ∃ (f : x ∉ F) (K : Set ↥(Fᶜ)),
                            ⟨x, f⟩ ∈ K ∧
                              IsWave (G.induce Fᶜ) (Set.preimage val A) (Set.preimage val B)
                                K := by
  have ⟨T, g⟩ := m.exists_maximal_safeRegion a
  by_cases h : (T ∩ B).Nonempty
  · exact
      Or.inl
        ((by
          have ⟨b, e, h⟩ := h
          have ⟨p, f⟩ := g.left.reachable b e
          let q := p.toPath
          have c : ∀ z ∈ SimpleGraph.Walk.support q.1, z ∈ T := fun z hz =>
            f z (p.support_toPath_subset_support hz)
          exact
            ⟨b, h, q.1, q.2, fun z hz => g.left.only z (c z hz),
              g.left.free {z | z ∈ SimpleGraph.Walk.support q.1} (fun {_} hz => c _ hz)
                q.1.start_mem_support (SimpleGraph.Walk.support q.1).finite_toSet⟩))
  refine Or.inr ⟨T, g, Set.disjoint_left.mpr (fun _ ht hb => h ⟨_, ht, hb⟩), ?_⟩
  intro u k x e i j
  have ⟨F, l, b, ha, d⟩ := IsSafeRegion.exists_finite_obstruction_of_adj g k j e i
  have f : x ∉ F := fun h => e (l h)
  exact
    ⟨F, l, b, ha, f,
      IsFree.exists_waveEnd_of_not_removable (g.1.free F l ha b) _
        (fun h => d ((unhinderedAfter_singleton_iff_insert f).1 h))⟩

open scoped Classical in
private lemma IsFree.exists_exit_avoiding_wave {T F : Set V} (Y : IsFree G A B) (hB : Disjoint T B)
    (hF : F ⊆ T) {a : V} (ha : a ∈ A) (E : a ∈ F) {K : Set ↥(Fᶜ)}
    (n : IsWave (G.induce Fᶜ) (Set.preimage val A) (Set.preimage val B) K) :
    ∃ u ∈ T,
      ∃ x ∉ T,
        x ∉ A ∧
          G.Adj u x ∧
            ∃ b ∈ B,
              ∃ w : SimpleGraph.Walk G x b,
                ∀ z ∈ SimpleGraph.Walk.support w, z ∉ T ∧ z ∉ val '' K := by
  let R := Fᶜ
  let l : G.induce R ↪g G := SimpleGraph.Embedding.induce _
  have ⟨s, q, hs, hp, U, hd, C⟩ := n
  let m (i : K) := (s i).1
  let e (i : K) := i.1.1
  let p (i : K) : SimpleGraph.Walk G (m i) (e i) := (q i).map l.toHom
  have d (i) : SimpleGraph.Walk.support (p i) = (SimpleGraph.Walk.support (q i)).map val :=
    SimpleGraph.Walk.support_map ..
  have c :
    ∀ x ∈ A,
      ∀ b ∈ B,
        ∀ w : SimpleGraph.Walk G x b,
          (∀ z ∈ SimpleGraph.Walk.support w, z ∉ T) →
            ∃ z ∈ SimpleGraph.Walk.support w, z ∈ Set.range e := by
    intro x L b hb w W
    have o (z) (I : z ∈ SimpleGraph.Walk.support w) : z ∈ R := fun h => W z I (hF h)
    let r := w.induce R o
    have ⟨z, I, Z⟩ := C _ L _ hb _ r.toPath.2
    exact
      ⟨z.1,
        (congrArg (fun k : SimpleGraph.Walk G x b => SimpleGraph.Walk.support k)
                (w.map_induce o).symm).trans
            (SimpleGraph.Walk.support_map ..) ▸
          List.mem_map.mpr ⟨z, r.support_toPath_subset_support I, rfl⟩,
        ⟨z, Z⟩, rfl⟩
  by_contra hn
  have H :=
    separates_of_exit_separation (G := G) hB (T := Set.range e) (A := A)
      (by
        intro u P x N O b hb w M
        by_cases t : x ∈ A
        · exact c x t b hb w M
        by_contra! f
        apply hn
        refine ⟨u, P, x, N, t, O, b, hb, w, fun z I => ⟨M z I, ?_⟩⟩
        rintro ⟨y, J, rfl⟩
        exact f y.1 I ⟨⟨y, J⟩, rfl⟩)
      (fun x L => c x L.1)
  have ⟨i, hi⟩ :=
    (Y.exists_start_eq_of_wave m e p hs (fun i => (hp i).map l.injective)
        (by
          intro i
          rw [d, ← List.map_tail, ← List.map_dropLast]
          constructor
          · grind
          · intro z I
            obtain ⟨y, J, rfl⟩ := List.mem_map.mp I
            exact (U i).2 y J)
        (by
          intro i j Q
          apply Set.disjoint_left.mpr
          intro z hi hj
          obtain ⟨y, J, rfl⟩ := List.mem_map.mp (d i ▸ hi)
          have ⟨v, X, S⟩ := List.mem_map.mp (d j ▸ hj)
          exact Set.disjoint_left.mp (hd Q) J (Subtype.ext S ▸ X))
        (fun x L b hb w _ => H x L b hb w))
      a ha
  exact (s i).2 (show m i ∈ F from hi ▸ E)

lemma exists_exit_of_walk {T : Set V} {a b : V} (w : SimpleGraph.Walk G a b) (ha : a ∈ T)
    (hb : b ∉ T) : ∃ u ∈ T, ∃ x ∉ T, G.Adj u x ∧ x ∈ SimpleGraph.Walk.support w := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons u v b h w ih =>
    by_cases c : v ∈ T
    · grind
    · exact ⟨u, ha, v, c, h, List.mem_cons_of_mem _ w.start_mem_support⟩
open Set

private lemma IsFree.exists_mem_support_of_reverse_linkage (H : IsFree G A B) (a : B → V)
    (p : ∀ i : B, SimpleGraph.Walk G i.1 (a i)) (ha : ∀ i, a i ∈ A) (I : (DisjointWalks p))
    (x : A) : ∃ i, x.1 ∈ SimpleGraph.Walk.support (p i) := by
  have ⟨i, m⟩ :=
    H.exists_mem_support_of_separating_walks (fun i => (p i).reverse) ha
      (fun {i j} ne =>
        Set.disjoint_left.mpr fun _ h k =>
          Set.disjoint_left.mp (I ne) (by simpa using h) (by simpa using k))
      (fun _ _ b hb q _ => ⟨b, q.end_mem_support, ⟨b, hb⟩, rfl⟩) x.2
  exact ⟨i, by simpa using m⟩

private lemma IsFree.not_misses_two_sources_of_packing_except_one (P : IsFree G A B) (v : V)
    (a : (B \ { v } : Set V) → V) (p : ∀ i, SimpleGraph.Walk G (a i) i.1)
    (ha : ∀ i, a i ∈ A) (W : ∀ i, (p i).IsPath) (Z : (DisjointWalks p)) {x y : V}
    (O : x ∈ A) (T : y ∈ A) (C : x ≠ y) (D : x ≠ v) (E : x ∉ B)
    (S : ∀ i, x ∉ SimpleGraph.Walk.support (p i))
    (Q : ∀ i, y ∉ SimpleGraph.Walk.support (p i)) : False := by
  let R := ({ x } : Set V)ᶜ
  let Y : Set R := Set.preimage val B
  let N : R := ⟨v, D.symm⟩
  let I := (Y \ { N } : Set R)
  let d (j : I) : (B \ { v } : Set V) := ⟨j.1.1, j.2.1, fun K => j.2.2 (Subtype.ext K)⟩
  have inj : Function.Injective d := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : (B \ { v } : Set V) => z.1) h))
  have n (j : I) (z) (M : z ∈ SimpleGraph.Walk.support (p (d j))) : z ∈ R := fun K =>
    S (d j) ((show z = x from K) ▸ M)
  let q (j : I) := (p (d j)).induce R (n j)
  have m (j : I) {z} (M : z ∈ SimpleGraph.Walk.support (q j)) :
    z.1 ∈ SimpleGraph.Walk.support (p (d j)) := by
    exact
      ((congrArg
              (fun w : SimpleGraph.Walk G (a (d j)) (d j).1 => SimpleGraph.Walk.support w)
              ((p (d j)).map_induce (n j)).symm).trans
          (SimpleGraph.Walk.support_map ..)) ▸
        List.mem_map.mpr ⟨z, M, rfl⟩
  have ⟨c, r, hc, U⟩ :=
    ((P.induce_compl_of_subset_sources { x }
          (Set.singleton_subset_iff.2 O)).linkable_reverse_of_packing_missing_one
      (v := N) (fun j => ⟨_, n j _ (p (d j)).start_mem_support⟩) q (fun j => ha _)
      (by
        intro j
        apply
          (SimpleGraph.Walk.isPath_map_iff_of_injective (f :=
              (SimpleGraph.Embedding.induce (G := G) R).toHom)
              (SimpleGraph.Embedding.induce (G := G) R).injective).1
        exact ((p (d j)).map_induce (n j)).symm ▸ W _)
      (by
        intro i j L
        exact
          Set.disjoint_left.mpr fun _ h₁ h₂ =>
            Set.disjoint_left.mp (Z (inj.ne L)) (m i h₁) (m j h₂))
      (x := ⟨y, C.symm⟩) T (fun j h => Q _ (m j h)))
  let w (b : B) :=
    (r ⟨⟨b.1, fun K => E ((show b.1 = x from K) ▸ b.2)⟩, b.2⟩).map
      (SimpleGraph.Embedding.induce _).toHom
  have l (b : B) {z} (M : z ∈ SimpleGraph.Walk.support (w b)) :=
    List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ M)
  have ⟨b, hb⟩ :=
    P.exists_mem_support_of_reverse_linkage _ w (fun b => hc _)
      (by
        intro i j L
        apply Set.disjoint_left.mpr
        intro z hi X
        obtain ⟨u, H, rfl⟩ := l i hi
        have ⟨v', F, K⟩ := l j X
        exact
          Set.disjoint_left.mp
            (U (fun e => L (Subtype.ext (congrArg (fun z : Y => z.1.1) e)))) H
            (Subtype.ext K ▸ F))
      ⟨x, O⟩
  have ⟨i, _, hi⟩ := l b hb
  exact i.2 hi
open Set

lemma isPath_induce_of_support {u v : V} {R : Set V} {p : SimpleGraph.Walk G u v}
    (a : p.IsPath) (h : ∀ z ∈ SimpleGraph.Walk.support p, z ∈ R) : (p.induce R h).IsPath :=
  (SimpleGraph.Walk.isPath_map_iff_of_injective (f :=
        (SimpleGraph.Embedding.induce (G := G) R).toHom)
        (SimpleGraph.Embedding.induce (G := G) R).injective).1
    ((p.map_induce h).symm ▸ a)

lemma val_mem_support_of_mem_induce {u v : V} {R : Set V} {p : SimpleGraph.Walk G u v}
    {h : ∀ z ∈ SimpleGraph.Walk.support p, z ∈ R} {z : R}
    (a : z ∈ SimpleGraph.Walk.support (p.induce R h)) : z.1 ∈ SimpleGraph.Walk.support p := by
  exact
    (congrArg (fun w : SimpleGraph.Walk G u v => SimpleGraph.Walk.support w)
            (p.map_induce h).symm).trans
        (SimpleGraph.Walk.support_map ..) ▸
      List.mem_map.mpr ⟨z, a, rfl⟩

open scoped Classical in
private lemma not_unhinderedAfter_singleton_of_hindered (E : ¬IsFree G A B) {v : V} (M : v ∉ A) :
    ¬IsFreeAfterDeleting G A B { v } := by
  intro t
  unfold IsFree at E
  push Not at E
  obtain ⟨T, s, q, hs, hp, hc, hd, r, x, S, n⟩ := E
  let U := ({ v } : Set V)ᶜ
  let K : Set U := Set.preimage val T
  let X : Set U := Set.preimage val A
  let Y : Set U := Set.preimage val B
  let H := G.induce U
  change IsFree H X Y at t
  let R := (Y \ K)ᶜ
  let Z : Set R := Set.preimage val K
  have F : IsFree (H.induce R) (Set.preimage val X) Z :=
    t.restrict_to_separator
      (by
        intro u hA b hB w hw
        let e : H ↪g G := SimpleGraph.Embedding.induce _
        obtain ⟨z, Q, ht⟩ := r u.1 hA b.1 hB (w.map e.toHom) (hw.map e.injective)
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ Q)
        exact ⟨y, hy, ht⟩)
  have L (a : V) (ha : a ∈ A) : ∃ z : R, z.1.1 = a := by
    refine ⟨⟨⟨a, fun h => M (h ▸ ha)⟩, ?_⟩, rfl⟩
    rintro ⟨hb, hn⟩
    have ⟨z, Q, ht⟩ := r a ha a hb .nil Walk.IsPath.nil
    exact hn (List.mem_singleton.1 Q ▸ ht)
  choose pt eqpt using L
  have m (i : T) : x ∉ SimpleGraph.Walk.support (q i) := by
    rw [← (q i).cons_tail_support, List.mem_cons]
    exact fun h => h.elim (fun e => n _ e.symm) (fun h => (hc i).1 _ h S)
  have J : x ∉ T := fun h => m _ (q ⟨x, h⟩).end_mem_support
  by_cases ne : Nonempty T
  · obtain ⟨i₀, avoid⟩ : ∃ i₀ : T, ∀ i ≠ i₀, v ∉ SimpleGraph.Walk.support (q i) := by
      by_cases h : ∃ i, v ∈ SimpleGraph.Walk.support (q i)
      · have ⟨i, hi⟩ := h
        exact ⟨i, fun j hj hv => Set.disjoint_left.mp (hd hj) hv hi⟩
      · exact ⟨ne.some, fun i _ hi => h ⟨i, hi⟩⟩
    let l := pt x S
    let f := pt (s i₀) (hs i₀)
    let c : R := if h : ∃ z : R, z.1.1 = i₀.val then h.choose else f
    have P : l ≠ f := fun he =>
      n i₀
        ((eqpt _ _).symm.trans ((congrArg (fun z : R => z.1.1) he).symm.trans (eqpt _ _)))
    have D : l ≠ c := by
      dsimp only [c]
      split_ifs with h
      · grind
      · exact P
    let I := (Z \ { c })
    let k (j : I) : T := ⟨_, j.2.1⟩
    have ii : Function.Injective k := fun _ _ he =>
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : T => z.1) he)))
    have o (j : I) : k j ≠ i₀ := by
      intro he
      have e : j.1.1.1 = i₀.val := congrArg val he
      have C : ∃ z : R, z.1.1 = i₀.val := ⟨j.1, e⟩
      apply j.2.2
      change j.1 = c
      rw [show c = C.choose from dite_eq_left C]
      exact Subtype.ext (Subtype.ext (e.trans C.choose_spec.symm))
    have ins (j : I) (z) (Q : z ∈ SimpleGraph.Walk.support (q _)) : z ∈ U := fun e =>
      avoid _ (o j) (e ▸ Q)
    let w (j : I) := (q (k j)).induce U (ins j)
    have d (j : I) (z) (Q : z ∈ SimpleGraph.Walk.support (w j)) : z ∈ R := by
      have h := val_mem_support_of_mem_induce Q
      rw [← (q (k j)).dropLast_support_concat, List.mem_append] at h
      rcases h with h | h
      · exact fun hn => (hc _).2 _ h hn.1
      · exact fun hn => hn.2 (show z.1 ∈ T from List.mem_singleton.1 h ▸ (k j).2)
    let p (j : I) := (w j).induce R (d j)
    have mem (j : I) {z} (h : z ∈ SimpleGraph.Walk.support (p j)) :=
      val_mem_support_of_mem_induce (val_mem_support_of_mem_induce h)
    apply
      F.not_misses_two_sources_of_packing_except_one c
        (fun j => ⟨_, d j _ (w _).start_mem_support⟩) p (fun j => hs _)
        (fun j => isPath_induce_of_support (isPath_induce_of_support (hp _) _) _)
        (by
          intro i j hij
          exact
            Set.disjoint_left.mpr fun _ h₁ h₂ =>
              Set.disjoint_left.mp (hd (ii.ne hij)) (mem i h₁) (mem j h₂))
        (x := l) (y := f) (show l.1.1 ∈ A from eqpt _ _ ▸ S)
        (show f.1.1 ∈ A from eqpt _ _ ▸ hs _) P D (show l.1.1 ∉ T from eqpt _ _ ▸ J)
    · exact fun j h => m _ (eqpt _ _ ▸ mem j h)
    · exact fun j h =>
        Set.disjoint_left.mp (hd (o j)) (eqpt _ (hs i₀) ▸ mem j h) (q i₀).start_mem_support
  · have hZ (i : Z) := ne ⟨⟨_, i.2⟩⟩
    let a (i : Z) : R := i.1
    let p (i : Z) : (H.induce R).Walk i.1 (a i) := .nil
    have ⟨i, _⟩ :=
      F.exists_mem_support_of_reverse_linkage a p (fun i => (hZ i).elim)
        (fun {i} => (hZ i).elim) ⟨_, show (pt x S).1.1 ∈ A from eqpt _ _ ▸ S⟩
    exact hZ i

lemma not_unhinderedAfter_union_finite {F : Set V} (a : ¬IsFreeAfterDeleting G A B F)
    (D : Set V) (d : D.Finite) (c : Disjoint D A) : ¬IsFreeAfterDeleting G A B (F ∪ D) := by
  induction D, d using Set.Finite.induction_on with
  | empty => simpa using a
  | @insert v D _ _ ih =>
    rw [union_insert]
    have h := ih (c.mono_left (subset_insert _ _))
    by_cases b : v ∈ F ∪ D
    · simpa [insert_eq_of_mem b] using h
    · exact fun hu =>
        not_unhinderedAfter_singleton_of_hindered h
          (fun ha => Set.disjoint_left.mp c (Set.mem_insert _ _) ha)
          ((unhinderedAfter_singleton_iff_insert b).2 hu)

/-- Every walk from a vertex in the roof to the target set meets the given set. -/
@[expose] def roofSet (G : SimpleGraph V) (B S : Set V) : Set V :=
  {u | ∀ b ∈ B, ∀ w : SimpleGraph.Walk G u b, ∃ z ∈ SimpleGraph.Walk.support w, z ∈ S}

/-- These vertices can reach a target without visiting another vertex of the set. -/
@[expose] def essential (G : SimpleGraph V) (B S : Set V) : Set V :=
  {u |
    u ∈ S ∧
      ∃ b ∈ B,
        ∃ w : SimpleGraph.Walk G u b, ∀ z ∈ SimpleGraph.Walk.support w, z ∈ S → z = u}

lemma subset_roof {S : Set V} : S ⊆ roofSet G B S := fun z hz _ _ w =>
  ⟨z, w.start_mem_support, hz⟩

open scoped Classical in
lemma roof_subset_roof_essential {S : Set V} :
    roofSet G B S ⊆ roofSet G B (essential G B S) := by
  intro u e b hb w
  have ⟨z, d, i⟩ := e b hb w
  let r := w.dropUntil z d
  have ⟨c, h, p, f, only⟩ := exists_first_hit r.reverse i
  exact
    ⟨c, w.support_dropUntil_subset_support d (by simpa [r] using f p.end_mem_support), h, b,
      hb, p.reverse, fun v hv => only v (by simpa using hv)⟩

open scoped Classical in
lemma mem_roof_of_mem_wave_path {T : Set V} {s : T → V}
    {q : ∀ i : T, SimpleGraph.Walk G (s i) i.1} (j : ∀ i, s i ∈ A) (k : ∀ i, (q i).IsPath)
    (m : (DisjointWalks q))
    (c :
      ∀ a ∈ A,
        ∀ b ∈ B,
          ∀ w : SimpleGraph.Walk G a b, w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ T)
    (i : T) {z} (d : z ∈ SimpleGraph.Walk.support (q i)) : z ∈ roofSet G B T := by
  intro b hb w
  by_cases f : i.1 = z
  · exact ⟨z, w.start_mem_support, f ▸ i.2⟩
  let p := (q i).takeUntil z d
  let r := p.append w
  have ⟨x, g, e⟩ := c _ (j i) b hb _ r.toPath.2
  have h := r.support_toPath_subset_support g
  rw [SimpleGraph.Walk.support_append .., List.mem_append] at h
  rcases h with h | h
  · exact
      (Walk.endpoint_notMem_support_takeUntil (k i) d f
          (Eq.subst (motive := fun y => y ∈ SimpleGraph.Walk.support p)
            (congrArg val
                (by
                  by_contra l
                  exact
                    Set.disjoint_left.mp (m l) ((q i).support_takeUntil_subset_support d h)
                      (q ⟨x, e⟩).end_mem_support)).symm
            h)).elim
  · exact ⟨x, List.mem_of_mem_tail h, e⟩

open scoped Classical in
lemma isWaveEnd_of_reverse_linkage {K : Set V}
    (g :
      ∀ a ∈ A,
        ∀ b ∈ B,
          ∀ w : SimpleGraph.Walk G a b, w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ K)
    (k : HasLinkage G K A) : IsWave G A B K := by
  have ⟨s, p, o, t⟩ := k
  let q (i : K) := (p i).reverse.toPath
  have sub (i : K) {v} (m : v ∈ SimpleGraph.Walk.support (q i).1) :
    v ∈ SimpleGraph.Walk.support (p i) := by
    simpa using (p i).reverse.support_toPath_subset_support m
  let R := (B \ K)ᶜ
  have d (i : K) (z) (l : z ∈ SimpleGraph.Walk.support (q i).1) : z ∈ R := by
    rintro ⟨hb, hn⟩
    have ⟨v, m, r⟩ := g _ (o i) _ hb _ ((q i).2.takeUntil l)
    have f : i.1 ≠ z := fun e => hn (e ▸ i.2)
    exact
      Walk.endpoint_notMem_support_takeUntil (q i).2 l f
        (Eq.subst (motive := fun y => y ∈ SimpleGraph.Walk.support ((q i).1.takeUntil z l))
          (congrArg val
              (by
                by_contra h
                exact
                  Set.disjoint_left.mp (t h)
                    (sub i ((q i).1.support_takeUntil_subset_support l m))
                    (p ⟨v, r⟩).start_mem_support)).symm
          m)
  let c (i : (val ⁻¹' K : Set R)) : K := ⟨_, i.2⟩
  let w (i) := ((q (c i)).1.induce R (d _)).reverse
  apply isWaveEnd_of_restricted_linkage g
  refine ⟨_, w, fun _ => o _, ?_⟩
  intro i j n
  apply Set.disjoint_left.mpr
  intro v hi u
  exact
    Set.disjoint_left.mp
      (t (fun e => n (Subtype.ext (Subtype.ext (congrArg (fun z : K => z.1) e)))))
      (sub _
        (val_mem_support_of_mem_induce
          (show v ∈ SimpleGraph.Walk.support ((q (c i)).1.induce R (d _)) by
            simpa [w] using hi)))
      (sub _
        (val_mem_support_of_mem_induce
          (show v ∈ SimpleGraph.Walk.support ((q (c j)).1.induce R (d _)) by
            simpa [w] using u)))

open scoped Classical in
lemma IsWave.sources_subset_roof {T : Set V} (d : IsWave G A B T) : A ⊆ roofSet G B T := by
  have ⟨_, _, _, _, _, _, a⟩ := d
  intro u f v c w
  have ⟨z, b, e⟩ := a u f v c _ w.toPath.2
  exact ⟨z, w.support_toPath_subset_support b, e⟩

private lemma exists_disjoint_walks_to_essential_union {T X : Set V} (p : A ⊆ roofSet G B T)
    (R : IsWave G A B X) :
    let J := essential G B (T ∪ X)
    ∃ (t : J → T) (w : ∀ j : J, SimpleGraph.Walk G (t j).1 j.1),
      Function.Injective t ∧
        (∀ j z, z ∈ SimpleGraph.Walk.support (w j) → z ∈ roofSet G B T → z = (t j).1) ∧
          DisjointWalks w := by
  have ⟨b, q, hb, W, _, n, s⟩ := R
  let J := essential G B (T ∪ X)
  have a {z} (E : z ∈ J) {S : Set V} (sub : S ⊆ T ∪ X) (roof : z ∈ roofSet G B S) : z ∈ S := by
    have ⟨_, v, M, w, only⟩ := E
    have ⟨y, Q, N⟩ := roof v M w
    exact only y Q (sub N) ▸ N
  have g (j : J) :
    ∃ (t : T) (w : SimpleGraph.Walk G t.1 j.1),
      (∀ z ∈ SimpleGraph.Walk.support w, z ∈ roofSet G B T → z = t.1) ∧
        ((∀ z ∈ SimpleGraph.Walk.support w, z = j.1) ∨
          ∃ i : X,
            i.1 = j.1 ∧ SimpleGraph.Walk.support w ⊆ SimpleGraph.Walk.support (q i)) := by
    by_cases L : j.1 ∈ T
    · exact ⟨⟨j.1, L⟩, .nil, by simp, Or.inl (by simp)⟩
    let i : X := ⟨j.1, j.2.1.resolve_left L⟩
    have ⟨v, M, r, sub, only⟩ := exists_first_hit (q i).reverse (p (hb i))
    have d : j.1 ∉ roofSet G B T := fun hr => L (a j.2 Set.subset_union_left hr)
    change
      ¬(∀ b ∈ B,
          ∀ w : SimpleGraph.Walk G j.1 b, ∃ z ∈ SimpleGraph.Walk.support w, z ∈ T) at d
    push Not at d
    exact
      ⟨⟨v,
          (by
            by_contra I
            have ⟨z, E, w, U⟩ :=
              (show
                ∃ z ∈ B,
                  ∃ w : SimpleGraph.Walk G j.1 z, ∀ k ∈ SimpleGraph.Walk.support w, k ∉ T
                from by simpa [roofSet] using d)
            let k := r.reverse.append w
            have ⟨c, H, o⟩ := M z E k
            rw [show
                SimpleGraph.Walk.support k =
                  SimpleGraph.Walk.support r.reverse ++ (SimpleGraph.Walk.support w).tail
                from SimpleGraph.Walk.support_append ..,
              List.mem_append] at H
            rcases H with H | H
            · exact I (only c (by simpa using H) (subset_roof o) ▸ o)
            · exact U c (List.mem_of_mem_tail H) o)⟩,
        r.reverse, fun z E => only z (by simpa using E),
        Or.inr ⟨i, rfl, fun z E => by simpa using sub (by simpa using E)⟩⟩
  choose t w clean Ak using g
  have f (i : J) {z} (E : z ∈ SimpleGraph.Walk.support (w i)) (F : z ∈ J) : z = i.1 := by
    rcases Ak i with h | ⟨j, K, sub⟩
    · exact h _ E
    have u := sub E
    exact
      (congrArg val
            (by
              by_contra I
              exact
                Set.disjoint_left.mp (n I) u
                  (q
                      ⟨z,
                        a F Set.subset_union_right
                          (mem_roof_of_mem_wave_path hb W n s j
                            u)⟩).end_mem_support)).symm.trans
        K
  have m {i j : J} (D : i ≠ j) {z} (hi : z ∈ SimpleGraph.Walk.support (w i))
    (K : z ∈ SimpleGraph.Walk.support (w j)) : False := by
    rcases Ak i with hs | ⟨k, hk, sub⟩
    · have F := hs _ hi
      exact D (Subtype.ext (F.symm.trans (f j K (F ▸ i.2))))
    rcases Ak j with hs | ⟨l, hl, sub'⟩
    · have F := hs _ K
      exact D (Subtype.ext ((f i hi (F ▸ j.2)).symm.trans F))
    exact
      Set.disjoint_left.mp
        (n (fun e => D (Subtype.ext (hk.symm.trans ((congrArg val e).trans hl))))) (sub hi)
        (sub' K)
  exact
    ⟨t, w,
      (by
        intro i j h
        by_contra I
        exact
          m I (w i).start_mem_support
            (Eq.subst (motive := fun z => z ∈ SimpleGraph.Walk.support (w j))
              (congrArg val h).symm (w j).start_mem_support)),
      clean, fun {_ _} D => Set.disjoint_left.mpr fun _ => m D⟩

lemma IsWave.join_of_sources_subset_roof {T X S : Set V} (q : IsWave G A B T)
    (roof : S ⊆ roofSet G B T) (y : IsWave G S B X) :
    IsWave G A B (essential G B (T ∪ X)) := by
  let J := essential G B (T ∪ X)
  have ⟨t, w, g, e, h⟩ := exists_disjoint_walks_to_essential_union roof y
  have ⟨s, p, x, C, _, n, f⟩ := q
  have c {i j : J} (d : i ≠ j) {z} (hi : z ∈ SimpleGraph.Walk.support (p (t i)))
    (k : z ∈ SimpleGraph.Walk.support (w j)) : False := by
    exact
      Set.disjoint_left.mp (n (g.ne d)) hi
        (e j z k (mem_roof_of_mem_wave_path x C n f _ hi) ▸ (p (t j)).end_mem_support)
  let r (j : J) := (p (t j)).append (w j)
  have a {j : J} {z} (m : z ∈ SimpleGraph.Walk.support (r j).reverse) :
    z ∈ SimpleGraph.Walk.support (p (t j)) ∨ z ∈ SimpleGraph.Walk.support (w j) := by
    simpa [r, or_comm] using m
  apply isWaveEnd_of_reverse_linkage
  · intro u F v o walk _
    apply roof_subset_roof_essential (S := T ∪ X) _ v o walk
    intro b o w
    have ⟨z, m, E⟩ := q.sources_subset_roof F b o w
    exact ⟨z, m, Or.inl E⟩
  · refine ⟨fun i => s (t i), fun i => (r i).reverse, fun i => x _, ?_⟩
    intro i j d
    apply Set.disjoint_left.mpr
    intro z hi k
    rcases a hi with hi | hi <;> rcases a k with k | k
    · exact Set.disjoint_left.mp (n (g.ne d)) hi k
    · exact c d hi k
    · exact c d.symm k hi
    · exact Set.disjoint_left.mp (h d) hi k

lemma IsWave.join {T X : Set V} (a : IsWave G A B T) (b : IsWave G A B X) :
    IsWave G A B (essential G B (T ∪ X)) :=
  a.join_of_sources_subset_roof a.sources_subset_roof b

lemma exists_pathOption_avoiding_residual_roof [DecidableEq V] {F T : Set V} {a : A}
    (O : IsFree G A B) (P : Disjoint T B) (I : F ⊆ T) (x : a.1 ∈ F)
    (f : ∀ u ∈ T, ∃ r : SimpleGraph.Walk G a.1 u, ∀ z ∈ SimpleGraph.Walk.support r, z ∈ T)
    (only : ∀ z ∈ T, z ∈ A → z = a.1) {K : Set ↥(Fᶜ)}
    (e : IsWave (G.induce Fᶜ) (Set.preimage val A) (Set.preimage val B) K) :
    ∃ s ∈ pathOptions G A B a,
      ∀ z ∈ s, z ∈ T ∨ ∃ h : z ∉ F, ⟨z, h⟩ ∉ roofSet (G.induce Fᶜ) (Set.preimage val B) K := by
  let R := Fᶜ
  have ⟨u, t, y, _, _, l, b, hb, w, H⟩ := O.exists_exit_avoiding_wave P I a.2 x e
  have c (z) (C : z ∈ SimpleGraph.Walk.support w) (D : z ∈ R) :
    (⟨z, D⟩ : R) ∉ roofSet (G.induce R) (Set.preimage val B) K := by
    intro k
    let q := w.dropUntil z C
    have j := w.support_dropUntil_subset_support C
    have ⟨v, E, L⟩ :=
      k _ hb
        (q.induce R
          (fun v (E : v ∈ SimpleGraph.Walk.support q) => fun h => (H v (j E)).1 (I h)))
    exact (H v.1 (j (val_mem_support_of_mem_induce E))).2 ⟨v, L, rfl⟩
  have g (z) (C : z ∈ SimpleGraph.Walk.support w) : z ∉ A := by
    intro o
    apply c z C (fun h => (H z C).1 (I h))
    have ⟨_, _, _, _, _, _, m⟩ := e
    intro Q J walk
    have ⟨i, hi, L⟩ := m _ o _ J _ walk.toPath.2
    exact ⟨i, walk.support_toPath_subset_support hi, L⟩
  have ⟨r, M⟩ := f u t
  let p := (r.append (w.cons l)).toPath
  have d {z} (C : z ∈ (SimpleGraph.Walk.support p.1).toFinset) :
    z ∈ SimpleGraph.Walk.support r ∨ z ∈ SimpleGraph.Walk.support w := by
    simpa only [SimpleGraph.Walk.support_append, Walk.support_cons, List.tail_cons,
      List.mem_append] using
      (r.append (w.cons l)).support_toPath_subset_support (List.mem_toFinset.1 C)
  refine ⟨_, ⟨b, hb, p.1, p.2, rfl, ?_⟩, ?_⟩
  · grind
  · intro z C
    rcases d C with h | h
    · exact Or.inl (M _ h)
    · have D : z ∉ F := fun E => (H z h).1 (I E)
      exact Or.inr ⟨D, c z h D⟩
open Set

/-- Each endpoint indexes one of the disjoint paths starting at sources. -/
structure PathFamily (G : SimpleGraph V) (A : Set V) where
  /-- The endpoints index the paths in the family. -/
  ends : Set V
  /-- Each endpoint determines the starting vertex of its path. -/
  start : ends → V
  /-- Each path runs from the chosen source to the indexing endpoint. -/
  walk : ∀ k, SimpleGraph.Walk G (start k) k.1
  src : ∀ k, start k ∈ A
  isPath : ∀ k, (walk k).IsPath
  disjoint : (DisjointWalks walk)

/-- Each later path avoids the old roof or leaves it after an old path prefix. -/
@[expose] def PathFamily.ExtendsOutsideRoof {S T : Set V} (P : PathFamily G S) (W : PathFamily G T)
    (B : Set V) :=
  ∀ j,
    (∀ v ∈ SimpleGraph.Walk.support (W.walk j), v ∉ roofSet G B P.ends) ∨
      ∃ i l,
        SimpleGraph.Walk.support (W.walk j) = SimpleGraph.Walk.support (P.walk i) ++ l ∧
          ∀ v ∈ l, v ∉ roofSet G B P.ends

lemma PathFamily.isWaveEnd {S : Set V} (W : PathFamily G S) (a : S ⊆ roofSet G B W.ends) :
    IsWave G S B W.ends := by
  apply isWaveEnd_of_reverse_linkage (fun u hu b hb p _ => a hu b hb p)
  refine ⟨W.start, fun i => (W.walk i).reverse, W.src, ?_⟩
  intro i j h
  simpa using W.disjoint h

open scoped Classical in
lemma roof_sdiff_subset_of_essential {U L : Set V}
    (a : roofSet G B L ⊆ roofSet G B (essential G B U)) :
    roofSet G B L \ L ⊆ roofSet G B (essential G B U) \ essential G B U := by
  intro z i
  refine ⟨a i.1, ?_⟩
  rintro ⟨_, b, hb, p, only⟩
  let r := p.toPath
  have ⟨c, n, k⟩ := i.1 b hb r.1
  have j : c ∈ SimpleGraph.Walk.support r.1.reverse := by simpa using n
  let q := r.1.reverse.takeUntil c j
  have ⟨d, m, l⟩ := a (subset_roof k) b hb q.reverse
  have f : d ∈ SimpleGraph.Walk.support q := by simpa using m
  have g :=
    only d
        (p.support_toPath_subset_support
          (by simpa using r.1.reverse.support_takeUntil_subset_support j f))
        l.1 ▸
      f
  exact Walk.endpoint_notMem_support_takeUntil r.2.reverse j (fun e => i.2 (e ▸ k)) g

open scoped Classical in
lemma PathFamily.exists_extension_to_essential_union {S U L : Set V} (P : PathFamily G S)
    (k : S ⊆ roofSet G B P.ends) (v : IsWave G U B L) (f : U ⊆ roofSet G B P.ends) :
    ∃ N : PathFamily G S,
      N.ends = essential G B (P.ends ∪ L) ∧
        (∀ z (h : z ∈ P.ends) (n : z ∈ N.ends),
            SimpleGraph.Walk.support (P.walk ⟨z, h⟩) =
              SimpleGraph.Walk.support (N.walk ⟨z, n⟩)) ∧
          P.ExtendsOutsideRoof N B := by
  let J := essential G B (P.ends ∪ L)
  have ⟨t, w, x, g, u⟩ := exists_disjoint_walks_to_essential_union f v
  let q (j : J) := (w j).toPath
  let a (j : J) := (SimpleGraph.Walk.support (q j).1).tail
  have d (j : J) {z} (m : z ∈ a j) : z ∉ roofSet G B P.ends := by
    intro A
    exact
      (List.nodup_cons.1
            (by
              rw [show (t j).1 :: a j = SimpleGraph.Walk.support (q j).1 from
                  (q j).1.cons_tail_support]
              exact (q j).2.support_nodup)).1
        (g j z ((w j).support_toPath_subset_support (List.mem_of_mem_tail m)) A ▸ m)
  let r (j : J) := (P.walk (t j)).append (q j).1
  have o (j : J) :
    SimpleGraph.Walk.support (r j) = SimpleGraph.Walk.support (P.walk (t j)) ++ a j :=
    SimpleGraph.Walk.support_append ..
  have b (i j : J) {z} (h : z ∈ SimpleGraph.Walk.support (P.walk (t i))) (n : z ∈ a j) :=
    d j n
      (mem_roof_of_mem_wave_path P.src P.isPath P.disjoint (fun _ h _ hb p _ => k h _ hb p)
        _ h)
  refine
    ⟨({ ends := J, start := fun j => P.start (t j), walk := r, src := fun _ => P.src _
        isPath := fun j =>
          Walk.IsPath.mk'
            (by
              rw [o, List.nodup_append]
              exact
                ⟨(P.isPath _).support_nodup, (q j).2.support_nodup.tail, fun _ h _ n e =>
                  b j j h (e ▸ n)⟩)
        disjoint := by
          intro i j ne
          apply Set.disjoint_left.mpr
          intro z hi l
          change z ∈ SimpleGraph.Walk.support (r i) at hi
          change z ∈ SimpleGraph.Walk.support (r j) at l
          rw [o, List.mem_append] at hi l
          rcases hi with hi | hi <;> rcases l with l | l
          · exact Set.disjoint_left.mp (P.disjoint (x.ne ne)) hi l
          · exact b i j hi l
          · exact b j i l hi
          · exact
              Set.disjoint_left.mp (u ne)
                ((w i).support_toPath_subset_support (List.mem_of_mem_tail hi))
                ((w j).support_toPath_subset_support (List.mem_of_mem_tail l)) }),
      rfl, fun z m hJ => ?_, fun j => Or.inr ⟨t j, a j, o j, fun _ h => d j h⟩⟩
  let j : J := ⟨z, hJ⟩
  have eq := g j z (w j).end_mem_support (subset_roof m)
  have c := (q j).2.nil_iff_eq.2 eq.symm
  have y : t j = ⟨z, m⟩ := Subtype.ext eq.symm
  change SimpleGraph.Walk.support (P.walk _) = SimpleGraph.Walk.support (r j)
  rw [o, show a j = [] from by simp [a, Walk.nil_iff_support_eq.1 c], List.append_nil, y]

/-- Paths with a common endpoint have identical lists of vertices. -/
@[expose]
def PathFamily.AgreesOnEnds {C : Set V} (P : PathFamily G A) (W : PathFamily G C) : Prop :=
  ∀ z (b : z ∈ P.ends) (a : z ∈ W.ends),
    SimpleGraph.Walk.support (P.walk ⟨z, b⟩) = SimpleGraph.Walk.support (W.walk ⟨z, a⟩)

lemma PathFamily.exists_limit_family {I : Type*} {S : I → Set V}
    (P : ∀ i, PathFamily G (S i)) (r : I → I → Prop) (total : ∀ i j, r i j ∨ r j i)
    (upper : ∀ i j, ∃ k, r i k ∧ r j k) (n : ∀ i, S i ⊆ roofSet G B (P i).ends)
    (l : ∀ i j, r i j → roofSet G B (P i).ends ⊆ roofSet G B (P j).ends)
    (f :
      ∀ i j,
        r i j →
          ∀ z,
            z ∈ essential G B (⋃ i, (P i).ends) →
              ∀ (h : z ∈ (P i).ends) (k : z ∈ (P j).ends),
                SimpleGraph.Walk.support ((P i).walk ⟨z, h⟩) =
                  SimpleGraph.Walk.support ((P j).walk ⟨z, k⟩)) :
    ∃ W : PathFamily G (⋃ i, S i),
      (⋃ i, S i) ⊆ roofSet G B W.ends ∧
        (∀ i, roofSet G B (P i).ends ⊆ roofSet G B W.ends) ∧
          (∀ i, (P i).AgreesOnEnds W) ∧
            ((∀ i j, r i j → (P i).ExtendsOutsideRoof (P j) B) →
                ∀ i, (P i).ExtendsOutsideRoof W B) ∧
              W.ends = essential G B (⋃ i, (P i).ends) := by
  let K := essential G B (⋃ i, (P i).ends)
  choose c hit using fun j : K => Set.mem_iUnion.1 j.2.1
  have a (j : K) (m) (t : r (c j) m) : j.1 ∈ (P m).ends := by
    have ⟨_, b, hb, p, only⟩ := j.2
    have ⟨v, r, o⟩ := l _ _ t (subset_roof (hit j)) b hb p
    exact only v r (Set.mem_iUnion.2 ⟨m, o⟩) ▸ o
  let g (j : K) := (P (c j)).walk ⟨j.1, hit j⟩
  have eq (j : K) (i) (hi : j.1 ∈ (P i).ends) :
    SimpleGraph.Walk.support (g j) = SimpleGraph.Walk.support ((P i).walk ⟨j.1, hi⟩) := by
    rcases total (c j) i with h | h
    · exact f _ _ h _ j.2 _ _
    · exact (f _ _ h _ j.2 _ _).symm
  let W : PathFamily G (⋃ i, S i) :=
    { ends := K, start := fun j => (P (c j)).start ⟨j.1, hit j⟩, walk := g
      src := fun j => Set.mem_iUnion.2 ⟨_, (P _).src _⟩, isPath := fun j => (P _).isPath _
      disjoint := by
        intro i j ne
        have ⟨m, mi, mj⟩ := upper (c i) (c j)
        rw [eq i m (a i m mi), eq j m (a j m mj)]
        exact
          (P m).disjoint
            (fun e => ne (Subtype.ext (congrArg (fun z : (P m).ends => z.1) e))) }
  have d (i) : roofSet G B (P i).ends ⊆ roofSet G B W.ends := by
    intro z q
    apply roof_subset_roof_essential
    intro b hb p
    have ⟨v, r, o⟩ := q b hb p
    exact ⟨v, r, Set.mem_iUnion.2 ⟨i, o⟩⟩
  refine
    ⟨W, Set.iUnion_subset (fun i => (n i).trans (d i)), d, fun i z q h =>
      (eq ⟨z, h⟩ i q).symm, ?_, rfl⟩
  intro k i j
  rcases total i (c j) with le | le
  · exact k i _ le _
  · exact Or.inr ⟨_, [], by simpa using eq j i (a j i le), by simp⟩

lemma exists_waveEnd_greatest_roof (G : SimpleGraph V) (A B : Set V) :
    ∃ T, IsWave G A B T ∧ ∀ X, IsWave G A B X → roofSet G B X ⊆ roofSet G B T := by
  let F := { P : PathFamily G A // A ⊆ roofSet G B P.ends }
  let roof (P : F) := roofSet G B P.1.ends
  let R (P Q : F) :=
    roof P ⊆ roof Q ∧ (roof P \ P.1.ends) ⊆ (roof Q \ Q.1.ends) ∧ P.1.AgreesOnEnds Q.1
  have trans {P Q U : F} (h : R P Q) (k : R Q U) : R P U := by
    refine ⟨h.1.trans k.1, h.2.1.trans k.2.1, fun z a b => ?_⟩
    have m := Classical.byContradiction fun n => (k.2.1 ⟨h.1 (subset_roof a), n⟩).2 b
    exact (h.2.2 z a m).trans (k.2.2 z m b)
  have bound (c : Set F) (hc : IsChain R c) : ∃ P : F, ∀ Q ∈ c, R Q P := by
    by_cases h : c.Nonempty
    swap
    · exact
        ⟨⟨⟨A, val, fun _ => .nil, fun j => j.2, fun _ => by simp, fun {i j} ne =>
              Set.disjoint_left.mpr fun x a b =>
                ne
                  (Subtype.ext
                    ((List.mem_singleton.1 a).symm.trans (List.mem_singleton.1 b)))⟩,
            subset_roof⟩,
          fun Q q => (h ⟨Q, q⟩).elim⟩
    let r (i j : c) := R i.1 j.1
    have total (i j : c) : r i j ∨ r j i := by
      by_cases e : i = j
      · subst j
        exact Or.inl ⟨subset_rfl, subset_rfl, fun _ _ _ => rfl⟩
      · exact hc i.2 j.2 (fun n => e (Subtype.ext n))
    have ⟨W, cut, rf, agree, _, eq⟩ :=
      PathFamily.exists_limit_family (B := B) (fun i : c => i.1.1) r total
        (fun (i j : c) => by
          exact
            (total i j).elim (fun e => ⟨j, e, ⟨subset_rfl, subset_rfl, fun _ _ _ => rfl⟩⟩)
              (fun e => ⟨i, ⟨subset_rfl, subset_rfl, fun _ _ _ => rfl⟩, e⟩))
        (fun i => i.1.2) (fun _ _ e => e.1) (fun _ _ e z _ => e.2.2 z)
    refine
      ⟨⟨⟨W.ends, W.start, W.walk, fun j =>
            Set.iUnion_subset (fun _ => subset_rfl) (W.src j), W.isPath, W.disjoint⟩,
          (Set.subset_iUnion (fun _ : c => A) (⟨_, h.some_mem⟩ : c)).trans cut⟩,
        ?_⟩
    · intro Q q
      let i : c := ⟨Q, q⟩
      refine ⟨rf i, ?_, agree i⟩
      change roofSet G B Q.1.ends \ Q.1.ends ⊆ roofSet G B W.ends \ W.ends
      rw [eq]
      exact roof_sdiff_subset_of_essential (eq ▸ rf i)
  have ⟨P, maxi⟩ := exists_maximal_of_chains_bounded (r := R) bound (fun h k => trans h k)
  refine ⟨P.1.ends, P.1.isWaveEnd P.2, fun X w => ?_⟩
  have ⟨N, eq, bd, _⟩ := P.1.exists_extension_to_essential_union P.2 w P.2
  have incl {K : Set V} (sub : K ⊆ P.1.ends ∪ X) : roofSet G B K ⊆ roofSet G B N.ends := by
    rw [eq]
    intro z q
    apply roof_subset_roof_essential
    intro b hb p
    have ⟨x, m, k⟩ := q b hb p
    exact ⟨x, m, sub k⟩
  exact
    (incl Set.subset_union_right).trans
      (maxi ⟨N, P.2.trans (incl Set.subset_union_left)⟩
          ⟨incl Set.subset_union_left,
            by
            change roofSet G B P.1.ends \ P.1.ends ⊆ roofSet G B N.ends \ N.ends
            rw [eq]
            exact roof_sdiff_subset_of_essential (eq ▸ incl Set.subset_union_left), bd⟩).1

/-- The carrier consists of all vertices on paths in the family. -/
@[expose] def PathFamily.carrier (W : PathFamily G A) : Set V :=
  {z | ∃ k, z ∈ SimpleGraph.Walk.support (W.walk k)}

/-- The paths avoid the deleted set and their endpoints separate remaining walks. -/
@[expose] def PathFamily.ValidAfter (W : PathFamily G A) (B D : Set V) : Prop :=
  Disjoint W.carrier D ∧
    ∀ a ∈ A,
      ∀ b ∈ B,
        ∀ w : SimpleGraph.Walk G a b,
          (∀ z ∈ SimpleGraph.Walk.support w, z ∉ D) →
            ∃ z ∈ SimpleGraph.Walk.support w, z ∈ W.ends

lemma PathFamily.validAfter_of_subset {D F : Set V} {W : PathFamily G A}
    (h : W.ValidAfter B D) (c : D ⊆ F) (d : Disjoint W.carrier F) : W.ValidAfter B F :=
  ⟨d, fun a ha b hb w avoid => h.2 a ha b hb w (fun z hz hn => avoid z hz (c hn))⟩

lemma PathFamily.isWaveEnd_induce_compl {D : Set V} {W : PathFamily G A}
    (c : W.ValidAfter B D) :
    let R := Dᶜ;
    let X : Set R := val ⁻¹' W.ends
    IsWave (G.induce R) (Set.preimage val A) (Set.preimage val B) X ∧
      ∀ z : R, z.1 ∈ W.carrier → z ∈ roofSet (G.induce R) (Set.preimage val B) X := by
  let R := Dᶜ
  let X : Set R := val ⁻¹' W.ends
  let b : G.induce R ↪g G := SimpleGraph.Embedding.induce _
  have a (k : W.ends) (z) (h : z ∈ SimpleGraph.Walk.support (W.walk k)) : z ∈ R :=
    Set.disjoint_left.mp c.1 ⟨k, h⟩
  let p (k : X) := (W.walk ⟨_, k.2⟩).induce R (a _)
  have path (k : X) : (p k).IsPath := isPath_induce_of_support (W.isPath _) _
  have q : DisjointWalks p := by
    intro i j m
    exact
      Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp
          (W.disjoint
            (fun e => m (Subtype.ext (Subtype.ext (congrArg (fun k : W.ends => k.1) e)))))
          (val_mem_support_of_mem_induce h₁) (val_mem_support_of_mem_induce h₂)
  have f :
    ∀ u ∈ (val ⁻¹' A),
      ∀ v ∈ (val ⁻¹' B),
        ∀ w : (G.induce R).Walk u v, w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ X := by
    intro u x v t w _
    have ⟨z, h, r⟩ :=
      c.2 u.1 x v.1 t (w.map b.toHom)
        (by
          intro z h
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ h)
          exact y.2)
    obtain ⟨y, o, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ h)
    exact ⟨y, o, r⟩
  constructor
  · apply isWaveEnd_of_reverse_linkage f
    refine ⟨_, fun k => (p k).reverse, fun _ => W.src _, ?_⟩
    intro i j m
    exact
      Set.disjoint_left.mpr fun z h₁ h₂ =>
        Set.disjoint_left.mp (q m) (by simpa using h₁) (by simpa using h₂)
  · rintro z ⟨k, h⟩
    let j : X := ⟨⟨k.1, a k _ (W.walk k).end_mem_support⟩, k.2⟩
    have ⟨y, o, l⟩ :=
      List.mem_map.mp
        (((congrArg
                (fun w : SimpleGraph.Walk G (W.start k) k.1 => SimpleGraph.Walk.support w)
                ((W.walk k).map_induce (a k)).symm).trans
            (SimpleGraph.Walk.support_map ..)) ▸
          h)
    exact
      mem_roof_of_mem_wave_path (s := fun i : X => ⟨_, a _ _ (W.walk _).start_mem_support⟩)
        (fun i => W.src _) path q f j (Subtype.ext l ▸ o)
end

end Web
end PaperLib.Menger
end

end

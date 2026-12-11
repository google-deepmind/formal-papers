/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Modifications copyright (c) 2026 Chunqing Liu, Chuyu Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Ali Uyar (aliuyar1234), lefttosolve2/open-math-agents, PR 88555,
with contributions by yuka30240 (compactness), dk8827 (waves and concatenation)
and AttaQ (source trimming). See README.md for the pinned sources and license notices.
Changes include generalization to arbitrary universes, modularization and the Lean 4.36 port.
Authors: Chunqing Liu, Chuyu Liu (adaptation)
-/
module

public import PaperLib.Combinatorics.InfiniteMatching.Menger.FiniteSeparators
import Mathlib.Tactic.Choose

/-!
# Wave extensions and their roofs

A wave links sources to a set separating them from the targets. Its roof consists
of vertices from which every walk to a target meets the separating set. Taking
limits of compatible families yields a wave with greatest roof.

## Main definitions

* `IsWave`
* `roofSet`
* `essential`
* `PathFamily`

## Main results

* `exists_waveEnd_greatest_roof`

## References

* R. Aharoni and E. Berger, *Menger's theorem for infinite graphs*,
  Invent. Math. 176 (2009), no. 1, 1–62. DOI 10.1007/s00222-008-0157-3.
  For the undirected conclusion see `PaperLib.SimpleGraph.infiniteMenger`.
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
    (a : (B \ { v } : Set V) → V) (p : ∀ i, SimpleGraph.Walk G (a i) i.val)
    (ha : ∀ i, a i ∈ A) (hp : ∀ i, (p i).IsPath) (hd : (DisjointWalks p)) {x : V}
    (hx : x ∈ A) (P : ∀ i, x ∉ SimpleGraph.Walk.support (p i)) : HasLinkage G B A := by
  let Y := (B \ { v } : Set V)
  let s (i : Y) := (SimpleGraph.Walk.support (p i)).toFinset
  have E {i j : Y} (h : i ≠ j) : Disjoint (s i) (s j) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      Set.disjoint_left.mp (hd h) (List.mem_toFinset.mp h₁) (List.mem_toFinset.mp h₂)
  have L (i : Y) : i.val ∈ s i := List.mem_toFinset.mpr (p i).end_mem_support
  have R : Function.Injective s := by
    intro i j h
    by_contra M
    exact Finset.disjoint_left.mp (E M) (L i) (h ▸ L i)
  -- Use the missed source to replace finitely many supports by a larger packing.
  have ⟨D, F, hD, hF, S, m, r⟩ :=
    hu.exists_augmentation_of_missed_source (Set.range s)
      (by
        rintro _ ⟨i, rfl⟩
        exact ⟨_, ha i, i.val, i.property.left, p i, hp i, rfl⟩)
      (by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
        exact E (fun e => h (congrArg s e)))
      hx
      (by
        rintro _ ⟨i, rfl⟩
        exact fun h => P i (List.mem_toFinset.mp h))
  choose g hold using fun d : D => hD d.property
  have J (j : F) := hF j.property
  choose w hw z hz q _ hq using J
  have b (j : F) := hq j ▸ List.mem_toFinset.mpr (q j).end_mem_support
  -- The new endpoints can only occupy the vacated targets and v.
  let K := insert v (D.attach.image fun d => (g d).val)
  have Q (j : F) : z j ∈ K := by
    by_cases he : z j = v
    · exact he ▸ Finset.mem_insert_self _ _
    let i : Y := ⟨z j, hz j, he⟩
    let d : D :=
      ⟨s i,
        (by
          by_contra h
          exact Finset.disjoint_left.mp (m _ ⟨i, rfl⟩ h _ j.property) (L i) (b j))⟩
    exact
      Finset.mem_insert_of_mem
        (Finset.mem_image.mpr ⟨d, Finset.mem_attach _ _, congrArg val (R (hold d))⟩)
  have O : ∀ y ∈ K, ∃ k, ∃ Z : k ∈ F, y = z ⟨k, Z⟩ := by
    apply Finset.surj_on_of_inj_on_of_card_le _ (fun _ Z => Q _)
    · intro i j hi W he
      by_contra M
      exact Finset.disjoint_left.mp (S hi W M) (b _) (he ▸ b ⟨j, W⟩)
    · grind
  -- Keep the unaffected walks and splice in the finite replacement family.
  let I := { i : Y // s i ∉ D } ⊕ ↥F
  let H : I → V := Sum.elim (fun i => a i.val) w
  let N : I → V := Sum.elim (fun i => i.val.val) z
  let path : ∀ i, SimpleGraph.Walk G (H i) (N i)
    | .inl i => p i.val
    | .inr j => q j
  have o (i : I) : H i ∈ A := by
    cases i with
    | inl i => exact ha i.val
    | inr j => exact hw j
  have C (y : B) : ∃ i, N i = y.val := by
    by_cases hy : y.val ∈ K
    · have ⟨k, Z, he⟩ := O y.val hy
      exact ⟨.inr ⟨k, Z⟩, he.symm⟩
    let i : Y := ⟨y.val, y.property, fun h => hy (h ▸ Finset.mem_insert_self _ _)⟩
    refine ⟨.inl ⟨i, ?_⟩, rfl⟩
    intro h
    let d : D := ⟨s i, h⟩
    exact
      hy
        (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨d, Finset.mem_attach _ _, congrArg val (R (hold d))⟩))
  have c :
    Pairwise fun i j =>
      Disjoint {u | u ∈ SimpleGraph.Walk.support (path i)}
        {u | u ∈ SimpleGraph.Walk.support (path j)} := by
    have l (j : F) {u} (h : u ∈ SimpleGraph.Walk.support (q j)) :=
      hq j ▸ List.mem_toFinset.mpr h
    have n (i : { i : Y // s i ∉ D }) (j : F) {u} (h : u ∈ SimpleGraph.Walk.support (p i.val))
      (k : u ∈ SimpleGraph.Walk.support (q j)) :=
      Finset.disjoint_left.mp (m _ ⟨i.val,
        rfl⟩ i.property _ j.property) (List.mem_toFinset.mpr h) (l j k)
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
          Finset.disjoint_left.mp (S i.property j.property (fun e =>
            h (congrArg Sum.inr (Subtype.ext e))))
            (l i hi) (l j W)
  -- Choose one path for each target and reverse it to obtain the linkage.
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
  -- Work on R so a surviving target of the original web must lie in K.
  change IsFree (G.induce R) (Set.preimage val A) (Set.preimage val K)
  intro T s q O Q H W C x L
  let a (i : T) := (s i).val
  let t (i : T) := i.val.val
  let p (i : T) : SimpleGraph.Walk G (a i) (t i) := (q i).map e.toHom
  have d (i) : SimpleGraph.Walk.support (p i) = (SimpleGraph.Walk.support (q i)).map val :=
    SimpleGraph.Walk.support_map ..
  apply Exists.imp (fun i h => Subtype.ext h)
  apply M.exists_start_eq_of_wave a t p O (fun i => (Q i).map e.injective) _ _ _ x.val L
  · intro i
    rw [d, ← List.map_tail, ← List.map_dropLast]
    constructor
    · intro y h
      obtain ⟨z, n, rfl⟩ := List.mem_map.mp h
      exact (H i).left z n
    · intro y h
      obtain ⟨z, n, rfl⟩ := List.mem_map.mp h
      exact fun E => z.property ⟨E, (H i).right z n⟩
  · intro i j D
    apply Set.disjoint_left.mpr
    intro z hi U
    obtain ⟨y, J, rfl⟩ := List.mem_map.mp (d i ▸ hi)
    have ⟨v, o, h⟩ := List.mem_map.mp (d j ▸ U)
    exact Set.disjoint_left.mp (W D) J (Subtype.ext h ▸ o)
  · intro u I b E w _
    -- The first hit of K or B gives a prefix in the induced graph ending in K.
    have ⟨v, o, r, P, only⟩ := exists_first_hit (S := K ∪ B) w (.inr E)
    have F : v ∈ K := by
      rcases o with o | o
      · exact o
      have ⟨z, n, l⟩ := X u I v o _ r.toPath.property
      exact only z (r.support_toPath_subset_support n) (.inl l) ▸ l
    have f (z) (n : z ∈ SimpleGraph.Walk.support r) : z ∈ R := by grind (splits := 4)
    let c := r.induce R f
    have ⟨z, n, N⟩ := C _ I _ F _ c.toPath.property
    exact
      ⟨z.val,
        P
          ((congrArg (fun k : SimpleGraph.Walk G u v => SimpleGraph.Walk.support k)
                  (r.map_induce f).symm).trans
              (SimpleGraph.Walk.support_map ..) ▸
            List.mem_map.mpr ⟨z, c.support_toPath_subset_support n, rfl⟩),
        ⟨z, N⟩, rfl⟩

/-- Disjoint paths from sources end exactly on the given separator. -/
@[expose] def IsWave (G : SimpleGraph V) (A B K : Set V) : Prop :=
  ∃ (s : K → V) (q : ∀ k, SimpleGraph.Walk G (s k) k.val),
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
  let e (k : K) : (val ⁻¹' K : Set R) := ⟨⟨k.val, fun h => h.right k.property⟩, k.property⟩
  have ⟨b, p, hb, M⟩ := m
  have r : Function.Injective e := fun _ _ h => Subtype.ext (congrArg (fun z => z.val.val) h)
  -- Reverse the linkage and project each path back to the original graph.
  let w (k : K) := ((p (e k)).reverse.map (SimpleGraph.Embedding.induce _).toHom).toPath
  have n (k : K) {z} (u : z ∈ SimpleGraph.Walk.support (w k).val) :
    ∃ y ∈ SimpleGraph.Walk.support (p (e k)), y.val = z := by
    have D :=
      ((p (e k)).reverse.map
            (SimpleGraph.Embedding.induce _).toHom).support_toPath_subset_support
        u
    rw [SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_reverse] at D
    obtain ⟨y, C, rfl⟩ := List.mem_map.mp D
    exact ⟨y, List.mem_reverse.mp C, rfl⟩
  have l (k : K) :
    ∃ x ∈ A,
      ∃ q : SimpleGraph.Walk G x k.val,
        q.IsPath ∧
          SimpleGraph.Walk.support q ⊆ SimpleGraph.Walk.support (w k).val ∧
            ∀ z ∈ (SimpleGraph.Walk.support q).tail, z ∉ A :=
    exists_path_avoiding_other_sources _ (hb _) (w k).property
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
  -- A target before the endpoint would lie in K and hence on its own path as well.
  intro z u N
  have D := List.dropLast_subset _ u
  have ⟨y, _, C⟩ := c k D
  have H : z ∈ K := by
    by_contra J
    exact y.property (C ▸ ⟨N, J⟩)
  have F : k = ⟨z, H⟩ := by
    by_contra s
    exact Set.disjoint_left.mp (d s) D (q ⟨z, H⟩).end_mem_support
  have t : ((SimpleGraph.Walk.support (q k)).dropLast ++ [k.val]).Nodup := by
    simpa using (hq k).support_nodup
  exact List.disjoint_of_nodup_append t u (List.mem_singleton.mpr (congrArg val F).symm)

open scoped Classical in
lemma IsFree.exists_waveEnd_of_not_removable (hu : IsFree G A B) (v : V)
    (m : ¬IsFreeAfterDeleting G A B { v }) : ∃ K, v ∈ K ∧ IsWave G A B K := by
  let U := ({ v } : Set V)ᶜ
  -- Unpack nonremovability as a hindrance in the graph with v deleted.
  change ¬IsFree (G.induce U) (Set.preimage val A) (Set.preimage val B) at m
  unfold IsFree at m
  push Not at m
  have ⟨T, l, q, ha, hp, g, hd, D, x, P, t⟩ := m
  let e (i : T) := i.val.val
  -- Adjoin v to the separator so it also cuts paths through the deleted vertex.
  let K := insert v (Set.range e)
  let R := (B \ K)ᶜ
  let Y := (val ⁻¹' K : Set R)
  have C (z : V) (L : z ∈ K) : z ∈ R := fun h => h.right L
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
    have ⟨z, L, ht⟩ := D _ hA _ W _ r.toPath.property
    have hs : SimpleGraph.Walk.support w = (SimpleGraph.Walk.support r).map val :=
      (congrArg (fun k : SimpleGraph.Walk G a y => SimpleGraph.Walk.support k)
            (w.map_induce ins).symm).trans
        (SimpleGraph.Walk.support_map ..)
    exact
      ⟨z.val, hs ▸ List.mem_map.mpr ⟨z, r.support_toPath_subset_support L, rfl⟩,
        Or.inr ⟨⟨z, ht⟩, rfl⟩⟩
  have o : A ⊆ R := by
    intro z L Z
    have ⟨w, N, hk⟩ := u z L z Z.left .nil Walk.IsPath.nil
    exact Z.right (List.mem_singleton.mp N ▸ hk)
  let b (i : T) := (q i).map (SimpleGraph.Embedding.induce (G := G) U).toHom
  have n (i) : SimpleGraph.Walk.support (b i) = (SimpleGraph.Walk.support (q i)).map val :=
    SimpleGraph.Walk.support_map ..
  have ins (i : T) (z) (L : z ∈ SimpleGraph.Walk.support (b i)) : z ∈ R := by
    obtain ⟨w, N, rfl⟩ := List.mem_map.mp (n i ▸ L)
    rw [← (q i).dropLast_support_concat, List.mem_append] at N
    rcases N with h | h
    · exact fun W => (g i).right w h W.left
    · obtain rfl := List.mem_singleton.mp h
      exact C _ (Or.inr ⟨i, rfl⟩)
  -- Index the surviving paths by the lifted separator with the single point X omitted.
  let I := (Y \ { X })
  have E (j : I) : ∃ i : T, e i = j.val.val := by
    rcases j.property.left with h | h
    · exact (j.property.right (Subtype.ext h)).elim
    · exact h
  choose c eqn using E
  have inj : Function.Injective c := fun i j h =>
    Subtype.ext (Subtype.ext ((eqn i).symm.trans ((congrArg e h).trans (eqn j))))
  let s (j : I) : R := ⟨(l (c j)).val, o (ha _)⟩
  let p (j : I) := ((b (c j)).induce R (ins _)).copy rfl (Subtype.ext (eqn j))
  have d (j : I) {z : R} (L : z ∈ SimpleGraph.Walk.support (p j)) :
    ∃ y ∈ SimpleGraph.Walk.support (q (c j)), y.val = z.val := by
    exact
      List.mem_map.mp
        (n _ ▸
          ((congrArg
                  (fun k : SimpleGraph.Walk G (l (c j)).val (e (c j)) =>
                    SimpleGraph.Walk.support k)
                  ((b (c j)).map_induce (ins _)).symm).trans
              (SimpleGraph.Walk.support_map ..)) ▸
            List.mem_map.mpr ⟨z, SimpleGraph.Walk.support_copy .. ▸ L, rfl⟩)
  -- Fill the missing endpoint using the source missed by the hindrance.
  refine ⟨K, Set.mem_insert _ _, isWaveEnd_of_restricted_linkage u ?_⟩
  apply
    (hu.restrict_to_separator u).linkable_reverse_of_packing_missing_one (v := X) s p
      (fun j => ha _)
  · intro j
    have H : ((b (c j)).induce R (ins _)).IsPath :=
      (SimpleGraph.Walk.isPath_map_iff_of_injective (f :=
            (SimpleGraph.Embedding.induce (G := G) R).toHom)
            (SimpleGraph.Embedding.induce (G := G) R).injective).mp
        (((b (c j)).map_induce (ins _)).symm ▸
          (hp (c j)).map (SimpleGraph.Embedding.induce (G := G) U).injective)
    exact (SimpleGraph.Walk.isPath_copy _ _ _).mpr H
  · intro i j S
    apply Set.disjoint_left.mpr
    intro z hi Q
    obtain ⟨y, O, M⟩ := d i hi
    obtain ⟨w, N, J⟩ := d j Q
    exact Set.disjoint_left.mp (hd (inj.ne S)) O (Subtype.ext (J.trans M.symm) ▸ N)
  · exact show (⟨x.val, o P⟩ : R).val ∈ A from P
  · intro j Q
    obtain ⟨y, O, M⟩ := d j Q
    have hyx : y = x := Subtype.ext M
    subst y
    rw [← (q (c j)).cons_tail_support, List.mem_cons] at O
    exact O.elim (fun h => t _ h.symm) (fun h => (g _).left _ h P)

lemma IsFree.preimage_iso {W : Type z} {H : SimpleGraph W} {A B : Set W} (I : IsFree H A B)
    (e : G ≃g H) : IsFree G (e ⁻¹' A) (e ⁻¹' B) := by
  intro T s q K L t N n x D
  let a (i : T) := e (s i)
  let b (i : T) := e i.val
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
          ⟨⟨v.val, fun hv => v.property (Or.inr hv)⟩, fun he =>
            v.property (Or.inl (congrArg val (he)))⟩
        invFun := fun v =>
          ⟨v.val.val, fun h => h.elim (fun e => v.property (Subtype.ext e)) (fun hv =>
            v.val.property hv)⟩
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
                        a.val ∈ F ∧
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
          have c : ∀ z ∈ SimpleGraph.Walk.support q.val, z ∈ T := fun z hz =>
            f z (p.support_toPath_subset_support hz)
          exact
            ⟨b, h, q.val, q.property, fun z hz => g.left.only z (c z hz),
              g.left.free {z | z ∈ SimpleGraph.Walk.support q.val} (fun {_} hz => c _ hz)
                q.val.start_mem_support (SimpleGraph.Walk.support q.val).finite_toSet⟩))
  refine Or.inr ⟨T, g, Set.disjoint_left.mpr (fun _ ht hb => h ⟨_, ht, hb⟩), ?_⟩
  intro u k x e i j
  have ⟨F, l, b, ha, d⟩ := IsSafeRegion.exists_finite_obstruction_of_adj g k j e i
  have f : x ∉ F := fun h => e (l h)
  exact
    ⟨F, l, b, ha, f,
      IsFree.exists_waveEnd_of_not_removable (g.left.free F l ha b) _
        (fun h => d ((unhinderedAfter_singleton_iff_insert f).mp h))⟩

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
  let m (i : K) := (s i).val
  let e (i : K) := i.val.val
  let p (i : K) : SimpleGraph.Walk G (m i) (e i) := (q i).map l.toHom
  have d (i) : SimpleGraph.Walk.support (p i) = (SimpleGraph.Walk.support (q i)).map val :=
    SimpleGraph.Walk.support_map ..
  -- A walk avoiding T also avoids F, so the wave in the induced graph cuts it.
  have c :
    ∀ x ∈ A,
      ∀ b ∈ B,
        ∀ w : SimpleGraph.Walk G x b,
          (∀ z ∈ SimpleGraph.Walk.support w, z ∉ T) →
            ∃ z ∈ SimpleGraph.Walk.support w, z ∈ Set.range e := by
    intro x L b hb w W
    have o (z) (I : z ∈ SimpleGraph.Walk.support w) : z ∈ R := fun h => W z I (hF h)
    let r := w.induce R o
    have ⟨z, I, Z⟩ := C _ L _ hb _ r.toPath.property
    exact
      ⟨z.val,
        (congrArg (fun k : SimpleGraph.Walk G x b => SimpleGraph.Walk.support k)
                (w.map_induce o).symm).trans
            (SimpleGraph.Walk.support_map ..) ▸
          List.mem_map.mpr ⟨z, r.support_toPath_subset_support I, rfl⟩,
        ⟨z, Z⟩, rfl⟩
  -- Without such an exit the lifted wave would separate all sources, yet miss a.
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
        exact f y.val I ⟨⟨y, J⟩, rfl⟩)
      (fun x L => c x L.left)
  have ⟨i, hi⟩ :=
    (Y.exists_start_eq_of_wave m e p hs (fun i => (hp i).map l.injective)
        (by
          intro i
          rw [d, ← List.map_tail, ← List.map_dropLast]
          constructor
          · grind
          · intro z I
            obtain ⟨y, J, rfl⟩ := List.mem_map.mp I
            exact (U i).right y J)
        (by
          intro i j Q
          apply Set.disjoint_left.mpr
          intro z hi hj
          obtain ⟨y, J, rfl⟩ := List.mem_map.mp (d i ▸ hi)
          have ⟨v, X, S⟩ := List.mem_map.mp (d j ▸ hj)
          exact Set.disjoint_left.mp (hd Q) J (Subtype.ext S ▸ X))
        (fun x L b hb w _ => H x L b hb w))
      a ha
  exact (s i).property (show m i ∈ F from hi ▸ E)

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
    (p : ∀ i : B, SimpleGraph.Walk G i.val (a i)) (ha : ∀ i, a i ∈ A) (I : (DisjointWalks p))
    (x : A) : ∃ i, x.val ∈ SimpleGraph.Walk.support (p i) := by
  have ⟨i, m⟩ :=
    H.exists_mem_support_of_separating_walks (fun i => (p i).reverse) ha
      (fun {i j} ne =>
        Set.disjoint_left.mpr fun _ h k =>
          Set.disjoint_left.mp (I ne) (by simpa using h) (by simpa using k))
      (fun _ _ b hb q _ => ⟨b, q.end_mem_support, ⟨b, hb⟩, rfl⟩) x.property
  exact ⟨i, by simpa using m⟩

private lemma IsFree.not_misses_two_sources_of_packing_except_one (P : IsFree G A B) (v : V)
    (a : (B \ { v } : Set V) → V) (p : ∀ i, SimpleGraph.Walk G (a i) i.val)
    (ha : ∀ i, a i ∈ A) (W : ∀ i, (p i).IsPath) (Z : (DisjointWalks p)) {x y : V}
    (O : x ∈ A) (T : y ∈ A) (C : x ≠ y) (D : x ≠ v) (E : x ∉ B)
    (S : ∀ i, x ∉ SimpleGraph.Walk.support (p i))
    (Q : ∀ i, y ∉ SimpleGraph.Walk.support (p i)) : False := by
  -- Delete the first missed source, leaving the packing and every target intact.
  let R := ({ x } : Set V)ᶜ
  let Y : Set R := Set.preimage val B
  let N : R := ⟨v, D.symm⟩
  let I := (Y \ { N } : Set R)
  let d (j : I) : (B \ { v } : Set V) := ⟨j.val.val, j.property.left,
    fun K => j.property.right (Subtype.ext K)⟩
  have inj : Function.Injective d := fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg (fun z : (B \ { v } : Set V) => z.val) h))
  have n (j : I) (z) (M : z ∈ SimpleGraph.Walk.support (p (d j))) : z ∈ R := fun K =>
    S (d j) ((show z = x from K) ▸ M)
  let q (j : I) := (p (d j)).induce R (n j)
  have m (j : I) {z} (M : z ∈ SimpleGraph.Walk.support (q j)) :
    z.val ∈ SimpleGraph.Walk.support (p (d j)) := by
    exact
      ((congrArg
              (fun w : SimpleGraph.Walk G (a (d j)) (d j).val => SimpleGraph.Walk.support w)
              ((p (d j)).map_induce (n j)).symm).trans
          (SimpleGraph.Walk.support_map ..)) ▸
        List.mem_map.mpr ⟨z, M, rfl⟩
  -- The second missed source allows the reverse linkage to be completed without x.
  have ⟨c, r, hc, U⟩ :=
    ((P.induce_compl_of_subset_sources { x }
          (Set.singleton_subset_iff.mpr O)).linkable_reverse_of_packing_missing_one
      (v := N) (fun j => ⟨_, n j _ (p (d j)).start_mem_support⟩) q (fun j => ha _)
      (by
        intro j
        apply
          (SimpleGraph.Walk.isPath_map_iff_of_injective (f :=
              (SimpleGraph.Embedding.induce (G := G) R).toHom)
              (SimpleGraph.Embedding.induce (G := G) R).injective).mp
        exact ((p (d j)).map_induce (n j)).symm ▸ W _)
      (by
        intro i j L
        exact
          Set.disjoint_left.mpr fun _ h₁ h₂ =>
            Set.disjoint_left.mp (Z (inj.ne L)) (m i h₁) (m j h₂))
      (x := ⟨y, C.symm⟩) T (fun j h => Q _ (m j h)))
  -- In the original graph this linkage still misses x, contradicting freeness.
  let w (b : B) :=
    (r ⟨⟨b.val, fun K => E ((show b.val = x from K) ▸ b.property)⟩, b.property⟩).map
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
            (U (fun e => L (Subtype.ext (congrArg (fun z : Y => z.val.val) e)))) H
            (Subtype.ext K ▸ F))
      ⟨x, O⟩
  have ⟨i, _, hi⟩ := l b hb
  exact i.property hi
open Set

lemma isPath_induce_of_support {u v : V} {R : Set V} {p : SimpleGraph.Walk G u v}
    (a : p.IsPath) (h : ∀ z ∈ SimpleGraph.Walk.support p, z ∈ R) : (p.induce R h).IsPath :=
  (SimpleGraph.Walk.isPath_map_iff_of_injective (f :=
        (SimpleGraph.Embedding.induce (G := G) R).toHom)
        (SimpleGraph.Embedding.induce (G := G) R).injective).mp
    ((p.map_induce h).symm ▸ a)

lemma val_mem_support_of_mem_induce {u v : V} {R : Set V} {p : SimpleGraph.Walk G u v}
    {h : ∀ z ∈ SimpleGraph.Walk.support p, z ∈ R} {z : R}
    (a : z ∈ SimpleGraph.Walk.support (p.induce R h)) : z.val ∈ SimpleGraph.Walk.support p := by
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
  -- Express freeness after deletion in the induced graph H with source and target preimages.
  change IsFree H X Y at t
  let R := (Y \ K)ᶜ
  let Z : Set R := Set.preimage val K
  have F : IsFree (H.induce R) (Set.preimage val X) Z :=
    t.restrict_to_separator
      (by
        intro u hA b hB w hw
        let e : H ↪g G := SimpleGraph.Embedding.induce _
        obtain ⟨z, Q, ht⟩ := r u.val hA b.val hB (w.map e.toHom) (hw.map e.injective)
        obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ Q)
        exact ⟨y, hy, ht⟩)
  have L (a : V) (ha : a ∈ A) : ∃ z : R, z.val.val = a := by
    refine ⟨⟨⟨a, fun h => M (h ▸ ha)⟩, ?_⟩, rfl⟩
    rintro ⟨hb, hn⟩
    have ⟨z, Q, ht⟩ := r a ha a hb .nil Walk.IsPath.nil
    exact hn (List.mem_singleton.mp Q ▸ ht)
  choose pt eqpt using L
  have m (i : T) : x ∉ SimpleGraph.Walk.support (q i) := by
    rw [← (q i).cons_tail_support, List.mem_cons]
    exact fun h => h.elim (fun e => n _ e.symm) (fun h => (hc i).left _ h S)
  have J : x ∉ T := fun h => m _ (q ⟨x, h⟩).end_mem_support
  by_cases ne : Nonempty T
  -- Disjointness confines the deleted vertex to at most one of the paths.
  · obtain ⟨i₀, avoid⟩ : ∃ i₀ : T, ∀ i ≠ i₀, v ∉ SimpleGraph.Walk.support (q i) := by
      by_cases h : ∃ i, v ∈ SimpleGraph.Walk.support (q i)
      · have ⟨i, hi⟩ := h
        exact ⟨i, fun j hj hv => Set.disjoint_left.mp (hd hj) hv hi⟩
      · exact ⟨ne.some, fun i _ hi => h ⟨i, hi⟩⟩
    let l := pt x S
    let f := pt (s i₀) (hs i₀)
    let c : R := if h : ∃ z : R, z.val.val = i₀.val then h.choose else f
    have P : l ≠ f := fun he =>
      n i₀
        ((eqpt _ _).symm.trans ((congrArg (fun z : R => z.val.val) he).symm.trans (eqpt _ _)))
    have D : l ≠ c := by
      dsimp only [c]
      split_ifs with h
      · grind
      · exact P
    let I := (Z \ { c })
    let k (j : I) : T := ⟨_, j.property.left⟩
    have ii : Function.Injective k := fun _ _ he =>
      Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : T => z.val) he)))
    have o (j : I) : k j ≠ i₀ := by
      intro he
      have e : j.val.val.val = i₀.val := congrArg val he
      have C : ∃ z : R, z.val.val = i₀.val := ⟨j.val, e⟩
      apply j.property.right
      -- Membership outside the singleton excludes precisely the lift of this endpoint.
      change j.val = c
      rw [show c = C.choose from dite_eq_left C]
      exact Subtype.ext (Subtype.ext (e.trans C.choose_spec.symm))
    have ins (j : I) (z) (Q : z ∈ SimpleGraph.Walk.support (q _)) : z ∈ U := fun e =>
      avoid _ (o j) (e ▸ Q)
    let w (j : I) := (q (k j)).induce U (ins j)
    have d (j : I) (z) (Q : z ∈ SimpleGraph.Walk.support (w j)) : z ∈ R := by
      have h := val_mem_support_of_mem_induce Q
      rw [← (q (k j)).dropLast_support_concat, List.mem_append] at h
      rcases h with h | h
      · exact fun hn => (hc _).right _ h hn.left
      · exact fun hn => hn.right (show z.val ∈ T from List.mem_singleton.mp h ▸ (k j).property)
    let p (j : I) := (w j).induce R (d j)
    have mem (j : I) {z} (h : z ∈ SimpleGraph.Walk.support (p j)) :=
      val_mem_support_of_mem_induce (val_mem_support_of_mem_induce h)
    -- The remaining packing misses both x and the discarded start, but at most one target.
    apply
      F.not_misses_two_sources_of_packing_except_one c
        (fun j => ⟨_, d j _ (w _).start_mem_support⟩) p (fun j => hs _)
        (fun j => isPath_induce_of_support (isPath_induce_of_support (hp _) _) _)
        (by
          intro i j hij
          exact
            Set.disjoint_left.mpr fun _ h₁ h₂ =>
              Set.disjoint_left.mp (hd (ii.ne hij)) (mem i h₁) (mem j h₂))
        (x := l) (y := f) (show l.val.val ∈ A from eqpt _ _ ▸ S)
        (show f.val.val ∈ A from eqpt _ _ ▸ hs _) P D (show l.val.val ∉ T from eqpt _ _ ▸ J)
    · exact fun j h => m _ (eqpt _ _ ▸ mem j h)
    · exact fun j h =>
        Set.disjoint_left.mp (hd (o j)) (eqpt _ (hs i₀) ▸ mem j h) (q i₀).start_mem_support
  · have hZ (i : Z) := ne ⟨⟨_, i.property⟩⟩
    let a (i : Z) : R := i.val
    let p (i : Z) : (H.induce R).Walk i.val (a i) := .nil
    have ⟨i, _⟩ :=
      F.exists_mem_support_of_reverse_linkage a p (fun i => (hZ i).elim)
        (fun {i} => (hZ i).elim) ⟨_, show (pt x S).val.val ∈ A from eqpt _ _ ▸ S⟩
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
          ((unhinderedAfter_singleton_iff_insert b).mpr hu)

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
    {q : ∀ i : T, SimpleGraph.Walk G (s i) i.val} (j : ∀ i, s i ∈ A) (k : ∀ i, (q i).IsPath)
    (m : (DisjointWalks q))
    (c :
      ∀ a ∈ A,
        ∀ b ∈ B,
          ∀ w : SimpleGraph.Walk G a b, w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ T)
    (i : T) {z} (d : z ∈ SimpleGraph.Walk.support (q i)) : z ∈ roofSet G B T := by
  intro b hb w
  by_cases f : i.val = z
  · exact ⟨z, w.start_mem_support, f ▸ i.property⟩
  let p := (q i).takeUntil z d
  let r := p.append w
  have ⟨x, g, e⟩ := c _ (j i) b hb _ r.toPath.property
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
  have sub (i : K) {v} (m : v ∈ SimpleGraph.Walk.support (q i).val) :
    v ∈ SimpleGraph.Walk.support (p i) := by
    simpa using (p i).reverse.support_toPath_subset_support m
  -- Any earlier encounter with B outside K would give a prefix that misses K.
  let R := (B \ K)ᶜ
  have d (i : K) (z) (l : z ∈ SimpleGraph.Walk.support (q i).val) : z ∈ R := by
    rintro ⟨hb, hn⟩
    have ⟨v, m, r⟩ := g _ (o i) _ hb _ ((q i).property.takeUntil l)
    have f : i.val ≠ z := fun e => hn (e ▸ i.property)
    exact
      Walk.endpoint_notMem_support_takeUntil (q i).property l f
        (Eq.subst (motive := fun y => y ∈ SimpleGraph.Walk.support ((q i).val.takeUntil z l))
          (congrArg val
              (by
                by_contra h
                exact
                  Set.disjoint_left.mp (t h)
                    (sub i ((q i).val.support_takeUntil_subset_support l m))
                    (p ⟨v, r⟩).start_mem_support)).symm
          m)
  -- This avoidance lets us use the restricted linkage in the induced graph.
  let c (i : (val ⁻¹' K : Set R)) : K := ⟨_, i.property⟩
  let w (i) := ((q (c i)).val.induce R (d _)).reverse
  apply isWaveEnd_of_restricted_linkage g
  refine ⟨_, w, fun _ => o _, ?_⟩
  intro i j n
  apply Set.disjoint_left.mpr
  intro v hi u
  exact
    Set.disjoint_left.mp
      (t (fun e => n (Subtype.ext (Subtype.ext (congrArg (fun z : K => z.val) e)))))
      (sub _
        (val_mem_support_of_mem_induce
          (show v ∈ SimpleGraph.Walk.support ((q (c i)).val.induce R (d _)) by
            simpa [w] using hi)))
      (sub _
        (val_mem_support_of_mem_induce
          (show v ∈ SimpleGraph.Walk.support ((q (c j)).val.induce R (d _)) by
            simpa [w] using u)))

open scoped Classical in
lemma IsWave.sources_subset_roof {T : Set V} (d : IsWave G A B T) : A ⊆ roofSet G B T := by
  have ⟨_, _, _, _, _, _, a⟩ := d
  intro u f v c w
  have ⟨z, b, e⟩ := a u f v c _ w.toPath.property
  exact ⟨z, w.support_toPath_subset_support b, e⟩

private lemma exists_disjoint_walks_to_essential_union {T X : Set V} (p : A ⊆ roofSet G B T)
    (R : IsWave G A B X) :
    let J := essential G B (T ∪ X)
    ∃ (t : J → T) (w : ∀ j : J, SimpleGraph.Walk G (t j).val j.val),
      Function.Injective t ∧
        (∀ j z, z ∈ SimpleGraph.Walk.support (w j) → z ∈ roofSet G B T → z = (t j).val) ∧
          DisjointWalks w := by
  have ⟨b, q, hb, W, _, n, s⟩ := R
  let J := essential G B (T ∪ X)
  have a {z} (E : z ∈ J) {S : Set V} (sub : S ⊆ T ∪ X) (roof : z ∈ roofSet G B S) : z ∈ S := by
    have ⟨_, v, M, w, only⟩ := E
    have ⟨y, Q, N⟩ := roof v M w
    exact only y Q (sub N) ▸ N
  have g (j : J) :
    ∃ (t : T) (w : SimpleGraph.Walk G t.val j.val),
      (∀ z ∈ SimpleGraph.Walk.support w, z ∈ roofSet G B T → z = t.val) ∧
        ((∀ z ∈ SimpleGraph.Walk.support w, z = j.val) ∨
          ∃ i : X,
            i.val = j.val ∧ SimpleGraph.Walk.support w ⊆ SimpleGraph.Walk.support (q i)) := by
    by_cases L : j.val ∈ T
    · exact ⟨⟨j.val, L⟩, .nil, by simp, Or.inl (by simp)⟩
    let i : X := ⟨j.val, j.property.left.resolve_left L⟩
    -- Reverse the wave path to locate its first contact with the old roof.
    have ⟨v, M, r, sub, only⟩ := exists_first_hit (q i).reverse (p (hb i))
    have d : j.val ∉ roofSet G B T := fun hr => L (a j.property Set.subset_union_left hr)
    -- Being outside the roof gives a walk to B avoiding T.
    change
      ¬(∀ b ∈ B,
          ∀ w : SimpleGraph.Walk G j.val b, ∃ z ∈ SimpleGraph.Walk.support w, z ∈ T) at d
    push Not at d
    exact
      ⟨⟨v,
          (by
            by_contra I
            have ⟨z, E, w, U⟩ :=
              (show
                ∃ z ∈ B,
                  ∃ w : SimpleGraph.Walk G j.val z, ∀ k ∈ SimpleGraph.Walk.support w, k ∉ T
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
  -- No joining walk can pass through a different essential endpoint.
  choose t w clean Ak using g
  have f (i : J) {z} (E : z ∈ SimpleGraph.Walk.support (w i)) (F : z ∈ J) : z = i.val := by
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
      exact D (Subtype.ext (F.symm.trans (f j K (F ▸ i.property))))
    rcases Ak j with hs | ⟨l, hl, sub'⟩
    · have F := hs _ K
      exact D (Subtype.ext ((f i hi (F ▸ j.property)).symm.trans F))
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
    (O : IsFree G A B) (P : Disjoint T B) (I : F ⊆ T) (x : a.val ∈ F)
    (f : ∀ u ∈ T, ∃ r : SimpleGraph.Walk G a.val u, ∀ z ∈ SimpleGraph.Walk.support r, z ∈ T)
    (only : ∀ z ∈ T, z ∈ A → z = a.val) {K : Set ↥(Fᶜ)}
    (e : IsWave (G.induce Fᶜ) (Set.preimage val A) (Set.preimage val B) K) :
    ∃ s ∈ pathOptions G A B a,
      ∀ z ∈ s, z ∈ T ∨ ∃ h : z ∉ F, ⟨z, h⟩ ∉ roofSet (G.induce Fᶜ) (Set.preimage val B) K := by
  let R := Fᶜ
  have ⟨u, t, y, _, _, l, b, hb, w, H⟩ := O.exists_exit_avoiding_wave P I a.property x e
  have c (z) (C : z ∈ SimpleGraph.Walk.support w) (D : z ∈ R) :
    (⟨z, D⟩ : R) ∉ roofSet (G.induce R) (Set.preimage val B) K := by
    intro k
    let q := w.dropUntil z C
    have j := w.support_dropUntil_subset_support C
    have ⟨v, E, L⟩ :=
      k _ hb
        (q.induce R
          (fun v (E : v ∈ SimpleGraph.Walk.support q) => fun h => (H v (j E)).left (I h)))
    exact (H v.val (j (val_mem_support_of_mem_induce E))).right ⟨v, L, rfl⟩
  have g (z) (C : z ∈ SimpleGraph.Walk.support w) : z ∉ A := by
    intro o
    apply c z C (fun h => (H z C).left (I h))
    have ⟨_, _, _, _, _, _, m⟩ := e
    intro Q J walk
    have ⟨i, hi, L⟩ := m _ o _ J _ walk.toPath.property
    exact ⟨i, walk.support_toPath_subset_support hi, L⟩
  have ⟨r, M⟩ := f u t
  let p := (r.append (w.cons l)).toPath
  have d {z} (C : z ∈ (SimpleGraph.Walk.support p.val).toFinset) :
    z ∈ SimpleGraph.Walk.support r ∨ z ∈ SimpleGraph.Walk.support w := by
    simpa only [SimpleGraph.Walk.support_append, Walk.support_cons, List.tail_cons,
      List.mem_append] using
      (r.append (w.cons l)).support_toPath_subset_support (List.mem_toFinset.mp C)
  refine ⟨_, ⟨b, hb, p.val, p.property, rfl, ?_⟩, ?_⟩
  · grind
  · intro z C
    rcases d C with h | h
    · exact Or.inl (M _ h)
    · have D : z ∉ F := fun E => (H z h).left (I E)
      exact Or.inr ⟨D, c z h D⟩
open Set

/-- Each endpoint indexes one of the disjoint paths starting at sources. -/
structure PathFamily (G : SimpleGraph V) (A : Set V) where
  /-- The endpoints index the paths in the family. -/
  ends : Set V
  /-- Each endpoint determines the starting vertex of its path. -/
  start : ends → V
  /-- Each path runs from the chosen source to the indexing endpoint. -/
  walk : ∀ k, SimpleGraph.Walk G (start k) k.val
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
  refine ⟨a i.left, ?_⟩
  rintro ⟨_, b, hb, p, only⟩
  let r := p.toPath
  have ⟨c, n, k⟩ := i.left b hb r.val
  have j : c ∈ SimpleGraph.Walk.support r.val.reverse := by simpa using n
  let q := r.val.reverse.takeUntil c j
  have ⟨d, m, l⟩ := a (subset_roof k) b hb q.reverse
  have f : d ∈ SimpleGraph.Walk.support q := by simpa using m
  have g :=
    only d
        (p.support_toPath_subset_support
          (by simpa using r.val.reverse.support_takeUntil_subset_support j f))
        l.left ▸
      f
  exact Walk.endpoint_notMem_support_takeUntil r.property.reverse j (fun e => i.right (e ▸ k)) g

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
  let a (j : J) := (SimpleGraph.Walk.support (q j).val).tail
  -- The tail of each new path lies outside the old roof, away from every old path.
  have d (j : J) {z} (m : z ∈ a j) : z ∉ roofSet G B P.ends := by
    intro A
    exact
      (List.nodup_cons.mp
            (by
              rw [show (t j).val :: a j = SimpleGraph.Walk.support (q j).val from
                  (q j).val.cons_tail_support]
              exact (q j).property.support_nodup)).left
        (g j z ((w j).support_toPath_subset_support (List.mem_of_mem_tail m)) A ▸ m)
  let r (j : J) := (P.walk (t j)).append (q j).val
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
                ⟨(P.isPath _).support_nodup, (q j).property.support_nodup.tail, fun _ h _ n e =>
                  b j j h (e ▸ n)⟩)
        disjoint := by
          intro i j ne
          apply Set.disjoint_left.mpr
          intro z hi l
          -- Split both appended supports into their original paths and new tails.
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
  have c := (q j).property.nil_iff_eq.mpr eq.symm
  have y : t j = ⟨z, m⟩ := Subtype.ext eq.symm
  -- At a retained endpoint the new tail is empty, so the old support is unchanged.
  change SimpleGraph.Walk.support (P.walk _) = SimpleGraph.Walk.support (r j)
  rw [o, show a j = [] from by simp [a, Walk.nil_iff_support_eq.mp c], List.append_nil, y]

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
  -- Choose a stage witnessing each essential endpoint of the union.
  let K := essential G B (⋃ i, (P i).ends)
  choose c hit using fun j : K => Set.mem_iUnion.mp j.property.left
  have a (j : K) (m) (t : r (c j) m) : j.val ∈ (P m).ends := by
    have ⟨_, b, hb, p, only⟩ := j.property
    have ⟨v, r, o⟩ := l _ _ t (subset_roof (hit j)) b hb p
    exact only v r (Set.mem_iUnion.mpr ⟨m, o⟩) ▸ o
  let g (j : K) := (P (c j)).walk ⟨j.val, hit j⟩
  -- Agreement on common ends makes the chosen support independent of the stage.
  have eq (j : K) (i) (hi : j.val ∈ (P i).ends) :
    SimpleGraph.Walk.support (g j) = SimpleGraph.Walk.support ((P i).walk ⟨j.val, hi⟩) := by
    rcases total (c j) i with h | h
    · exact f _ _ h _ j.property _ _
    · exact (f _ _ h _ j.property _ _).symm
  let W : PathFamily G (⋃ i, S i) :=
    { ends := K, start := fun j => (P (c j)).start ⟨j.val, hit j⟩, walk := g
      src := fun j => Set.mem_iUnion.mpr ⟨_, (P _).src _⟩, isPath := fun j => (P _).isPath _
      disjoint := by
        intro i j ne
        have ⟨m, mi, mj⟩ := upper (c i) (c j)
        rw [eq i m (a i m mi), eq j m (a j m mj)]
        exact
          (P m).disjoint
            (fun e => ne (Subtype.ext (congrArg (fun z : (P m).ends => z.val) e))) }
  -- The essential endpoints of the union still separate each earlier roof from B.
  have d (i) : roofSet G B (P i).ends ⊆ roofSet G B W.ends := by
    intro z q
    apply roof_subset_roof_essential
    intro b hb p
    have ⟨v, r, o⟩ := q b hb p
    exact ⟨v, r, Set.mem_iUnion.mpr ⟨i, o⟩⟩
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
  let roof (P : F) := roofSet G B P.val.ends
  let R (P Q : F) :=
    roof P ⊆ roof Q ∧ (roof P \ P.val.ends) ⊆ (roof Q \ Q.val.ends) ∧ P.val.AgreesOnEnds Q.val
  have trans {P Q U : F} (h : R P Q) (k : R Q U) : R P U := by
    refine ⟨h.left.trans k.left, h.right.left.trans k.right.left, fun z a b => ?_⟩
    have m := Classical.byContradiction fun n => (k.right.left ⟨h.left (subset_roof a), n⟩).right b
    exact (h.right.right z a m).trans (k.right.right z m b)
  -- The limit family of a nonempty chain supplies an upper bound.
  have bound (c : Set F) (hc : IsChain R c) : ∃ P : F, ∀ Q ∈ c, R Q P := by
    by_cases h : c.Nonempty
    swap
    · exact
        ⟨⟨⟨A, val, fun _ => .nil, fun j => j.property, fun _ => by simp, fun {i j} ne =>
              Set.disjoint_left.mpr fun x a b =>
                ne
                  (Subtype.ext
                    ((List.mem_singleton.mp a).symm.trans (List.mem_singleton.mp b)))⟩,
            subset_roof⟩,
          fun Q q => (h ⟨Q, q⟩).elim⟩
    let r (i j : c) := R i.val j.val
    have total (i j : c) : r i j ∨ r j i := by
      by_cases e : i = j
      · subst j
        exact Or.inl ⟨subset_rfl, subset_rfl, fun _ _ _ => rfl⟩
      · exact hc i.property j.property (fun n => e (Subtype.ext n))
    have ⟨W, cut, rf, agree, _, eq⟩ :=
      PathFamily.exists_limit_family (B := B) (fun i : c => i.val.val) r total
        (fun (i j : c) => by
          exact
            (total i j).elim (fun e => ⟨j, e, ⟨subset_rfl, subset_rfl, fun _ _ _ => rfl⟩⟩)
              (fun e => ⟨i, ⟨subset_rfl, subset_rfl, fun _ _ _ => rfl⟩, e⟩))
        (fun i => i.val.property) (fun _ _ e => e.left) (fun _ _ e z _ => e.right.right z)
    refine
      ⟨⟨⟨W.ends, W.start, W.walk, fun j =>
            Set.iUnion_subset (fun _ => subset_rfl) (W.src j), W.isPath, W.disjoint⟩,
          (Set.subset_iUnion (fun _ : c => A) (⟨_, h.some_mem⟩ : c)).trans cut⟩,
        ?_⟩
    · intro Q q
      let i : c := ⟨Q, q⟩
      refine ⟨rf i, ?_, agree i⟩
      -- Expand the roof difference to check the second inclusion in the chain order.
      change roofSet G B Q.val.ends \ Q.val.ends ⊆ roofSet G B W.ends \ W.ends
      rw [eq]
      exact roof_sdiff_subset_of_essential (eq ▸ rf i)
  have ⟨P, maxi⟩ := exists_maximal_of_chains_bounded (r := R) bound (fun h k => trans h k)
  refine ⟨P.val.ends, P.val.isWaveEnd P.property, fun X w => ?_⟩
  -- Extend the maximal family by an arbitrary wave to compare the two roofs.
  have ⟨N, eq, bd, _⟩ := P.val.exists_extension_to_essential_union P.property w P.property
  have incl {K : Set V} (sub : K ⊆ P.val.ends ∪ X) : roofSet G B K ⊆ roofSet G B N.ends := by
    rw [eq]
    intro z q
    apply roof_subset_roof_essential
    intro b hb p
    have ⟨x, m, k⟩ := q b hb p
    exact ⟨x, m, sub k⟩
  exact
    (incl Set.subset_union_right).trans
      (maxi ⟨N, P.property.trans (incl Set.subset_union_left)⟩
          ⟨incl Set.subset_union_left,
            by
            -- For the extension, the second inclusion again compares roofs with their ends removed.
            change roofSet G B P.val.ends \ P.val.ends ⊆ roofSet G B N.ends \ N.ends
            rw [eq]
            exact roof_sdiff_subset_of_essential (eq ▸ incl Set.subset_union_left), bd⟩).left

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
  ⟨d, fun a ha b hb w avoid => h.right a ha b hb w (fun z hz hn => avoid z hz (c hn))⟩

lemma PathFamily.isWaveEnd_induce_compl {D : Set V} {W : PathFamily G A}
    (c : W.ValidAfter B D) :
    let R := Dᶜ;
    let X : Set R := val ⁻¹' W.ends
    IsWave (G.induce R) (Set.preimage val A) (Set.preimage val B) X ∧
      ∀ z : R, z.val ∈ W.carrier → z ∈ roofSet (G.induce R) (Set.preimage val B) X := by
  -- Avoidance of D lets us induce every family path on the complement.
  let R := Dᶜ
  let X : Set R := val ⁻¹' W.ends
  let b : G.induce R ↪g G := SimpleGraph.Embedding.induce _
  have a (k : W.ends) (z) (h : z ∈ SimpleGraph.Walk.support (W.walk k)) : z ∈ R :=
    Set.disjoint_left.mp c.left ⟨k, h⟩
  let p (k : X) := (W.walk ⟨_, k.property⟩).induce R (a _)
  have path (k : X) : (p k).IsPath := isPath_induce_of_support (W.isPath _) _
  have q : DisjointWalks p := by
    intro i j m
    exact
      Set.disjoint_left.mpr fun _ h₁ h₂ =>
        Set.disjoint_left.mp
          (W.disjoint
            (fun e => m (Subtype.ext (Subtype.ext (congrArg (fun k : W.ends => k.val) e)))))
          (val_mem_support_of_mem_induce h₁) (val_mem_support_of_mem_induce h₂)
  -- Lift each test path back to G to apply the original separation property.
  have f :
    ∀ u ∈ (val ⁻¹' A),
      ∀ v ∈ (val ⁻¹' B),
        ∀ w : (G.induce R).Walk u v, w.IsPath → ∃ z ∈ SimpleGraph.Walk.support w, z ∈ X := by
    intro u x v t w _
    have ⟨z, h, r⟩ :=
      c.right u.val x v.val t (w.map b.toHom)
        (by
          intro z h
          obtain ⟨y, _, rfl⟩ := List.mem_map.mp (SimpleGraph.Walk.support_map .. ▸ h)
          exact y.property)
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
    let j : X := ⟨⟨k.val, a k _ (W.walk k).end_mem_support⟩, k.property⟩
    have ⟨y, o, l⟩ :=
      List.mem_map.mp
        (((congrArg
                (fun w : SimpleGraph.Walk G (W.start k) k.val => SimpleGraph.Walk.support w)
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

/-! ### A countable family of independent edges -/

namespace PaperLib.Menger

-- Each vertical edge is its own component. Both sides and the wave are infinite.
example :
    let G := SimpleGraph.fromRel (fun x y : ℕ × Bool ↦ x.fst = y.fst)
    let A : Set (ℕ × Bool) := {x | x.snd = false}
    let B : Set (ℕ × Bool) := {x | x.snd = true}
    Web.IsFree G A B ∧ Web.HasLinkage G A B ∧ Web.IsWave G A B B ∧
      Compactness.DisjointPathsAndSeparator G A B := by
  intro G A B
  -- A walk cannot leave its component, even if it repeatedly crosses the edge.
  have coord {x y : ℕ × Bool} (w : G.Walk x y) : x.fst = y.fst := by
    induction w with
    | nil => rfl
    | cons h _ ih =>
      simp only [G, SimpleGraph.fromRel_adj] at h
      rcases h with ⟨_, h | h⟩
      · exact h.trans ih
      · exact h.symm.trans ih
  have mark {x y z : ℕ × Bool} (e : G.Adj x y) (h : z ∈ e.toWalk.support) : x.fst = z.fst := by
    rw [e.support_toWalk, List.mem_cons, List.mem_singleton] at h
    rcases h with rfl | rfl
    · rfl
    · exact coord e.toWalk
  -- The same edges give linkages in the two opposite directions.
  have link (c d : Bool) (hne : c ≠ d) :
      Web.HasLinkage G {x | x.snd = c} {x | x.snd = d} := by
    have side (a : {x : ℕ × Bool | x.snd = c}) : a.val.snd = c := a.property
    have adj (a : {x : ℕ × Bool | x.snd = c}) : G.Adj a.val (a.val.fst, d) := by
      simp only [G, SimpleGraph.fromRel_adj]
      exact ⟨fun h ↦ hne ((side a).symm.trans (congrArg Prod.snd h)), Or.inl trivial⟩
    refine ⟨fun a ↦ (a.val.fst, d), fun a ↦ (adj a).toWalk, fun _ ↦ rfl, ?_⟩
    intro i j hij
    apply Set.disjoint_left.mpr
    intro z hi hj
    exact hij (Subtype.ext (Prod.ext ((mark (adj i) hi).trans (mark (adj j) hj).symm)
      ((side i).trans (side j).symm)))
  have e (n : ℕ) : G.Adj (n, false) (n, true) := by simp [G, SimpleGraph.fromRel_adj]
  refine ⟨?_, link false true (by decide), ?_, ?_⟩
  -- Any separating wave must account for each component.
  · intro T b q src _ _ _ cut x hx
    obtain ⟨v, hv, ht⟩ := cut (x.fst, false) rfl (x.fst, true) rfl
      (e x.fst).toWalk (e x.fst).isPath_toWalk
    let t : T := ⟨v, ht⟩
    have hb : (b t).snd = false := src t
    exact ⟨t, Prod.ext ((coord (q t)).trans (mark (e x.fst) hv).symm) (hb.trans (Eq.symm hx))⟩
  · exact Web.isWaveEnd_of_reverse_linkage
      (fun _ _ y hy p _ ↦ ⟨y, p.end_mem_support, hy⟩) (link true false (by decide))
  -- The right endpoints form a separator with exactly one point per path.
  · refine ⟨ℕ, fun n ↦ (n, false), fun n ↦ (n, true), fun n ↦ (e n).toWalk, B,
      fun _ ↦ rfl, fun _ ↦ rfl, fun n ↦ (e n).isPath_toWalk, ?_, ?_, ?_,
      fun _ _ y hy p _ ↦ ⟨y, p.end_mem_support, hy⟩⟩
    · intro i j hij
      exact Set.disjoint_left.mpr fun _ hi hj ↦
        hij ((mark (e i) hi).trans (mark (e j) hj).symm)
    · intro x hx
      refine ⟨x.fst, ?_⟩
      rw [(e x.fst).support_toWalk, List.mem_cons, List.mem_singleton]
      exact Or.inr (Prod.ext rfl hx)
    · intro n
      refine ⟨(n, true), ⟨rfl, (e n).toWalk.end_mem_support⟩, ?_⟩
      rintro z ⟨hz, hp⟩
      exact Prod.ext (mark (e n) hp).symm hz

end PaperLib.Menger

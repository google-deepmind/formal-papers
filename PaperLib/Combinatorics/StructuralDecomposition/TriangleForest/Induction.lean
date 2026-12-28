/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Defs
public import PaperLib.Combinatorics.FrameworkGlobalRigidity.SphereTriangulation

import PaperLib.Combinatorics.FrameworkGlobalRigidity.PlanarSparsity
import PaperLib.Combinatorics.StructuralDecomposition.TriangleForest.Gluing

/-!
# Separating-Triangle Induction for Planar Triangle-Forest Colorings

Thomassen's induction (C. Thomassen, *Decomposing a planar graph into degenerate graphs*,
J. Combin. Theory Ser. B 65 (1995), 305--314, proof of Theorem 4.1) on maximal planar graphs:
every precoloring of a triangle extends to a coloring whose color classes induce
triangle-forests and which satisfies a boundary condition at that triangle, provided the
statement holds for maximal planar graphs on at least five vertices without separating
triangles (the hypothesis `hcore`, proved separately).

Pieces are produced by counting alone: if a triangle `Δ` separates a maximal planar graph `T`,
both sides of the separation (with `Δ` added) are again maximal planar, since the Euler bound
`|E| + 6 ≤ 3|V|` holds on each side and the edge counts add up exactly.
-/

public section

namespace SimpleGraph

universe u

variable {V : Type*}

section Counting

/-- Both ends of `s(u, w)` lie in `S` iff `u` and `w` do. -/
private theorem forall_mem_sym2_mk_iff {S : Set V} {u w : V} :
    (∀ v ∈ s(u, w), v ∈ S) ↔ u ∈ S ∧ w ∈ S := by
  refine ⟨fun h ↦ ⟨h u (Sym2.mem_mk_left u w), h w (Sym2.mem_mk_right u w)⟩, ?_⟩
  rintro ⟨hu, hw⟩ v hv
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hu
  · exact hw

/-- The edges of `G.induce S` are counted by the edges of `G` with both ends in `S`. -/
private theorem ncard_edgeSet_induce (G : SimpleGraph V) (S : Set V) {E : Set (Sym2 V)}
    (hE : ∀ e, e ∈ E ↔ e ∈ G.edgeSet ∧ ∀ v ∈ e, v ∈ S) :
    (G.induce S).edgeSet.ncard = E.ncard := by
  rw [← Set.ncard_image_of_injective (G.induce S).edgeSet
    (Sym2.map.injective Subtype.val_injective)]
  congr 1
  ext e
  rw [hE]
  constructor
  · rintro ⟨e', he', rfl⟩
    induction e' using Sym2.ind with
    | _ u w =>
      rw [Sym2.map_mk, mem_edgeSet, forall_mem_sym2_mk_iff]
      exact ⟨induce_adj.mp ((mem_edgeSet _).mp he'), u.property, w.property⟩
  · induction e using Sym2.ind with
    | _ u w =>
      rintro ⟨he, hS⟩
      rw [forall_mem_sym2_mk_iff] at hS
      exact ⟨s(⟨u, hS.1⟩, ⟨w, hS.2⟩),
        (mem_edgeSet _).mpr (induce_adj.mpr ((mem_edgeSet _).mp he)), Sym2.map_mk _ _ _⟩

/-- Euler's bound `|E| + 6 ≤ 3|V|` on an induced subgraph of a Wagner-planar graph. -/
private theorem ncard_edgeSet_induce_add_six_le [Finite V] {G : SimpleGraph V}
    (hG : G.IsWagnerPlanar) {S : Set V} (hS : 3 ≤ S.ncard) :
    (G.induce S).edgeSet.ncard + 6 ≤ 3 * S.ncard := by
  have := Fintype.ofFinite S
  have hc : Fintype.card S = S.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  have h := (hG.of_isMinor (isMinor_induce G S)).ncard_edgeSet_add_six_le (by rw [hc]; exact hS)
  rwa [hc] at h

end Counting

/-- **Splitting a maximal planar graph along a separating set of three pairwise adjacent
vertices.** If `V = A ∪ B` with `A ∩ B = {a, b, c}` a triangle, both `A \ B` and `B \ A`
nonempty and no edge between them, then both induced sides are maximal planar. -/
theorem IsMaximalPlanarGraph.induce_of_separation [Finite V] {T : SimpleGraph V}
    (hT : T.IsMaximalPlanarGraph) {A B : Set V} {a b c : V}
    (hAB : ∀ v, v ∈ A ∨ v ∈ B) (hinter : ∀ v, v ∈ A → v ∈ B → v = a ∨ v = b ∨ v = c)
    (haA : a ∈ A) (hbA : b ∈ A) (hcA : c ∈ A) (haB : a ∈ B) (hbB : b ∈ B) (hcB : c ∈ B)
    (hab : T.Adj a b) (hbc : T.Adj b c) (hac : T.Adj a c)
    (hsep : ∀ v w, v ∈ A → v ∉ B → w ∈ B → w ∉ A → ¬ T.Adj v w) :
    (T.induce A).IsMaximalPlanarGraph ∧ (T.induce B).IsMaximalPlanarGraph := by
  obtain ⟨-, hK, hE⟩ := isMaximalPlanarGraph_iff.mp hT
  have hW : T.IsWagnerPlanar := isWagnerPlanar_of_not_isTopologicalMinor
    ((isKuratowskiPlanar_iff T).mp hK).1 ((isKuratowskiPlanar_iff T).mp hK).2
  have h3 : ({a, b, c} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨a, b, c, hab.ne, hac.ne, hbc.ne, rfl⟩
  have hsub : ∀ S : Set V, a ∈ S → b ∈ S → c ∈ S → 3 ≤ S.ncard := by
    intro S ha hb hc
    rw [← h3]
    refine Set.ncard_le_ncard (fun v hv ↦ ?_) (Set.toFinite S)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact ha
    · exact hb
    · exact hc
  -- vertices: `|A| + |B| = |V| + 3`
  have hVc : A.ncard + B.ncard = Nat.card V + 3 := by
    have hu : A ∪ B = Set.univ := Set.eq_univ_of_forall hAB
    have hi : A ∩ B = {a, b, c} := by
      ext v
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun h ↦ hinter v h.1 h.2, ?_⟩
      rintro (rfl | rfl | rfl)
      · exact ⟨haA, haB⟩
      · exact ⟨hbA, hbB⟩
      · exact ⟨hcA, hcB⟩
    have := Set.ncard_union_add_ncard_inter A B
    rw [hu, hi, h3, Set.ncard_univ] at this
    omega
  -- edges: `|E(A)| + |E(B)| = |E| + 3`
  obtain ⟨EA, hEA⟩ : ∃ E : Set (Sym2 V), ∀ e, e ∈ E ↔ e ∈ T.edgeSet ∧ ∀ v ∈ e, v ∈ A :=
    ⟨{e | e ∈ T.edgeSet ∧ ∀ v ∈ e, v ∈ A}, fun _ ↦ Iff.rfl⟩
  obtain ⟨EB, hEB⟩ : ∃ E : Set (Sym2 V), ∀ e, e ∈ E ↔ e ∈ T.edgeSet ∧ ∀ v ∈ e, v ∈ B :=
    ⟨{e | e ∈ T.edgeSet ∧ ∀ v ∈ e, v ∈ B}, fun _ ↦ Iff.rfl⟩
  have hEc : EA.ncard + EB.ncard = T.edgeSet.ncard + 3 := by
    have hu : EA ∪ EB = T.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ u w =>
        rw [Set.mem_union, hEA, hEB, forall_mem_sym2_mk_iff, forall_mem_sym2_mk_iff,
          mem_edgeSet]
        refine ⟨fun h ↦ h.elim (·.1) (·.1), fun h ↦ ?_⟩
        by_cases huA : u ∈ A <;> by_cases hwA : w ∈ A
        · exact Or.inl ⟨h, huA, hwA⟩
        · have hwB := (hAB w).resolve_left hwA
          refine Or.inr ⟨h, ?_, hwB⟩
          by_contra huB
          exact hsep u w huA huB hwB hwA h
        · have huB := (hAB u).resolve_left huA
          refine Or.inr ⟨h, huB, ?_⟩
          by_contra hwB
          exact hsep w u hwA hwB huB huA h.symm
        · exact Or.inr ⟨h, (hAB u).resolve_left huA, (hAB w).resolve_left hwA⟩
    have hi : EA ∩ EB = {s(a, b), s(b, c), s(a, c)} := by
      ext e
      induction e using Sym2.ind with
      | _ u w =>
        rw [Set.mem_inter_iff, hEA, hEB, forall_mem_sym2_mk_iff, forall_mem_sym2_mk_iff,
          mem_edgeSet]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        constructor
        · rintro ⟨⟨h, huA, hwA⟩, -, huB, hwB⟩
          have huw : u ≠ w := h.ne
          rcases hinter u huA huB with rfl | rfl | rfl <;>
            rcases hinter w hwA hwB with rfl | rfl | rfl <;>
            first
              | exact absurd rfl huw
              | exact Or.inl rfl
              | exact Or.inl Sym2.eq_swap
              | exact Or.inr (Or.inl rfl)
              | exact Or.inr (Or.inl Sym2.eq_swap)
              | exact Or.inr (Or.inr rfl)
              | exact Or.inr (Or.inr Sym2.eq_swap)
        · have key : ∀ p q, T.Adj p q → p ∈ A → q ∈ A → p ∈ B → q ∈ B → s(u, w) = s(p, q) →
              (T.Adj u w ∧ u ∈ A ∧ w ∈ A) ∧ T.Adj u w ∧ u ∈ B ∧ w ∈ B := by
            intro p q hpq hpA hqA hpB hqB h
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨hpq, hpA, hqA⟩, hpq, hpB, hqB⟩
            · exact ⟨⟨hpq.symm, hqA, hpA⟩, hpq.symm, hqB, hpB⟩
          rintro (h | h | h)
          · exact key a b hab haA hbA haB hbB h
          · exact key b c hbc hbA hcA hbB hcB h
          · exact key a c hac haA hcA haB hcB h
    have h3E : ({s(a, b), s(b, c), s(a, c)} : Set (Sym2 V)).ncard = 3 := by
      refine Set.ncard_eq_three.mpr ⟨_, _, _, ?_, ?_, ?_, rfl⟩
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hab.ne h1
        · exact hac.ne h1
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨-, h1⟩ | ⟨h1, -⟩
        · exact hbc.ne h1
        · exact hac.ne h1
      · intro h
        rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hab.ne h1.symm
        · exact hbc.ne h1
    have hfin : ∀ E : Set (Sym2 V), E ⊆ T.edgeSet → E.Finite :=
      fun E hE ↦ (Set.toFinite _).subset hE
    have := Set.ncard_union_add_ncard_inter EA EB (hfin EA fun e he ↦ ((hEA e).mp he).1)
      (hfin EB fun e he ↦ ((hEB e).mp he).1)
    rw [hu, hi, h3E] at this
    omega
  have hA3 := hsub A haA hbA hcA
  have hB3 := hsub B haB hbB hcB
  have hEulA := ncard_edgeSet_induce_add_six_le hW hA3
  have hEulB := ncard_edgeSet_induce_add_six_le hW hB3
  have hiA := ncard_edgeSet_induce T A hEA
  have hiB := ncard_edgeSet_induce T B hEB
  refine ⟨IsMaximalPlanarGraph.of_isWagnerPlanar ?_ (hW.of_isMinor (isMinor_induce T A)) ?_,
    IsMaximalPlanarGraph.of_isWagnerPlanar ?_ (hW.of_isMinor (isMinor_induce T B)) ?_⟩ <;>
    rw [Nat.card_coe_set_eq] <;> omega

end SimpleGraph

namespace PaperLib.PlanarTriangleForest

open SimpleGraph

universe u

variable {V : Type*}

section Induction

/-- A triangle-forest coloring of `G.induce S`, read in `V`, has triangle-forest color classes
inside `S`. -/
private theorem isTriangleForest_induce_inter {G : SimpleGraph V} {S : Set V} {c' : S → Bool}
    {col : V → Bool} (hcc : ∀ v (hv : v ∈ S), c' ⟨v, hv⟩ = col v)
    (h : IsTFColoring (G.induce S) c') (β : Bool) :
    (G.induce (S ∩ {v | col v = β})).IsTriangleForest :=
  Copy.isTriangleForest
    ⟨⟨fun v ↦ ⟨⟨v.val, v.property.1⟩, (hcc v.val v.property.1).trans v.property.2⟩,
        fun hadj ↦ hadj⟩,
      fun _ _ h' ↦ Subtype.ext (congrArg (fun t ↦ t.val.val) h')⟩ (isTFColoring_iff.mp h β)

/-- The boundary condition of `G.induce S` at a triangle, read in `V`. -/
private theorem TFBoundary.false_of_induce {G : SimpleGraph V} {S : Set V} {c' : S → Bool}
    {col : V → Bool} (hcc : ∀ v (hv : v ∈ S), c' ⟨v, hv⟩ = col v) {p q r : V} {hp : p ∈ S}
    {hq : q ∈ S} {hr : r ∈ S} (h : TFBoundary (G.induce S) c' ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩)
    {w a b : V} (hwS : w ∈ S) (haS : a ∈ S) (hbS : b ∈ S) (hw : w ∉ ({p, q, r} : Set V))
    (ha : a ∈ ({p, q, r} : Set V)) (hb : b ∈ ({p, q, r} : Set V)) (hab : a ≠ b)
    (haw : G.Adj a w) (hwb : G.Adj w b) (hca : col a = col w) (hcb : col b = col w) :
    False := by
  have hmem : ∀ v (hv : v ∈ S), (⟨v, hv⟩ : S) ∈ ({⟨p, hp⟩, ⟨q, hq⟩, ⟨r, hr⟩} : Set S) ↔
      v ∈ ({p, q, r} : Set V) := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Subtype.mk.injEq]
  exact tfBoundary_iff.mp h ⟨w, hwS⟩ ⟨a, haS⟩ ⟨b, hbS⟩ (fun h' ↦ hw ((hmem w hwS).mp h'))
    ((hmem a haS).mpr ha)
    ((hmem b hbS).mpr hb) (fun h' ↦ hab (congrArg Subtype.val h')) (induce_adj.mpr haw)
    (induce_adj.mpr hwb) ((hcc a haS).trans (hca.trans (hcc w hwS).symm))
    ((hcc b hbS).trans (hcb.trans (hcc w hwS).symm))

/-- Two distinct vertices among the vertices `a, b, c` of a triangle are adjacent. -/
private theorem adj_of_mem_triangle {G : SimpleGraph V} {a b c p q : V} (hab : G.Adj a b)
    (hbc : G.Adj b c) (hac : G.Adj a c) (hp : p = a ∨ p = b ∨ p = c)
    (hq : q = a ∨ q = b ∨ q = c) (hpq : p ≠ q) : G.Adj p q := by
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
    first
      | exact absurd rfl hpq
      | exact hab | exact hbc | exact hac
      | exact hab.symm | exact hbc.symm | exact hac.symm

/-- Base case: on at most four vertices, color every vertex outside `{x, y, z}` with a color
used at most once on `{x, y, z}`. -/
private theorem tfExtends_of_card_le_four [Finite V] (T : SimpleGraph V) (hV : Nat.card V ≤ 4)
    (x y z : V) : TFExtends T x y z := by
  classical
  refine tfExtends_iff.mpr fun φ ↦ ?_
  have hkey : ∀ p q r : Bool,
      (p = !(p && q || q && r || p && r) → q = !(p && q || q && r || p && r) → False) ∧
      (q = !(p && q || q && r || p && r) → r = !(p && q || q && r || p && r) → False) ∧
      (p = !(p && q || q && r || p && r) → r = !(p && q || q && r || p && r) → False) := by
    decide
  obtain ⟨m, k1, k2, k3⟩ : ∃ m : Bool, (φ x = m → φ y = m → False) ∧
      (φ y = m → φ z = m → False) ∧ (φ x = m → φ z = m → False) :=
    ⟨_, hkey (φ x) (φ y) (φ z)⟩
  obtain ⟨col, hcol⟩ : ∃ col : V → Bool,
      ∀ v, col v = if v ∈ ({x, y, z} : Set V) then φ v else m := ⟨_, fun _ ↦ rfl⟩
  have hin : ∀ v ∈ ({x, y, z} : Set V), col v = φ v := fun v hv ↦ by rw [hcol, ite_eq_left hv]
  have hout : ∀ v ∉ ({x, y, z} : Set V), col v = m := fun v hv ↦ by rw [hcol, ite_eq_right hv]
  have hx : x ∈ ({x, y, z} : Set V) := by simp
  have hy : y ∈ ({x, y, z} : Set V) := by simp
  have hz : z ∈ ({x, y, z} : Set V) := by simp
  refine ⟨col, hin x hx, hin y hy, hin z hz, isTFColoring_iff.mpr fun β ↦ ?_,
    tfBoundary_iff.mpr ?_⟩
  · apply isTriangleForest_of_card_le_three
    rw [Nat.card_coe_set_eq]
    by_cases hβ : β = m
    · obtain ⟨p, hp, hpm⟩ : ∃ p ∈ ({x, y, z} : Set V), φ p ≠ m := by
        by_contra hcon
        push Not at hcon
        exact k1 (hcon x hx) (hcon y hy)
      have hlt : {v | col v = β} ⊂ Set.univ := by
        refine Set.ssubset_univ_iff.mpr fun h ↦ hpm ?_
        have hp' : p ∈ {v | col v = β} := by
          rw [h]
          exact Set.mem_univ p
        exact (Eq.trans (hin p hp).symm hp').trans hβ
      have := Set.ncard_lt_ncard hlt (Set.toFinite _)
      rw [Set.ncard_univ] at this
      omega
    · have hsub : {v | col v = β} ⊆ ({x, y, z} : Set V) := by
        intro v hv
        by_contra hvn
        exact hβ (Eq.trans (Eq.symm hv) (hout v hvn))
      have h1 := Set.ncard_insert_le x ({y, z} : Set V)
      have h2 := Set.ncard_insert_le y ({z} : Set V)
      rw [Set.ncard_singleton] at h2
      have := Set.ncard_le_ncard hsub (Set.toFinite _)
      omega
  · intro w a b hw ha hb hab _ _ hca hcb
    rw [hout w hw, hin a ha] at hca
    rw [hout w hw, hin b hb] at hcb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    all_goals first
      | exact hab rfl
      | exact k1 hca hcb
      | exact k1 hcb hca
      | exact k2 hca hcb
      | exact k2 hcb hca
      | exact k3 hca hcb
      | exact k3 hcb hca

/-- If `T - D` is disconnected, some component `K` of `T - D` avoids the triangle `{x, y, z}`
and leaves a vertex outside `D ∪ K`. -/
private theorem exists_component_avoiding {T : SimpleGraph V} {D : Set V}
    (hnc : ¬ (T.induce Dᶜ).Preconnected) {x y z : V}
    (hxy : T.Adj x y) (hyz : T.Adj y z) (hxz : T.Adj x z) :
    ∃ K : Set V, (∃ r, r ∈ K) ∧ (∃ s, s ∉ D ∧ s ∉ K) ∧ (∀ w ∈ K, w ∉ D) ∧
      (∀ w w', w ∈ K → w' ∉ D → T.Adj w w' → w' ∈ K) ∧ x ∉ K ∧ y ∉ K ∧ z ∉ K := by
  obtain ⟨u, v, huv⟩ : ∃ u v : (Dᶜ : Set V), ¬ (T.induce Dᶜ).Reachable u v := by
    by_contra h
    push Not at h
    exact hnc h
  obtain ⟨comp, hcomp⟩ : ∃ comp : (Dᶜ : Set V) → Set V, ∀ r w,
      w ∈ comp r ↔ ∃ hw : w ∈ Dᶜ, (T.induce Dᶜ).Reachable r ⟨w, hw⟩ :=
    ⟨fun r ↦ {w | ∃ hw : w ∈ Dᶜ, (T.induce Dᶜ).Reachable r ⟨w, hw⟩}, fun _ _ ↦ Iff.rfl⟩
  have hmem : ∀ r : (Dᶜ : Set V), r.val ∈ comp r :=
    fun r ↦ (hcomp r r.val).mpr ⟨r.property, Reachable.refl _⟩
  have hsub : ∀ r w, w ∈ comp r → w ∉ D := fun r w h ↦ ((hcomp r w).mp h).1
  have hcl : ∀ r w w', w ∈ comp r → w' ∉ D → T.Adj w w' → w' ∈ comp r := by
    intro r w w' hw hw' hadj
    obtain ⟨hwD, hrw⟩ := (hcomp r w).mp hw
    exact (hcomp r w').mpr ⟨hw', hrw.trans (Adj.reachable (induce_adj.mpr hadj))⟩
  have hreach : ∀ r r' w, w ∈ comp r → w ∈ comp r' → (T.induce Dᶜ).Reachable r r' := by
    intro r r' w h h'
    obtain ⟨hw, h1⟩ := (hcomp r w).mp h
    obtain ⟨hw', h2⟩ := (hcomp r' w).mp h'
    exact h1.trans h2.symm
  have hcases : ∀ r r' : (Dᶜ : Set V), ¬ (T.induce Dᶜ).Reachable r r' →
      (∀ p ∈ ({x, y, z} : Set V), p ∉ comp r) →
      ∃ K : Set V, (∃ r, r ∈ K) ∧ (∃ s, s ∉ D ∧ s ∉ K) ∧ (∀ w ∈ K, w ∉ D) ∧
        (∀ w w', w ∈ K → w' ∉ D → T.Adj w w' → w' ∈ K) ∧ x ∉ K ∧ y ∉ K ∧ z ∉ K := by
    intro r r' hrr' hav
    exact ⟨comp r, ⟨r.val, hmem r⟩,
      ⟨r'.val, r'.property, fun h ↦ hrr' (hreach r r' r'.val h (hmem r'))⟩,
      hsub r, hcl r, hav x (by simp), hav y (by simp), hav z (by simp)⟩
  by_cases hc : ∃ p ∈ ({x, y, z} : Set V), p ∈ comp u
  · obtain ⟨p, hp, hpu⟩ := hc
    refine hcases v u (fun h ↦ huv h.symm) fun q hq hqv ↦ ?_
    have hqD := hsub v q hqv
    have hpq : p = q ∨ T.Adj p q := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
      rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
        first
          | exact Or.inl rfl
          | exact Or.inr hxy | exact Or.inr hyz | exact Or.inr hxz
          | exact Or.inr hxy.symm | exact Or.inr hyz.symm | exact Or.inr hxz.symm
    have hqu : q ∈ comp u := by
      rcases hpq with rfl | hadj
      · exact hpu
      · exact hcl u p q hpu hqD hadj
    exact huv (hreach u v q hqu hqv)
  · push Not at hc
    exact hcases u v huv hc

/-- **Splitting step.** If some triangle `{a, b, c}` separates `T`, the statement for `T`
follows from the statement for the two smaller pieces of the separation. -/
private theorem tfExtends_of_isSeparatingTriangle [Finite V] {T : SimpleGraph V}
    (hT : T.IsMaximalPlanarGraph) {x y z a b c : V}
    (hxy : T.Adj x y) (hyz : T.Adj y z) (hxz : T.Adj x z)
    (hs : IsSeparatingTriangle T a b c)
    (hih : ∀ S : Set V, S.ncard < Nat.card V → (T.induce S).IsMaximalPlanarGraph →
      ∀ p q r : V, ∀ (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S), T.Adj p q → T.Adj q r →
        T.Adj p r → TFExtends (T.induce S) ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩) :
    TFExtends T x y z := by
  classical
  obtain ⟨hab, hbc, hac, hnc⟩ := isSeparatingTriangle_iff.mp hs
  obtain ⟨K, ⟨r, hrK⟩, ⟨s, hsD, hsK⟩, hKD, hKcl, hxK, hyK, hzK⟩ :=
    exists_component_avoiding hnc hxy hyz hxz
  have hmD : ∀ v, v ∈ ({a, b, c} : Set V) ↔ v = a ∨ v = b ∨ v = c := fun v ↦ by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨A, hmA⟩ : ∃ A : Set V, ∀ v, v ∈ A ↔ v ∉ K := ⟨Kᶜ, fun _ ↦ Iff.rfl⟩
  obtain ⟨B, hmB⟩ : ∃ B : Set V, ∀ v, v ∈ B ↔ (v = a ∨ v = b ∨ v = c) ∨ v ∈ K :=
    ⟨{v | (v = a ∨ v = b ∨ v = c) ∨ v ∈ K}, fun _ ↦ Iff.rfl⟩
  have hDA : ∀ v, (v = a ∨ v = b ∨ v = c) → v ∈ A :=
    fun v hv ↦ (hmA v).mpr fun hvK ↦ hKD v hvK ((hmD v).mpr hv)
  have hDB : ∀ v, (v = a ∨ v = b ∨ v = c) → v ∈ B := fun v hv ↦ (hmB v).mpr (Or.inl hv)
  have hKB : ∀ v, v ∈ K → v ∈ B := fun v hv ↦ (hmB v).mpr (Or.inr hv)
  have hnA : ∀ v, v ∉ A → v ∈ K := fun v hv ↦ by
    by_contra hvK
    exact hv ((hmA v).mpr hvK)
  have hAB : ∀ v, v ∈ A ∨ v ∈ B := fun v ↦ by
    by_cases hvK : v ∈ K
    · exact Or.inr (hKB v hvK)
    · exact Or.inl ((hmA v).mpr hvK)
  have hinter : ∀ v, v ∈ A → v ∈ B → v = a ∨ v = b ∨ v = c := fun v hvA hvB ↦
    ((hmB v).mp hvB).resolve_right ((hmA v).mp hvA)
  have hsepAB : ∀ v w, v ∈ A → v ∉ B → w ∈ B → w ∉ A → ¬ T.Adj v w := by
    intro v w _ hvB _ hwA hvw
    have hvD : v ∉ ({a, b, c} : Set V) := fun h ↦ hvB (hDB v ((hmD v).mp h))
    exact hvB (hKB v (hKcl w v (hnA w hwA) hvD hvw.symm))
  have haA := hDA a (Or.inl rfl)
  have hbA := hDA b (Or.inr (Or.inl rfl))
  have hcA := hDA c (Or.inr (Or.inr rfl))
  have haB := hDB a (Or.inl rfl)
  have hbB := hDB b (Or.inr (Or.inl rfl))
  have hcB := hDB c (Or.inr (Or.inr rfl))
  have hsB : s ∉ B := fun h ↦ ((hmB s).mp h).elim (fun h' ↦ hsD ((hmD s).mpr h')) hsK
  have hrA : r ∉ A := fun h ↦ (hmA r).mp h hrK
  obtain ⟨hTA, hTB⟩ := IsMaximalPlanarGraph.induce_of_separation hT hAB hinter haA hbA hcA haB
    hbB hcB hab hbc hac hsepAB
  have hlt : ∀ S : Set V, ∀ t, t ∉ S → S.ncard < Nat.card V := by
    intro S t ht
    rw [← Set.ncard_univ]
    refine Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦ ht ?_) (Set.toFinite _)
    rw [h]
    exact Set.mem_univ t
  have hxA := (hmA x).mpr hxK
  have hyA := (hmA y).mpr hyK
  have hzA := (hmA z).mpr hzK
  refine tfExtends_iff.mpr fun φ ↦ ?_
  obtain ⟨cA, hcAx, hcAy, hcAz, hcATF, hcABd⟩ :=
    tfExtends_iff.mp (hih A (hlt A r hrA) hTA x y z hxA hyA hzA hxy hyz hxz) (fun v ↦ φ v.val)
  obtain ⟨cA', hcA'⟩ : ∃ f : V → Bool, ∀ v (hv : v ∈ A), f v = cA ⟨v, hv⟩ :=
    ⟨fun v ↦ if hv : v ∈ A then cA ⟨v, hv⟩ else false, fun v hv ↦ dite_eq_left hv⟩
  obtain ⟨cB, hcBa, hcBb, hcBc, hcBTF, hcBBd⟩ :=
    tfExtends_iff.mp (hih B (hlt B s hsB) hTB a b c haB hbB hcB hab hbc hac) (fun v ↦ cA' v.val)
  obtain ⟨col, hcol⟩ : ∃ col : V → Bool, ∀ v, col v =
      if hv : v ∈ K then cB ⟨v, hKB v hv⟩ else cA ⟨v, (hmA v).mpr hv⟩ := ⟨_, fun _ ↦ rfl⟩
  have hcolA : ∀ v (hv : v ∈ A), cA ⟨v, hv⟩ = col v := by
    intro v hv
    rw [hcol v, dite_eq_right ((hmA v).mp hv)]
  have hcolB : ∀ v (hv : v ∈ B), cB ⟨v, hv⟩ = col v := by
    intro v hv
    rw [hcol v]
    by_cases hvK : v ∈ K
    · rw [dite_eq_left hvK]
    · rw [dite_eq_right hvK]
      rcases ((hmB v).mp hv).resolve_right hvK with rfl | rfl | rfl
      · exact hcBa.trans (hcA' _ _)
      · exact hcBb.trans (hcA' _ _)
      · exact hcBc.trans (hcA' _ _)
  have hxyz : ∀ v ∈ ({x, y, z} : Set V), v ∈ A := by
    intro v hv
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
    rcases hv with rfl | rfl | rfl
    · exact hxA
    · exact hyA
    · exact hzA
  refine ⟨col, (hcolA x hxA).symm.trans hcAx, (hcolA y hyA).symm.trans hcAy,
    (hcolA z hzA).symm.trans hcAz, isTFColoring_iff.mpr fun β ↦ ?_, tfBoundary_iff.mpr ?_⟩
  · refine isTriangleForest_induce_of_separation hAB hsepAB ?_
      (isTriangleForest_induce_inter hcolA hcATF β)
      (isTriangleForest_induce_inter hcolB hcBTF β) ?_
    · intro p q hpA hpB hqA hqB hpq
      exact adj_of_mem_triangle hab hbc hac (hinter p hpA hpB) (hinter q hqA hqB) hpq
    · intro p q w hpA hpB hpS hqA hqB hqS hpq hwB hwA hwS hpw hwq
      exact TFBoundary.false_of_induce hcolB hcBBd hwB hpB hqB (hKD w (hnA w hwA))
        ((hmD p).mpr (hinter p hpA hpB)) ((hmD q).mpr (hinter q hqA hqB)) hpq hpw hwq
        (Eq.trans hpS (Eq.symm hwS)) (Eq.trans hqS (Eq.symm hwS))
  · intro w p q hw hp hq hpq hpw hwq hcp hcq
    have hpA := hxyz p hp
    have hqA := hxyz q hq
    by_cases hwK : w ∈ K
    · have hpD : p ∈ ({a, b, c} : Set V) := by
        by_contra hpD
        exact (hmA p).mp hpA (hKcl w p hwK hpD hpw.symm)
      have hqD : q ∈ ({a, b, c} : Set V) := by
        by_contra hqD
        exact (hmA q).mp hqA (hKcl w q hwK hqD hwq)
      exact TFBoundary.false_of_induce hcolB hcBBd (hKB w hwK) (hDB p ((hmD p).mp hpD))
        (hDB q ((hmD q).mp hqD)) (hKD w hwK) hpD hqD hpq hpw hwq hcp hcq
    · exact TFBoundary.false_of_induce hcolA hcABd ((hmA w).mpr hwK) hpA hqA hw hp hq hpq hpw
        hwq hcp hcq

/-- Strong induction on the number of vertices. -/
private theorem tfExtends_aux
    (hcore : ∀ {W : Type u} [Fintype W] [DecidableEq W] (T : SimpleGraph W) (x y z : W),
      T.IsMaximalPlanarGraph → 5 ≤ Fintype.card W →
      T.Adj x y → T.Adj y z → T.Adj x z →
      (∀ a b c : W, ¬ IsSeparatingTriangle T a b c) → TFExtends T x y z)
    (n : ℕ) : ∀ {V : Type u} [Finite V] (T : SimpleGraph V), Nat.card V = n →
      T.IsMaximalPlanarGraph → ∀ {x y z : V}, T.Adj x y → T.Adj y z → T.Adj x z →
      TFExtends T x y z := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro V _ T hn hT x y z hxy hyz hxz
    by_cases h4 : n ≤ 4
    · exact tfExtends_of_card_le_four T (by omega) x y z
    by_cases hsep : ∃ a b c : V, IsSeparatingTriangle T a b c
    · obtain ⟨a, b, c, hs⟩ := hsep
      refine tfExtends_of_isSeparatingTriangle hT hxy hyz hxz hs ?_
      intro S hS hTS p q r hp hq hr hpq hqr hpr
      have hpq' : (T.induce S).Adj ⟨p, hp⟩ ⟨q, hq⟩ := induce_adj.mpr hpq
      have hqr' : (T.induce S).Adj ⟨q, hq⟩ ⟨r, hr⟩ := induce_adj.mpr hqr
      have hpr' : (T.induce S).Adj ⟨p, hp⟩ ⟨r, hr⟩ := induce_adj.mpr hpr
      exact ih S.ncard (by omega) (T.induce S) (Nat.card_coe_set_eq S) hTS hpq' hqr' hpr'
    · push Not at hsep
      let := Fintype.ofFinite V
      classical
      exact hcore T x y z hT (by rw [← Nat.card_eq_fintype_card]; omega) hxy hyz hxz hsep

end Induction

/-- **Thomassen's separating-triangle induction.** Given the statement for maximal planar graphs
on at least five vertices without separating triangles, every precoloring of any triangle of a
maximal planar graph extends to a triangle-forest coloring with the boundary condition. -/
theorem tfExtends_of_isMaximalPlanarGraph
    (hcore : ∀ {W : Type u} [Fintype W] [DecidableEq W] (T : SimpleGraph W) (x y z : W),
      T.IsMaximalPlanarGraph → 5 ≤ Fintype.card W →
      T.Adj x y → T.Adj y z → T.Adj x z →
      (∀ a b c : W, ¬ IsSeparatingTriangle T a b c) → TFExtends T x y z)
    {V : Type u} [Finite V] (T : SimpleGraph V) (hT : T.IsMaximalPlanarGraph)
    {x y z : V} (hxy : T.Adj x y) (hyz : T.Adj y z) (hxz : T.Adj x z) :
    TFExtends T x y z :=
  tfExtends_aux hcore (Nat.card V) T rfl hT hxy hyz hxz

end PaperLib.PlanarTriangleForest

module

public import PaperLib.Combinatorics.GraphMinor.PlanarClosedWalk.BlockDecomp

/-!
# Proper 2-Separations, Crossing Theory, and the Degree-2 Theorem

This module develops the (under standard Lean axioms) separation theory for arbitrary (possibly
infinite)
2-vertex-connected simple graphs needed for the canonical Tutte tree decomposition:

1. **Proper 2-separations (`IsProperTwoSep`)** and automatic tightness in 2-vertex-connected
   graphs (`IsVertexConnected.isTightSeparation_of_isProperTwoSep`).
2. **Separation order and nestedness (`SepLE`, `SepNested`)** together with corner separations.
3. **Exact crossing criterion** for proper 2-separations in 2-vertex-connected graphs:
   - Separators of crossing 2-separations are either disjoint or equal (`|S ∩ T| = 1` always
     forces nestedness).
   - If `G - S` has at least `3` components, every single-component separation `(K ∪ S, Kᶜ)` is
     totally nested with all proper 2-separations of `G`.
   - Crossing 2-separations with disjoint separators split each other's separators `1 + 1`, have
     non-adjacent separator vertices, and have connected strict sides.
4. **Degree-2 Theorem (`finite_of_forall_properTwoSep_crossed`)**: any 2-vertex-connected graph on
   at least `4` vertices that has a proper 2-separation and in which every proper 2-separation is
   crossed is necessarily finite (a cycle).
-/

@[expose] public section

namespace SimpleGraph

universe u

section ProperTwoSeparations

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- `(A, B)` is a *proper 2-separation* of `G` if it is a graph separation whose separator
`A ∩ B` has cardinality `2` and whose strict sides `A \ B` and `B \ A` are both nonempty. -/
def IsProperTwoSep (G : SimpleGraph V) (A B : Set V) : Prop :=
  G.IsSeparation A B ∧ (A ∩ B).encard = 2 ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty

/-- Unfolding lemma for `SimpleGraph.IsProperTwoSep`. -/
@[simp] lemma isProperTwoSep_iff {A B : Set V} :
    G.IsProperTwoSep A B ↔
      G.IsSeparation A B ∧ (A ∩ B).encard = 2 ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty :=
  Iff.rfl

/-- Symmetry of proper 2-separations. -/
theorem IsProperTwoSep.symm {A B : Set V} (h : G.IsProperTwoSep A B) :
    G.IsProperTwoSep B A :=
  ⟨h.1.symm, Set.inter_comm A B ▸ h.2.1, h.2.2.2, h.2.2.1⟩

/-- The separator of a proper 2-separation consists of two distinct vertices. -/
theorem IsProperTwoSep.exists_pair_inter {A B : Set V} (h : G.IsProperTwoSep A B) :
    ∃ u v : V, u ≠ v ∧ A ∩ B = {u, v} :=
  Set.encard_eq_two.mp h.2.1

/-- The separator of a proper 2-separation is finite. -/
theorem IsProperTwoSep.inter_finite {A B : Set V} (h : G.IsProperTwoSep A B) :
    (A ∩ B).Finite :=
  Set.finite_of_encard_eq_coe h.2.1

/-- Graph isomorphisms preserve proper 2-separations. -/
theorem Iso.isProperTwoSep_image (e : G ≃g H) {A B : Set V} (h : G.IsProperTwoSep A B) :
    H.IsProperTwoSep (e '' A) (e '' B) := by
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← Set.image_union, h.1.1, Set.image_univ_of_surjective e.surjective]
  · intro x hx y hy hadj
    rw [← Set.image_sdiff e.injective] at hx hy
    obtain ⟨u, hu, rfl⟩ := hx
    obtain ⟨v, hv, rfl⟩ := hy
    exact h.1.2 hu hv ((e.map_adj_iff).mp hadj)
  · rw [← Set.image_inter e.injective, e.injective.injOn.encard_image]
    exact h.2.1
  · rw [← Set.image_sdiff e.injective]
    exact h.2.2.1.image e
  · rw [← Set.image_sdiff e.injective]
    exact h.2.2.2.image e

/-- In a separation `(A, B)`, any vertex of `A \ B` has its entire component in `G - (A ∩ B)`
contained in `A \ B`. -/
theorem IsSeparation.componentCompl_subset_diff_left {A B : Set V} (h : G.IsSeparation A B)
    {x : V} (hx : x ∈ A \ B) :
    (G.componentComplMk (show x ∉ A ∩ B from fun hm ↦ hx.2 hm.2)).supp ⊆ A \ B := by
  intro y hy
  obtain ⟨hy_notS, hyeq⟩ := ComponentCompl.mem_supp_iff.mp hy
  obtain ⟨p⟩ := ConnectedComponent.exact hyeq
  let ι : G.induce (A ∩ B)ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
  by_cases hyB : y ∈ B
  · obtain ⟨z, hz_supp, hz_S⟩ :=
      h.exists_mem_inter_of_walk hx.1 hyB ((p.reverse.map ι).copy rfl rfl)
    rw [Walk.support_copy, Walk.support_map] at hz_supp
    obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz_supp
    exact (z'.property hz_S).elim
  · have hyA : y ∈ A := (show y ∈ A ∪ B from h.1.symm ▸ Set.mem_univ y).resolve_right hyB
    exact ⟨hyA, hyB⟩

/-- In a 2-vertex-connected graph, no separation with separator of size at most `1` has both
strict sides nonempty. -/
theorem IsVertexConnected.not_proper_sep_of_encard_le_one (h2 : G.IsVertexConnected 2)
    {A B : Set V} (hsep : G.IsSeparation A B) (hcard : (A ∩ B).encard ≤ 1)
    (hA : (A \ B).Nonempty) (hB : (B \ A).Nonempty) : False := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB
  have hlt : (A ∩ B).encard < 2 := hcard.trans_lt (by decide)
  have haS : a ∉ A ∩ B := fun hm ↦ ha.2 hm.2
  have hbS : b ∉ A ∩ B := fun hm ↦ hb.2 hm.1
  obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp ((isVertexConnected_def.mp h2).2 a b)
    hlt haS hbS
  obtain ⟨z, hz_supp, hz_S⟩ := hsep.exists_mem_inter_of_walk ha.1 hb.1 p
  exact hp z hz_supp hz_S

/-- In a 2-vertex-connected graph, every connected component of `G - S` for a 2-element set `S`
contains a neighbor of each vertex of `S`. -/
theorem IsVertexConnected.componentCompl_has_adj_of_encard_eq_two (h2 : G.IsVertexConnected 2)
    {S : Set V} (hS : S.encard = 2) (C : G.ComponentCompl S) {s : V} (hs : s ∈ S) :
    ∃ u ∈ C.supp, G.Adj s u := by
  obtain ⟨u, v, huv, hSeq⟩ := Set.encard_eq_two.mp hS
  have haux : ∀ {x y : V}, x ≠ y → S = {x, y} → ∃ z ∈ C.supp, G.Adj x z := by
    intro x y hxy hSxy
    obtain ⟨a, ha⟩ := C.nonempty
    have ha_notS : a ∉ S := (ComponentCompl.mem_supp_iff.mp ha).1
    have hlt : ({y} : Set V).encard < 2 := by rw [Set.encard_singleton]; decide
    have hay : a ∉ ({y} : Set V) := fun hm ↦ ha_notS (hSxy ▸ Set.mem_insert_of_mem x hm)
    have hxy' : x ∉ ({y} : Set V) := fun hm ↦ hxy (Set.mem_singleton_iff.mp hm)
    obtain ⟨p, hp⟩ := isVertexReachable_iff_exists_walk.mp ((isVertexConnected_def.mp h2).2 a x)
      hlt hay hxy'
    have hwalk : ∀ {c d : V} (q : G.Walk c d), d = x → (∀ z ∈ q.support, z ≠ y) →
        c ∈ C.supp → ∃ z ∈ C.supp, G.Adj x z := by
      intro c d q
      induction q with
      | nil =>
        intro hd _ hc
        subst hd
        exact ((ComponentCompl.mem_supp_iff.mp hc).1 (hSxy ▸ Set.mem_insert _ {y})).elim
      | @cons c w d hcw q' ih =>
        intro hd hq hc
        by_cases hwx : w = x
        · subst hwx
          exact ⟨c, hc, hcw.symm⟩
        · have hwy : w ≠ y := hq w (by simp)
          have hw_notS : w ∉ S := by
            rw [hSxy]
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
            exact ⟨hwx, hwy⟩
          have hc_notS : c ∉ S := (ComponentCompl.mem_supp_iff.mp hc).1
          have hadj' : (G.induce Sᶜ).Adj ⟨c, hc_notS⟩ ⟨w, hw_notS⟩ := hcw
          have hwC : w ∈ C.supp := ComponentCompl.mem_supp_iff.mpr
            ⟨hw_notS, (ConnectedComponent.sound hadj'.symm.reachable).trans
              (ComponentCompl.mem_supp_iff.mp hc).2⟩
          exact ih hd (fun z hz ↦ hq z (List.mem_cons_of_mem _ hz)) hwC
    exact hwalk p rfl (fun z hz hzy ↦ hp z hz (Set.mem_singleton_iff.mpr hzy)) ha
  have hsm : s = u ∨ s = v := by simpa [hSeq] using hs
  rcases hsm with rfl | rfl
  · exact haux huv hSeq
  · exact haux huv.symm (hSeq.trans (Set.pair_comm u s))

/-- Every proper 2-separation of a 2-vertex-connected graph is automatically tight. -/
theorem IsVertexConnected.isTightSeparation_of_isProperTwoSep (h2 : G.IsVertexConnected 2)
    {A B : Set V} (h : G.IsProperTwoSep A B) : G.IsTightSeparation A B := by
  obtain ⟨a, ha⟩ := h.2.2.1
  obtain ⟨b, hb⟩ := h.2.2.2
  have haS : a ∉ A ∩ B := fun hm ↦ ha.2 hm.2
  have hbS : b ∉ A ∩ B := fun hm ↦ hb.2 hm.1
  let C₁ : G.ComponentCompl (A ∩ B) := G.componentComplMk haS
  let C₂ : G.ComponentCompl (A ∩ B) := G.componentComplMk hbS
  refine ⟨h.1, C₁, C₂, h.1.componentCompl_subset_diff_left ha, ?_, ?_, ?_⟩
  · have hsub := h.1.symm.componentCompl_subset_diff_left hb
    let φ : G.induce (A ∩ B)ᶜ →g G.induce (B ∩ A)ᶜ :=
      { toFun := fun z ↦ ⟨z.val, Set.inter_comm A B ▸ z.property⟩, map_rel' := id }
    intro x hx
    have hx' : x ∈ (G.componentComplMk (show b ∉ B ∩ A from Set.inter_comm A B ▸ hbS)).supp := by
      have hm := ComponentCompl.mem_supp_iff.mp hx
      refine ComponentCompl.mem_supp_iff.mpr ⟨Set.inter_comm A B ▸ hm.1, ?_⟩
      obtain ⟨p⟩ := ConnectedComponent.exact hm.2
      exact ConnectedComponent.sound ⟨p.map φ⟩
    exact hsub hx'
  · intro s hs
    exact h2.componentCompl_has_adj_of_encard_eq_two h.2.1 C₁ hs
  · intro s hs
    exact h2.componentCompl_has_adj_of_encard_eq_two h.2.1 C₂ hs

end ProperTwoSeparations

section SeparationOrder

variable {V : Type*} {G : SimpleGraph V}

/-- The standard partial order on oriented graph separations: `(A, B) ≤ (C, D)` iff
`A ⊆ C` and `D ⊆ B`. -/
def SepLE (s₁ s₂ : Set V × Set V) : Prop :=
  s₁.1 ⊆ s₂.1 ∧ s₂.2 ⊆ s₁.2

/-- Unfolding lemma for `SimpleGraph.SepLE`. -/
@[simp] lemma sepLE_iff {s₁ s₂ : Set V × Set V} :
    SepLE s₁ s₂ ↔ s₁.1 ⊆ s₂.1 ∧ s₂.2 ⊆ s₁.2 := Iff.rfl

/-- Reflexivity of `SepLE`. -/
theorem SepLE.refl (s : Set V × Set V) : SepLE s s := ⟨Set.Subset.rfl, Set.Subset.rfl⟩

/-- Antisymmetry of `SepLE`. -/
theorem SepLE.antisymm {s₁ s₂ : Set V × Set V} (h₁ : SepLE s₁ s₂) (h₂ : SepLE s₂ s₁) :
    s₁ = s₂ :=
  Prod.ext (Set.Subset.antisymm h₁.1 h₂.1) (Set.Subset.antisymm h₂.2 h₁.2)

/-- Transitivity of `SepLE`. -/
theorem SepLE.trans {s₁ s₂ s₃ : Set V × Set V} (h₁ : SepLE s₁ s₂) (h₂ : SepLE s₂ s₃) :
    SepLE s₁ s₃ :=
  ⟨h₁.1.trans h₂.1, h₂.2.trans h₁.2⟩

/-- Reversing orientations reverses `SepLE`. -/
theorem SepLE.swap {s₁ s₂ : Set V × Set V} (h : SepLE s₁ s₂) : SepLE s₂.swap s₁.swap :=
  ⟨h.2, h.1⟩

/-- Equivalence characterization of `SepLE` on swapped pairs. -/
lemma sepLE_swap_iff {s₁ s₂ : Set V × Set V} :
    SepLE s₁.swap s₂.swap ↔ SepLE s₂ s₁ :=
  ⟨fun h ↦ ⟨h.2, h.1⟩, fun h ↦ ⟨h.2, h.1⟩⟩

/-- Two oriented separations are *nested* if some orientation of the first is `≤` some
orientation of the second. -/
def SepNested (s₁ s₂ : Set V × Set V) : Prop :=
  SepLE s₁ s₂ ∨ SepLE s₁ s₂.swap ∨ SepLE s₁.swap s₂ ∨ SepLE s₁.swap s₂.swap

/-- Unfolding lemma for `SimpleGraph.SepNested`. -/
@[simp] lemma sepNested_iff {s₁ s₂ : Set V × Set V} :
    SepNested s₁ s₂ ↔
      SepLE s₁ s₂ ∨ SepLE s₁ s₂.swap ∨ SepLE s₁.swap s₂ ∨ SepLE s₁.swap s₂.swap := Iff.rfl

/-- Reflexivity of `SepNested`. -/
theorem SepNested.refl (s : Set V × Set V) : SepNested s s := Or.inl (SepLE.refl s)

/-- Symmetry of `SepNested`. -/
theorem SepNested.symm {s₁ s₂ : Set V × Set V} (h : SepNested s₁ s₂) : SepNested s₂ s₁ := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inr h.swap))
  · exact Or.inr (Or.inl (by simpa using h.swap))
  · exact Or.inr (Or.inr (Or.inl (by simpa using h.swap)))
  · exact Or.inl (by simpa using h.swap)

/-- Swapping the left separation preserves `SepNested`. -/
theorem SepNested.swap_left {s₁ s₂ : Set V × Set V} (h : SepNested s₁ s₂) :
    SepNested s₁.swap s₂ := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl (by simpa using h)))
  · exact Or.inr (Or.inr (Or.inr (by simpa using h)))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

/-- Swapping the right separation preserves `SepNested`. -/
theorem SepNested.swap_right {s₁ s₂ : Set V × Set V} (h : SepNested s₁ s₂) :
    SepNested s₁ s₂.swap :=
  (h.symm.swap_left).symm

/-- Equivalence for swapping the left argument of `SepNested`. -/
lemma sepNested_swap_left_iff {s₁ s₂ : Set V × Set V} :
    SepNested s₁.swap s₂ ↔ SepNested s₁ s₂ :=
  ⟨fun h ↦ by simpa using h.swap_left, SepNested.swap_left⟩

/-- Equivalence for swapping the right argument of `SepNested`. -/
lemma sepNested_swap_right_iff {s₁ s₂ : Set V × Set V} :
    SepNested s₁ s₂.swap ↔ SepNested s₁ s₂ :=
  ⟨fun h ↦ by simpa using h.swap_right, SepNested.swap_right⟩

/-- Corner separation: if `(A, B)` and `(C, D)` are separations of `G`, then `(A ∩ C, B ∪ D)`
is also a separation of `G`. -/
theorem IsSeparation.corner {A B C D : Set V}
    (h1 : G.IsSeparation A B) (h2 : G.IsSeparation C D) :
    G.IsSeparation (A ∩ C) (B ∪ D) := by
  refine ⟨?_, ?_⟩
  · ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_univ, iff_true]
    have hx1 : x ∈ A ∨ x ∈ B := Set.mem_union _ _ _ |>.mp (h1.1.symm ▸ Set.mem_univ x)
    have hx2 : x ∈ C ∨ x ∈ D := Set.mem_union _ _ _ |>.mp (h2.1.symm ▸ Set.mem_univ x)
    tauto
  · intro u hu v hv hadj
    have huA : u ∈ A \ B := ⟨hu.1.1, fun h ↦ hu.2 (Or.inl h)⟩
    have huC : u ∈ C \ D := ⟨hu.1.2, fun h ↦ hu.2 (Or.inr h)⟩
    rcases hv.1 with hvB | hvD
    · by_cases hvA : v ∈ A
      · have hvC : v ∉ C := fun h ↦ hv.2 ⟨hvA, h⟩
        have hvD : v ∈ D :=
          (Set.mem_union _ _ _ |>.mp (h2.1.symm ▸ Set.mem_univ v)).resolve_left hvC
        exact h2.2 huC ⟨hvD, hvC⟩ hadj
      · exact h1.2 huA ⟨hvB, hvA⟩ hadj
    · by_cases hvC : v ∈ C
      · have hvA : v ∉ A := fun h ↦ hv.2 ⟨h, hvC⟩
        have hvB : v ∈ B :=
          (Set.mem_union _ _ _ |>.mp (h1.1.symm ▸ Set.mem_univ v)).resolve_left hvA
        exact h1.2 huA ⟨hvB, hvA⟩ hadj
      · exact h2.2 huC ⟨hvD, hvC⟩ hadj

/-- Exact decomposition of the separator of the corner `(A ∩ C, B ∪ D)` into three pieces. -/
theorem corner_inter_eq (A B C D : Set V) :
    (A ∩ C) ∩ (B ∪ D) =
      ((A ∩ B) ∩ (C \ D)) ∪ ((A ∩ B) ∩ (C ∩ D)) ∪ ((C ∩ D) ∩ (A \ B)) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_sdiff]
  tauto

/-- Exact identity for the left strict side of the corner `(A ∩ C, B ∪ D)`. -/
theorem corner_diff_left_eq (A B C D : Set V) :
    (A ∩ C) \ (B ∪ D) = (A \ B) ∩ (C \ D) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union, not_or]
  tauto

/-- For separations `(A, B)` and `(C, D)`, `SepLE (A, B) (C, D)` holds iff the `(A \ B) ∩ (D \ C)`
quadrant and its two adjacent separator pieces are all empty. -/
theorem IsSeparation.sepLE_iff_quadrant_empty {A B C D : Set V}
    (h1 : G.IsSeparation A B) (h2 : G.IsSeparation C D) :
    SepLE (A, B) (C, D) ↔
      (A \ B) ∩ (D \ C) = ∅ ∧ (A ∩ B) ∩ (D \ C) = ∅ ∧ (C ∩ D) ∩ (A \ B) = ∅ := by
  constructor
  · rintro ⟨hAC, hDB⟩
    refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
      simp only [Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    · rintro ⟨⟨hxA, -⟩, -, hxC⟩; exact hxC (hAC hxA)
    · rintro ⟨⟨hxA, -⟩, -, hxC⟩; exact hxC (hAC hxA)
    · rintro ⟨⟨-, hxD⟩, -, hxB⟩; exact hxB (hDB hxD)
  · rintro ⟨hQ, hSD, hTA⟩
    refine ⟨fun x hxA ↦ ?_, fun x hxD ↦ ?_⟩
    · by_contra hxC
      have hxD : x ∈ D :=
        (Set.mem_union _ _ _ |>.mp (h2.1.symm ▸ Set.mem_univ x)).resolve_left hxC
      by_cases hxB : x ∈ B
      · exact Set.eq_empty_iff_forall_notMem.mp hSD x ⟨⟨hxA, hxB⟩, ⟨hxD, hxC⟩⟩
      · exact Set.eq_empty_iff_forall_notMem.mp hQ x ⟨⟨hxA, hxB⟩, ⟨hxD, hxC⟩⟩
    · by_contra hxB
      have hxA : x ∈ A :=
        (Set.mem_union _ _ _ |>.mp (h1.1.symm ▸ Set.mem_univ x)).resolve_right hxB
      by_cases hxC : x ∈ C
      · exact Set.eq_empty_iff_forall_notMem.mp hTA x ⟨⟨hxC, hxD⟩, ⟨hxA, hxB⟩⟩
      · exact Set.eq_empty_iff_forall_notMem.mp hQ x ⟨⟨hxA, hxB⟩, ⟨hxD, hxC⟩⟩

end SeparationOrder

section CrossingCriterion

variable {V : Type*} {G : SimpleGraph V}

/-- Universal corner helper: if `(A, B)` and `(C, D)` are separations in a 2-vertex-connected
graph with `(B \ A).Nonempty`, `S ∩ (D \ C) = ∅`, `T ∩ (A \ B) = ∅`, and `|S ∩ T| ≤ 1`, then
`SepLE (A, B) (C, D)`. -/
theorem IsVertexConnected.sepLE_of_corner_empty (h2 : G.IsVertexConnected 2)
    {A B C D : Set V} (hAB : G.IsSeparation A B) (hCD : G.IsSeparation C D)
    (hBA : (B \ A).Nonempty)
    (hSD : (A ∩ B) ∩ (D \ C) = ∅) (hTA : (C ∩ D) ∩ (A \ B) = ∅)
    (hST : ((A ∩ B) ∩ (C ∩ D)).encard ≤ 1) :
    SepLE (A, B) (C, D) := by
  refine (hAB.sepLE_iff_quadrant_empty hCD).mpr ⟨?_, hSD, hTA⟩
  by_contra hne
  have hQ : ((A ∩ D) \ (B ∪ C)).Nonempty := by
    rw [corner_diff_left_eq]
    exact Set.ne_empty_iff_nonempty.mp hne
  have hR : ((B ∪ C) \ (A ∩ D)).Nonempty := by
    obtain ⟨b, hbB, hbA⟩ := hBA
    exact ⟨b, Or.inl hbB, fun h ↦ hbA h.1⟩
  have hsep := hAB.corner hCD.symm
  have hinter : (A ∩ D) ∩ (B ∪ C) = (A ∩ B) ∩ (C ∩ D) := by
    rw [corner_inter_eq, hSD, Set.empty_union]
    have hTA' : (D ∩ C) ∩ (A \ B) = ∅ := Set.inter_comm C D ▸ hTA
    rw [hTA', Set.union_empty, Set.inter_comm D C]
  exact h2.not_proper_sep_of_encard_le_one hsep (hinter ▸ hST) hQ hR

/-- If two proper 2-separations of a 2-vertex-connected graph share exactly one separator vertex,
then they are nested. -/
theorem IsVertexConnected.sepNested_of_inter_encard_eq_one (h2 : G.IsVertexConnected 2)
    {A B C D : Set V} (hAB : G.IsProperTwoSep A B) (hCD : G.IsProperTwoSep C D)
    (h1 : ((A ∩ B) ∩ (C ∩ D)).encard = 1) :
    SepNested (A, B) (C, D) := by
  obtain ⟨z, hz⟩ := Set.encard_eq_one.mp h1
  have hz_sub : z ∈ A ∩ B ∧ z ∈ C ∩ D := by
    have : z ∈ (A ∩ B) ∩ (C ∩ D) := hz ▸ Set.mem_singleton z
    exact this
  obtain ⟨u, v, huv, hABeq⟩ := hAB.exists_pair_inter
  obtain ⟨w, y, hwy, hCDeq⟩ := hCD.exists_pair_inter
  have hS_split : ∃ s ∈ A ∩ B, s ≠ z ∧ A ∩ B = {z, s} := by
    have hzu : z = u ∨ z = v := by simpa [hABeq] using hz_sub.1
    rcases hzu with rfl | rfl
    · exact ⟨v, hABeq ▸ Set.mem_insert_of_mem z (Set.mem_singleton v), huv.symm, hABeq⟩
    · exact ⟨u, hABeq ▸ Set.mem_insert u {z}, huv, hABeq.trans (Set.pair_comm u z)⟩
  have hT_split : ∃ t ∈ C ∩ D, t ≠ z ∧ C ∩ D = {z, t} := by
    have hzw : z = w ∨ z = y := by simpa [hCDeq] using hz_sub.2
    rcases hzw with rfl | rfl
    · exact ⟨y, hCDeq ▸ Set.mem_insert_of_mem z (Set.mem_singleton y), hwy.symm, hCDeq⟩
    · exact ⟨w, hCDeq ▸ Set.mem_insert w {z}, hwy, hCDeq.trans (Set.pair_comm w z)⟩
  obtain ⟨s, hsS, hsz, hSeq⟩ := hS_split
  obtain ⟨t, htT, htz, hTeq⟩ := hT_split
  have hs_notT : s ∉ C ∩ D := fun hm ↦
    hsz (Set.mem_singleton_iff.mp (hz ▸ ⟨hsS, hm⟩))
  have ht_notS : t ∉ A ∩ B := fun hm ↦
    htz (Set.mem_singleton_iff.mp (hz ▸ ⟨hm, htT⟩))
  have hst : s ≠ t := fun h ↦ ht_notS (h ▸ hsS)
  have hs_side : s ∈ C \ D ∨ s ∈ D \ C := by
    have hCDu : s ∈ C ∨ s ∈ D := Set.mem_union _ _ _ |>.mp (hCD.1.1.symm ▸ Set.mem_univ s)
    rcases hCDu with hsC | hsD
    · exact Or.inl ⟨hsC, fun h ↦ hs_notT ⟨hsC, h⟩⟩
    · exact Or.inr ⟨hsD, fun h ↦ hs_notT ⟨h, hsD⟩⟩
  have ht_side : t ∈ A \ B ∨ t ∈ B \ A := by
    have hABu : t ∈ A ∨ t ∈ B := Set.mem_union _ _ _ |>.mp (hAB.1.1.symm ▸ Set.mem_univ t)
    rcases hABu with htA | htB
    · exact Or.inl ⟨htA, fun h ↦ ht_notS ⟨htA, h⟩⟩
    · exact Or.inr ⟨htB, fun h ↦ ht_notS ⟨h, htB⟩⟩
  have haux : ∀ {A' B' C' D' : Set V}, G.IsProperTwoSep A' B' → G.IsProperTwoSep C' D' →
      A' ∩ B' = {z, s} → C' ∩ D' = {z, t} → s ∈ C' \ D' → t ∈ B' \ A' →
      SepLE (A', B') (C', D') := by
    intro A' B' C' D' h1' h2' hS' hT' hs' ht'
    have hzC' : z ∈ C' := (hT' ▸ Set.mem_insert z {t}).1
    have hzB' : z ∈ B' := (hS' ▸ Set.mem_insert z {s}).2
    have hSD : (A' ∩ B') ∩ (D' \ C') = ∅ := by
      ext x
      simp only [hS', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxz | hxs, hxD, hxC⟩
      · exact hxC (hxz ▸ hzC')
      · exact hs'.2 (hxs ▸ hxD)
    have hTA : (C' ∩ D') ∩ (A' \ B') = ∅ := by
      ext x
      simp only [hT', Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hxz | hxt, hxA, hxB⟩
      · exact hxB (hxz ▸ hzB')
      · exact ht'.2 (hxt ▸ hxA)
    have hST : ((A' ∩ B') ∩ (C' ∩ D')).encard ≤ 1 := by
      have hsub : (A' ∩ B') ∩ (C' ∩ D') ⊆ {z} := by
        intro x hx
        have hx1 : x = z ∨ x = s := by simpa [hS'] using hx.1
        have hx2 : x = z ∨ x = t := by simpa [hT'] using hx.2
        rcases hx1 with hxz | hxs
        · exact Set.mem_singleton_iff.mpr hxz
        · rcases hx2 with hxz | hxt
          · exact Set.mem_singleton_iff.mpr hxz
          · exact (hst (hxs.symm.trans hxt)).elim
      calc ((A' ∩ B') ∩ (C' ∩ D')).encard ≤ ({z} : Set V).encard := Set.encard_le_encard hsub
        _ = 1 := Set.encard_singleton z
    exact h2.sepLE_of_corner_empty h1'.1 h2'.1 h1'.2.2.2 hSD hTA hST
  rcases hs_side with hsC | hsD <;> rcases ht_side with htA | htB
  · exact Or.inr (Or.inr (Or.inl (haux hAB.symm hCD (Set.inter_comm A B ▸ hSeq) hTeq hsC htA)))
  · exact Or.inl (haux hAB hCD hSeq hTeq hsC htB)
  · exact Or.inr (Or.inr (Or.inr (haux hAB.symm hCD.symm (Set.inter_comm A B ▸ hSeq)
      (Set.inter_comm C D ▸ hTeq) hsD htA)))
  · exact Or.inr (Or.inl (haux hAB hCD.symm hSeq (Set.inter_comm C D ▸ hTeq) hsD htB))

/-- Crossing proper 2-separations in a 2-vertex-connected graph have either disjoint or equal
separators. -/
theorem IsVertexConnected.crossing_disjoint_or_eq (h2 : G.IsVertexConnected 2)
    {A B C D : Set V} (hAB : G.IsProperTwoSep A B) (hCD : G.IsProperTwoSep C D)
    (hcross : ¬ SepNested (A, B) (C, D)) :
    Disjoint (A ∩ B) (C ∩ D) ∨ A ∩ B = C ∩ D := by
  have hle : ((A ∩ B) ∩ (C ∩ D)).encard ≤ 2 :=
    (Set.encard_le_encard Set.inter_subset_left).trans hAB.2.1.le
  by_cases h0 : ((A ∩ B) ∩ (C ∩ D)).encard = 0
  · exact Or.inl (Set.disjoint_iff_inter_eq_empty.mpr (Set.encard_eq_zero.mp h0))
  · by_cases h1 : ((A ∩ B) ∩ (C ∩ D)).encard = 1
    · exact (hcross (h2.sepNested_of_inter_encard_eq_one hAB hCD h1)).elim
    · right
      have hfin : ((A ∩ B) ∩ (C ∩ D)).Finite := hAB.inter_finite.subset Set.inter_subset_left
      have h2eq : ((A ∩ B) ∩ (C ∩ D)).encard = 2 := by
        obtain ⟨n, hn⟩ := hfin.exists_encard_eq_coe
        rw [hn] at hle h0 h1 ⊢
        norm_cast at hle h0 h1 ⊢
        omega
      have hsub1 : (A ∩ B) ∩ (C ∩ D) = A ∩ B :=
        hfin.eq_of_subset_of_encard_le Set.inter_subset_left (by rw [h2eq, hAB.2.1])
      have hsub2 : (A ∩ B) ∩ (C ∩ D) = C ∩ D :=
        hfin.eq_of_subset_of_encard_le Set.inter_subset_right (by rw [h2eq, hCD.2.1])
      exact hsub1.symm.trans hsub2

/-- If two crossing proper 2-separations have the same separator, all four strict quadrants are
nonempty. -/
theorem crossing_eq_sep_quadrants {A B C D : Set V}
    (hAB : G.IsProperTwoSep A B) (hCD : G.IsProperTwoSep C D)
    (hcross : ¬ SepNested (A, B) (C, D)) (heq : A ∩ B = C ∩ D) :
    ((A \ B) ∩ (C \ D)).Nonempty ∧ ((A \ B) ∩ (D \ C)).Nonempty ∧
      ((B \ A) ∩ (C \ D)).Nonempty ∧ ((B \ A) ∩ (D \ C)).Nonempty := by
  have hSD : (A ∩ B) ∩ (D \ C) = ∅ := by
    ext x; simp only [heq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    tauto
  have hSC : (A ∩ B) ∩ (C \ D) = ∅ := by
    ext x; simp only [heq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    tauto
  have hTA : (C ∩ D) ∩ (A \ B) = ∅ := by
    ext x; simp only [← heq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    tauto
  have hTB : (C ∩ D) ∩ (B \ A) = ∅ := by
    ext x; simp only [← heq, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_empty_iff_false, iff_false]
    tauto
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hne
    have hempty : (A \ B) ∩ (C \ D) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact hcross (Or.inr (Or.inl ((hAB.1.sepLE_iff_quadrant_empty hCD.1.symm).mpr
      ⟨hempty, hSC, Set.inter_comm C D ▸ hTA⟩)))
  · by_contra hne
    have hempty : (A \ B) ∩ (D \ C) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact hcross (Or.inl ((hAB.1.sepLE_iff_quadrant_empty hCD.1).mpr ⟨hempty, hSD, hTA⟩))
  · by_contra hne
    have hempty : (B \ A) ∩ (C \ D) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact hcross (Or.inr (Or.inr (Or.inr ((hAB.1.symm.sepLE_iff_quadrant_empty hCD.1.symm).mpr
      ⟨hempty, Set.inter_comm A B ▸ hSC, Set.inter_comm C D ▸ hTB⟩))))
  · by_contra hne
    have hempty : (B \ A) ∩ (D \ C) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    exact hcross (Or.inr (Or.inr (Or.inl ((hAB.1.symm.sepLE_iff_quadrant_empty hCD.1).mpr
      ⟨hempty, Set.inter_comm A B ▸ hSD, hTB⟩))))

/-- Exact structure of crossing proper 2-separations with disjoint separators in a
2-vertex-connected graph: each separator splits `1 + 1` across the other separation, neither
separator is an edge, and all four strict sides induce connected subgraphs. -/
theorem IsVertexConnected.crossing_disjoint_sep_structure (h2 : G.IsVertexConnected 2)
    {A B C D : Set V} (hAB : G.IsProperTwoSep A B) (hCD : G.IsProperTwoSep C D)
    (hcross : ¬ SepNested (A, B) (C, D)) (hdisj : Disjoint (A ∩ B) (C ∩ D)) :
    (∃ u v w y : V, A ∩ B = {u, v} ∧ C ∩ D = {w, y} ∧
      u ∈ C \ D ∧ v ∈ D \ C ∧ w ∈ A \ B ∧ y ∈ B \ A ∧ ¬ G.Adj u v ∧ ¬ G.Adj w y) ∧
    (G.induce (A \ B)).Connected ∧ (G.induce (B \ A)).Connected ∧
    (G.induce (C \ D)).Connected ∧ (G.induce (D \ C)).Connected := by
  have hS_no_empty : ∀ {A' B' C' D' : Set V}, G.IsProperTwoSep A' B' → G.IsProperTwoSep C' D' →
      ¬ SepNested (A', B') (C', D') → Disjoint (A' ∩ B') (C' ∩ D') →
      ((A' ∩ B') ∩ (D' \ C')).Nonempty := by
    intro A' B' C' D' h1' h2' hcr' hdj'
    by_contra hne
    have hSD : (A' ∩ B') ∩ (D' \ C') = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hST0 : ((A' ∩ B') ∩ (C' ∩ D')).encard ≤ 1 := by
      rw [Set.disjoint_iff_inter_eq_empty.mp hdj', Set.encard_empty]; exact bot_le
    by_cases hTA : (C' ∩ D') ∩ (A' \ B') = ∅
    · exact hcr' (Or.inl (h2.sepLE_of_corner_empty h1'.1 h2'.1 h1'.2.2.2 hSD hTA hST0))
    · by_cases hTB : (C' ∩ D') ∩ (B' \ A') = ∅
      · exact hcr' (Or.inr (Or.inr (Or.inl
          (h2.sepLE_of_corner_empty h1'.1.symm h2'.1 h1'.2.2.1
            (Set.inter_comm A' B' ▸ hSD) hTB (Set.inter_comm A' B' ▸ hST0)))))
      · obtain ⟨t₁, ht₁T, ht₁A⟩ := Set.ne_empty_iff_nonempty.mp hTA
        obtain ⟨t₂, ht₂T, ht₂B⟩ := Set.ne_empty_iff_nonempty.mp hTB
        have ht₁₂ : t₁ ≠ t₂ := fun h ↦ ht₂B.2 (h ▸ ht₁A.1)
        have hT_eq : C' ∩ D' = {t₁, t₂} := by
          have hsub : ({t₁, t₂} : Set V) ⊆ C' ∩ D' := Set.pair_subset ht₁T ht₂T
          have hfin : ({t₁, t₂} : Set V).Finite := Set.toFinite _
          exact (hfin.eq_of_subset_of_encard_le hsub
            (by rw [h2'.2.1, Set.encard_pair ht₁₂])).symm
        have hTA1 : ((C' ∩ D') ∩ (A' \ B')).encard = 1 := by
          have : (C' ∩ D') ∩ (A' \ B') = {t₁} := by
            ext x; simp only [hT_eq, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨hx, hxA⟩ ↦ ?_, by rintro rfl; exact ⟨Or.inl rfl, ht₁A⟩⟩
            rcases hx with h1 | h2''
            · exact h1
            · exact (ht₂B.2 (h2'' ▸ hxA.1)).elim
          rw [this, Set.encard_singleton]
        have hTB1 : ((C' ∩ D') ∩ (B' \ A')).encard = 1 := by
          have : (C' ∩ D') ∩ (B' \ A') = {t₂} := by
            ext x; simp only [hT_eq, Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
            refine ⟨fun ⟨hx, hxB⟩ ↦ ?_, by rintro rfl; exact ⟨Or.inr rfl, ht₂B⟩⟩
            rcases hx with h1 | h2''
            · exact (ht₁A.2 (h1 ▸ hxB.1)).elim
            · exact h2''
          rw [this, Set.encard_singleton]
        have hQ1 : (A' \ B') ∩ (D' \ C') = ∅ := by
          by_contra hne1
          have hL : ((A' ∩ D') \ (B' ∪ C')).Nonempty := by
            rw [corner_diff_left_eq]; exact Set.ne_empty_iff_nonempty.mp hne1
          have hR : ((B' ∪ C') \ (A' ∩ D')).Nonempty := by
            obtain ⟨b, hbB, hbA⟩ := h1'.2.2.2; exact ⟨b, Or.inl hbB, fun h ↦ hbA h.1⟩
          have hinter : (A' ∩ D') ∩ (B' ∪ C') = (C' ∩ D') ∩ (A' \ B') := by
            rw [corner_inter_eq, hSD, Set.empty_union,
              Set.inter_comm D' C', Set.disjoint_iff_inter_eq_empty.mp hdj', Set.empty_union]
          exact h2.not_proper_sep_of_encard_le_one (h1'.1.corner h2'.1.symm)
            (hinter ▸ hTA1.le) hL hR
        have hQ2 : (B' \ A') ∩ (D' \ C') = ∅ := by
          by_contra hne2
          have hL : ((B' ∩ D') \ (A' ∪ C')).Nonempty := by
            rw [corner_diff_left_eq]; exact Set.ne_empty_iff_nonempty.mp hne2
          have hR : ((A' ∪ C') \ (B' ∩ D')).Nonempty := by
            obtain ⟨a, haA, haB⟩ := h1'.2.2.1; exact ⟨a, Or.inl haA, fun h ↦ haB h.1⟩
          have hinter : (B' ∩ D') ∩ (A' ∪ C') = (C' ∩ D') ∩ (B' \ A') := by
            rw [corner_inter_eq, Set.inter_comm B' A', hSD, Set.empty_union,
              Set.inter_comm D' C', Set.disjoint_iff_inter_eq_empty.mp hdj', Set.empty_union]
          exact h2.not_proper_sep_of_encard_le_one (h1'.1.symm.corner h2'.1.symm)
            (hinter ▸ hTB1.le) hL hR
        obtain ⟨d, hdD, hdC⟩ := h2'.2.2.2
        have hdu : d ∈ A' ∨ d ∈ B' := Set.mem_union _ _ _ |>.mp (h1'.1.1.symm ▸ Set.mem_univ d)
        rcases hdu with hdA | hdB
        · by_cases hdB' : d ∈ B'
          · exact Set.eq_empty_iff_forall_notMem.mp hSD d ⟨⟨hdA, hdB'⟩, ⟨hdD, hdC⟩⟩
          · exact Set.eq_empty_iff_forall_notMem.mp hQ1 d ⟨⟨hdA, hdB'⟩, ⟨hdD, hdC⟩⟩
        · by_cases hdA' : d ∈ A'
          · exact Set.eq_empty_iff_forall_notMem.mp hSD d ⟨⟨hdA', hdB⟩, ⟨hdD, hdC⟩⟩
          · exact Set.eq_empty_iff_forall_notMem.mp hQ2 d ⟨⟨hdB, hdA'⟩, ⟨hdD, hdC⟩⟩
  obtain ⟨v, hvS, hvDC⟩ := hS_no_empty hAB hCD hcross hdisj
  obtain ⟨u, huS, huCD⟩ := hS_no_empty hAB hCD.symm
    (fun h ↦ hcross h.swap_right) (Set.inter_comm C D ▸ hdisj)
  obtain ⟨y, hyT, hyBA⟩ := hS_no_empty hCD hAB (fun h ↦ hcross h.symm) hdisj.symm
  obtain ⟨w, hwT, hwAB⟩ := hS_no_empty hCD hAB.symm
    (fun h ↦ hcross h.swap_right.symm) (Set.inter_comm A B ▸ hdisj.symm)
  have huv : u ≠ v := fun h ↦ hvDC.2 (h ▸ huCD.1)
  have hwy : w ≠ y := fun h ↦ hyBA.2 (h ▸ hwAB.1)
  have hSeq : A ∩ B = {u, v} :=
    ((Set.toFinite ({u, v} : Set V)).eq_of_subset_of_encard_le (Set.pair_subset huS hvS)
      (by rw [hAB.2.1, Set.encard_pair huv])).symm
  have hTeq : C ∩ D = {w, y} :=
    ((Set.toFinite ({w, y} : Set V)).eq_of_subset_of_encard_le (Set.pair_subset hwT hyT)
      (by rw [hCD.2.1, Set.encard_pair hwy])).symm
  have hconnSide : ∀ {A' B' C' D' : Set V} {u' v' w' y' : V},
      G.IsProperTwoSep A' B' → G.IsProperTwoSep C' D' →
      A' ∩ B' = {u', v'} → C' ∩ D' = {w', y'} →
      u' ∈ C' \ D' → v' ∈ D' \ C' → w' ∈ A' \ B' → y' ∈ B' \ A' →
      (G.induce (A' \ B')).Connected := by
    classical
    intro A' B' C' D' u' v' w' y' h1' h2' hS' hT' hu' hv' hw' hy'
    have hreach_w : ∀ a : (A' \ B' : Set V), (G.induce (A' \ B')).Reachable a ⟨w', hw'⟩ := by
      intro a
      have haS : a.val ∉ A' ∩ B' := fun hm ↦ a.property.2 hm.2
      let K : G.ComponentCompl (A' ∩ B') := G.componentComplMk haS
      have hKsub : K.supp ⊆ A' \ B' := h1'.1.componentCompl_subset_diff_left a.property
      obtain ⟨xu, hxuK, huxu⟩ := h2.componentCompl_has_adj_of_encard_eq_two h1'.2.1 K
        (hS' ▸ Set.mem_insert u' {v'})
      obtain ⟨xv, hxvK, hvxv⟩ := h2.componentCompl_has_adj_of_encard_eq_two h1'.2.1 K
        (hS' ▸ Set.mem_insert_of_mem u' (Set.mem_singleton v'))
      have hxuC : xu ∈ C' := by
        by_contra h
        have hxuD : xu ∈ D' :=
          (Set.mem_union _ _ _ |>.mp (h2'.1.1.symm ▸ Set.mem_univ xu)).resolve_left h
        exact h2'.1.2 hu' ⟨hxuD, h⟩ huxu
      have hxvD : xv ∈ D' := by
        by_contra h
        have hxvC : xv ∈ C' :=
          (Set.mem_union _ _ _ |>.mp (h2'.1.1.symm ▸ Set.mem_univ xv)).resolve_right h
        exact h2'.1.2 ⟨hxvC, h⟩ hv' hvxv.symm
      obtain ⟨p⟩ := ConnectedComponent.exact
        ((ComponentCompl.mem_supp_iff.mp hxuK).2.trans (ComponentCompl.mem_supp_iff.mp hxvK).2.symm)
      let ι : G.induce (A' ∩ B')ᶜ →g G := { toFun := Subtype.val, map_rel' := id }
      obtain ⟨z, hz_supp, hz_T⟩ :=
        h2'.1.exists_mem_inter_of_walk hxuC hxvD ((p.map ι).copy rfl rfl)
      rw [Walk.support_copy, Walk.support_map] at hz_supp
      obtain ⟨z', hz'p, rfl⟩ := List.mem_map.mp hz_supp
      have hz'K : z'.val ∈ K.supp := ComponentCompl.mem_supp_iff.mpr
        ⟨z'.property, (ConnectedComponent.sound (p.takeUntil z' hz'p).reachable.symm).trans
          (ComponentCompl.mem_supp_iff.mp hxuK).2⟩
      have hz'AB : z'.val ∈ A' \ B' := hKsub hz'K
      have hzw : z'.val = w' := by
        have : z'.val = w' ∨ z'.val = y' := by
          have hz'T : z'.val ∈ C' ∩ D' := hz_T
          simpa [hT'] using hz'T
        exact this.resolve_right (fun h ↦ hy'.2 (h ▸ hz'AB.1))
      have hwK : w' ∈ K.supp := hzw ▸ hz'K
      obtain ⟨q⟩ := ConnectedComponent.exact
        ((ComponentCompl.mem_supp_iff.mp (G.componentComplMk_mem haS)).2.trans
          (ComponentCompl.mem_supp_iff.mp hwK).2.symm)
      have hq_mem : ∀ x ∈ q.support, x.val ∈ A' \ B' := fun x hx ↦
        hKsub (ComponentCompl.mem_supp_iff.mpr
          ⟨x.property, (ConnectedComponent.sound (q.takeUntil x hx).reachable.symm).trans
            (ComponentCompl.mem_supp_iff.mp (G.componentComplMk_mem haS)).2⟩)
      have hlift : ∀ {c d : ((A' ∩ B')ᶜ : Set V)} (r : (G.induce (A' ∩ B')ᶜ).Walk c d),
          (∀ x ∈ r.support, x.val ∈ A' \ B') →
          ∀ (hc : c.val ∈ A' \ B') (hd : d.val ∈ A' \ B'),
          (G.induce (A' \ B')).Reachable ⟨c.val, hc⟩ ⟨d.val, hd⟩ := by
        intro c d r
        induction r with
        | nil => intro _ hc hd; exact .refl _
        | @cons c e d hce r' ih =>
          intro hr hc hd
          have he : e.val ∈ A' \ B' := hr e (by simp)
          have hadj : (G.induce (A' \ B')).Adj ⟨c.val, hc⟩ ⟨e.val, he⟩ := hce
          exact hadj.reachable.trans (ih (fun x hx ↦ hr x (List.mem_cons_of_mem _ hx)) he hd)
      exact hlift q hq_mem a.property hw'
    exact (connected_iff _).mpr
      ⟨fun a b ↦ (hreach_w a).trans (hreach_w b).symm, ⟨⟨w', hw'⟩⟩⟩
  refine ⟨⟨u, v, w, y, hSeq, hTeq, huCD, hvDC, hwAB, hyBA,
      hCD.1.2 huCD hvDC, hAB.1.2 hwAB hyBA⟩, ?_, ?_, ?_, ?_⟩
  · exact hconnSide hAB hCD hSeq hTeq huCD hvDC hwAB hyBA
  · exact hconnSide hAB.symm hCD (Set.inter_comm A B ▸ hSeq)
      (hTeq.trans (Set.pair_comm w y)) huCD hvDC hyBA hwAB
  · exact hconnSide hCD hAB hTeq hSeq hwAB hyBA huCD hvDC
  · exact hconnSide hCD.symm hAB (Set.inter_comm C D ▸ hTeq)
      (hSeq.trans (Set.pair_comm u v)) hwAB hyBA hvDC huCD

/-- If `S` has size `2` in a 2-vertex-connected graph `G` and `G - S` has at least `3` distinct
components, then for every component `K` of `G - S`, the separation `(K.supp ∪ S, K.suppᶜ)` is a
proper 2-separation that is nested with EVERY proper 2-separation of `G`. -/
theorem IsVertexConnected.component_sep_totally_nested (h2 : G.IsVertexConnected 2)
    {S : Set V} (hS : S.encard = 2)
    {C₁ C₂ C₃ : G.ComponentCompl S} (h12 : C₁ ≠ C₂) (h13 : C₁ ≠ C₃) (h23 : C₂ ≠ C₃)
    (K : G.ComponentCompl S) :
    G.IsProperTwoSep (K.supp ∪ S) (K.supp)ᶜ ∧
      ∀ C D : Set V, G.IsProperTwoSep C D → SepNested (K.supp ∪ S, (K.supp)ᶜ) (C, D) := by
  have hKdisj : Disjoint K.supp S :=
    Set.disjoint_left.mpr fun x hxK hxS ↦ (ComponentCompl.mem_supp_iff.mp hxK).1 hxS
  have hinter : (K.supp ∪ S) ∩ (K.supp)ᶜ = S := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_compl_iff]
    exact ⟨fun ⟨hx, hnot⟩ ↦ hx.resolve_left hnot,
      fun hx ↦ ⟨Or.inr hx, fun h ↦ hKdisj.le_bot ⟨h, hx⟩⟩⟩
  have hdiffL : (K.supp ∪ S) \ (K.supp)ᶜ = K.supp := by
    ext x; simp only [Set.mem_sdiff, Set.mem_union, Set.mem_compl_iff, not_not]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨Or.inl h, h⟩⟩
  have hdiffR : (K.supp)ᶜ \ (K.supp ∪ S) = (K.supp ∪ S)ᶜ := by
    ext x; simp only [Set.mem_sdiff, Set.mem_compl_iff, Set.mem_union, not_or]; tauto
  obtain ⟨L₁, L₂, hL₁K, hL₂K, hL₁₂⟩ : ∃ L₁ L₂ : G.ComponentCompl S,
      L₁ ≠ K ∧ L₂ ≠ K ∧ L₁ ≠ L₂ := by
    by_cases h1 : C₁ = K
    · exact ⟨C₂, C₃, h1 ▸ h12.symm, h1 ▸ h13.symm, h23⟩
    · by_cases h2' : C₂ = K
      · exact ⟨C₁, C₃, h1, h2' ▸ h23.symm, h13⟩
      · exact ⟨C₁, C₂, h1, h2', h12⟩
  have hLsub : ∀ {L : G.ComponentCompl S}, L ≠ K → L.supp ⊆ (K.supp ∪ S)ᶜ := by
    intro L hLK x hxL
    simp only [Set.mem_compl_iff, Set.mem_union, not_or]
    have hx := ComponentCompl.mem_supp_iff.mp hxL
    exact ⟨fun hxK ↦ hLK (hx.2.symm.trans (ComponentCompl.mem_supp_iff.mp hxK).2), hx.1⟩
  have hprop : G.IsProperTwoSep (K.supp ∪ S) (K.supp)ᶜ := by
    refine ⟨⟨?_, ?_⟩, by rw [hinter]; exact hS, by rw [hdiffL]; exact K.nonempty, ?_⟩
    · ext x; simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
    · intro u hu v hv hadj
      rw [hdiffL] at hu
      rw [hdiffR] at hv
      have hu_notS : u ∉ S := (ComponentCompl.mem_supp_iff.mp hu).1
      have hv_notS : v ∉ S := fun h ↦ hv (Or.inr h)
      have hadj' : (G.induce Sᶜ).Adj ⟨u, hu_notS⟩ ⟨v, hv_notS⟩ := hadj
      have hvK : v ∈ K.supp := ComponentCompl.mem_supp_iff.mpr
        ⟨hv_notS, (ConnectedComponent.sound hadj'.symm.reachable).trans
          (ComponentCompl.mem_supp_iff.mp hu).2⟩
      exact hv (Or.inl hvK)
    · obtain ⟨x, hx⟩ := L₁.nonempty
      exact ⟨x, hdiffR.symm ▸ hLsub hL₁K hx⟩
  refine ⟨hprop, fun C D hCD ↦ ?_⟩
  by_contra hcross
  rcases h2.crossing_disjoint_or_eq hprop hCD hcross with hdisj | heq
  · have hconnR := (h2.crossing_disjoint_sep_structure hprop hCD hcross hdisj).2.2.1
    obtain ⟨x₁, hx₁⟩ := L₁.nonempty
    obtain ⟨x₂, hx₂⟩ := L₂.nonempty
    let R : Set V := (K.supp)ᶜ \ (K.supp ∪ S)
    have hx₁R : x₁ ∈ R := by dsimp only [R]; rw [hdiffR]; exact hLsub hL₁K hx₁
    have hx₂R : x₂ ∈ R := by dsimp only [R]; rw [hdiffR]; exact hLsub hL₂K hx₂
    obtain ⟨p⟩ := hconnR.preconnected ⟨x₁, hx₁R⟩ ⟨x₂, hx₂R⟩
    have hp_notS : ∀ z : R, z.val ∉ S := fun z hzS ↦
      (show z.val ∈ (K.supp ∪ S)ᶜ from hdiffR ▸ z.property) (Or.inr hzS)
    let φ : G.induce R →g G.induce Sᶜ :=
      { toFun := fun z ↦ ⟨z.val, hp_notS z⟩, map_rel' := id }
    have hreach : (G.induce Sᶜ).Reachable ⟨x₁, hp_notS ⟨x₁, hx₁R⟩⟩ ⟨x₂, hp_notS ⟨x₂, hx₂R⟩⟩ :=
      (p.map φ).reachable
    exact hL₁₂ ((ComponentCompl.mem_supp_iff.mp hx₁).2.symm.trans
      ((ConnectedComponent.sound hreach).trans (ComponentCompl.mem_supp_iff.mp hx₂).2))
  · have hq := crossing_eq_sep_quadrants hprop hCD hcross heq
    obtain ⟨a, haL, haCD⟩ := hq.1
    obtain ⟨b, hbL, hbDC⟩ := hq.2.1
    rw [hdiffL] at haL hbL
    obtain ⟨p⟩ := ConnectedComponent.exact
      ((ComponentCompl.mem_supp_iff.mp haL).2.trans (ComponentCompl.mem_supp_iff.mp hbL).2.symm)
    let ι : G.induce Sᶜ →g G := { toFun := Subtype.val, map_rel' := id }
    obtain ⟨z, hz_supp, hz_T⟩ :=
      hCD.1.exists_mem_inter_of_walk haCD.1 hbDC.1 ((p.map ι).copy rfl rfl)
    rw [Walk.support_copy, Walk.support_map] at hz_supp
    obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz_supp
    have hzS : z'.val ∈ S := (hinter.symm.trans heq).symm ▸ (show z'.val ∈ C ∩ D from hz_T)
    exact z'.property hzS

end CrossingCriterion

section DegreeTwoTheorem

variable {W : Type*} {H : SimpleGraph W}

/-- Consecutive entries of a walk's support are adjacent in the graph. -/
private theorem walk_adj_getElem_support_succ {u v : W} (q : H.Walk u v) :
    ∀ k (hk : k + 1 < q.support.length),
      H.Adj (q.support[k]'(by omega)) (q.support[k + 1]'hk) := by
  induction q with
  | nil => intro k hk; simp at hk
  | @cons a b c hab q' ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [Walk.support_cons, List.getElem_cons_zero, List.getElem_cons_succ]
      cases q' with
      | nil => exact hab
      | cons _ _ => exact hab
    | succ k' =>
      simp only [Walk.support_cons, List.getElem_cons_succ]
      exact ih k' (by simpa [Walk.support_cons] using hk)

/-- In a 2-vertex-connected graph where every proper 2-separation is crossed, no proper
2-separation can have the same separator as a crossing proper 2-separation; hence every crossing
pair has disjoint separators. -/
private theorem crossing_disjoint_of_forall_crossed (h2 : H.IsVertexConnected 2)
    (hcross : ∀ A B, H.IsProperTwoSep A B →
      ∃ C D, H.IsProperTwoSep C D ∧ ¬ SepNested (A, B) (C, D))
    {A B C D : Set W} (hAB : H.IsProperTwoSep A B) (hCD : H.IsProperTwoSep C D)
    (hcr : ¬ SepNested (A, B) (C, D)) :
    Disjoint (A ∩ B) (C ∩ D) := by
  rcases h2.crossing_disjoint_or_eq hAB hCD hcr with hdisj | heq
  · exact hdisj
  · exfalso
    obtain ⟨⟨x₁, hx₁A, hx₁C⟩, ⟨x₂, hx₂A, hx₂D⟩, ⟨x₃, hx₃B, hx₃C⟩, -⟩ :=
      crossing_eq_sep_quadrants hAB hCD hcr heq
    have hx₁S : x₁ ∉ A ∩ B := fun hm ↦ hx₁A.2 hm.2
    have hx₂S : x₂ ∉ A ∩ B := fun hm ↦ hx₂A.2 hm.2
    have hx₃S : x₃ ∉ A ∩ B := fun hm ↦ hx₃B.2 hm.1
    let K₁ := H.componentComplMk hx₁S
    let K₂ := H.componentComplMk hx₂S
    let K₃ := H.componentComplMk hx₃S
    have hK₁₂ : K₁ ≠ K₂ := by
      intro h
      obtain ⟨p⟩ := ConnectedComponent.exact h
      let ι : H.induce (A ∩ B)ᶜ →g H := { toFun := Subtype.val, map_rel' := id }
      obtain ⟨z, hz, hzT⟩ := hCD.1.exists_mem_inter_of_walk hx₁C.1 hx₂D.1 ((p.map ι).copy rfl rfl)
      rw [Walk.support_copy, Walk.support_map] at hz
      obtain ⟨z', -, rfl⟩ := List.mem_map.mp hz
      have hzS : z'.val ∈ A ∩ B := heq.symm.subset hzT
      exact z'.property hzS
    have hK₁₃ : K₁ ≠ K₃ := by
      intro h
      have hx₃K₁ : x₃ ∈ K₁.supp := by rw [h]; exact H.componentComplMk_mem hx₃S
      have hx₃A : x₃ ∈ A \ B := hAB.1.componentCompl_subset_diff_left hx₁A hx₃K₁
      exact hx₃B.2 hx₃A.1
    have hK₂₃ : K₂ ≠ K₃ := by
      intro h
      have hx₃K₂ : x₃ ∈ K₂.supp := by rw [h]; exact H.componentComplMk_mem hx₃S
      have hx₃A : x₃ ∈ A \ B := hAB.1.componentCompl_subset_diff_left hx₂A hx₃K₂
      exact hx₃B.2 hx₃A.1
    obtain ⟨hprop, htot⟩ :=
      h2.component_sep_totally_nested hAB.2.1 hK₁₂ hK₁₃ hK₂₃ K₁
    obtain ⟨E, F, hEF, hnc⟩ := hcross _ _ hprop
    exact hnc (htot E F hEF)

/-- Under the hypotheses of the Degree-2 Theorem, the two vertices in the separator of any proper
2-separation are non-adjacent. -/
private theorem not_adj_sep_of_forall_crossed (h2 : H.IsVertexConnected 2)
    (hcross : ∀ A B, H.IsProperTwoSep A B →
      ∃ C D, H.IsProperTwoSep C D ∧ ¬ SepNested (A, B) (C, D))
    {X Y : Set W} {x y : W} (hXY : H.IsProperTwoSep X Y) (hXYsep : X ∩ Y = {x, y}) :
    ¬ H.Adj x y := by
  obtain ⟨C, D, hCD, hcr⟩ := hcross X Y hXY
  have hdisj := crossing_disjoint_of_forall_crossed h2 hcross hXY hCD hcr
  obtain ⟨⟨x', y', _, _, hS', _, _, _, _, _, hna, _⟩, -⟩ :=
    h2.crossing_disjoint_sep_structure hXY hCD hcr hdisj
  have hpair : ({x, y} : Set W) = {x', y'} := hXYsep.symm.trans hS'
  have hxmem : x ∈ ({x', y'} : Set W) := hpair ▸ Set.mem_insert x {y}
  have hymem : y ∈ ({x', y'} : Set W) := hpair ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
  have hxyne : x ≠ y := by
    intro h; subst h
    have : ({x} : Set W).encard = 2 := by simpa [hXYsep] using hXY.2.1
    rw [Set.encard_singleton] at this; exact absurd this (by decide)
  rcases Set.mem_insert_iff.mp hxmem with rfl | hx'
  · rcases Set.mem_insert_iff.mp hymem with h | hy'
    · exact (hxyne h.symm).elim
    · rw [Set.mem_singleton_iff.mp hy']; exact hna
  · rw [Set.mem_singleton_iff] at hx'; subst hx'
    rcases Set.mem_insert_iff.mp hymem with rfl | hy'
    · exact fun h ↦ hna h.symm
    · exact (hxyne (Set.mem_singleton_iff.mp hy').symm).elim

/-- Under the hypotheses of the Degree-2 Theorem, if `(A, B)` is a proper 2-separation with
separator `{u, v}`, then `u` has at most one neighbor in `A \ B`. -/
private theorem unique_neighbor_in_side_of_forall_crossed (h2 : H.IsVertexConnected 2)
    (hcross : ∀ A B, H.IsProperTwoSep A B →
      ∃ C D, H.IsProperTwoSep C D ∧ ¬ SepNested (A, B) (C, D))
    {A B : Set W} {u v : W} (hAB : H.IsProperTwoSep A B) (hABsep : A ∩ B = {u, v})
    {b₁ b₂ : W} (hb₁ : b₁ ∈ A \ B) (hb₂ : b₂ ∈ A \ B)
    (hadj₁ : H.Adj u b₁) (hadj₂ : H.Adj u b₂) : b₁ = b₂ := by
  classical
  by_contra hne
  obtain ⟨C₀, D₀, hCD₀, hcr₀⟩ := hcross A B hAB
  have hdisj₀ := crossing_disjoint_of_forall_crossed h2 hcross hAB hCD₀ hcr₀
  have hconnAB : (H.induce (A \ B)).Connected :=
    (h2.crossing_disjoint_sep_structure hAB hCD₀ hcr₀ hdisj₀).2.1
  have huB : u ∈ B := (hABsep ▸ Set.mem_insert u {v}).2
  have hvS : v ∈ A ∩ B := hABsep ▸ Set.mem_insert_of_mem u (Set.mem_singleton v)
  have hb₁S : b₁ ∉ A ∩ B := fun hm ↦ hb₁.2 hm.2
  obtain ⟨av, havK, hvav⟩ := h2.componentCompl_has_adj_of_encard_eq_two hAB.2.1
    (H.componentComplMk hb₁S) hvS
  have havAB : av ∈ A \ B := hAB.1.componentCompl_subset_diff_left hb₁ havK
  obtain ⟨q₀⟩ := hconnAB.preconnected ⟨b₁, hb₁⟩ ⟨av, havAB⟩
  let q := q₀.toPath
  let ps : List W := q.val.support.map Subtype.val ++ [v]
  have hps_len : 1 ≤ ps.length := by simp [ps]
  have hps_nodup : ps.Nodup := by
    rw [List.nodup_append]
    refine ⟨q.property.support_nodup.map Subtype.val_injective, List.nodup_singleton v, ?_⟩
    intro x hx y hy hxy
    rw [List.mem_singleton] at hy
    subst hy; subst hxy
    obtain ⟨z, -, hz⟩ := List.mem_map.mp hx
    exact z.property.2 (hz ▸ hvS.2)
  have hps_last : ps[ps.length - 1]'(by omega) = v := by
    simp only [ps, List.length_append, List.length_singleton, Nat.add_sub_cancel]
    rw [List.getElem_append_right (by omega)]
    simp
  have hps_zero : ps[0]'(by omega) = b₁ := by
    have hqne : 0 < (q.val.support.map Subtype.val).length := by simp
    simp only [ps]
    rw [List.getElem_append_left hqne, List.getElem_map]
    have h0 : q.val.support[0]'(by simp) = ⟨b₁, hb₁⟩ := by
      rw [← List.head_eq_getElem_zero q.val.support_ne_nil, Walk.head_support]
    rw [h0]
  have hps_mem_AB : ∀ k (hk : k < ps.length - 1), ps[k]'(by omega) ∈ A \ B := by
    intro k hk
    have hlt : k < (q.val.support.map Subtype.val).length := by
      simp only [ps, List.length_append, List.length_singleton] at hk; omega
    simp only [ps]
    rw [List.getElem_append_left hlt, List.getElem_map]
    exact (q.val.support[k]'(by simpa using hlt)).property
  have hps_adj : ∀ k (hk : k + 1 < ps.length),
      H.Adj (ps[k]'(by omega)) (ps[k + 1]'hk) := by
    intro k hk
    have hlen : ps.length = q.val.support.length + 1 := by simp [ps]
    have hmlen : (q.val.support.map Subtype.val).length = q.val.support.length := List.length_map _
    by_cases hlt : k + 1 < q.val.support.length
    · have hk1 : k < (q.val.support.map Subtype.val).length := by omega
      have hk2 : k + 1 < (q.val.support.map Subtype.val).length := by omega
      simp only [ps]
      rw [List.getElem_append_left hk1, List.getElem_append_left hk2,
        List.getElem_map, List.getElem_map]
      exact walk_adj_getElem_support_succ q.val k hlt
    · have hkeq : k = q.val.support.length - 1 := by omega
      have hqpos : 0 < q.val.support.length := List.length_pos_of_ne_nil q.val.support_ne_nil
      have hk1 : k < (q.val.support.map Subtype.val).length := by omega
      simp only [ps]
      rw [List.getElem_append_left hk1,
        List.getElem_append_right (by omega)]
      have hidx : k + 1 - (q.val.support.map Subtype.val).length = 0 := by omega
      simp only [hidx, List.getElem_singleton, List.getElem_map]
      have hlast : q.val.support[k]'(by omega) = ⟨av, havAB⟩ := by
        calc q.val.support[k]'(by omega)
            = q.val.support[q.val.support.length - 1]'(by omega) := by congr 1
          _ = q.val.support.getLast q.val.support_ne_nil :=
              (List.getLast_eq_getElem q.val.support_ne_nil).symm
          _ = ⟨av, havAB⟩ := Walk.getLast_support q.val
      rw [hlast]
      exact hvav.symm
  let m : ℕ := ps.length - 1
  let Q : ℕ → Prop := fun j ↦ ∃ (hj : j ≤ m) (X Y : Set W),
    H.IsProperTwoSep X Y ∧ X ∩ Y = {u, ps[j]'(by omega)} ∧
      b₁ ∈ X \ Y ∧ b₂ ∈ X \ Y ∧ B \ A ⊆ Y \ X
  have hQm : Q m :=
    ⟨le_rfl, A, B, hAB, by simpa [m, hps_last] using hABsep, hb₁, hb₂, Set.Subset.rfl⟩
  set i : ℕ := Nat.find ⟨m, hQm⟩ with hi_def
  obtain ⟨hi_le, X, Y, hXY, hXYsep, hb₁X, hb₂X, hBA_sub⟩ := Nat.find_spec ⟨m, hQm⟩
  have hi_le' : i ≤ m := hi_le
  have hXYsep' : X ∩ Y = {u, ps[i]'(by omega)} := hXYsep
  have hi_min : ∀ j < i, ¬ Q j := fun j hj ↦ Nat.find_min ⟨m, hQm⟩ hj
  have hi_pos : 0 < i := by
    by_contra h0
    have hi0 : i = 0 := by omega
    have hpsi0 : ps[i]'(by omega) = b₁ := by
      calc ps[i]'(by omega) = ps[0]'(by omega) := by congr 1
        _ = b₁ := hps_zero
    have hb₁S' : b₁ ∈ X ∩ Y := by
      rw [hXYsep', hpsi0]; exact Set.mem_insert_of_mem u (Set.mem_singleton b₁)
    exact hb₁X.2 hb₁S'.2
  obtain ⟨C, D, hCD, hcr⟩ := hcross X Y hXY
  have hdisj := crossing_disjoint_of_forall_crossed h2 hcross hXY hCD hcr
  obtain ⟨⟨u', v', w, y, hS', hT', hu'C, hv'D, hwX, hyY, -, -⟩, -⟩ :=
    h2.crossing_disjoint_sep_structure hXY hCD hcr hdisj
  have hu_ne_pi : u ≠ ps[i]'(by omega) := by
    intro heq
    have : ({u} : Set W).encard = 2 := by simpa [hXYsep', heq] using hXY.2.1
    rw [Set.encard_singleton] at this; exact absurd this (by decide)
  obtain ⟨C', D', hCD', hT'eq, huC', hpiD', hwX', hyY'⟩ :
      ∃ C' D' : Set W, H.IsProperTwoSep C' D' ∧ C' ∩ D' = {w, y} ∧
        u ∈ C' \ D' ∧ ps[i]'(by omega) ∈ D' \ C' ∧ w ∈ X \ Y ∧ y ∈ Y \ X := by
    have hpair : ({u, ps[i]'(by omega)} : Set W) = {u', v'} := hXYsep'.symm.trans hS'
    have hu_mem : u ∈ ({u', v'} : Set W) := hpair ▸ Set.mem_insert u _
    have hpi_mem : ps[i]'(by omega) ∈ ({u', v'} : Set W) :=
      hpair ▸ Set.mem_insert_of_mem u (Set.mem_singleton _)
    rcases Set.mem_insert_iff.mp hu_mem with rfl | hu_v'
    · rcases Set.mem_insert_iff.mp hpi_mem with h | hpi_v'
      · exact (hu_ne_pi h.symm).elim
      · rw [Set.mem_singleton_iff] at hpi_v'
        exact ⟨C, D, hCD, hT', hu'C, hpi_v' ▸ hv'D, hwX, hyY⟩
    · rw [Set.mem_singleton_iff] at hu_v'; subst hu_v'
      rcases Set.mem_insert_iff.mp hpi_mem with hpi_u' | h
      · exact ⟨D, C, hCD.symm, Set.inter_comm C D ▸ hT', hv'D, hpi_u' ▸ hu'C, hwX, hyY⟩
      · exact (hu_ne_pi (Set.mem_singleton_iff.mp h).symm).elim
  have hb₁C' : b₁ ∈ C' := by
    by_contra h
    have hb₁D' : b₁ ∈ D' :=
      (Set.mem_union _ _ _ |>.mp (hCD'.1.1.symm ▸ Set.mem_univ b₁)).resolve_left h
    exact hCD'.1.2 huC' ⟨hb₁D', h⟩ hadj₁
  have hb₂C' : b₂ ∈ C' := by
    by_contra h
    have hb₂D' : b₂ ∈ D' :=
      (Set.mem_union _ _ _ |>.mp (hCD'.1.1.symm ▸ Set.mem_univ b₂)).resolve_left h
    exact hCD'.1.2 huC' ⟨hb₂D', h⟩ hadj₂
  have hcorner_inter : (X ∩ C') ∩ (Y ∪ D') = {u, w} := by
    rw [corner_inter_eq]
    ext z
    simp only [hXYsep', hT'eq, Set.mem_union, Set.mem_inter_iff, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_sdiff]
    constructor
    · rintro ((⟨rfl | rfl, hzC, hzD⟩ | ⟨rfl | rfl, hzT⟩) | ⟨rfl | rfl, hzX, hzY⟩)
      · exact Or.inl rfl
      · exact (hzD hpiD'.1).elim
      · exact (huC'.2 (hT'eq.symm.subset hzT).2).elim
      · exact (hpiD'.2 (hT'eq.symm.subset hzT).1).elim
      · exact Or.inr rfl
      · exact (hzY hyY'.1).elim
    · rintro (rfl | rfl)
      · exact Or.inl (Or.inl ⟨Or.inl rfl, huC'⟩)
      · exact Or.inr ⟨Or.inl rfl, hwX'⟩
  have hu_ne_w : u ≠ w := fun h ↦ hwX'.2 (h ▸ (hXYsep' ▸ Set.mem_insert u _).2)
  have hBA_sub' : B \ A ⊆ (Y ∪ D') \ (X ∩ C') := fun z hz ↦
    ⟨Or.inl (hBA_sub hz).1, fun hm ↦ (hBA_sub hz).2 hm.1⟩
  have hnot_w : ∀ b ∈ X \ Y, H.Adj u b → (∃ b' ∈ X \ Y, b' ≠ b ∧ b' ∈ C') → b ≠ w := by
    intro b hbX hadjb ⟨b', hb'X, hb'ne, hb'C'⟩ hbw
    subst hbw
    have hb'D' : b' ∉ D' := by
      intro hD'
      have : b' ∈ C' ∩ D' := ⟨hb'C', hD'⟩
      rw [hT'eq] at this
      rcases Set.mem_insert_iff.mp this with h | h
      · exact hb'ne h
      · exact hyY'.2 (Set.mem_singleton_iff.mp h ▸ hb'X.1)
    have hprop' : H.IsProperTwoSep (X ∩ C') (Y ∪ D') := by
      refine ⟨hXY.1.corner hCD'.1, hcorner_inter ▸ Set.encard_pair hu_ne_w, ?_, ?_⟩
      · exact ⟨b', ⟨hb'X.1, hb'C'⟩, fun hm ↦ hm.elim hb'X.2 hb'D'⟩
      · exact hAB.2.2.2.mono hBA_sub'
    exact not_adj_sep_of_forall_crossed h2 hcross hprop' hcorner_inter hadjb
  have hb₁_ne_w : b₁ ≠ w := hnot_w b₁ hb₁X hadj₁ ⟨b₂, hb₂X, Ne.symm hne, hb₂C'⟩
  have hb₂_ne_w : b₂ ≠ w := hnot_w b₂ hb₂X hadj₂ ⟨b₁, hb₁X, hne, hb₁C'⟩
  have hmem_in : ∀ b ∈ X \ Y, b ∈ C' → b ≠ w → b ∈ (X ∩ C') \ (Y ∪ D') := by
    intro b hbX hbC' hbw
    refine ⟨⟨hbX.1, hbC'⟩, fun hm ↦ hm.elim hbX.2 fun hbD' ↦ ?_⟩
    have : b ∈ C' ∩ D' := ⟨hbC', hbD'⟩
    rw [hT'eq] at this
    rcases Set.mem_insert_iff.mp this with h | h
    · exact hbw h
    · exact hyY'.2 (Set.mem_singleton_iff.mp h ▸ hbX.1)
  have hb₁_in : b₁ ∈ (X ∩ C') \ (Y ∪ D') := hmem_in b₁ hb₁X hb₁C' hb₁_ne_w
  have hb₂_in : b₂ ∈ (X ∩ C') \ (Y ∪ D') := hmem_in b₂ hb₂X hb₂C' hb₂_ne_w
  have hps_in_X : ∀ k (hk : k < i), ps[k]'(by omega) ∈ X \ Y := by
    intro k
    induction k with
    | zero => intro _; simpa [hps_zero] using hb₁X
    | succ k ih =>
      intro hki
      have hprev : ps[k]'(by omega) ∈ X \ Y := ih (by omega)
      have hadj : H.Adj (ps[k]'(by omega)) (ps[k + 1]'(by omega)) := hps_adj k (by omega)
      have hne_u : ps[k + 1]'(by omega) ≠ u := by
        have hABm := hps_mem_AB (k + 1) (by omega)
        intro heq; rw [heq] at hABm; exact hABm.2 huB
      have hne_pi : ps[k + 1]'(by omega) ≠ ps[i]'(by omega) := by
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hps_nodup
        have hidx : (⟨k + 1, by omega⟩ : Fin ps.length) = ⟨i, by omega⟩ :=
          hinj (by simpa using heq)
        have hkeq : k + 1 = i := congrArg Fin.val hidx
        omega
      have hnotS : ps[k + 1]'(by omega) ∉ X ∩ Y := by
        rw [hXYsep']; simp [hne_u, hne_pi]
      have hinX : ps[k + 1]'(by omega) ∈ X := by
        by_contra h
        have hinY : ps[k + 1]'(by omega) ∈ Y :=
          (Set.mem_union _ _ _ |>.mp (hXY.1.1.symm ▸ Set.mem_univ _)).resolve_left h
        exact hXY.1.2 hprev ⟨hinY, h⟩ hadj
      exact ⟨hinX, fun hinY ↦ hnotS ⟨hinX, hinY⟩⟩
  have hex_j : ∃ (j : ℕ) (hj : j < i), ps[j]'(by omega) = w := by
    have hstep' : ∀ k (hk : k ≤ i), ps[k]'(by omega) ∈ D' →
        ∃ (j : ℕ) (_ : j ≤ k) (hj : j < i), ps[j]'(by omega) = w := by
      intro k
      induction k with
      | zero =>
        intro _ h0
        exact (hb₁_in.2 (Or.inr (by simpa [hps_zero] using h0))).elim
      | succ k ih =>
        intro hk hD'
        by_cases hkD : ps[k]'(by omega) ∈ D'
        · obtain ⟨j, hjk, hji, hjw⟩ := ih (by omega) hkD
          exact ⟨j, by omega, hji, hjw⟩
        · have hkC : ps[k]'(by omega) ∈ C' :=
            (Set.mem_union _ _ _ |>.mp (hCD'.1.1.symm ▸ Set.mem_univ _)).resolve_right hkD
          have hadj : H.Adj (ps[k]'(by omega)) (ps[k + 1]'(by omega)) := hps_adj k (by omega)
          have hC'next : ps[k + 1]'(by omega) ∈ C' := by
            by_contra h
            exact hCD'.1.2 ⟨hkC, hkD⟩ ⟨hD', h⟩ hadj
          have hmemT : ps[k + 1]'(by omega) ∈ C' ∩ D' := ⟨hC'next, hD'⟩
          have hlt : k + 1 < i := by
            by_contra hge
            have heq : k + 1 = i := by omega
            have hpiC' : ps[i]'(by omega) ∈ C' := by
              have hval : ps[k + 1]'(by omega) = ps[i]'(by omega) := by congr 1
              exact hval ▸ hC'next
            exact hpiD'.2 hpiC'
          have hmemX : ps[k + 1]'(by omega) ∈ X \ Y := hps_in_X (k + 1) hlt
          rw [hT'eq] at hmemT
          rcases Set.mem_insert_iff.mp hmemT with hw | hy
          · exact ⟨k + 1, le_rfl, hlt, hw⟩
          · exact (hyY'.2 (Set.mem_singleton_iff.mp hy ▸ hmemX.1)).elim
    obtain ⟨j, -, hji, hjw⟩ := hstep' i le_rfl hpiD'.1
    exact ⟨j, hji, hjw⟩
  obtain ⟨j, hji, hjw⟩ := hex_j
  have hQj : Q j := ⟨by omega, X ∩ C', Y ∪ D',
    ⟨hXY.1.corner hCD'.1, hcorner_inter ▸ Set.encard_pair hu_ne_w,
      ⟨b₁, hb₁_in⟩, hAB.2.2.2.mono hBA_sub'⟩,
    hjw.symm ▸ hcorner_inter, hb₁_in, hb₂_in, hBA_sub'⟩
  exact hi_min j hji hQj

/-- **Degree-2 Theorem**: if `H` is a 2-vertex-connected graph on at least `4` vertices that admits
at least one proper 2-separation, and EVERY proper 2-separation of `H` is crossed by another proper
2-separation, then `W` is finite. -/
theorem finite_of_forall_properTwoSep_crossed (h2 : H.IsVertexConnected 2)
    (h4 : (4 : ENat) ≤ ENat.card W)
    (hex : ∃ A B, H.IsProperTwoSep A B)
    (hcross : ∀ A B, H.IsProperTwoSep A B →
      ∃ C D, H.IsProperTwoSep C D ∧ ¬ SepNested (A, B) (C, D)) :
    Finite W := by
  classical
  have hdeg2_of_sep : ∀ {A B : Set W} {u v : W},
      H.IsProperTwoSep A B → A ∩ B = {u, v} → (H.neighborSet u).encard = 2 := by
    intro A B u v hAB hABsep
    have hnotAdj : ¬ H.Adj u v := not_adj_sep_of_forall_crossed h2 hcross hAB hABsep
    obtain ⟨-, C₁, C₂, hC₁, hC₂, hne₁, hne₂⟩ := h2.isTightSeparation_of_isProperTwoSep hAB
    have huS : u ∈ A ∩ B := hABsep ▸ Set.mem_insert u {v}
    obtain ⟨a, haC₁, hua⟩ := hne₁ u huS
    obtain ⟨b, hbC₂, hub⟩ := hne₂ u huS
    have haAB : a ∈ A \ B := hC₁ haC₁
    have hbBA : b ∈ B \ A := hC₂ hbC₂
    have hab : a ≠ b := fun h ↦ hbBA.2 (h ▸ haAB.1)
    have hN : H.neighborSet u = {a, b} := by
      ext z
      simp only [mem_neighborSet, Set.mem_insert_iff, Set.mem_singleton_iff]
      refine ⟨fun huz ↦ ?_, fun hz ↦ hz.elim (fun h ↦ h ▸ hua) (fun h ↦ h ▸ hub)⟩
      have hz_notS : z ∉ A ∩ B := by
        rw [hABsep]; rintro (rfl | rfl)
        · exact huz.ne rfl
        · exact hnotAdj huz
      have hzu : z ∈ A ∨ z ∈ B := Set.mem_union _ _ _ |>.mp (hAB.1.1.symm ▸ Set.mem_univ z)
      rcases hzu with hzA | hzB
      · have hzAB : z ∈ A \ B := ⟨hzA, fun h ↦ hz_notS ⟨hzA, h⟩⟩
        exact Or.inl
          (unique_neighbor_in_side_of_forall_crossed h2 hcross hAB hABsep hzAB haAB huz hua)
      · have hzBA : z ∈ B \ A := ⟨hzB, fun h ↦ hz_notS ⟨h, hzB⟩⟩
        exact Or.inr (unique_neighbor_in_side_of_forall_crossed h2 hcross hAB.symm
          (Set.inter_comm A B ▸ hABsep) hzBA hbBA huz hub)
    rw [hN, Set.encard_pair hab]
  have hdeg2_adj : ∀ {x y : W}, (H.neighborSet x).encard = 2 → H.Adj x y →
      (H.neighborSet y).encard = 2 := by
    intro x y hxdeg hxy
    obtain ⟨a, b, hab, hNx⟩ := Set.encard_eq_two.mp hxdeg
    have hxa : H.Adj x a := by
      change a ∈ H.neighborSet x; rw [hNx]; exact Set.mem_insert a {b}
    have hxb : H.Adj x b := by
      change b ∈ H.neighborSet x; rw [hNx]; exact Set.mem_insert_of_mem a (Set.mem_singleton b)
    have hinter : ({x, a, b} : Set W) ∩ ({x} : Set W)ᶜ = {a, b} := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff]
      exact ⟨fun ⟨hz, hzx⟩ ↦ hz.resolve_left hzx,
        fun hz ↦ ⟨Or.inr hz, hz.elim (fun h ↦ h ▸ hxa.ne') (fun h ↦ h ▸ hxb.ne')⟩⟩
    have hprop : H.IsProperTwoSep {x, a, b} ({x} : Set W)ᶜ := by
      refine ⟨⟨?_, ?_⟩, by rw [hinter]; exact Set.encard_pair hab, ?_, ?_⟩
      · ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_compl_iff, Set.mem_univ, iff_true]; tauto
      · intro p hp q hq hpq
        have hpx : p = x := by
          have := hp.2; simp only [Set.mem_compl_iff, Set.mem_singleton_iff, not_not] at this
          exact this
        subst hpx
        have : q ∈ H.neighborSet p := hpq
        rw [hNx] at this
        exact hq.2 (Or.inr this)
      · exact ⟨x, Set.mem_insert x _, fun h ↦ h rfl⟩
      · by_contra hne
        have huniv : ({x, a, b} : Set W) = Set.univ := by
          ext z
          simp only [Set.mem_univ, iff_true]
          by_contra hnot
          have hzx : z ≠ x := fun h ↦ hnot (h.symm ▸ Set.mem_insert x _)
          exact hne ⟨z, hzx, hnot⟩
        have hle3 : ENat.card W ≤ 3 := by
          calc ENat.card W = (Set.univ : Set W).encard := (Set.encard_univ W).symm
            _ = ({x, a, b} : Set W).encard := by rw [huniv]
            _ ≤ ({a, b} : Set W).encard + 1 := Set.encard_insert_le {a, b} x
            _ = 3 := by rw [Set.encard_pair hab]; norm_num
        exact absurd (h4.trans hle3) (by decide)
    have hyab : y = a ∨ y = b := by
      have hyN : y ∈ H.neighborSet x := hxy
      rw [hNx] at hyN
      exact hyN
    rcases hyab with hya | hyb
    · rw [hya]; exact hdeg2_of_sep hprop hinter
    · rw [hyb]; exact hdeg2_of_sep hprop (hinter.trans (Set.pair_comm a b))
  obtain ⟨A₀, B₀, hAB₀⟩ := hex
  obtain ⟨u₀, v₀, -, hsep₀⟩ := hAB₀.exists_pair_inter
  have hu₀_deg : (H.neighborSet u₀).encard = 2 := hdeg2_of_sep hAB₀ hsep₀
  have hconn : H.Connected := by
    have hpre : H.Preconnected := by
      intro x y
      exact ((isVertexConnected_def.mp h2).2 x y).reachable (by decide)
    exact @SimpleGraph.Connected.mk W H hpre ⟨u₀⟩
  have hall_deg : ∀ z : W, (H.neighborSet z).encard = 2 := by
    intro z
    obtain ⟨p⟩ := hconn.preconnected u₀ z
    have hwalk : ∀ {c d : W} (q : H.Walk c d),
        (H.neighborSet c).encard = 2 → (H.neighborSet d).encard = 2 := by
      intro c d q
      induction q with
      | nil => exact id
      | @cons c e d hce q' ih => intro hc; exact ih (hdeg2_adj hc hce)
    exact hwalk p hu₀_deg
  obtain ⟨a₀, b₀, ha₀b₀, hNu₀⟩ := Set.encard_eq_two.mp hu₀_deg
  have hua₀ : H.Adj u₀ a₀ := by
    change a₀ ∈ H.neighborSet u₀; rw [hNu₀]; exact Set.mem_insert a₀ {b₀}
  have hub₀ : H.Adj u₀ b₀ := by
    change b₀ ∈ H.neighborSet u₀; rw [hNu₀]; exact Set.mem_insert_of_mem a₀ (Set.mem_singleton b₀)
  have hlt1 : ({u₀} : Set W).encard < 2 := by rw [Set.encard_singleton]; decide
  obtain ⟨p₀, hp₀⟩ := isVertexReachable_iff_exists_walk.mp ((isVertexConnected_def.mp h2).2 a₀ b₀)
    hlt1 (fun h ↦ hua₀.ne' (Set.mem_singleton_iff.mp h))
    (fun h ↦ hub₀.ne' (Set.mem_singleton_iff.mp h))
  let p := p₀.toPath
  have hp_notu₀ : u₀ ∉ p.val.support := fun hm ↦
    hp₀ u₀ (Walk.support_toPath_subset_support p₀ hm) (Set.mem_singleton u₀)
  let S : Set W := insert u₀ {z | z ∈ p.val.support}
  have hSfin : S.Finite := (List.finite_toSet p.val.support).insert u₀
  have hSclosed : ∀ x ∈ S, ∀ y, H.Adj x y → y ∈ S := by
    intro x hx y hxy
    have htwo : ∀ {n₁ n₂ : W}, n₁ ≠ n₂ → H.Adj x n₁ → H.Adj x n₂ →
        n₁ ∈ S → n₂ ∈ S → y ∈ S := by
      intro n₁ n₂ hn12 hxn₁ hxn₂ hn₁S hn₂S
      have hNx : H.neighborSet x = {n₁, n₂} := by
        have hsub : ({n₁, n₂} : Set W) ⊆ H.neighborSet x := Set.pair_subset hxn₁ hxn₂
        exact ((Set.toFinite ({n₁, n₂} : Set W)).eq_of_subset_of_encard_le hsub
          (by rw [hall_deg x, Set.encard_pair hn12])).symm
      have hym : y ∈ ({n₁, n₂} : Set W) := by rw [← hNx]; exact hxy
      rcases Set.mem_insert_iff.mp hym with rfl | h2'
      · exact hn₁S
      · exact (Set.mem_singleton_iff.mp h2') ▸ hn₂S
    rcases hx with rfl | hxp
    · have hym : y ∈ ({a₀, b₀} : Set W) := by rw [← hNu₀]; exact hxy
      rcases Set.mem_insert_iff.mp hym with rfl | h2'
      · exact Or.inr (Walk.start_mem_support p.val)
      · exact Or.inr ((Set.mem_singleton_iff.mp h2') ▸ Walk.end_mem_support p.val)
    · by_cases hxa₀ : x = a₀
      · subst hxa₀
        cases hpeq : p.val with
        | nil => exact (ha₀b₀ rfl).elim
        | @cons _ w _ ha₀w q' =>
          have hwmem : w ∈ p.val.support := by
            rw [hpeq]; exact List.mem_cons_of_mem _ (Walk.start_mem_support q')
          have hwu₀ : u₀ ≠ w := fun h ↦ hp_notu₀ (h ▸ hwmem)
          exact htwo hwu₀ hua₀.symm ha₀w (Or.inl rfl) (Or.inr hwmem)
      · by_cases hxb₀ : x = b₀
        · subst hxb₀
          cases hpeq : p.val.reverse with
          | nil => exact (ha₀b₀ rfl).elim
          | @cons _ w _ hb₀w q' =>
            have hwmem : w ∈ p.val.support := by
              rw [← List.mem_reverse, ← Walk.support_reverse, hpeq]
              exact List.mem_cons_of_mem _ (Walk.start_mem_support q')
            have hwu₀ : u₀ ≠ w := fun h ↦ hp_notu₀ (h ▸ hwmem)
            exact htwo hwu₀ hub₀.symm hb₀w (Or.inl rfl) (Or.inr hwmem)
        · let p₁ := p.val.takeUntil x hxp
          let p₂ := p.val.dropUntil x hxp
          cases hp1eq : p₁.reverse with
          | nil => exact (hxa₀ rfl).elim
          | @cons _ w₁ _ hxw₁ q₁ =>
            cases hp2eq : p₂ with
            | nil => exact (hxb₀ rfl).elim
            | @cons _ w₂ _ hxw₂ q₂ =>
              have hw₁_mem : w₁ ∈ p₁.support := by
                rw [← List.mem_reverse, ← Walk.support_reverse, hp1eq]
                exact List.mem_cons_of_mem _ (Walk.start_mem_support q₁)
              have hw₂_mem : w₂ ∈ p₂.support := by
                rw [hp2eq]
                exact List.mem_cons_of_mem _ (Walk.start_mem_support q₂)
              have hw₁p : w₁ ∈ p.val.support :=
                  Walk.support_takeUntil_subset_support p.val hxp hw₁_mem
              have hw₂p : w₂ ∈ p.val.support :=
                  Walk.support_dropUntil_subset_support p.val hxp hw₂_mem
              have hw₁₂ : w₁ ≠ w₂ := by
                intro hEq
                subst hEq
                have hsplit : p.val.support = p₁.support ++ p₂.support.tail := by
                  have := congrArg Walk.support (Walk.take_spec p.val hxp)
                  rw [Walk.support_append] at this
                  exact this.symm
                have hnd : (p₁.support ++ p₂.support.tail).Nodup :=
                    hsplit ▸ p.property.support_nodup
                have hdisj_nd := (List.nodup_append.mp hnd).2.2
                have hw₁_tail : w₁ ∈ p₂.support.tail := by
                  rw [hp2eq, Walk.support_cons, List.tail_cons]
                  exact Walk.start_mem_support q₂
                exact hdisj_nd w₁ hw₁_mem w₁ hw₁_tail rfl
              exact htwo hw₁₂ hxw₁ hxw₂ (Or.inr hw₁p) (Or.inr hw₂p)
  have hSuniv : S = Set.univ := by
    ext z
    simp only [Set.mem_univ, iff_true]
    obtain ⟨q⟩ := hconn.preconnected u₀ z
    have hwalk : ∀ {c d : W} (r : H.Walk c d), c ∈ S → d ∈ S := by
      intro c d r
      induction r with
      | nil => exact id
      | @cons c e d hce r' ih => intro hc; exact ih (hSclosed c hc e hce)
    exact hwalk q (Or.inl rfl)
  exact Set.finite_univ_iff.mp (hSuniv ▸ hSfin)

end DegreeTwoTheorem

end SimpleGraph

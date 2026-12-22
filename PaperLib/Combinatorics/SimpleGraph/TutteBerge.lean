module

public import PaperLib.Combinatorics.ExtremalGraphTheory.PathStarMatching
public import Mathlib.Combinatorics.SimpleGraph.Tutte

import Mathlib.Data.Fin.Tuple.Sort

/-!
# The Tutte–Berge Minimax Formula and Maximal Odd-Component Decompositions

This module develops the finite-set odd-component count `SimpleGraph.oddComponentsCard`, the
separated-partition upper bound on maximum matching size, the **Tutte–Berge minimax formula**
(proved under standard Lean axioms from the Gallai–Edmonds structure theorem), and the existence
of a **maximal Tutte–Berge odd-component decomposition**
(`SimpleGraph.IsTutteBergeOddDecomposition`) in which deleting the barrier `B` leaves *zero* even
connected components and orders all odd components nonincreasingly by cardinality.

## Main declarations

- `SimpleGraph.oddComponentsCard`, `SimpleGraph.oddComponentsCard_def`,
  `SimpleGraph.oddComponentsCard_eq_ncard_oddComponents_induce_compl`,
  `SimpleGraph.oddComponentsCard_congr`, `SimpleGraph.oddComponentsCard_empty`,
  `SimpleGraph.odd_card_sub_iff_odd_oddComponentsCard`, `SimpleGraph.isTutteViolator_coe_iff`,
  `SimpleGraph.oddComponentsCard_eq_card_filter_odd_of_components`,
  `SimpleGraph.exists_antitone_components_deleteVerts`: odd-component count $o(G - B)$, induced
  complement equivalence, parity, Tutte-violator bridge, explicit component-partition
  characterization, and antitone component enumeration.
- `SimpleGraph.maxMatchingSize_le_card_add_sum_div_two_of_separated_partition`,
  `SimpleGraph.maxMatchingSize_le_card_add_sum_sub_one_div_two_of_separated_partition`,
  `SimpleGraph.two_mul_maxMatchingSize_add_oddComponentsCard_le`,
  `SimpleGraph.maxMatchingSize_le_card_add_sub_oddComponentsCard_div_two`: separated-partition
  and universal Tutte–Berge upper bounds on `G.maxMatchingSize`.
- `SimpleGraph.oddComponentsCard_gallaiEdmondsA_eq`,
  `SimpleGraph.two_mul_maxMatchingSize_add_oddComponentsCard_gallaiEdmondsA`,
  `SimpleGraph.exists_two_mul_maxMatchingSize_add_oddComponentsCard_eq`,
  `SimpleGraph.tutte_berge`, `SimpleGraph.isLeast_card_add_sub_oddComponentsCard`: the Tutte–Berge
  equality on `G.gallaiEdmondsA Finset.univ` and minimax theorem.
- `SimpleGraph.IsTutteBergeOddDecomposition`,
  `SimpleGraph.isTutteBergeOddDecomposition_def`,
  `SimpleGraph.isTutteBergeOddDecomposition_iff`,
  `SimpleGraph.IsTutteBergeOddDecomposition.card_add_sum_card`,
  `SimpleGraph.IsTutteBergeOddDecomposition.card_pos`,
  `SimpleGraph.IsTutteBergeOddDecomposition.oddComponentsCard_eq`,
  `SimpleGraph.IsTutteBergeOddDecomposition.two_mul_maxMatchingSize_add_oddComponentsCard`,
  `SimpleGraph.IsTutteBergeOddDecomposition.odd_ncard_supp_induce_compl`,
  `SimpleGraph.exists_isTutteBergeOddDecomposition`: maximal Tutte–Berge odd-component
  decompositions without even components.
- `SimpleGraph.isTutteBergeOddDecomposition_top_fin3`,
  `SimpleGraph.not_isTutteBergeOddDecomposition_top_fin3_singleton`,
  `SimpleGraph.isTutteBergeOddDecomposition_starGraph_fin4`: concrete `[Nontrivial]` positive and
  negative witnesses on `Fin 3` and `Fin 4`.

## References

* Noga Alon, Peter Frankl, *Tur\'an graphs with bounded matching number*, arXiv:2210.15076
  (2022) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

open Finset

/-! ### 1. Odd-Component Count on `Finset V` and Component Enumerations -/

section OddComponentsCard

variable {V W : Type*}

/-- The number $o(G - B)$ of connected components of odd vertex cardinality obtained after
deleting `B : Finset V` from a finite simple graph `G`. -/
@[expose]
noncomputable def oddComponentsCard (G : SimpleGraph V) (B : Finset V) : ℕ :=
  ((⊤ : G.Subgraph).deleteVerts (B : Set V)).coe.oddComponents.ncard

/-- Definitional unfolding of `SimpleGraph.oddComponentsCard`. -/
theorem oddComponentsCard_def (G : SimpleGraph V) (B : Finset V) :
    G.oddComponentsCard B =
      ((⊤ : G.Subgraph).deleteVerts (B : Set V)).coe.oddComponents.ncard :=
  rfl

/-- Canonical graph isomorphism between `((⊤ : G.Subgraph).deleteVerts u).coe` and `G.induce uᶜ`. -/
private def deleteVertsTopInduceComplIso (G : SimpleGraph V) (u : Set V) :
    ((⊤ : G.Subgraph).deleteVerts u).coe ≃g G.induce uᶜ where
  toFun x := ⟨x.val, x.property.2⟩
  invFun x := ⟨x.val, ⟨Set.mem_univ _, x.property⟩⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  map_rel_iff' := by
    intro x y
    change G.Adj x.val y.val ↔ ((⊤ : G.Subgraph).deleteVerts u).Adj x.val y.val
    rw [Subgraph.deleteVerts_adj]
    exact ⟨fun h ↦ ⟨x.property.1, x.property.2, y.property.1, y.property.2, h⟩, fun h ↦ h.2.2.2.2⟩

private lemma oddComponents_ncard_congr {G : SimpleGraph V}
    {H : SimpleGraph W} (φ : G ≃g H) :
    G.oddComponents.ncard = H.oddComponents.ncard := by
  have hsupp : ∀ C : G.ConnectedComponent, (φ.connectedComponentEquiv C).supp = φ '' C.supp := by
    intro C
    ext w
    rw [ConnectedComponent.mem_supp_iff, Iso.connectedComponentEquiv_apply,
      ← ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map, ← ConnectedComponent.mem_supp_iff]
    exact ⟨fun hw ↦ ⟨φ.symm w, hw, φ.apply_symm_apply w⟩,
      by rintro ⟨v, hv, rfl⟩; simpa using hv⟩
  let e : G.oddComponents ≃ H.oddComponents :=
    { toFun := fun ⟨C, hC⟩ ↦ ⟨φ.connectedComponentEquiv C, by
        change Odd (φ.connectedComponentEquiv C).supp.ncard
        rw [hsupp C, Set.ncard_image_of_injective _ φ.injective]
        exact hC⟩
      invFun := fun ⟨K, hK⟩ ↦ ⟨φ.connectedComponentEquiv.symm K, by
        change Odd (φ.connectedComponentEquiv.symm K).supp.ncard
        have hK' : Odd (φ.connectedComponentEquiv (φ.connectedComponentEquiv.symm K)).supp.ncard :=
          by simpa using hK
        rwa [hsupp, Set.ncard_image_of_injective _ φ.injective] at hK'⟩
      left_inv := fun ⟨C, _⟩ ↦ Subtype.ext (φ.connectedComponentEquiv.left_inv C)
      right_inv := fun ⟨K, _⟩ ↦ Subtype.ext (φ.connectedComponentEquiv.right_inv K) }
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e

/-- `G.oddComponentsCard B` equals `(G.induce (B : Set V)ᶜ).oddComponents.ncard`, identifying the
subgraph vertex-deletion carrier with the induced complement carrier `G.induce (B : Set V)ᶜ`. -/
theorem oddComponentsCard_eq_ncard_oddComponents_induce_compl (G : SimpleGraph V) (B : Finset V) :
    G.oddComponentsCard B = (G.induce (B : Set V)ᶜ).oddComponents.ncard :=
  oddComponents_ncard_congr (deleteVertsTopInduceComplIso G (B : Set V))

/-- Graph isomorphisms preserve `oddComponentsCard` along mapped vertex subsets. -/
theorem oddComponentsCard_congr {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) (B : Finset V) :
    G.oddComponentsCard B = H.oddComponentsCard (B.map φ.toEquiv.toEmbedding) := by
  rw [oddComponentsCard_def, oddComponentsCard_def]
  let ψ : G.induce (B : Set V)ᶜ ≃g H.induce ((B.map φ.toEquiv.toEmbedding : Finset W) : Set W)ᶜ :=
    { toFun := fun x ↦ ⟨φ x.val, fun h ↦ by
        rw [Finset.mem_coe, Finset.mem_map] at h
        obtain ⟨v, hv, hvEq⟩ := h
        exact x.property (φ.injective hvEq ▸ hv)⟩
      invFun := fun y ↦ ⟨φ.symm y.val, fun hB ↦ y.property (by
        rw [Finset.mem_coe, Finset.mem_map]
        exact ⟨φ.symm y.val, hB, φ.apply_symm_apply y.val⟩)⟩
      left_inv := fun x ↦ Subtype.ext (φ.left_inv x.val)
      right_inv := fun y ↦ Subtype.ext (φ.right_inv y.val)
      map_rel_iff' := φ.map_rel_iff }
  exact oddComponents_ncard_congr
    (((deleteVertsTopInduceComplIso G (B : Set V)).trans ψ).trans
      (deleteVertsTopInduceComplIso H (B.map φ.toEquiv.toEmbedding : Set W)).symm)

/-- Deleting the empty finset counts the odd connected components of `G` itself. -/
@[simp]
theorem oddComponentsCard_empty (G : SimpleGraph V) :
    G.oddComponentsCard ∅ = G.oddComponents.ncard := by
  rw [oddComponentsCard_def, Finset.coe_empty]
  let φ : ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).coe ≃g G :=
    { toFun := Subtype.val
      invFun := fun v ↦ ⟨v, ⟨Set.mem_univ v, Set.notMem_empty v⟩⟩
      left_inv := fun _ ↦ Subtype.ext rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := by
        intro x y
        change G.Adj x.val y.val ↔ ((⊤ : G.Subgraph).deleteVerts (∅ : Set V)).Adj x.val y.val
        rw [Subgraph.deleteVerts_adj]
        exact ⟨fun h ↦ ⟨x.property.1, x.property.2, y.property.1, y.property.2, h⟩, fun h ↦
            h.2.2.2.2⟩ }
  exact oddComponents_ncard_congr φ

/-- A finset `B` is a Tutte violator of `G` if and only if `B.card < G.oddComponentsCard B`. -/
theorem isTutteViolator_coe_iff {G : SimpleGraph V} {B : Finset V} :
    G.IsTutteViolator (B : Set V) ↔ B.card < G.oddComponentsCard B := by
  rw [IsTutteViolator, Set.ncard_coe_finset, oddComponentsCard_def]

/-- Parity of `G.oddComponentsCard B`: `Fintype.card V - B.card` is odd if and only if
`G.oddComponentsCard B` is odd. -/
theorem odd_card_sub_iff_odd_oddComponentsCard [Fintype V] (G : SimpleGraph V) (B : Finset V) :
    Odd (Fintype.card V - B.card) ↔ Odd (G.oddComponentsCard B) := by
  classical
  rw [oddComponentsCard_def, odd_ncard_oddComponents]
  have hcard : Nat.card ((⊤ : G.Subgraph).deleteVerts (B : Set V)).verts =
      Fintype.card V - B.card := by
    rw [Nat.card_congr (Set.equivOfEq (Subgraph.deleteVerts_verts :
        ((⊤ : G.Subgraph).deleteVerts (B : Set V)).verts = (⊤ : G.Subgraph).verts \ (B : Set V))),
      Nat.card_coe_set_eq, Subgraph.verts_top,
      show (Set.univ \ (B : Set V)) = ((Finset.univ \ B : Finset V) : Set V) by ext; simp,
      Set.ncard_coe_finset, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ]
  rw [hcard]

/-- If `A : Fin m → Finset V` are pairwise disjoint nonempty induced-connected subsets of `V \ B`
covering `V \ B` with no `G`-edges between distinct `A i` and `A j`, then `G.oddComponentsCard B`
equals the number of indices `i : Fin m` with `Odd (A i).card`. -/
theorem oddComponentsCard_eq_card_filter_odd_of_components {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (hdisjB : ∀ i, Disjoint B (A i))
    (hpair : Pairwise (Function.onFun Disjoint A))
    (hcov : ∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i)
    (hconn : ∀ i, (G.induce (A i : Set V)).Connected)
    (hno : ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) :
    G.oddComponentsCard B = (Finset.univ.filter fun i : Fin m ↦ Odd (A i).card).card := by
  classical
  let K := ((⊤ : G.Subgraph).deleteVerts (B : Set V)).coe
  have hv_notB : ∀ (i : Fin m) {u : V}, u ∈ A i → u ∉ (B : Set V) := fun i u hu huB ↦
    Finset.disjoint_left.mp (hdisjB i) huB hu
  let mkV (i : Fin m) (x : (A i : Set V)) : ((⊤ : G.Subgraph).deleteVerts (B : Set V)).verts :=
    ⟨x.val, ⟨Set.mem_univ _, hv_notB i x.property⟩⟩
  have hrep : ∀ i : Fin m, ∃ x : (A i : Set V), True := fun i ↦ by
    obtain ⟨x⟩ := (hconn i).nonempty
    exact ⟨x, trivial⟩
  let toComp (i : Fin m) : K.ConnectedComponent :=
    K.connectedComponentMk (mkV i (hrep i).choose)
  have hwalk_stay : ∀ {i : Fin m} {a b : ((⊤ : G.Subgraph).deleteVerts (B : Set V)).verts},
      K.Walk a b → a.val ∈ A i → b.val ∈ A i := by
    intro i a b p
    induction p with
    | nil => exact id
    | @cons a c b hac p ih =>
      intro ha
      have hacG : G.Adj a.val c.val := (Subgraph.deleteVerts_adj.mp hac).2.2.2.2
      rcases hcov c.val with hcB | ⟨j, hcj⟩
      · exact (c.property.2 hcB).elim
      · by_cases hij : i = j
        · exact ih (hij ▸ hcj)
        · exact (hno hij ha hcj hacG).elim
  have hwalk_lift : ∀ {i : Fin m} {x y : (A i : Set V)},
      (G.induce (A i : Set V)).Walk x y → K.Reachable (mkV i x) (mkV i y) := by
    intro i x y p
    induction p with
    | nil => exact Reachable.refl _
    | @cons x z y hxz p ih =>
      have hKadj : K.Adj (mkV i x) (mkV i z) :=
        Subgraph.deleteVerts_adj.mpr ⟨trivial, hv_notB i x.property, trivial, hv_notB i
            z.property, hxz⟩
      exact hKadj.reachable.trans ih
  have hsupp : ∀ i : Fin m, ∀ z : ((⊤ : G.Subgraph).deleteVerts (B : Set V)).verts,
      z ∈ (toComp i).supp ↔ z.val ∈ A i := by
    intro i z
    rw [ConnectedComponent.mem_supp_iff]
    dsimp only [toComp]
    rw [ConnectedComponent.eq]
    constructor
    · intro h
      obtain ⟨p⟩ := h.symm
      exact hwalk_stay p (hrep i).choose.property
    · intro hz
      obtain ⟨p⟩ := (hconn i).preconnected ⟨z.val, hz⟩ (hrep i).choose
      exact hwalk_lift p
  have htoComp_inj : Function.Injective toComp := by
    intro i j hij
    obtain ⟨x⟩ := (hconn i).nonempty
    have hx_j : (mkV i x).val ∈ A j :=
        (hsupp j (mkV i x)).mp (hij ▸ (hsupp i (mkV i x)).mpr x.property)
    by_contra hne
    exact Finset.disjoint_left.mp (hpair hne) x.property hx_j
  have htoComp_surj : Function.Surjective toComp := by
    intro C
    obtain ⟨z, hzC⟩ := C.nonempty_supp
    rcases hcov z.val with hzB | ⟨i, hzi⟩
    · exact (z.property.2 hzB).elim
    · refine ⟨i, ConnectedComponent.supp_injective ?_⟩
      ext w
      have hw1 : w ∈ (toComp i).supp ↔ K.Reachable w z := by
        have hz_i : K.connectedComponentMk z = toComp i :=
          (ConnectedComponent.mem_supp_iff _ _).mp ((hsupp i z).mpr hzi)
        rw [ConnectedComponent.mem_supp_iff, ← hz_i, ConnectedComponent.eq]
      have hw2 : w ∈ C.supp ↔ K.Reachable w z := by
        have hz_C : K.connectedComponentMk z = C := (ConnectedComponent.mem_supp_iff _ _).mp hzC
        rw [ConnectedComponent.mem_supp_iff, ← hz_C, ConnectedComponent.eq]
      exact hw1.trans hw2.symm
  have hsupp_ncard : ∀ i : Fin m, (toComp i).supp.ncard = (A i).card := by
    intro i
    have himg : Subtype.val '' (toComp i).supp = (A i : Set V) := by
      ext v
      simp only [Set.mem_image, Finset.mem_coe]
      constructor
      · rintro ⟨z, hz, rfl⟩
        exact (hsupp i z).mp hz
      · intro hv
        exact ⟨⟨v, ⟨Set.mem_univ _, hv_notB i hv⟩⟩, (hsupp i _).mpr hv, rfl⟩
    rw [← Set.ncard_coe_finset, ← himg, Set.ncard_image_of_injective _ Subtype.val_injective]
  let eqv : Fin m ≃ K.ConnectedComponent := Equiv.ofBijective toComp ⟨htoComp_inj, htoComp_surj⟩
  let oddEqv : {i : Fin m // Odd (A i).card} ≃ K.oddComponents :=
    { toFun := fun ⟨i, hi⟩ ↦ ⟨eqv i, by change Odd (toComp i).supp.ncard; rwa [hsupp_ncard i]⟩
      invFun := fun ⟨C, hC⟩ ↦ ⟨eqv.symm C, by
        have hC' : Odd (toComp (eqv.symm C)).supp.ncard := by
          have heq : toComp (eqv.symm C) = C := eqv.apply_symm_apply C
          rw [heq]; exact hC
        rwa [hsupp_ncard] at hC'⟩
      left_inv := fun ⟨i, _⟩ ↦ Subtype.ext (eqv.left_inv i)
      right_inv := fun ⟨C, _⟩ ↦ Subtype.ext (eqv.right_inv C) }
  rw [oddComponentsCard_def, ← Nat.card_coe_set_eq, ← Nat.card_congr oddEqv,
    Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- For every `B : Finset V`, the connected components of `G - B` can be enumerated as
`A : Fin m → Finset V` in antitone (nonincreasing) cardinality order. -/
theorem exists_antitone_components_deleteVerts [Finite V] (G : SimpleGraph V) (B : Finset V) :
    ∃ (m : ℕ) (A : Fin m → Finset V),
      (∀ i, Disjoint B (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) ∧
      (∀ i, (G.induce (A i : Set V)).Connected) ∧
      (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) ∧
      Antitone (fun i ↦ (A i).card) := by
  classical
  cases nonempty_fintype V
  let K := ((⊤ : G.Subgraph).deleteVerts (B : Set V)).coe
  let compFinset (C : K.ConnectedComponent) : Finset V :=
    (Subtype.val '' C.supp).toFinset
  have hmem_cf : ∀ (C : K.ConnectedComponent) (v : V),
      v ∈ compFinset C ↔ ∃ hv : v ∉ (B : Set V),
        K.connectedComponentMk ⟨v, ⟨Set.mem_univ _, hv⟩⟩ = C := by
    intro C v
    simp only [compFinset, Set.mem_toFinset, Set.mem_image, ConnectedComponent.mem_supp_iff]
    exact ⟨fun ⟨z, hz, hzv⟩ ↦ ⟨hzv ▸ z.property.2, by subst hzv; exact hz⟩,
      fun ⟨hv, hC⟩ ↦ ⟨⟨v, ⟨Set.mem_univ _, hv⟩⟩, hC, rfl⟩⟩
  have hcf_inj : Function.Injective compFinset := by
    intro C₁ C₂ hEq
    refine ConnectedComponent.supp_injective ?_
    ext z
    have hiff := Finset.ext_iff.mp hEq z.val
    rw [hmem_cf, hmem_cf] at hiff
    rw [ConnectedComponent.mem_supp_iff, ConnectedComponent.mem_supp_iff]
    exact ⟨fun h1 ↦ (hiff.mp ⟨z.property.2, h1⟩).2, fun h2 ↦ (hiff.mpr ⟨z.property.2, h2⟩).2⟩
  let m := Fintype.card K.ConnectedComponent
  let e0 : Fin m ≃ K.ConnectedComponent := (Fintype.equivFin K.ConnectedComponent).symm
  let A0 : Fin m → Finset V := fun i ↦ compFinset (e0 i)
  let σ : Equiv.Perm (Fin m) := Tuple.sort (fun i : Fin m ↦ OrderDual.toDual (A0 i).card)
  let A : Fin m → Finset V := fun i ↦ A0 (σ i)
  have hA_inj : Function.Injective (fun i ↦ e0 (σ i)) := e0.injective.comp σ.injective
  have hA_surj : Function.Surjective (fun i ↦ e0 (σ i)) := e0.surjective.comp σ.surjective
  refine ⟨m, A, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    refine Finset.disjoint_left.mpr fun v hvB hvA ↦ ?_
    obtain ⟨hvNotB, _⟩ := (hmem_cf (e0 (σ i)) v).mp hvA
    exact hvNotB hvB
  · intro i j hij
    refine Finset.disjoint_left.mpr fun v hvi hvj ↦ hij ?_
    obtain ⟨hv1, hc1⟩ := (hmem_cf (e0 (σ i)) v).mp hvi
    obtain ⟨_, hc2⟩ := (hmem_cf (e0 (σ j)) v).mp hvj
    exact hA_inj (hc1.symm.trans hc2)
  · intro v
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · refine Or.inr ?_
      obtain ⟨i, hi⟩ := hA_surj (K.connectedComponentMk ⟨v, ⟨Set.mem_univ _, hvB⟩⟩)
      exact ⟨i, (hmem_cf (e0 (σ i)) v).mpr ⟨hvB, hi.symm⟩⟩
  · intro i
    obtain ⟨z, hz⟩ := (e0 (σ i)).nonempty_supp
    have hzA : z.val ∈ A i := (hmem_cf (e0 (σ i)) z.val).mpr
      ⟨z.property.2, (ConnectedComponent.mem_supp_iff _ _).mp hz⟩
    have : Nonempty (A i : Set V) := ⟨⟨z.val, hzA⟩⟩
    refine Connected.mk fun x y ↦ ?_
    obtain ⟨hxNotB, hxC⟩ := (hmem_cf (e0 (σ i)) x.val).mp x.property
    obtain ⟨hyNotB, hyC⟩ := (hmem_cf (e0 (σ i)) y.val).mp y.property
    have hKreach :
        K.Reachable ⟨x.val, ⟨Set.mem_univ _, hxNotB⟩⟩ ⟨y.val, ⟨Set.mem_univ _, hyNotB⟩⟩ :=
      ConnectedComponent.eq.mp (hxC.trans hyC.symm)
    obtain ⟨p⟩ := hKreach
    have hwalk : ∀ {a b : ((⊤ : G.Subgraph).deleteVerts (B : Set V)).verts},
        K.Walk a b → (ha : a.val ∈ A i) → (hb : b.val ∈ A i) →
        (G.induce (A i : Set V)).Reachable ⟨a.val, ha⟩ ⟨b.val, hb⟩ := by
      intro a b q
      induction q with
      | nil => intro ha _; exact Reachable.refl _
      | @cons a c b hac q ih =>
        intro ha hb
        obtain ⟨haNotB, haC⟩ := (hmem_cf (e0 (σ i)) a.val).mp ha
        have hcC : K.connectedComponentMk c = e0 (σ i) :=
          (ConnectedComponent.sound hac.reachable).symm.trans haC
        have hcA : c.val ∈ A i := (hmem_cf (e0 (σ i)) c.val).mpr ⟨c.property.2, hcC⟩
        have hacG : (G.induce (A i : Set V)).Adj ⟨a.val, ha⟩ ⟨c.val, hcA⟩ :=
          (Subgraph.deleteVerts_adj.mp hac).2.2.2.2
        exact hacG.reachable.trans (ih hcA hb)
    exact hwalk p x.property y.property
  · intro i j hij u hu v hv huv
    obtain ⟨huNotB, huC⟩ := (hmem_cf (e0 (σ i)) u).mp hu
    obtain ⟨hvNotB, hvC⟩ := (hmem_cf (e0 (σ j)) v).mp hv
    have hKadj : K.Adj ⟨u, ⟨Set.mem_univ _, huNotB⟩⟩ ⟨v, ⟨Set.mem_univ _, hvNotB⟩⟩ :=
      Subgraph.deleteVerts_adj.mpr ⟨trivial, huNotB, trivial, hvNotB, huv⟩
    exact hij (hA_inj (huC.symm.trans ((ConnectedComponent.sound hKadj.reachable).trans hvC)))
  · intro i j hij
    exact Tuple.monotone_sort (fun k : Fin m ↦ OrderDual.toDual (A0 k).card) hij

end OddComponentsCard

/-! ### 2. Separated-Partition and Universal Tutte–Berge Matching Upper Bounds -/

section SeparatedPartitionBound

variable {V : Type*}

/-- **Separated-cover matching upper bound**: if `B : Finset V` and subsets `A : Fin m → Finset V`
cover `V` with no edges of `G` having one endpoint in `A i` and the other in `A j` for `i ≠ j`
(without requiring `B` and `A i` to be disjoint, `A` to be pairwise disjoint, or `G[A i]` to be
connected), then `G.maxMatchingSize ≤ B.card + ∑ i, (A i).card / 2`. -/
theorem maxMatchingSize_le_card_add_sum_div_two_of_separated_partition [Fintype V]
    {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (hcov : ∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i)
    (hno : ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) :
    G.maxMatchingSize ≤ B.card + ∑ i, (A i).card / 2 := by
  classical
  refine maxMatchingSize_le_iff.mpr fun M hM ↦ ?_
  let MB : Finset (Sym2 V) := M.filter fun e ↦ ∃ b ∈ B, b ∈ e
  let MR : Finset (Sym2 V) := M.filter fun e ↦ ¬ ∃ b ∈ B, b ∈ e
  have hMsplit : M.card = MB.card + MR.card := (Finset.card_filter_add_card_filter_not _).symm
  have hMB_le : MB.card ≤ B.card := by
    let pickB : {e // e ∈ MB} → B := fun ⟨e, he⟩ ↦
      have hex : ∃ b ∈ B, b ∈ e := (Finset.mem_filter.mp he).2
      ⟨hex.choose, hex.choose_spec.1⟩
    have hpick_inj : Function.Injective pickB := by
      rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ hEq
      have hex₁ : ∃ b ∈ B, b ∈ e₁ := (Finset.mem_filter.mp he₁).2
      have hex₂ : ∃ b ∈ B, b ∈ e₂ := (Finset.mem_filter.mp he₂).2
      have hb_eq : hex₁.choose = hex₂.choose := congrArg Subtype.val hEq
      exact Subtype.ext (hM.eq_of_mem (Finset.mem_filter.mp he₁).1 (Finset.mem_filter.mp he₂).1
        hex₁.choose_spec.2 (hb_eq ▸ hex₂.choose_spec.2))
    simpa [Fintype.card_coe] using Fintype.card_le_of_injective pickB hpick_inj
  let Mi (i : Fin m) : Finset (Sym2 V) := MR.filter fun e ↦ ∀ v ∈ e, v ∈ A i
  have hMR_sub : MR ⊆ Finset.univ.biUnion Mi := by
    intro e he
    obtain ⟨heM, hnotB⟩ := Finset.mem_filter.mp he
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := hM.1 heM
    have huNotB : u ∉ B := fun huB ↦ hnotB ⟨u, huB, Sym2.mem_mk_left u v⟩
    have hvNotB : v ∉ B := fun hvB ↦ hnotB ⟨v, hvB, Sym2.mem_mk_right u v⟩
    obtain ⟨i, hui⟩ := (hcov u).resolve_left huNotB
    obtain ⟨j, hvj⟩ := (hcov v).resolve_left hvNotB
    have hij : i = j := by_contra fun hne ↦ hno hne hui hvj huv
    subst hij
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨he, ?_⟩⟩
    intro w hw
    rcases Sym2.mem_iff.mp hw with rfl | rfl
    · exact hui
    · exact hvj
  have hMi_le : ∀ i : Fin m, (Mi i).card ≤ (A i).card / 2 := by
    intro i
    have hMi_match : G.IsMatchingSet (Mi i : Set (Sym2 V)) :=
      hM.mono fun e he ↦ (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).1
    have hverts_sub : edgeMatchingVerts (Mi i) ⊆ A i := by
      intro v hv
      obtain ⟨e, he, hve⟩ := mem_edgeMatchingVerts_iff.mp hv
      exact (Finset.mem_filter.mp he).2 v hve
    have h2card : 2 * (Mi i).card ≤ (A i).card := by
      rw [← hMi_match.card_edgeMatchingVerts]
      exact Finset.card_le_card hverts_sub
    omega
  have hMR_le : MR.card ≤ ∑ i, (A i).card / 2 :=
    (Finset.card_le_card hMR_sub).trans
      (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ ↦ hMi_le i))
  omega

/-- Odd-block specialization of `maxMatchingSize_le_card_add_sum_div_two_of_separated_partition`:
if `B : Finset V` and odd-cardinality subsets `A : Fin m → Finset V` cover `V` with no edges of `G`
having one endpoint in `A i` and the other in `A j` for `i ≠ j`, then
`G.maxMatchingSize ≤ B.card + ∑ i, ((A i).card - 1) / 2`. -/
theorem maxMatchingSize_le_card_add_sum_sub_one_div_two_of_separated_partition [Fintype V]
    {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (hcov : ∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i)
    (hno : ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v)
    (hodd : ∀ i, Odd (A i).card) :
    G.maxMatchingSize ≤ B.card + ∑ i, ((A i).card - 1) / 2 := by
  have hdiv : ∀ i, (A i).card / 2 = ((A i).card - 1) / 2 := fun i ↦ by
    obtain ⟨q, hq⟩ := hodd i
    omega
  simpa [hdiv] using
    maxMatchingSize_le_card_add_sum_div_two_of_separated_partition hcov hno

private lemma card_add_sum_card_of_partition [Fintype V] {B : Finset V} {m : ℕ}
    {A : Fin m → Finset V} (hdisjB : ∀ i, Disjoint B (A i))
    (hpair : Pairwise (Function.onFun Disjoint A)) (hcov : ∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) :
    B.card + ∑ i, (A i).card = Fintype.card V := by
  classical
  have hdisj_union : Disjoint B (Finset.univ.biUnion A) :=
    (Finset.disjoint_biUnion_right B Finset.univ A).mpr fun i _ ↦ hdisjB i
  have hunion_univ : B ∪ Finset.univ.biUnion A = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact hcov v
  rw [← Finset.card_biUnion (fun i _ j _ hij ↦ hpair hij),
    ← Finset.card_union_of_disjoint hdisj_union, hunion_univ, Finset.card_univ]

/-- **Universal Tutte–Berge upper bound**: for every `B : Finset V`,
`2 * G.maxMatchingSize + G.oddComponentsCard B ≤ Fintype.card V + B.card`. -/
theorem two_mul_maxMatchingSize_add_oddComponentsCard_le [Fintype V] (G : SimpleGraph V)
    (B : Finset V) :
    2 * G.maxMatchingSize + G.oddComponentsCard B ≤ Fintype.card V + B.card := by
  classical
  obtain ⟨m, A, hdisjB, hpair, hcov, hconn, hno, _⟩ := G.exists_antitone_components_deleteVerts B
  have hmatch :=
    maxMatchingSize_le_card_add_sum_div_two_of_separated_partition (G := G) hcov hno
  have hodd_eq := oddComponentsCard_eq_card_filter_odd_of_components (G := G)
    hdisjB hpair hcov hconn hno
  have hpart := card_add_sum_card_of_partition hdisjB hpair hcov
  have hsum_ident : (2 * ∑ i, (A i).card / 2) +
      (Finset.univ.filter fun i : Fin m ↦ Odd (A i).card).card = ∑ i, (A i).card := by
    rw [Finset.mul_sum, Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rcases Nat.even_or_odd (A i).card with ⟨q, hq⟩ | ⟨q, hq⟩
    · have hnodd : ¬ Odd (A i).card := by rw [Nat.not_odd_iff_even]; exact ⟨q, hq⟩
      simp only [hnodd, ↓reduceIte]; omega
    · have hiodd : Odd (A i).card := ⟨q, hq⟩
      simp only [hiodd, ↓reduceIte]; omega
  rw [hodd_eq]
  omega

/-- Division form of the universal Tutte–Berge upper bound: for every `B : Finset V`,
`G.maxMatchingSize ≤ (Fintype.card V + B.card - G.oddComponentsCard B) / 2`. -/
theorem maxMatchingSize_le_card_add_sub_oddComponentsCard_div_two [Fintype V] (G : SimpleGraph V)
    (B : Finset V) :
    G.maxMatchingSize ≤ (Fintype.card V + B.card - G.oddComponentsCard B) / 2 := by
  have h := G.two_mul_maxMatchingSize_add_oddComponentsCard_le B
  omega

end SeparatedPartitionBound

/-! ### 3. The Tutte–Berge Minimax Theorem -/

section TutteBergeMinimax

variable {V : Type*}

/-- Deleting the Gallai–Edmonds barrier `G.gallaiEdmondsA Finset.univ` leaves an odd-component
count equal to `(G.gallaiEdmondsComps Finset.univ).card`. -/
theorem oddComponentsCard_gallaiEdmondsA_eq [Fintype V] (G : SimpleGraph V) :
    G.oddComponentsCard (G.gallaiEdmondsA Finset.univ) =
      (G.gallaiEdmondsComps Finset.univ).card := by
  classical
  set D := G.gallaiEdmondsD Finset.univ
  set B := G.gallaiEdmondsA Finset.univ
  set Comps := G.gallaiEdmondsComps Finset.univ
  set C := Finset.univ \ (D ∪ B)
  obtain ⟨hCbasic, hCclosed, hCdisj, hCun⟩ := G.gallaiEdmondsComps_props Finset.univ
  obtain ⟨hCodd, _⟩ := G.gallai_edmonds_structure Finset.univ
  have hdisjDB := G.disjoint_gallaiEdmondsD_gallaiEdmondsA Finset.univ
  have hno_DC : ∀ u ∈ D, ∀ v ∈ C, ¬ G.Adj u v := by
    intro u huD v hvC huv
    have hvNot : v ∉ D ∪ B := (Finset.mem_sdiff.mp hvC).2
    have hvNotD : v ∉ D := fun h ↦ hvNot (Finset.mem_union_left _ h)
    have hvNotB : v ∉ B := fun h ↦ hvNot (Finset.mem_union_right _ h)
    exact hvNotB (mem_gallaiEdmondsA.mpr ⟨Finset.mem_univ v, hvNotD, u, huD, huv⟩)
  obtain ⟨mC, AC, hAC_disj, hAC_pair, hAC_cov, hAC_conn, hAC_no, _⟩ :=
    G.exists_antitone_components_deleteVerts (D ∪ B)
  have hAC_subC : ∀ j : Fin mC, AC j ⊆ C := fun j u hu ↦
    Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, fun hDB ↦
      Finset.disjoint_left.mp (hAC_disj j) hDB hu⟩
  have hAC_even : ∀ j : Fin mC, Even (AC j).card := by
    obtain ⟨m, hm, hmmax⟩ := G.exists_isMatchOn_maxMatchedOn Finset.univ
    obtain ⟨hAtight, _⟩ := G.gallai_edmonds_tightness hm hmmax
    intro j
    have hm_in_ACj : ∀ u ∈ AC j, ∃ v ∈ AC j, m u = some v := by
      intro u hu
      have huC : u ∈ C := hAC_subC j hu
      have huNotDB : u ∉ D ∪ B := (Finset.mem_sdiff.mp huC).2
      have huNotD : u ∉ D := fun h ↦ huNotDB (Finset.mem_union_left _ h)
      have huNotB : u ∉ B := fun h ↦ huNotDB (Finset.mem_union_right _ h)
      have hmu_some : (m u).isSome := by
        by_contra hnone
        exact huNotD (mem_gallaiEdmondsD.mpr ⟨Finset.mem_univ u, m, hm, hmmax,
          Option.not_isSome_iff_eq_none.mp hnone⟩)
      obtain ⟨v, huv⟩ := Option.isSome_iff_exists.mp hmu_some
      have hadj : G.Adj u v := (hm.1 u v huv).2.2
      have hvNotD : v ∉ D := fun hvD ↦ hno_DC v hvD u huC hadj.symm
      have hvNotB : v ∉ B := fun hvB ↦ by
        obtain ⟨w, hwD, hvw⟩ := hAtight v hvB
        have hwu : w = u := Option.some.inj (hvw.symm.trans (hm.2 u v huv))
        exact huNotD (hwu ▸ hwD)
      have hvNotDB : v ∉ D ∪ B := fun hDB ↦ by
        rcases Finset.mem_union.mp hDB with hv1 | hv2
        · exact hvNotD hv1
        · exact hvNotB hv2
      obtain ⟨j', hvj'⟩ := (hAC_cov v).resolve_left hvNotDB
      have hjj' : j = j' := by_contra fun hne ↦ hAC_no hne hu hvj' hadj
      exact ⟨v, hjj' ▸ hvj', huv⟩
    let mj : V → Option V := fun x ↦ if x ∈ AC j then m x else none
    have hmj : G.IsMatchOn (AC j) mj := by
      refine ⟨fun x y hxy ↦ ?_, fun x y hxy ↦ ?_⟩
      · dsimp only [mj] at hxy; split_ifs at hxy with hx
        obtain ⟨y', hy', hxy'⟩ := hm_in_ACj x hx
        have hyy' : y = y' := Option.some.inj (hxy.symm.trans hxy')
        exact ⟨hx, hyy' ▸ hy', (hm.1 x y hxy).2.2⟩
      · dsimp only [mj] at hxy ⊢; split_ifs at hxy with hx
        obtain ⟨y', hy', hxy'⟩ := hm_in_ACj x hx
        have hyy' : y = y' := Option.some.inj (hxy.symm.trans hxy')
        simp [hyy' ▸ hy', hm.2 x y hxy]
    have hmj_all : matchedOn (AC j) mj = (AC j).card := by
      rw [matchedOn_def]
      congr 1
      ext x
      simp only [Finset.mem_filter, mj]
      refine ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, ?_⟩⟩
      obtain ⟨y, _, hxy⟩ := hm_in_ACj x hx
      simp [hx, hxy]
    exact hmj_all ▸ even_matchedOn hmj
  let kD := Fintype.card {K // K ∈ Comps}
  have hkD_eq : kD = Comps.card := Fintype.card_coe Comps
  let eD : Fin kD ≃ {K // K ∈ Comps} := (Fintype.equivFin {K // K ∈ Comps}).symm
  let Aall : Fin (kD + mC) → Finset V :=
    Fin.append (fun i : Fin kD ↦ (eD i).val) AC
  have hAall_disjB : ∀ idx : Fin (kD + mC), Disjoint B (Aall idx) := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · simp only [Aall, Fin.append_left]
      exact Finset.disjoint_of_subset_right (hCbasic _ (eD i).property).2.1 hdisjDB.symm
    · simp only [Aall, Fin.append_right]
      exact Finset.disjoint_of_subset_left Finset.subset_union_right (hAC_disj j)
  have hAall_pair : Pairwise (Function.onFun Disjoint Aall) := by
    intro idx₁ idx₂ hne
    rcases Fin.addCases (m := kD) (n := mC)
      (motive := fun x ↦ ∀ y, x ≠ y → Disjoint (Aall x) (Aall y))
      (fun i₁ ↦ Fin.addCases
        (fun i₂ hne' ↦ by
          simp only [Aall, Fin.append_left]
          refine hCdisj (eD i₁).property (eD i₂).property fun hEq ↦ hne' ?_
          exact congrArg (Fin.castAdd mC) (eD.injective (Subtype.ext hEq)))
        (fun j₂ _ ↦ by
          simp only [Aall, Fin.append_left, Fin.append_right]
          exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
            (Finset.mem_sdiff.mp (hAC_subC j₂ hv₂)).2
              (Finset.mem_union_left _ ((hCbasic _ (eD i₁).property).2.1 hv₁))))
      (fun j₁ ↦ Fin.addCases
        (fun i₂ _ ↦ by
          simp only [Aall, Fin.append_left, Fin.append_right]
          exact Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦
            (Finset.mem_sdiff.mp (hAC_subC j₁ hv₁)).2
              (Finset.mem_union_left _ ((hCbasic _ (eD i₂).property).2.1 hv₂)))
        (fun j₂ hne' ↦ by
          simp only [Aall, Fin.append_right]
          exact hAC_pair fun hEq ↦ hne' (congrArg (Fin.natAdd kD) hEq)))
      idx₁ idx₂ hne with h
    exact h
  have hAall_cov : ∀ v : V, v ∈ B ∨ ∃ idx : Fin (kD + mC), v ∈ Aall idx := by
    intro v
    by_cases hvB : v ∈ B
    · exact Or.inl hvB
    · refine Or.inr ?_
      by_cases hvD : v ∈ D
      · have hvU : v ∈ Comps.biUnion id := hCun ▸ hvD
        obtain ⟨K, hK, hvK⟩ := Finset.mem_biUnion.mp hvU
        let i := eD.symm ⟨K, hK⟩
        refine ⟨Fin.castAdd mC i, ?_⟩
        rw [show Aall (Fin.castAdd mC i) = (eD i).val from Fin.append_left _ _ i]
        simpa [i] using hvK
      · have hvNotDB : v ∉ D ∪ B := fun h ↦ by
          rcases Finset.mem_union.mp h with h1 | h2
          · exact hvD h1
          · exact hvB h2
        obtain ⟨j, hvj⟩ := (hAC_cov v).resolve_left hvNotDB
        exact ⟨Fin.natAdd kD j, by simp [Aall, hvj]⟩
  have hAall_conn : ∀ idx : Fin (kD + mC), (G.induce (Aall idx : Set V)).Connected := by
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_)
    · rw [show Aall (Fin.castAdd mC i) = (eD i).val from Fin.append_left _ _ i]
      exact (hCbasic _ (eD i).property).2.2
    · rw [show Aall (Fin.natAdd kD j) = AC j from Fin.append_right _ _ j]
      exact hAC_conn j
  have hAall_no : ∀ ⦃idx₁ idx₂ : Fin (kD + mC)⦄, idx₁ ≠ idx₂ →
      ∀ ⦃u : V⦄, u ∈ Aall idx₁ → ∀ ⦃v : V⦄, v ∈ Aall idx₂ → ¬ G.Adj u v := by
    refine Fin.addCases
      (fun i₁ ↦ Fin.addCases
        (fun i₂ hne u hu v hv huv ↦ by
          simp only [Aall, Fin.append_left] at hu hv
          have hv_i₁ : v ∈ (eD i₁).val :=
            hCclosed _ (eD i₁).property u hu v ((hCbasic _ (eD i₂).property).2.1 hv) huv
          have hKeq : (eD i₁).val = (eD i₂).val := by_contra fun hKne ↦
            Finset.disjoint_left.mp (hCdisj (eD i₁).property (eD i₂).property hKne) hv_i₁ hv
          exact hne (congrArg (Fin.castAdd mC) (eD.injective (Subtype.ext hKeq))))
        (fun j₂ _ u hu v hv huv ↦ by
          simp only [Aall, Fin.append_left, Fin.append_right] at hu hv
          exact hno_DC u ((hCbasic _ (eD i₁).property).2.1 hu) v (hAC_subC j₂ hv) huv))
      (fun j₁ ↦ Fin.addCases
        (fun i₂ _ u hu v hv huv ↦ by
          simp only [Aall, Fin.append_left, Fin.append_right] at hu hv
          exact hno_DC v ((hCbasic _ (eD i₂).property).2.1 hv) u (hAC_subC j₁ hu) huv.symm)
        (fun j₂ hne u hu v hv huv ↦ by
          simp only [Aall, Fin.append_right] at hu hv
          exact hAC_no (fun hEq ↦ hne (congrArg (Fin.natAdd kD) hEq)) hu hv huv))
  rw [oddComponentsCard_eq_card_filter_odd_of_components
    hAall_disjB hAall_pair hAall_cov hAall_conn hAall_no]
  have hfilt : (Finset.univ.filter fun idx : Fin (kD + mC) ↦ Odd (Aall idx).card) =
      Finset.univ.map ⟨Fin.castAdd mC, Fin.castAdd_injective kD mC⟩ := by
    ext idx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx
    · simp only [Aall, Fin.append_left, hCodd _ (eD i).property, true_iff]
      exact ⟨i, rfl⟩
    · simp only [Aall, Fin.append_right]
      have hnodd : ¬ Odd (AC j).card := Nat.not_odd_iff_even.mpr (hAC_even j)
      simp only [hnodd, false_iff]
      rintro ⟨i, hEq⟩
      have hval := congrArg Fin.val hEq
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
  rw [hfilt, Finset.card_map, Finset.card_univ, Fintype.card_fin, hkD_eq]

/-- The Gallai–Edmonds barrier `B = G.gallaiEdmondsA Finset.univ` achieves equality in the
Tutte–Berge upper bound. -/
theorem two_mul_maxMatchingSize_add_oddComponentsCard_gallaiEdmondsA [Fintype V]
    (G : SimpleGraph V) :
    2 * G.maxMatchingSize + G.oddComponentsCard (G.gallaiEdmondsA Finset.univ) =
      Fintype.card V + (G.gallaiEdmondsA Finset.univ).card := by
  have hstruc := (G.gallai_edmonds_structure Finset.univ).2
  rw [Finset.card_univ, ← G.two_mul_maxMatchingSize_eq_maxMatchedOn] at hstruc
  rw [G.oddComponentsCard_gallaiEdmondsA_eq]
  omega

/-- **Tutte–Berge Equality Attainment**: every finite simple graph `G` possesses a barrier
`B : Finset V` satisfying `2 * G.maxMatchingSize + G.oddComponentsCard B = Fintype.card V + B.card`.
-/
theorem exists_two_mul_maxMatchingSize_add_oddComponentsCard_eq [Fintype V] (G : SimpleGraph V) :
    ∃ B : Finset V,
      2 * G.maxMatchingSize + G.oddComponentsCard B = Fintype.card V + B.card :=
  ⟨G.gallaiEdmondsA Finset.univ, G.two_mul_maxMatchingSize_add_oddComponentsCard_gallaiEdmondsA⟩

/-- **Tutte–Berge Theorem**: for any finite simple graph `G`, `G.maxMatchingSize` is bounded above
by `(Fintype.card V + B.card - G.oddComponentsCard B) / 2` for all `B : Finset V`, and equality is
attained by some `B : Finset V`. -/
theorem tutte_berge [Fintype V] (G : SimpleGraph V) :
    (∀ B : Finset V,
      2 * G.maxMatchingSize + G.oddComponentsCard B ≤ Fintype.card V + B.card) ∧
    ∃ B : Finset V,
      2 * G.maxMatchingSize + G.oddComponentsCard B = Fintype.card V + B.card :=
  ⟨G.two_mul_maxMatchingSize_add_oddComponentsCard_le,
    G.exists_two_mul_maxMatchingSize_add_oddComponentsCard_eq⟩

/-- **Tutte–Berge Minimax Formula (`IsLeast` form)**: `G.maxMatchingSize` is the minimum of
`(Fintype.card V + B.card - G.oddComponentsCard B) / 2` over all `B : Finset V`. -/
theorem isLeast_card_add_sub_oddComponentsCard [Fintype V] (G : SimpleGraph V) :
    IsLeast ((fun B : Finset V ↦ (Fintype.card V + B.card - G.oddComponentsCard B) / 2) ''
      Set.univ) G.maxMatchingSize := by
  refine ⟨⟨G.gallaiEdmondsA Finset.univ, Set.mem_univ _, ?_⟩, ?_⟩
  · dsimp only
    have h := G.two_mul_maxMatchingSize_add_oddComponentsCard_gallaiEdmondsA
    omega
  · rintro _ ⟨B, -, rfl⟩
    exact G.maxMatchingSize_le_card_add_sub_oddComponentsCard_div_two B

end TutteBergeMinimax

/-! ### 4. Maximal Tutte–Berge Odd-Component Decomposition (Zero Even Components) -/

section MaximalOddDecomposition

variable {V : Type*}

/-- A *Tutte–Berge odd decomposition* of a finite simple graph `G` consists of a barrier
`B : Finset V` and an antitone-ordered tuple `A : Fin m → Finset V` of all connected components of
`G - B` such that *every* component `A i` has odd cardinality and
`B.card + ∑ i, ((A i).card - 1) / 2 = G.maxMatchingSize`. -/
structure IsTutteBergeOddDecomposition [Fintype V] (G : SimpleGraph V) (B : Finset V)
    {m : ℕ} (A : Fin m → Finset V) : Prop where
  /-- Every component `A i` is disjoint from the barrier `B`. -/
  disjoint_B : ∀ i, Disjoint B (A i)
  /-- Distinct components `A i` and `A j` are disjoint. -/
  pairwise_disjoint : Pairwise (Function.onFun Disjoint A)
  /-- `B` together with `{A i}` covers all vertices of `V`. -/
  cover : ∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i
  /-- Every induced subgraph `G[A i]` is connected (and hence nonempty). -/
  connected : ∀ i, (G.induce (A i : Set V)).Connected
  /-- No edge of `G` crosses between distinct components `A i` and `A j`. -/
  no_cross_adj : ∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v
  /-- Every component `A i` has odd vertex cardinality (zero even components). -/
  odd_card : ∀ i, Odd (A i).card
  /-- The component cardinalities `(A i).card` are ordered nonincreasingly. -/
  antitone_card : Antitone (fun i ↦ (A i).card)
  /-- The matching number equals `|B| + ∑ i, (|A i| - 1) / 2`. -/
  maxMatchingSize_eq : B.card + ∑ i, ((A i).card - 1) / 2 = G.maxMatchingSize

/-- Definitional unfolding of `SimpleGraph.IsTutteBergeOddDecomposition`. -/
theorem isTutteBergeOddDecomposition_def [Fintype V] (G : SimpleGraph V) (B : Finset V)
    {m : ℕ} (A : Fin m → Finset V) :
    G.IsTutteBergeOddDecomposition B A ↔
      (∀ i, Disjoint B (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) ∧
      (∀ i, (G.induce (A i : Set V)).Connected) ∧
      (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) ∧
      (∀ i, Odd (A i).card) ∧
      Antitone (fun i ↦ (A i).card) ∧
      B.card + ∑ i, ((A i).card - 1) / 2 = G.maxMatchingSize :=
  ⟨fun h ↦ ⟨h.disjoint_B, h.pairwise_disjoint, h.cover, h.connected, h.no_cross_adj, h.odd_card,
      h.antitone_card, h.maxMatchingSize_eq⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

@[simp, grind =]
theorem isTutteBergeOddDecomposition_iff [Fintype V] {G : SimpleGraph V} {B : Finset V}
    {m : ℕ} {A : Fin m → Finset V} :
    G.IsTutteBergeOddDecomposition B A ↔
      (∀ i, Disjoint B (A i)) ∧
      Pairwise (Function.onFun Disjoint A) ∧
      (∀ v : V, v ∈ B ∨ ∃ i, v ∈ A i) ∧
      (∀ i, (G.induce (A i : Set V)).Connected) ∧
      (∀ ⦃i j : Fin m⦄, i ≠ j → ∀ ⦃u : V⦄, u ∈ A i → ∀ ⦃v : V⦄, v ∈ A j → ¬ G.Adj u v) ∧
      (∀ i, Odd (A i).card) ∧
      Antitone (fun i ↦ (A i).card) ∧
      B.card + ∑ i, ((A i).card - 1) / 2 = G.maxMatchingSize :=
  isTutteBergeOddDecomposition_def G B A

/-- In any Tutte–Berge odd decomposition, `B.card + ∑ i, (A i).card = Fintype.card V`. -/
theorem IsTutteBergeOddDecomposition.card_add_sum_card [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : G.IsTutteBergeOddDecomposition B A) :
    B.card + ∑ i, (A i).card = Fintype.card V :=
  card_add_sum_card_of_partition h.disjoint_B h.pairwise_disjoint h.cover

/-- Every component `A i` in a Tutte–Berge odd decomposition has positive cardinality. -/
theorem IsTutteBergeOddDecomposition.card_pos [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : G.IsTutteBergeOddDecomposition B A) (i : Fin m) :
    0 < (A i).card :=
  (h.odd_card i).pos

/-- In any Tutte–Berge odd decomposition, `G.oddComponentsCard B = m`. -/
theorem IsTutteBergeOddDecomposition.oddComponentsCard_eq [Fintype V] {G : SimpleGraph V}
    {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : G.IsTutteBergeOddDecomposition B A) :
    G.oddComponentsCard B = m := by
  rw [oddComponentsCard_eq_card_filter_odd_of_components
    h.disjoint_B h.pairwise_disjoint h.cover h.connected h.no_cross_adj]
  have hfilt : (Finset.univ.filter fun i : Fin m ↦ Odd (A i).card) = Finset.univ := by
    ext i; simp [h.odd_card i]
  rw [hfilt, Finset.card_univ, Fintype.card_fin]

/-- Every Tutte–Berge odd decomposition attains equality in the Tutte–Berge formula. -/
theorem IsTutteBergeOddDecomposition.two_mul_maxMatchingSize_add_oddComponentsCard
    [Fintype V] {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : G.IsTutteBergeOddDecomposition B A) :
    2 * G.maxMatchingSize + G.oddComponentsCard B = Fintype.card V + B.card := by
  have hpart := h.card_add_sum_card
  have hm := h.oddComponentsCard_eq
  have hmatch := h.maxMatchingSize_eq
  have h2sum : 2 * ∑ i, ((A i).card - 1) / 2 + m = ∑ i, (A i).card := by
    have hm1 : (m : ℕ) = ∑ _i : Fin m, 1 := by simp
    rw [Finset.mul_sum]
    conv_lhs => rhs; rw [hm1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨q, hq⟩ := h.odd_card i
    omega
  omega

/-- Every connected component of `G.induce (B : Set V)ᶜ` arising from a Tutte–Berge odd
decomposition has odd cardinality. -/
theorem IsTutteBergeOddDecomposition.odd_ncard_supp_induce_compl
    [Fintype V] {G : SimpleGraph V} {B : Finset V} {m : ℕ} {A : Fin m → Finset V}
    (h : G.IsTutteBergeOddDecomposition B A)
    (C : (G.induce (B : Set V)ᶜ).ConnectedComponent) :
    Odd C.supp.ncard := by
  let H := G.induce (B : Set V)ᶜ
  obtain ⟨z, hzC⟩ := C.nonempty_supp
  obtain ⟨i, hzi⟩ := (h.cover z.val).resolve_left z.property
  have hv_notB : ∀ {v : V}, v ∈ A i → v ∉ (B : Set V) := fun hv hvB ↦
    Finset.disjoint_left.mp (h.disjoint_B i) hvB hv
  have hwalk_stay : ∀ {a b : ((B : Set V)ᶜ : Set V)},
      H.Walk a b → a.val ∈ A i → b.val ∈ A i := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons u v _ huv _ ih =>
      apply ih
      obtain ⟨j, hvj⟩ := (h.cover v.val).resolve_left v.property
      by_cases hij : i = j
      · exact hij ▸ hvj
      · exact (h.no_cross_adj hij ha hvj huv).elim
  have hwalk_lift : ∀ {x y : (A i : Set V)},
      (G.induce (A i : Set V)).Walk x y →
        H.Reachable ⟨x.val, hv_notB x.property⟩ ⟨y.val, hv_notB y.property⟩ := by
    intro x y p
    induction p with
    | nil => exact .rfl
    | @cons u v _ huv _ ih =>
      have hadj : H.Adj ⟨u.val, hv_notB u.property⟩ ⟨v.val, hv_notB v.property⟩ := huv
      exact hadj.reachable.trans ih
  have himg : Subtype.val '' C.supp = (A i : Set V) := by
    ext v
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨w, hwC, rfl⟩
      obtain ⟨p⟩ := C.reachable_of_mem_supp hzC hwC
      exact hwalk_stay p hzi
    · intro hv
      refine ⟨⟨v, hv_notB hv⟩, ?_, rfl⟩
      obtain ⟨p⟩ := (h.connected i).preconnected ⟨z.val, hzi⟩ ⟨v, hv⟩
      have hreach : H.Reachable z ⟨v, hv_notB hv⟩ := hwalk_lift p
      exact (ConnectedComponent.mem_supp_iff C _).mpr
        ((ConnectedComponent.sound hreach.symm).trans hzC)
  have hcard : C.supp.ncard = (A i).card := by
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg, Set.ncard_coe_finset]
  exact hcard.symm ▸ h.odd_card i

/-- **Existence of a Maximal Tutte–Berge Odd Decomposition**: every finite simple graph `G` admits
a barrier `B : Finset V` and an antitone-ordered tuple `A : Fin m → Finset V` of odd connected
components of `G - B` satisfying `G.IsTutteBergeOddDecomposition B A`. -/
theorem exists_isTutteBergeOddDecomposition [Fintype V] (G : SimpleGraph V) :
    ∃ (B : Finset V) (m : ℕ) (A : Fin m → Finset V),
      G.IsTutteBergeOddDecomposition B A := by
  classical
  let F : Finset (Finset V) :=
    Finset.univ.filter fun U : Finset V ↦
      2 * G.maxMatchingSize + G.oddComponentsCard U = Fintype.card V + U.card
  have hF_ne : F.Nonempty :=
    ⟨G.gallaiEdmondsA Finset.univ, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, G.two_mul_maxMatchingSize_add_oddComponentsCard_gallaiEdmondsA⟩⟩
  obtain ⟨B, hBF, hBmax⟩ := Finset.exists_max_image F Finset.card hF_ne
  have hBeq : 2 * G.maxMatchingSize + G.oddComponentsCard B = Fintype.card V + B.card :=
    (Finset.mem_filter.mp hBF).2
  obtain ⟨m, A, hdisjB, hpair, hcov, hconn, hno, hanti⟩ :=
    G.exists_antitone_components_deleteVerts B
  have hall_odd : ∀ i : Fin m, Odd (A i).card := by
    intro i₀
    by_contra hnot_odd
    have heven : Even (A i₀).card := Nat.not_odd_iff_even.mp hnot_odd
    obtain ⟨⟨v, hv₀⟩⟩ := (hconn i₀).nonempty
    have hvNotB : v ∉ B := fun hvB ↦ Finset.disjoint_left.mp (hdisjB i₀) hvB hv₀
    let B' : Finset V := insert v B
    have hB'card : B'.card = B.card + 1 := Finset.card_insert_of_notMem hvNotB
    let E' : Finset V := (A i₀).erase v
    have hE'_odd : Odd E'.card := by
      have hpos : 0 < (A i₀).card := Finset.card_pos.mpr ⟨v, hv₀⟩
      have herase : E'.card + 1 = (A i₀).card := by
        rw [Finset.card_erase_of_mem hv₀]; omega
      obtain ⟨q, hq⟩ := heven
      exact ⟨q - 1, by omega⟩
    obtain ⟨mE, AE, _, hAE_pair, hAE_cov, hAE_conn, hAE_no, _⟩ :=
      (G.induce (E' : Set V)).exists_antitone_components_deleteVerts ∅
    have hE'_odd_comps : Odd (Finset.univ.filter fun j : Fin mE ↦ Odd (AE j).card).card := by
      have h1 := (G.induce (E' : Set V)).odd_card_sub_iff_odd_oddComponentsCard ∅
      have hcardE' : Fintype.card (E' : Set V) = E'.card := by
        simp [Fintype.card_coe]
      rw [Finset.card_empty, Nat.sub_zero, hcardE'] at h1
      have h2 := oddComponentsCard_eq_card_filter_odd_of_components
        (G := G.induce (E' : Set V)) (B := ∅) (A := AE)
        (fun _ ↦ Finset.disjoint_empty_left _) hAE_pair hAE_cov hAE_conn hAE_no
      rw [h2] at h1
      exact h1.mp hE'_odd
    have hE'_pos_odd : 1 ≤ (Finset.univ.filter fun j : Fin mE ↦ Odd (AE j).card).card :=
      hE'_odd_comps.pos
    let AE_V (j : Fin mE) : Finset V := (AE j).map (Function.Embedding.subtype _)
    have hAE_V_card : ∀ j : Fin mE, (AE_V j).card = (AE j).card := fun j ↦ Finset.card_map _
    have hAE_V_sub : ∀ j : Fin mE, AE_V j ⊆ E' := by
      intro j u hu
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hu
      exact x.property
    let RemIdx := {i : Fin m // i ≠ i₀}
    let kR := Fintype.card RemIdx
    let eR : Fin kR ≃ RemIdx := (Fintype.equivFin RemIdx).symm
    let A' : Fin (kR + mE) → Finset V :=
      Fin.append (fun r : Fin kR ↦ A (eR r).val) AE_V
    have hA'_disjB' : ∀ idx : Fin (kR + mE), Disjoint B' (A' idx) := by
      refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_)
      · simp only [A', Fin.append_left, B']
        refine Finset.disjoint_insert_left.mpr ⟨fun hvA ↦ ?_, hdisjB (eR r).val⟩
        exact (eR r).property (by_contra fun hne ↦ Finset.disjoint_left.mp (hpair hne) hvA hv₀)
      · simp only [A', Fin.append_right, B']
        refine Finset.disjoint_insert_left.mpr ⟨fun hvAE ↦ ?_, ?_⟩
        · exact (Finset.mem_erase.mp (hAE_V_sub j hvAE)).1 rfl
        · exact Finset.disjoint_of_subset_right
            ((hAE_V_sub j).trans (Finset.erase_subset v (A i₀))) (hdisjB i₀)
    have hA'_pair : Pairwise (Function.onFun Disjoint A') := by
      intro idx₁ idx₂ hne
      rcases Fin.addCases (m := kR) (n := mE)
        (motive := fun x ↦ ∀ y, x ≠ y → Disjoint (A' x) (A' y))
        (fun r₁ ↦ Fin.addCases
          (fun r₂ hne' ↦ by
            simp only [A', Fin.append_left]
            exact hpair fun hEq ↦ hne' (congrArg (Fin.castAdd mE)
              (eR.injective (Subtype.ext hEq))))
          (fun j₂ _ ↦ by
            simp only [A', Fin.append_left, Fin.append_right]
            exact Finset.disjoint_of_subset_right
              ((hAE_V_sub j₂).trans (Finset.erase_subset v (A i₀))) (hpair (eR r₁).property)))
        (fun j₁ ↦ Fin.addCases
          (fun r₂ _ ↦ by
            simp only [A', Fin.append_left, Fin.append_right]
            exact (Finset.disjoint_of_subset_right
              ((hAE_V_sub j₁).trans (Finset.erase_subset v (A i₀))) (hpair (eR r₂).property)).symm)
          (fun j₂ hne' ↦ by
            simp only [A', Fin.append_right, AE_V]
            exact (Finset.disjoint_map _).mpr
              (hAE_pair fun hEq ↦ hne' (congrArg (Fin.natAdd kR) hEq))))
        idx₁ idx₂ hne with h
      exact h
    have hA'_cov : ∀ u : V, u ∈ B' ∨ ∃ idx : Fin (kR + mE), u ∈ A' idx := by
      intro u
      by_cases huB' : u ∈ B'
      · exact Or.inl huB'
      · refine Or.inr ?_
        have huNotv : u ≠ v := fun h ↦ huB' (Finset.mem_insert.mpr (Or.inl h))
        have huNotB : u ∉ B := fun h ↦ huB' (Finset.mem_insert.mpr (Or.inr h))
        obtain ⟨i, hui⟩ := (hcov u).resolve_left huNotB
        by_cases hii₀ : i = i₀
        · subst hii₀
          have huE' : u ∈ E' := Finset.mem_erase.mpr ⟨huNotv, hui⟩
          obtain ⟨j, huj⟩ := (hAE_cov ⟨u, huE'⟩).resolve_left (Finset.notMem_empty _)
          refine ⟨Fin.natAdd kR j, ?_⟩
          simp only [A', Fin.append_right, AE_V, Finset.mem_map, Function.Embedding.coe_subtype]
          exact ⟨⟨u, huE'⟩, huj, rfl⟩
        · let r := eR.symm ⟨i, hii₀⟩
          refine ⟨Fin.castAdd mE r, ?_⟩
          rw [show A' (Fin.castAdd mE r) = A (eR r).val from Fin.append_left _ _ r]
          simpa [r] using hui
    have hA'_conn : ∀ idx : Fin (kR + mE), (G.induce (A' idx : Set V)).Connected := by
      refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_)
      · rw [show A' (Fin.castAdd mE r) = A (eR r).val from Fin.append_left _ _ r]
        exact hconn (eR r).val
      · rw [show A' (Fin.natAdd kR j) = AE_V j from Fin.append_right _ _ j]
        let isoJ : (G.induce (E' : Set V)).induce (AE j : Set (E' : Set V)) ≃g
            G.induce (AE_V j : Set V) :=
          { toFun := fun x ↦ ⟨x.val.val, Finset.mem_coe.mpr
              (Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩)⟩
            invFun := fun y ↦
              have hy : y.val ∈ AE_V j := y.property
              ⟨⟨y.val, hAE_V_sub j hy⟩, by
                obtain ⟨z, hz, hzy⟩ := Finset.mem_map.mp hy
                have hzx : z = ⟨y.val, hAE_V_sub j hy⟩ := Subtype.ext hzy
                exact hzx ▸ hz⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl
            map_rel_iff' := Iff.rfl }
        exact isoJ.connected_iff.mp (hAE_conn j)
    have hA'_no : ∀ ⦃idx₁ idx₂ : Fin (kR + mE)⦄, idx₁ ≠ idx₂ →
        ∀ ⦃u : V⦄, u ∈ A' idx₁ → ∀ ⦃w : V⦄, w ∈ A' idx₂ → ¬ G.Adj u w := by
      refine Fin.addCases
        (fun r₁ ↦ Fin.addCases
          (fun r₂ hne u hu w hw huw ↦ by
            simp only [A', Fin.append_left] at hu hw
            exact hno (fun hEq ↦ hne (congrArg (Fin.castAdd mE)
              (eR.injective (Subtype.ext hEq)))) hu hw huw)
          (fun j₂ _ u hu w hw huw ↦ by
            simp only [A', Fin.append_left, Fin.append_right] at hu hw
            exact hno (eR r₁).property hu (Finset.erase_subset v (A i₀) (hAE_V_sub j₂ hw)) huw))
        (fun j₁ ↦ Fin.addCases
          (fun r₂ _ u hu w hw huw ↦ by
            simp only [A', Fin.append_left, Fin.append_right] at hu hw
            exact hno (eR r₂).property.symm (Finset.erase_subset v (A i₀) (hAE_V_sub j₁ hu)) hw huw)
          (fun j₂ hne u hu w hw huw ↦ by
            simp only [A', Fin.append_right, AE_V, Finset.mem_map,
              Function.Embedding.coe_subtype] at hu hw
            obtain ⟨xu, hxu, rfl⟩ := hu
            obtain ⟨xw, hxw, rfl⟩ := hw
            exact hAE_no (fun hEq ↦ hne (congrArg (Fin.natAdd kR) hEq)) hxu hxw huw))
    have hodd_B : G.oddComponentsCard B =
        (Finset.univ.filter fun r : Fin kR ↦ Odd (A (eR r).val).card).card := by
      rw [oddComponentsCard_eq_card_filter_odd_of_components hdisjB hpair hcov hconn hno]
      let embR : Fin kR ↪ Fin m :=
        ⟨fun r ↦ (eR r).val, fun r₁ r₂ hEq ↦ eR.injective (Subtype.ext hEq)⟩
      have hf_eq : (Finset.univ.filter fun i : Fin m ↦ Odd (A i).card) =
          (Finset.univ.filter fun r : Fin kR ↦ Odd (A (eR r).val).card).map embR := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
        constructor
        · intro hi_odd
          have hine : i ≠ i₀ := fun h ↦ hnot_odd (h ▸ hi_odd)
          refine ⟨eR.symm ⟨i, hine⟩, by simpa using hi_odd, ?_⟩
          exact congrArg Subtype.val (eR.apply_symm_apply ⟨i, hine⟩)
        · rintro ⟨r, hr, rfl⟩
          exact hr
      rw [hf_eq, Finset.card_map]
    have hodd_B' : G.oddComponentsCard B' =
        (Finset.univ.filter fun r : Fin kR ↦ Odd (A (eR r).val).card).card +
          (Finset.univ.filter fun j : Fin mE ↦ Odd (AE j).card).card := by
      rw [oddComponentsCard_eq_card_filter_odd_of_components
        hA'_disjB' hA'_pair hA'_cov hA'_conn hA'_no]
      let leftSet := (Finset.univ.filter fun r : Fin kR ↦ Odd (A (eR r).val).card).map
        ⟨Fin.castAdd mE, Fin.castAdd_injective kR mE⟩
      let rightSet := (Finset.univ.filter fun j : Fin mE ↦ Odd (AE j).card).map
        ⟨Fin.natAdd kR, Fin.natAdd_injective mE kR⟩
      have hdisj_lr : Disjoint leftSet rightSet := by
        refine Finset.disjoint_left.mpr fun idx h1 h2 ↦ ?_
        obtain ⟨r, -, rfl⟩ := Finset.mem_map.mp h1
        obtain ⟨j, -, hEq⟩ := Finset.mem_map.mp h2
        have hval := congrArg Fin.val hEq
        change kR + j.val = r.val at hval
        omega
      have hunion_lr : (Finset.univ.filter fun idx : Fin (kR + mE) ↦ Odd (A' idx).card) =
          leftSet ∪ rightSet := by
        ext idx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, leftSet,
          rightSet, Finset.mem_map, Function.Embedding.coeFn_mk]
        refine Fin.addCases (fun r ↦ ?_) (fun j ↦ ?_) idx
        · simp only [A', Fin.append_left, Fin.castAdd_inj, exists_eq_right]
          refine ⟨Or.inl, fun h ↦ h.elim id fun ⟨j, _, hEq⟩ ↦ ?_⟩
          have hval := congrArg Fin.val hEq
          change kR + j.val = r.val at hval
          omega
        · simp only [A', Fin.append_right, hAE_V_card, Fin.natAdd_inj, exists_eq_right]
          refine ⟨Or.inr, fun h ↦ h.elim (fun ⟨r, _, hEq⟩ ↦ ?_) id⟩
          have hval := congrArg Fin.val hEq
          change r.val = kR + j.val at hval
          omega
      rw [hunion_lr, Finset.card_union_of_disjoint hdisj_lr, Finset.card_map, Finset.card_map]
    have hB'ub := G.two_mul_maxMatchingSize_add_oddComponentsCard_le B'
    have hB'_eq : 2 * G.maxMatchingSize + G.oddComponentsCard B' = Fintype.card V + B'.card := by
      omega
    have hB'mem : B' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB'_eq⟩
    have hB'le : B'.card ≤ B.card := hBmax B' hB'mem
    omega
  have hm_eq : G.oddComponentsCard B = m := by
    rw [oddComponentsCard_eq_card_filter_odd_of_components hdisjB hpair hcov hconn hno]
    have hfilt : (Finset.univ.filter fun i : Fin m ↦ Odd (A i).card) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact hall_odd i
    rw [hfilt, Finset.card_univ, Fintype.card_fin]
  have hpart := card_add_sum_card_of_partition hdisjB hpair hcov
  have h2sum : 2 * ∑ i, ((A i).card - 1) / 2 + m = ∑ i, (A i).card := by
    have hm1 : (m : ℕ) = ∑ _i : Fin m, 1 := by simp
    rw [Finset.mul_sum]
    conv_lhs => rhs; rw [hm1]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨q, hq⟩ := hall_odd i
    omega
  have hmatch_eq : B.card + ∑ i, ((A i).card - 1) / 2 = G.maxMatchingSize := by
    omega
  exact ⟨B, m, A, hdisjB, hpair, hcov, hconn, hno, hall_odd, hanti, hmatch_eq⟩

end MaximalOddDecomposition

/-! ### 5. Concrete `[Nontrivial]` Witnesses -/

section Witnesses

/-- Positive `[Nontrivial]` witness on `Fin 3`: on the complete graph `K₃` (`⊤`), `B = ∅` and the
single component `A 0 = Finset.univ` of odd size `3` form a Tutte–Berge odd decomposition with
`oddComponentsCard = 1` and `maxMatchingSize = 1`. -/
theorem isTutteBergeOddDecomposition_top_fin3 :
    let G : SimpleGraph (Fin 3) := ⊤
    G.oddComponentsCard ∅ = 1 ∧
      G.maxMatchingSize = 1 ∧
      G.IsTutteBergeOddDecomposition ∅ (fun _ : Fin 1 ↦ Finset.univ) := by
  let G : SimpleGraph (Fin 3) := ⊤
  have h2max : 2 * G.maxMatchingSize = 2 := by
    rw [G.two_mul_maxMatchingSize_eq_maxMatchedOn]
    exact gallaiEdmonds_witness_top_fin3.1
  have hmax : G.maxMatchingSize = 1 := by omega
  have hdisjB : ∀ i : Fin 1, Disjoint (∅ : Finset (Fin 3)) (Finset.univ : Finset (Fin 3)) :=
    fun _ ↦ Finset.disjoint_empty_left _
  have hpair : Pairwise (Function.onFun Disjoint
      (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin 3)))) :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  have hcov : ∀ v : Fin 3,
      v ∈ (∅ : Finset (Fin 3)) ∨ ∃ i : Fin 1, v ∈ (Finset.univ : Finset (Fin 3)) :=
    fun v ↦ Or.inr ⟨0, Finset.mem_univ v⟩
  have hconn : ∀ _ : Fin 1,
      (G.induce ((Finset.univ : Finset (Fin 3)) : Set (Fin 3))).Connected := by
    intro _
    have : Nonempty ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := ⟨⟨0, Finset.mem_univ 0⟩⟩
    refine Connected.mk fun x y ↦ ?_
    by_cases hxy : x = y
    · subst hxy; exact Reachable.refl _
    · exact Adj.reachable (show x.val ≠ y.val from fun h ↦ hxy (Subtype.ext h))
  have hno : ∀ ⦃i j : Fin 1⦄, i ≠ j → ∀ ⦃u : Fin 3⦄, u ∈ (Finset.univ : Finset (Fin 3)) →
      ∀ ⦃v : Fin 3⦄, v ∈ (Finset.univ : Finset (Fin 3)) → ¬ G.Adj u v :=
    fun i j hij ↦ (hij (Subsingleton.elim i j)).elim
  have hodd : ∀ _ : Fin 1, Odd (Finset.univ : Finset (Fin 3)).card := fun _ ↦ ⟨1, by decide⟩
  have hanti : Antitone (fun _ : Fin 1 ↦ (Finset.univ : Finset (Fin 3)).card) :=
    fun _ _ _ ↦ le_rfl
  have hdecomp : G.IsTutteBergeOddDecomposition ∅ (fun _ : Fin 1 ↦ Finset.univ) :=
    ⟨hdisjB, hpair, hcov, hconn, hno, hodd, hanti, by rw [hmax]; decide⟩
  exact ⟨hdecomp.oddComponentsCard_eq, hmax, hdecomp⟩

/-- Negative `[Nontrivial]` witness on `Fin 3`: on `K₃` (`⊤`), taking `B = {0}` leaves the single
connected component `{1, 2}` of even cardinality `2`, refuting `IsTutteBergeOddDecomposition`. -/
theorem not_isTutteBergeOddDecomposition_top_fin3_singleton :
    ¬ (⊤ : SimpleGraph (Fin 3)).IsTutteBergeOddDecomposition {0}
      (fun _ : Fin 1 ↦ ({1, 2} : Finset (Fin 3))) := by
  intro h
  have hodd := h.odd_card 0
  have hcard : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  rw [hcard] at hodd
  exact (Nat.not_odd_iff_even.mpr ⟨1, rfl⟩) hodd

/-- Positive `[Nontrivial]` witness on `Fin 4`: on the star graph `K_{1,3}` (`starGraph 0` on
`Fin 4`), `B = {0}` and the `3` singleton leaf components `A i = {i.succ}` form a Tutte–Berge odd
decomposition with `oddComponentsCard {0} = 3` and `maxMatchingSize = 1`. -/
theorem isTutteBergeOddDecomposition_starGraph_fin4 :
    let G : SimpleGraph (Fin 4) := starGraph 0
    let A : Fin 3 → Finset (Fin 4) := fun i ↦ {i.succ}
    G.oddComponentsCard {0} = 3 ∧
      G.maxMatchingSize = 1 ∧
      G.IsTutteBergeOddDecomposition {0} A := by
  let G : SimpleGraph (Fin 4) := starGraph 0
  let A : Fin 3 → Finset (Fin 4) := fun i ↦ {i.succ}
  have hdisjB : ∀ i : Fin 3, Disjoint ({0} : Finset (Fin 4)) (A i) := by
    intro i
    simp [A, (Fin.succ_ne_zero i).symm]
  have hpair : Pairwise (Function.onFun Disjoint A) := by
    intro i j hij
    simp [Function.onFun, A, Fin.succ_inj, hij]
  have hcov : ∀ v : Fin 4, v ∈ ({0} : Finset (Fin 4)) ∨ ∃ i : Fin 3, v ∈ A i := by
    intro v
    refine Fin.cases (Or.inl (Finset.mem_singleton_self 0)) (fun i ↦ Or.inr ⟨i, ?_⟩) v
    simp [A]
  have hconn : ∀ i : Fin 3, (G.induce (A i : Set (Fin 4))).Connected := by
    intro i
    have : Nonempty (A i : Set (Fin 4)) := ⟨⟨i.succ, Finset.mem_singleton_self _⟩⟩
    refine Connected.mk fun x y ↦ ?_
    have hx : x.val = i.succ := Finset.mem_singleton.mp x.property
    have hy : y.val = i.succ := Finset.mem_singleton.mp y.property
    have hxy : x = y := Subtype.ext (hx.trans hy.symm)
    subst hxy
    exact Reachable.refl _
  have hno : ∀ ⦃i j : Fin 3⦄, i ≠ j → ∀ ⦃u : Fin 4⦄, u ∈ A i →
      ∀ ⦃v : Fin 4⦄, v ∈ A j → ¬ G.Adj u v := by
    intro i j _ u hu v hv
    have hu' : u = i.succ := Finset.mem_singleton.mp hu
    have hv' : v = j.succ := Finset.mem_singleton.mp hv
    subst hu' hv'
    simp [G, starGraph_adj, Fin.succ_ne_zero]
  have hodd : ∀ i : Fin 3, Odd (A i).card := fun i ↦ by
    simp [A]
  have hanti : Antitone (fun i : Fin 3 ↦ (A i).card) := fun i j _ ↦ by
    simp [A]
  have hmax_le : G.maxMatchingSize ≤ 1 := by
    have h := maxMatchingSize_le_card_add_sum_sub_one_div_two_of_separated_partition
      (G := G) hcov hno hodd
    simpa [A] using h
  have hmax_ge : 1 ≤ G.maxMatchingSize := by
    let M : Finset (Sym2 (Fin 4)) := {s(0, 1)}
    have hM : G.IsMatchingSet (M : Set (Sym2 (Fin 4))) := by
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · have he' : e = s(0, 1) := Finset.mem_singleton.mp he
        subst he'
        change G.Adj 0 1
        simp [G]
      · have h1 : e₁ = s(0, 1) := Finset.mem_singleton.mp he₁
        have h2 : e₂ = s(0, 1) := Finset.mem_singleton.mp he₂
        exact (hne (h1.trans h2.symm)).elim
    simpa [M] using hM.card_le_maxMatchingSize
  have hmax : G.maxMatchingSize = 1 := le_antisymm hmax_le hmax_ge
  have hdecomp : G.IsTutteBergeOddDecomposition {0} A :=
    ⟨hdisjB, hpair, hcov, hconn, hno, hodd, hanti, by simp [A, hmax]⟩
  exact ⟨hdecomp.oddComponentsCard_eq, hmax, hdecomp⟩

end Witnesses

end SimpleGraph

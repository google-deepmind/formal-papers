module

public import PaperLib.Combinatorics.Domination.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.UnitaryCayley
public import Mathlib.MeasureTheory.Measure.Count

import Mathlib.MeasureTheory.Measure.Real

/-!
# Indexed Tensor Products, Tensor Powers, and Open-Neighborhood Dominance

This module develops functorial homomorphisms and independent-set constructions for the tensor
(direct) product `SimpleGraph.tensorProd`, defines arbitrary indexed tensor products
`SimpleGraph.piTensorProd` and $n$-th tensor powers `SimpleGraph.tensorPow`, establishes canonical
tensor-power isomorphisms and homomorphisms, introduces majority-coordinate independent sets
`SimpleGraph.majorityCoordSet`, and proves the open-neighborhood dominance reduction from arbitrary
vertex sets to independent sets for both finite measures and finite cardinalities.

## Main declarations

* **Tensor-product homomorphisms and independent sets**: `SimpleGraph.tensorProdFst`,
  `SimpleGraph.tensorProdSnd`, `SimpleGraph.Hom.tensorProdMap`,
  `SimpleGraph.Hom.tensorProdMap_id`, `SimpleGraph.Hom.tensorProdMap_comp`,
  `SimpleGraph.IsIndepSet.preimage`, `SimpleGraph.IsIndepSet.prod_left`,
  `SimpleGraph.IsIndepSet.prod_right`,
  `SimpleGraph.IsIndepSet.union_prod_of_disjoint_setNeighborSet`,
  `SimpleGraph.IsIndepSet.union_prod_of_subset_compl_union_setNeighborSet`.
* **Indexed tensor products and tensor powers**: `SimpleGraph.piTensorProd`,
  `SimpleGraph.piTensorProd_adj`, `SimpleGraph.piTensorProd_of_isEmpty`,
  `SimpleGraph.piTensorProdProj`, `SimpleGraph.tensorPow`, `SimpleGraph.tensorPow_adj`,
  `SimpleGraph.tensorPow_adj_of_pos`, `SimpleGraph.tensorPow_zero`, `SimpleGraph.tensorPow_bot`,
  `SimpleGraph.tensorPowOneIso`, `SimpleGraph.tensorPowSuccIso`, `SimpleGraph.tensorPowMulIso`,
  `SimpleGraph.tensorPowCastSuccHom`, `SimpleGraph.Hom.tensorPowMap`,
  `SimpleGraph.Iso.tensorPowCongr`, `SimpleGraph.tensorPowDiagHom`,
  `SimpleGraph.IsIndepSet.pullback_tensorPow`.
* **Majority-coordinate independent sets**: `SimpleGraph.majorityCoordSet`,
  `SimpleGraph.mem_majorityCoordSet`, `SimpleGraph.measurableSet_majorityCoordSet`,
  `SimpleGraph.IsIndepSet.majorityCoordSet`.
* **Open-neighborhood dominance bridge**: `SimpleGraph.IsIndepSet.disjoint_setNeighborSet`,
  `SimpleGraph.isIndepSet_sdiff_setNeighborSet`,
  `SimpleGraph.setNeighborSet_sdiff_setNeighborSet_subset`,
  `SimpleGraph.forall_isIndepSet_measure_le_setNeighborSet_iff`,
  `SimpleGraph.forall_isIndepSet_measureReal_le_setNeighborSet_iff`,
  `SimpleGraph.forall_isIndepSet_card_le_finsetNeighborFinset_iff`.
* **Concrete non-vacuity and sharpness witnesses**:
  `SimpleGraph.exists_adj_and_not_adj_top_tensorPow_two`,
  `SimpleGraph.exists_mem_and_not_mem_majorityCoordSet_fin_three`,
  `SimpleGraph.top_fin_two_forall_card_le_finsetNeighborFinset`,
  `SimpleGraph.top_fin_two_forall_measureReal_le_setNeighborSet`,
  `SimpleGraph.exists_isIndepSet_finsetNeighborFinset_card_lt_pathGraph_three`,
  `SimpleGraph.exists_isIndepSet_measureReal_setNeighborSet_lt_pathGraph_three`.

## References

* Huajun Zhang, *Primitivity and Independent Sets in Direct Products of Vertex-Transitive
  Graphs*, arXiv:1007.0655 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section

open MeasureTheory

namespace SimpleGraph

/-! ### 1. Tensor-Product Homomorphisms and Independent Sets -/

section TensorProdHomIndep

variable {V V₁ V₂ V₃ W W₁ W₂ W₃ : Type*}

/-- First coordinate projection from the tensor product `G.tensorProd H` to `G`. -/
def tensorProdFst (G : SimpleGraph V) (H : SimpleGraph W) : G.tensorProd H →g G where
  toFun := Prod.fst
  map_rel' h := (tensorProd_adj.mp h).1

/-- Definitional formula for `SimpleGraph.tensorProdFst`. -/
theorem tensorProdFst_def (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProdFst H : V × W → V) = Prod.fst := rfl

@[simp, grind =]
theorem tensorProdFst_apply (G : SimpleGraph V) (H : SimpleGraph W) (x : V × W) :
    G.tensorProdFst H x = x.1 := rfl

/-- Second coordinate projection from the tensor product `G.tensorProd H` to `H`. -/
def tensorProdSnd (G : SimpleGraph V) (H : SimpleGraph W) : G.tensorProd H →g H where
  toFun := Prod.snd
  map_rel' h := (tensorProd_adj.mp h).2

/-- Definitional formula for `SimpleGraph.tensorProdSnd`. -/
theorem tensorProdSnd_def (G : SimpleGraph V) (H : SimpleGraph W) :
    (G.tensorProdSnd H : V × W → W) = Prod.snd := rfl

@[simp, grind =]
theorem tensorProdSnd_apply (G : SimpleGraph V) (H : SimpleGraph W) (x : V × W) :
    G.tensorProdSnd H x = x.2 := rfl

/-- Functorial action of `SimpleGraph.tensorProd` on graph homomorphisms `f : G₁ →g G₂` and
`g : H₁ →g H₂`. -/
def Hom.tensorProdMap {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (f : G₁ →g G₂) (g : H₁ →g H₂) :
    G₁.tensorProd H₁ →g G₂.tensorProd H₂ where
  toFun := Prod.map f g
  map_rel' h :=
    tensorProd_adj.mpr ⟨f.map_adj (tensorProd_adj.mp h).1, g.map_adj (tensorProd_adj.mp h).2⟩

/-- Definitional formula for `SimpleGraph.Hom.tensorProdMap`. -/
theorem Hom.tensorProdMap_def {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {H₁ : SimpleGraph W₁}
    {H₂ : SimpleGraph W₂} (f : G₁ →g G₂) (g : H₁ →g H₂) :
    (f.tensorProdMap g : V₁ × W₁ → V₂ × W₂) = Prod.map f g := rfl

@[simp, grind =]
theorem Hom.tensorProdMap_apply {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ →g G₂) (g : H₁ →g H₂) (x : V₁ × W₁) :
    f.tensorProdMap g x = (f x.1, g x.2) := rfl

/-- The tensor product of identity graph homomorphisms is the identity homomorphism. -/
@[simp]
theorem Hom.tensorProdMap_id {G : SimpleGraph V} {H : SimpleGraph W} :
    (Hom.id : G →g G).tensorProdMap (Hom.id : H →g H) = Hom.id := by
  ext x <;> rfl

/-- The tensor product of graph homomorphisms respects composition. -/
theorem Hom.tensorProdMap_comp {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {G₃ : SimpleGraph V₃}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} {H₃ : SimpleGraph W₃}
    (f₂ : G₂ →g G₃) (f₁ : G₁ →g G₂) (g₂ : H₂ →g H₃) (g₁ : H₁ →g H₂) :
    (f₂.comp f₁).tensorProdMap (g₂.comp g₁) = (f₂.tensorProdMap g₂).comp (f₁.tensorProdMap g₁) := by
  ext x <;> rfl

/-- Naturality of the first projection `tensorProdFst` under `Hom.tensorProdMap`. -/
theorem tensorProdFst_comp_tensorProdMap {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ →g G₂) (g : H₁ →g H₂) :
    (G₂.tensorProdFst H₂).comp (f.tensorProdMap g) = f.comp (G₁.tensorProdFst H₁) := rfl

/-- Naturality of the second projection `tensorProdSnd` under `Hom.tensorProdMap`. -/
theorem tensorProdSnd_comp_tensorProdMap {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    {H₁ : SimpleGraph W₁} {H₂ : SimpleGraph W₂} (f : G₁ →g G₂) (g : H₁ →g H₂) :
    (G₂.tensorProdSnd H₂).comp (f.tensorProdMap g) = g.comp (G₁.tensorProdSnd H₁) := rfl

/-- The preimage of an independent set along any graph homomorphism `f : H →g G` is independent
in `H`. -/
theorem IsIndepSet.preimage {H : SimpleGraph W} {G : SimpleGraph V} {I : Set V}
    (hI : G.IsIndepSet I) (f : H →g G) : H.IsIndepSet (f ⁻¹' I) := by
  intro u hu v hv _ hadj
  have hfadj : G.Adj (f u) (f v) := f.map_adj hadj
  exact hI hu hv hfadj.ne hfadj

/-- If `I` is independent in `G`, then `I ×ˢ S` is independent in `G.tensorProd H` for every
`S : Set W`. -/
theorem IsIndepSet.prod_left {G : SimpleGraph V} {I : Set V} (hI : G.IsIndepSet I)
    (H : SimpleGraph W) (S : Set W) : (G.tensorProd H).IsIndepSet (I ×ˢ S) :=
  (hI.preimage (G.tensorProdFst H)).mono fun _ hx ↦ hx.1

/-- If `J` is independent in `H`, then `S ×ˢ J` is independent in `G.tensorProd H` for every
`S : Set V`. -/
theorem IsIndepSet.prod_right {H : SimpleGraph W} {J : Set W} (hJ : H.IsIndepSet J)
    (G : SimpleGraph V) (S : Set V) : (G.tensorProd H).IsIndepSet (S ×ˢ J) :=
  (hJ.preimage (G.tensorProdSnd H)).mono fun _ hx ↦ hx.2

/-- If `I` is independent in `G`, `J` is independent in `H`, and `U` is disjoint from the open
neighborhood `G.setNeighborSet I`, then `(I ×ˢ Set.univ) ∪ (U ×ˢ J)` is independent in
`G.tensorProd H`. -/
theorem IsIndepSet.union_prod_of_disjoint_setNeighborSet {G : SimpleGraph V} {H : SimpleGraph W}
    {I U : Set V} {J : Set W} (hI : G.IsIndepSet I) (hJ : H.IsIndepSet J)
    (hU : Disjoint U (G.setNeighborSet I)) :
    (G.tensorProd H).IsIndepSet ((I ×ˢ Set.univ) ∪ (U ×ˢ J)) := by
  intro x hx y hy _ hadj
  obtain ⟨hG, hH⟩ := tensorProd_adj.mp hadj
  rcases hx with ⟨hxI, _⟩ | ⟨hxU, hxJ⟩ <;> rcases hy with ⟨hyI, _⟩ | ⟨hyU, hyJ⟩
  · exact hI hxI hyI hG.ne hG
  · exact Set.disjoint_left.mp hU hyU ((G.mem_setNeighborSet I y.1).mpr ⟨x.1, hxI, hG⟩)
  · exact Set.disjoint_left.mp hU hxU ((G.mem_setNeighborSet I x.1).mpr ⟨y.1, hyI, hG.symm⟩)
  · exact hJ hxJ hyJ hH.ne hH

/-- Specialization of `IsIndepSet.union_prod_of_disjoint_setNeighborSet` for any subset
`U ⊆ (I ∪ G.setNeighborSet I)ᶜ`. -/
theorem IsIndepSet.union_prod_of_subset_compl_union_setNeighborSet {G : SimpleGraph V}
    {H : SimpleGraph W} {I U : Set V} {J : Set W} (hI : G.IsIndepSet I) (hJ : H.IsIndepSet J)
    (hU : U ⊆ (I ∪ G.setNeighborSet I)ᶜ) :
    (G.tensorProd H).IsIndepSet ((I ×ˢ Set.univ) ∪ (U ×ˢ J)) :=
  hI.union_prod_of_disjoint_setNeighborSet hJ
    (Set.disjoint_left.mpr fun _ hv hN ↦ hU hv (Or.inr hN))

end TensorProdHomIndep

/-! ### 2. Indexed Tensor Products and Tensor Powers -/

section PiTensorProdAndPow

variable {ι : Type*} {U : ι → Type*} {V W X : Type*}

/-- Indexed tensor (direct) product of a family of simple graphs `G : ∀ i : ι, SimpleGraph (U i)`.
Two tuples `x, y : ∀ i, U i` are adjacent iff `ι` is nonempty and `(G i).Adj (x i) (y i)` holds
in every coordinate `i`. Requiring `Nonempty ι` ensures irreflexivity even when `ι` is empty. -/
def piTensorProd (G : ∀ i, SimpleGraph (U i)) : SimpleGraph (∀ i, U i) where
  Adj x y := Nonempty ι ∧ ∀ i, (G i).Adj (x i) (y i)
  symm := ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne, fun i ↦ (h i).symm⟩⟩
  loopless := ⟨fun _ ⟨⟨i⟩, h⟩ ↦ (G i).loopless.irrefl _ (h i)⟩

/-- Definitional equality for adjacency in `SimpleGraph.piTensorProd`. -/
theorem piTensorProd_def (G : ∀ i, SimpleGraph (U i)) (x y : ∀ i, U i) :
    (piTensorProd G).Adj x y = (Nonempty ι ∧ ∀ i, (G i).Adj (x i) (y i)) := rfl

@[simp, grind =]
theorem piTensorProd_adj {G : ∀ i, SimpleGraph (U i)} {x y : ∀ i, U i} :
    (piTensorProd G).Adj x y ↔ Nonempty ι ∧ ∀ i, (G i).Adj (x i) (y i) := Iff.rfl

/-- Over a nonempty index type `ι`, adjacency in `piTensorProd G` is coordinatewise adjacency. -/
theorem piTensorProd_adj_of_nonempty [hι : Nonempty ι] {G : ∀ i, SimpleGraph (U i)}
    {x y : ∀ i, U i} : (piTensorProd G).Adj x y ↔ ∀ i, (G i).Adj (x i) (y i) := by
  simp [hι]

/-- Over an empty index type `ι`, the indexed tensor product is the edgeless graph `⊥`. -/
@[simp]
theorem piTensorProd_of_isEmpty [IsEmpty ι] (G : ∀ i, SimpleGraph (U i)) :
    piTensorProd G = ⊥ := by
  ext x y
  simp [not_nonempty_iff.mpr ‹IsEmpty ι›]

/-- The indexed tensor product of edgeless graphs is edgeless. -/
@[simp]
theorem piTensorProd_bot : piTensorProd (fun i : ι ↦ (⊥ : SimpleGraph (U i))) = ⊥ := by
  ext x y
  simp only [piTensorProd_adj, bot_adj, iff_false, not_and]
  rintro ⟨i⟩ h
  exact h i

/-- Adjacency in `piTensorProd G` is decidable when `ι` is a `Fintype` and each factor has
decidable adjacency. -/
instance instDecidableRelPiTensorProdAdj [Fintype ι] (G : ∀ i, SimpleGraph (U i))
    [∀ i, DecidableRel (G i).Adj] : DecidableRel (piTensorProd G).Adj := fun x y ↦
  let _ : Decidable (Nonempty ι) := decidable_of_iff (0 < Fintype.card ι) Fintype.card_pos_iff
  inferInstanceAs <| Decidable (Nonempty ι ∧ ∀ i, (G i).Adj (x i) (y i))

/-- Coordinate projection homomorphism from `piTensorProd G` onto the `i`-th factor `G i`. -/
def piTensorProdProj (G : ∀ i, SimpleGraph (U i)) (i : ι) : piTensorProd G →g G i where
  toFun x := x i
  map_rel' h := (piTensorProd_adj.mp h).2 i

/-- Definitional formula for `SimpleGraph.piTensorProdProj`. -/
theorem piTensorProdProj_def (G : ∀ i, SimpleGraph (U i)) (i : ι) :
    (piTensorProdProj G i : (∀ j, U j) → U i) = fun x ↦ x i := rfl

@[simp, grind =]
theorem piTensorProdProj_apply (G : ∀ j, SimpleGraph (U j)) (i : ι) (x : ∀ j, U j) :
    piTensorProdProj G i x = x i := rfl

/-- The `n`-th tensor power `G.tensorPow n` of a simple graph `G` on `V`, defined on `Fin n → V`
as the `Fin n`-indexed tensor product of copies of `G`. -/
def tensorPow (G : SimpleGraph V) (n : ℕ) : SimpleGraph (Fin n → V) :=
  piTensorProd fun _ : Fin n ↦ G

/-- Definitional equality for `SimpleGraph.tensorPow`. -/
theorem tensorPow_def (G : SimpleGraph V) (n : ℕ) :
    G.tensorPow n = piTensorProd fun _ : Fin n ↦ G := rfl

@[simp, grind =]
theorem tensorPow_adj {G : SimpleGraph V} {n : ℕ} {x y : Fin n → V} :
    (G.tensorPow n).Adj x y ↔ 0 < n ∧ ∀ i : Fin n, G.Adj (x i) (y i) := by
  rw [tensorPow_def, piTensorProd_adj, Fin.pos_iff_nonempty]

/-- For positive `n`, adjacency in `G.tensorPow n` is coordinatewise adjacency in `G`. -/
theorem tensorPow_adj_of_pos {G : SimpleGraph V} {n : ℕ} (hn : 0 < n) {x y : Fin n → V} :
    (G.tensorPow n).Adj x y ↔ ∀ i : Fin n, G.Adj (x i) (y i) := by
  simp [hn]

/-- The `0`-th tensor power of any simple graph is the edgeless graph `⊥`. -/
@[simp]
theorem tensorPow_zero (G : SimpleGraph V) : G.tensorPow 0 = ⊥ :=
  piTensorProd_of_isEmpty _

/-- Every tensor power of the edgeless graph `⊥` is `⊥`. -/
@[simp]
theorem tensorPow_bot (n : ℕ) : (⊥ : SimpleGraph V).tensorPow n = ⊥ :=
  piTensorProd_bot

/-- Adjacency in `G.tensorPow n` is decidable whenever adjacency in `G` is decidable. -/
instance instDecidableRelTensorPowAdj (G : SimpleGraph V) (n : ℕ) [DecidableRel G.Adj] :
    DecidableRel (G.tensorPow n).Adj := fun x y ↦
  decidable_of_iff (0 < n ∧ ∀ i : Fin n, G.Adj (x i) (y i)) tensorPow_adj.symm

/-- Canonical graph isomorphism `G.tensorPow 1 ≃g G` evaluating a 1-tuple at `0`. -/
def tensorPowOneIso (G : SimpleGraph V) : G.tensorPow 1 ≃g G where
  toFun x := x 0
  invFun v _ := v
  left_inv x := funext fun i ↦ congrArg x (Subsingleton.elim 0 i)
  right_inv _ := rfl
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, tensorPow_adj, Nat.zero_lt_one, true_and, Fin.forall_fin_one]

/-- Definitional formula for the forward map of `SimpleGraph.tensorPowOneIso`. -/
theorem tensorPowOneIso_def (G : SimpleGraph V) :
    (G.tensorPowOneIso : (Fin 1 → V) → V) = fun x ↦ x 0 := rfl

@[simp, grind =]
theorem tensorPowOneIso_apply (G : SimpleGraph V) (x : Fin 1 → V) :
    G.tensorPowOneIso x = x 0 := rfl

@[simp, grind =]
theorem tensorPowOneIso_symm_apply (G : SimpleGraph V) (v : V) :
    G.tensorPowOneIso.symm v = fun _ ↦ v := rfl

/-- Canonical graph isomorphism `G.tensorPow (n + 1) ≃g G.tensorProd (G.tensorPow n)` for every
positive `n` (`[NeZero n]`), splitting a tuple into its head and tail. -/
def tensorPowSuccIso (G : SimpleGraph V) (n : ℕ) [NeZero n] :
    G.tensorPow (n + 1) ≃g G.tensorProd (G.tensorPow n) where
  toFun x := (x 0, Fin.tail x)
  invFun p := Fin.cons p.1 p.2
  left_inv := Fin.cons_self_tail
  right_inv p := by simp
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, tensorProd_adj, tensorPow_adj, Nat.succ_pos, NeZero.pos n, true_and,
      Fin.forall_fin_succ]
    rfl

/-- Definitional formula for the forward map of `SimpleGraph.tensorPowSuccIso`. -/
theorem tensorPowSuccIso_def (G : SimpleGraph V) (n : ℕ) [NeZero n] :
    (G.tensorPowSuccIso n : (Fin (n + 1) → V) → V × (Fin n → V)) = fun x ↦ (x 0, Fin.tail x) := rfl

@[simp, grind =]
theorem tensorPowSuccIso_apply (G : SimpleGraph V) (n : ℕ) [NeZero n] (x : Fin (n + 1) → V) :
    G.tensorPowSuccIso n x = (x 0, Fin.tail x) := rfl

@[simp, grind =]
theorem tensorPowSuccIso_symm_apply (G : SimpleGraph V) (n : ℕ) [NeZero n]
    (p : V × (Fin n → V)) : (G.tensorPowSuccIso n).symm p = Fin.cons p.1 p.2 := rfl

/-- Canonical graph isomorphism `(G.tensorPow m).tensorPow n ≃g G.tensorPow (m * n)` for all
`m, n : ℕ`, flattening nested tuples via `finProdFinEquiv`. -/
def tensorPowMulIso (G : SimpleGraph V) (m n : ℕ) :
    (G.tensorPow m).tensorPow n ≃g G.tensorPow (m * n) where
  toFun x k := x (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1
  invFun y j i := y (finProdFinEquiv (i, j))
  left_inv x := funext fun j ↦ funext fun i ↦ by
    dsimp only
    rw [finProdFinEquiv.symm_apply_apply]
  right_inv y := funext fun k ↦ by
    dsimp only
    rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, tensorPow_adj]
    constructor
    · rintro ⟨hmn, hall⟩
      have hm : 0 < m := Nat.pos_of_mul_pos_right hmn
      have hn : 0 < n := Nat.pos_of_mul_pos_left hmn
      refine ⟨hn, fun j ↦ ⟨hm, fun i ↦ ?_⟩⟩
      have h := hall (finProdFinEquiv (i, j))
      rwa [finProdFinEquiv.symm_apply_apply] at h
    · rintro ⟨hn, hall⟩
      have hm : 0 < m := (hall ⟨0, hn⟩).1
      refine ⟨Nat.mul_pos hm hn, fun k ↦ ?_⟩
      exact (hall (finProdFinEquiv.symm k).2).2 (finProdFinEquiv.symm k).1

/-- Definitional formula for the forward map of `SimpleGraph.tensorPowMulIso`. -/
theorem tensorPowMulIso_def (G : SimpleGraph V) (m n : ℕ) :
    (G.tensorPowMulIso m n : (Fin n → Fin m → V) → (Fin (m * n) → V)) =
      fun x k ↦ x (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := rfl

@[simp, grind =]
theorem tensorPowMulIso_apply (G : SimpleGraph V) (m n : ℕ) (x : Fin n → Fin m → V)
    (k : Fin (m * n)) :
    G.tensorPowMulIso m n x k = x (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 := rfl

@[simp, grind =]
theorem tensorPowMulIso_symm_apply (G : SimpleGraph V) (m n : ℕ) (y : Fin (m * n) → V)
    (j : Fin n) (i : Fin m) :
    (G.tensorPowMulIso m n).symm y j i = y (finProdFinEquiv (i, j)) := rfl

/-- Truncation graph homomorphism `G.tensorPow (n + 1) →g G.tensorPow n` for positive `n`
(`[NeZero n]`), dropping the last coordinate via `Fin.castSucc`. -/
def tensorPowCastSuccHom (G : SimpleGraph V) (n : ℕ) [NeZero n] :
    G.tensorPow (n + 1) →g G.tensorPow n where
  toFun x i := x i.castSucc
  map_rel' h := tensorPow_adj.mpr ⟨NeZero.pos n, fun i ↦ (tensorPow_adj.mp h).2 i.castSucc⟩

/-- Definitional formula for `SimpleGraph.tensorPowCastSuccHom`. -/
theorem tensorPowCastSuccHom_def (G : SimpleGraph V) (n : ℕ) [NeZero n] :
    (G.tensorPowCastSuccHom n : (Fin (n + 1) → V) → (Fin n → V)) =
      fun x i ↦ x i.castSucc := rfl

@[simp, grind =]
theorem tensorPowCastSuccHom_apply (G : SimpleGraph V) (n : ℕ) [NeZero n]
    (x : Fin (n + 1) → V) (i : Fin n) : G.tensorPowCastSuccHom n x i = x i.castSucc := rfl

/-- Functorial action of `SimpleGraph.tensorPow` on a graph homomorphism `f : H →g G`. -/
def Hom.tensorPowMap {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G) (n : ℕ) :
    H.tensorPow n →g G.tensorPow n where
  toFun x i := f (x i)
  map_rel' h :=
    let ⟨hn, hadj⟩ := tensorPow_adj.mp h
    tensorPow_adj.mpr ⟨hn, fun i ↦ f.map_adj (hadj i)⟩

/-- Definitional formula for `SimpleGraph.Hom.tensorPowMap`. -/
theorem Hom.tensorPowMap_def {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G) (n : ℕ) :
    (f.tensorPowMap n : (Fin n → W) → (Fin n → V)) = fun x i ↦ f (x i) := rfl

@[simp, grind =]
theorem Hom.tensorPowMap_apply {H : SimpleGraph W} {G : SimpleGraph V} (f : H →g G) (n : ℕ)
    (x : Fin n → W) (i : Fin n) : f.tensorPowMap n x i = f (x i) := rfl

/-- The `n`-th tensor power of the identity homomorphism is the identity homomorphism. -/
@[simp]
theorem Hom.tensorPowMap_id {G : SimpleGraph V} (n : ℕ) :
    (Hom.id : G →g G).tensorPowMap n = Hom.id := by
  ext x i
  rfl

/-- The `n`-th tensor power of graph homomorphisms respects composition. -/
theorem Hom.tensorPowMap_comp {H : SimpleGraph W} {G : SimpleGraph V} {K : SimpleGraph X}
    (g : G →g K) (f : H →g G) (n : ℕ) :
    (g.comp f).tensorPowMap n = (g.tensorPowMap n).comp (f.tensorPowMap n) := by
  ext x i
  rfl

/-- Congruence isomorphism `H.tensorPow n ≃g G.tensorPow n` induced by `e : H ≃g G`. -/
def Iso.tensorPowCongr {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) (n : ℕ) :
    H.tensorPow n ≃g G.tensorPow n where
  toFun x i := e (x i)
  invFun y i := e.symm (y i)
  left_inv x := funext fun i ↦ e.symm_apply_apply (x i)
  right_inv y := funext fun i ↦ e.apply_symm_apply (y i)
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, tensorPow_adj, e.map_rel_iff]

/-- Definitional formula for the forward map of `SimpleGraph.Iso.tensorPowCongr`. -/
theorem Iso.tensorPowCongr_def {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) (n : ℕ) :
    (e.tensorPowCongr n : (Fin n → W) → (Fin n → V)) = fun x i ↦ e (x i) := rfl

@[simp, grind =]
theorem Iso.tensorPowCongr_apply {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G) (n : ℕ)
    (x : Fin n → W) (i : Fin n) : e.tensorPowCongr n x i = e (x i) := rfl

@[simp, grind =]
theorem Iso.tensorPowCongr_symm_apply {H : SimpleGraph W} {G : SimpleGraph V} (e : H ≃g G)
    (n : ℕ) (y : Fin n → V) (i : Fin n) : (e.tensorPowCongr n).symm y i = e.symm (y i) := rfl

/-- Diagonal homomorphism `H →g G.tensorPow n` bundled from a family `φ : Fin n → (H →g G)` when
`0 < n`. -/
def tensorPowDiagHom {H : SimpleGraph W} {G : SimpleGraph V} {n : ℕ} (hn : 0 < n)
    (φ : Fin n → (H →g G)) : H →g G.tensorPow n where
  toFun w i := φ i w
  map_rel' h := tensorPow_adj.mpr ⟨hn, fun i ↦ (φ i).map_adj h⟩

/-- Definitional formula for `SimpleGraph.tensorPowDiagHom`. -/
theorem tensorPowDiagHom_def {H : SimpleGraph W} {G : SimpleGraph V} {n : ℕ} (hn : 0 < n)
    (φ : Fin n → (H →g G)) :
    (tensorPowDiagHom hn φ : W → Fin n → V) = fun w i ↦ φ i w := rfl

@[simp, grind =]
theorem tensorPowDiagHom_apply {H : SimpleGraph W} {G : SimpleGraph V} {n : ℕ} (hn : 0 < n)
    (φ : Fin n → (H →g G)) (w : W) (i : Fin n) : tensorPowDiagHom hn φ w i = φ i w := rfl

/-- Pulling back an independent set `I` of `G.tensorPow n` along a nonempty tuple of homomorphisms
`φ : Fin n → (H →g G)` yields an independent set `{w | (fun i ↦ φ i w) ∈ I}` of `H`. -/
theorem IsIndepSet.pullback_tensorPow {H : SimpleGraph W} {G : SimpleGraph V} {n : ℕ}
    {I : Set (Fin n → V)} (hI : (G.tensorPow n).IsIndepSet I) (hn : 0 < n)
    (φ : Fin n → (H →g G)) : H.IsIndepSet {w : W | (fun i ↦ φ i w) ∈ I} :=
  hI.preimage (tensorPowDiagHom hn φ)

end PiTensorProdAndPow

/-! ### 3. Majority-Coordinate Independent Sets -/

section MajorityCoordSet

variable {V : Type*}

/-- The majority-coordinate set associated to `I : Set V` and `n : ℕ`: the set of `n`-tuples
`x : Fin n → V` strictly more than half of whose coordinates lie in `I`. -/
def majorityCoordSet (I : Set V) (n : ℕ) : Set (Fin n → V) :=
  {x : Fin n → V | n < 2 * {i : Fin n | x i ∈ I}.ncard}

/-- Definitional equality for `SimpleGraph.majorityCoordSet`. -/
theorem majorityCoordSet_def (I : Set V) (n : ℕ) :
    majorityCoordSet I n = {x : Fin n → V | n < 2 * {i : Fin n | x i ∈ I}.ncard} := rfl

@[simp, grind =]
theorem mem_majorityCoordSet {I : Set V} {n : ℕ} {x : Fin n → V} :
    x ∈ majorityCoordSet I n ↔ n < 2 * {i : Fin n | x i ∈ I}.ncard := Iff.rfl

/-- For `n = 0`, the majority-coordinate set is empty. -/
@[simp]
theorem majorityCoordSet_zero (I : Set V) : majorityCoordSet I 0 = ∅ := by
  ext x
  simp [Set.eq_empty_of_isEmpty {i : Fin 0 | x i ∈ I}]

/-- The majority-coordinate set of the empty set is empty for every `n : ℕ`. -/
@[simp]
theorem majorityCoordSet_empty (n : ℕ) : majorityCoordSet (∅ : Set V) n = ∅ := by
  ext x
  simp

/-- For `n = 1`, `x ∈ majorityCoordSet I 1` holds iff its sole coordinate `x 0` lies in `I`. -/
theorem majorityCoordSet_one (I : Set V) :
    majorityCoordSet I 1 = {x : Fin 1 → V | x 0 ∈ I} := by
  ext x
  simp only [mem_majorityCoordSet, Set.mem_ofPred_eq]
  by_cases hx : x 0 ∈ I
  · have hEq : {i : Fin 1 | x i ∈ I} = Set.univ := by
      ext i
      simpa [Subsingleton.elim i 0] using hx
    simp [hx, hEq]
  · have hEq : {i : Fin 1 | x i ∈ I} = ∅ := by
      ext i
      simpa [Subsingleton.elim i 0] using hx
    simp [hx, hEq]

/-- `majorityCoordSet` is monotone in the coordinate target set `I`. -/
theorem majorityCoordSet_mono {I J : Set V} (hIJ : I ⊆ J) (n : ℕ) :
    majorityCoordSet I n ⊆ majorityCoordSet J n := by
  intro x hx
  have hle : {i : Fin n | x i ∈ I}.ncard ≤ {i : Fin n | x i ∈ J}.ncard :=
    Set.ncard_le_ncard (fun i hi ↦ hIJ hi)
  exact lt_of_lt_of_le hx (Nat.mul_le_mul_left 2 hle)

/-- If `I : Set V` is measurable, then `majorityCoordSet I n` is measurable in the product
`MeasurableSpace (Fin n → V)` for every `n : ℕ`. -/
theorem measurableSet_majorityCoordSet [MeasurableSpace V] {I : Set V} (hI : MeasurableSet I)
    (n : ℕ) : MeasurableSet (majorityCoordSet I n) := by
  have hEq :
      majorityCoordSet I n =
        ⋃ (S : Finset (Fin n)) (_ : n < 2 * S.card), ⋂ i ∈ S, (fun x : Fin n → V ↦ x i) ⁻¹' I := by
    classical
    ext x
    simp only [mem_majorityCoordSet, Set.mem_iUnion, Set.mem_iInter, Set.mem_preimage]
    constructor
    · intro hx
      refine ⟨({i : Fin n | x i ∈ I}).toFinset, ?_, fun i hi ↦ ?_⟩
      · simpa [Set.ncard_eq_toFinset_card'] using hx
      · simpa using hi
    · rintro ⟨S, hS, hxS⟩
      have hsub : (S : Set (Fin n)) ⊆ {i : Fin n | x i ∈ I} := fun i hi ↦ hxS i hi
      have hle : S.card ≤ {i : Fin n | x i ∈ I}.ncard := by
        simpa [Set.ncard_coe_finset] using Set.ncard_le_ncard hsub
      exact lt_of_lt_of_le hS (Nat.mul_le_mul_left 2 hle)
  rw [hEq]
  refine MeasurableSet.iUnion fun S ↦ MeasurableSet.iUnion fun _ ↦ ?_
  exact MeasurableSet.biInter S.countable_toSet fun i _ ↦ (measurable_pi_apply i) hI

/-- If `I` is an independent set of `G`, then `majorityCoordSet I n` is an independent set of the
`n`-th tensor power `G.tensorPow n` for every `n : ℕ`. -/
theorem IsIndepSet.majorityCoordSet {G : SimpleGraph V} {I : Set V} (hI : G.IsIndepSet I) (n : ℕ) :
    (G.tensorPow n).IsIndepSet (majorityCoordSet I n) := by
  intro x hx y hy _ hadj
  have hcoord : ∀ i : Fin n, G.Adj (x i) (y i) := (tensorPow_adj.mp hadj).2
  set A : Set (Fin n) := {i : Fin n | x i ∈ I}
  set B : Set (Fin n) := {i : Fin n | y i ∈ I}
  have hA : n < 2 * A.ncard := hx
  have hB : n < 2 * B.ncard := hy
  have hunion : (A ∪ B).ncard ≤ n := by
    calc (A ∪ B).ncard
        ≤ (Set.univ : Set (Fin n)).ncard := Set.ncard_le_ncard (Set.subset_univ _)
      _ = n := by simp
  have hadd : (A ∪ B).ncard + (A ∩ B).ncard = A.ncard + B.ncard :=
    Set.ncard_union_add_ncard_inter A B
  have hinter_pos : 0 < (A ∩ B).ncard := by omega
  obtain ⟨i, hiA, hiB⟩ := Set.nonempty_of_ncard_ne_zero hinter_pos.ne'
  exact hI hiA hiB (hcoord i).ne (hcoord i)

end MajorityCoordSet

/-! ### 4. Open-Neighborhood Measure and Cardinality Dominance -/

section NeighborhoodDominance

variable {V : Type*}

/-- Every independent set `I` of `G` is disjoint from its open neighborhood `G.setNeighborSet I`. -/
theorem IsIndepSet.disjoint_setNeighborSet {G : SimpleGraph V} {I : Set V} (hI : G.IsIndepSet I) :
    Disjoint I (G.setNeighborSet I) := by
  refine Set.disjoint_left.mpr fun u hu hN ↦ ?_
  obtain ⟨v, hv, hvu⟩ := (G.mem_setNeighborSet I u).mp hN
  exact hI hv hu hvu.ne hvu

/-- For any vertex subset `Q`, the set `Q \ G.setNeighborSet Q` of vertices in `Q` having no
neighbor in `Q` is an independent set of `G`. -/
theorem isIndepSet_sdiff_setNeighborSet (G : SimpleGraph V) (Q : Set V) :
    G.IsIndepSet (Q \ G.setNeighborSet Q) := by
  intro u hu v hv _ huv
  exact hv.2 ((G.mem_setNeighborSet Q v).mpr ⟨u, hu.1, huv⟩)

/-- The open neighborhood of `Q \ G.setNeighborSet Q` lies inside `G.setNeighborSet Q \ Q`. -/
theorem setNeighborSet_sdiff_setNeighborSet_subset (G : SimpleGraph V) (Q : Set V) :
    G.setNeighborSet (Q \ G.setNeighborSet Q) ⊆ G.setNeighborSet Q \ Q := by
  intro w hw
  obtain ⟨u, ⟨huQ, huN⟩, huw⟩ := (G.mem_setNeighborSet _ w).mp hw
  refine ⟨(G.mem_setNeighborSet Q w).mpr ⟨u, huQ, huw⟩, fun hwQ ↦ ?_⟩
  exact huN ((G.mem_setNeighborSet Q u).mpr ⟨w, hwQ, huw.symm⟩)

/-- On a finite measurable vertex set with measurable singletons, an arbitrary measure `μ` satisfies
`μ Q ≤ μ (G.setNeighborSet Q)` for all `Q : Set V` iff it satisfies `μ I ≤ μ (G.setNeighborSet I)`
for all independent sets `I` of `G`. -/
theorem forall_isIndepSet_measure_le_setNeighborSet_iff [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (μ : Measure V) :
    (∀ I : Set V, G.IsIndepSet I → μ I ≤ μ (G.setNeighborSet I)) ↔
      (∀ Q : Set V, μ Q ≤ μ (G.setNeighborSet Q)) := by
  refine ⟨fun h Q ↦ ?_, fun h I _ ↦ h I⟩
  set I : Set V := Q \ G.setNeighborSet Q
  have hI : G.IsIndepSet I := G.isIndepSet_sdiff_setNeighborSet Q
  have hsub : G.setNeighborSet I ⊆ G.setNeighborSet Q \ Q :=
    G.setNeighborSet_sdiff_setNeighborSet_subset Q
  have hQeq : Q = I ∪ (Q ∩ G.setNeighborSet Q) := (Set.sdiff_union_inter Q _).symm
  have hdisj1 : Disjoint I (Q ∩ G.setNeighborSet Q) :=
    Set.disjoint_left.mpr fun _ hxI hxN ↦ hxI.2 hxN.2
  have hdisj2 : Disjoint (G.setNeighborSet I) (Q ∩ G.setNeighborSet Q) :=
    Set.disjoint_left.mpr fun _ hxN hxQ ↦ (hsub hxN).2 hxQ.1
  have hunion_sub : G.setNeighborSet I ∪ (Q ∩ G.setNeighborSet Q) ⊆ G.setNeighborSet Q :=
    Set.union_subset (hsub.trans Set.sdiff_subset) Set.inter_subset_right
  calc μ Q
      = μ (I ∪ (Q ∩ G.setNeighborSet Q)) := congrArg μ hQeq
    _ = μ I + μ (Q ∩ G.setNeighborSet Q) :=
        measure_union hdisj1 (Set.toFinite _).measurableSet
    _ ≤ μ (G.setNeighborSet I) + μ (Q ∩ G.setNeighborSet Q) :=
        add_le_add_left (h I hI) _
    _ = μ (G.setNeighborSet I ∪ (Q ∩ G.setNeighborSet Q)) :=
        (measure_union hdisj2 (Set.toFinite _).measurableSet).symm
    _ ≤ μ (G.setNeighborSet Q) := measure_mono hunion_sub

/-- On a finite measurable vertex set with measurable singletons, a finite measure `μ` satisfies
`μ.real Q ≤ μ.real (G.setNeighborSet Q)` for all `Q : Set V` iff it satisfies
`μ.real I ≤ μ.real (G.setNeighborSet I)` for all independent sets `I` of `G`. -/
theorem forall_isIndepSet_measureReal_le_setNeighborSet_iff [Finite V] [MeasurableSpace V]
    [MeasurableSingletonClass V] (G : SimpleGraph V) (μ : Measure V) [IsFiniteMeasure μ] :
    (∀ I : Set V, G.IsIndepSet I → μ.real I ≤ μ.real (G.setNeighborSet I)) ↔
      (∀ Q : Set V, μ.real Q ≤ μ.real (G.setNeighborSet Q)) := by
  have hiff : ∀ S : Set V,
      μ.real S ≤ μ.real (G.setNeighborSet S) ↔ μ S ≤ μ (G.setNeighborSet S) := fun S ↦ by
    simp only [Measure.real_def, ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)]
  simp_rw [hiff]
  exact G.forall_isIndepSet_measure_le_setNeighborSet_iff μ

/-- On a finite vertex type, every finset `Q` satisfies `Q.card ≤ (G.finsetNeighborFinset Q).card`
iff every independent finset `I` satisfies `I.card ≤ (G.finsetNeighborFinset I).card`. -/
theorem forall_isIndepSet_card_le_finsetNeighborFinset_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) :
    (∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ (G.finsetNeighborFinset I).card) ↔
      (∀ Q : Finset V, Q.card ≤ (G.finsetNeighborFinset Q).card) := by
  refine ⟨fun h Q ↦ ?_, fun h I _ ↦ h I⟩
  set I : Finset V := Q \ G.finsetNeighborFinset Q
  have hIcoe : (I : Set V) = (Q : Set V) \ G.setNeighborSet Q := by
    simp [I, Finset.coe_sdiff, G.coe_finsetNeighborFinset]
  have hI : G.IsIndepSet (I : Set V) := hIcoe ▸ G.isIndepSet_sdiff_setNeighborSet Q
  have hsub : (G.finsetNeighborFinset I : Set V) ⊆ G.setNeighborSet Q \ Q := by
    simpa [G.coe_finsetNeighborFinset, hIcoe] using G.setNeighborSet_sdiff_setNeighborSet_subset Q
  have hdisj : Disjoint (G.finsetNeighborFinset I) (Q ∩ G.finsetNeighborFinset Q) := by
    refine Finset.disjoint_left.mpr fun w hwI hwQ ↦ ?_
    exact (hsub (Finset.mem_coe.mpr hwI)).2 (Finset.mem_coe.mpr (Finset.mem_inter.mp hwQ).1)
  have hunion_sub : G.finsetNeighborFinset I ∪ (Q ∩ G.finsetNeighborFinset Q) ⊆
      G.finsetNeighborFinset Q := by
    refine Finset.union_subset ?_ Finset.inter_subset_right
    intro w hw
    have hwS : w ∈ G.setNeighborSet Q := (hsub (Finset.mem_coe.mpr hw)).1
    exact Finset.mem_coe.mp (G.coe_finsetNeighborFinset Q ▸ hwS)
  calc Q.card
      = I.card + (Q ∩ G.finsetNeighborFinset Q).card :=
        (Finset.card_sdiff_add_card_inter Q (G.finsetNeighborFinset Q)).symm
    _ ≤ (G.finsetNeighborFinset I).card + (Q ∩ G.finsetNeighborFinset Q).card :=
        Nat.add_le_add_right (h I hI) _
    _ = (G.finsetNeighborFinset I ∪ (Q ∩ G.finsetNeighborFinset Q)).card :=
        (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (G.finsetNeighborFinset Q).card := Finset.card_le_card hunion_sub

end NeighborhoodDominance

/-! ### 5. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- On `(⊤ : SimpleGraph (Fin 2)).tensorPow 2`, there exist both adjacent pairs and distinct
non-adjacent pairs. -/
theorem exists_adj_and_not_adj_top_tensorPow_two :
    (∃ x y : Fin 2 → Fin 2, ((⊤ : SimpleGraph (Fin 2)).tensorPow 2).Adj x y) ∧
      (∃ x y : Fin 2 → Fin 2, x ≠ y ∧ ¬ ((⊤ : SimpleGraph (Fin 2)).tensorPow 2).Adj x y) := by
  refine ⟨⟨fun _ ↦ 0, fun _ ↦ 1, ?_⟩, ⟨fun _ ↦ 0, ![0, 1], ?_, ?_⟩⟩
  · simp [tensorPow_adj]
  · intro h
    have h1 := congrFun h 1
    simp at h1
  · simp only [tensorPow_adj, top_adj, not_and, not_forall, not_not]
    intro _
    exact ⟨0, rfl⟩

/-- For `I = {(0 : Fin 2)}` and `n = 3`, `majorityCoordSet I 3` is neither empty nor universal:
`![0, 0, 1]` lies in it while `![0, 1, 1]` does not. -/
theorem exists_mem_and_not_mem_majorityCoordSet_fin_three :
    (∃ x : Fin 3 → Fin 2, x ∈ majorityCoordSet {(0 : Fin 2)} 3) ∧
      (∃ x : Fin 3 → Fin 2, x ∉ majorityCoordSet {(0 : Fin 2)} 3) := by
  refine ⟨⟨![0, 0, 1], ?_⟩, ⟨![0, 1, 1], ?_⟩⟩
  · have hEq : {i : Fin 3 | (![(0 : Fin 2), 0, 1] i) ∈ ({(0 : Fin 2)} : Set (Fin 2))} =
        ({0, 1} : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp
    rw [mem_majorityCoordSet, hEq, Set.ncard_pair (by decide : (0 : Fin 3) ≠ 1)]
    norm_num
  · have hEq : {i : Fin 3 | (![(0 : Fin 2), 1, 1] i) ∈ ({(0 : Fin 2)} : Set (Fin 2))} =
        ({0} : Set (Fin 3)) := by
      ext i
      fin_cases i <;> simp
    rw [mem_majorityCoordSet, hEq, Set.ncard_singleton]
    norm_num

/-- Positive cardinality-dominance witness: on the complete graph `K_2` on `Fin 2`, every vertex
finset `Q` satisfies `Q.card ≤ (finsetNeighborFinset Q).card`. -/
theorem top_fin_two_forall_card_le_finsetNeighborFinset :
    ∀ Q : Finset (Fin 2), Q.card ≤ ((⊤ : SimpleGraph (Fin 2)).finsetNeighborFinset Q).card := by
  rw [← (⊤ : SimpleGraph (Fin 2)).forall_isIndepSet_card_le_finsetNeighborFinset_iff]
  intro I hI
  by_cases h0 : (0 : Fin 2) ∈ I
  · have h1 : (1 : Fin 2) ∉ I := fun h1 ↦ hI h0 h1 (by decide) (by simp)
    have hIeq : I = {0} := by
      ext v
      fin_cases v <;> simp [h0, h1]
    subst hIeq
    have h1mem : (1 : Fin 2) ∈ (⊤ : SimpleGraph (Fin 2)).finsetNeighborFinset {0} := by
      rw [mem_finsetNeighborFinset]
      exact ⟨0, by simp, by simp⟩
    exact Finset.one_le_card.mpr ⟨1, h1mem⟩
  · by_cases h1 : (1 : Fin 2) ∈ I
    · have hIeq : I = {1} := by
        ext v
        fin_cases v <;> simp [h0, h1]
      subst hIeq
      have h0mem : (0 : Fin 2) ∈ (⊤ : SimpleGraph (Fin 2)).finsetNeighborFinset {1} := by
        rw [mem_finsetNeighborFinset]
        exact ⟨1, by simp, by simp⟩
      exact Finset.one_le_card.mpr ⟨0, h0mem⟩
    · have hIeq : I = ∅ := by
        ext v
        fin_cases v <;> simp [h0, h1]
      simp [hIeq]

/-- Positive measure-dominance witness: on the complete graph `K_2` on `Fin 2` with counting
measure `Measure.count`, every vertex subset `Q` satisfies
`Measure.count.real Q ≤ Measure.count.real ((⊤ : SimpleGraph (Fin 2)).setNeighborSet Q)`. -/
theorem top_fin_two_forall_measureReal_le_setNeighborSet :
    ∀ Q : Set (Fin 2),
      Measure.count.real Q ≤
        Measure.count.real ((⊤ : SimpleGraph (Fin 2)).setNeighborSet Q) := by
  classical
  intro Q
  calc Measure.count.real Q
      = Measure.count.real (Q.toFinset : Set (Fin 2)) := by rw [Set.coe_toFinset]
    _ = (Q.toFinset.card : ℝ) := by
        rw [Measure.real_def, Measure.count_apply_finset, ENNReal.toReal_natCast]
    _ ≤ (((⊤ : SimpleGraph (Fin 2)).finsetNeighborFinset Q.toFinset).card : ℝ) :=
        Nat.cast_le.mpr (top_fin_two_forall_card_le_finsetNeighborFinset Q.toFinset)
    _ = Measure.count.real
          (((⊤ : SimpleGraph (Fin 2)).finsetNeighborFinset Q.toFinset : Set (Fin 2))) := by
        rw [Measure.real_def, Measure.count_apply_finset, ENNReal.toReal_natCast]
    _ = Measure.count.real ((⊤ : SimpleGraph (Fin 2)).setNeighborSet Q) := by
        rw [coe_finsetNeighborFinset, Set.coe_toFinset]

/-- Negative cardinality-dominance witness: on the 3-vertex path `pathGraph 3`, the independent set
`I = {0, 2}` has open neighborhood `{1}`, strictly smaller than `I`. -/
theorem exists_isIndepSet_finsetNeighborFinset_card_lt_pathGraph_three :
    ∃ I : Finset (Fin 3), (pathGraph 3).IsIndepSet (I : Set (Fin 3)) ∧
      ((pathGraph 3).finsetNeighborFinset I).card < I.card := by
  refine ⟨{0, 2}, ?_, ?_⟩
  · intro u hu v hv hne
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;> simp [pathGraph_adj] at hne ⊢
  · have hN : (pathGraph 3).finsetNeighborFinset {0, 2} = {1} := by
      ext u
      rw [mem_finsetNeighborFinset]
      fin_cases u <;> simp [pathGraph_adj]
    rw [hN]
    decide

/-- Negative measure-dominance witness: on `pathGraph 3` with counting measure `Measure.count`,
the independent set `I = {0, 2}` violates open-neighborhood dominance. -/
theorem exists_isIndepSet_measureReal_setNeighborSet_lt_pathGraph_three :
    ∃ I : Set (Fin 3), (pathGraph 3).IsIndepSet I ∧
      Measure.count.real ((pathGraph 3).setNeighborSet I) < Measure.count.real I := by
  obtain ⟨I, hI, hlt⟩ := exists_isIndepSet_finsetNeighborFinset_card_lt_pathGraph_three
  refine ⟨(I : Set (Fin 3)), hI, ?_⟩
  rw [← (pathGraph 3).coe_finsetNeighborFinset I]
  simp only [Measure.real_def, Measure.count_apply_finset, ENNReal.toReal_natCast, Nat.cast_lt]
  exact hlt

end Witnesses

end SimpleGraph

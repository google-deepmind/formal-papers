module

public import PaperLib.AlgebraicTopology.PersistentHomology.FiberedBarcode
public import PaperLib.AlgebraicTopology.SimplicialComplex.ContiguityRealization
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Order.RelClasses
public import TauCeti.AlgebraicTopology.SimplicialComplex.InducedChainMap

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Simplicial Contiguity Homology, Order-Free Precomplex Homology, and Interleaving Stability

Prism chain homotopy on `TauCeti.orderedSimplicialChainComplex` for contiguous simplicial maps,
invariance of induced maps on ordered simplicial homology across contiguity classes, functorial
ordered simplicial homology for `PreAbstractSimplicialComplex` (both ordered and order-free via
`WellOrderingRel`), covariant and contravariant contiguity interleaving stability for
`CategoryTheory.realInterleavingDist`, and concrete base-case and separation witnesses on `Fin 2`.

## Main declarations

- `AbstractSimplicialComplex.prismTuple`,
  `AbstractSimplicialComplex.image_prismTuple_mem`,
  `AbstractSimplicialComplex.prism`,
  `AbstractSimplicialComplex.boundary_comp_prism_zero`,
  `AbstractSimplicialComplex.boundary_comp_prism_add_prism_comp_boundary`:
  prism tuple construction, face-containment under contiguity, and the prism chain-homotopy
  identities on ordered simplicial chains.
- `AbstractSimplicialComplex.contiguousChainHomotopy`,
  `AbstractSimplicialComplex.homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous`,
  `AbstractSimplicialComplex` +
  `.homologyMap_orderedSimplicialChainComplexMap_eq_of_sameContiguityClass`:
  chain homotopy between `orderedSimplicialChainComplexMap R g` and
  `orderedSimplicialChainComplexMap R f` for contiguous maps and equality of induced homology maps
  across contiguity classes.
- `PreAbstractSimplicialComplex.precomplexHomology`,
  `PreAbstractSimplicialComplex.precomplexHomologyMap`,
  `PreAbstractSimplicialComplex.precomplexHomologyMap_id`,
  `PreAbstractSimplicialComplex.precomplexHomologyMap_comp`,
  `PreAbstractSimplicialComplex.precomplexHomologyMap_eq_of_areContiguous`,
  `PreAbstractSimplicialComplex.precomplexHomologyMap_eq_of_sameContiguityClass`:
  functorial ordered homology on active-vertex complexes of precomplexes.
- `PreAbstractSimplicialComplex.wellOrderLinearOrder`,
  `PreAbstractSimplicialComplex.precomplexHomologyOrderFree`,
  `PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree`,
  `PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree_id`,
  `PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree_comp`,
  `PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree_eq_of_areContiguous`,
  `PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree_eq_of_sameContiguityClass`:
  order-free homology functor for arbitrary vertex types.
- `PreAbstractSimplicialComplex.precomplexHomologyDiagram`,
  `PreAbstractSimplicialComplex.realInterleavingDist_precomplexHomologyDiagram_le_of_contiguity`,
  `PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram`,
  `PreAbstractSimplicialComplex` +
  `.realInterleavingDist_contravariantPrecomplexHomologyDiagram_le_of_contiguity`:
  covariant and contravariant contiguity interleaving stability for `realInterleavingDist`.
- `PreAbstractSimplicialComplex.homologyMap_const_top_fin_two_eq`,
  `PreAbstractSimplicialComplex.homologyMap_const_bot_fin_two_ne`,
  `PreAbstractSimplicialComplex.realInterleavingDist_contravariantPrecomplexHomologyDiagram_self`,
  `PreAbstractSimplicialComplex.realInterleavingDist_contravariantPrecomplexHomologyDiagram_shift`:
  concrete `Fin 2` homology witnesses and filtration interleaving witnesses.

## References

* Tom Needham, Ethan Semrad, *Stability of Hypergraph Invariants and Transformations*,
  arXiv:2412.02020 (2024) (source licensed under CC0 1.0).
-/

@[expose] public section

noncomputable section

open CategoryTheory Finsupp

universe u v

/-! ### 1. Prism Chain Homotopy on `TauCeti.orderedSimplicialChainComplex` -/

section
open TauCeti TauCeti.OrderedSimplicialChain

namespace AbstractSimplicialComplex

section PrismOperator

variable {ι : Type u} {κ : Type*} [LinearOrder ι] [LinearOrder κ]
variable {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- The `i`-th prism tuple of an `n`-cell `c : RealizationCell K n` along two simplicial maps
`f, g`: `[f(v₀), ..., f(vᵢ), g(vᵢ), ..., g(vₙ)]`. -/
def prismTuple
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) (i : Fin (n + 1)) (j : Fin (n + 2)) : κ :=
  if h : (j : ℕ) ≤ i then f (c.vertexEmbedding ⟨j, by omega⟩)
  else g (c.vertexEmbedding ⟨(j : ℕ) - 1, by omega⟩)

/-- Definitional equation for `AbstractSimplicialComplex.prismTuple`. -/
lemma prismTuple_def
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) (i : Fin (n + 1)) (j : Fin (n + 2)) :
    prismTuple f g c i j =
      if h : (j : ℕ) ≤ i then f (c.vertexEmbedding ⟨j, by omega⟩)
      else g (c.vertexEmbedding ⟨(j : ℕ) - 1, by omega⟩) := rfl

/-- Evaluation of `prismTuple` at indices `j ≤ i`. -/
lemma prismTuple_apply_le
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) (i : Fin (n + 1)) (j : Fin (n + 2))
    (hj : (j : ℕ) ≤ i) :
    prismTuple f g c i j = f (c.vertexEmbedding ⟨j, by omega⟩) := by
  dsimp [prismTuple]
  exact dite_eq_left hj

/-- Evaluation of `prismTuple` at indices `i < j`. -/
lemma prismTuple_apply_gt
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) (i : Fin (n + 1)) (j : Fin (n + 2))
    (hj : (i : ℕ) < j) :
    prismTuple f g c i j = g (c.vertexEmbedding ⟨(j : ℕ) - 1, by omega⟩) := by
  dsimp [prismTuple]
  exact dite_eq_right (Nat.not_le.mpr hj)

/-- If `f` and `g` are contiguous, every prism tuple of a cell `c` spans a face of `L`. -/
theorem image_prismTuple_mem
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g)
    {n : ℕ} (c : RealizationCell K n) (i : Fin (n + 1)) :
    Finset.univ.image (prismTuple f g c i) ∈ L := by
  refine L.isRelLowerSet_faces.mem_of_le (hfg c.val.property) ?_ ⟨prismTuple f g c i 0, by simp⟩
  intro x hx
  rw [Finset.mem_image] at hx
  obtain ⟨j, -, rfl⟩ := hx
  rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
  by_cases hj : (j : ℕ) ≤ i
  · left
    rw [prismTuple_apply_le f g c i j hj]
    exact ⟨c.vertexEmbedding ⟨j, by omega⟩, c.vertexEmbedding_mem _, rfl⟩
  · right
    rw [prismTuple_apply_gt f g c i j (Nat.lt_of_not_ge hj)]
    exact ⟨c.vertexEmbedding ⟨(j : ℕ) - 1, by omega⟩, c.vertexEmbedding_mem _, rfl⟩

/-- Diagonal interpolation tuple `[f(v₀), ..., f(v_{k-1}), g(v_k), ..., g(v_n)]` occurring when
deleting the duplicated-index entries `i.castSucc` and `i.succ` from `prismTuple f g c i`. -/
private def diagTuple
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) (k : Fin (n + 2)) (a : Fin (n + 1)) : κ :=
  if (a : ℕ) < k then f (c.vertexEmbedding a) else g (c.vertexEmbedding a)

private lemma diagTuple_zero
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) :
    diagTuple f g c 0 = g ∘ c.vertexEmbedding := by
  ext a
  simp [diagTuple]

private lemma diagTuple_last
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) :
    diagTuple f g c (Fin.last (n + 1)) = f ∘ c.vertexEmbedding := by
  ext a
  simp [diagTuple, a.isLt]

private lemma prismTuple_comp_castSucc_succAbove
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) (i : Fin (n + 1)) :
    prismTuple f g c i ∘ i.castSucc.succAbove = diagTuple f g c i.castSucc := by
  ext a
  dsimp [Function.comp_def, diagTuple]
  by_cases ha : (a : ℕ) < i
  · have hsucc : i.castSucc.succAbove a = a.castSucc :=
      Fin.succAbove_of_castSucc_lt i.castSucc a
        (Fin.castSucc_lt_castSucc_iff.mpr (Fin.lt_def.mpr ha))
    rw [hsucc, prismTuple_apply_le f g c i a.castSucc (by simp [ha.le])]
    rw [ite_eq_left (by simpa using ha)]
    rfl
  · have hge : (i : ℕ) ≤ a := Nat.le_of_not_lt ha
    have hsucc : i.castSucc.succAbove a = a.succ :=
      Fin.succAbove_of_le_castSucc i.castSucc a
        (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_def.mpr hge))
    rw [hsucc, prismTuple_apply_gt f g c i a.succ (by simp; omega)]
    rw [ite_eq_right (by simpa using ha)]
    rfl

private lemma prismTuple_comp_succ_succAbove
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) (i : Fin (n + 1)) :
    prismTuple f g c i ∘ i.succ.succAbove = diagTuple f g c i.succ := by
  ext a
  dsimp [Function.comp_def, diagTuple]
  by_cases ha : (a : ℕ) < (i.succ : ℕ)
  · have hsucc : i.succ.succAbove a = a.castSucc :=
      Fin.succAbove_of_castSucc_lt i.succ a (by simp only [Fin.lt_def, Fin.val_castSucc]; exact ha)
    have hle : (a.castSucc : ℕ) ≤ (i : ℕ) := by
      simp only [Fin.val_castSucc]
      simp only [Fin.val_succ] at ha
      omega
    rw [hsucc, prismTuple_apply_le f g c i a.castSucc hle]
    rw [ite_eq_left (by simpa [Fin.val_succ] using ha)]
    rfl
  · have hge : (i.succ : ℕ) ≤ a := Nat.le_of_not_lt ha
    have hsucc : i.succ.succAbove a = a.succ :=
      Fin.succAbove_of_le_castSucc i.succ a (by simp only [Fin.le_def, Fin.val_castSucc]; exact hge)
    have hgt : (i : ℕ) < (a.succ : ℕ) := by
      simp only [Fin.val_succ]
      simp only [Fin.val_succ] at hge
      omega
    rw [hsucc, prismTuple_apply_gt f g c i a.succ hgt]
    rw [ite_eq_right (by simpa [Fin.val_succ] using ha)]
    rfl

private lemma prismTuple_comp_succAbove_of_lt
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (c : RealizationCell K (m + 1)) (k : Fin (m + 2)) (i' : Fin (m + 1))
    (hk : (k : ℕ) ≤ i') :
    prismTuple f g c i'.succ ∘ k.castSucc.succAbove = prismTuple f g (c.face k) i' := by
  ext a
  dsimp [Function.comp_def]
  by_cases ha : (a : ℕ) ≤ i'
  · rw [prismTuple_apply_le f g (c.face k) i' a ha]
    have hjle : (k.castSucc.succAbove a : ℕ) ≤ (i'.succ : ℕ) := by
      by_cases hak : a < k
      · rw [Fin.succAbove_of_castSucc_lt k.castSucc a (Fin.castSucc_lt_castSucc_iff.mpr hak)]
        simp; omega
      · rw [Fin.succAbove_of_le_castSucc k.castSucc a
          (Fin.castSucc_le_castSucc_iff.mpr (not_lt.mp hak))]
        simp; omega
    rw [prismTuple_apply_le f g c i'.succ (k.castSucc.succAbove a) hjle]
    congr 1
    have hve := congrFun (RealizationCell.vertexEmbedding_face c k) ⟨a, by omega⟩
    dsimp [Function.comp_def] at hve
    rw [hve]
    congr 1
    ext
    dsimp only
    by_cases hak : (a : ℕ) < k
    · have hlt : a < k := Fin.lt_def.mpr hak
      have h1 : k.castSucc.succAbove a = a.castSucc :=
        Fin.succAbove_of_castSucc_lt k.castSucc a (Fin.castSucc_lt_castSucc_iff.mpr hlt)
      have h2 : k.succAbove ⟨a, by omega⟩ = ⟨a, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt k ⟨a, by omega⟩
          (by simp only [Fin.lt_def, Fin.val_castSucc]; exact hak)]
        rfl
      rw [h1]
      exact (congrArg Fin.val h2).symm
    · have hle : k ≤ a := Fin.le_def.mpr (Nat.le_of_not_lt hak)
      have h1 : k.castSucc.succAbove a = a.succ :=
        Fin.succAbove_of_le_castSucc k.castSucc a (Fin.castSucc_le_castSucc_iff.mpr hle)
      have h2 : k.succAbove ⟨a, by omega⟩ = ⟨(a : ℕ) + 1, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc k ⟨a, by omega⟩
          (by simp only [Fin.le_def, Fin.val_castSucc]; omega)]
        rfl
      rw [h1]
      exact (congrArg Fin.val h2).symm
  · have hagt : (i' : ℕ) < a := Nat.lt_of_not_ge ha
    rw [prismTuple_apply_gt f g (c.face k) i' a hagt]
    have hak : k ≤ a := Fin.le_def.mpr (by omega)
    have hsucc : k.castSucc.succAbove a = a.succ :=
      Fin.succAbove_of_le_castSucc k.castSucc a (Fin.castSucc_le_castSucc_iff.mpr hak)
    rw [hsucc, prismTuple_apply_gt f g c i'.succ a.succ (by simp; omega)]
    congr 1
    have hve := congrFun (RealizationCell.vertexEmbedding_face c k) ⟨(a : ℕ) - 1, by omega⟩
    dsimp [Function.comp_def] at hve
    rw [hve]
    congr 1
    ext
    dsimp only
    have hk_le : (k : ℕ) ≤ (a : ℕ) - 1 := by omega
    have h2 : k.succAbove ⟨(a : ℕ) - 1, by omega⟩ = ⟨(a : ℕ) - 1 + 1, by omega⟩ := by
      rw [Fin.succAbove_of_le_castSucc k ⟨(a : ℕ) - 1, by omega⟩
        (by simp only [Fin.le_def, Fin.val_castSucc]; exact hk_le)]
      rfl
    have hval := congrArg Fin.val h2
    dsimp only at hval
    rw [hval, Fin.val_succ, Nat.sub_add_cancel (by omega), Nat.add_sub_cancel]

private lemma prismTuple_comp_succAbove_of_gt
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (c : RealizationCell K (m + 1)) (k : Fin (m + 2)) (i' : Fin (m + 1))
    (hk : (i' : ℕ) < k) :
    prismTuple f g c i'.castSucc ∘ k.succ.succAbove = prismTuple f g (c.face k) i' := by
  ext a
  dsimp [Function.comp_def]
  by_cases ha : (a : ℕ) ≤ i'
  · rw [prismTuple_apply_le f g (c.face k) i' a ha]
    have hak : (a : ℕ) < k := by omega
    have hsucc : k.succ.succAbove a = a.castSucc :=
      Fin.succAbove_of_castSucc_lt k.succ a
        (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
    rw [hsucc, prismTuple_apply_le f g c i'.castSucc a.castSucc (by simp; omega)]
    congr 1
    have hve := congrFun (RealizationCell.vertexEmbedding_face c k) ⟨a, by omega⟩
    dsimp [Function.comp_def] at hve
    rw [hve]
    congr 1
    ext
    dsimp only
    have h2 : k.succAbove ⟨a, by omega⟩ = ⟨a, by omega⟩ := by
      rw [Fin.succAbove_of_castSucc_lt k ⟨a, by omega⟩
        (by simp only [Fin.lt_def, Fin.val_castSucc]; exact hak)]
      rfl
    exact (congrArg Fin.val h2).symm
  · have hagt : (i' : ℕ) < a := Nat.lt_of_not_ge ha
    rw [prismTuple_apply_gt f g (c.face k) i' a hagt]
    have hjgt : (i'.castSucc : ℕ) < k.succ.succAbove a := by
      by_cases hak : (a : ℕ) < k.succ
      · rw [Fin.succAbove_of_castSucc_lt k.succ a
          (by simp only [Fin.lt_def, Fin.val_castSucc]; exact hak)]
        simp; omega
      · rw [Fin.succAbove_of_le_castSucc k.succ a
          (by simp only [Fin.le_def, Fin.val_castSucc]; exact not_lt.mp hak)]
        simp; omega
    rw [prismTuple_apply_gt f g c i'.castSucc (k.succ.succAbove a) hjgt]
    congr 1
    have hve := congrFun (RealizationCell.vertexEmbedding_face c k) ⟨(a : ℕ) - 1, by omega⟩
    dsimp [Function.comp_def] at hve
    rw [hve]
    congr 1
    ext
    dsimp only
    by_cases hak : (a : ℕ) - 1 < k
    · have h1 : k.succ.succAbove a = a.castSucc :=
        Fin.succAbove_of_castSucc_lt k.succ a
          (by simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ]; omega)
      have h2 : k.succAbove ⟨(a : ℕ) - 1, by omega⟩ = ⟨(a : ℕ) - 1, by omega⟩ := by
        rw [Fin.succAbove_of_castSucc_lt k ⟨(a : ℕ) - 1, by omega⟩
          (by simp only [Fin.lt_def, Fin.val_castSucc]; exact hak)]
        rfl
      rw [h1]
      simp only [Fin.val_castSucc]
      exact (congrArg Fin.val h2).symm
    · have h1 : k.succ.succAbove a = a.succ :=
        Fin.succAbove_of_le_castSucc k.succ a
          (by simp only [Fin.le_def, Fin.val_castSucc, Fin.val_succ]; omega)
      have hk_le : (k : ℕ) ≤ (a : ℕ) - 1 := by omega
      have h2 : k.succAbove ⟨(a : ℕ) - 1, by omega⟩ = ⟨(a : ℕ) - 1 + 1, by omega⟩ := by
        rw [Fin.succAbove_of_le_castSucc k ⟨(a : ℕ) - 1, by omega⟩
          (by simp only [Fin.le_def, Fin.val_castSucc]; exact hk_le)]
        rfl
      rw [h1]
      have hval := congrArg Fin.val h2
      dsimp only at hval
      rw [hval, Fin.val_succ, Nat.add_sub_cancel, Nat.sub_add_cancel (by omega)]

/-- The prism chain homotopy operator `P_n : C_n(K; R) → C_{n+1}(L; R)` sending each `n`-cell `c`
to `∑ i : Fin (n + 1), (-1)^i • tupleChain R (prismTuple f g c i)`. -/
def prism (R : Type v) [Ring R]
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    OrderedSimplicialChain K R n →ₗ[R] OrderedSimplicialChain L R (n + 1) :=
  linearCombination R fun c ↦
    ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) • tupleChain R (prismTuple f g c i)

/-- Definitional equation for `AbstractSimplicialComplex.prism`. -/
lemma prism_def (R : Type v) [Ring R]
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (n : ℕ) :
    prism R f g n =
      linearCombination R fun c ↦
        ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) • tupleChain R (prismTuple f g c i) := rfl

/-- Evaluation of `prism` on a single cell `single c r`. -/
@[simp]
theorem prism_single {R : Type v} [Ring R]
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) (r : R) :
    prism R f g n (single c r) =
      r • ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) • tupleChain R (prismTuple f g c i) :=
  linearCombination_single R r c

private lemma sum_univ_sub_castSucc_succ {G : Type*} [AddCommGroup G] :
    ∀ {n : ℕ} (f : Fin (n + 1) → G),
      (∑ i : Fin n, (f i.castSucc - f i.succ)) = f 0 - f (Fin.last n)
  | 0, f => by simp
  | n + 1, f => by
    rw [Fin.sum_univ_castSucc]
    change (∑ x : Fin n, (f x.castSucc.castSucc - f x.succ.castSucc)) +
        (f (Fin.last n).castSucc - f (Fin.last (n + 1))) =
      f 0 - f (Fin.last (n + 1))
    rw [sum_univ_sub_castSucc_succ (fun k : Fin (n + 1) ↦ f k.castSucc)]
    exact sub_add_sub_cancel _ _ _

private lemma sum_boundary_prism_diag {R : Type v} [Ring R]
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {n : ℕ} (c : RealizationCell K n) :
    (∑ i : Fin (n + 1),
      (((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i.castSucc : ℕ)) •
        tupleChain (K := L) R (prismTuple f g c i ∘ i.castSucc.succAbove) +
      ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i.succ : ℕ)) •
        tupleChain (K := L) R (prismTuple f g c i ∘ i.succ.succAbove))) =
      tupleChain (K := L) R (g ∘ c.vertexEmbedding) -
        tupleChain (K := L) R (f ∘ c.vertexEmbedding) := by
  have hterm (i : Fin (n + 1)) :
      ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i.castSucc : ℕ)) •
          tupleChain (K := L) R (prismTuple f g c i ∘ i.castSucc.succAbove) +
        ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i.succ : ℕ)) •
          tupleChain (K := L) R (prismTuple f g c i ∘ i.succ.succAbove) =
        tupleChain (K := L) R (diagTuple f g c i.castSucc) -
          tupleChain (K := L) R (diagTuple f g c i.succ) := by
    have hsq : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i : ℕ) = 1 := by
      rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
    have h1 : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i.castSucc : ℕ) = 1 := by
      simpa [Fin.val_castSucc] using hsq
    have h2 : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i.succ : ℕ) = -1 := by
      rw [Fin.val_succ, pow_succ, ← mul_assoc, hsq, one_mul]
    rw [h1, h2, one_smul, neg_one_smul, prismTuple_comp_castSucc_succAbove,
      prismTuple_comp_succ_succAbove, sub_eq_add_neg]
  simp_rw [hterm]
  rw [sum_univ_sub_castSucc_succ (fun k : Fin (n + 2) ↦ tupleChain (K := L) R (diagTuple f g c k)),
    diagTuple_zero, diagTuple_last]

/-- Degree-zero prism homotopy identity: `∂₀ ∘ P₀ = g_* - f_*`. -/
theorem boundary_comp_prism_zero {R : Type v} [Ring R]
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g) :
    boundary R 0 ∘ₗ prism R f g 0 = map R g 0 - map R f 0 := by
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, lsingle_apply, prism_single, one_smul,
    map_single]
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, pow_zero, one_smul]
  rw [boundary_tupleChain (image_prismTuple_mem hfg c 0), Fin.sum_univ_two]
  have h := sum_boundary_prism_diag (R := R) f g c
  rw [Fin.sum_univ_one] at h
  simpa [Fin.castSucc_zero, Fin.succ_zero_eq_one, sub_eq_add_neg] using h

private lemma sum_boundary_prism_offDiag {R : Type v} [Ring R]
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    {m : ℕ} (c : RealizationCell K (m + 1)) :
    (∑ i : Fin (m + 2), ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦
        j ≠ i.castSucc ∧ j ≠ i.succ),
      ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ)) •
        tupleChain (K := L) R (prismTuple f g c i ∘ j.succAbove)) =
      - (∑ k : Fin (m + 2), (-1 : R) ^ (k : ℕ) •
        ∑ i' : Fin (m + 1), (-1 : R) ^ (i' : ℕ) •
          tupleChain (K := L) R (prismTuple f g (c.face k) i')) := by
  classical
  let F : Fin (m + 2) → Fin (m + 3) → OrderedSimplicialChain L R (m + 1) :=
    fun i j ↦ ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ)) •
      tupleChain (K := L) R (prismTuple f g c i ∘ j.succAbove)
  let G : Fin (m + 2) → Fin (m + 1) → OrderedSimplicialChain L R (m + 1) :=
    fun k i' ↦ ((-1 : R) ^ (k : ℕ) * (-1 : R) ^ (i' : ℕ)) •
      tupleChain (K := L) R (prismTuple f g (c.face k) i')
  have hrhs : (∑ k : Fin (m + 2), (-1 : R) ^ (k : ℕ) •
      ∑ i' : Fin (m + 1), (-1 : R) ^ (i' : ℕ) •
        tupleChain (K := L) R (prismTuple f g (c.face k) i')) =
      ∑ p ∈ (Finset.univ : Finset (Fin (m + 2) × Fin (m + 1))), G p.1 p.2 := by
    simp only [G, Finset.smul_sum, smul_smul]
    exact (Finset.sum_product' Finset.univ Finset.univ G).symm
  let t : Fin (m + 2) → Finset (Fin (m + 3)) :=
    fun i ↦ Finset.univ.filter (fun j : Fin (m + 3) ↦ j ≠ i.castSucc ∧ j ≠ i.succ)
  let S : Finset (Σ _ : Fin (m + 2), Fin (m + 3)) := Finset.univ.sigma t
  have hlhs : ∑ p ∈ S, F p.1 p.2 = ∑ i : Fin (m + 2), ∑ j ∈ t i, F i j :=
    (Finset.sum_sigma' (s := (Finset.univ : Finset (Fin (m + 2)))) (t := t) (f := F)).symm
  change (∑ i : Fin (m + 2), ∑ j ∈ t i, F i j) =
    -(∑ k : Fin (m + 2), (-1 : R) ^ (k : ℕ) •
      ∑ i' : Fin (m + 1), (-1 : R) ^ (i' : ℕ) •
        tupleChain (K := L) R (prismTuple f g (c.face k) i'))
  rw [← hlhs, hrhs, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun p hp ↦
      if h : (p.2 : ℕ) < p.1 then
        (⟨p.2, by omega⟩, ⟨(p.1 : ℕ) - 1, by omega⟩)
      else
        let hmem := (Finset.mem_sigma.mp hp).2
        have hp' : (p.2 : ℕ) ≠ p.1 ∧ (p.2 : ℕ) ≠ (p.1 : ℕ) + 1 := by
          simp only [t, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
          exact ⟨fun h0 ↦ hmem.1 (Fin.ext h0), fun h0 ↦ hmem.2 (Fin.ext h0)⟩
        have hge : (p.1 : ℕ) ≤ p.2 := Nat.le_of_not_lt h
        have hj : (p.2 : ℕ) < m + 3 := p.2.isLt
        (⟨(p.2 : ℕ) - 1, by omega⟩, ⟨p.1, by omega⟩))
    ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ heq
    simp only [S, t, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at h₁ h₂
    have h₁' : (j₁ : ℕ) < i₁ ∨ (i₁ : ℕ) + 1 < j₁ := by
      rcases h₁ with ⟨h1a, h1b⟩
      have ha : (j₁ : ℕ) ≠ i₁ := fun h ↦ h1a (Fin.ext h)
      have hb : (j₁ : ℕ) ≠ (i₁ : ℕ) + 1 := fun h ↦ h1b (Fin.ext h)
      omega
    have h₂' : (j₂ : ℕ) < i₂ ∨ (i₂ : ℕ) + 1 < j₂ := by
      rcases h₂ with ⟨h2a, h2b⟩
      have ha : (j₂ : ℕ) ≠ i₂ := fun h ↦ h2a (Fin.ext h)
      have hb : (j₂ : ℕ) ≠ (i₂ : ℕ) + 1 := fun h ↦ h2b (Fin.ext h)
      omega
    by_cases c₁ : (j₁ : ℕ) < i₁ <;> by_cases c₂ : (j₂ : ℕ) < i₂
    · simp only [c₁, c₂, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
      rcases heq with ⟨hj, hi⟩
      have hi_eq : i₁ = i₂ := Fin.ext (by omega)
      have hj_eq : j₁ = j₂ := Fin.ext hj
      subst hi_eq hj_eq; rfl
    · exfalso
      simp only [c₁, c₂, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
      omega
    · exfalso
      simp only [c₁, c₂, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
      omega
    · simp only [c₁, c₂, ↓reduceDIte, Prod.mk.injEq, Fin.ext_iff] at heq
      rcases heq with ⟨hj, hi⟩
      have hi_eq : i₁ = i₂ := Fin.ext hi
      have hj_eq : j₁ = j₂ := Fin.ext (by omega)
      subst hi_eq hj_eq; rfl
  · rintro ⟨k, i'⟩ _
    by_cases hk : (k : ℕ) ≤ i'
    · refine ⟨⟨i'.succ, k.castSucc⟩, ?_, ?_⟩
      · simp only [S, t, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, ne_eq,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        omega
      · have hlt : (k.castSucc : ℕ) < (i'.succ : ℕ) := by simp; omega
        rw [dite_eq_left hlt]
        ext <;> simp
    · refine ⟨⟨i'.castSucc, k.succ⟩, ?_, ?_⟩
      · simp only [S, t, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and, ne_eq,
          Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
        omega
      · have hnlt : ¬ (k.succ : ℕ) < (i'.castSucc : ℕ) := by simp; omega
        rw [dite_eq_right hnlt]
        ext <;> simp
  · rintro ⟨i, j⟩ hij
    simp only [S, t, Finset.mem_sigma, Finset.mem_univ, Finset.mem_filter, true_and] at hij
    have hij' : (j : ℕ) < i ∨ (i : ℕ) + 1 < j := by
      rcases hij with ⟨ha, hb⟩
      have h1 : (j : ℕ) ≠ i := fun h ↦ ha (Fin.ext h)
      have h2 : (j : ℕ) ≠ (i : ℕ) + 1 := fun h ↦ hb (Fin.ext h)
      omega
    by_cases hlt : (j : ℕ) < i
    · rw [dite_eq_left hlt]
      dsimp only [F, G]
      let k : Fin (m + 2) := ⟨j, by omega⟩
      let i' : Fin (m + 1) := ⟨(i : ℕ) - 1, by omega⟩
      have hki' : (k : ℕ) ≤ i' := by simp [k, i']; omega
      have hj_eq : j = k.castSucc := Fin.ext rfl
      have hi_eq : i = i'.succ := Fin.ext (by simp [i']; omega)
      have htuple : prismTuple f g c i ∘ j.succAbove = prismTuple f g (c.face k) i' := by
        rw [hi_eq, hj_eq]
        exact prismTuple_comp_succAbove_of_lt f g c k i' hki'
      have hsign : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ) =
          -((-1 : R) ^ (k : ℕ) * (-1 : R) ^ (i' : ℕ)) := by
        rw [← pow_add, ← pow_add, show (i : ℕ) + j = (k : ℕ) + i' + 1 by simp [k, i']; omega,
          pow_succ, mul_neg_one]
      rw [htuple, hsign, neg_smul]
    · have hgt : (i : ℕ) + 1 < j := hij'.resolve_left hlt
      rw [dite_eq_right hlt]
      dsimp only [F, G]
      let k : Fin (m + 2) := ⟨(j : ℕ) - 1, by omega⟩
      let i' : Fin (m + 1) := ⟨i, by omega⟩
      have hik : (i' : ℕ) < k := by simp [k, i']; omega
      have hj_eq : j = k.succ := Fin.ext (by simp [k]; omega)
      have hi_eq : i = i'.castSucc := Fin.ext rfl
      have htuple : prismTuple f g c i ∘ j.succAbove = prismTuple f g (c.face k) i' := by
        rw [hi_eq, hj_eq]
        exact prismTuple_comp_succAbove_of_gt f g c k i' hik
      have hsign : (-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ) =
          -((-1 : R) ^ (k : ℕ) * (-1 : R) ^ (i' : ℕ)) := by
        rw [← pow_add, ← pow_add, show (i : ℕ) + j = (k : ℕ) + i' + 1 by simp [k, i']; omega,
          pow_succ, mul_neg_one]
      rw [htuple, hsign, neg_smul]

/-- Higher-degree prism homotopy identity: `∂_{m+1} ∘ P_{m+1} + P_m ∘ ∂_m = g_* - f_*`. -/
theorem boundary_comp_prism_add_prism_comp_boundary {R : Type v} [Ring R]
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g) (m : ℕ) :
    boundary R (m + 1) ∘ₗ prism R f g (m + 1) + prism R f g m ∘ₗ boundary R m =
      map R g (m + 1) - map R f (m + 1) := by
  classical
  refine lhom_ext' fun c ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.sub_apply, lsingle_apply,
    prism_single, one_smul, map_single, map_sum, map_smul, boundary_single]
  have hbd : ∀ i : Fin (m + 2),
      boundary R (m + 1) (tupleChain (K := L) R (prismTuple f g c i)) =
        ∑ j : Fin (m + 3),
          (-1 : R) ^ (j : ℕ) • tupleChain (K := L) R (prismTuple f g c i ∘ j.succAbove) :=
    fun i ↦ boundary_tupleChain (image_prismTuple_mem hfg c i)
  simp_rw [hbd, Finset.smul_sum, smul_smul]
  let A : Fin (m + 2) → OrderedSimplicialChain L R (m + 1) := fun i ↦
    ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i.castSucc : ℕ)) •
        tupleChain (K := L) R (prismTuple f g c i ∘ i.castSucc.succAbove) +
      ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (i.succ : ℕ)) •
        tupleChain (K := L) R (prismTuple f g c i ∘ i.succ.succAbove)
  let B : Fin (m + 2) → OrderedSimplicialChain L R (m + 1) := fun i ↦
    ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ j ≠ i.castSucc ∧ j ≠ i.succ),
      ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ)) •
        tupleChain (K := L) R (prismTuple f g c i ∘ j.succAbove)
  have hsplit (i : Fin (m + 2)) :
      (∑ j : Fin (m + 3),
        ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ)) •
          tupleChain (K := L) R (prismTuple f g c i ∘ j.succAbove)) = A i + B i := by
    let F : Fin (m + 3) → OrderedSimplicialChain L R (m + 1) :=
      fun j ↦ ((-1 : R) ^ (i : ℕ) * (-1 : R) ^ (j : ℕ)) •
        tupleChain (K := L) R (prismTuple f g c i ∘ j.succAbove)
    have hne : i.castSucc ≠ i.succ := Fin.ne_of_lt (Fin.castSucc_lt_succ (i := i))
    have hpair : ∑ j ∈ ({i.castSucc, i.succ} : Finset (Fin (m + 3))), F j =
        F i.castSucc + F i.succ := Finset.sum_pair hne
    have hsdiff : (Finset.univ \ {i.castSucc, i.succ} : Finset (Fin (m + 3))) =
        Finset.univ.filter (fun j : Fin (m + 3) ↦ j ≠ i.castSucc ∧ j ≠ i.succ) := by
      ext j
      simp [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or]
    have hpart : ∑ j : Fin (m + 3), F j =
        ∑ j ∈ (Finset.univ \ {i.castSucc, i.succ} : Finset (Fin (m + 3))), F j +
          ∑ j ∈ ({i.castSucc, i.succ} : Finset (Fin (m + 3))), F j :=
      (Finset.sum_sdiff (f := F) (Finset.subset_univ {i.castSucc, i.succ})).symm
    change ∑ j : Fin (m + 3), F j = (F i.castSucc + F i.succ) +
      ∑ j ∈ Finset.univ.filter (fun j : Fin (m + 3) ↦ j ≠ i.castSucc ∧ j ≠ i.succ), F j
    rw [hpart, hpair, hsdiff]
    exact add_comm _ _
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hA : ∑ i : Fin (m + 2), A i =
      tupleChain (K := L) R (g ∘ c.vertexEmbedding) -
        tupleChain (K := L) R (f ∘ c.vertexEmbedding) :=
    sum_boundary_prism_diag (R := R) f g c
  have hB : ∑ i : Fin (m + 2), B i =
      - (∑ k : Fin (m + 2), (-1 : R) ^ (k : ℕ) •
        ∑ i' : Fin (m + 1), (-1 : R) ^ (i' : ℕ) •
          tupleChain (K := L) R (prismTuple f g (c.face k) i')) :=
    sum_boundary_prism_offDiag (R := R) f g c
  rw [hA, hB]
  simp_rw [Finset.smul_sum, smul_smul]
  abel

end PrismOperator

section ChainHomotopy

variable {ι κ : Type u} [LinearOrder ι] [LinearOrder κ]
variable {K : AbstractSimplicialComplex ι} {L : AbstractSimplicialComplex κ}

/-- Explicit prism chain homotopy between `orderedSimplicialChainComplexMap R g` and
`orderedSimplicialChainComplexMap R f` for contiguous simplicial maps `f, g`. -/
def contiguousChainHomotopy (R : Type v) [Ring R]
    (f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex)
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g) :
    Homotopy (orderedSimplicialChainComplexMap R g) (orderedSimplicialChainComplexMap R f) :=
  let hfn (i j : ℕ) :
      (orderedSimplicialChainComplex K R).X i ⟶ (orderedSimplicialChainComplex L R).X j :=
    if h : i + 1 = j then
      eqToHom (orderedSimplicialChainComplex_X (K := K) R i) ≫
        ModuleCat.ofHom (prism R f g i) ≫
          eqToHom (by subst h; exact (orderedSimplicialChainComplex_X (K := L) R (i + 1)).symm)
    else 0
  have hhom : ∀ n : ℕ, hfn n (n + 1) =
      eqToHom (orderedSimplicialChainComplex_X (K := K) R n) ≫
        ModuleCat.ofHom (prism R f g n) ≫
          eqToHom (orderedSimplicialChainComplex_X (K := L) R (n + 1)).symm := fun n ↦ by
    dsimp [hfn]
    exact dite_eq_left rfl
  { hom := hfn
    zero := fun i j hij ↦ by
      dsimp [hfn]
      exact dite_eq_right hij
    comm := fun i ↦ by
      cases i with
      | zero =>
        rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, zero_add]
        rw [hhom 0, orderedSimplicialChainComplexMap_f, orderedSimplicialChainComplexMap_f,
          orderedSimplicialChainComplex_d]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← cancel_mono (eqToHom (orderedSimplicialChainComplex_X R 0))]
        simp only [Preadditive.add_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
        rw [← cancel_epi (eqToHom (orderedSimplicialChainComplex_X R 0).symm)]
        simp only [Preadditive.comp_add, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_add]
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        have h0 := boundary_comp_prism_zero (R := R) hfg
        have hx := LinearMap.congr_fun h0 x
        simp only [ModuleCat.hom_ofHom, LinearMap.comp_apply, LinearMap.sub_apply] at hx ⊢
        rw [LinearMap.add_apply, LinearMap.comp_apply, hx, sub_add_cancel]
      | succ m =>
        rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex]
        rw [hhom m, hhom (m + 1), orderedSimplicialChainComplexMap_f,
          orderedSimplicialChainComplexMap_f, orderedSimplicialChainComplex_d,
          orderedSimplicialChainComplex_d]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [← cancel_mono (eqToHom (orderedSimplicialChainComplex_X R (m + 1)))]
        simp only [Preadditive.add_comp, Category.assoc, eqToHom_trans, eqToHom_refl,
          Category.comp_id]
        rw [← cancel_epi (eqToHom (orderedSimplicialChainComplex_X R (m + 1)).symm)]
        simp only [Preadditive.comp_add, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          ← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_add]
        refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_)
        have hm :=
          boundary_comp_prism_add_prism_comp_boundary (R := R) hfg m
        have hx := LinearMap.congr_fun hm x
        simp only [ModuleCat.hom_ofHom, LinearMap.add_apply, LinearMap.comp_apply,
          LinearMap.sub_apply] at hx ⊢
        rw [add_comm (prism R f g m _) _, hx, sub_add_cancel] }

/-- Contiguous simplicial maps induce identical morphisms on ordered simplicial homology in every
degree `k`. -/
theorem homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous
    (R : Type v) [Ring R]
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : PreAbstractSimplicialComplex.AreContiguous f g) (k : ℕ) :
    HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R f) k =
      HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R g) k :=
  ((contiguousChainHomotopy R f g hfg).homologyMap_eq k).symm

/-- Simplicial maps in the same contiguity class induce identical morphisms on ordered simplicial
homology in every degree `k`. -/
theorem homologyMap_orderedSimplicialChainComplexMap_eq_of_sameContiguityClass
    (R : Type v) [Ring R]
    {f g : PreAbstractSimplicialComplex.SimplicialMap
      K.toPreAbstractSimplicialComplex L.toPreAbstractSimplicialComplex}
    (hfg : PreAbstractSimplicialComplex.SameContiguityClass f g) (k : ℕ) :
    HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R f) k =
      HomologicalComplex.homologyMap (orderedSimplicialChainComplexMap R g) k := by
  induction hfg with
  | refl => rfl
  | tail _ hbc ih =>
    exact ih.trans (homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous R hbc k)

end ChainHomotopy

end AbstractSimplicialComplex
end

/-! ### 2. Precomplex Ordered Simplicial Homology & Order-Free Functoriality -/

namespace PreAbstractSimplicialComplex

/-- Transport a `SimplicialMap K L` across two `DecidableEq` instances on the codomain
(which are equal by `Subsingleton.elim`). -/
def castSimplicialMap {α β : Type*} {d₁ d₂ : DecidableEq β}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : @SimplicialMap α β d₁ K L) : @SimplicialMap α β d₂ K L :=
  (Subsingleton.elim d₁ d₂).rec f

@[simp]
lemma coe_castSimplicialMap {α β : Type*} {d₁ d₂ : DecidableEq β}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : @SimplicialMap α β d₁ K L) :
    ⇑(@castSimplicialMap α β d₁ d₂ K L f) = ⇑f := by
  cases Subsingleton.elim d₁ d₂
  rfl

private lemma castSimplicialMap_self {α β : Type*} {d : DecidableEq β}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    (f : @SimplicialMap α β d K L) :
    @castSimplicialMap α β d d K L f = f :=
  DFunLike.ext _ _ (congrFun (coe_castSimplicialMap f))

private lemma areContiguous_castSimplicialMap {α β : Type*} {d₁ d₂ : DecidableEq β}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f g : @SimplicialMap α β d₁ K L} (h : @AreContiguous α β d₁ K L f g) :
    @AreContiguous α β d₂ K L
      (@castSimplicialMap α β d₁ d₂ K L f)
      (@castSimplicialMap α β d₁ d₂ K L g) := by
  obtain rfl := Subsingleton.elim d₁ d₂
  simpa [castSimplicialMap_self] using h

private lemma sameContiguityClass_castSimplicialMap {α β : Type*} {d₁ d₂ : DecidableEq β}
    {K : PreAbstractSimplicialComplex α} {L : PreAbstractSimplicialComplex β}
    {f g : @SimplicialMap α β d₁ K L} (h : @SameContiguityClass α β d₁ K L f g) :
    @SameContiguityClass α β d₂ K L
      (@castSimplicialMap α β d₁ d₂ K L f)
      (@castSimplicialMap α β d₁ d₂ K L g) := by
  obtain rfl := Subsingleton.elim d₁ d₂
  simpa [castSimplicialMap_self] using h

section PrecomplexHomology

variable {V W Z : Type u} [LinearOrder V] [LinearOrder W] [LinearOrder Z]

/-- The `k`-th ordered simplicial homology module of a precomplex `K` with coefficients in `R`,
defined via its active-vertex abstract simplicial complex `K.vertexComplex`. -/
def precomplexHomology (R : Type v) [Ring R] (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    ModuleCat.{max u v} R :=
  (TauCeti.orderedSimplicialChainComplex K.vertexComplex R).homology k

/-- Definitional equation for `PreAbstractSimplicialComplex.precomplexHomology`. -/
lemma precomplexHomology_def (R : Type v) [Ring R] (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    precomplexHomology R K k =
      (TauCeti.orderedSimplicialChainComplex K.vertexComplex R).homology k := rfl

/-- The morphism on `precomplexHomology` induced by a simplicial map `f : SimplicialMap K L`. -/
def precomplexHomologyMap (R : Type v) [Ring R]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : SimplicialMap K L) (k : ℕ) :
    precomplexHomology R K k ⟶ precomplexHomology R L k :=
  HomologicalComplex.homologyMap
    (TauCeti.orderedSimplicialChainComplexMap R
      (castSimplicialMap f.onVertexComplex)) k

/-- Definitional equation for `PreAbstractSimplicialComplex.precomplexHomologyMap`. -/
lemma precomplexHomologyMap_def (R : Type v) [Ring R]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : SimplicialMap K L) (k : ℕ) :
    precomplexHomologyMap R f k =
      HomologicalComplex.homologyMap
        (TauCeti.orderedSimplicialChainComplexMap R
          (castSimplicialMap f.onVertexComplex)) k := rfl

/-- The identity simplicial map induces the identity morphism on `precomplexHomology`. -/
@[simp]
theorem precomplexHomologyMap_id (R : Type v) [Ring R]
    (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    precomplexHomologyMap R (SimplicialMap.id K) k = 𝟙 (precomplexHomology R K k) := by
  have hid :
      castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
        (SimplicialMap.id K).onVertexComplex =
      @SimplicialMap.id K.vertices LinearOrder.toDecidableEq
        K.vertexComplex.toPreAbstractSimplicialComplex :=
    DFunLike.ext _ _ fun _ ↦ by simp
  change HomologicalComplex.homologyMap
      (TauCeti.orderedSimplicialChainComplexMap R
        (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
          (SimplicialMap.id K).onVertexComplex)) k =
    𝟙 ((TauCeti.orderedSimplicialChainComplex K.vertexComplex R).homology k)
  rw [hid, TauCeti.orderedSimplicialChainComplexMap_id, HomologicalComplex.homologyMap_id]

/-- Composition of simplicial maps corresponds to composition of induced morphisms on
`precomplexHomology`. -/
@[reassoc]
theorem precomplexHomologyMap_comp (R : Type v) [Ring R]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {P : PreAbstractSimplicialComplex Z}
    (g : SimplicialMap L P) (f : SimplicialMap K L) (k : ℕ) :
    precomplexHomologyMap R (g.comp f) k =
      precomplexHomologyMap R f k ≫ precomplexHomologyMap R g k := by
  have hcomp :
      castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
        (g.comp f).onVertexComplex =
      @SimplicialMap.comp K.vertices L.vertices P.vertices
        LinearOrder.toDecidableEq LinearOrder.toDecidableEq
        K.vertexComplex.toPreAbstractSimplicialComplex
        L.vertexComplex.toPreAbstractSimplicialComplex
        P.vertexComplex.toPreAbstractSimplicialComplex
        (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
          g.onVertexComplex)
        (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
          f.onVertexComplex) :=
    DFunLike.ext _ _ fun _ ↦ by simp
  change HomologicalComplex.homologyMap
      (TauCeti.orderedSimplicialChainComplexMap R
        (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
          (g.comp f).onVertexComplex)) k =
    HomologicalComplex.homologyMap
        (TauCeti.orderedSimplicialChainComplexMap R
          (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
            f.onVertexComplex)) k ≫
      HomologicalComplex.homologyMap
        (TauCeti.orderedSimplicialChainComplexMap R
          (castSimplicialMap (d₁ := Subtype.instDecidableEq) (d₂ := LinearOrder.toDecidableEq)
            g.onVertexComplex)) k
  rw [hcomp, TauCeti.orderedSimplicialChainComplexMap_comp, HomologicalComplex.homologyMap_comp]

/-- Contiguous simplicial maps induce identical morphisms on `precomplexHomology`. -/
theorem precomplexHomologyMap_eq_of_areContiguous (R : Type v) [Ring R]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {f g : SimplicialMap K L} (hfg : AreContiguous f g) (k : ℕ) :
    precomplexHomologyMap R f k = precomplexHomologyMap R g k :=
  AbstractSimplicialComplex.homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous R
    (areContiguous_castSimplicialMap hfg.onVertexComplex) k

/-- Simplicial maps in the same contiguity class induce identical morphisms on
`precomplexHomology`. -/
theorem precomplexHomologyMap_eq_of_sameContiguityClass (R : Type v) [Ring R]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {f g : SimplicialMap K L} (hfg : SameContiguityClass f g) (k : ℕ) :
    precomplexHomologyMap R f k = precomplexHomologyMap R g k :=
  AbstractSimplicialComplex.homologyMap_orderedSimplicialChainComplexMap_eq_of_sameContiguityClass R
    (sameContiguityClass_castSimplicialMap hfg.onVertexComplex) k

end PrecomplexHomology

section OrderFreeHomology

/-- Noncomputable linear order on an arbitrary type `V` obtained from Zermelo's well-ordering
relation `WellOrderingRel`. Intentionally not registered as a global instance so as not to
collide with existing orders. -/
@[instance_reducible]
noncomputable def wellOrderLinearOrder (V : Type u) : LinearOrder V :=
  IsWellOrder.linearOrder (WellOrderingRel (α := V))

/-- Order-free `k`-th ordered simplicial homology module of `K : PreAbstractSimplicialComplex V`
over `R`, equipping `V` internally with `wellOrderLinearOrder V`. -/
def precomplexHomologyOrderFree (R : Type v) [Ring R]
    {V : Type u} (K : PreAbstractSimplicialComplex V) (k : ℕ) : ModuleCat.{max u v} R :=
  let _ := wellOrderLinearOrder V
  precomplexHomology R K k

/-- Definitional equation for `PreAbstractSimplicialComplex.precomplexHomologyOrderFree`. -/
lemma precomplexHomologyOrderFree_def (R : Type v) [Ring R]
    {V : Type u} (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    precomplexHomologyOrderFree R K k =
      let _ := wellOrderLinearOrder V
      precomplexHomology R K k := rfl

/-- Order-free morphism on `precomplexHomologyOrderFree` induced by a simplicial map
`f : SimplicialMap K L`. -/
def precomplexHomologyMapOrderFree (R : Type v) [Ring R]
    {V W : Type u} [dW : DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : @SimplicialMap V W dW K L) (k : ℕ) :
    precomplexHomologyOrderFree R K k ⟶ precomplexHomologyOrderFree R L k :=
  let instV := wellOrderLinearOrder V
  let instW := wellOrderLinearOrder W
  @precomplexHomologyMap V W instV instW R _ K L
    (@castSimplicialMap V W dW instW.toDecidableEq K L f) k

/-- Definitional equation for `PreAbstractSimplicialComplex.precomplexHomologyMapOrderFree`. -/
lemma precomplexHomologyMapOrderFree_def (R : Type v) [Ring R]
    {V W : Type u} [dW : DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    (f : @SimplicialMap V W dW K L) (k : ℕ) :
    precomplexHomologyMapOrderFree R f k =
      let instV := wellOrderLinearOrder V
      let instW := wellOrderLinearOrder W
      @precomplexHomologyMap V W instV instW R _ K L
        (@castSimplicialMap V W dW instW.toDecidableEq K L f) k := rfl

/-- The identity simplicial map induces the identity morphism on `precomplexHomologyOrderFree`. -/
@[simp]
theorem precomplexHomologyMapOrderFree_id (R : Type v) [Ring R]
    {V : Type u} [dV : DecidableEq V] (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    precomplexHomologyMapOrderFree R (SimplicialMap.id K) k =
      𝟙 (precomplexHomologyOrderFree R K k) := by
  let instV := wellOrderLinearOrder V
  have hid : @castSimplicialMap V V dV instV.toDecidableEq K K (SimplicialMap.id K) =
      @SimplicialMap.id V instV.toDecidableEq K :=
    DFunLike.ext _ _ fun _ ↦ by simp
  change @precomplexHomologyMap V V instV instV R _ K K
      (@castSimplicialMap V V dV instV.toDecidableEq K K (SimplicialMap.id K)) k =
    𝟙 (@precomplexHomology V instV R _ K k)
  rw [hid]
  exact @precomplexHomologyMap_id V instV R _ K k

/-- Composition of simplicial maps corresponds to composition of induced morphisms on
`precomplexHomologyOrderFree`. -/
@[reassoc]
theorem precomplexHomologyMapOrderFree_comp (R : Type v) [Ring R]
    {V W Z : Type u} [dW : DecidableEq W] [dZ : DecidableEq Z]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {P : PreAbstractSimplicialComplex Z}
    (g : @SimplicialMap W Z dZ L P) (f : @SimplicialMap V W dW K L) (k : ℕ) :
    precomplexHomologyMapOrderFree R (g.comp f) k =
      precomplexHomologyMapOrderFree R f k ≫ precomplexHomologyMapOrderFree R g k := by
  let instV := wellOrderLinearOrder V
  let instW := wellOrderLinearOrder W
  let instZ := wellOrderLinearOrder Z
  have hcomp : @castSimplicialMap V Z dZ instZ.toDecidableEq K P (g.comp f) =
      @SimplicialMap.comp V W Z instW.toDecidableEq instZ.toDecidableEq K L P
        (@castSimplicialMap W Z dZ instZ.toDecidableEq L P g)
        (@castSimplicialMap V W dW instW.toDecidableEq K L f) :=
    DFunLike.ext _ _ fun _ ↦ by simp
  change @precomplexHomologyMap V Z instV instZ R _ K P
      (@castSimplicialMap V Z dZ instZ.toDecidableEq K P (g.comp f)) k =
    @precomplexHomologyMap V W instV instW R _ K L
        (@castSimplicialMap V W dW instW.toDecidableEq K L f) k ≫
      @precomplexHomologyMap W Z instW instZ R _ L P
        (@castSimplicialMap W Z dZ instZ.toDecidableEq L P g) k
  rw [hcomp]
  exact @precomplexHomologyMap_comp V W Z instV instW instZ R _ K L P
    (@castSimplicialMap W Z dZ instZ.toDecidableEq L P g)
    (@castSimplicialMap V W dW instW.toDecidableEq K L f) k

/-- Contiguous simplicial maps induce identical morphisms on `precomplexHomologyOrderFree`. -/
theorem precomplexHomologyMapOrderFree_eq_of_areContiguous (R : Type v) [Ring R]
    {V W : Type u} [dW : DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {f g : @SimplicialMap V W dW K L} (hfg : AreContiguous f g) (k : ℕ) :
    precomplexHomologyMapOrderFree R f k = precomplexHomologyMapOrderFree R g k := by
  let instV := wellOrderLinearOrder V
  let instW := wellOrderLinearOrder W
  exact @precomplexHomologyMap_eq_of_areContiguous V W instV instW R _ K L
    (@castSimplicialMap V W dW instW.toDecidableEq K L f)
    (@castSimplicialMap V W dW instW.toDecidableEq K L g)
    (areContiguous_castSimplicialMap hfg) k

/-- Simplicial maps in the same contiguity class induce identical morphisms on
`precomplexHomologyOrderFree`. -/
theorem precomplexHomologyMapOrderFree_eq_of_sameContiguityClass (R : Type v) [Ring R]
    {V W : Type u} [dW : DecidableEq W]
    {K : PreAbstractSimplicialComplex V} {L : PreAbstractSimplicialComplex W}
    {f g : @SimplicialMap V W dW K L} (hfg : SameContiguityClass f g) (k : ℕ) :
    precomplexHomologyMapOrderFree R f k = precomplexHomologyMapOrderFree R g k := by
  let instV := wellOrderLinearOrder V
  let instW := wellOrderLinearOrder W
  exact @precomplexHomologyMap_eq_of_sameContiguityClass V W instV instW R _ K L
    (@castSimplicialMap V W dW instW.toDecidableEq K L f)
    (@castSimplicialMap V W dW instW.toDecidableEq K L g)
    (sameContiguityClass_castSimplicialMap hfg) k

end OrderFreeHomology

/-! ### 3. Covariant & Contravariant Contiguity Interleaving Stability -/

section InterleavingStability

open scoped NNReal ENNReal

/-- Covariant persistence diagram in `ModuleCat.{max u v} R` sending `t : ℝ` to the order-free
`k`-th simplicial homology of a monotone precomplex filtration
`F : ℝ → PreAbstractSimplicialComplex V`. -/
def precomplexHomologyDiagram (R : Type v) [Ring R]
    {V : Type u} {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ' ≤ F δ) (k : ℕ) :
    PaperLib.CategoryTheory.Preorder.Diagram ℝ (ModuleCat.{max u v} R) where
  obj t := precomplexHomologyOrderFree R (F t) k
  map {t₁ t₂} ht :=
    let _ := wellOrderLinearOrder V
    precomplexHomologyMapOrderFree R (SimplicialMap.inclusion (hF ht.le)) k
  map_id t := by
    let instV := wellOrderLinearOrder V
    have hinc : @SimplicialMap.inclusion V (F t) (F t) instV.toDecidableEq (hF (le_refl t)) =
        @SimplicialMap.id V instV.toDecidableEq (F t) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    change @precomplexHomologyMapOrderFree R _ V V instV.toDecidableEq (F t) (F t)
        (@SimplicialMap.inclusion V (F t) (F t) instV.toDecidableEq (hF (le_refl t))) k =
      𝟙 (precomplexHomologyOrderFree R (F t) k)
    rw [hinc]
    exact @precomplexHomologyMapOrderFree_id R _ V instV.toDecidableEq (F t) k
  map_comp {t₁ t₂ t₃} h₁₂ h₂₃ := by
    let instV := wellOrderLinearOrder V
    have hinc : @SimplicialMap.inclusion V (F t₁) (F t₃) instV.toDecidableEq
          (hF (h₁₂.le.trans h₂₃.le)) =
        @SimplicialMap.comp V V V instV.toDecidableEq instV.toDecidableEq (F t₁) (F t₂) (F t₃)
          (@SimplicialMap.inclusion V (F t₂) (F t₃) instV.toDecidableEq (hF h₂₃.le))
          (@SimplicialMap.inclusion V (F t₁) (F t₂) instV.toDecidableEq (hF h₁₂.le)) :=
      DFunLike.ext _ _ fun _ ↦ by simp
    change @precomplexHomologyMapOrderFree R _ V V instV.toDecidableEq (F t₁) (F t₃)
        (@SimplicialMap.inclusion V (F t₁) (F t₃) instV.toDecidableEq
          (hF (h₁₂.le.trans h₂₃.le))) k =
      @precomplexHomologyMapOrderFree R _ V V instV.toDecidableEq (F t₁) (F t₂)
          (@SimplicialMap.inclusion V (F t₁) (F t₂) instV.toDecidableEq (hF h₁₂.le)) k ≫
        @precomplexHomologyMapOrderFree R _ V V instV.toDecidableEq (F t₂) (F t₃)
          (@SimplicialMap.inclusion V (F t₂) (F t₃) instV.toDecidableEq (hF h₂₃.le)) k
    rw [hinc]
    exact @precomplexHomologyMapOrderFree_comp R _ V V V instV.toDecidableEq instV.toDecidableEq
      (F t₁) (F t₂) (F t₃)
      (@SimplicialMap.inclusion V (F t₂) (F t₃) instV.toDecidableEq (hF h₂₃.le))
      (@SimplicialMap.inclusion V (F t₁) (F t₂) instV.toDecidableEq (hF h₁₂.le)) k

/-- Definitional equation for `PreAbstractSimplicialComplex.precomplexHomologyDiagram`. -/
lemma precomplexHomologyDiagram_def (R : Type v) [Ring R]
    {V : Type u} {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ' ≤ F δ) (k : ℕ) :
    precomplexHomologyDiagram R hF k =
      { obj := fun t ↦ precomplexHomologyOrderFree R (F t) k
        map := fun {_ _} ht ↦
          let _ := wellOrderLinearOrder V
          precomplexHomologyMapOrderFree R (SimplicialMap.inclusion (hF ht.le)) k
        map_id := (precomplexHomologyDiagram R hF k).map_id
        map_comp := (precomplexHomologyDiagram R hF k).map_comp } := rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.precomplexHomologyDiagram` at `t`. -/
@[simp, grind =]
lemma precomplexHomologyDiagram_obj (R : Type v) [Ring R]
    {V : Type u} {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ' ≤ F δ) (k : ℕ) (t : ℝ) :
    (precomplexHomologyDiagram R hF k).obj t = precomplexHomologyOrderFree R (F t) k := rfl

/-- Morphism evaluation of `PreAbstractSimplicialComplex.precomplexHomologyDiagram` on `t₁ ≤ t₂`. -/
@[simp]
lemma precomplexHomologyDiagram_map (R : Type v) [Ring R]
    {V : Type u} [dV : DecidableEq V] {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ' ≤ F δ) (k : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (precomplexHomologyDiagram R hF k).map (homOfLE ht) =
      precomplexHomologyMapOrderFree R (SimplicialMap.inclusion (hF ht)) k := by
  let instV := wellOrderLinearOrder V
  have hinc : @castSimplicialMap V V instV.toDecidableEq dV (F t₁) (F t₂)
      (@SimplicialMap.inclusion V (F t₁) (F t₂) instV.toDecidableEq (hF ht)) =
      @SimplicialMap.inclusion V (F t₁) (F t₂) dV (hF ht) :=
    DFunLike.ext _ _ fun _ ↦ by simp
  change @precomplexHomologyMapOrderFree R _ V V instV.toDecidableEq (F t₁) (F t₂)
      (@SimplicialMap.inclusion V (F t₁) (F t₂) instV.toDecidableEq (hF ht)) k =
    @precomplexHomologyMapOrderFree R _ V V dV (F t₁) (F t₂)
      (@SimplicialMap.inclusion V (F t₁) (F t₂) dV (hF ht)) k
  rw [← hinc]
  obtain rfl := Subsingleton.elim dV instV.toDecidableEq
  rw [castSimplicialMap_self]

/-- **Covariant contiguity interleaving stability**: if two monotone precomplex filtrations `F, G`
are connected by simplicial maps `φ δ : F δ → G (δ + η)` and `ψ δ : G δ → F (δ + η)` (`0 ≤ η`)
whose naturality squares and round-trips commute up to simplicial contiguity, then the real
interleaving distance between their order-free simplicial homology persistence diagrams is at most
`ENNReal.ofReal η`. -/
theorem realInterleavingDist_precomplexHomologyDiagram_le_of_contiguity
    (R : Type v) [Ring R] {V W : Type u} [DecidableEq V] [DecidableEq W]
    {F : ℝ → PreAbstractSimplicialComplex V} (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ' ≤ F δ)
    {G : ℝ → PreAbstractSimplicialComplex W} (hG : ∀ {δ' δ : ℝ}, δ' ≤ δ → G δ' ≤ G δ)
    (k : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (φ : ∀ δ : ℝ, SimplicialMap (F δ) (G (δ + η)))
    (ψ : ∀ δ : ℝ, SimplicialMap (G δ) (F (δ + η)))
    (hφ : ∀ {δ' δ : ℝ} (h : δ' ≤ δ), AreContiguous
      ((SimplicialMap.inclusion (hG (add_le_add_left h η))).comp (φ δ'))
      ((φ δ).comp (SimplicialMap.inclusion (hF h))))
    (hψ : ∀ {δ' δ : ℝ} (h : δ' ≤ δ), AreContiguous
      ((SimplicialMap.inclusion (hF (add_le_add_left h η))).comp (ψ δ'))
      ((ψ δ).comp (SimplicialMap.inclusion (hG h))))
    (hψφ : ∀ δ : ℝ, AreContiguous ((ψ (δ + η)).comp (φ δ))
      (SimplicialMap.inclusion
        (hF ((le_add_of_nonneg_right hη).trans (le_add_of_nonneg_right hη)))))
    (hφψ : ∀ δ : ℝ, AreContiguous ((φ (δ + η)).comp (ψ δ))
      (SimplicialMap.inclusion
        (hG ((le_add_of_nonneg_right hη).trans (le_add_of_nonneg_right hη))))) :
    PaperLib.CategoryTheory.realInterleavingDist
      (precomplexHomologyDiagram R hF k) (precomplexHomologyDiagram R hG k) ≤
        ENNReal.ofReal η := by
  let η₀ : ℝ≥0 := ⟨η, hη⟩
  have hη_eq : (η₀ : ℝ) = η := rfl
  rw [ENNReal.ofReal_eq_coe_nnreal hη]
  refine PaperLib.CategoryTheory.interleavingDist_le_of_interleaving
    (hσ := PaperLib.CategoryTheory.Preorder.monotone_realShiftRay) (δ := η₀) ?_
  refine
    { φ := fun p ↦ precomplexHomologyMapOrderFree R (φ p) k
      ψ := fun p ↦ precomplexHomologyMapOrderFree R (ψ p) k
      naturality_φ := fun {p q} h ↦ ?_
      naturality_ψ := fun {p q} h ↦ ?_
      φ_ψ := fun p ↦ ?_
      ψ_φ := fun p ↦ ?_ }
  · simp only [precomplexHomologyDiagram_map]
    change precomplexHomologyMapOrderFree R (SimplicialMap.inclusion (hF h)) k ≫
        precomplexHomologyMapOrderFree R (φ q) k =
      precomplexHomologyMapOrderFree R (φ p) k ≫
        precomplexHomologyMapOrderFree R
          (SimplicialMap.inclusion (hG (add_le_add_left h η))) k
    rw [← precomplexHomologyMapOrderFree_comp, ← precomplexHomologyMapOrderFree_comp]
    exact (precomplexHomologyMapOrderFree_eq_of_areContiguous R (hφ h) k).symm
  · simp only [precomplexHomologyDiagram_map]
    change precomplexHomologyMapOrderFree R (SimplicialMap.inclusion (hG h)) k ≫
        precomplexHomologyMapOrderFree R (ψ q) k =
      precomplexHomologyMapOrderFree R (ψ p) k ≫
        precomplexHomologyMapOrderFree R
          (SimplicialMap.inclusion (hF (add_le_add_left h η))) k
    rw [← precomplexHomologyMapOrderFree_comp, ← precomplexHomologyMapOrderFree_comp]
    exact (precomplexHomologyMapOrderFree_eq_of_areContiguous R (hψ h) k).symm
  · simp only [precomplexHomologyDiagram_map]
    change precomplexHomologyMapOrderFree R (φ p) k ≫
        precomplexHomologyMapOrderFree R (ψ (p + η)) k =
      precomplexHomologyMapOrderFree R
        (SimplicialMap.inclusion
          (hF ((le_add_of_nonneg_right hη).trans (le_add_of_nonneg_right hη)))) k
    rw [← precomplexHomologyMapOrderFree_comp]
    exact precomplexHomologyMapOrderFree_eq_of_areContiguous R (hψφ p) k
  · simp only [precomplexHomologyDiagram_map]
    change precomplexHomologyMapOrderFree R (ψ p) k ≫
        precomplexHomologyMapOrderFree R (φ (p + η)) k =
      precomplexHomologyMapOrderFree R
        (SimplicialMap.inclusion
          (hG ((le_add_of_nonneg_right hη).trans (le_add_of_nonneg_right hη)))) k
    rw [← precomplexHomologyMapOrderFree_comp]
    exact precomplexHomologyMapOrderFree_eq_of_areContiguous R (hφψ p) k

/-- Covariant persistence diagram in `ModuleCat.{max u v} R` associated to an antitone precomplex
filtration `F : ℝ → PreAbstractSimplicialComplex V` (`δ' ≤ δ → F δ ≤ F δ'`), sending `t : ℝ` to
`precomplexHomologyOrderFree R (F (-t)) k`. -/
def contravariantPrecomplexHomologyDiagram (R : Type v) [Ring R]
    {V : Type u} {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ ≤ F δ') (k : ℕ) :
    PaperLib.CategoryTheory.Preorder.Diagram ℝ (ModuleCat.{max u v} R) :=
  precomplexHomologyDiagram R (F := fun t ↦ F (-t)) (fun h ↦ hF (neg_le_neg h)) k

/-- Definitional equation for
`PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram`. -/
lemma contravariantPrecomplexHomologyDiagram_def (R : Type v) [Ring R]
    {V : Type u} {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ ≤ F δ') (k : ℕ) :
    contravariantPrecomplexHomologyDiagram R hF k =
      precomplexHomologyDiagram R (F := fun t ↦ F (-t)) (fun h ↦ hF (neg_le_neg h)) k := rfl

/-- Object evaluation of `PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram`
at `t`. -/
@[simp, grind =]
lemma contravariantPrecomplexHomologyDiagram_obj (R : Type v) [Ring R]
    {V : Type u} {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ ≤ F δ') (k : ℕ) (t : ℝ) :
    (contravariantPrecomplexHomologyDiagram R hF k).obj t =
      precomplexHomologyOrderFree R (F (-t)) k := rfl

/-- Morphism evaluation of `PreAbstractSimplicialComplex.contravariantPrecomplexHomologyDiagram`
on `t₁ ≤ t₂`. -/
@[simp]
lemma contravariantPrecomplexHomologyDiagram_map (R : Type v) [Ring R]
    {V : Type u} [DecidableEq V] {F : ℝ → PreAbstractSimplicialComplex V}
    (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ ≤ F δ') (k : ℕ) {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) :
    (contravariantPrecomplexHomologyDiagram R hF k).map (homOfLE ht) =
      precomplexHomologyMapOrderFree R (SimplicialMap.inclusion (hF (neg_le_neg ht))) k :=
  precomplexHomologyDiagram_map R (fun h ↦ hF (neg_le_neg h)) k ht

private lemma areContiguous_two_step_neg {V W : Type u} [DecidableEq V] [DecidableEq W]
    {F : ℝ → PreAbstractSimplicialComplex V} {G : ℝ → PreAbstractSimplicialComplex W}
    (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ ≤ F δ')
    {η : ℝ} (hη : 0 ≤ η)
    (φ : ∀ δ : ℝ, SimplicialMap (F δ) (G (δ - η)))
    (ψ : ∀ δ : ℝ, SimplicialMap (G δ) (F (δ - η)))
    (hψφ : ∀ δ : ℝ, AreContiguous ((ψ (δ - η)).comp (φ δ))
      (SimplicialMap.inclusion (hF ((sub_le_self _ hη).trans (sub_le_self _ hη)))))
    {t s : ℝ} (hs : s = -t - η)
    (hsub₁ : -(t + η + η) ≤ s - η) (hGs : G (-t - η) ≤ G s) :
    AreContiguous
      (((SimplicialMap.inclusion (hF hsub₁)).comp (ψ s)).comp
        ((SimplicialMap.inclusion hGs).comp (φ (-t))))
      (SimplicialMap.inclusion
        (hF (neg_le_neg ((le_add_of_nonneg_right hη).trans (le_add_of_nonneg_right hη))))) := by
  subst hs
  have h1 :
      ((SimplicialMap.inclusion (hF hsub₁)).comp (ψ (-t - η))).comp
        ((SimplicialMap.inclusion hGs).comp (φ (-t))) =
      (SimplicialMap.inclusion (hF hsub₁)).comp ((ψ (-t - η)).comp (φ (-t))) :=
    DFunLike.ext _ _ fun _ ↦ by simp
  rw [h1]
  have hcont := (hψφ (-t)).comp_left (SimplicialMap.inclusion (hF hsub₁))
  have hinc : (SimplicialMap.inclusion (hF hsub₁)).comp
      (SimplicialMap.inclusion (hF ((sub_le_self _ hη).trans (sub_le_self _ hη)))) =
      SimplicialMap.inclusion
        (hF (neg_le_neg ((le_add_of_nonneg_right hη).trans (le_add_of_nonneg_right hη)))) :=
    DFunLike.ext _ _ fun _ ↦ by simp
  rwa [hinc] at hcont

/-- **Contravariant contiguity interleaving stability**: if two antitone precomplex filtrations
`F, G` are connected by simplicial maps `φ δ : F δ → G (δ - η)` and `ψ δ : G δ → F (δ - η)`
(`0 ≤ η`) whose naturality squares and round-trips commute up to simplicial contiguity, then the
real interleaving distance between their covariant order-free simplicial homology persistence
diagrams `t ↦ H_k(F(-t))` and `t ↦ H_k(G(-t))` is at most `ENNReal.ofReal η`. -/
theorem realInterleavingDist_contravariantPrecomplexHomologyDiagram_le_of_contiguity
    (R : Type v) [Ring R] {V W : Type u} [DecidableEq V] [DecidableEq W]
    {F : ℝ → PreAbstractSimplicialComplex V} (hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ ≤ F δ')
    {G : ℝ → PreAbstractSimplicialComplex W} (hG : ∀ {δ' δ : ℝ}, δ' ≤ δ → G δ ≤ G δ')
    (k : ℕ) {η : ℝ} (hη : 0 ≤ η)
    (φ : ∀ δ : ℝ, SimplicialMap (F δ) (G (δ - η)))
    (ψ : ∀ δ : ℝ, SimplicialMap (G δ) (F (δ - η)))
    (hφ : ∀ {δ' δ : ℝ} (h : δ' ≤ δ), AreContiguous
      ((SimplicialMap.inclusion (hG (sub_le_sub_right h η))).comp (φ δ))
      ((φ δ').comp (SimplicialMap.inclusion (hF h))))
    (hψ : ∀ {δ' δ : ℝ} (h : δ' ≤ δ), AreContiguous
      ((SimplicialMap.inclusion (hF (sub_le_sub_right h η))).comp (ψ δ))
      ((ψ δ').comp (SimplicialMap.inclusion (hG h))))
    (hψφ : ∀ δ : ℝ, AreContiguous ((ψ (δ - η)).comp (φ δ))
      (SimplicialMap.inclusion (hF ((sub_le_self _ hη).trans (sub_le_self _ hη)))))
    (hφψ : ∀ δ : ℝ, AreContiguous ((φ (δ - η)).comp (ψ δ))
      (SimplicialMap.inclusion (hG ((sub_le_self _ hη).trans (sub_le_self _ hη))))) :
    PaperLib.CategoryTheory.realInterleavingDist
      (contravariantPrecomplexHomologyDiagram R hF k)
      (contravariantPrecomplexHomologyDiagram R hG k) ≤ ENNReal.ofReal η := by
  let φ' : ∀ t : ℝ, SimplicialMap (F (-t)) (G (-(t + η))) :=
    fun t ↦ (SimplicialMap.inclusion (hG (by linarith : -(t + η) ≤ -t - η))).comp (φ (-t))
  let ψ' : ∀ t : ℝ, SimplicialMap (G (-t)) (F (-(t + η))) :=
    fun t ↦ (SimplicialMap.inclusion (hF (by linarith : -(t + η) ≤ -t - η))).comp (ψ (-t))
  refine realInterleavingDist_precomplexHomologyDiagram_le_of_contiguity R
    (fun h ↦ hF (neg_le_neg h)) (fun h ↦ hG (neg_le_neg h)) k hη φ' ψ'
    (fun {t₁ t₂} h ↦ ?_) (fun {t₁ t₂} h ↦ ?_)
    (fun t ↦ areContiguous_two_step_neg hF hη φ ψ hψφ (by abel)
      (by linarith : -(t + η + η) ≤ -(t + η) - η)
      (hG (by linarith : -(t + η) ≤ -t - η)))
    (fun t ↦ areContiguous_two_step_neg hG hη ψ φ hφψ (by abel)
      (by linarith : -(t + η + η) ≤ -(t + η) - η)
      (hF (by linarith : -(t + η) ≤ -t - η)))
  · have hstep := (hφ (neg_le_neg h)).comp_left
      (SimplicialMap.inclusion (hG (by linarith : -(t₂ + η) ≤ -t₂ - η)))
    have hL : (SimplicialMap.inclusion (hG (by linarith : -(t₂ + η) ≤ -t₂ - η))).comp
        ((SimplicialMap.inclusion (hG (sub_le_sub_right (neg_le_neg h) η))).comp (φ (-t₁))) =
        (SimplicialMap.inclusion (hG (neg_le_neg (add_le_add_left h η)))).comp (φ' t₁) :=
      DFunLike.ext _ _ fun _ ↦ by simp [φ']
    have hR : (SimplicialMap.inclusion (hG (by linarith : -(t₂ + η) ≤ -t₂ - η))).comp
        ((φ (-t₂)).comp (SimplicialMap.inclusion (hF (neg_le_neg h)))) =
        (φ' t₂).comp (SimplicialMap.inclusion (hF (neg_le_neg h))) :=
      DFunLike.ext _ _ fun _ ↦ by simp [φ']
    rwa [hL, hR] at hstep
  · have hstep := (hψ (neg_le_neg h)).comp_left
      (SimplicialMap.inclusion (hF (by linarith : -(t₂ + η) ≤ -t₂ - η)))
    have hL : (SimplicialMap.inclusion (hF (by linarith : -(t₂ + η) ≤ -t₂ - η))).comp
        ((SimplicialMap.inclusion (hF (sub_le_sub_right (neg_le_neg h) η))).comp (ψ (-t₁))) =
        (SimplicialMap.inclusion (hF (neg_le_neg (add_le_add_left h η)))).comp (ψ' t₁) :=
      DFunLike.ext _ _ fun _ ↦ by simp [ψ']
    have hR : (SimplicialMap.inclusion (hF (by linarith : -(t₂ + η) ≤ -t₂ - η))).comp
        ((ψ (-t₂)).comp (SimplicialMap.inclusion (hG (neg_le_neg h)))) =
        (ψ' t₂).comp (SimplicialMap.inclusion (hG (neg_le_neg h))) :=
      DFunLike.ext _ _ fun _ ↦ by simp [ψ']
    rwa [hL, hR] at hstep

end InterleavingStability

/-! ### 4. Base-Case Witnesses and Separation Checks -/

section Witnesses

/-- On the full `1`-simplex `⊤ : AbstractSimplicialComplex (Fin 2)`, the two distinct constant
simplicial maps to `0` and `1` are contiguous and induce identical maps on ordered simplicial
homology in every degree `k`. -/
theorem homologyMap_const_top_fin_two_eq (R : Type v) [Ring R] (k : ℕ) :
    let K : AbstractSimplicialComplex (Fin 2) := ⊤
    let c₀ := SimplicialMap.const K.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex (0 : Fin 2) (K.singleton_mem 0)
    let c₁ := SimplicialMap.const K.toPreAbstractSimplicialComplex
      K.toPreAbstractSimplicialComplex (1 : Fin 2) (K.singleton_mem 1)
    c₀ ≠ c₁ ∧
      AreContiguous c₀ c₁ ∧
        HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R c₀) k =
          HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R c₁) k := by
  intro K c₀ c₁
  have hne : c₀ ≠ c₁ := fun h ↦ by
    have h0 := DFunLike.congr_fun h 0
    simp [c₀, c₁] at h0
  have hcont : AreContiguous c₀ c₁ := fun σ hσ ↦
    ((K.toPreAbstractSimplicialComplex.isRelLowerSet_faces hσ).1.image _).mono
      Finset.subset_union_left
  exact ⟨hne, hcont,
    AbstractSimplicialComplex.homologyMap_orderedSimplicialChainComplexMap_eq_of_areContiguous
      R hcont k⟩

/-- Separation witness: on the discrete two-point complex `⊥ : AbstractSimplicialComplex (Fin 2)`,
the two constant simplicial maps to `0` and `1` are not contiguous and induce distinct morphisms on
degree-`0` ordered simplicial homology over any nontrivial ring `R`. -/
theorem homologyMap_const_bot_fin_two_ne (R : Type v) [Ring R] [Nontrivial R] :
    let D : AbstractSimplicialComplex (Fin 2) := ⊥
    let c₀ := SimplicialMap.const D.toPreAbstractSimplicialComplex
      D.toPreAbstractSimplicialComplex (0 : Fin 2) (D.singleton_mem 0)
    let c₁ := SimplicialMap.const D.toPreAbstractSimplicialComplex
      D.toPreAbstractSimplicialComplex (1 : Fin 2) (D.singleton_mem 1)
    ¬ AreContiguous c₀ c₁ ∧
      HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R c₀) 0 ≠
        HomologicalComplex.homologyMap (TauCeti.orderedSimplicialChainComplexMap R c₁) 0 := by
  intro D c₀ c₁
  have hncont : ¬ AreContiguous c₀ c₁ := fun h ↦ by
    have h0 := h (D.singleton_mem (0 : Fin 2))
    have hcard : ({(0 : Fin 2), 1} : Finset (Fin 2)) ∈ D := by
      simpa [c₀, c₁, Finset.image_singleton, Finset.singleton_union] using h0
    obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp hcard
    have hc := congrArg Finset.card hv
    simp at hc
  refine ⟨hncont, fun heq ↦ ?_⟩
  let C := TauCeti.orderedSimplicialChainComplex D R
  have hd0 : C.d 0 0 = 0 := C.shape 0 0 (by simp)
  have hd1 : C.d 1 0 = 0 := by
    rw [TauCeti.orderedSimplicialChainComplex_d]
    have : IsEmpty (AbstractSimplicialComplex.RealizationCell D 1) := ⟨fun c ↦ by
      obtain ⟨v, hv⟩ := TauCeti.AbstractSimplicialComplex.mem_bot.mp c.val.property
      have hcard := c.property
      rw [hv, Finset.card_singleton] at hcard
      omega⟩
    have hbd : TauCeti.OrderedSimplicialChain.boundary (K := D) R 0 = 0 :=
      LinearMap.ext fun x ↦ by rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    rw [hbd]
    simp
  have : IsIso (C.iCycles 0) := HomologicalComplex.isIso_iCycles C 0 0 (by simp) hd0
  have : IsIso (C.homologyπ 0) := HomologicalComplex.isIso_homologyπ C 1 0 (by simp) hd1
  let f₀ := TauCeti.orderedSimplicialChainComplexMap R c₀
  let f₁ := TauCeti.orderedSimplicialChainComplexMap R c₁
  have hcyc : HomologicalComplex.cyclesMap f₀ 0 = HomologicalComplex.cyclesMap f₁ 0 := by
    rw [← cancel_mono (C.homologyπ 0), ← HomologicalComplex.homologyπ_naturality,
      ← HomologicalComplex.homologyπ_naturality, heq]
  have hf : f₀.f 0 = f₁.f 0 := by
    rw [← cancel_epi (C.iCycles 0), ← HomologicalComplex.cyclesMap_i,
      ← HomologicalComplex.cyclesMap_i, hcyc]
  have hmap : TauCeti.OrderedSimplicialChain.map R c₀ 0 =
      TauCeti.OrderedSimplicialChain.map R c₁ 0 := by
    have hmod :
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map (K := D) (L := D) R c₀ 0) =
        ModuleCat.ofHom (TauCeti.OrderedSimplicialChain.map (K := D) (L := D) R c₁ 0) := by
      have h' := congrArg
        (fun m : C.X 0 ⟶ C.X 0 ↦
          eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := D) R 0).symm ≫ m ≫
            eqToHom (TauCeti.orderedSimplicialChainComplex_X (K := D) R 0)) hf
      simpa [f₀, f₁, TauCeti.orderedSimplicialChainComplexMap_f, Category.assoc] using h'
    exact ModuleCat.hom_ext_iff.mp hmod
  have h1 := LinearMap.congr_fun hmap
    (Finsupp.single (AbstractSimplicialComplex.RealizationCell.vertex D (0 : Fin 2)) (1 : R))
  simp only [TauCeti.OrderedSimplicialChain.map_single, one_smul] at h1
  have hv0 : c₀ ∘ (AbstractSimplicialComplex.RealizationCell.vertex D (0 : Fin 2)).vertexEmbedding =
      (AbstractSimplicialComplex.RealizationCell.vertex D (0 : Fin 2)).vertexEmbedding := by
    ext i; simp [c₀]
  have hv1 : c₁ ∘ (AbstractSimplicialComplex.RealizationCell.vertex D (0 : Fin 2)).vertexEmbedding =
      (AbstractSimplicialComplex.RealizationCell.vertex D (1 : Fin 2)).vertexEmbedding := by
    ext i; simp [c₁]
  rw [hv0, hv1, TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding,
    TauCeti.OrderedSimplicialChain.tupleChain_vertexEmbedding] at h1
  have hcoeff := DFunLike.congr_fun h1
    (AbstractSimplicialComplex.RealizationCell.vertex D (0 : Fin 2))
  have hne_cell : AbstractSimplicialComplex.RealizationCell.vertex D (1 : Fin 2) ≠
      AbstractSimplicialComplex.RealizationCell.vertex D (0 : Fin 2) := fun h ↦ by
    have hs := congrArg (fun x : AbstractSimplicialComplex.RealizationCell D 0 ↦ x.val.val) h
    simp only [AbstractSimplicialComplex.RealizationCell.vertex_val, Finset.singleton_inj] at hs
    exact absurd hs (by decide)
  rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne_cell.symm] at hcoeff
  exact one_ne_zero hcoeff

/-- Base-case witness: the real interleaving distance of the contravariant homology persistence
diagram of a constant filtration with itself is `0`. -/
theorem realInterleavingDist_contravariantPrecomplexHomologyDiagram_self
    (R : Type v) [Ring R] {V : Type u} (K : PreAbstractSimplicialComplex V) (k : ℕ) :
    PaperLib.CategoryTheory.realInterleavingDist
      (contravariantPrecomplexHomologyDiagram R (F := fun _ : ℝ ↦ K) (fun _ ↦ le_rfl) k)
      (contravariantPrecomplexHomologyDiagram R (F := fun _ : ℝ ↦ K) (fun _ ↦ le_rfl) k) = 0 :=
  PaperLib.CategoryTheory.realInterleavingDist_self _

/-- Non-trivial filtration interleaving witness: for any `K : PreAbstractSimplicialComplex (Fin 2)`
and threshold filtration `F δ := if δ ≤ 0 then K else ⊥`, shifting `F` by `1` produces a
`1`-interleaved pair whose contravariant simplicial homology persistence diagrams have real
interleaving distance at most `ENNReal.ofReal 1`. -/
theorem realInterleavingDist_contravariantPrecomplexHomologyDiagram_shift
    (R : Type v) [Ring R] (K : PreAbstractSimplicialComplex (Fin 2)) (k : ℕ) :
    let F : ℝ → PreAbstractSimplicialComplex (Fin 2) := fun δ ↦ if δ ≤ 0 then K else ⊥
    let G : ℝ → PreAbstractSimplicialComplex (Fin 2) := fun δ ↦ if δ ≤ 1 then K else ⊥
    let hF : ∀ {δ' δ : ℝ}, δ' ≤ δ → F δ ≤ F δ' := fun {δ' δ} h ↦ by
      dsimp only [F]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h.trans h1) h2
      · exact bot_le
      · exact le_rfl
    let hG : ∀ {δ' δ : ℝ}, δ' ≤ δ → G δ ≤ G δ' := fun {δ' δ} h ↦ by
      dsimp only [G]
      split_ifs with h1 h2
      · exact le_rfl
      · exact absurd (h.trans h1) h2
      · exact bot_le
      · exact le_rfl
    PaperLib.CategoryTheory.realInterleavingDist
      (contravariantPrecomplexHomologyDiagram R hF k)
      (contravariantPrecomplexHomologyDiagram R hG k) ≤ ENNReal.ofReal 1 := by
  intro F G hF hG
  have hFG : ∀ δ : ℝ, F δ ≤ G (δ - 1) := fun δ ↦ by
    dsimp only [F, G]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact absurd (by linarith) ‹_›
  have hGF : ∀ δ : ℝ, G δ ≤ F (δ - 1) := fun δ ↦ by
    dsimp only [F, G]
    split_ifs <;> first | exact le_rfl | exact bot_le | exact absurd (by linarith) ‹_›
  refine realInterleavingDist_contravariantPrecomplexHomologyDiagram_le_of_contiguity R hF hG k
    zero_le_one (fun δ ↦ SimplicialMap.inclusion (hFG δ))
    (fun δ ↦ SimplicialMap.inclusion (hGF δ))
    (fun {δ' δ} h ↦ AreContiguous.of_eqOn fun _ _ ↦ by simp)
    (fun {δ' δ} h ↦ AreContiguous.of_eqOn fun _ _ ↦ by simp)
    (fun δ ↦ AreContiguous.of_eqOn fun _ _ ↦ by simp)
    (fun δ ↦ AreContiguous.of_eqOn fun _ _ ↦ by simp)

end Witnesses

end PreAbstractSimplicialComplex

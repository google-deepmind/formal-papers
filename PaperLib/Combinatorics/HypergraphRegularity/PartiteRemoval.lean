module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import TauCeti.Combinatorics.Hypergraph.Basic

import PaperLib.Combinatorics.HypergraphRegularity.PartiteSimplexRemoval
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# General Partite Hypergraph Removal Lemma

This module proves the general partite `r`-uniform hypergraph removal lemma (Tao 2006) with
arbitrary (possibly unequal or empty) vertex-class sizes, under standard Lean axioms, by reducing
to the Loeb-product partite hypergraph removal lemma
`LoebProduct.partite_hypergraph_removal_of_family`.

## Main declarations

* `TauCeti.UniformHypergraph.partite_removal_heterogeneous`: general partite `r`-uniform removal
  lemma (`1 ≤ r`) for arbitrary finite vertex classes `V : Fin s → Type u` and edge-indexed
  tuple families `H : ∀ e : Finset (Fin s), Finset (∀ i : e, V i)`.
* `TauCeti.UniformHypergraph.IsTransversalCopy`: predicate asserting that a vertex map
  `ψ : Fin s → W` is a homomorphism from `F` to `H` landing in the designated parts `V i`.
* `TauCeti.UniformHypergraph.transversalCopyCount`: number of transversal copies of `F` in `H`
  with respect to a vertex partition `V : Fin s → Finset W`.
* `TauCeti.UniformHypergraph.partite_removal_of_disjoint_parts`: partite `r`-uniform hypergraph
  removal lemma (`1 ≤ r`) for an `r`-uniform hypergraph `H` on a finite vertex type `W` with
  pairwise disjoint vertex classes `V : Fin s → Finset W`.
* `TauCeti.UniformHypergraph.partite_removal_single_edge`: explicit single-edge base case with
  threshold `δ = ε`.
* `TauCeti.UniformHypergraph.partite_removal_zero_eps_false`: sharpness of `0 < ε` for disjoint
  parts.

## References

* T. Tao, *A variant of the hypergraph removal lemma*, J. Combin. Theory Ser. A 113 (2006),
  1257–1280.
* Ayush Basu, Christian Reiher, Vojtěch Rödl, Mathias Schacht, *Regularity method for
  hypergraphs with $4$-cycle-free links*, arXiv:2608.24740 (2026) (source licensed under CC BY
  4.0).
-/

public section

open Finset

namespace TauCeti.UniformHypergraph

universe u

/-! ### General partite removal lemma (tuple-family form) -/

/-- **General Partite `r`-Uniform Hypergraph Removal Lemma (tuple-family form)**: for every
`1 ≤ r`, every `r`-uniform pattern `F` on `Fin s` with at least one edge, and every `ε > 0`, there
exists `δ > 0` such that for any finite vertex classes `V : Fin s → Type u` (of arbitrary,
possibly unequal or zero cardinalities) and any family `H` of `e`-indexed tuples, if `H` contains
at most `δ * ∏ i, |V i|` partite copies of `F`, then one can delete subsets `D e ⊆ H e` of size at
most `ε * ∏ i ∈ e, |V i|` for each `e ∈ F.edges` so that `H \ D` contains no partite copies of
`F`. -/
theorem partite_removal_heterogeneous {r s : ℕ} (hr : 1 ≤ r)
    (F : UniformHypergraph r (Fin s)) (hF : F.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (V : Fin s → Type u) [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
        (H : ∀ e : Finset (Fin s), Finset (∀ i : e, V i)),
        (#(Finset.univ.filter fun ψ : ∀ i : Fin s, V i ↦
          ∀ e ∈ F.edges, (fun i : e ↦ ψ i.val) ∈ H e) : ℝ) ≤
          δ * ∏ i : Fin s, (Fintype.card (V i) : ℝ) →
        ∃ D : ∀ e : Finset (Fin s), Finset (∀ i : e, V i),
          (∀ e ∈ F.edges, D e ⊆ H e) ∧
          (∀ e ∈ F.edges, (#(D e) : ℝ) ≤ ε * ∏ i ∈ e, (Fintype.card (V i) : ℝ)) ∧
          ∀ ψ : ∀ i : Fin s, V i, ¬ ∀ e ∈ F.edges, (fun i : e ↦ ψ i.val) ∈ H e \ D e := by
  classical
  obtain ⟨δ, hδ_pos, hrem⟩ :=
    LoebProduct.partite_hypergraph_removal_of_family (m := s) (k := r) hr F.edges F.edge_card hF hε
  refine ⟨δ, hδ_pos, fun V _ _ H hcopy ↦ ?_⟩
  have hprod_nonneg : ∀ e : Finset (Fin s), 0 ≤ ε * ∏ i ∈ e, (Fintype.card (V i) : ℝ) :=
    fun e ↦ mul_nonneg hε.le (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  by_cases hzero : ∃ i : Fin s, Fintype.card (V i) = 0
  · rcases hzero with ⟨i₀, hi₀⟩
    refine ⟨fun _ ↦ ∅, fun _ _ ↦ Finset.empty_subset _,
      fun e _ ↦ by simpa using hprod_nonneg e, fun ψ _ ↦ ?_⟩
    exact (Fintype.card_eq_zero_iff.mp hi₀).false (ψ i₀)
  push Not at hzero
  have hpos : ∀ i : Fin s, 0 < Fintype.card (V i) := fun i ↦ Nat.pos_of_ne_zero (hzero i)
  let Vfin : Fin s → Type := fun i ↦ Fin (Fintype.card (V i))
  let eV : ∀ i : Fin s, V i ≃ Vfin i := fun i ↦ Fintype.equivFin (V i)
  let eAll : (∀ i : Fin s, V i) ≃ (∀ i : Fin s, Vfin i) := Equiv.piCongrRight eV
  let Hset : ∀ e : Finset (Fin s), Set (∀ i : e, Vfin i) := fun e ↦
    {u | (fun i : e ↦ (eV i.val).symm (u i)) ∈ H e}
  have hSimp_set : {x : ∀ i, Vfin i | ∀ e ∈ F.edges, (fun i : e ↦ x i.val) ∈ Hset e} =
      eAll '' (Finset.univ.filter fun ψ : ∀ i : Fin s, V i ↦
        ∀ e ∈ F.edges, (fun i : e ↦ ψ i.val) ∈ H e : Set (∀ i : Fin s, V i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, Finset.mem_filter,
      Finset.mem_univ, true_and, Hset]
    constructor
    · intro hx
      refine ⟨eAll.symm x, fun e he ↦ ?_, eAll.apply_symm_apply x⟩
      simpa [eAll] using hx e he
    · rintro ⟨ψ, hψ, rfl⟩ e he
      simpa [eAll] using hψ e he
  have hSimp : ({x : ∀ i, Vfin i | ∀ e ∈ F.edges, (fun i : e ↦ x i.val) ∈ Hset e}.ncard : ℝ) ≤
      δ * (Fintype.card (∀ i, Vfin i) : ℝ) := by
    rw [hSimp_set, Set.ncard_image_of_injective _ eAll.injective, Set.ncard_coe_finset]
    have hcard_eq : Fintype.card (∀ i, Vfin i) = ∏ i : Fin s, Fintype.card (V i) := by
      rw [Fintype.card_pi]; simp [Vfin]
    rw [hcard_eq, Nat.cast_prod]
    convert hcopy
  obtain ⟨Dset, hDset_card, hDset_free⟩ :=
    @hrem Vfin inferInstance (fun i ↦ ⟨⟨0, hpos i⟩⟩) Hset hSimp
  let D : ∀ e : Finset (Fin s), Finset (∀ i : e, V i) := fun e ↦
    (H e).filter fun u ↦ (fun i : e ↦ eV i.val (u i)) ∈ Dset e
  refine ⟨D, fun e _ ↦ Finset.filter_subset _ _, fun e he ↦ ?_, fun ψ hψ ↦ ?_⟩
  · let eEdge : (∀ i : e, V i) ≃ (∀ i : e, Vfin i) := Equiv.piCongrRight fun i ↦ eV i.val
    have hIm : eEdge '' (D e : Set (∀ i : e, V i)) ⊆ Dset e := by
      rintro _ ⟨u, hu, rfl⟩
      simp only [Finset.mem_coe, D, Finset.mem_filter] at hu
      exact hu.2
    have hcard_le : (#(D e) : ℝ) ≤ ((Dset e).ncard : ℝ) := by
      rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ eEdge.injective]
      exact_mod_cast Set.ncard_le_ncard hIm (Set.toFinite _)
    have hcard_e : (Fintype.card (∀ i : e, Vfin i) : ℝ) =
        ∏ i ∈ e, (Fintype.card (V i) : ℝ) := by
      rw [Fintype.card_pi, Finset.prod_coe_sort e (fun i ↦ Fintype.card (Vfin i)), Nat.cast_prod]
      simp [Vfin]
    rw [← hcard_e]
    exact hcard_le.trans (hDset_card e he)
  · obtain ⟨e, he, hnot⟩ := hDset_free (eAll ψ)
    apply hnot
    have hmem := Finset.mem_sdiff.mp (hψ e he)
    refine ⟨?_, ?_⟩
    · simpa [Hset, eAll] using hmem.1
    · intro hin
      exact hmem.2 (Finset.mem_filter.mpr ⟨hmem.1, hin⟩)

/-! ### Transversal copies and partitioned hypergraph removal -/

section TransversalCopies

variable {r s : ℕ} {W : Type u} [DecidableEq W]

/-- A vertex map `ψ : Fin s → W` is a **transversal copy** of an `r`-uniform hypergraph `F` on
`Fin s` in an `r`-uniform hypergraph `H` on `W` with respect to parts `V : Fin s → Finset W` when
`ψ i ∈ V i` for every `i : Fin s` and `ψ` is a hypergraph homomorphism from `F` to `H`. -/
def IsTransversalCopy (F : UniformHypergraph r (Fin s)) (H : UniformHypergraph r W)
    (V : Fin s → Finset W) (ψ : Fin s → W) : Prop :=
  (∀ i, ψ i ∈ V i) ∧ F.IsHom H ψ

/-- Definitional formula for `IsTransversalCopy`. -/
theorem isTransversalCopy_def (F : UniformHypergraph r (Fin s)) (H : UniformHypergraph r W)
    (V : Fin s → Finset W) (ψ : Fin s → W) :
    IsTransversalCopy F H V ψ = ((∀ i, ψ i ∈ V i) ∧ F.IsHom H ψ) := by
  rfl

/-- Logical characterization of `IsTransversalCopy`. -/
@[simp]
theorem isTransversalCopy_iff {F : UniformHypergraph r (Fin s)} {H : UniformHypergraph r W}
    {V : Fin s → Finset W} {ψ : Fin s → W} :
    IsTransversalCopy F H V ψ ↔ (∀ i, ψ i ∈ V i) ∧ F.IsHom H ψ :=
  Iff.rfl

/-- Decidability of `IsTransversalCopy` on finite index sets. -/
instance instDecidablePredIsTransversalCopy (F : UniformHypergraph r (Fin s))
    (H : UniformHypergraph r W) (V : Fin s → Finset W) :
    DecidablePred (IsTransversalCopy F H V) :=
  fun _ ↦ decidable_of_iff' _ isTransversalCopy_iff

/-- A transversal copy into `H` remains a transversal copy into any hypergraph with more edges. -/
theorem IsTransversalCopy.mono_right {F : UniformHypergraph r (Fin s)}
    {H H' : UniformHypergraph r W} {V : Fin s → Finset W} {ψ : Fin s → W}
    (h : IsTransversalCopy F H V ψ) (hsub : H.edges ⊆ H'.edges) :
    IsTransversalCopy F H' V ψ :=
  ⟨h.1, h.2.mono_right hsub⟩

/-- The number of transversal copies of `F` in `H` with respect to vertex classes
`V : Fin s → Finset W`. -/
def transversalCopyCount [Fintype W] (F : UniformHypergraph r (Fin s))
    (H : UniformHypergraph r W) (V : Fin s → Finset W) : ℕ :=
  #(Finset.univ.filter (IsTransversalCopy F H V))

/-- Definitional formula for `transversalCopyCount`. -/
theorem transversalCopyCount_def [Fintype W] (F : UniformHypergraph r (Fin s))
    (H : UniformHypergraph r W) (V : Fin s → Finset W) :
    transversalCopyCount F H V = #(Finset.univ.filter (IsTransversalCopy F H V)) := by
  rfl

/-- `transversalCopyCount` vanishes iff there is no transversal copy. -/
@[simp]
theorem transversalCopyCount_eq_zero_iff [Fintype W] {F : UniformHypergraph r (Fin s)}
    {H : UniformHypergraph r W} {V : Fin s → Finset W} :
    transversalCopyCount F H V = 0 ↔ ∀ ψ : Fin s → W, ¬ IsTransversalCopy F H V ψ := by
  simp [transversalCopyCount_def, Finset.filter_eq_empty_iff]

/-- Adding edges to `H` can only increase `transversalCopyCount`. -/
theorem transversalCopyCount_mono_right [Fintype W] {F : UniformHypergraph r (Fin s)}
    {H H' : UniformHypergraph r W} {V : Fin s → Finset W} (hsub : H.edges ⊆ H'.edges) :
    transversalCopyCount F H V ≤ transversalCopyCount F H' V := by
  rw [transversalCopyCount_def, transversalCopyCount_def]
  exact Finset.card_le_card fun ψ hψ ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hψ).2.mono_right hsub⟩

end TransversalCopies

/-! ### Helpers for `partite_removal_of_disjoint_parts` -/

section DisjointPartsHelpers

/-- Image of a dependent vertex-class tuple `u : ∀ i : e, {w : W // w ∈ V i.1}` as a `Finset W`. -/
private def tupleImage {s : ℕ} {W : Type u} [DecidableEq W]
    (V : Fin s → Finset W) (e : Finset (Fin s))
    (u : ∀ i : e, {w : W // w ∈ V i.val}) : Finset W :=
  e.attach.image fun i ↦ (u i).val

private lemma mem_tupleImage_iff {s : ℕ} {W : Type u} [DecidableEq W]
    {V : Fin s → Finset W} {e : Finset (Fin s)}
    {u : ∀ i : e, {w : W // w ∈ V i.val}} {w : W} :
    w ∈ tupleImage V e u ↔ ∃ (i : Fin s) (hi : i ∈ e), (u ⟨i, hi⟩).val = w := by
  simp only [tupleImage, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]

private lemma tupleImage_restrict {s : ℕ} {W : Type u} [DecidableEq W]
    {V : Fin s → Finset W} (e : Finset (Fin s)) (ψ : Fin s → W)
    (hψ : ∀ i, ψ i ∈ V i) :
    tupleImage V e (fun i : e ↦ ⟨ψ i.val, hψ i.val⟩) = e.image ψ := by
  ext w
  rw [mem_tupleImage_iff, Finset.mem_image]
  exact ⟨fun ⟨i, hi, hw⟩ ↦ ⟨i, hi, hw⟩, fun ⟨i, hi, hw⟩ ↦ ⟨i, hi, hw⟩⟩

/-- For pairwise disjoint parts `V : Fin s → Finset W` and an edge `e : Finset (Fin s)`, a tuple
`u : ∀ i : e, {w : W // w ∈ V i.1}` is uniquely determined by `tupleImage V e u`. -/
private lemma tupleImage_injective {s : ℕ} {W : Type u} [DecidableEq W]
    {V : Fin s → Finset W} (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (e : Finset (Fin s)) :
    Function.Injective (tupleImage V e) := by
  intro u₁ u₂ heq
  funext ⟨i, hi⟩
  have hmem : (u₁ ⟨i, hi⟩).val ∈ tupleImage V e u₂ := by
    rw [← heq, mem_tupleImage_iff]
    exact ⟨i, hi, rfl⟩
  rcases mem_tupleImage_iff.mp hmem with ⟨j, hj, hval⟩
  have hij : j = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj hne) (u₂ ⟨j, hj⟩).property (hval ▸ (u₁ ⟨i, hi⟩).property)
  subst hij
  exact Subtype.ext hval.symm

/-- Edge-indexed tuple family on subtypes `{w : W // w ∈ V i}` induced by `H.edges`. -/
private def tupEdges {r s : ℕ} {W : Type u} [DecidableEq W]
    (V : Fin s → Finset W) (H : UniformHypergraph r W)
    (e : Finset (Fin s)) : Finset (∀ i : e, {w : W // w ∈ V i.val}) :=
  Finset.univ.filter fun u ↦ tupleImage V e u ∈ H.edges

private lemma mem_tupEdges_iff {r s : ℕ} {W : Type u} [DecidableEq W]
    {V : Fin s → Finset W} {H : UniformHypergraph r W}
    {e : Finset (Fin s)} {u : ∀ i : e, {w : W // w ∈ V i.val}} :
    u ∈ tupEdges V H e ↔ tupleImage V e u ∈ H.edges := by
  simp [tupEdges]

/-- Bijection between partite tuple copies on subtypes `{w : W // w ∈ V i}` and transversal copies
in `H` (polymorphic in the `DecidablePred` instance for `Finset.filter`). -/
private lemma card_tuple_copies_eq_transversalCopyCount {r s : ℕ}
    {W : Type u} [Fintype W] [DecidableEq W]
    (F : UniformHypergraph r (Fin s)) (H : UniformHypergraph r W)
    (V : Fin s → Finset W)
    (dp : DecidablePred fun ψ : ∀ i : Fin s, {w : W // w ∈ V i} ↦
      ∀ e ∈ F.edges, (fun i : e ↦ ψ i.val) ∈ tupEdges V H e) :
    #(@Finset.filter _ _ dp Finset.univ) = transversalCopyCount F H V := by
  rw [transversalCopyCount_def]
  refine Finset.card_bij (fun ψ _ ↦ fun i : Fin s ↦ (ψ i).val) ?_ ?_ ?_
  · intro ψ hψ
    have hψ' := ((@Finset.mem_filter _ _ dp Finset.univ ψ).mp hψ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [isTransversalCopy_iff, isHom_iff]
    refine ⟨fun i ↦ (ψ i).property, fun e he ↦ ?_⟩
    have hmem := mem_tupEdges_iff.mp (hψ' e he)
    rwa [tupleImage_restrict e (fun i ↦ (ψ i).val) (fun i ↦ (ψ i).property)] at hmem
  · intro ψ₁ _ ψ₂ _ heq
    funext i
    exact Subtype.ext (congrFun heq i)
  · intro φ hφ
    have htc := (Finset.mem_filter.mp hφ).2
    rw [isTransversalCopy_iff, isHom_iff] at htc
    rcases htc with ⟨hmemV, hhom⟩
    refine ⟨fun i ↦ ⟨φ i, hmemV i⟩, ?_, rfl⟩
    refine (@Finset.mem_filter _ _ dp Finset.univ _).mpr ⟨Finset.mem_univ _, fun e he ↦ ?_⟩
    rw [mem_tupEdges_iff, tupleImage_restrict e φ hmemV]
    exact hhom e he

/-- Extraction of hyperedge subset `E' ⊆ H.edges` from tuple deletions `D` on subtypes. -/
private def deletedHyperedges {s : ℕ} {W : Type u} [DecidableEq W]
    (F_edges : Finset (Finset (Fin s))) (V : Fin s → Finset W)
    (D : ∀ e : Finset (Fin s), Finset (∀ i : e, {w : W // w ∈ V i.val})) :
    Finset (Finset W) :=
  F_edges.biUnion fun e ↦ (D e).image (tupleImage V e)

private lemma deletedHyperedges_subset {r s : ℕ} {W : Type u} [DecidableEq W]
    {F : UniformHypergraph r (Fin s)} {H : UniformHypergraph r W} {V : Fin s → Finset W}
    {D : ∀ e : Finset (Fin s), Finset (∀ i : e, {w : W // w ∈ V i.val})}
    (hD_sub : ∀ e ∈ F.edges, D e ⊆ tupEdges V H e) :
    deletedHyperedges F.edges V D ⊆ H.edges := by
  intro f hf
  rcases Finset.mem_biUnion.mp hf with ⟨e, he, hf'⟩
  rcases Finset.mem_image.mp hf' with ⟨u, hu, rfl⟩
  exact mem_tupEdges_iff.mp (hD_sub e he hu)

private lemma deletedHyperedges_filter_eq {r s : ℕ} {W : Type u} [DecidableEq W]
    {F : UniformHypergraph r (Fin s)} {V : Fin s → Finset W}
    (hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j))
    (D : ∀ e : Finset (Fin s), Finset (∀ i : e, {w : W // w ∈ V i.val}))
    {e : Finset (Fin s)} (he : e ∈ F.edges) :
    (deletedHyperedges F.edges V D).filter (fun f ↦ f ⊆ e.biUnion V) =
      (D e).image (tupleImage V e) := by
  ext f
  simp only [Finset.mem_filter, deletedHyperedges, Finset.mem_biUnion]
  constructor
  · rintro ⟨⟨e', he', hf'⟩, hfsub⟩
    rcases Finset.mem_image.mp hf' with ⟨u, hu, rfl⟩
    have he'_sub : e' ⊆ e := by
      intro i hi
      have hmem_img : (u ⟨i, hi⟩).val ∈ tupleImage V e' u :=
        mem_tupleImage_iff.mpr ⟨i, hi, rfl⟩
      rcases Finset.mem_biUnion.mp (hfsub hmem_img) with ⟨j, hj, hwj⟩
      have hij : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) (u ⟨i, hi⟩).property hwj
      rwa [hij]
    have he'_eq : e' = e :=
      Finset.eq_of_subset_of_card_le he'_sub (by rw [F.edge_card e' he', F.edge_card e he])
    subst he'_eq
    exact Finset.mem_image_of_mem _ hu
  · intro hf
    refine ⟨⟨e, he, hf⟩, ?_⟩
    rcases Finset.mem_image.mp hf with ⟨u, _, rfl⟩
    intro w hw
    rcases mem_tupleImage_iff.mp hw with ⟨i, hi, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, (u ⟨i, hi⟩).property⟩

end DisjointPartsHelpers

/-- **Partite `r`-Uniform Hypergraph Removal Lemma (disjoint-parts form)**: for every `1 ≤ r`,
every `r`-uniform pattern `F` on `Fin s` with at least one edge, and every `ε > 0`, there exists
`δ > 0` such that for any finite vertex type `W`, any pairwise disjoint vertex classes
`V : Fin s → Finset W`, and any `r`-uniform hypergraph `H` on `W` containing at most
`δ * ∏ i, #(V i)` transversal copies of `F`, there exists a set of edges `E' ⊆ H.edges` such that
removing `E'` destroys all transversal copies of `F` while every `e ∈ F.edges` satisfies
`#(E'.filter fun f ↦ f ⊆ e.biUnion V) ≤ ε * ∏ i ∈ e, #(V i)`. -/
theorem partite_removal_of_disjoint_parts {r s : ℕ} (hr : 1 ≤ r)
    (F : UniformHypergraph r (Fin s)) (hF : F.edges.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W]
        (V : Fin s → Finset W),
        (Pairwise fun i j ↦ Disjoint (V i) (V j)) →
        ∀ (H : UniformHypergraph r W),
          (transversalCopyCount F H V : ℝ) ≤ δ * ∏ i : Fin s, (#(V i) : ℝ) →
          ∃ E' : Finset (Finset W),
            E' ⊆ H.edges ∧
            (∀ ψ : Fin s → W,
              ¬ IsTransversalCopy F
                ⟨H.edges \ E', fun e he ↦ H.edge_card e (Finset.mem_sdiff.mp he).1⟩ V ψ) ∧
            ∀ e ∈ F.edges,
              (#(E'.filter fun f ↦ f ⊆ e.biUnion V) : ℝ) ≤ ε * ∏ i ∈ e, (#(V i) : ℝ) := by
  obtain ⟨δ, hδ, hhet⟩ := partite_removal_heterogeneous.{u} hr F hF hε
  refine ⟨δ, hδ, fun W _ _ V hdisj H hcount ↦ ?_⟩
  have hprod_V : (∏ i : Fin s, (Fintype.card {w : W // w ∈ V i} : ℝ)) =
      ∏ i : Fin s, (#(V i) : ℝ) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_coe (V i)]
  have hcopy_le :
      ∀ (dp : DecidablePred fun ψ : ∀ i : Fin s, {w : W // w ∈ V i} ↦
        ∀ e ∈ F.edges, (fun i : e ↦ ψ i.val) ∈ tupEdges V H e),
      (#(@Finset.filter _ _ dp Finset.univ) : ℝ) ≤
        δ * ∏ i : Fin s, (Fintype.card {w : W // w ∈ V i} : ℝ) := fun dp ↦ by
    rw [card_tuple_copies_eq_transversalCopyCount F H V dp, hprod_V]
    exact hcount
  obtain ⟨D, hD_sub, hD_card, hD_free⟩ :=
    hhet (fun i ↦ {w : W // w ∈ V i}) (tupEdges V H) (hcopy_le _)
  refine ⟨deletedHyperedges F.edges V D, deletedHyperedges_subset hD_sub, ?_, ?_⟩
  · intro ψ htc
    rw [isTransversalCopy_iff, isHom_iff] at htc
    rcases htc with ⟨hmemV, hhom⟩
    apply hD_free (fun i ↦ ⟨ψ i, hmemV i⟩)
    intro e he
    have hedge := Finset.mem_sdiff.mp (hhom e he)
    have himg_eq := tupleImage_restrict e ψ hmemV
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · rw [mem_tupEdges_iff, himg_eq]
      exact hedge.1
    · intro huD
      apply hedge.2
      refine Finset.mem_biUnion.mpr ⟨e, he, ?_⟩
      rw [← himg_eq]
      exact Finset.mem_image_of_mem _ huD
  · intro e he
    rw [deletedHyperedges_filter_eq hdisj D he,
      Finset.card_image_of_injective _ (tupleImage_injective hdisj e)]
    have hprod_e : (∏ i ∈ e, (Fintype.card {w : W // w ∈ V i} : ℝ)) = ∏ i ∈ e, (#(V i) : ℝ) :=
      Finset.prod_congr rfl fun i _ ↦ by rw [Fintype.card_coe (V i)]
    rw [← hprod_e]
    exact hD_card e he

/-! ### Explicit base case and hypothesis-sharpness sanity checks -/

/-- **Explicit Single-Edge Partite Removal**: when `F` is the complete `r`-uniform single hyperedge
on `Fin r`, the partite removal conclusion holds with explicit threshold `δ = ε` and no extra loss.
-/
theorem partite_removal_single_edge {r : ℕ} {ε : ℝ}
    {W : Type u} [Fintype W] [DecidableEq W]
    (V : Fin r → Finset W)
    (H : UniformHypergraph r W)
    (hcount : (transversalCopyCount (complete r (Fin r)) H V : ℝ) ≤
      ε * ∏ i : Fin r, (#(V i) : ℝ)) :
    ∃ E' : Finset (Finset W),
      E' ⊆ H.edges ∧
      (∀ ψ : Fin r → W,
        ¬ IsTransversalCopy (complete r (Fin r))
          ⟨H.edges \ E', fun e he ↦ H.edge_card e (Finset.mem_sdiff.mp he).1⟩ V ψ) ∧
      ∀ e ∈ (complete r (Fin r)).edges,
        (#(E'.filter fun f ↦ f ⊆ e.biUnion V) : ℝ) ≤ ε * ∏ i ∈ e, (#(V i) : ℝ) := by
  let tcSet := Finset.univ.filter (IsTransversalCopy (complete r (Fin r)) H V)
  let E' : Finset (Finset W) := tcSet.image (fun ψ ↦ (Finset.univ : Finset (Fin r)).image ψ)
  have huniv_edge : (Finset.univ : Finset (Fin r)) ∈ (complete r (Fin r)).edges := by
    simp
  have hE'_sub : E' ⊆ H.edges := by
    intro f hf
    rcases Finset.mem_image.mp hf with ⟨ψ, hψ, rfl⟩
    have htc := (Finset.mem_filter.mp hψ).2
    rw [isTransversalCopy_iff] at htc
    exact htc.2.image_mem huniv_edge
  refine ⟨E', hE'_sub, ?_, ?_⟩
  · intro ψ htc
    rw [isTransversalCopy_iff] at htc
    rcases htc with ⟨hmemV, hhom⟩
    have hedge := hhom.image_mem huniv_edge
    rw [Finset.mem_sdiff] at hedge
    apply hedge.2
    refine Finset.mem_image.mpr ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
    rw [isTransversalCopy_iff, isHom_iff]
    refine ⟨hmemV, fun e he ↦ ?_⟩
    have he_eq : e = Finset.univ :=
      Finset.eq_univ_of_card e (by simpa using mem_edges_complete.mp he)
    subst he_eq
    exact hedge.1
  · intro e he
    have he_eq : e = Finset.univ :=
      Finset.eq_univ_of_card e (by simpa using mem_edges_complete.mp he)
    subst he_eq
    have htc_card : #tcSet = transversalCopyCount (complete r (Fin r)) H V := by
      rw [transversalCopyCount_def]
    have hcard_le : #(E'.filter fun f ↦ f ⊆ Finset.univ.biUnion V) ≤
        transversalCopyCount (complete r (Fin r)) H V := by
      calc #(E'.filter fun f ↦ f ⊆ Finset.univ.biUnion V)
          ≤ #E' := Finset.card_filter_le _ _
        _ ≤ #tcSet := Finset.card_image_le
        _ = transversalCopyCount (complete r (Fin r)) H V := htc_card
    exact (by exact_mod_cast hcard_le :
      (#(E'.filter fun f ↦ f ⊆ Finset.univ.biUnion V) : ℝ) ≤
        (transversalCopyCount (complete r (Fin r)) H V : ℝ)).trans hcount

/-- **Necessity of `0 < ε` in Partite Removal**: at `ε = 0`, no positive `δ > 0` suffices for
`partite_removal_of_disjoint_parts` whenever `1 ≤ r` and `F` has at least one edge. -/
theorem partite_removal_zero_eps_false {r s : ℕ} (hr : 1 ≤ r)
    (F : UniformHypergraph r (Fin s)) (hF : F.edges.Nonempty) :
    ¬ ∃ δ : ℝ, 0 < δ ∧
      ∀ (W : Type u) [Fintype W] [DecidableEq W]
        (V : Fin s → Finset W),
        (Pairwise fun i j ↦ Disjoint (V i) (V j)) →
        ∀ (H : UniformHypergraph r W),
          (transversalCopyCount F H V : ℝ) ≤ δ * ∏ i : Fin s, (#(V i) : ℝ) →
          ∃ E' : Finset (Finset W),
            E' ⊆ H.edges ∧
            (∀ ψ : Fin s → W,
              ¬ IsTransversalCopy F
                ⟨H.edges \ E', fun e he ↦ H.edge_card e (Finset.mem_sdiff.mp he).1⟩ V ψ) ∧
            ∀ e ∈ F.edges,
              (#(E'.filter fun f ↦ f ⊆ e.biUnion V) : ℝ) ≤ 0 * ∏ i ∈ e, (#(V i) : ℝ) := by
  rintro ⟨δ, hδ, hrem⟩
  obtain ⟨e₀, he₀⟩ := hF
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (1 / δ))
  have hM_pos : 0 < M := by
    have hM1 : (1 : ℝ) < (M : ℝ) := (le_max_left 1 (1 / δ)).trans_lt hM
    exact_mod_cast zero_lt_one.trans hM1
  have hM_gt : 1 / δ < (M : ℝ) := (le_max_right 1 (1 / δ)).trans_lt hM
  let W := ULift.{u} (Fin s × Fin M)
  let V : Fin s → Finset W := fun i ↦ Finset.univ.filter fun w ↦ w.down.1 = i
  have hdisj : Pairwise fun i j ↦ Disjoint (V i) (V j) := by
    intro i j hne
    rw [Finset.disjoint_left]
    intro w hwi hwj
    exact hne (((Finset.mem_filter.mp hwi).2).symm.trans (Finset.mem_filter.mp hwj).2)
  have hcard_V : ∀ i : Fin s, #(V i) = M := by
    intro i
    rw [← Fintype.card_fin M, ← Finset.card_univ]
    refine Finset.card_bij (fun (w : W) _ ↦ w.down.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro w₁ hw₁ w₂ hw₂ heq
      exact ULift.ext (Prod.ext
        (((Finset.mem_filter.mp hw₁).2).trans ((Finset.mem_filter.mp hw₂).2).symm) heq)
    · intro m _
      exact ⟨ULift.up (i, m), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
  let m₀ : Fin M := ⟨0, hM_pos⟩
  let ψ₀ : Fin s → W := fun i ↦ ULift.up (i, m₀)
  have hψ₀_inj : Function.Injective ψ₀ := fun _ _ h ↦ congrArg (fun w ↦ w.down.1) h
  let H : UniformHypergraph r W :=
    ⟨F.edges.image (fun e ↦ e.image ψ₀), by
      intro f hf
      rcases Finset.mem_image.mp hf with ⟨e, he, rfl⟩
      rw [Finset.card_image_of_injective e hψ₀_inj, F.edge_card e he]⟩
  -- Every transversal copy `ψ` must equal `ψ₀` on `e₀`, so `ψ` is determined by `ψ|_{e₀ᶜ}`'s
  -- `Fin M` coordinate, giving at most `M ^ (s - r)` transversal copies.
  let ec : Finset (Fin s) := e₀ᶜ
  have hcount_nat : transversalCopyCount F H V ≤ M ^ #ec := by
    rw [transversalCopyCount_def]
    have hcard_ec : #(Finset.univ : Finset (ec → Fin M)) = M ^ #ec := by
      rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
    rw [← hcard_ec]
    refine Finset.card_le_card_of_injOn (fun ψ ↦ fun i : ec ↦ (ψ i.val).down.2)
      (fun _ _ ↦ Finset.mem_univ _) ?_
    intro ψ₁ hψ₁ ψ₂ hψ₂ heq
    have htc₁ := isTransversalCopy_iff.mp (Finset.mem_filter.mp hψ₁).2
    have htc₂ := isTransversalCopy_iff.mp (Finset.mem_filter.mp hψ₂).2
    have hfst₁ : ∀ i, (ψ₁ i).down.1 = i := fun i ↦ (Finset.mem_filter.mp (htc₁.1 i)).2
    have hfst₂ : ∀ i, (ψ₂ i).down.1 = i := fun i ↦ (Finset.mem_filter.mp (htc₂.1 i)).2
    have hm₀_of_mem : ∀ (ψ : Fin s → W), IsTransversalCopy F H V ψ →
        ∀ i ∈ e₀, (ψ i).down.2 = m₀ := by
      intro ψ htc i hi
      have hedge := htc.2.image_mem he₀
      rcases Finset.mem_image.mp hedge with ⟨e', _, he'_eq⟩
      have hw : ψ i ∈ e'.image ψ₀ := he'_eq ▸ Finset.mem_image_of_mem ψ hi
      rcases Finset.mem_image.mp hw with ⟨j, _, hj⟩
      exact (congrArg (fun w ↦ w.down.2) hj).symm
    funext i
    apply ULift.ext
    apply Prod.ext ((hfst₁ i).trans (hfst₂ i).symm)
    by_cases hi : i ∈ e₀
    · exact (hm₀_of_mem ψ₁ htc₁ i hi).trans (hm₀_of_mem ψ₂ htc₂ i hi).symm
    · exact congrFun heq ⟨i, Finset.mem_compl.mpr hi⟩
  have hcount_le : (transversalCopyCount F H V : ℝ) ≤ δ * ∏ i : Fin s, (#(V i) : ℝ) := by
    have hprod_eq : (∏ i : Fin s, (#(V i) : ℝ)) = (M : ℝ) ^ s := by
      simp [hcard_V]
    rw [hprod_eq]
    have hec_card : #ec + r = s := by
      have h1 := Finset.card_compl_add_card e₀
      simpa [ec, F.edge_card e₀ he₀] using h1
    have h1_lt : 1 < δ * (M : ℝ) := (div_lt_iff₀' hδ).mp hM_gt
    have hMr_ge : (M : ℝ) ≤ (M : ℝ) ^ r := by
      have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM_pos
      simpa using pow_le_pow_right₀ hM1 hr
    have h1_le : (1 : ℝ) ≤ δ * (M : ℝ) ^ r := by
      linarith [h1_lt, mul_le_mul_of_nonneg_left hMr_ge hδ.le]
    calc (transversalCopyCount F H V : ℝ)
        ≤ (M : ℝ) ^ #ec := by exact_mod_cast hcount_nat
      _ = 1 * (M : ℝ) ^ #ec := (one_mul _).symm
      _ ≤ (δ * (M : ℝ) ^ r) * (M : ℝ) ^ #ec :=
          mul_le_mul_of_nonneg_right h1_le (by positivity)
      _ = δ * ((M : ℝ) ^ (#ec + r)) := by rw [pow_add]; ring
      _ = δ * (M : ℝ) ^ s := by rw [hec_card]
  obtain ⟨E', _, hE'_free, hE'_zero⟩ := hrem W V hdisj H hcount_le
  apply hE'_free ψ₀
  rw [isTransversalCopy_iff, isHom_iff]
  refine ⟨fun i ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, fun e he ↦ ?_⟩
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ he, fun hmemE' ↦ ?_⟩
  have hsub : e.image ψ₀ ⊆ e.biUnion V := by
    intro w hw
    rcases Finset.mem_image.mp hw with ⟨i, hi, rfl⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hfilt : e.image ψ₀ ∈ E'.filter (fun f ↦ f ⊆ e.biUnion V) :=
    Finset.mem_filter.mpr ⟨hmemE', hsub⟩
  have hpos_card : 1 ≤ #(E'.filter (fun f ↦ f ⊆ e.biUnion V)) :=
    Finset.card_pos.mpr ⟨e.image ψ₀, hfilt⟩
  have hzero_card := hE'_zero e he
  rw [zero_mul] at hzero_card
  linarith [show (1 : ℝ) ≤ (#(E'.filter (fun f ↦ f ⊆ e.biUnion V)) : ℝ) by
    exact_mod_cast hpos_card]

end TauCeti.UniformHypergraph

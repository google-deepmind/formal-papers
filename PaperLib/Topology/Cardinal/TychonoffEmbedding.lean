/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Topology.Metrizable.CardinalInvariants
public import Mathlib.Topology.UnitInterval

import PaperLib.Topology.Cardinal.ProductWeightCellularity
import PaperLib.Topology.Compactness.CountableNetwork

/-!
# Sharp Cellularity Formulas, Product Weight Bounds, and Tychonoff Cube Embeddings

This module establishes foundational cardinal-invariant and embedding theorems in general topology
following Engelking and Juhász:

1. **Sharp cellularity `sSup` formula**: $\hat{c}(X) = \sup\{\mathrm{succ}(\#\mathcal{C}) \mid
   \mathcal{C} \text{ cellular}\}$ (`TopologicalSpace.cellularityHat_eq_sSup_succ`),
   $\hat{c}(X) \le \mathrm{succ}(c(X))$ (`TopologicalSpace.cellularityHat_le_succ_cellularity`),
   and attainment characterizations
   (`TopologicalSpace.cellularityHat_eq_succ_of_exists_isCellularFamily`,
   `TopologicalSpace.cellularityHat_eq_succ_iff_exists_isCellularFamily`).
2. **Infinite cellular families in infinite Hausdorff spaces**: every infinite $T_2$ space admits
   a countably infinite cellular family
   (`TopologicalSpace.exists_isCellularFamily_infinite_of_t2Space`),
   giving $\aleph_0 \le c(X)$ and $\aleph_0 < \hat{c}(X)$.
3. **Product weight bound for second-countable factors**:
   $w(\prod_{a \in A} L_a) \le \#A \cdot \aleph_0$ when $A$ is nonempty and $w(L_a) \le \aleph_0$
   (`TopologicalSpace.topologicalWeight_pi_le_lift_mul_aleph0` and
   `TopologicalSpace.topologicalWeight_pi_le_mul_aleph0`).
4. **Tychonoff cube embedding**: every compact Hausdorff space $K$ embeds homeomorphically into a
   Tychonoff cube $[0, 1]^I$ with $\#I \le \max(\aleph_0, w(K))$
   (`TopologicalSpace.exists_infinite_isEmbedding_pi_unitInterval_of_compact_t2` and
   `TopologicalSpace.exists_isEmbedding_pi_unitInterval_of_compact_t2`).
5. **Positive and sharpness witnesses**: exact values on `Fin 3` and $\mathbb{R}$, together with
   the infinite indiscrete space `WithTopology ℕ ⊤` showing that Hausdorffness is sharp for the
   existence of countably infinite cellular families.

All results in this module are proved unconditionally under standard Lean axioms.

## Main results

- `TopologicalSpace.succ_card_le_cellularityHat_of_isCellularFamily`,
  `TopologicalSpace.cellularityHat_eq_sSup_succ`,
  `TopologicalSpace.cellularityHat_le_succ_cellularity`,
  `TopologicalSpace.cellularityHat_eq_succ_of_exists_isCellularFamily`,
  `TopologicalSpace.cellularityHat_eq_succ_iff_exists_isCellularFamily`: sharp cellularity supremum
  and attainment formulas.
- `TopologicalSpace.exists_isCellularFamily_infinite_of_t2Space`,
  `TopologicalSpace.aleph0_le_cellularity_of_t2Space`,
  `TopologicalSpace.aleph0_lt_cellularityHat_of_t2Space`,
  `TopologicalSpace.succ_aleph0_le_cellularityHat_of_t2Space`: countably infinite cellular families
  in infinite Hausdorff spaces.
- `TopologicalSpace.topologicalWeight_pi_le_lift_mul_aleph0`,
  `TopologicalSpace.topologicalWeight_pi_le_mul_aleph0`: product weight bound.
- `TopologicalSpace.exists_infinite_isEmbedding_pi_unitInterval_of_compact_t2`,
  `TopologicalSpace.exists_isEmbedding_pi_unitInterval_of_compact_t2`: Tychonoff cube embedding.
- `TopologicalSpace.cellularity_fin_three`, `TopologicalSpace.cellularityHat_fin_three`,
  `TopologicalSpace.cellularity_real`, `TopologicalSpace.cellularityHat_real`,
  `TopologicalSpace.not_t2Space_indiscreteNat`, `TopologicalSpace.cellularity_indiscreteNat`,
  `TopologicalSpace.cellularityHat_indiscreteNat`,
  `TopologicalSpace.not_exists_isCellularFamily_aleph0_indiscreteNat`: textbook witnesses.

## References

- R. Engelking, *General Topology*, 2nd ed., Sigma Series in Pure Mathematics 6, Heldermann
  Verlag, Berlin, 1989, ISBN `3-88538-006-4`.
- I. Juhász, *Cardinal Functions in Topology — Ten Years Later*, Mathematical Centre Tracts 123,
  Mathematisch Centrum, Amsterdam, 1980.
- R. Hodel, *Cardinal Functions I*, in *Handbook of Set-Theoretic Topology* (K. Kunen and
  J. E. Vaughan, eds.), North-Holland, Amsterdam, 1984, pp. 1–61,
  doi:10.1016/b978-0-444-86580-9.50004-5.
- J. R. Munkres, *Topology*, 2nd ed., Prentice Hall, Upper Saddle River, NJ, 2000,
  ISBN `0-13-181629-2`.
* Oleksandr Maslyuchenko, Vadym Myronyk, Roman Ivasiuk, *Compact subspaces of the space of
  separately continuous functions with the cross-uniform topology*, arXiv:2406.05705 (2024)
  (source licensed under CC BY 4.0).

## Tags

general topology, cardinal invariants, cellularity, sharp cellularity, topological weight,
Tychonoff cube embedding
-/

public section

open Cardinal Filter Set Topology

universe u v

namespace TopologicalSpace

/-! ### 1. Sharp cellularity `sSup` formula -/

private lemma bddAbove_succ_cellularity_set (X : Type u) [TopologicalSpace X] :
    BddAbove {Order.succ #C | (C : Set (Set X)) (_ : IsCellularFamily C)} := by
  refine ⟨Order.succ #(Set X), ?_⟩
  rintro _ ⟨C, -, rfl⟩
  exact Order.succ_le_succ (mk_set_le C)

private lemma nonempty_succ_cellularity_set (X : Type u) [TopologicalSpace X] :
    {Order.succ #C | (C : Set (Set X)) (_ : IsCellularFamily C)}.Nonempty :=
  ⟨Order.succ #(∅ : Set (Set X)), ∅, isCellularFamily_empty, rfl⟩

/-- If $\mathcal{C}$ is a cellular family in a topological space $X$, then
$\mathrm{succ}(\#\mathcal{C}) \le \hat{c}(X)$. -/
lemma succ_card_le_cellularityHat_of_isCellularFamily {X : Type u} [TopologicalSpace X]
    {C : Set (Set X)} (hC : IsCellularFamily C) : Order.succ #C ≤ cellularityHat X :=
  Order.succ_le_of_lt (card_lt_cellularityHat_of_isCellularFamily hC)

/-- For any topological space $X$, the sharp cellularity $\hat{c}(X)$ equals the supremum of
$\mathrm{succ}(\#\mathcal{C})$ over all cellular families $\mathcal{C}$ in $X$. -/
theorem cellularityHat_eq_sSup_succ (X : Type u) [TopologicalSpace X] :
    cellularityHat X = sSup {Order.succ #C | (C : Set (Set X)) (_ : IsCellularFamily C)} := by
  refine le_antisymm ?_ (csSup_le (nonempty_succ_cellularity_set X) fun _ ⟨_, hC, hEq⟩ ↦
    hEq ▸ succ_card_le_cellularityHat_of_isCellularFamily hC)
  rw [cellularityHat_def]
  refine csInf_le (bddBelow_cellularityHat_set X) fun ⟨C, hC, hcard⟩ ↦ ?_
  have hle : Order.succ #C ≤
      sSup {Order.succ #D | (D : Set (Set X)) (_ : IsCellularFamily D)} :=
    le_csSup (bddAbove_succ_cellularity_set X) ⟨C, hC, rfl⟩
  exact (Order.lt_succ #C).not_ge (hcard ▸ hle)

/-- For any topological space $X$, $\hat{c}(X) \le \mathrm{succ}(c(X))$. -/
theorem cellularityHat_le_succ_cellularity (X : Type u) [TopologicalSpace X] :
    cellularityHat X ≤ Order.succ (cellularity X) := by
  rw [cellularityHat_eq_sSup_succ]
  refine csSup_le (nonempty_succ_cellularity_set X) fun _ ⟨C, hC, hEq⟩ ↦ ?_
  exact hEq ▸ Order.succ_le_succ (card_le_cellularity_of_isCellularFamily hC)

/-- If a topological space $X$ admits a cellular family realizing its cellularity $c(X)$, then
$\hat{c}(X) = \mathrm{succ}(c(X))$. -/
theorem cellularityHat_eq_succ_of_exists_isCellularFamily {X : Type u} [TopologicalSpace X]
    (h : ∃ C : Set (Set X), IsCellularFamily C ∧ #C = cellularity X) :
    cellularityHat X = Order.succ (cellularity X) := by
  rcases h with ⟨C, hC, hcard⟩
  exact le_antisymm (cellularityHat_le_succ_cellularity X)
    (hcard ▸ succ_card_le_cellularityHat_of_isCellularFamily hC)

/-- For any topological space $X$, $\hat{c}(X) = \mathrm{succ}(c(X))$ if and only if $X$ admits a
cellular family of cardinality $c(X)$. -/
theorem cellularityHat_eq_succ_iff_exists_isCellularFamily (X : Type u) [TopologicalSpace X] :
    cellularityHat X = Order.succ (cellularity X) ↔
      ∃ C : Set (Set X), IsCellularFamily C ∧ #C = cellularity X :=
  ⟨fun h ↦ exists_isCellularFamily_card_eq_of_lt_cellularityHat
      (h ▸ Order.lt_succ (cellularity X)),
    cellularityHat_eq_succ_of_exists_isCellularFamily⟩

/-! ### 2. Infinite cellular families in infinite Hausdorff spaces -/

private lemma exists_disjoint_open_nonempty_infinite_subset {X : Type u} [TopologicalSpace X]
    [T2Space X] {V : Set X} (hVopen : IsOpen V) (hVinf : V.Infinite) :
    ∃ U V' : Set X, U ⊆ V ∧ V' ⊆ V ∧ IsOpen U ∧ U.Nonempty ∧ IsOpen V' ∧ V'.Infinite ∧
      Disjoint U V' := by
  obtain ⟨x, hxV⟩ := hVinf.nonempty
  obtain ⟨y, hyV, hyx⟩ := (hVinf.sdiff (finite_singleton x)).nonempty
  have hxy : x ≠ y := fun h ↦ hyx (h ▸ mem_singleton x)
  obtain ⟨A₀, B₀, hA₀, hB₀, hxA₀, hyB₀, hAB₀⟩ := t2_separation hxy
  have hAopen : IsOpen (A₀ ∩ V) := hA₀.inter hVopen
  have hBopen : IsOpen (B₀ ∩ V) := hB₀.inter hVopen
  have hdisj : Disjoint (A₀ ∩ V) (B₀ ∩ V) := hAB₀.mono inter_subset_left inter_subset_left
  by_cases hAfin : (A₀ ∩ V).Finite
  · refine ⟨A₀ ∩ V, V \ (A₀ ∩ V), inter_subset_right, sdiff_subset, hAopen,
      ⟨x, hxA₀, hxV⟩, hVopen.sdiff hAfin.isClosed, hVinf.sdiff hAfin, disjoint_sdiff_self_right⟩
  · exact ⟨B₀ ∩ V, A₀ ∩ V, inter_subset_right, inter_subset_right, hBopen,
      ⟨y, hyB₀, hyV⟩, hAopen, hAfin, hdisj.symm⟩

private noncomputable def splitInfOpen {X : Type u} [TopologicalSpace X] [T2Space X]
    (V : {S : Set X // IsOpen S ∧ S.Infinite}) :
    {U : Set X // IsOpen U ∧ U.Nonempty} × {S : Set X // IsOpen S ∧ S.Infinite} :=
  let h := exists_disjoint_open_nonempty_infinite_subset V.property.1 V.property.2
  (⟨h.choose, h.choose_spec.choose_spec.2.2.1, h.choose_spec.choose_spec.2.2.2.1⟩,
    ⟨h.choose_spec.choose, h.choose_spec.choose_spec.2.2.2.2.1,
      h.choose_spec.choose_spec.2.2.2.2.2.1⟩)

private lemma splitInfOpen_spec {X : Type u} [TopologicalSpace X] [T2Space X]
    (V : {S : Set X // IsOpen S ∧ S.Infinite}) :
    (splitInfOpen V).1.val ⊆ V.val ∧ (splitInfOpen V).2.val ⊆ V.val ∧
      Disjoint (splitInfOpen V).1.val (splitInfOpen V).2.val :=
  let h := exists_disjoint_open_nonempty_infinite_subset V.property.1 V.property.2
  ⟨h.choose_spec.choose_spec.1, h.choose_spec.choose_spec.2.1,
    h.choose_spec.choose_spec.2.2.2.2.2.2⟩

private noncomputable def tailInfOpen {X : Type u} [TopologicalSpace X] [T2Space X] [Infinite X] :
    ℕ → {S : Set X // IsOpen S ∧ S.Infinite}
  | 0 => ⟨Set.univ, isOpen_univ, Set.infinite_univ⟩
  | n + 1 => (splitInfOpen (tailInfOpen n)).2

private lemma tailInfOpen_subset_add {X : Type u} [TopologicalSpace X] [T2Space X] [Infinite X]
    (n k : ℕ) : (tailInfOpen (X := X) (n + k)).val ⊆ (tailInfOpen (X := X) n).val := by
  induction k with
  | zero => exact Subset.rfl
  | succ k ih => exact (splitInfOpen_spec (tailInfOpen (n + k))).2.1.trans ih

/-- Every infinite Hausdorff space $X$ admits a cellular family of cardinality $\aleph_0$. -/
theorem exists_isCellularFamily_infinite_of_t2Space (X : Type u) [TopologicalSpace X] [T2Space X]
    [Infinite X] : ∃ C : Set (Set X), IsCellularFamily C ∧ #C = Cardinal.aleph0 := by
  let U : ℕ → Set X := fun n ↦ (splitInfOpen (tailInfOpen (X := X) n)).1.val
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    (splitInfOpen (tailInfOpen (X := X) n)).1.property.1
  have hU_ne : ∀ n : ℕ, (U n).Nonempty := fun n ↦
    (splitInfOpen (tailInfOpen (X := X) n)).1.property.2
  have hU_disj_lt : ∀ {i j : ℕ}, i < j → Disjoint (U i) (U j) := by
    intro i j hij
    have hsub1 : U j ⊆ (tailInfOpen (X := X) j).val :=
      (splitInfOpen_spec (tailInfOpen (X := X) j)).1
    have hsub2 : (tailInfOpen (X := X) j).val ⊆ (tailInfOpen (X := X) (i + 1)).val := by
      have hj : j = (i + 1) + (j - (i + 1)) := by omega
      rw [hj]
      exact tailInfOpen_subset_add (i + 1) (j - (i + 1))
    exact ((splitInfOpen_spec (tailInfOpen (X := X) i)).2.2).mono_right (hsub1.trans hsub2)
  have hU_inj : Function.Injective U := fun i j heq ↦ by_contra fun hne ↦ by
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hd := hU_disj_lt hij; rw [heq, disjoint_self] at hd; exact (hU_ne j).ne_empty hd
    · have hd := hU_disj_lt hji; rw [heq, disjoint_self] at hd; exact (hU_ne j).ne_empty hd
  refine ⟨Set.range U, isCellularFamily_iff.mpr ⟨?_, ?_⟩, ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact ⟨hU_open n, hU_ne n⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    rcases lt_or_gt_of_ne (fun h : i = j ↦ hne (congrArg U h)) with hlt | hgt
    · exact hU_disj_lt hlt
    · exact (hU_disj_lt hgt).symm
  · simpa [Cardinal.lift_aleph0] using Cardinal.mk_range_eq_of_injective hU_inj

/-- Every infinite Hausdorff space $X$ satisfies $\aleph_0 \le c(X)$. -/
theorem aleph0_le_cellularity_of_t2Space (X : Type u) [TopologicalSpace X] [T2Space X]
    [Infinite X] : Cardinal.aleph0 ≤ cellularity X :=
  let ⟨_, hC, hCcard⟩ := exists_isCellularFamily_infinite_of_t2Space X
  hCcard ▸ card_le_cellularity_of_isCellularFamily hC

/-- Every infinite Hausdorff space $X$ satisfies $\aleph_0 < \hat{c}(X)$. -/
theorem aleph0_lt_cellularityHat_of_t2Space (X : Type u) [TopologicalSpace X] [T2Space X]
    [Infinite X] : Cardinal.aleph0 < cellularityHat X :=
  let ⟨_, hC, hCcard⟩ := exists_isCellularFamily_infinite_of_t2Space X
  hCcard ▸ card_lt_cellularityHat_of_isCellularFamily hC

/-- Every infinite Hausdorff space $X$ satisfies $\mathrm{succ}(\aleph_0) \le \hat{c}(X)$. -/
theorem succ_aleph0_le_cellularityHat_of_t2Space (X : Type u) [TopologicalSpace X] [T2Space X]
    [Infinite X] : Order.succ Cardinal.aleph0 ≤ cellularityHat X :=
  Order.succ_le_of_lt (aleph0_lt_cellularityHat_of_t2Space X)

/-! ### 3. Product weight bound for second-countable factors -/

private def productListCylinder {A : Type u} {L : A → Type v}
    (B : ∀ a : A, Set (Set (L a))) (l : List (Σ a : A, ↥(B a))) : Set (∀ a : A, L a) :=
  {f : ∀ a : A, L a | ∀ p ∈ l, f p.1 ∈ p.2.val}

private lemma isOpen_productListCylinder {A : Type u} {L : A → Type v}
    [∀ a : A, TopologicalSpace (L a)] {B : ∀ a : A, Set (Set (L a))}
    (hB : ∀ a : A, IsTopologicalBasis (B a)) :
    ∀ l : List (Σ a : A, ↥(B a)), IsOpen (productListCylinder B l)
  | [] => by simp [productListCylinder]
  | p :: l => by
    have heq : productListCylinder B (p :: l) =
        ((fun f : ∀ a : A, L a ↦ f p.1) ⁻¹' p.2.val) ∩ productListCylinder B l := by
      ext f
      simp [productListCylinder, List.mem_cons, forall_eq_or_imp]
    rw [heq]
    exact (((hB p.1).isOpen p.2.property).preimage (continuous_apply p.1)).inter
      (isOpen_productListCylinder hB l)

private lemma isTopologicalBasis_range_productListCylinder {A : Type u} {L : A → Type v}
    [∀ a : A, TopologicalSpace (L a)] (B : ∀ a : A, Set (Set (L a)))
    (hB : ∀ a : A, IsTopologicalBasis (B a)) :
    IsTopologicalBasis (range (productListCylinder B)) := by
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · rintro _ ⟨l, rfl⟩
    exact isOpen_productListCylinder hB l
  · intro f₀ W hf₀W hWopen
    obtain ⟨I, U, hU, hsub⟩ := isOpen_pi_iff.mp hWopen f₀ hf₀W
    choose b hbB hfb hbsub using fun a : I ↦
      (hB a.val).exists_subset_of_mem_open (hU a.val a.property).2 (hU a.val a.property).1
    let l : List (Σ a : A, ↥(B a)) := I.attach.toList.map fun a ↦ ⟨a.val, ⟨b a, hbB a⟩⟩
    refine ⟨productListCylinder B l, mem_range_self l, ?_, ?_⟩
    · intro p hp
      rcases List.mem_map.mp hp with ⟨a, -, rfl⟩
      exact hfb a
    · intro f hf
      refine hsub fun a haI ↦ ?_
      let aSub : I := ⟨a, Finset.mem_coe.mp haI⟩
      have hmem_l : (⟨a, ⟨b aSub, hbB aSub⟩⟩ : Σ x : A, ↥(B x)) ∈ l :=
        List.mem_map.mpr ⟨aSub, Finset.mem_toList.mpr (Finset.mem_attach I aSub), rfl⟩
      exact hbsub aSub (hf _ hmem_l)

/-- For a nonempty index type $A : \mathrm{Type}\,u$ and a family $L : A \to \mathrm{Type}\,v$
of topological spaces satisfying $w(L_a) \le \aleph_0$, the product weight satisfies
$w(\prod_{a \in A} L_a) \le \mathrm{lift}(\#A) \cdot \aleph_0$. -/
theorem topologicalWeight_pi_le_lift_mul_aleph0 {A : Type u} [Nonempty A] (L : A → Type v)
    [∀ a : A, TopologicalSpace (L a)] (hL : ∀ a : A, topologicalWeight (L a) ≤ Cardinal.aleph0) :
    topologicalWeight (∀ a : A, L a) ≤ Cardinal.lift.{v} #A * Cardinal.aleph0 := by
  have hsc : ∀ a : A, SecondCountableTopology (L a) := fun a ↦
    secondCountableTopology_iff_topologicalWeight_le_aleph0.mpr (hL a)
  choose B hBcnt _ hBbasis using fun a : A ↦ @exists_countable_basis (L a) _ (hsc a)
  have hBcard : ∀ a : A, #↥(B a) ≤ Cardinal.aleph0.{v} := fun a ↦
    Cardinal.mk_le_aleph0_iff.mpr (hBcnt a)
  have hbasis : IsTopologicalBasis (range (productListCylinder B)) :=
    isTopologicalBasis_range_productListCylinder B hBbasis
  have hle₁ : topologicalWeight (∀ a : A, L a) ≤ #(List (Σ a : A, ↥(B a))) :=
    (topologicalWeight_le_card_of_isTopologicalBasis hbasis).trans mk_range_le
  have hle₂ : #(List (Σ a : A, ↥(B a))) ≤ max Cardinal.aleph0 #(Σ a : A, ↥(B a)) :=
    Cardinal.mk_list_le_max _
  have hsig : #(Σ a : A, ↥(B a)) ≤ Cardinal.lift.{v} #A * Cardinal.aleph0.{max u v} := by
    rw [Cardinal.mk_sigma]
    calc
      Cardinal.sum (fun a : A ↦ #↥(B a))
          ≤ Cardinal.sum (fun _ : A ↦ Cardinal.aleph0.{v}) := Cardinal.sum_le_sum _ _ hBcard
      _ = Cardinal.lift.{v} #A * Cardinal.lift.{u} Cardinal.aleph0.{v} := Cardinal.sum_const _ _
      _ = Cardinal.lift.{v} #A * Cardinal.aleph0.{max u v} := by rw [Cardinal.lift_aleph0]
  have hOne : (1 : Cardinal.{max u v}) ≤ Cardinal.lift.{v} #A := by
    simpa using
      Cardinal.lift_le.{v, u}.mpr (Cardinal.one_le_iff_ne_zero.mpr (Cardinal.mk_ne_zero A))
  have ha_le : Cardinal.aleph0.{max u v} ≤ Cardinal.lift.{v} #A * Cardinal.aleph0 := by
    simpa only [one_mul] using mul_le_mul' hOne le_rfl
  exact hle₁.trans (hle₂.trans (max_le ha_le hsig))

/-- For a nonempty index type $A : \mathrm{Type}\,u$ and a family $L : A \to \mathrm{Type}\,u$
of topological spaces satisfying $w(L_a) \le \aleph_0$, the product weight satisfies
$w(\prod_{a \in A} L_a) \le \#A \cdot \aleph_0$. -/
theorem topologicalWeight_pi_le_mul_aleph0 {A : Type u} [Nonempty A] (L : A → Type u)
    [∀ a : A, TopologicalSpace (L a)] (hL : ∀ a : A, topologicalWeight (L a) ≤ Cardinal.aleph0) :
    topologicalWeight (∀ a : A, L a) ≤ #A * Cardinal.aleph0 := by
  simpa using topologicalWeight_pi_le_lift_mul_aleph0 L hL

/-! ### 4. Tychonoff cube embedding for compact Hausdorff spaces -/

/-- **Tychonoff cube embedding (with infinite index set)**: every compact Hausdorff space $K$
embeds into an infinite-dimensional Tychonoff cube $[0, 1]^I$ with
$\aleph_0 \le \#I \le \max(\aleph_0, w(K))$. -/
theorem exists_infinite_isEmbedding_pi_unitInterval_of_compact_t2 (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] :
    ∃ I : Type u, Cardinal.aleph0 ≤ #I ∧ #I ≤ max Cardinal.aleph0 (topologicalWeight K) ∧
      ∃ f : K → (I → unitInterval), IsEmbedding f := by
  obtain ⟨ℬ, hℬbasis, hℬcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight K
  let P : Set (↥ℬ × ↥ℬ) := {p : ↥ℬ × ↥ℬ | closure p.1.val ⊆ p.2.val}
  have hsep_fn : ∀ p : P, ∃ g : C(K, ℝ),
      EqOn g 0 (closure p.val.1.val) ∧ EqOn g 1 (p.val.2.val)ᶜ ∧ ∀ x : K, g x ∈ unitInterval :=
          fun p ↦
    exists_continuous_zero_one_of_isClosed isClosed_closure
      (hℬbasis.isOpen p.val.2.property).isClosed_compl
          (disjoint_compl_right_iff_subset.mpr p.property)
  choose g hg0 hg1 hgrange using hsep_fn
  let I : Type u := ↥P ⊕ ULift.{u} ℕ
  let f : K → (I → unitInterval) := fun x ↦ Sum.elim
    (fun p : P ↦ ⟨g p x, hgrange p x⟩) (fun _ ↦ 0)
  have hf_cont : Continuous f := continuous_pi fun i ↦
    i.casesOn (fun p ↦ (g p).continuous.subtype_mk (hgrange p)) (fun _ ↦ continuous_const)
  have hf_inj : Function.Injective f := fun x y hxy ↦ by_contra fun hne ↦ by
    obtain ⟨V, hVℬ, hxV, hyV⟩ := hℬbasis.exists_subset_of_mem_open
      (mem_compl_singleton_iff.mpr hne) isClosed_singleton.isOpen_compl
    obtain ⟨U, hUℬ, hxU, hclU⟩ :=
      hℬbasis.exists_closure_subset ((hℬbasis.isOpen hVℬ).mem_nhds hxV)
    let p : P := ⟨(⟨U, hUℬ⟩, ⟨V, hVℬ⟩), hclU⟩
    have h0 : (f x (Sum.inl p) : ℝ) = 0 := hg0 p (subset_closure hxU)
    have h1 : (f y (Sum.inl p) : ℝ) = 1 := hg1 p (fun hy ↦ hyV hy rfl)
    have heq : (f x (Sum.inl p) : ℝ) = (f y (Sum.inl p) : ℝ) :=
      congrArg Subtype.val (congrFun hxy (Sum.inl p))
    exact zero_ne_one (h0.symm.trans (heq.trans h1))
  have hP_card : #↥P ≤ max Cardinal.aleph0 (topologicalWeight K) := by
    calc
      #↥P ≤ #(↥ℬ × ↥ℬ) := mk_set_le P
      _ = #↥ℬ * #↥ℬ := by rw [Cardinal.mk_prod, Cardinal.lift_id]
      _ ≤ max Cardinal.aleph0 (topologicalWeight K) *
          max Cardinal.aleph0 (topologicalWeight K) :=
        mul_le_mul' (hℬcard.trans_le (le_max_right _ _)) (hℬcard.trans_le (le_max_right _ _))
      _ = max Cardinal.aleph0 (topologicalWeight K) := Cardinal.mul_eq_self (le_max_left _ _)
  have hI_ge : Cardinal.aleph0.{u} ≤ #I := by
    have hcard : #(ULift.{u} ℕ) = Cardinal.aleph0.{u} := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact hcard ▸ Cardinal.mk_le_of_injective (Sum.inr_injective : Function.Injective Sum.inr)
  have hI_le : #I ≤ max Cardinal.aleph0 (topologicalWeight K) := by
    rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_uLift,
      Cardinal.mk_nat, Cardinal.lift_aleph0]
    exact (add_le_add hP_card (le_max_left _ _)).trans_eq
      (Cardinal.add_eq_self (le_max_left _ _))
  exact ⟨I, hI_ge, hI_le, f, (hf_cont.isClosedEmbedding hf_inj).isEmbedding⟩

/-- **Tychonoff cube embedding**: every compact Hausdorff space $K$ embeds into a Tychonoff cube
$[0, 1]^I$ with $\#I \le \max(\aleph_0, w(K))$. -/
theorem exists_isEmbedding_pi_unitInterval_of_compact_t2 (K : Type u) [TopologicalSpace K]
    [CompactSpace K] [T2Space K] :
    ∃ I : Type u, #I ≤ max Cardinal.aleph0 (topologicalWeight K) ∧
      ∃ f : K → (I → unitInterval), IsEmbedding f :=
  let ⟨I, _, hI_le, f, hf⟩ := exists_infinite_isEmbedding_pi_unitInterval_of_compact_t2 K
  ⟨I, hI_le, f, hf⟩

/-! ### 5. Positive and sharpness witnesses -/

private lemma isCellularFamily_singletons_fin_three :
    IsCellularFamily (Set.range fun i : Fin 3 ↦ ({i} : Set (Fin 3))) := by
  refine isCellularFamily_iff.mpr ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨isOpen_discrete _, singleton_nonempty i⟩
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact disjoint_singleton.mpr fun heq ↦ hne (congrArg singleton heq)

/-- Positive witness: the discrete $3$-point space `Fin 3` has $c(\mathrm{Fin}\,3) = 3$. -/
theorem cellularity_fin_three : cellularity (Fin 3) = 3 := by
  have hC_card : #(Set.range fun i : Fin 3 ↦ ({i} : Set (Fin 3))) = 3 := by
    rw [Cardinal.mk_range_eq _ singleton_injective, Cardinal.mk_fintype, Fintype.card_fin]
    norm_num
  refine le_antisymm ?_
    (hC_card ▸ card_le_cellularity_of_isCellularFamily isCellularFamily_singletons_fin_three)
  simpa using (cellularity_le_topologicalDensity (Fin 3)).trans
    (topologicalDensity_le_card_of_dense (dense_univ : Dense (Set.univ : Set (Fin 3))))

/-- Positive witness: the discrete $3$-point space `Fin 3` has $\hat{c}(\mathrm{Fin}\,3) = 4$. -/
theorem cellularityHat_fin_three : cellularityHat (Fin 3) = 4 := by
  have hC_card : #(Set.range fun i : Fin 3 ↦ ({i} : Set (Fin 3))) = cellularity (Fin 3) := by
    rw [cellularity_fin_three, Cardinal.mk_range_eq _ singleton_injective, Cardinal.mk_fintype,
      Fintype.card_fin]
    norm_num
  rw [cellularityHat_eq_succ_of_exists_isCellularFamily
      ⟨_, isCellularFamily_singletons_fin_three, hC_card⟩,
    cellularity_fin_three, show (3 : Cardinal) = ((3 : ℕ) : Cardinal) by norm_num,
    Cardinal.succ_natCast]
  norm_num

/-- Positive witness: the real line $\mathbb{R}$ has $c(\mathbb{R}) = \aleph_0$. -/
theorem cellularity_real : cellularity ℝ = Cardinal.aleph0 :=
  le_antisymm
    (((cellularity_le_piWeight ℝ).trans (piWeight_le_topologicalWeight ℝ)).trans
      (secondCountableTopology_iff_topologicalWeight_le_aleph0.mp inferInstance))
    (aleph0_le_cellularity_of_t2Space ℝ)

/-- Positive witness: the real line $\mathbb{R}$ has
$\hat{c}(\mathbb{R}) = \mathrm{succ}(\aleph_0)$. -/
theorem cellularityHat_real : cellularityHat ℝ = Order.succ Cardinal.aleph0 := by
  obtain ⟨C, hC_cell, hC_card⟩ := exists_isCellularFamily_infinite_of_t2Space ℝ
  rw [cellularityHat_eq_succ_of_exists_isCellularFamily
      ⟨C, hC_cell, hC_card.trans cellularity_real.symm⟩, cellularity_real]

/-- The infinite indiscrete space `WithTopology ℕ ⊤` is not Hausdorff (`T2Space`). -/
theorem not_t2Space_indiscreteNat : ¬ T2Space (WithTopology ℕ ⊤) := fun h ↦ by
  let n₀ : WithTopology ℕ ⊤ := WithTopology.toTopology (⊤ : TopologicalSpace ℕ) 0
  let n₁ : WithTopology ℕ ⊤ := WithTopology.toTopology (⊤ : TopologicalSpace ℕ) 1
  have hne : n₀ ≠ n₁ := fun heq ↦
    Nat.zero_ne_one (congrArg (WithTopology.ofTopology (t := ⊤)) heq)
  obtain ⟨U, V, hUo, hVo, hn₀U, hn₁V, hdisj⟩ := t2_separation hne
  rcases (IndiscreteTopology.isOpen_iff U).mp hUo with rfl | rfl
  · exact hn₀U
  · rcases (IndiscreteTopology.isOpen_iff V).mp hVo with rfl | rfl
    · exact hn₁V
    · exact disjoint_left.mp hdisj (mem_univ n₀) (mem_univ n₀)

private lemma isCellularFamily_singleton_univ_indiscreteNat :
    IsCellularFamily ({Set.univ} : Set (Set (WithTopology ℕ ⊤))) :=
  isCellularFamily_iff.mpr
    ⟨fun _ hU ↦ (mem_singleton_iff.mp hU) ▸ ⟨isOpen_univ, Set.univ_nonempty⟩,
      pairwise_singleton _ _⟩

/-- Sharpness witness: on the infinite non-Hausdorff space `WithTopology ℕ ⊤`, every cellular
family has cardinality at most $1$, so $c(\mathrm{WithTopology}\,\mathbb{N}\,\top) = 1$. -/
theorem cellularity_indiscreteNat : cellularity (WithTopology ℕ ⊤) = 1 := by
  refine le_antisymm ?_ ?_
  · rw [cellularity_def]
    refine csSup_le (nonempty_cellularity_set (WithTopology ℕ ⊤)) ?_
    rintro κ ⟨C, hC, rfl⟩
    have hsub : C ⊆ {Set.univ} := fun U hU ↦ by
      rcases (IndiscreteTopology.isOpen_iff U).mp (hC.isOpen hU) with rfl | rfl
      · exact False.elim (not_nonempty_empty (hC.nonempty hU))
      · exact mem_singleton _
    exact (mk_le_mk_of_subset hsub).trans (by simp)
  · simpa using card_le_cellularity_of_isCellularFamily
      isCellularFamily_singleton_univ_indiscreteNat

/-- Sharpness witness: on the infinite non-Hausdorff space `WithTopology ℕ ⊤`,
$\hat{c}(\mathrm{WithTopology}\,\mathbb{N}\,\top) = 2$. -/
theorem cellularityHat_indiscreteNat : cellularityHat (WithTopology ℕ ⊤) = 2 := by
  have hcard : #({Set.univ} : Set (Set (WithTopology ℕ ⊤))) =
      cellularity (WithTopology ℕ ⊤) := by
    rw [cellularity_indiscreteNat]; simp
  rw [cellularityHat_eq_succ_of_exists_isCellularFamily
      ⟨_, isCellularFamily_singleton_univ_indiscreteNat, hcard⟩,
    cellularity_indiscreteNat, ← Nat.cast_one, Cardinal.succ_natCast]
  norm_num

/-- Sharpness witness for `exists_isCellularFamily_infinite_of_t2Space`: the infinite indiscrete
space `WithTopology ℕ ⊤` admits no cellular family of cardinality $\aleph_0$. -/
theorem not_exists_isCellularFamily_aleph0_indiscreteNat :
    ¬ ∃ C : Set (Set (WithTopology ℕ ⊤)), IsCellularFamily C ∧ #C = Cardinal.aleph0 := by
  rintro ⟨C, hC, hcard⟩
  have hle : Cardinal.aleph0 ≤ 1 :=
    hcard ▸ cellularity_indiscreteNat ▸ card_le_cellularity_of_isCellularFamily hC
  exact Cardinal.one_lt_aleph0.not_ge hle

end TopologicalSpace

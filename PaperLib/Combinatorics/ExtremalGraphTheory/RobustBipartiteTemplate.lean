module

public import PaperLib.Combinatorics.LatinSquare.TriangleDecomposition
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Robustly Matchable Bipartite Graph Templates and Degree-Ratio Obstructions

This module formalizes the robustly matchable bipartite graph templates introduced by Montgomery
(*Adv. Math.* **356**, 2019, 106793) and refined by Nenadov and Pehova (*SIAM J. Discrete Math.*
**34**(2), 2020, 1001–1010) for distributive absorption, together with their isomorphism transport
API, degree-ratio impossibility bound, and explicit finite witnesses under standard Lean axioms:

1. **Core predicate & API**: `SimpleGraph.IsRobustlyMatchableBipartite B X Y Z m r` requires a
   tripartition `(X, Y, Z)` of `Finset.univ` (`|X| = 3m`, `|Y| = 2m`, `|Z| = m + r`) with all
   edges of `B` between `X` and `Y ∪ Z`, degree bounds `2 ≤ B.minDegree` and `B.maxDegree ≤ 40`,
   and a perfect matching between `X` and `Y ∪ (Z \ Z')` for every `Z' ⊆ Z` of size `r`. Includes
   `isRobustlyMatchableBipartite_def`, `isRobustlyMatchableBipartite_iff`, projection accessors,
   cross-degree identities, `DecidableRel` congruence, and `SimpleGraph.Iso` transport.
2. **Upper-ratio impossibility (`r > 57m`)**: bipartite edge double-counting via
   `SimpleGraph.sum_crossDegree_comm` proves
   `SimpleGraph.not_exists_robustlyMatchableBipartite_of_gt_57` and its real-threshold counterpart
   `SimpleGraph.not_exists_robustlyMatchableBipartite_real_of_gt_57` for `57 < β`.
3. **Concrete finite witnesses**: `SimpleGraph.completeBipartiteFinSeven` (`K_{3,4}` on `Fin 7`
   for `m = 1, r = 1`) as a nontrivial positive witness and `m = 1, r = 58` on `Fin 64` as a
   nontrivial negative witness.

## Main declarations

- `SimpleGraph.IsRobustlyMatchableBipartite`, `SimpleGraph.isRobustlyMatchableBipartite_def`,
  `SimpleGraph.isRobustlyMatchableBipartite_iff`
- `SimpleGraph.IsRobustlyMatchableBipartite.card_univ`,
  `SimpleGraph.IsRobustlyMatchableBipartite.exists_matching`,
  `SimpleGraph.IsRobustlyMatchableBipartite.degree_eq_crossDegree_of_mem_x`,
  `SimpleGraph.IsRobustlyMatchableBipartite.degree_eq_crossDegree_of_mem_yz`
- `SimpleGraph.isRobustlyMatchableBipartite_congr_decidable`,
  `SimpleGraph.Iso.isRobustlyMatchableBipartite_map`
- `SimpleGraph.not_exists_robustlyMatchableBipartite_of_gt_57`,
  `SimpleGraph.not_exists_robustlyMatchableBipartite_real_of_gt_57`
- `SimpleGraph.completeBipartiteFinSeven`, `SimpleGraph.completeBipartiteFinSeven_def`,
  `SimpleGraph.completeBipartiteFinSeven_adj`,
  `SimpleGraph.instDecidableRelCompleteBipartiteFinSeven`,
  `SimpleGraph.isRobustlyMatchableBipartite_completeBipartiteFinSeven`,
  `SimpleGraph.not_exists_robustlyMatchableBipartite_one_fiftyEight`

## References

* Candida Bowtell, Patrick Morris, Yanitsa Pehova, Katherine Staden, *Universality for
  transversal Hamilton cycles*, arXiv:2310.04138 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Core Definition, Accessors, and Isomorphism Transport -/

section CoreDefs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `B` is robustly matchable on `(X, Y, Z)` with parameters `(m, r)` if
`(X, Y, Z)` partitions `Finset.univ` into sets of sizes `3m`, `2m`, `m + r`, every edge connects
`X` to `Y ∪ Z`, `2 ≤ B.minDegree`, `B.maxDegree ≤ 40`, and removing any `r`-subset `Z' ⊆ Z`
leaves a perfect matching between `X` and `Y ∪ (Z \ Z')`. -/
def IsRobustlyMatchableBipartite (B : SimpleGraph V) [DecidableRel B.Adj]
    (X Y Z : Finset V) (m r : ℕ) : Prop :=
  Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∪ Y ∪ Z = Finset.univ ∧
    (∀ u v, B.Adj u v → (u ∈ X ∧ v ∈ Y ∪ Z) ∨ (u ∈ Y ∪ Z ∧ v ∈ X)) ∧
    X.card = 3 * m ∧ Y.card = 2 * m ∧ Z.card = m + r ∧
    2 ≤ B.minDegree ∧ B.maxDegree ≤ 40 ∧
    ∀ Z' ⊆ Z, Z'.card = r → ∃ mat : ↥X ≃ ↥(Y ∪ (Z \ Z')), ∀ x : ↥X, B.Adj x.val (mat x).val

/-- Definitional unfolding of `SimpleGraph.IsRobustlyMatchableBipartite`. -/
lemma isRobustlyMatchableBipartite_def (B : SimpleGraph V) [DecidableRel B.Adj]
    (X Y Z : Finset V) (m r : ℕ) :
    IsRobustlyMatchableBipartite B X Y Z m r ↔
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∪ Y ∪ Z = Finset.univ ∧
        (∀ u v, B.Adj u v → (u ∈ X ∧ v ∈ Y ∪ Z) ∨ (u ∈ Y ∪ Z ∧ v ∈ X)) ∧
        X.card = 3 * m ∧ Y.card = 2 * m ∧ Z.card = m + r ∧
        2 ≤ B.minDegree ∧ B.maxDegree ≤ 40 ∧
        ∀ Z' ⊆ Z, Z'.card = r →
            ∃ mat : ↥X ≃ ↥(Y ∪ (Z \ Z')), ∀ x : ↥X, B.Adj x.val (mat x).val := by
  rfl

/-- Characterization of `SimpleGraph.IsRobustlyMatchableBipartite`. -/
@[simp, grind =]
lemma isRobustlyMatchableBipartite_iff (B : SimpleGraph V) [DecidableRel B.Adj]
    (X Y Z : Finset V) (m r : ℕ) :
    IsRobustlyMatchableBipartite B X Y Z m r ↔
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∪ Y ∪ Z = Finset.univ ∧
        (∀ u v, B.Adj u v → (u ∈ X ∧ v ∈ Y ∪ Z) ∨ (u ∈ Y ∪ Z ∧ v ∈ X)) ∧
        X.card = 3 * m ∧ Y.card = 2 * m ∧ Z.card = m + r ∧
        2 ≤ B.minDegree ∧ B.maxDegree ≤ 40 ∧
        ∀ Z' ⊆ Z, Z'.card = r →
            ∃ mat : ↥X ≃ ↥(Y ∪ (Z \ Z')), ∀ x : ↥X, B.Adj x.val (mat x).val := by
  rfl

namespace IsRobustlyMatchableBipartite

variable {B : SimpleGraph V} [DecidableRel B.Adj] {X Y Z : Finset V} {m r : ℕ}

/-- Parts `X` and `Y` are disjoint. -/
lemma disjoint_xy (h : IsRobustlyMatchableBipartite B X Y Z m r) : Disjoint X Y := h.1

/-- Parts `X` and `Z` are disjoint. -/
lemma disjoint_xz (h : IsRobustlyMatchableBipartite B X Y Z m r) : Disjoint X Z := h.2.1

/-- Parts `Y` and `Z` are disjoint. -/
lemma disjoint_yz (h : IsRobustlyMatchableBipartite B X Y Z m r) : Disjoint Y Z := h.2.2.1

/-- Part `X` is disjoint from `Y ∪ Z`. -/
lemma disjoint_x_union_yz (h : IsRobustlyMatchableBipartite B X Y Z m r) :
    Disjoint X (Y ∪ Z) :=
  Finset.disjoint_union_right.mpr ⟨h.disjoint_xy, h.disjoint_xz⟩

/-- The parts `X`, `Y`, `Z` cover `Finset.univ`. -/
lemma union_eq_univ (h : IsRobustlyMatchableBipartite B X Y Z m r) :
    X ∪ Y ∪ Z = Finset.univ :=
  h.2.2.2.1

/-- Every vertex belongs to `X`, `Y`, or `Z`. -/
lemma mem_parts (h : IsRobustlyMatchableBipartite B X Y Z m r) (v : V) :
    v ∈ X ∨ v ∈ Y ∨ v ∈ Z := by
  simpa only [Finset.mem_union, or_assoc] using
    (h.union_eq_univ.symm ▸ Finset.mem_univ v : v ∈ X ∪ Y ∪ Z)

/-- Every edge connects `X` and `Y ∪ Z`. -/
lemma adj_cases (h : IsRobustlyMatchableBipartite B X Y Z m r) {u v : V} (hadj : B.Adj u v) :
    (u ∈ X ∧ v ∈ Y ∪ Z) ∨ (u ∈ Y ∪ Z ∧ v ∈ X) :=
  h.2.2.2.2.1 u v hadj

/-- Size of `X` is `3 * m`. -/
lemma card_x (h : IsRobustlyMatchableBipartite B X Y Z m r) : X.card = 3 * m :=
  h.2.2.2.2.2.1

/-- Size of `Y` is `2 * m`. -/
lemma card_y (h : IsRobustlyMatchableBipartite B X Y Z m r) : Y.card = 2 * m :=
  h.2.2.2.2.2.2.1

/-- Size of `Z` is `m + r`. -/
lemma card_z (h : IsRobustlyMatchableBipartite B X Y Z m r) : Z.card = m + r :=
  h.2.2.2.2.2.2.2.1

/-- Total number of vertices is `6 * m + r`. -/
lemma card_univ (h : IsRobustlyMatchableBipartite B X Y Z m r) :
    Fintype.card V = 6 * m + r := by
  have hdXYZ : Disjoint (X ∪ Y) Z :=
    Finset.disjoint_union_left.mpr ⟨h.disjoint_xz, h.disjoint_yz⟩
  rw [← Finset.card_univ, ← h.union_eq_univ, Finset.card_union_of_disjoint hdXYZ,
    Finset.card_union_of_disjoint h.disjoint_xy, h.card_x, h.card_y, h.card_z]
  omega

/-- Minimum degree of `B` is at least `2`. -/
lemma two_le_minDegree (h : IsRobustlyMatchableBipartite B X Y Z m r) : 2 ≤ B.minDegree :=
  h.2.2.2.2.2.2.2.2.1

/-- Maximum degree of `B` is at most `40`. -/
lemma maxDegree_le (h : IsRobustlyMatchableBipartite B X Y Z m r) : B.maxDegree ≤ 40 :=
  h.2.2.2.2.2.2.2.2.2.1

/-- Removing any `r`-subset `Z' ⊆ Z` leaves a perfect matching between `X` and `Y ∪ (Z \ Z')`. -/
lemma exists_matching (h : IsRobustlyMatchableBipartite B X Y Z m r)
    {Z' : Finset V} (hZ'sub : Z' ⊆ Z) (hZ'card : Z'.card = r) :
    ∃ mat : ↥X ≃ ↥(Y ∪ (Z \ Z')), ∀ x : ↥X, B.Adj x.val (mat x).val :=
  h.2.2.2.2.2.2.2.2.2.2 Z' hZ'sub hZ'card

/-- For `x ∈ X`, the degree of `x` equals its cross-degree into `Y ∪ Z`. -/
lemma degree_eq_crossDegree_of_mem_x (h : IsRobustlyMatchableBipartite B X Y Z m r)
    {x : V} (hx : x ∈ X) : B.degree x = B.crossDegree (Y ∪ Z) x := by
  have hnb : B.neighborFinset x = B.crossNeighbors (Y ∪ Z) x := by
    ext v; simp only [mem_neighborFinset, mem_crossNeighbors_iff]
    refine ⟨fun hadj ↦ ⟨?_, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
    rcases h.adj_cases hadj with ⟨_, hv⟩ | ⟨hx', _⟩
    · exact hv
    · exact False.elim (Finset.disjoint_left.mp h.disjoint_x_union_yz hx hx')
  rw [← card_neighborFinset_eq_degree, hnb, crossDegree_def]

/-- For `v ∈ Y ∪ Z`, the degree of `v` equals its cross-degree into `X`. -/
lemma degree_eq_crossDegree_of_mem_yz (h : IsRobustlyMatchableBipartite B X Y Z m r)
    {v : V} (hv : v ∈ Y ∪ Z) : B.degree v = B.crossDegree X v := by
  have hnb : B.neighborFinset v = B.crossNeighbors X v := by
    ext x; simp only [mem_neighborFinset, mem_crossNeighbors_iff]
    refine ⟨fun hadj ↦ ⟨?_, hadj⟩, fun ⟨_, hadj⟩ ↦ hadj⟩
    rcases h.adj_cases hadj with ⟨hv', _⟩ | ⟨_, hx⟩
    · exact False.elim (Finset.disjoint_left.mp h.disjoint_x_union_yz hv' hv)
    · exact hx
  rw [← card_neighborFinset_eq_degree, hnb, crossDegree_def]

end IsRobustlyMatchableBipartite

/-- `SimpleGraph.IsRobustlyMatchableBipartite` is independent of the `DecidableRel` instance on
`B`. -/
lemma isRobustlyMatchableBipartite_congr_decidable (B : SimpleGraph V)
    (inst₁ inst₂ : DecidableRel B.Adj) (X Y Z : Finset V) (m r : ℕ) :
    @IsRobustlyMatchableBipartite V _ _ B inst₁ X Y Z m r ↔
      @IsRobustlyMatchableBipartite V _ _ B inst₂ X Y Z m r := by
  rw [Subsingleton.elim inst₁ inst₂]

end CoreDefs

namespace Iso

private lemma isRobustlyMatchableBipartite_of_iso {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {B : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel B.Adj] [DecidableRel H.Adj] (φ : B ≃g H)
    {X Y Z : Finset V} {m r : ℕ} (h : B.IsRobustlyMatchableBipartite X Y Z m r) :
    H.IsRobustlyMatchableBipartite (X.map φ.toEquiv.toEmbedding)
      (Y.map φ.toEquiv.toEmbedding) (Z.map φ.toEquiv.toEmbedding) m r := by
  let f : V ↪ W := φ.toEquiv.toEmbedding
  have hdeg : ∀ v : V, H.degree (φ v) = B.degree v := fun v ↦ by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    exact Finset.card_bij (fun w _ ↦ φ.symm w)
      (fun _ hw ↦ by
        rw [SimpleGraph.mem_neighborFinset] at hw ⊢
        simpa only [φ.symm_apply_apply] using φ.symm.map_adj_iff.mpr hw)
      (fun _ _ _ _ heq ↦ φ.symm.injective heq)
      (fun u hu ↦ ⟨φ u, by rw [SimpleGraph.mem_neighborFinset] at hu ⊢; exact φ.map_adj_iff.mpr hu,
        φ.symm_apply_apply u⟩)
  have hmin : B.minDegree ≤ H.minDegree := by
    by_cases hV : Nonempty V
    · have hW : Nonempty W := ⟨φ hV.some⟩
      exact H.le_minDegree_of_forall_le_degree _ fun w ↦
        (φ.apply_symm_apply w ▸ hdeg (φ.symm w) ▸ B.minDegree_le_degree (φ.symm w))
    · rw [not_nonempty_iff] at hV; have hW : IsEmpty W := Function.isEmpty φ.symm
      simp [minDegree_of_subsingleton]
  have hmax : H.maxDegree ≤ B.maxDegree := H.maxDegree_le_of_forall_degree_le _ fun w ↦
    (φ.apply_symm_apply w ▸ hdeg (φ.symm w) ▸ B.degree_le_maxDegree (φ.symm w))
  have huniv : X.map f ∪ Y.map f ∪ Z.map f = Finset.univ := by
    rw [← Finset.map_union, ← Finset.map_union, h.union_eq_univ, Finset.map_univ_equiv φ.toEquiv]
  have hadj : ∀ u w, H.Adj u w →
      (u ∈ X.map f ∧ w ∈ Y.map f ∪ Z.map f) ∨ (u ∈ Y.map f ∪ Z.map f ∧ w ∈ X.map f) := by
    intro u w huw; rw [← Finset.map_union]
    rcases h.adj_cases (φ.symm.map_adj_iff.mpr huw) with ⟨hu, hw⟩ | ⟨hu, hw⟩
    · exact Or.inl ⟨Finset.mem_map.mpr ⟨φ.symm u, hu, by simp [f]⟩,
        Finset.mem_map.mpr ⟨φ.symm w, hw, by simp [f]⟩⟩
    · exact Or.inr ⟨Finset.mem_map.mpr ⟨φ.symm u, hu, by simp [f]⟩,
        Finset.mem_map.mpr ⟨φ.symm w, hw, by simp [f]⟩⟩
  refine ⟨(Finset.disjoint_map f).mpr h.disjoint_xy, (Finset.disjoint_map f).mpr h.disjoint_xz,
    (Finset.disjoint_map f).mpr h.disjoint_yz, huniv, hadj, by simpa using h.card_x,
    by simpa using h.card_y, by simpa using h.card_z, h.two_le_minDegree.trans hmin,
    hmax.trans h.maxDegree_le, fun Z' hZ'sub hZ'card ↦ ?_⟩
  let Z₀ : Finset V := Z'.map φ.symm.toEquiv.toEmbedding
  have hZ₀sub : Z₀ ⊆ Z := fun _ hz ↦ by
    rcases Finset.mem_map.mp hz with ⟨w, hw, hzw⟩
    rcases Finset.mem_map.mp (hZ'sub hw) with ⟨z', hz', hwz⟩
    exact (φ.injective ((by simpa [f] using hwz : φ z' = w).trans
      ((φ.apply_symm_apply w).symm.trans (congrArg φ (by simpa using hzw))))) ▸ hz'
  obtain ⟨mat, hmat⟩ := h.exists_matching hZ₀sub (by simpa [Z₀] using hZ'card)
  have hZ'eq : Z' = Z₀.map f := by
    ext w; simp only [Z₀, f, Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    exact ⟨fun hw ↦ ⟨φ.symm w, ⟨w, hw, rfl⟩, φ.apply_symm_apply w⟩,
      fun ⟨_, ⟨w', hw', hww'⟩, hw''⟩ ↦
        (φ.apply_symm_apply w' ▸ congrArg φ hww' ▸ hw'' : w' = w) ▸ hw'⟩
  have hset : Y.map f ∪ (Z.map f \ Z') = (Y ∪ (Z \ Z₀)).map f := by
    rw [hZ'eq, Finset.map_union, Finset.map_sdiff]
  let eX : ↥(X.map f) ≃ ↥X :=
    { toFun := fun y ↦ ⟨φ.symm y.val, by
        rcases Finset.mem_map.mp y.property with ⟨x, hx, hxy⟩
        exact (φ.injective (by simpa [f] using hxy) : x = φ.symm y.val) ▸ hx⟩
      invFun := fun x ↦ ⟨φ x.val, Finset.mem_map_of_mem f x.property⟩
      left_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.val)
      right_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.val) }
  let eW : ↥(Y ∪ (Z \ Z₀)) ≃ ↥(Y.map f ∪ (Z.map f \ Z')) :=
    { toFun := fun u ↦ ⟨φ u.val, hset ▸ Finset.mem_map_of_mem f u.property⟩
      invFun := fun w ↦ ⟨φ.symm w.val, by
        have hw : w.val ∈ (Y ∪ (Z \ Z₀)).map f :=
            hset ▸ (w.property : w.val ∈ Y.map f ∪ (Z.map f \ Z'))
        rcases Finset.mem_map.mp hw with ⟨u, hu, huw⟩
        have hueq : u = φ.symm w.val :=
          φ.injective ((huw : φ u = w.val).trans (φ.apply_symm_apply w.val).symm)
        rw [← hueq]; exact hu⟩
      left_inv := fun u ↦ Subtype.ext (φ.symm_apply_apply u.val)
      right_inv := fun w ↦ Subtype.ext (φ.apply_symm_apply w.val) }
  refine ⟨(eX.trans mat).trans eW, fun x ↦ ?_⟩
  have hx := φ.map_adj_iff.mpr (hmat (eX x))
  rwa [show φ (eX x).val = x.val from φ.apply_symm_apply x.val] at hx

/-- A graph isomorphism `φ : B ≃g H` transports `SimpleGraph.IsRobustlyMatchableBipartite`. -/
lemma isRobustlyMatchableBipartite_map {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {B : SimpleGraph V} {H : SimpleGraph W}
    [DecidableRel B.Adj] [DecidableRel H.Adj] (φ : B ≃g H)
    {X Y Z : Finset V} {m r : ℕ} :
    H.IsRobustlyMatchableBipartite (X.map φ.toEquiv.toEmbedding)
      (Y.map φ.toEquiv.toEmbedding) (Z.map φ.toEquiv.toEmbedding) m r ↔
      B.IsRobustlyMatchableBipartite X Y Z m r := by
  refine ⟨fun hH ↦ ?_, φ.isRobustlyMatchableBipartite_of_iso⟩
  have hB := φ.symm.isRobustlyMatchableBipartite_of_iso hH
  have hmap : ∀ S : Finset V,
      (S.map φ.toEquiv.toEmbedding).map φ.symm.toEquiv.toEmbedding = S := fun S ↦ by
    ext v; simp only [Finset.mem_map, Equiv.toEmbedding_apply, RelIso.coe_fn_toEquiv]
    exact ⟨fun ⟨_, ⟨u, hu, huw⟩, hwv⟩ ↦ ((φ.symm_apply_apply u).symm.trans (huw ▸ hwv)) ▸ hu,
      fun hv ↦ ⟨φ v, ⟨v, hv, rfl⟩, φ.symm_apply_apply v⟩⟩
  simpa only [hmap] using hB

end Iso

/-! ### 2. Impossibility Above Ratio `57` -/

section UpperImpossibility

/-- **Upper-ratio impossibility:** No robustly matchable bipartite graph template with
`B.minDegree ≥ 2` and `B.maxDegree ≤ 40` exists when `57 * m < r`. -/
theorem not_exists_robustlyMatchableBipartite_of_gt_57 {m r : ℕ} (hr : 57 * m < r)
    {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (X Y Z : Finset V) :
    ¬ IsRobustlyMatchableBipartite B X Y Z m r := by
  intro h
  have hlow : 2 * (Y ∪ Z).card ≤ ∑ v ∈ Y ∪ Z, B.crossDegree X v := by
    calc 2 * (Y ∪ Z).card
        = ∑ _ ∈ Y ∪ Z, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ v ∈ Y ∪ Z, B.degree v :=
          Finset.sum_le_sum fun v _ ↦ h.two_le_minDegree.trans (B.minDegree_le_degree v)
      _ = ∑ v ∈ Y ∪ Z, B.crossDegree X v :=
          Finset.sum_congr rfl fun v hv ↦ h.degree_eq_crossDegree_of_mem_yz hv
  have hhigh : ∑ x ∈ X, B.crossDegree (Y ∪ Z) x ≤ 40 * X.card := by
    calc ∑ x ∈ X, B.crossDegree (Y ∪ Z) x
        = ∑ x ∈ X, B.degree x :=
          Finset.sum_congr rfl fun x hx ↦ (h.degree_eq_crossDegree_of_mem_x hx).symm
      _ ≤ ∑ _ ∈ X, 40 :=
          Finset.sum_le_sum fun x _ ↦ (B.degree_le_maxDegree x).trans h.maxDegree_le
      _ = 40 * X.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have hcomm := B.sum_crossDegree_comm (Y ∪ Z) X
  have hyz : (Y ∪ Z).card = 3 * m + r := by
    rw [Finset.card_union_of_disjoint h.disjoint_yz, h.card_y, h.card_z]; omega
  have hx : X.card = 3 * m := h.card_x
  omega

/-- **Real-threshold impossibility:** For every `β > 57` and all sufficiently large `m`, no
robustly matchable bipartite graph template with `r = ⌊β * m⌋₊` exists. -/
theorem not_exists_robustlyMatchableBipartite_real_of_gt_57 {β : ℝ} (hβ : 57 < β) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ {m : ℕ}, m₀ ≤ m →
      ∀ {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
        (X Y Z : Finset V), ¬ IsRobustlyMatchableBipartite B X Y Z m ⌊β * m⌋₊ := by
  have hdiff : 0 < β - 57 := sub_pos.mpr hβ
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (β - 57))
  refine ⟨max 1 n, le_max_left 1 n, fun {m} hm {V} _ _ B _ X Y Z ↦ ?_⟩
  have hm_real : 1 / (β - 57) < (m : ℝ) :=
    hn.trans_le (Nat.cast_le.mpr ((le_max_right 1 n).trans hm))
  have hm_mul : 1 < (β - 57) * (m : ℝ) := by
    have := mul_lt_mul_of_pos_left hm_real hdiff
    rwa [mul_one_div_cancel hdiff.ne'] at this
  have hfloor_le : ((57 * m + 1 : ℕ) : ℝ) ≤ β * (m : ℝ) := by push_cast; linarith
  exact not_exists_robustlyMatchableBipartite_of_gt_57
    (Nat.lt_of_succ_le (Nat.le_floor hfloor_le)) B X Y Z

end UpperImpossibility

/-! ### 3. Concrete Finite Positive and Negative Witnesses -/

section Witnesses

/-- Complete bipartite graph `K_{3,4}` on `Fin 7` separating `{0, 1, 2}` from `{3, 4, 5, 6}`. -/
def completeBipartiteFinSeven : SimpleGraph (Fin 7) where
  Adj u v := (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
    (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

/-- Definitional unfolding of `SimpleGraph.completeBipartiteFinSeven`. -/
lemma completeBipartiteFinSeven_def :
    completeBipartiteFinSeven =
      { Adj := fun u v : Fin 7 ↦ (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3)
        symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩)
          (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩)⟩
        loopless := ⟨fun _ h ↦ by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩ } := by
  rfl

/-- Adjacency characterization for `SimpleGraph.completeBipartiteFinSeven`. -/
@[simp, grind =]
lemma completeBipartiteFinSeven_adj (u v : Fin 7) :
    completeBipartiteFinSeven.Adj u v ↔
      (u.val < 3 ∧ 3 ≤ v.val) ∨ (3 ≤ u.val ∧ v.val < 3) := by
  rfl

/-- Computable `DecidableRel` instance on `SimpleGraph.completeBipartiteFinSeven`. -/
scoped instance instDecidableRelCompleteBipartiteFinSeven :
    DecidableRel completeBipartiteFinSeven.Adj :=
  fun u v ↦ decidable_of_iff _ (completeBipartiteFinSeven_adj u v).symm

/-- Nontrivial positive witness: `K_{3,4}` on `Fin 7` is robustly matchable on
`({0, 1, 2}, {3, 4}, {5, 6})` with parameters `m = 1, r = 1`. -/
theorem isRobustlyMatchableBipartite_completeBipartiteFinSeven :
    Nontrivial (Fin 7) ∧
      IsRobustlyMatchableBipartite completeBipartiteFinSeven {0, 1, 2} {3, 4} {5, 6} 1 1 := by
  refine ⟨⟨⟨0, 1, by decide⟩⟩, (isRobustlyMatchableBipartite_iff _ _ _ _ _ _).mpr
    ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, by decide, fun Z' hZ'sub hZ'card ↦ ?_⟩⟩
  have h3 : Disjoint ({3, 4} : Finset (Fin 7)) {5, 6} := by decide
  have hWcard : ({3, 4} ∪ ({5, 6} \ Z') : Finset (Fin 7)).card = 3 := by
    rw [Finset.card_union_of_disjoint (h3.mono_right Finset.sdiff_subset),
      Finset.card_sdiff_of_subset hZ'sub, hZ'card]; decide
  let mat : ↥({0, 1, 2} : Finset (Fin 7)) ≃ ↥({3, 4} ∪ ({5, 6} \ Z') : Finset (Fin 7)) :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe, Fintype.card_coe, hWcard]; decide)
  refine ⟨mat, fun x ↦ (completeBipartiteFinSeven_adj x.val (mat x).val).mpr (Or.inl ⟨?_, ?_⟩)⟩
  · have hx' := x.property; simp only [Finset.mem_insert, Finset.mem_singleton] at hx'; omega
  · have hy' := (mat x).property
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton] at hy'
    omega

/-- Nontrivial negative witness: at `m = 1, r = 58` on `Fin 64`, no graph and tripartition can
satisfy `SimpleGraph.IsRobustlyMatchableBipartite`. -/
theorem not_exists_robustlyMatchableBipartite_one_fiftyEight
    (B : SimpleGraph (Fin 64)) [DecidableRel B.Adj] (X Y Z : Finset (Fin 64)) :
    Nontrivial (Fin 64) ∧ ¬ IsRobustlyMatchableBipartite B X Y Z 1 58 :=
  ⟨⟨⟨0, 1, by decide⟩⟩, not_exists_robustlyMatchableBipartite_of_gt_57 (by omega) B X Y Z⟩

end Witnesses

end SimpleGraph

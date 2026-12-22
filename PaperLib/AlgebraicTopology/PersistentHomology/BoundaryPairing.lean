/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicTopology.PersistentHomology.RUDecomposition
public import PaperLib.AlgebraicTopology.PersistentHomology.SimplicialFiltration
public import Mathlib.Data.Set.Card

import Mathlib.Data.Finset.Sort
import Mathlib.Order.Prod.Lex.Basic

/-!
# Simplicial Boundary Matrices and Canonical $RU$ Persistence Pairings

This module develops face-compatible and filtration-compatible simplex indexings of finite abstract
simplicial precomplexes, ordered $\mathbb{Z}/2\mathbb{Z}$ boundary matrices and their nilpotency
$D^2 = 0$, canonical matrix $RU$ persistence pairings, and consecutive simplex dimensions of paired
birth--death simplices via degree-homogeneous column reduction under standard Lean axioms.

## Main definitions

* `PreAbstractSimplicialComplex.IsFaceCompatibleIndexing`: simplex indexings `K.faces ≃ Fin n`
  strictly monotone with respect to proper face inclusion.
* `PreAbstractSimplicialComplex.IsFiltrationCompatibleIndexing`: face-compatible simplex indexings
  additionally respecting strict weight order `w τ.1 < w σ.1 → idx τ < idx σ`.
* `PreAbstractSimplicialComplex.filtrationIndexing`: canonical lexicographic filtration indexing
  induced by `(w, idx₀)` over a linear order `P`.
* `PreAbstractSimplicialComplex.orderedBoundaryMatrix`: ordered $\mathbb{Z}/2\mathbb{Z}$
  simplicial boundary matrix `D(K, idx)`.
* `PreAbstractSimplicialComplex.persistencePairing`: canonical persistence pairing `Fin n → Option
  (Fin n)` defined as `R.colLow` of an $RU$ decomposition of `K.orderedBoundaryMatrix idx`.

## Main results

* `PreAbstractSimplicialComplex.exists_isFaceCompatibleIndexing`,
  `PreAbstractSimplicialComplex.exists_filtrationIndexing`,
  `PreAbstractSimplicialComplex.eq_filtrationIndexing_of_lt_iff`,
  `PreAbstractSimplicialComplex.isFiltrationCompatibleIndexing_filtrationIndexing`,
  `PreAbstractSimplicialComplex.IsFiltrationCompatibleIndexing.weight_le_iff_val_lt_card`:
  existence and uniqueness of compatible simplex indexings and sublevel initial-segment
  characterizations.
* `PreAbstractSimplicialComplex.isStrictlyUpperTriangular_orderedBoundaryMatrix`,
  `PreAbstractSimplicialComplex.orderedBoundaryMatrix_mul_self`: strict upper-triangularity under
  face-compatible indexings and nilpotency $D^2 = 0$.
* `Matrix.IsRUDecomposition.colLow_eq_persistencePairing`,
  `PreAbstractSimplicialComplex.persistencePairing_injective_of_eq_some`,
  `PreAbstractSimplicialComplex.persistencePairing_eq_none_of_eq_some`,
  `PreAbstractSimplicialComplex.persistencePairing_lt`,
  `PreAbstractSimplicialComplex.weight_le_of_persistencePairing_eq_some`,
  `PreAbstractSimplicialComplex.exists_homogeneous_isRUDecomposition_orderedBoundaryMatrix`,
  `PreAbstractSimplicialComplex.card_eq_card_add_one_of_colLow_eq_some`,
  `PreAbstractSimplicialComplex.card_eq_card_add_one_of_persistencePairing_eq_some`: $RU$ pairing
  invariance, positive--negative disjointness, order monotonicity, and consecutive simplex
  dimensions via degree-homogeneous reduction.

## References

* Herbert Edelsbrunner, David Letscher, and Afra Zomorodian, *Topological Persistence and
  Simplification*, Discrete & Computational Geometry **28** (2002), 511--533,
  `doi:10.1007/s00454-002-2885-2`.
* David Cohen-Steiner, Herbert Edelsbrunner, and Dmitriy Morozov, *Vines and vineyards by updating
  persistence in linear time*, Proceedings of the 22nd Annual Symposium on Computational Geometry
  (2006), 119--126, `doi:10.1145/1137856.1137877`.
* Herbert Edelsbrunner and John Harer, *Computational Topology: An Introduction*, American
  Mathematical Society, 2010.
* Abigail Hickok, *Computing Persistence Diagram Bundles*, arXiv:2210.06424 (2022) (source
  licensed under CC BY 4.0).
-/

public section

universe u

namespace PreAbstractSimplicialComplex

/-! ### Compatible simplex indexings and filtration indexings -/

section CompatibleIndexings

variable {V : Type u}

/-- Any bijection `K.faces ≃ Fin n` witnesses finiteness of `K.faces`. -/
theorem finite_faces_of_equiv_fin (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) : K.faces.Finite :=
  Set.finite_coe_iff.mp (Finite.of_equiv (Fin n) idx.symm)

/-- For any bijection `idx : K.faces ≃ Fin n`, `K.faces.ncard` equals `n`. -/
theorem ncard_faces_eq_of_equiv_fin (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) : K.faces.ncard = n := by
  rw [← Nat.card_coe_set_eq, Nat.card_eq_of_equiv_fin idx]

/-- A simplex indexing `idx : K.faces ≃ Fin n` is face-compatible if proper face inclusion
`τ.1 ⊂ σ.1` implies `idx τ < idx σ`. -/
def IsFaceCompatibleIndexing (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) : Prop :=
  ∀ ⦃τ σ : K.faces⦄, τ.val ⊂ σ.val → idx τ < idx σ

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsFaceCompatibleIndexing`. -/
theorem isFaceCompatibleIndexing_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) :
    K.IsFaceCompatibleIndexing idx = (∀ ⦃τ σ : K.faces⦄, τ.val ⊂ σ.val → idx τ < idx σ) := by
  rfl

/-- Logical characterization of `PreAbstractSimplicialComplex.IsFaceCompatibleIndexing`. -/
@[simp, grind =]
theorem isFaceCompatibleIndexing_iff {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} :
    K.IsFaceCompatibleIndexing idx ↔ ∀ ⦃τ σ : K.faces⦄, τ.val ⊂ σ.val → idx τ < idx σ := by
  rfl

/-- Under a face-compatible indexing `idx`, proper face inclusion implies strict index order. -/
theorem IsFaceCompatibleIndexing.lt_of_ssubset {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} (h : K.IsFaceCompatibleIndexing idx) {τ σ : K.faces}
    (hτσ : τ.val ⊂ σ.val) : idx τ < idx σ :=
  h hτσ

private lemma exists_equiv_fin_of_injective_linearOrder {α β : Type*} [LinearOrder β] {n : ℕ}
    (e₀ : α ≃ Fin n) (g : α → β) (hg : Function.Injective g) :
    ∃ e : α ≃ Fin n, ∀ x y : α, e x < e y ↔ g x < g y := by
  classical
  let _ : Fintype α := Fintype.ofEquiv (Fin n) e₀.symm
  have hcard : Fintype.card α = n := by rw [Fintype.card_congr e₀, Fintype.card_fin]
  let S : Finset β := Finset.univ.image g
  have hS : S.card = n := by rw [Finset.card_image_of_injective _ hg, Finset.card_univ, hcard]
  let eS : α ≃ S :=
    { toFun := fun x ↦ ⟨g x, Finset.mem_image_of_mem g (Finset.mem_univ x)⟩
      invFun := fun y ↦ (Finset.mem_image.mp y.property).choose
      left_inv := fun x ↦ hg (Finset.mem_image.mp
        (Finset.mem_image_of_mem g (Finset.mem_univ x))).choose_spec.2
      right_inv := fun y ↦ Subtype.ext (Finset.mem_image.mp y.property).choose_spec.2 }
  refine ⟨eS.trans (S.orderIsoOfFin hS).symm.toEquiv, fun x y ↦ ?_⟩
  change (S.orderIsoOfFin hS).symm (eS x) < (S.orderIsoOfFin hS).symm (eS y) ↔ _
  rw [OrderIso.lt_iff_lt]
  rfl

/-- Every finite abstract simplicial precomplex `K` admits a face-compatible simplex indexing
`K.faces ≃ Fin K.faces.ncard`. -/
theorem exists_isFaceCompatibleIndexing {K : PreAbstractSimplicialComplex V}
    (hK : K.faces.Finite) :
    ∃ idx : K.faces ≃ Fin K.faces.ncard, K.IsFaceCompatibleIndexing idx := by
  let _ : Fintype K.faces := hK.fintype
  have hcard : Fintype.card K.faces = K.faces.ncard := by
    rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
  let α : K.faces ≃ Fin K.faces.ncard := Fintype.equivFinOfCardEq hcard
  obtain ⟨idx, hidx⟩ := exists_equiv_fin_of_injective_linearOrder α
    (fun σ : K.faces ↦ toLex (σ.val.card, α σ))
    (fun _ _ h ↦ α.injective (congrArg (fun x ↦ (ofLex x).2) h))
  exact ⟨idx, fun τ σ hτσ ↦ (hidx τ σ).mpr (Prod.Lex.lt_iff.mpr (Or.inl (Finset.card_lt_card hτσ)))⟩

/-- A simplex indexing `idx : K.faces ≃ Fin n` is filtration-compatible with a weight function
`w : Finset V → P` if it is face-compatible and satisfies `w τ.1 < w σ.1 → idx τ < idx σ`. -/
def IsFiltrationCompatibleIndexing (K : PreAbstractSimplicialComplex V) {P : Type*} [Preorder P]
    (w : Finset V → P) {n : ℕ} (idx : K.faces ≃ Fin n) : Prop :=
  K.IsFaceCompatibleIndexing idx ∧ ∀ ⦃τ σ : K.faces⦄, w τ.val < w σ.val → idx τ < idx σ

/-- Definitional unfolding of `PreAbstractSimplicialComplex.IsFiltrationCompatibleIndexing`. -/
theorem isFiltrationCompatibleIndexing_def (K : PreAbstractSimplicialComplex V) {P : Type*}
    [Preorder P] (w : Finset V → P) {n : ℕ} (idx : K.faces ≃ Fin n) :
    K.IsFiltrationCompatibleIndexing w idx =
      (K.IsFaceCompatibleIndexing idx ∧ ∀ ⦃τ σ : K.faces⦄, w τ.val < w σ.val → idx τ < idx σ) := by
  rfl

/-- Logical characterization of `PreAbstractSimplicialComplex.IsFiltrationCompatibleIndexing`. -/
@[simp, grind =]
theorem isFiltrationCompatibleIndexing_iff {K : PreAbstractSimplicialComplex V} {P : Type*}
    [Preorder P] {w : Finset V → P} {n : ℕ} {idx : K.faces ≃ Fin n} :
    K.IsFiltrationCompatibleIndexing w idx ↔
      K.IsFaceCompatibleIndexing idx ∧ ∀ ⦃τ σ : K.faces⦄, w τ.val < w σ.val → idx τ < idx σ := by
  rfl

/-- Every filtration-compatible simplex indexing is face-compatible. -/
theorem IsFiltrationCompatibleIndexing.isFaceCompatibleIndexing
    {K : PreAbstractSimplicialComplex V} {P : Type*} [Preorder P] {w : Finset V → P} {n : ℕ}
    {idx : K.faces ≃ Fin n} (h : K.IsFiltrationCompatibleIndexing w idx) :
    K.IsFaceCompatibleIndexing idx :=
  h.1

/-- Under a filtration-compatible indexing, `w τ.1 < w σ.1` implies `idx τ < idx σ`. -/
theorem IsFiltrationCompatibleIndexing.lt_of_weight_lt {K : PreAbstractSimplicialComplex V}
    {P : Type*} [Preorder P] {w : Finset V → P} {n : ℕ} {idx : K.faces ≃ Fin n}
    (h : K.IsFiltrationCompatibleIndexing w idx) {τ σ : K.faces} (hw : w τ.val < w σ.val) :
    idx τ < idx σ :=
  h.2 hw

/-- Over a linearly ordered parameter type `P`, a filtration-compatible indexing `idx` satisfies
`idx τ < idx σ → w τ.1 ≤ w σ.1`. -/
theorem IsFiltrationCompatibleIndexing.le_of_lt {K : PreAbstractSimplicialComplex V}
    {P : Type*} [LinearOrder P] {w : Finset V → P} {n : ℕ} {idx : K.faces ≃ Fin n}
    (h : K.IsFiltrationCompatibleIndexing w idx) {τ σ : K.faces} (hidx : idx τ < idx σ) :
    w τ.val ≤ w σ.val :=
  not_lt.mp fun hlt ↦ lt_asymm hidx (h.2 hlt)

/-- Over a linearly ordered parameter type `P`, a filtration-compatible indexing `idx` satisfies
`idx τ ≤ idx σ → w τ.1 ≤ w σ.1`. -/
theorem IsFiltrationCompatibleIndexing.le_of_le {K : PreAbstractSimplicialComplex V}
    {P : Type*} [LinearOrder P] {w : Finset V → P} {n : ℕ} {idx : K.faces ≃ Fin n}
    (h : K.IsFiltrationCompatibleIndexing w idx) {τ σ : K.faces} (hidx : idx τ ≤ idx σ) :
    w τ.val ≤ w σ.val := by
  rcases eq_or_lt_of_le hidx with heq | hlt
  · rw [idx.injective heq]
  · exact h.le_of_lt hlt

private lemma val_le_of_strictMono_fin {n : ℕ} {f : Fin n → Fin n} (hf : StrictMono f) :
    ∀ (k : ℕ) (hk : k < n), k ≤ (f ⟨k, hk⟩).val := by
  intro k
  induction k with
  | zero => intro _; exact Nat.zero_le _
  | succ k ih =>
    intro hk
    exact Nat.succ_le_of_lt
      (Nat.lt_of_le_of_lt (ih (Nat.lt_of_succ_lt hk)) (hf (Nat.lt_succ_self k)))

/-- Existence of a lexicographic filtration indexing induced by `(w, idx₀)` over a linear order
`P`. -/
theorem exists_filtrationIndexing (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx₀ : K.faces ≃ Fin n) {P : Type*} [LinearOrder P] (w : Finset V → P) :
    ∃ idx : K.faces ≃ Fin n, ∀ τ σ : K.faces,
      idx τ < idx σ ↔ w τ.val < w σ.val ∨ w τ.val = w σ.val ∧ idx₀ τ < idx₀ σ := by
  obtain ⟨idx, hidx⟩ := exists_equiv_fin_of_injective_linearOrder idx₀
    (fun σ : K.faces ↦ toLex (w σ.val, idx₀ σ))
    (fun _ _ h ↦ idx₀.injective (congrArg (fun x ↦ (ofLex x).2) h))
  exact ⟨idx, fun τ σ ↦ (hidx τ σ).trans Prod.Lex.lt_iff⟩

/-- The unique simplex indexing `K.faces ≃ Fin n` induced lexicographically by `(w, idx₀)` over a
linearly ordered parameter set `P`. -/
noncomputable def filtrationIndexing (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx₀ : K.faces ≃ Fin n) {P : Type*} [LinearOrder P] (w : Finset V → P) : K.faces ≃ Fin n :=
  Classical.choose (K.exists_filtrationIndexing idx₀ w)

/-- Definitional unfolding of `PreAbstractSimplicialComplex.filtrationIndexing`. -/
theorem filtrationIndexing_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx₀ : K.faces ≃ Fin n) {P : Type*} [LinearOrder P] (w : Finset V → P) :
    K.filtrationIndexing idx₀ w = Classical.choose (K.exists_filtrationIndexing idx₀ w) := by
  rfl

/-- Strict-order characterization of `PreAbstractSimplicialComplex.filtrationIndexing`. -/
@[simp, grind =]
theorem filtrationIndexing_lt_iff (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx₀ : K.faces ≃ Fin n) {P : Type*} [LinearOrder P] (w : Finset V → P) {τ σ : K.faces} :
    K.filtrationIndexing idx₀ w τ < K.filtrationIndexing idx₀ w σ ↔
      w τ.val < w σ.val ∨ w τ.val = w σ.val ∧ idx₀ τ < idx₀ σ :=
  Classical.choose_spec (K.exists_filtrationIndexing idx₀ w) τ σ

/-- **Uniqueness of the induced filtration indexing.** Any bijection `idx : K.faces ≃ Fin n`
sharing the lexicographic strict-order characterization equals `K.filtrationIndexing idx₀ w`. -/
theorem eq_filtrationIndexing_of_lt_iff {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx₀ idx : K.faces ≃ Fin n} {P : Type*} [LinearOrder P] {w : Finset V → P}
    (h : ∀ τ σ : K.faces, idx τ < idx σ ↔ w τ.val < w σ.val ∨ w τ.val = w σ.val ∧ idx₀ τ < idx₀ σ) :
    idx = K.filtrationIndexing idx₀ w := by
  let idxW := K.filtrationIndexing idx₀ w
  let e : Fin n ≃ Fin n := idxW.symm.trans idx
  have he_lt : ∀ i j : Fin n, e i < e j ↔ i < j := fun i j ↦ by
    change idx (idxW.symm i) < idx (idxW.symm j) ↔ i < j
    rw [h, ← K.filtrationIndexing_lt_iff idx₀ w, idxW.apply_symm_apply, idxW.apply_symm_apply]
  have he_mono : StrictMono e := fun i j hij ↦ (he_lt i j).mpr hij
  have hes_mono : StrictMono e.symm := fun i j hij ↦ by
    by_contra hge
    rcases eq_or_lt_of_le (not_lt.mp hge) with heq | hlt
    · exact ne_of_lt hij (e.symm.injective heq.symm)
    · have hlt' : e (e.symm j) < e (e.symm i) := he_mono hlt
      rw [e.apply_symm_apply, e.apply_symm_apply] at hlt'
      exact lt_asymm hij hlt'
  apply Equiv.ext; intro σ
  have he_id : ∀ i : Fin n, e i = i := fun i ↦ Fin.ext (le_antisymm
    (by simpa only [Fin.eta, Equiv.symm_apply_apply] using
      val_le_of_strictMono_fin hes_mono (e i).val (e i).isLt)
    (val_le_of_strictMono_fin he_mono i.val i.isLt))
  simpa only [e, Equiv.trans_apply, Equiv.symm_apply_apply] using he_id (idxW σ)

/-- When `idx₀` is face-compatible and `w` is face-monotone on `K`, the induced bijection
`K.filtrationIndexing idx₀ w` is filtration-compatible with `w`. -/
theorem isFiltrationCompatibleIndexing_filtrationIndexing {K : PreAbstractSimplicialComplex V}
    {n : ℕ} {idx₀ : K.faces ≃ Fin n} {P : Type*} [LinearOrder P] {w : Finset V → P}
    (h₀ : K.IsFaceCompatibleIndexing idx₀) (hw : K.IsFaceMonotone w) :
    K.IsFiltrationCompatibleIndexing w (K.filtrationIndexing idx₀ w) := by
  refine ⟨fun τ σ hτσ ↦ ?_, fun τ σ hlt ↦ (K.filtrationIndexing_lt_iff idx₀ w).mpr (Or.inl hlt)⟩
  rw [filtrationIndexing_lt_iff]
  rcases lt_or_eq_of_le (hw σ.property (K.isRelLowerSet_faces τ.property).1 hτσ.subset) with
    hlt | heq
  · exact Or.inl hlt
  · exact Or.inr ⟨heq, h₀ hτσ⟩

/-- **Initial-segment sublevel threshold characterization.** Under a filtration-compatible indexing
`idx : K.faces ≃ Fin n` over a linear order `P`, `w (idx.symm i).1 ≤ a` holds if and only if `i.1`
is strictly less than the number of indices of weight at most `a`. -/
theorem IsFiltrationCompatibleIndexing.weight_le_iff_val_lt_card
    {K : PreAbstractSimplicialComplex V} {P : Type*} [LinearOrder P] {w : Finset V → P} {n : ℕ}
    {idx : K.faces ≃ Fin n} (hidx : K.IsFiltrationCompatibleIndexing w idx) (a : P) (i : Fin n) :
    w (idx.symm i).val ≤ a ↔
      i.val < (Finset.univ.filter fun j : Fin n ↦ w (idx.symm j).val ≤ a).card := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ w (idx.symm j).val ≤ a
  have hdown : ∀ ⦃j₁ j₂ : Fin n⦄, j₁ ≤ j₂ → j₂ ∈ S → j₁ ∈ S := fun j₁ j₂ hj hj₂ ↦ by
    rw [Finset.mem_filter] at hj₂ ⊢
    exact ⟨Finset.mem_univ j₁, le_trans (hidx.le_of_le (by simpa using hj)) hj₂.2⟩
  constructor
  · intro hi
    let f : Fin (i.val + 1) → Fin n := fun k ↦
      ⟨k.val, Nat.lt_of_le_of_lt (Nat.lt_succ_iff.mp k.isLt) i.isLt⟩
    have hf_inj : Function.Injective f := fun k₁ k₂ h ↦
      Fin.ext (by simpa only [f] using congrArg Fin.val h)
    have hsub : Finset.univ.map ⟨f, hf_inj⟩ ⊆ S := by
      intro j hj
      obtain ⟨k, -, rfl⟩ := Finset.mem_map.mp hj
      exact hdown (Nat.lt_succ_iff.mp k.isLt) (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    simpa using Finset.card_le_card hsub
  · intro hlt
    by_contra hi
    have hnot : i ∉ S := fun hmem ↦ hi (Finset.mem_filter.mp hmem).2
    let toRange : S → Fin i.val := fun j ↦
      ⟨j.val.val, not_le.mp fun hge ↦ hnot (hdown hge j.property)⟩
    have hinj : Function.Injective toRange := fun j₁ j₂ h ↦
      Subtype.ext (Fin.ext (by simpa only [toRange] using congrArg Fin.val h))
    have hle : Fintype.card S ≤ Fintype.card (Fin i.val) :=
      Fintype.card_le_of_injective toRange hinj
    rw [Fintype.card_coe, Fintype.card_fin] at hle
    exact not_le_of_gt hlt hle

/-- Dual strict-threshold characterization `a < w (idx.symm i).1 ↔ m(a) ≤ i.1` under a
filtration-compatible simplex indexing over a linear order `P`. -/
theorem IsFiltrationCompatibleIndexing.lt_weight_iff_card_le_val
    {K : PreAbstractSimplicialComplex V} {P : Type*} [LinearOrder P] {w : Finset V → P} {n : ℕ}
    {idx : K.faces ≃ Fin n} (hidx : K.IsFiltrationCompatibleIndexing w idx) (a : P) (i : Fin n) :
    a < w (idx.symm i).val ↔
      (Finset.univ.filter fun j : Fin n ↦ w (idx.symm j).val ≤ a).card ≤ i.val := by
  rw [← not_le, hidx.weight_le_iff_val_lt_card a i, not_lt]

/-- For a face-monotone weight `w` into a linear order `P` and bijection `idx : K.faces ≃ Fin n`,
`(K.weightSublevel hw a).faces.ncard` equals the count of indices `j` with
`w (idx.symm j).1 ≤ a`. -/
theorem ncard_faces_weightSublevel_eq_card_filter (K : PreAbstractSimplicialComplex V)
    {P : Type*} [LinearOrder P] {w : Finset V → P} (hw : K.IsFaceMonotone w) {n : ℕ}
    (idx : K.faces ≃ Fin n) (a : P) :
    (K.weightSublevel hw a).faces.ncard =
      (Finset.univ.filter fun j : Fin n ↦ w (idx.symm j).val ≤ a).card := by
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ w (idx.symm j).val ≤ a
  let e : (K.weightSublevel hw a).faces ≃ S :=
    { toFun := fun σ ↦
        ⟨idx ⟨σ.val, (mem_weightSublevel_iff.mp σ.property).1⟩, by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
          exact (mem_weightSublevel_iff.mp σ.property).2⟩
      invFun := fun j ↦
        ⟨(idx.symm j.val).val, mem_weightSublevel_iff.mpr
          ⟨(idx.symm j.val).property, (Finset.mem_filter.mp j.property).2⟩⟩
      left_inv := fun _ ↦ Subtype.ext (by simp)
      right_inv := fun _ ↦ Subtype.ext (by simp) }
  rw [← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

end CompatibleIndexings

/-! ### Ordered $\mathbb{Z}/2\mathbb{Z}$ boundary matrix and nilpotency $D^2 = 0$ -/

section OrderedBoundaryMatrix

variable {V : Type u}

/-- The ordered $\mathbb{Z}/2\mathbb{Z}$ boundary matrix `D(K, idx)` of `K` with respect to a
simplex indexing `idx : K.faces ≃ Fin n`, having entry `1` at `(i, j)` when `idx.symm i` is a
codimension-one face of `idx.symm j` and `0` otherwise. -/
noncomputable def orderedBoundaryMatrix (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) : Matrix (Fin n) (Fin n) (ZMod 2) := by
  classical
  exact Matrix.of fun i j ↦
    if (idx.symm i).val ⊆ (idx.symm j).val ∧
        (idx.symm j).val.card = (idx.symm i).val.card + 1 then 1
    else 0

/-- Explicit `Matrix.of` presentation of `PreAbstractSimplicialComplex.orderedBoundaryMatrix` under
a decidable equality on `V`. -/
theorem orderedBoundaryMatrix_def [DecidableEq V] (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) :
    K.orderedBoundaryMatrix idx = Matrix.of fun i j ↦
      if (idx.symm i).val ⊆ (idx.symm j).val ∧
          (idx.symm j).val.card = (idx.symm i).val.card + 1 then 1
      else 0 := by
  ext i j; rw [orderedBoundaryMatrix]; simp only [Matrix.of_apply]; congr

/-- Matrix entry evaluation for `PreAbstractSimplicialComplex.orderedBoundaryMatrix` under a
decidable equality on `V`. -/
@[simp, grind =]
theorem orderedBoundaryMatrix_apply [DecidableEq V] (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) (i j : Fin n) :
    K.orderedBoundaryMatrix idx i j =
      if (idx.symm i).val ⊆ (idx.symm j).val ∧
          (idx.symm j).val.card = (idx.symm i).val.card + 1 then 1
      else 0 := by
  rw [orderedBoundaryMatrix_def, Matrix.of_apply]

/-- Characterization of unit entries `orderedBoundaryMatrix K idx i j = 1`. -/
theorem orderedBoundaryMatrix_eq_one_iff {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} {i j : Fin n} :
    K.orderedBoundaryMatrix idx i j = 1 ↔
      (idx.symm i).val ⊆ (idx.symm j).val ∧ (idx.symm j).val.card = (idx.symm i).val.card + 1 := by
  classical
  rw [orderedBoundaryMatrix_apply]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false zero_ne_one h

/-- Characterization of nonzero entries `orderedBoundaryMatrix K idx i j ≠ 0`. -/
theorem orderedBoundaryMatrix_ne_zero_iff {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} {i j : Fin n} :
    K.orderedBoundaryMatrix idx i j ≠ 0 ↔
      (idx.symm i).val ⊆ (idx.symm j).val ∧ (idx.symm j).val.card = (idx.symm i).val.card + 1 := by
  classical
  rw [orderedBoundaryMatrix_apply]
  split_ifs with h
  · exact iff_of_true one_ne_zero h
  · exact iff_of_false (not_not.mpr rfl) h

/-- Whenever `idx` is face-compatible, `K.orderedBoundaryMatrix idx` is strictly
upper-triangular. -/
theorem isStrictlyUpperTriangular_orderedBoundaryMatrix {K : PreAbstractSimplicialComplex V}
    {n : ℕ} {idx : K.faces ≃ Fin n} (hidx : K.IsFaceCompatibleIndexing idx) :
    (K.orderedBoundaryMatrix idx).IsStrictlyUpperTriangular := by
  intro i j hij
  by_contra hne
  rcases orderedBoundaryMatrix_ne_zero_iff.mp hne with ⟨hsub, hcard⟩
  have hne_set : (idx.symm i).val ≠ (idx.symm j).val := fun heq ↦ by rw [heq] at hcard; omega
  exact not_lt_of_ge hij (by simpa using hidx (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne_set⟩))

/-- **Nilpotency of the ordered simplicial boundary matrix ($D^2 = 0$).** For every simplex
indexing `idx : K.faces ≃ Fin n`,
`K.orderedBoundaryMatrix idx * K.orderedBoundaryMatrix idx = 0`. -/
@[simp]
theorem orderedBoundaryMatrix_mul_self (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) :
    K.orderedBoundaryMatrix idx * K.orderedBoundaryMatrix idx = 0 := by
  classical
  ext i k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  let σi : Finset V := (idx.symm i).val
  let σk : Finset V := (idx.symm k).val
  -- Step 1: Rewrite each product term as an indicator over codimension-1 intermediate faces.
  have hterm : ∀ j : Fin n,
      K.orderedBoundaryMatrix idx i j * K.orderedBoundaryMatrix idx j k =
        if σi ⊆ (idx.symm j).val ∧ (idx.symm j).val ⊆ σk ∧
            (idx.symm j).val.card = σi.card + 1 ∧ σk.card = (idx.symm j).val.card + 1
        then (1 : ZMod 2) else 0 := fun j ↦ by
    rw [orderedBoundaryMatrix_apply, orderedBoundaryMatrix_apply]
    split_ifs <;> simp_all [σi, σk]
  simp_rw [hterm, ← Finset.sum_filter]
  -- Step 2: When σi ⊆ σk with |σk| = |σi| + 2, exhibit the exact two intermediate faces.
  by_cases hcodim : σi ⊆ σk ∧ σk.card = σi.card + 2
  · rcases hcodim with ⟨hsub, hcard2⟩
    have hsdiff : (σk \ σi).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hcard2]; omega
    obtain ⟨u, v, huv_ne, huv⟩ := Finset.card_eq_two.mp hsdiff
    rcases Finset.mem_sdiff.mp (huv ▸ Finset.mem_insert_self u {v}) with ⟨hu_k, hu_ni⟩
    rcases Finset.mem_sdiff.mp (huv ▸ Finset.mem_insert_of_mem
      (Finset.mem_singleton_self v)) with ⟨hv_k, hv_ni⟩
    have hτ₁_mem : insert u σi ∈ K := (K.isRelLowerSet_faces (idx.symm k).property).2
      (Finset.insert_subset_iff.mpr ⟨hu_k, hsub⟩) (Finset.insert_nonempty u σi)
    have hτ₂_mem : insert v σi ∈ K := (K.isRelLowerSet_faces (idx.symm k).property).2
      (Finset.insert_subset_iff.mpr ⟨hv_k, hsub⟩) (Finset.insert_nonempty v σi)
    let j₁ : Fin n := idx ⟨insert u σi, hτ₁_mem⟩
    let j₂ : Fin n := idx ⟨insert v σi, hτ₂_mem⟩
    have hj_ne : j₁ ≠ j₂ := fun heq ↦ by
      have hτ : insert u σi = insert v σi := by
        simpa only [j₁, j₂] using congrArg Subtype.val (idx.injective heq)
      have hu_in : u ∈ insert v σi := hτ ▸ Finset.mem_insert_self u σi
      rcases Finset.mem_insert.mp hu_in with rfl | hu_σi
      · exact huv_ne rfl
      · exact hu_ni hu_σi
    have hset : (Finset.univ.filter fun j : Fin n ↦
        σi ⊆ (idx.symm j).val ∧ (idx.symm j).val ⊆ σk ∧
          (idx.symm j).val.card = σi.card + 1 ∧ σk.card = (idx.symm j).val.card + 1) =
        {j₁, j₂} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨hij, hjk, hcj, -⟩
        have hdiff1 : ((idx.symm j).val \ σi).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hij, hcj]; omega
        obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hdiff1
        have hx_in : x ∈ (idx.symm j).val \ σi := hx ▸ Finset.mem_singleton_self x
        have hx_uv : x ∈ ({u, v} : Finset V) :=
          huv ▸ Finset.sdiff_subset_sdiff hjk (Finset.Subset.refl σi) hx_in
        have hj_eq : (idx.symm j).val = insert x σi := by
          ext y; rw [Finset.mem_insert]
          refine ⟨fun hy ↦ ?_, fun h ↦ h.elim (fun hyx ↦ hyx ▸ (Finset.mem_sdiff.mp hx_in).1)
            (fun hyi ↦ hij hyi)⟩
          by_cases hyi : y ∈ σi
          · exact Or.inr hyi
          · exact Or.inl (Finset.mem_singleton.mp (hx ▸ Finset.mem_sdiff.mpr ⟨hy, hyi⟩))
        rcases Finset.mem_insert.mp hx_uv with rfl | hx_v
        · exact Or.inl (idx.symm.injective (Subtype.ext (by simpa [j₁] using hj_eq)))
        · rcases Finset.mem_singleton.mp hx_v with rfl
          exact Or.inr (idx.symm.injective (Subtype.ext (by simpa [j₂] using hj_eq)))
      · rintro (rfl | rfl)
        · simp only [j₁, Equiv.symm_apply_apply, Finset.subset_insert, true_and,
            Finset.insert_subset_iff, hu_k, hsub, Finset.card_insert_of_notMem hu_ni, hcard2]
        · simp only [j₂, Equiv.symm_apply_apply, Finset.subset_insert, true_and,
            Finset.insert_subset_iff, hv_k, hsub, Finset.card_insert_of_notMem hv_ni, hcard2]
    rw [hset, Finset.sum_pair hj_ne]; decide
  -- Step 3: Otherwise no intermediate face exists, so the filtered sum is empty.
  · convert Finset.sum_empty
    rw [Finset.filter_eq_empty_iff]
    intro j _ ⟨hij, hjk, hcj, hck⟩
    exact hcodim ⟨hij.trans hjk, by omega⟩

end OrderedBoundaryMatrix

/-! ### Canonical persistence pairing and degree-homogeneous $RU$ reduction -/

section PersistencePairing

variable {V : Type u}

/-- Canonical persistence pairing `Fin n → Option (Fin n)` of `(K, idx)`, defined as `R.colLow` for
an $RU$ decomposition of `K.orderedBoundaryMatrix idx` over `ZMod 2`. -/
noncomputable def persistencePairing (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) : Fin n → Option (Fin n) :=
  (Classical.choose (Matrix.exists_isRUDecomposition (K.orderedBoundaryMatrix idx))).colLow

/-- Definitional unfolding of `PreAbstractSimplicialComplex.persistencePairing`. -/
theorem persistencePairing_def (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) :
    K.persistencePairing idx =
      (Classical.choose (Matrix.exists_isRUDecomposition (K.orderedBoundaryMatrix idx))).colLow :=
  by rfl

/-- Pointwise evaluation of `PreAbstractSimplicialComplex.persistencePairing`. -/
theorem persistencePairing_apply (K : PreAbstractSimplicialComplex V) {n : ℕ}
    (idx : K.faces ≃ Fin n) (j : Fin n) :
    K.persistencePairing idx j =
      (Classical.choose (Matrix.exists_isRUDecomposition (K.orderedBoundaryMatrix idx))).colLow
        j := by
  rfl

end PersistencePairing

end PreAbstractSimplicialComplex

namespace Matrix

/-- **Invariance of `persistencePairing` across all $RU$ decompositions.** For any $RU$
decomposition `(R, U)` of `K.orderedBoundaryMatrix idx`, `R.colLow` equals
`K.persistencePairing idx`. -/
theorem IsRUDecomposition.colLow_eq_persistencePairing {V : Type u}
    {K : PreAbstractSimplicialComplex V} {n : ℕ} {idx : K.faces ≃ Fin n}
    {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hRU : (K.orderedBoundaryMatrix idx).IsRUDecomposition R U) :
    R.colLow = K.persistencePairing idx := by
  rw [PreAbstractSimplicialComplex.persistencePairing_def]
  obtain ⟨U₀, -, hRU₀⟩ :=
    Classical.choose_spec (Matrix.exists_isRUDecomposition (K.orderedBoundaryMatrix idx))
  exact hRU.colLow_eq hRU₀

end Matrix

namespace PreAbstractSimplicialComplex

section PairingStructure

variable {V : Type u}

/-- Symmetric form of `Matrix.IsRUDecomposition.colLow_eq_persistencePairing`. -/
theorem persistencePairing_eq_colLow {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hRU : (K.orderedBoundaryMatrix idx).IsRUDecomposition R U) :
    K.persistencePairing idx = R.colLow :=
  hRU.colLow_eq_persistencePairing.symm

/-- Injectivity of `persistencePairing` on paired death columns. -/
theorem persistencePairing_injective_of_eq_some {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} {j₁ j₂ i : Fin n}
    (h₁ : K.persistencePairing idx j₁ = some i) (h₂ : K.persistencePairing idx j₂ = some i) :
    j₁ = j₂ := by
  obtain ⟨U₀, -, hRU₀⟩ :=
    Classical.choose_spec (Matrix.exists_isRUDecomposition (K.orderedBoundaryMatrix idx))
  rw [persistencePairing_eq_colLow hRU₀] at h₁ h₂
  exact Matrix.isLowReduced_iff.mp hRU₀.isLowReduced h₁ h₂

/-- **Positive--negative index disjointness.** Whenever `K.persistencePairing idx j = some i`,
index `i` is a positive (cycle-creating) column: `K.persistencePairing idx i = none`. -/
theorem persistencePairing_eq_none_of_eq_some {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} {i j : Fin n} (h : K.persistencePairing idx j = some i) :
    K.persistencePairing idx i = none := by
  obtain ⟨U₀, -, hRU₀⟩ :=
    Classical.choose_spec (Matrix.exists_isRUDecomposition (K.orderedBoundaryMatrix idx))
  rw [persistencePairing_eq_colLow hRU₀] at h ⊢
  exact hRU₀.colLow_eq_none_of_colLow_eq_some (K.orderedBoundaryMatrix_mul_self idx) h

/-- Under a face-compatible simplex indexing `idx`, every persistence pair `(i, j)` with
`K.persistencePairing idx j = some i` satisfies `i < j`. -/
theorem persistencePairing_lt {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} (hidx : K.IsFaceCompatibleIndexing idx) {i j : Fin n}
    (h : K.persistencePairing idx j = some i) : i < j := by
  obtain ⟨U₀, -, hRU₀⟩ :=
    Classical.choose_spec (Matrix.exists_isRUDecomposition (K.orderedBoundaryMatrix idx))
  rw [persistencePairing_eq_colLow hRU₀] at h
  exact hRU₀.colLow_lt (isStrictlyUpperTriangular_orderedBoundaryMatrix hidx) h

/-- Under a filtration-compatible simplex indexing over a linear order `P`, every persistence pair
`(i, j)` with `K.persistencePairing idx j = some i` satisfies
`w (idx.symm i).1 ≤ w (idx.symm j).1`. -/
theorem weight_le_of_persistencePairing_eq_some {K : PreAbstractSimplicialComplex V}
    {P : Type*} [LinearOrder P] {w : Finset V → P} {n : ℕ} {idx : K.faces ≃ Fin n}
    (hidx : K.IsFiltrationCompatibleIndexing w idx) {i j : Fin n}
    (h : K.persistencePairing idx j = some i) :
    w (idx.symm i).val ≤ w (idx.symm j).val :=
  hidx.le_of_lt (by simpa using persistencePairing_lt hidx.isFaceCompatibleIndexing h)

private def IsCodimOneHomogeneous {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (idx : K.faces ≃ Fin n) (B : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ r c : Fin n, B r c ≠ 0 → (idx.symm c).val.card = (idx.symm r).val.card + 1

private def IsDegZeroHomogeneous {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (idx : K.faces ≃ Fin n) (W : Matrix (Fin n) (Fin n) (ZMod 2)) : Prop :=
  ∀ r c : Fin n, W r c ≠ 0 → (idx.symm r).val.card = (idx.symm c).val.card

private def IsPrefixReduced {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2)) (m : ℕ) : Prop :=
  ∀ ⦃j₁ j₂ i : Fin n⦄, j₁.val < m → j₂.val < m → R.colLow j₁ = some i → R.colLow j₂ = some i →
    j₁ = j₂

private noncomputable def pivotHeight {n : ℕ} (R : Matrix (Fin n) (Fin n) (ZMod 2))
    (j : Fin n) : ℕ :=
  match R.colLow j with
  | none => 0
  | some i => i.val + 1

private lemma isDegZeroHomogeneous_one {K : PreAbstractSimplicialComplex V} {n : ℕ}
    (idx : K.faces ≃ Fin n) :
    IsDegZeroHomogeneous idx (1 : Matrix (Fin n) (Fin n) (ZMod 2)) := fun r c hne ↦ by
  have hrc : r = c := by by_contra h; exact hne (Matrix.one_apply_ne h)
  rw [hrc]

private lemma isDegZeroHomogeneous_mul {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} {W₁ W₂ : Matrix (Fin n) (Fin n) (ZMod 2)}
    (h₁ : IsDegZeroHomogeneous idx W₁) (h₂ : IsDegZeroHomogeneous idx W₂) :
    IsDegZeroHomogeneous idx (W₁ * W₂) := fun r c hne ↦ by
  rw [Matrix.mul_apply] at hne
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (h₁ r s (left_ne_zero_of_mul hs)).trans (h₂ s c (right_ne_zero_of_mul hs))

private lemma isCodimOneHomogeneous_mul {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} {B W : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hB : IsCodimOneHomogeneous idx B) (hW : IsDegZeroHomogeneous idx W) :
    IsCodimOneHomogeneous idx (B * W) := fun r c hne ↦ by
  rw [Matrix.mul_apply] at hne
  obtain ⟨s, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact (hW s c (right_ne_zero_of_mul hs)).symm.trans (hB r s (left_ne_zero_of_mul hs))

private lemma isDegZeroHomogeneous_inv {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} {W : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hW_uni : W.IsUpperUnitriangular) (hW_hom : IsDegZeroHomogeneous idx W) :
    IsDegZeroHomogeneous idx W⁻¹ := by
  have hWinv_uni : W⁻¹.IsUpperUnitriangular := hW_uni.inv
  have hmul : W * W⁻¹ = 1 := W.mul_nonsing_inv ((Matrix.isUnit_iff_isUnit_det W).mp hW_uni.isUnit)
  suffices ∀ d : ℕ, ∀ r c : Fin n, c.val - r.val = d → W⁻¹ r c ≠ 0 →
      (idx.symm r).val.card = (idx.symm c).val.card from
    fun r c hne ↦ this (c.val - r.val) r c rfl hne
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro r c hd hne
    rcases le_or_gt c r with hle | hlt
    · rcases eq_or_lt_of_le hle with rfl | hlt'
      · rfl
      · exact absurd (hWinv_uni.isUpperTriangular hlt') hne
    · have h0 : (W * W⁻¹) r c = 0 := by rw [hmul, Matrix.one_apply_ne (ne_of_lt hlt)]
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ r),
        hW_uni.apply_diag r, one_mul] at h0
      have hsum_ne : ∑ s ∈ Finset.univ.erase r, W r s * W⁻¹ s c ≠ 0 := fun hsum0 ↦ by
        rw [hsum0, add_zero] at h0; exact hne h0
      obtain ⟨s, hs_mem, hs_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
      have hsr_ne : s ≠ r := (Finset.mem_erase.mp hs_mem).1
      have hWrs : W r s ≠ 0 := left_ne_zero_of_mul hs_ne
      have hWinv_sc : W⁻¹ s c ≠ 0 := right_ne_zero_of_mul hs_ne
      have hrs_lt : r < s := lt_of_le_of_ne
        (not_lt.mp fun hgt ↦ hWrs (hW_uni.isUpperTriangular hgt)) hsr_ne.symm
      have hsc_le : s ≤ c := not_lt.mp fun hgt ↦ hWinv_sc (hWinv_uni.isUpperTriangular hgt)
      have hd_lt : c.val - s.val < d := by
        have : r.val < s.val := hrs_lt
        have : s.val ≤ c.val := hsc_le
        omega
      exact (hW_hom r s hWrs).trans (ih (c.val - s.val) hd_lt s c rfl hWinv_sc)

private lemma single_step_homogeneous_reduce {K : PreAbstractSimplicialComplex V} {n m : ℕ}
    (idx : K.faces ≃ Fin n) (hm : m + 1 ≤ n) :
    ∀ (k : ℕ) (B : Matrix (Fin n) (Fin n) (ZMod 2)),
      pivotHeight B ⟨m, hm⟩ = k → IsCodimOneHomogeneous idx B → IsPrefixReduced B m →
      ∃ W : Matrix (Fin n) (Fin n) (ZMod 2),
        W.IsUpperUnitriangular ∧ IsDegZeroHomogeneous idx W ∧
        IsPrefixReduced (B * W) (m + 1) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro B hk hB_hom hB_red
    let colM : Fin n := ⟨m, hm⟩
    cases hlowM : B.colLow colM with
    | none =>
      refine ⟨1, Matrix.isUpperUnitriangular_one, isDegZeroHomogeneous_one idx, ?_⟩
      rw [Matrix.mul_one]
      intro j₁ j₂ i hj₁ hj₂ h₁ h₂
      have hj₁_ne : j₁ ≠ colM := fun heq ↦ by rw [heq, hlowM] at h₁; cases h₁
      have hj₂_ne : j₂ ≠ colM := fun heq ↦ by rw [heq, hlowM] at h₂; cases h₂
      exact hB_red (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁) (Fin.val_ne_of_ne hj₁_ne))
        (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂) (Fin.val_ne_of_ne hj₂_ne)) h₁ h₂
    | some i =>
      classical
      by_cases hcoll : ∃ s : Fin n, s.val < m ∧ B.colLow s = some i
      · obtain ⟨s, hs_lt, hs_low⟩ := hcoll
        -- Step 1: Form the degree-homogeneous column operation E = 1 + single s colM α.
        have hs_colM : s < colM := hs_lt
        have hBs_ne : B i s ≠ 0 := (Matrix.colLow_eq_some_iff.mp hs_low).1
        have hBm_ne : B i colM ≠ 0 := (Matrix.colLow_eq_some_iff.mp hlowM).1
        let α : ZMod 2 := -(B i s)⁻¹ * B i colM
        let E : Matrix (Fin n) (Fin n) (ZMod 2) := 1 + Matrix.single s colM α
        have hE_uni : E.IsUpperUnitriangular := by
          rw [← Matrix.isStrictlyUpperTriangular_sub_one_iff_isUpperUnitriangular]
          change ((1 + Matrix.single s colM α) - 1).IsStrictlyUpperTriangular
          rw [add_sub_cancel_left]
          exact Matrix.strictBlockTriangular_single (b := id) hs_colM α
        have hE_hom : IsDegZeroHomogeneous idx E := fun r c hne ↦ by
          change (1 + Matrix.single s colM α : Matrix _ _ _) r c ≠ 0 at hne
          rw [Matrix.add_apply] at hne
          by_cases hrc : r = c
          · rw [hrc]
          · rw [Matrix.one_apply_ne hrc, zero_add] at hne
            have hsingle : s = r ∧ colM = c := by
              by_contra hnot
              exact hne (Matrix.single_apply_of_ne s colM α r c hnot)
            rw [← hsingle.1, ← hsingle.2]
            exact (hB_hom i s hBs_ne).trans (hB_hom i colM hBm_ne).symm
        -- Step 2: Columns j ≠ colM are unchanged, so prefix reduction holds on [0, m).
        have hBE_other : ∀ r j : Fin n, j ≠ colM → (B * E) r j = B r j := fun r j hj ↦ by
          change (B * (1 + Matrix.single s colM α)) r j = B r j
          rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply]
          have hzero : ∑ l : Fin n, B r l * Matrix.single s colM α l j = 0 :=
            Finset.sum_eq_zero fun l _ ↦ by
              rw [Matrix.single_apply_of_ne s colM α l j fun h ↦ hj h.2.symm, mul_zero]
          rw [hzero, add_zero]
        have hBE_prefix : IsPrefixReduced (B * E) m := by
          intro j₁ j₂ r₀ hj₁ hj₂ h₁ h₂
          have hj₁_ne : j₁ ≠ colM := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hj₁
          have hj₂_ne : j₂ ≠ colM := fun heq ↦ by subst heq; exact Nat.lt_irrefl m hj₂
          have hc₁ : (B * E).colLow j₁ = B.colLow j₁ := by
            simp only [Matrix.colLow_apply]; congr 1; ext r; exact hBE_other r j₁ hj₁_ne
          have hc₂ : (B * E).colLow j₂ = B.colLow j₂ := by
            simp only [Matrix.colLow_apply]; congr 1; ext r; exact hBE_other r j₂ hj₂_ne
          exact hB_red hj₁ hj₂ (hc₁ ▸ h₁) (hc₂ ▸ h₂)
        -- Step 3: Entry (i, colM) and all rows below it vanish in B * E, dropping pivotHeight.
        have hBE_ge_zero : ∀ r : Fin n, i ≤ r → (B * E) r colM = 0 := fun r hir ↦ by
          have happ : (B * E) r colM = B r colM + B r s * α := by
            change (B * (1 + Matrix.single s colM α)) r colM = _
            rw [Matrix.mul_add, Matrix.mul_one, Matrix.add_apply, Matrix.mul_apply,
              Finset.sum_eq_single s]
            · simp
            · intro l _ hls
              rw [Matrix.single_apply_of_ne s colM α l colM fun h ↦ hls h.1.symm, mul_zero]
            · exact fun hs_mem ↦ absurd (Finset.mem_univ s) hs_mem
          rw [happ]
          rcases eq_or_lt_of_le hir with rfl | hlt
          · simp only [α]
            calc
              B i colM + B i s * (-(B i s)⁻¹ * B i colM)
                  = B i colM - B i s * (B i s)⁻¹ * B i colM := by ring
              _ = B i colM - 1 * B i colM := by rw [mul_inv_cancel₀ hBs_ne]
              _ = 0 := by ring
          · rw [(Matrix.colLow_eq_some_iff.mp hlowM).2 r hlt,
              (Matrix.colLow_eq_some_iff.mp hs_low).2 r hlt, zero_mul, add_zero]
        have hk_eq : k = i.val + 1 := by
          rw [← hk]; dsimp [pivotHeight]; change B.colLow colM = some i at hlowM; rw [hlowM]
        have hheight_lt : pivotHeight (B * E) colM < k := by
          rw [hk_eq]; dsimp [pivotHeight]
          cases hlow' : (B * E).colLow colM with
          | none => exact Nat.succ_pos i.val
          | some i' =>
            exact Nat.succ_lt_succ (not_le.mp fun hge ↦
              (Matrix.colLow_eq_some_iff.mp hlow').1 (hBE_ge_zero i' hge))
        -- Step 4: Recurse on the strictly smaller pivotHeight and compose W = E * W'.
        obtain ⟨W', hW'_uni, hW'_hom, hW'_red⟩ :=
          ih _ hheight_lt (B * E) rfl (isCodimOneHomogeneous_mul hB_hom hE_hom) hBE_prefix
        exact ⟨E * W', hE_uni.mul hW'_uni, isDegZeroHomogeneous_mul hE_hom hW'_hom,
          by rwa [← Matrix.mul_assoc]⟩
      -- No collision in column m: B is already reduced on [0, m + 1).
      · refine ⟨1, Matrix.isUpperUnitriangular_one, isDegZeroHomogeneous_one idx, ?_⟩
        rw [Matrix.mul_one]
        intro j₁ j₂ r₀ hj₁ hj₂ h₁ h₂
        by_cases hj₁M : j₁ = colM
        · by_cases hj₂M : j₂ = colM
          · exact hj₁M.trans hj₂M.symm
          · subst hj₁M
            have hr₀ : r₀ = i := Option.some.inj (h₁.symm.trans hlowM); subst hr₀
            exact absurd ⟨j₂, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂)
              (Fin.val_ne_of_ne hj₂M), h₂⟩ hcoll
        · by_cases hj₂M : j₂ = colM
          · subst hj₂M
            have hr₀ : r₀ = i := Option.some.inj (h₂.symm.trans hlowM); subst hr₀
            exact absurd ⟨j₁, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁)
              (Fin.val_ne_of_ne hj₁M), h₁⟩ hcoll
          · exact hB_red (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₁) (Fin.val_ne_of_ne hj₁M))
              (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hj₂) (Fin.val_ne_of_ne hj₂M)) h₁ h₂

/-- **Existence of a degree-homogeneous $RU$ decomposition of `orderedBoundaryMatrix`.** For every
simplex indexing `idx : K.faces ≃ Fin n`, `K.orderedBoundaryMatrix idx` admits an $RU$
decomposition `(R, U)` with `U` unit upper-triangular such that `R` is supported on codimension-one
index pairs (`R r c ≠ 0 → card c = card r + 1`) and both `U` and `U⁻¹` preserve simplex
cardinality (`card r = card c`). -/
theorem exists_homogeneous_isRUDecomposition_orderedBoundaryMatrix
    (K : PreAbstractSimplicialComplex V) {n : ℕ} (idx : K.faces ≃ Fin n) :
    ∃ R U : Matrix (Fin n) (Fin n) (ZMod 2),
      U.IsUpperUnitriangular ∧
      (K.orderedBoundaryMatrix idx).IsRUDecomposition R U ∧
      (∀ r c : Fin n, R r c ≠ 0 → (idx.symm c).val.card = (idx.symm r).val.card + 1) ∧
      (∀ r c : Fin n, U r c ≠ 0 → (idx.symm r).val.card = (idx.symm c).val.card) ∧
      (∀ r c : Fin n, U⁻¹ r c ≠ 0 → (idx.symm r).val.card = (idx.symm c).val.card) := by
  let D := K.orderedBoundaryMatrix idx
  have hD_hom : IsCodimOneHomogeneous idx D := fun r c hne ↦
    (orderedBoundaryMatrix_ne_zero_iff.mp hne).2
  have hprefix : ∀ m : ℕ, m ≤ n →
      ∃ V₀ : Matrix (Fin n) (Fin n) (ZMod 2),
        V₀.IsUpperUnitriangular ∧ IsDegZeroHomogeneous idx V₀ ∧ IsPrefixReduced (D * V₀) m := by
    intro m
    induction m with
    | zero =>
      exact fun _ ↦ ⟨1, Matrix.isUpperUnitriangular_one, isDegZeroHomogeneous_one idx,
        fun j₁ _ _ hj₁ ↦ absurd hj₁ (Nat.not_lt_zero j₁.val)⟩
    | succ m ih =>
      intro hm
      obtain ⟨V₀, hV₀_uni, hV₀_hom, hV₀_red⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨W, hW_uni, hW_hom, hW_red⟩ :=
        single_step_homogeneous_reduce idx hm _ (D * V₀) rfl
          (isCodimOneHomogeneous_mul hD_hom hV₀_hom) hV₀_red
      exact ⟨V₀ * W, hV₀_uni.mul hW_uni, isDegZeroHomogeneous_mul hV₀_hom hW_hom,
        by rwa [← Matrix.mul_assoc]⟩
  obtain ⟨V₀, hV₀_uni, hV₀_hom, hV₀_red⟩ := hprefix n le_rfl
  let R : Matrix (Fin n) (Fin n) (ZMod 2) := D * V₀
  let U : Matrix (Fin n) (Fin n) (ZMod 2) := V₀⁻¹
  have hU_uni : U.IsUpperUnitriangular := hV₀_uni.inv
  have hR_red : R.IsLowReduced :=
    Matrix.isLowReduced_iff.mpr fun j₁ j₂ i h₁ h₂ ↦ hV₀_red j₁.isLt j₂.isLt h₁ h₂
  have hV₀_det : IsUnit V₀.det := (Matrix.isUnit_iff_isUnit_det V₀).mp hV₀_uni.isUnit
  have hRU_eq : D = R * U := by
    dsimp [R, U]; rw [Matrix.mul_assoc, V₀.mul_nonsing_inv hV₀_det, Matrix.mul_one]
  have hRU : D.IsRUDecomposition R U :=
    Matrix.isRUDecomposition_iff.mpr ⟨hR_red, hU_uni.isUpperTriangular, hU_uni.isUnit, hRU_eq⟩
  have hUinv_eq : U⁻¹ = V₀ := Matrix.nonsing_inv_nonsing_inv V₀ hV₀_det
  refine ⟨R, U, hU_uni, hRU, isCodimOneHomogeneous_mul hD_hom hV₀_hom,
    isDegZeroHomogeneous_inv hV₀_uni hV₀_hom, ?_⟩
  rw [hUinv_eq]
  exact hV₀_hom

/-- **Consecutive simplex dimensions for $RU$ pivot pairs.** In any $RU$ decomposition `(R, U)` of
`K.orderedBoundaryMatrix idx`, `R.colLow j = some i` implies
`(idx.symm j).1.card = (idx.symm i).1.card + 1`. -/
theorem card_eq_card_add_one_of_colLow_eq_some {K : PreAbstractSimplicialComplex V} {n : ℕ}
    {idx : K.faces ≃ Fin n} {R U : Matrix (Fin n) (Fin n) (ZMod 2)}
    (hRU : (K.orderedBoundaryMatrix idx).IsRUDecomposition R U) {i j : Fin n}
    (hlow : R.colLow j = some i) :
    (idx.symm j).val.card = (idx.symm i).val.card + 1 := by
  obtain ⟨R₀, U₀, -, hRU₀, hR₀_hom, -, -⟩ :=
    K.exists_homogeneous_isRUDecomposition_orderedBoundaryMatrix idx
  have hlow₀ : R₀.colLow j = some i := by rwa [hRU₀.colLow_eq hRU]
  exact hR₀_hom i j (Matrix.colLow_eq_some_iff.mp hlow₀).1

/-- **Consecutive simplex dimensions for `persistencePairing`.** Whenever
`K.persistencePairing idx j = some i`, `(idx.symm j).1.card = (idx.symm i).1.card + 1`. -/
theorem card_eq_card_add_one_of_persistencePairing_eq_some {K : PreAbstractSimplicialComplex V}
    {n : ℕ} {idx : K.faces ≃ Fin n} {i j : Fin n} (h : K.persistencePairing idx j = some i) :
    (idx.symm j).val.card = (idx.symm i).val.card + 1 := by
  obtain ⟨U₀, -, hRU₀⟩ :=
    Classical.choose_spec (Matrix.exists_isRUDecomposition (K.orderedBoundaryMatrix idx))
  rw [persistencePairing_eq_colLow hRU₀] at h
  exact card_eq_card_add_one_of_colLow_eq_some hRU₀ h

end PairingStructure

end PreAbstractSimplicialComplex

end

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePolytope.Ehrhart
public import PaperLib.Combinatorics.Matroid.BasePolytope
public import PaperLib.Combinatorics.Matroid.Connectivity

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Edmonds' Base Polytope Theorem, Root Slices, and Matroid Ehrhart Positivity

This module develops Edmonds' linear inequality description of matroid base polytopes
`Matroid.basePolytope` over finite ambient types, hypersimplices, affine dimension and strict
root-slice balls for connected matroids, and the Ehrhart counting function, Ehrhart polynomial, and
Ehrhart positivity for matroids together with exact bridges to
`PaperLib.Combinatorics.LatticePolytope.Ehrhart` and structural invariance under isomorphisms,
loops, coloops, and direct-sum separators.

## Main declarations

- `Matroid.baseIndicator`, `Matroid.hypersimplex`: basis indicator vectors and the
  `(r, α)`-hypersimplex, with API bridging `baseIndicator` to `Matroid.basePolytope`.
- `Matroid.mem_basePolytope_iff`, `Matroid.basePolytope_unifOn_eq`,
  `Matroid.basePolytope_unif_eq_hypersimplex`: Edmonds' base polytope theorem and uniform matroid
  base polytopes.
- `Matroid.basePolytopeDim`, `Matroid.basePolytopeDim_eq_affineDim`,
  `Matroid.basePolytopeDim_eq_card_sub_one_of_connected`,
  `Matroid.exists_mem_basePolytope_strict_slice`: affine dimension (identified definitionally with
  `LatticePolytope.affineDim M.basePolytope`) and strict root-slice balls for connected matroids.
- `Matroid.ehrhartCount`, `Matroid.ehrhartCount_eq_ehrCount`,
  `Matroid.ehrhartCount_eq_card_rankIneq`, `Matroid.ehrhartCount_zero`, `Matroid.IsEhrhartPoly`,
  `Matroid.IsEhrhartPoly.unique`, `Matroid.not_isEhrhartPoly_zero`, `Matroid.IsEhrhartPositive`,
  `Matroid.IsEhrhartPositive.hasEhrhartRationalSeries`: Ehrhart counting, exact bridge to
  `LatticePolytope.ehrCount`, integer rank-inequality description, polynomial uniqueness, negative
  witness, Ehrhart positivity, and rationality bridge to
  `LatticePolytope.HasEhrhartRationalSeries`.
- `Matroid.Iso.ehrhartCount_eq`, `Matroid.Iso.basePolytopeDim_eq`,
  `Matroid.Iso.isEhrhartPositive_iff`, `Matroid.ehrhartCount_delete_coloop`,
  `Matroid.basePolytopeDim_delete_coloop`, `Matroid.isEhrhartPositive_delete_coloop_iff`,
  `Matroid.ehrhartCount_delete_loop`, `Matroid.basePolytopeDim_delete_loop`,
  `Matroid.isEhrhartPositive_delete_loop_iff`, `Matroid.ehrhartCount_of_isSeparator`,
  `Matroid.basePolytopeDim_of_isSeparator`, `Matroid.IsEhrhartPositive.of_isSeparator`: structural
  invariance under isomorphisms, coloop/loop deletions, and direct-sum separators.
- `Matroid.isEhrhartPositive_of_rank_eq_zero`, `Matroid.isEhrhartPositive_of_rank_eq_ground`,
  `Matroid.isEhrhartPositive_unifOn_one`, `Matroid.isEhrhartPositive_unifOn_sub_one`,
  `Matroid.exists_isEhrhartPositive`: boundary-rank and uniform base cases and `[Nontrivial]`
  positive witness.

## References

* Neil J. Y. Fan, Yao Li, *On the Ehrhart Polynomial of Schubert Matroids*, arXiv:2110.11549
  (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

open Set Function Polynomial
open scoped Pointwise

namespace Matroid

/-! ### 1. Base Indicator and Hypersimplex -/

section BaseIndicatorAndHypersimplex

variable {α : Type*} {M : Matroid α} {B : Set α}

/-- Indicator vector `e_B : α → ℝ` of a subset `B : Set α`, taking value `1` on `B` and `0` outside
`B`. -/
noncomputable def baseIndicator (B : Set α) : α → ℝ := Set.indicator B 1

/-- Unfolded definition of `Matroid.baseIndicator`. -/
lemma baseIndicator_def (B : Set α) : baseIndicator B = Set.indicator B 1 := rfl

@[simp, grind =] lemma baseIndicator_apply_of_mem {i : α} (hi : i ∈ B) : baseIndicator B i = 1 := by
  classical simp [baseIndicator_def, hi]

@[simp, grind =] lemma baseIndicator_apply_of_notMem {i : α} (hi : i ∉ B) :
    baseIndicator B i = 0 := by
  classical simp [baseIndicator_def, hi]

@[simp] lemma baseIndicator_nonneg (B : Set α) (i : α) : 0 ≤ baseIndicator B i := by
  by_cases hi : i ∈ B <;> simp [hi]

@[simp] lemma baseIndicator_le_one (B : Set α) (i : α) : baseIndicator B i ≤ 1 := by
  by_cases hi : i ∈ B <;> simp [hi]

/-- Summing `baseIndicator B` over a `Finset` `S` gives `(B ∩ S).ncard`. -/
lemma sum_baseIndicator_finset (B : Set α) (S : Finset α) :
    ∑ i ∈ S, baseIndicator B i = ((B ∩ (S : Set α)).ncard : ℝ) :=
  sum_indicator_eq_ncard_inter S B

@[simp] lemma sum_baseIndicator [Fintype α] (B : Set α) :
    ∑ i : α, baseIndicator B i = (B.ncard : ℝ) := by
  simpa [Set.inter_univ] using sum_baseIndicator_finset B Finset.univ

/-- Every basis indicator vector of `M` belongs to `M.basePolytope`. -/
lemma baseIndicator_mem_basePolytope (hB : M.IsBase B) : baseIndicator B ∈ M.basePolytope :=
  indicator_mem_basePolytope hB

/-- The `(r, α)`-hypersimplex `Δ(r, α) = {x ∈ [0, 1]^α : ∑ i, x i = r}`. -/
def hypersimplex (α : Type*) [Fintype α] (r : ℕ) : Set (α → ℝ) :=
  {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ ∑ i, x i = (r : ℝ)}

/-- Unfolded definition of `Matroid.hypersimplex`. -/
lemma hypersimplex_def (α : Type*) [Fintype α] (r : ℕ) :
    hypersimplex α r = {x | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ ∑ i, x i = (r : ℝ)} := rfl

@[simp, grind =] lemma mem_hypersimplex_iff [Fintype α] {r : ℕ} {x : α → ℝ} :
    x ∈ hypersimplex α r ↔ (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ ∑ i, x i = (r : ℝ) := Iff.rfl

end BaseIndicatorAndHypersimplex

/-! ### 2. Edmonds' Base Polytope Characterization -/

section Edmonds

variable {α : Type*} {M : Matroid α}

private lemma indep_isBase_of_ncard_eq_rank [Finite α] {I : Set α} (hI : M.Indep I)
    (hcard : I.ncard = M.rank) : M.IsBase I := by
  obtain ⟨B, hB, hIB⟩ := hI.exists_isBase_superset
  exact eq_of_subset_of_ncard_le hIB (by rw [hcard, hB.ncard_eq_rank]) (Set.toFinite B) ▸ hB

private lemma exists_greedy_base_prefix (M : Matroid α) {n : ℕ} (e : Fin n ≃ α) :
    ∃ B : Set α, M.IsBase B ∧
      ∀ k : Fin n,
        (B ∩ {a | ∃ j : Fin n, j ≤ k ∧ e j = a}).ncard =
          M.rk {a | ∃ j : Fin n, j ≤ k ∧ e j = a} := by
  let P : ℕ → Set α := fun m ↦ {a | ∃ j : Fin n, j.val < m ∧ e j = a}
  have hPsucc : ∀ k : Fin n, P (k.val + 1) = insert (e k) (P k.val) := fun k ↦ by
    ext a; simp only [P, mem_ofPred_eq, mem_insert_iff]
    exact ⟨fun ⟨j, hj, h⟩ ↦ (Nat.lt_succ_iff_lt_or_eq.mp hj).elim (fun l ↦ Or.inr ⟨j, l, h⟩)
      (fun eq ↦ Or.inl (h.symm.trans (congr_arg e (Fin.ext eq)))),
      fun h ↦ h.elim (fun eq ↦ ⟨k, Nat.lt_succ_self _, eq.symm⟩)
        fun ⟨j, hj, eq⟩ ↦ ⟨j, Nat.lt_succ_of_lt hj, eq⟩⟩
  have hrec : ∀ m ≤ n, ∃ I : Set α, M.IsBasis I (P m ∩ M.E) ∧
      ∀ k : Fin n, k.val < m → M.IsBasis (I ∩ P (k.val + 1)) (P (k.val + 1) ∩ M.E) := by
    intro m hm; induction m with
    | zero =>
      refine ⟨∅, ?_, fun _ hk ↦ by omega⟩
      rw [show P 0 = ∅ by ext a; simp [P], empty_inter]
      exact M.empty_indep.isBasis_of_subset_of_subset_closure (empty_subset _) (empty_subset _)
    | succ m ih =>
      obtain ⟨I, hI, hIpref⟩ := ih (Nat.le_of_succ_le hm)
      let k₀ : Fin n := ⟨m, hm⟩
      have hPm1 : P (m + 1) = insert (e k₀) (P m) := hPsucc k₀
      by_cases hadd : e k₀ ∈ M.E ∧ e k₀ ∉ M.closure (P m)
      · have heI : e k₀ ∉ M.closure I := by
          rw [hI.closure_eq_closure, closure_inter_ground]; exact hadd.2
        have hind : M.Indep (insert (e k₀) I) :=
          hI.indep.insert_indep_iff.mpr (Or.inl ⟨hadd.1, heI⟩)
        have hbas : M.IsBasis (insert (e k₀) I) (P (m + 1) ∩ M.E) :=
          hind.isBasis_of_subset_of_subset_closure
            (hPm1 ▸ insert_subset ⟨mem_insert _ _, hadd.1⟩
              (hI.subset.trans (inter_subset_inter_left M.E (subset_insert _ _))))
            fun x ⟨hx, hxE⟩ ↦ (mem_insert_iff.mp (hPm1 ▸ hx)).elim
              (fun h : x = e k₀ ↦ h ▸ M.subset_closure _ hind.subset_ground (mem_insert _ _))
              (fun hxP ↦ M.closure_mono (subset_insert _ _) (hI.subset_closure ⟨hxP, hxE⟩))
        refine ⟨insert (e k₀) I, hbas, fun k hk ↦ ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
        · have hnot : e k₀ ∉ P (k.val + 1) := fun ⟨j, hj, hje⟩ ↦ by
            have : j.val = m := congr_arg Fin.val (e.injective hje); omega
          have hinter : insert (e k₀) I ∩ P (k.val + 1) = I ∩ P (k.val + 1) := by
            ext a; simp only [mem_inter_iff, mem_insert_iff]
            exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1.resolve_left (fun h ↦ hnot (h ▸ h2)), h2⟩,
              fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, h2⟩⟩
          exact hinter ▸ hIpref k hlt
        · have hk0 : k = k₀ := Fin.ext heq
          subst hk0
          exact (inter_eq_self_of_subset_left (hbas.subset.trans inter_subset_left)).symm ▸ hbas
      · have hbas : M.IsBasis I (P (m + 1) ∩ M.E) :=
          hI.indep.isBasis_of_subset_of_subset_closure
            (hI.subset.trans (hPm1 ▸ inter_subset_inter_left M.E (subset_insert _ _)))
            fun x ⟨hx, hxE⟩ ↦ (mem_insert_iff.mp (hPm1 ▸ hx)).elim
              (fun h ↦ by
                subst h; have hmem : e k₀ ∈ M.closure (P m) := by_contra fun hn ↦ hadd ⟨hxE, hn⟩
                rwa [hI.closure_eq_closure, closure_inter_ground])
              (fun hxP ↦ hI.subset_closure ⟨hxP, hxE⟩)
        refine ⟨I, hbas, fun k hk ↦ (Nat.lt_succ_iff_lt_or_eq.mp hk).elim (hIpref k) fun heq ↦ ?_⟩
        have hk0 : k = k₀ := Fin.ext heq; subst hk0
        exact (inter_eq_self_of_subset_left (hbas.subset.trans inter_subset_left)).symm ▸ hbas
  obtain ⟨B, hB, hBpref⟩ := hrec n le_rfl
  rw [show P n = Set.univ by
    ext a; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨e.symm a, (e.symm a).isLt, e.apply_symm_apply a⟩⟩,
    univ_inter] at hB
  refine ⟨B, isBasis_ground_iff.mp hB, fun k ↦ ?_⟩
  rw [show {a | ∃ j : Fin n, j ≤ k ∧ e j = a} = P (k.val + 1) by
    ext a; simp only [P, mem_ofPred_eq, Fin.le_def, Nat.lt_succ_iff],
    ← rk_inter_ground, ← (hBpref k k.isLt).rk_eq_ncard]

private lemma abel_sum_fin {m : ℕ} (w y : Fin (m + 1) → ℝ) :
    ∑ j : Fin (m + 1), w j * y j =
      w (Fin.last m) * ∑ j : Fin (m + 1), y j +
        ∑ k : Fin m, (w k.castSucc - w k.succ) * ∑ j : Fin (m + 1) with j ≤ k.castSucc, y j := by
  have htele : ∀ j : Fin (m + 1),
      w j = w (Fin.last m) + ∑ k : Fin m with j ≤ k.castSucc, (w k.castSucc - w k.succ) := fun j ↦
    let rec go : ∀ d (jd : Fin (m + 1)), jd.val + d = m →
        w jd = w (Fin.last m) + ∑ k : Fin m with jd ≤ k.castSucc, (w k.castSucc - w k.succ)
      | 0, jd, hjd => by
        have hlast : jd = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        subst hlast
        rw [show Finset.univ.filter (fun k : Fin m ↦ Fin.last m ≤ k.castSucc) = ∅ by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, Fin.le_def, Fin.val_last, Fin.val_castSucc]; omega, Finset.sum_empty,
          add_zero]
      | d + 1, jd, hjd => by
        let k₀ : Fin m := ⟨jd.val, by omega⟩
        have ih' := go d k₀.succ (by simp [k₀]; omega)
        rw [show Finset.univ.filter (fun k : Fin m ↦ jd ≤ k.castSucc) =
            insert k₀ (Finset.univ.filter (fun k : Fin m ↦ k₀.succ ≤ k.castSucc)) by
          ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.le_def, Fin.val_castSucc, Fin.val_succ, k₀]
          exact ⟨fun h ↦ (eq_or_lt_of_le h).elim (fun e ↦ Or.inl (Fin.ext e.symm))
            (fun l ↦ Or.inr (Nat.succ_le_of_lt l)), fun h ↦ h.elim (fun e ↦ e ▸ le_rfl) (by omega)⟩,
          Finset.sum_insert (by simp [k₀, Fin.le_def]), show k₀.castSucc = jd from rfl]
        linarith
    go (m - j.val) j (Nat.add_sub_of_le (Nat.le_of_lt_succ j.isLt))
  calc ∑ j : Fin (m + 1), w j * y j
      = ∑ j : Fin (m + 1), (w (Fin.last m) * y j +
          ∑ k : Fin m with j ≤ k.castSucc, (w k.castSucc - w k.succ) * y j) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [htele j, add_mul, Finset.sum_mul]
    _ = w (Fin.last m) * ∑ j : Fin (m + 1), y j +
          ∑ j : Fin (m + 1), ∑ k : Fin m with j ≤ k.castSucc, (w k.castSucc - w k.succ) * y j := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by
        congr 1; simp_rw [Finset.sum_filter, Finset.mul_sum]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp

/-- **Edmonds' base polytope characterization**: over a finite ambient type `α`, a point
`x : α → ℝ` lies in the base polytope `M.basePolytope` if and only if `0 ≤ x i` for all `i`,
`∑ i, x i = M.rank`, and `∑ i ∈ S, x i ≤ M.rk S` for every `S : Finset α`. -/
theorem mem_basePolytope_iff [Fintype α] {x : α → ℝ} :
    x ∈ M.basePolytope ↔
      (∀ i, 0 ≤ x i) ∧ (∑ i : α, x i = (M.rank : ℝ)) ∧
        ∀ S : Finset α, ∑ i ∈ S, x i ≤ (M.rk (S : Set α) : ℝ) := by
  classical
  refine ⟨fun hx ↦ ⟨mem_basePolytope_nonneg hx, sum_eq_rank_of_mem_basePolytope hx,
      fun S ↦ sum_subset_le_rk_of_mem_basePolytope S hx⟩,
    fun ⟨hnonneg, hsum, hrk⟩ ↦ ?_⟩
  by_contra hxnot
  obtain ⟨f, u, hfu, hux⟩ := geometric_hahn_banach_closed_point (convex_basePolytope M)
    (isCompact_basePolytope M).isClosed hxnot
  let w : α → ℝ := fun i ↦ f (Pi.single i 1)
  have hf_eq : ∀ y : α → ℝ, f y = ∑ i : α, w i * y i := fun y ↦ by
    have hy : y = ∑ i : α, y i • (Pi.single i (1 : ℝ) : α → ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hy]
    rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp h0
    obtain ⟨B, hB⟩ := M.exists_isBase
    exact hxnot (Subsingleton.elim x (baseIndicator B) ▸ baseIndicator_mem_basePolytope hB)
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    let e₀ : Fin (m + 1) ≃ α := (Fintype.equivFinOfCardEq hm).symm
    let e : Fin (m + 1) ≃ α := (Tuple.sortDesc (w ∘ e₀)).trans e₀
    have hanti : Antitone (w ∘ e) := by
      simpa [e, Function.comp_assoc] using Tuple.antitone_sortDesc (w ∘ e₀)
    obtain ⟨B, hB, hBpref⟩ := exists_greedy_base_prefix M e
    have hlt : ∑ i : α, w i * baseIndicator B i < ∑ i : α, w i * x i := by
      rw [← hf_eq, ← hf_eq]; exact (hfu _ (baseIndicator_mem_basePolytope hB)).trans hux
    have hle : ∑ i : α, w i * x i ≤ ∑ i : α, w i * baseIndicator B i := by
      rw [← Equiv.sum_comp e (fun i ↦ w i * x i),
        ← Equiv.sum_comp e (fun i ↦ w i * baseIndicator B i)]
      change ∑ j, (w ∘ e) j * (x ∘ e) j ≤ ∑ j, (w ∘ e) j * (baseIndicator B ∘ e) j
      rw [abel_sum_fin (w ∘ e) (x ∘ e), abel_sum_fin (w ∘ e) (baseIndicator B ∘ e),
        show ∑ j : Fin (m + 1), (x ∘ e) j = ∑ j : Fin (m + 1), (baseIndicator B ∘ e) j by
          change ∑ j, x (e j) = ∑ j, baseIndicator B (e j)
          rw [Equiv.sum_comp e x, Equiv.sum_comp e (baseIndicator B), hsum, sum_baseIndicator,
            hB.ncard_eq_rank]]
      refine add_le_add_right (Finset.sum_le_sum fun k _ ↦
        mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (hanti (Fin.castSucc_le_succ k)))) _
      let S : Finset α := (Finset.univ.filter (· ≤ k.castSucc)).image e
      have hScoe : (S : Set α) = {a | ∃ j : Fin (m + 1), j ≤ k.castSucc ∧ e j = a} := by
        ext a; simp only [S, Finset.coe_image, Finset.coe_filter, Finset.mem_univ, true_and,
          mem_image, mem_ofPred_eq]
      have hsumS : ∀ y : α → ℝ, ∑ j : Fin (m + 1) with j ≤ k.castSucc, (y ∘ e) j = ∑ i ∈ S, y i :=
        fun y ↦ (Finset.sum_image (fun _ _ _ _ h ↦ e.injective h)).symm
      rw [hsumS x, hsumS (baseIndicator B), sum_baseIndicator_finset, hScoe, hBpref k.castSucc,
        ← hScoe]
      exact hrk S
    exact not_lt_of_ge hle hlt

/-- Base polytope of a uniform matroid `unifOn E r` with `r ≤ E.ncard`. -/
theorem basePolytope_unifOn_eq [Fintype α] {E : Set α} {r : ℕ} (hr : r ≤ E.ncard) :
    (unifOn E r).basePolytope =
      {x : α → ℝ | (∀ i, 0 ≤ x i) ∧ (∀ i, x i ≤ 1) ∧ (∀ i ∉ E, x i = 0) ∧
        ∑ i, x i = (r : ℝ)} := by
  classical
  have hrank : (unifOn E r).rank = r := by
    rw [← rk_ground, unifOn_ground, unifOn_rk_eq (Set.toFinite E), inter_self, min_eq_right hr]
  ext x; simp only [mem_ofPred_eq]
  refine ⟨fun hx ↦ ⟨mem_basePolytope_nonneg hx, mem_basePolytope_le_one hx,
    fun i hi ↦ mem_basePolytope_eq_zero_of_notMem hx (by simpa [unifOn_ground] using hi),
    hrank ▸ sum_eq_rank_of_mem_basePolytope hx⟩, fun ⟨h0, h1, hout, hsum⟩ ↦ ?_⟩
  rw [mem_basePolytope_iff, hrank]
  refine ⟨h0, hsum, fun S ↦ ?_⟩
  rw [unifOn_rk_eq (Set.toFinite E), Nat.cast_min]
  refine le_min ?_ ((Finset.sum_le_univ_sum_of_nonneg h0).trans_eq hsum)
  rw [show ∑ i ∈ S, x i = ∑ i ∈ S with i ∈ E, x i by
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hi : i ∈ E <;> simp [hi, hout]]
  exact (Finset.sum_le_sum fun i _ ↦ h1 i).trans_eq (by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one,
      show (S : Set α) ∩ E = ((S.filter (· ∈ E) : Finset α) : Set α) by ext i; simp,
      Set.ncard_coe_finset])

/-- The base polytope of the canonical uniform matroid `unif r n` (`r ≤ n`) is the hypersimplex
`Δ(r, Fin n)`. -/
theorem basePolytope_unif_eq_hypersimplex {r n : ℕ} (hr : r ≤ n) :
    (unif r n).basePolytope = hypersimplex (Fin n) r := by
  rw [unif_def, basePolytope_unifOn_eq (by simpa using hr), hypersimplex_def]
  ext x; simp

end Edmonds

/-! ### 3. Affine Dimension and Strict Root-Slice Balls for Connected Matroids -/

section DimensionAndSlice

variable {α : Type*} {M : Matroid α}

/-- The affine dimension of the base polytope `M.basePolytope`, defined as the real dimension of
its direction space `vectorSpan ℝ M.basePolytope`. -/
noncomputable def basePolytopeDim (M : Matroid α) : ℕ :=
  Module.finrank ℝ (vectorSpan ℝ M.basePolytope)

/-- Unfolded definition of `Matroid.basePolytopeDim`. -/
lemma basePolytopeDim_def (M : Matroid α) :
    M.basePolytopeDim = Module.finrank ℝ (vectorSpan ℝ M.basePolytope) := rfl

/-- Exact bridge: `Matroid.basePolytopeDim M` coincides definitionally with
`LatticePolytope.affineDim M.basePolytope`. -/
theorem basePolytopeDim_eq_affineDim (M : Matroid α) :
    M.basePolytopeDim = LatticePolytope.affineDim M.basePolytope := rfl

private def groundHyperplane [Fintype α] (E : Set α) : Submodule ℝ (α → ℝ) where
  carrier := {v | (∀ i ∉ E, v i = 0) ∧ ∑ i : α, v i = 0}
  add_mem' ha hb := ⟨fun i hi ↦ by simp [ha.1 i hi, hb.1 i hi], by
    simp [Finset.sum_add_distrib, ha.2, hb.2]⟩
  zero_mem' := ⟨fun _ _ ↦ rfl, by simp⟩
  smul_mem' _ _ hx := ⟨fun i hi ↦ by simp [hx.1 i hi], by simp [← Finset.mul_sum, hx.2]⟩

private lemma vectorSpan_basePolytope_eq_bases (M : Matroid α) :
    vectorSpan ℝ M.basePolytope = vectorSpan ℝ (baseIndicator '' {B | M.IsBase B}) := by
  rw [basePolytope_def, ← direction_affineSpan, affineSpan_convexHull, direction_affineSpan]; rfl

private lemma vectorSpan_basePolytope_le_groundHyperplane [Fintype α] (M : Matroid α) :
    vectorSpan ℝ M.basePolytope ≤ groundHyperplane M.E := by
  rw [vectorSpan_def, Submodule.span_le]
  rintro v ⟨x, hx, y, hy, rfl⟩
  exact ⟨fun i hi ↦ by simp [mem_basePolytope_eq_zero_of_notMem hx hi,
      mem_basePolytope_eq_zero_of_notMem hy hi],
    by simp [Finset.sum_sub_distrib, sum_eq_rank_of_mem_basePolytope hx,
      sum_eq_rank_of_mem_basePolytope hy]⟩

private lemma finrank_groundHyperplane [Fintype α] (E : Set α) :
    Module.finrank ℝ (groundHyperplane E) = E.ncard - 1 := by
  classical
  let V : Submodule ℝ (α → ℝ) :=
    { carrier := {v | ∀ i ∉ E, v i = 0}
      add_mem' := fun ha hb i hi ↦ by simp [ha i hi, hb i hi]
      zero_mem' := fun _ _ ↦ rfl
      smul_mem' := fun _ _ hx i hi ↦ by simp [hx i hi] }
  let eV : V ≃ₗ[ℝ] (E → ℝ) :=
    { toFun := fun v x ↦ v.val x.val
      invFun := fun f ↦ ⟨fun i ↦ if h : i ∈ E then f ⟨i, h⟩ else 0, fun i hi ↦ by simp [hi]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun v ↦ by ext i; by_cases hi : i ∈ E <;> simp [hi, v.property i]
      right_inv := fun f ↦ by ext ⟨i, hi⟩; simp [hi] }
  have hfinV : Module.finrank ℝ V = E.ncard := by
    rw [eV.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Nat.card_eq_fintype_card,
      Nat.card_coe_set_eq]
  let φ : Module.Dual ℝ V :=
    { toFun := fun v ↦ ∑ i : α, v.val i
      map_add' := fun _ _ ↦ Finset.sum_add_distrib
      map_smul' := fun _ _ ↦ by simp [← Finset.mul_sum] }
  let eW : groundHyperplane E ≃ₗ[ℝ] LinearMap.ker φ :=
    { toFun := fun v ↦ ⟨⟨v.val, v.property.1⟩, v.property.2⟩
      invFun := fun v ↦ ⟨v.val.val, v.val.property, v.property⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [eW.finrank_eq]
  rcases E.eq_empty_or_nonempty with rfl | ⟨e₀, he₀⟩
  · have : Subsingleton (LinearMap.ker φ) := ⟨fun u v ↦ Subtype.ext <| Subtype.ext <|
      funext fun i ↦ by rw [u.val.property i (by simp), v.val.property i (by simp)]⟩
    simp [Module.finrank_zero_of_subsingleton]
  · have hφne : φ ≠ 0 := fun h0 ↦ by
      let v₀ : V :=
        ⟨Pi.single e₀ 1, fun i hi ↦ Pi.single_eq_of_ne (fun h : i = e₀ ↦ hi (h ▸ he₀)) 1⟩
      have h1 : φ v₀ = 1 := by simp [φ, v₀]
      have h2 : φ v₀ = 0 := by rw [h0]; rfl
      linarith
    have hker := Module.Dual.finrank_ker_add_one_of_ne_zero hφne
    omega

/-- In a connected matroid `M` on a finite ambient type `α`, the affine dimension of the base
polytope equals `M.E.ncard - 1`. -/
theorem basePolytopeDim_eq_card_sub_one_of_connected [Finite α] [M.Connected] :
    M.basePolytopeDim = M.E.ncard - 1 := by
  classical
  let _ := Fintype.ofFinite α
  suffices hEq : vectorSpan ℝ M.basePolytope = groundHyperplane M.E by
    rw [basePolytopeDim_def, hEq]; exact finrank_groundHyperplane M.E
  refine le_antisymm (vectorSpan_basePolytope_le_groundHyperplane M) ?_
  rcases M.E.eq_empty_or_nonempty with hE | ⟨e₀, he₀⟩
  · intro v hv; exact (funext fun i ↦ hv.1 i (by simp [hE]) : v = 0) ▸ Submodule.zero_mem _
  · have hpair : ∀ f ∈ M.E, (Pi.single f (1 : ℝ) : α → ℝ) - Pi.single e₀ 1 ∈
        vectorSpan ℝ M.basePolytope := fun f hf ↦ by
      by_cases hfe : f = e₀
      · subst hfe; rw [sub_self]; exact Submodule.zero_mem _
      · obtain ⟨C, hC, heC, hfC⟩ := (circuitRel_iff_of_ne (Ne.symm hfe)).mp
          ((connected_iff_forall_circuitRel.mp ‹M.Connected›) e₀ he₀ f hf)
        obtain ⟨B, hB, hCB⟩ :=
          (hC.ssubset_indep (sdiff_singleton_ssubset.mpr hfC)).exists_isBase_superset
        have hfB : f ∉ B := fun hfmem ↦ hC.not_indep (hB.indep.subset fun a ha ↦
          if haf : a = f then haf ▸ hfmem else hCB ⟨ha, haf⟩)
        have heB : e₀ ∈ B := hCB ⟨heC, Ne.symm hfe⟩
        have hB' : M.IsBase (insert f (B \ {e₀})) := by
          have hsubC : C \ {e₀} ⊆ insert f (B \ {e₀}) := fun a ⟨haC, hae⟩ ↦
            if haf : a = f then haf.symm ▸ mem_insert f _
            else mem_insert_of_mem f ⟨hCB ⟨haC, haf⟩, hae⟩
          have hcl' : e₀ ∈ M.closure (insert f (B \ {e₀})) :=
            M.closure_mono hsubC (hC.mem_closure_sdiff_singleton_of_mem heC)
          have hnotcl : f ∉ M.closure (B \ {e₀}) := fun hmem ↦
            (hB.indep.notMem_closure_sdiff_of_mem heB)
              ((closure_insert_eq_of_mem_closure hmem).symm ▸ hcl')
          have hfdiff : f ∉ B \ {e₀} := fun h ↦ hfB h.1
          exact indep_isBase_of_ncard_eq_rank
            ((hB.indep.sdiff {e₀}).insert_indep_iff.mpr (Or.inl ⟨hf, hnotcl⟩))
            (by rw [ncard_insert_of_notMem hfdiff (Set.toFinite _),
              ncard_sdiff_singleton_add_one heB (Set.toFinite _), hB.ncard_eq_rank])
        have hsub : baseIndicator (insert f (B \ {e₀})) - baseIndicator B =
            Pi.single f 1 - Pi.single e₀ 1 := by
          ext i; by_cases hif : i = f
          · subst hif; simp [hfB, hfe]
          · by_cases hie : i = e₀
            · subst hie; simp [heB, Ne.symm hfe]
            · by_cases hiB : i ∈ B <;> simp [hif, hie, hiB]
        exact hsub ▸ vsub_mem_vectorSpan ℝ (baseIndicator_mem_basePolytope hB')
          (baseIndicator_mem_basePolytope hB)
    intro v hv
    let Efin : Finset α := (Set.toFinite M.E).toFinset
    have hsumE : ∑ f ∈ Efin, v f = 0 :=
      (Finset.sum_subset (Finset.subset_univ _) fun f _ hf ↦
        hv.1 f (by simpa [Efin] using hf)).trans hv.2
    have hv_eq : v = ∑ f ∈ Efin, v f • ((Pi.single f (1 : ℝ) : α → ℝ) - Pi.single e₀ 1) := by
      ext i; simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
        Pi.single_apply, mul_sub, Finset.sum_sub_distrib]
      have h2 : ∑ f ∈ Efin, v f * (if i = e₀ then 1 else 0) = 0 := by
        by_cases hie : i = e₀ <;> simp [hie, hsumE]
      rw [h2, sub_zero]
      by_cases hiE : i ∈ M.E
      · rw [Finset.sum_eq_single i (fun f _ hfi ↦ by simp [Ne.symm hfi])
          (fun hnot ↦ absurd (by simpa [Efin] using hiE) hnot)]; simp
      · rw [Finset.sum_eq_zero fun f hf ↦ by
          simp [show i ≠ f from fun h ↦ hiE (h ▸ by simpa [Efin] using hf)], hv.1 i hiE]
    rw [hv_eq]
    exact Submodule.sum_mem _ fun f hf ↦ Submodule.smul_mem _ _ (hpair f (by simpa [Efin] using hf))

private lemma exists_ball_of_strict_ineq [Fintype α] {M : Matroid α} {x : α → ℝ}
    (hx_pos : ∀ i ∈ M.E, 0 < x i)
    (hx_rk : ∀ S : Finset α, ((S : Set α) ∩ M.E).Nonempty → (M.E \ (S : Set α)).Nonempty →
      ∑ i ∈ S, x i < (M.rk (S : Set α) : ℝ))
    (hEne : M.E.Nonempty) :
    ∃ δ > 0, ∀ y : α → ℝ, (∀ i ∉ M.E, y i = 0) → (∑ i : α, y i = (M.rank : ℝ)) →
      (∀ i, |y i - x i| < δ) → y ∈ M.basePolytope := by
  classical
  obtain ⟨e₀, _⟩ := hEne
  let Efin : Finset α := (Set.toFinite M.E).toFinset
  let G : Finset (Finset α) :=
    Finset.univ.filter fun S ↦ ((S : Set α) ∩ M.E).Nonempty ∧ (M.E \ (S : Set α)).Nonempty
  let gapF : Finset α → ℝ := fun S ↦ ((M.rk (S : Set α) : ℝ) - ∑ i ∈ S, x i) / (Fintype.card α : ℝ)
  let gaps : Finset ℝ := insert 1 ((Efin.image x) ∪ (G.image gapF))
  have hcard_pos : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos_iff.mpr ⟨e₀⟩
  let δ : ℝ := gaps.min' (Finset.insert_nonempty _ _)
  have hδ_pos : 0 < δ := (Finset.lt_min'_iff _ _).mpr fun r hr ↦ by
    rcases Finset.mem_insert.mp hr with rfl | hmem
    · exact zero_lt_one
    · rcases Finset.mem_union.mp hmem with h1 | h2
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h1
        exact hx_pos i ((Set.Finite.mem_toFinset _).mp hi)
      · obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp h2
        have hSf := (Finset.mem_filter.mp hS).2
        exact div_pos (sub_pos.mpr (hx_rk S hSf.1 hSf.2)) hcard_pos
  refine ⟨δ, hδ_pos, fun y hy0 hysum hydist ↦
    mem_basePolytope_iff.mpr ⟨fun i ↦ ?_, hysum, fun S ↦ ?_⟩⟩
  · by_cases hi : i ∈ M.E
    · have hδle : δ ≤ x i := Finset.min'_le gaps _ <| Finset.mem_insert_of_mem <|
        Finset.mem_union_left _ <| Finset.mem_image.mpr ⟨i, (Set.Finite.mem_toFinset _).mpr hi, rfl⟩
      linarith [(abs_lt.mp (hydist i)).1]
    · rw [hy0 i hi]
  · by_cases hSne : ((S : Set α) ∩ M.E).Nonempty
    · by_cases hScomp : (M.E \ (S : Set α)).Nonempty
      · have hδle : δ ≤ gapF S := Finset.min'_le gaps _ <| Finset.mem_insert_of_mem <|
          Finset.mem_union_right _ <|
            Finset.mem_image.mpr ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ S, hSne, hScomp⟩, rfl⟩
        have hdiff : ∑ i ∈ S, y i - ∑ i ∈ S, x i ≤ (S.card : ℝ) * δ := by
          rw [← Finset.sum_sub_distrib]
          exact (Finset.sum_le_sum fun i _ ↦ (le_abs_self _).trans (hydist i).le).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul])
        have hmul : (S.card : ℝ) * δ ≤ (M.rk (S : Set α) : ℝ) - ∑ i ∈ S, x i :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_univ S) hδ_pos.le).trans
            ((mul_le_mul_of_nonneg_left hδle hcard_pos.le).trans_eq
              (mul_div_cancel₀ _ hcard_pos.ne'))
        linarith
      · rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at hScomp
        rw [show M.rk (S : Set α) = M.rank by
          rw [← rk_inter_ground, inter_eq_self_of_subset_right hScomp, rk_ground], ← hysum]
        exact (Finset.sum_subset (Finset.subset_univ S) fun i _ hiS ↦
          hy0 i fun hiE ↦ hiS (hScomp hiE)).le
    · rw [not_nonempty_iff_eq_empty] at hSne
      rw [Finset.sum_eq_zero fun i hiS ↦ hy0 i fun hiE ↦ notMem_empty i (hSne ▸ ⟨hiS, hiE⟩)]
      exact Nat.cast_nonneg _

/-- For a connected matroid `M` with `2 ≤ M.E.ncard`, any `e ∈ M.E`, and any `v ∈ (0, 1)`, there
exists a point `x ∈ M.basePolytope` with `x e = v` and `0 < x i < 1` for all `i ∈ M.E`, together
with a radius `δ > 0` such that every perturbation `y` within `δ` in `ℓ∞` preserving the ground
support, the coordinate `y e = v`, and the total sum `∑ i, y i = M.rank` remains in
`M.basePolytope`. -/
theorem exists_mem_basePolytope_strict_slice [Fintype α] [M.Connected] (hcard : 2 ≤ M.E.ncard)
    {e : α} (he : e ∈ M.E) {v : ℝ} (hv : v ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ x ∈ M.basePolytope, ∃ δ > 0,
      x e = v ∧
      (∀ i ∈ M.E, 0 < x i ∧ x i < 1) ∧
      ∀ y : α → ℝ, (∀ i ∉ M.E, y i = 0) → y e = v →
        (∑ i : α, y i = (M.rank : ℝ)) → (∀ i, |y i - x i| < δ) → y ∈ M.basePolytope := by
  classical
  have hnot_loop : ∀ i ∈ M.E, ¬ M.IsLoop i := fun i _ hl ↦ by
    rw [hl.eq_singleton_of_connected, ncard_singleton] at hcard; omega
  have hnot_coloop : ∀ i ∈ M.E, ¬ M.IsColoop i := fun i _ hc ↦ by
    rw [hc.eq_singleton_of_connected, ncard_singleton] at hcard; omega
  let B₁ : Finset (Set α) := (Set.toFinite {B | M.IsBase B ∧ e ∈ B}).toFinset
  let B₀ : Finset (Set α) := (Set.toFinite {B | M.IsBase B ∧ e ∉ B}).toFinset
  have hB₁_mem : ∀ B, B ∈ B₁ ↔ M.IsBase B ∧ e ∈ B := fun B ↦ by simp [B₁]
  have hB₀_mem : ∀ B, B ∈ B₀ ↔ M.IsBase B ∧ e ∉ B := fun B ↦ by simp [B₀]
  have hB₁_ne : B₁.Nonempty := by
    have hnl : M.IsNonloop e := (isNonloop_iff_notMem_loops he).mpr (hnot_loop e he)
    obtain ⟨B, hB, heB⟩ := (indep_singleton.mpr hnl).exists_isBase_superset
    exact ⟨B, (hB₁_mem B).mpr ⟨hB, heB (mem_singleton e)⟩⟩
  have hB₀_ne : B₀.Nonempty := by
    by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
    exact hnot_coloop e he (isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ by_contra fun heB ↦
      Finset.notMem_empty B (hemp ▸ (hB₀_mem B).mpr ⟨hB, heB⟩))
  let avg : Finset (Set α) → (α → ℝ) := fun T ↦ ((T.card : ℝ)⁻¹) • ∑ B ∈ T, baseIndicator B
  have havg_mem : ∀ T : Finset (Set α), T.Nonempty → (∀ B ∈ T, M.IsBase B) →
      avg T ∈ M.basePolytope := fun T hne hbase ↦ by
    have hpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hne.card_pos
    simpa [avg, Finset.smul_sum] using (convex_basePolytope M).sum_mem (t := T)
      (w := fun _ ↦ (T.card : ℝ)⁻¹) (z := baseIndicator)
      (fun _ _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _))
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hpos.ne'])
      (fun B hB ↦ baseIndicator_mem_basePolytope (hbase B hB))
  have havg_sub : ∀ (T : Finset (Set α)), T.Nonempty → ∀ (c : ℝ) (S : Finset α),
      (T.card : ℝ)⁻¹ * ∑ B ∈ T, (c - ∑ i ∈ S, baseIndicator B i) = c - ∑ i ∈ S, avg T i := by
    intro T hne c S
    have hpos : (0 : ℝ) < T.card := Nat.cast_pos.mpr hne.card_pos
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_sub, ← mul_assoc,
      inv_mul_cancel₀ hpos.ne', one_mul]
    congr 1; simp only [avg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_comm]
  let x : α → ℝ := v • avg B₁ + (1 - v) • avg B₀
  have hx_mem : x ∈ M.basePolytope := convex_basePolytope M
    (havg_mem B₁ hB₁_ne fun B hB ↦ ((hB₁_mem B).mp hB).1)
    (havg_mem B₀ hB₀_ne fun B hB ↦ ((hB₀_mem B).mp hB).1)
    hv.1.le (sub_nonneg.mpr hv.2.le) (by ring)
  have hB₁_pos : (0 : ℝ) < B₁.card := Nat.cast_pos.mpr hB₁_ne.card_pos
  have hB₀_pos : (0 : ℝ) < B₀.card := Nat.cast_pos.mpr hB₀_ne.card_pos
  have hxe : x e = v := by
    have h1 : avg B₁ e = 1 := by
      simp only [avg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_congr rfl fun B hB ↦ baseIndicator_apply_of_mem ((hB₁_mem B).mp hB).2,
        Finset.sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hB₁_pos.ne']
    have h0 : avg B₀ e = 0 := by
      simp only [avg, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_zero fun B hB ↦ baseIndicator_apply_of_notMem ((hB₀_mem B).mp hB).2,
        mul_zero]
    simp [x, h1, h0]
  have hweight_pos : ∀ f : Set α → ℝ, (∀ B, M.IsBase B → 0 ≤ f B) →
      (∃ B, M.IsBase B ∧ 0 < f B) →
      0 < v * ((B₁.card : ℝ)⁻¹ * ∑ B ∈ B₁, f B) +
        (1 - v) * ((B₀.card : ℝ)⁻¹ * ∑ B ∈ B₀, f B) := by
    intro f hf0 ⟨B, hB, hfB⟩
    have h1 : 0 ≤ ∑ B' ∈ B₁, f B' := Finset.sum_nonneg fun B' hB' ↦ hf0 B' ((hB₁_mem B').mp hB').1
    have h0 : 0 ≤ ∑ B' ∈ B₀, f B' := Finset.sum_nonneg fun B' hB' ↦ hf0 B' ((hB₀_mem B').mp hB').1
    by_cases heB : e ∈ B
    · have hp : 0 < ∑ B' ∈ B₁, f B' := lt_of_lt_of_le hfB (Finset.single_le_sum
        (fun B' hB' ↦ hf0 B' ((hB₁_mem B').mp hB').1) ((hB₁_mem B).mpr ⟨hB, heB⟩))
      have : 0 < v * ((B₁.card : ℝ)⁻¹ * ∑ B' ∈ B₁, f B') :=
        mul_pos hv.1 (mul_pos (inv_pos.mpr hB₁_pos) hp)
      have : 0 ≤ (1 - v) * ((B₀.card : ℝ)⁻¹ * ∑ B' ∈ B₀, f B') :=
        mul_nonneg (sub_nonneg.mpr hv.2.le) (mul_nonneg (inv_nonneg.mpr hB₀_pos.le) h0)
      linarith
    · have hp : 0 < ∑ B' ∈ B₀, f B' := lt_of_lt_of_le hfB (Finset.single_le_sum
        (fun B' hB' ↦ hf0 B' ((hB₀_mem B').mp hB').1) ((hB₀_mem B).mpr ⟨hB, heB⟩))
      have : 0 ≤ v * ((B₁.card : ℝ)⁻¹ * ∑ B' ∈ B₁, f B') :=
        mul_nonneg hv.1.le (mul_nonneg (inv_nonneg.mpr hB₁_pos.le) h1)
      have : 0 < (1 - v) * ((B₀.card : ℝ)⁻¹ * ∑ B' ∈ B₀, f B') :=
        mul_pos (sub_pos.mpr hv.2) (mul_pos (inv_pos.mpr hB₀_pos) hp)
      linarith
  have hxi_bounds : ∀ i ∈ M.E, 0 < x i ∧ x i < 1 := fun i hi ↦ by
    refine ⟨?_, ?_⟩
    · have hnl : M.IsNonloop i := (isNonloop_iff_notMem_loops hi).mpr (hnot_loop i hi)
      obtain ⟨B, hB, hiB⟩ := (indep_singleton.mpr hnl).exists_isBase_superset
      simpa [x, avg, Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul] using
        hweight_pos (fun B ↦ baseIndicator B i) (fun B _ ↦ baseIndicator_nonneg B i)
          ⟨B, hB, by simp [hiB (mem_singleton i)]⟩
    · obtain ⟨B, hB, hiB⟩ : ∃ B, M.IsBase B ∧ i ∉ B := by
        by_contra hall; push Not at hall
        exact hnot_coloop i hi (isColoop_iff_forall_mem_isBase.mpr fun B hB ↦ hall B hB)
      have hpos := hweight_pos (fun B ↦ 1 - ∑ j ∈ ({i} : Finset α), baseIndicator B j)
        (fun B _ ↦ by simp [baseIndicator_le_one B i])
        ⟨B, hB, by simp [hiB]⟩
      rw [havg_sub B₁ hB₁_ne 1 {i}, havg_sub B₀ hB₀_ne 1 {i}] at hpos
      simp only [Finset.sum_singleton] at hpos
      have : x i = v * avg B₁ i + (1 - v) * avg B₀ i := rfl; linarith
  have hstrict_rk : ∀ S : Finset α, ((S : Set α) ∩ M.E).Nonempty →
      (M.E \ (S : Set α)).Nonempty → ∑ i ∈ S, x i < (M.rk (S : Set α) : ℝ) := by
    intro S hSne hScomp
    set A : Set α := (S : Set α) ∩ M.E
    have hAcomp : (M.E \ A).Nonempty := by convert hScomp using 1; ext a; simp [A]
    have hconn_pos : 0 < M.tutteConn A :=
      (connected_iff_forall_tutteConn_pos.mp ‹M.Connected›) inter_subset_right hSne hAcomp
    have hadd := M.tutteConn_add_rank A
    obtain ⟨I, hI⟩ := M.exists_isBasis (M.E \ A)
    obtain ⟨B, hB, hIB⟩ := hI.indep.exists_isBase_superset
    have hBA_lt : (B ∩ A).ncard < M.rk A := by
      have hunion : (B ∩ A) ∪ (B ∩ (M.E \ A)) = B := by
        ext a; simp only [mem_union, mem_inter_iff, mem_sdiff]
        exact ⟨fun h ↦ h.elim And.left And.left, fun ha ↦
          if haA : a ∈ A then Or.inl ⟨ha, haA⟩ else Or.inr ⟨ha, hB.subset_ground ha, haA⟩⟩
      have hsumB : (B ∩ A).ncard + (B ∩ (M.E \ A)).ncard = M.rank := by
        rw [← ncard_union_eq (disjoint_sdiff_right.mono inter_subset_right inter_subset_right)
          (Set.toFinite _) (Set.toFinite _), hunion, hB.ncard_eq_rank]
      have hIle : M.rk (M.E \ A) ≤ (B ∩ (M.E \ A)).ncard :=
        hI.rk_eq_ncard ▸ ncard_le_ncard (subset_inter hIB hI.subset) (Set.toFinite _)
      omega
    have hB_slack : 0 < (M.rk (S : Set α) : ℝ) - ∑ i ∈ S, baseIndicator B i := by
      rw [sum_baseIndicator_finset, ← rk_inter_ground,
        show B ∩ (S : Set α) = B ∩ A by
          ext a; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2, hB.subset_ground h1⟩, fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩⟩]
      exact sub_pos.mpr (by exact_mod_cast hBA_lt)
    have hpos := hweight_pos (fun B' ↦ (M.rk (S : Set α) : ℝ) - ∑ i ∈ S, baseIndicator B' i)
      (fun B' hB' ↦ sub_nonneg.mpr
        (sum_subset_le_rk_of_mem_basePolytope S (baseIndicator_mem_basePolytope hB')))
      ⟨B, hB, hB_slack⟩
    rw [havg_sub B₁ hB₁_ne _ S, havg_sub B₀ hB₀_ne _ S] at hpos
    have hxS : ∑ i ∈ S, x i = v * ∑ i ∈ S, avg B₁ i + (1 - v) * ∑ i ∈ S, avg B₀ i := by
      simp [x, Finset.sum_add_distrib, ← Finset.mul_sum]
    linarith
  obtain ⟨δ, hδ_pos, hball⟩ := exists_ball_of_strict_ineq (fun i hi ↦ (hxi_bounds i hi).1)
    hstrict_rk ⟨e, he⟩
  exact ⟨x, hx_mem, δ, hδ_pos, hxe, hxi_bounds, fun y hy0 _ hysum hydist ↦ hball y hy0 hysum hydist⟩

end DimensionAndSlice

/-! ### 4. Ehrhart Counting Function, Ehrhart Polynomial, and Ehrhart Positivity -/

section Ehrhart

variable {α β : Type*} {M : Matroid α} {N : Matroid β}

/-- The Ehrhart counting function `i(P(M), t) = |t P(M) ∩ ℤ^α|` of a matroid `M` at dilation
factor `t : ℕ`. -/
noncomputable def ehrhartCount (M : Matroid α) (t : ℕ) : ℕ :=
  Set.ncard {z : α → ℤ | ∃ x ∈ M.basePolytope, ∀ i, (z i : ℝ) = (t : ℝ) * x i}

/-- Unfolded definition of `Matroid.ehrhartCount`. -/
lemma ehrhartCount_def (M : Matroid α) (t : ℕ) :
    M.ehrhartCount t =
      Set.ncard {z : α → ℤ | ∃ x ∈ M.basePolytope, ∀ i, (z i : ℝ) = (t : ℝ) * x i} := rfl

/-- Exact bridge: `Matroid.ehrhartCount M t` agrees with
`LatticePolytope.ehrCount M.basePolytope t`. -/
theorem ehrhartCount_eq_ehrCount (M : Matroid α) (t : ℕ) :
    M.ehrhartCount t = LatticePolytope.ehrCount M.basePolytope t := by
  rw [ehrhartCount_def, LatticePolytope.ehrCount_def, LatticePolytope.latticeSet_def]
  congr 1; ext z
  simp only [Set.mem_ofPred_eq, Set.mem_smul_set]
  exact ⟨fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, funext fun i ↦ (hzx i).symm⟩,
    fun ⟨x, hx, hzx⟩ ↦ ⟨x, hx, fun i ↦ (congr_fun hzx i).symm⟩⟩

private lemma ehrhartLatticeSet_eq_zero_of_notMem [Fintype α] {t : ℕ} {z : α → ℤ}
    (hz : (∀ i, 0 ≤ z i) ∧ (∑ i, z i = (t * M.rank : ℤ)) ∧
      ∀ S : Finset α, ∑ i ∈ S, z i ≤ (t * M.rk (S : Set α) : ℤ)) {i : α} (hi : i ∉ M.E) :
    z i = 0 := by
  have hrk0 : M.rk ({i} : Set α) = 0 := by
    rw [← rk_inter_ground, show ({i} : Set α) ∩ M.E = ∅ by
      ext a; exact ⟨fun ⟨ha, haE⟩ ↦ hi (ha ▸ haE), False.elim⟩, rk_empty]
  have hle := hz.2.2 {i}
  simp only [Finset.sum_singleton, Finset.coe_singleton, hrk0, Nat.cast_zero, mul_zero] at hle
  linarith [hz.1 i]

/-- Characterization of `M.ehrhartCount t` as the number of integer vectors satisfying the
`t`-dilated Edmonds rank inequalities, valid for all `t : ℕ` (including `t = 0`). -/
theorem ehrhartCount_eq_card_rankIneq [Fintype α] (M : Matroid α) (t : ℕ) :
    M.ehrhartCount t =
      Set.ncard {z : α → ℤ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i = (t * M.rank : ℤ)) ∧
        ∀ S : Finset α, ∑ i ∈ S, z i ≤ (t * M.rk (S : Set α) : ℤ)} := by
  rw [ehrhartCount_def]; congr 1; ext z; simp only [mem_ofPred_eq]
  rcases eq_or_ne t 0 with rfl | ht
  · refine ⟨fun ⟨_, _, hz⟩ ↦ by
      have hz0 : ∀ i, z i = 0 := fun i ↦ by simpa using hz i
      simp [hz0], fun ⟨h0, hsum, _⟩ ↦ ?_⟩
    obtain ⟨x, hx⟩ := basePolytope_nonempty M
    refine ⟨x, hx, fun i ↦ ?_⟩
    have hle := Finset.single_le_sum (fun j _ ↦ h0 j) (Finset.mem_univ i)
    simp only [Nat.cast_zero, zero_mul] at hsum
    simp [show z i = 0 by linarith [h0 i]]
  · have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (Nat.pos_of_ne_zero ht)
    refine ⟨fun ⟨x, hx, hzx⟩ ↦ ?_, fun ⟨h0, hsum, hrk⟩ ↦ ?_⟩
    · obtain ⟨h0, hsum, hrk⟩ := mem_basePolytope_iff.mp hx
      refine ⟨fun i ↦ by exact_mod_cast (hzx i ▸ mul_nonneg ht_pos.le (h0 i)), ?_, fun S ↦ ?_⟩
      · exact_mod_cast (show ((∑ i : α, z i : ℤ) : ℝ) = ((t * M.rank : ℤ) : ℝ) by
          rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          simp only [hzx, ← Finset.mul_sum, hsum])
      · exact_mod_cast (show ((∑ i ∈ S, z i : ℤ) : ℝ) ≤ ((t * M.rk (S : Set α) : ℤ) : ℝ) by
          rw [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_natCast]
          simp only [hzx, ← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left (hrk S) ht_pos.le)
    · refine ⟨fun i ↦ (z i : ℝ) / (t : ℝ),
        mem_basePolytope_iff.mpr ⟨fun i ↦ div_nonneg (by exact_mod_cast h0 i) ht_pos.le,
          by rw [← Finset.sum_div, ← Int.cast_sum, hsum]; push_cast
             exact mul_div_cancel_left₀ _ ht_pos.ne',
          fun S ↦ by rw [← Finset.sum_div, div_le_iff₀ ht_pos, mul_comm, ← Int.cast_sum]
                     exact_mod_cast hrk S⟩,
        fun i ↦ by simp [mul_div_cancel₀ _ ht_pos.ne']⟩

/-- At dilation factor `t = 0`, the Ehrhart count of any matroid `M` is `1`. -/
@[simp] lemma ehrhartCount_zero (M : Matroid α) : M.ehrhartCount 0 = 1 := by
  rw [ehrhartCount_eq_ehrCount, LatticePolytope.ehrCount_zero (basePolytope_nonempty M)]

/-- A real polynomial `p : ℝ[X]` is the Ehrhart polynomial of `M` if `p.eval t = M.ehrhartCount t`
for every `t : ℕ`. -/
def IsEhrhartPoly (M : Matroid α) (p : Polynomial ℝ) : Prop :=
  ∀ t : ℕ, p.eval (t : ℝ) = (M.ehrhartCount t : ℝ)

/-- Unfolded definition of `Matroid.IsEhrhartPoly`. -/
lemma isEhrhartPoly_def (M : Matroid α) (p : Polynomial ℝ) :
    M.IsEhrhartPoly p = (∀ t : ℕ, p.eval (t : ℝ) = (M.ehrhartCount t : ℝ)) := rfl

@[simp, grind =] lemma isEhrhartPoly_iff {p : Polynomial ℝ} :
    M.IsEhrhartPoly p ↔ ∀ t : ℕ, p.eval (t : ℝ) = (M.ehrhartCount t : ℝ) := Iff.rfl

/-- The Ehrhart polynomial of a matroid `M` is unique whenever it exists. -/
theorem IsEhrhartPoly.unique {p q : Polynomial ℝ} (hp : M.IsEhrhartPoly p)
    (hq : M.IsEhrhartPoly q) : p = q := by
  refine Polynomial.eq_of_infinite_eval_eq p q <|
    (Set.infinite_range_of_injective Nat.cast_injective).mono ?_
  rintro _ ⟨t, rfl⟩; exact (hp t).trans (hq t).symm

/-- Non-tautology witness: the zero polynomial is never the Ehrhart polynomial of any matroid `M`
(since `M.ehrhartCount 0 = 1 ≠ 0`). -/
theorem not_isEhrhartPoly_zero (M : Matroid α) : ¬ M.IsEhrhartPoly 0 := fun h ↦ by
  have h0 := h 0
  simp at h0

/-- A matroid `M` is Ehrhart positive if it admits an Ehrhart polynomial `p : ℝ[X]` of degree
equal to `M.basePolytopeDim` whose coefficients `p.coeff k` are strictly positive for all
`k ≤ M.basePolytopeDim`. -/
def IsEhrhartPositive (M : Matroid α) : Prop :=
  ∃ p : Polynomial ℝ, M.IsEhrhartPoly p ∧ p.natDegree = M.basePolytopeDim ∧
    ∀ k ≤ M.basePolytopeDim, 0 < p.coeff k

/-- Unfolded definition of `Matroid.IsEhrhartPositive`. -/
lemma isEhrhartPositive_def (M : Matroid α) :
    M.IsEhrhartPositive =
      (∃ p : Polynomial ℝ, M.IsEhrhartPoly p ∧ p.natDegree = M.basePolytopeDim ∧
        ∀ k ≤ M.basePolytopeDim, 0 < p.coeff k) := rfl

/-- Characterization of `Matroid.IsEhrhartPositive` unfolding `IsEhrhartPoly`. -/
lemma isEhrhartPositive_iff (M : Matroid α) :
    M.IsEhrhartPositive ↔
      ∃ p : Polynomial ℝ, (∀ t : ℕ, p.eval (t : ℝ) = (M.ehrhartCount t : ℝ)) ∧
        p.natDegree = M.basePolytopeDim ∧ ∀ k ≤ M.basePolytopeDim, 0 < p.coeff k := Iff.rfl

/-- Exact bridge to `LatticePolytope.HasEhrhartRationalSeries`: every Ehrhart-positive matroid `M`
has a rational Ehrhart generating series of degree at most `LatticePolytope.affineDim` for
`M.basePolytope`. -/
theorem IsEhrhartPositive.hasEhrhartRationalSeries (h : M.IsEhrhartPositive) :
    LatticePolytope.HasEhrhartRationalSeries M.basePolytope := by
  obtain ⟨p, hp, hdeg, _⟩ := h
  exact LatticePolytope.hasEhrhartRationalSeries_iff_exists_poly.mpr
    ⟨p, (basePolytopeDim_eq_affineDim M ▸ hdeg).le,
      fun q ↦ (ehrhartCount_eq_ehrCount M q).symm ▸ (hp q).symm⟩

/-! ### 5. Structural Invariance under Isomorphisms, Loops, Coloops, and Separators -/

private def isoLinear (e : M.Iso N) [DecidablePred (· ∈ N.E)] : (α → ℝ) →ₗ[ℝ] (β → ℝ) where
  toFun x j := if hj : j ∈ N.E then x (e.toEquiv.symm ⟨j, hj⟩).val else 0
  map_add' _ _ := by ext j; by_cases hj : j ∈ N.E <;> simp [hj]
  map_smul' _ _ := by ext j; by_cases hj : j ∈ N.E <;> simp [hj]

private lemma isoLinear_mem (e : M.Iso N) [DecidablePred (· ∈ N.E)] {x : α → ℝ}
    (hx : x ∈ M.basePolytope) : isoLinear e x ∈ N.basePolytope := by
  change x ∈ isoLinear e ⁻¹' N.basePolytope
  rw [basePolytope_def] at hx ⊢
  refine convexHull_min ?_ ((convex_convexHull ℝ _).linear_preimage (isoLinear e)) hx
  rintro _ ⟨B, hB, rfl⟩
  refine subset_convexHull ℝ _ ⟨e.image B, (e.isBase_image_iff hB.subset_ground).mpr hB, ?_⟩
  ext j; by_cases hj : j ∈ N.E
  · simp only [isoLinear, LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte]
    have hiff : (e.toEquiv.symm ⟨j, hj⟩).val ∈ B ↔ j ∈ e.image B :=
      ⟨fun h ↦ ⟨⟨j, hj⟩, ⟨_, h, Equiv.apply_symm_apply _ _⟩, rfl⟩,
        fun ⟨a, ⟨b, hbB, hab⟩, haj⟩ ↦ by
          have ha : a = ⟨j, hj⟩ := Subtype.ext haj
          have hb : e.toEquiv.symm ⟨j, hj⟩ = b := by
            rw [← ha, ← hab]; exact Equiv.symm_apply_apply _ _
          exact hb ▸ hbB⟩
    by_cases h : j ∈ e.image B <;> simp [Set.indicator, h, hiff]
  · simp [isoLinear, Set.indicator, hj,
      show j ∉ e.image B from fun h ↦ hj (e.image_subset_ground B h)]

private lemma ehrhart_mem_eq_zero_of_notMem {t : ℕ} {z : α → ℤ}
    (hz : ∃ x ∈ M.basePolytope, ∀ i, (z i : ℝ) = (t : ℝ) * x i) {i : α} (hi : i ∉ M.E) :
    z i = 0 := by
  obtain ⟨x, hx, hzx⟩ := hz
  have h := hzx i; rw [mem_basePolytope_eq_zero_of_notMem hx hi, mul_zero] at h; exact_mod_cast h

/-- Isomorphic matroids have the same Ehrhart counting function. -/
theorem Iso.ehrhartCount_eq (e : M.Iso N) (t : ℕ) :
    M.ehrhartCount t = N.ehrhartCount t := by
  classical
  rw [ehrhartCount_def, ehrhartCount_def]
  let fwd : (α → ℤ) → (β → ℤ) := fun z j ↦
    if hj : j ∈ N.E then z (e.toEquiv.symm ⟨j, hj⟩).val else 0
  let bwd : (β → ℤ) → (α → ℤ) := fun w i ↦
    if hi : i ∈ M.E then w (e.toEquiv ⟨i, hi⟩).val else 0
  refine Set.ncard_congr (fun z _ ↦ fwd z) ?_ ?_ ?_
  · rintro z ⟨x, hx, hzx⟩
    refine ⟨isoLinear e x, isoLinear_mem e hx, fun j ↦ ?_⟩
    by_cases hj : j ∈ N.E <;> simp [fwd, isoLinear, hj, hzx]
  · intro z₁ z₂ hz₁ hz₂ hEq
    ext i; by_cases hi : i ∈ M.E
    · have h := congr_fun hEq (e.toEquiv ⟨i, hi⟩).val
      simp only [fwd, (e.toEquiv ⟨i, hi⟩).property, ↓reduceDIte] at h
      rwa [show e.toEquiv.symm ⟨(e.toEquiv ⟨i, hi⟩).val, (e.toEquiv ⟨i, hi⟩).property⟩ =
          ⟨i, hi⟩ from
        e.toEquiv.symm_apply_apply ⟨i, hi⟩] at h
    · rw [ehrhart_mem_eq_zero_of_notMem hz₁ hi, ehrhart_mem_eq_zero_of_notMem hz₂ hi]
  · rintro w ⟨y, hy, hwy⟩
    refine ⟨bwd w, ⟨isoLinear e.symm y, isoLinear_mem e.symm hy, fun i ↦ ?_⟩, ?_⟩
    · by_cases hi : i ∈ M.E <;> simp [bwd, isoLinear, hi, hwy]
    · ext j; by_cases hj : j ∈ N.E
      · simp only [fwd, bwd, hj, ↓reduceDIte, (e.toEquiv.symm ⟨j, hj⟩).property]
        rw [show e.toEquiv ⟨(e.toEquiv.symm ⟨j, hj⟩).val, (e.toEquiv.symm ⟨j, hj⟩).property⟩ =
            ⟨j, hj⟩ from
          e.toEquiv.apply_symm_apply ⟨j, hj⟩]
      · simp [fwd, hj, (ehrhart_mem_eq_zero_of_notMem ⟨y, hy, hwy⟩ hj).symm]

/-- Isomorphic matroids have the same base polytope affine dimension. -/
theorem Iso.basePolytopeDim_eq [Finite α] (e : M.Iso N) :
    M.basePolytopeDim = N.basePolytopeDim := by
  classical
  let _ := Fintype.ofFinite α
  have himg : isoLinear e '' M.basePolytope = N.basePolytope := by
    ext y; refine ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ isoLinear_mem e hx, fun hy ↦
      ⟨isoLinear e.symm y, isoLinear_mem e.symm hy, ?_⟩⟩
    ext j; by_cases hj : j ∈ N.E
    · simp only [isoLinear, LinearMap.coe_mk, AddHom.coe_mk, hj, ↓reduceDIte,
        (e.toEquiv.symm ⟨j, hj⟩).property, Iso.symm_toEquiv, Equiv.symm_symm]
      rw [show e.toEquiv ⟨(e.toEquiv.symm ⟨j, hj⟩).val, (e.toEquiv.symm ⟨j, hj⟩).property⟩ =
          ⟨j, hj⟩ from
        e.toEquiv.apply_symm_apply ⟨j, hj⟩]
    · simp [isoLinear, hj, (mem_basePolytope_eq_zero_of_notMem hy hj).symm]
  have hmap : (vectorSpan ℝ M.basePolytope).map (isoLinear e) = vectorSpan ℝ N.basePolytope := by
    rw [← himg]
    simpa using AffineMap.map_vectorSpan (f := (isoLinear e).toAffineMap) (s := M.basePolytope)
  have hinj : Set.InjOn (isoLinear e) (vectorSpan ℝ M.basePolytope) := fun u hu v hv hEq ↦ by
    ext i; by_cases hi : i ∈ M.E
    · have h := congr_fun hEq (e.toEquiv ⟨i, hi⟩).val
      simp only [isoLinear, LinearMap.coe_mk, AddHom.coe_mk, (e.toEquiv ⟨i, hi⟩).property,
        ↓reduceDIte] at h
      rwa [show e.toEquiv.symm ⟨(e.toEquiv ⟨i, hi⟩).val, (e.toEquiv ⟨i, hi⟩).property⟩ =
          ⟨i, hi⟩ from
        e.toEquiv.symm_apply_apply ⟨i, hi⟩] at h
    · rw [(vectorSpan_basePolytope_le_groundHyperplane M hu).1 i hi,
        (vectorSpan_basePolytope_le_groundHyperplane M hv).1 i hi]
  rw [basePolytopeDim_def, basePolytopeDim_def, ← hmap,
    show (vectorSpan ℝ M.basePolytope).map (isoLinear e) =
      LinearMap.range ((isoLinear e).domRestrict (vectorSpan ℝ M.basePolytope)) by
        ext y; simp [Submodule.mem_map]]
  exact (LinearEquiv.ofInjective ((isoLinear e).domRestrict (vectorSpan ℝ M.basePolytope))
    fun u v h ↦ Subtype.ext (hinj u.property v.property h)).finrank_eq

/-- Isomorphic matroids are simultaneously Ehrhart positive. -/
theorem Iso.isEhrhartPositive_iff [Finite α] (e : M.Iso N) :
    M.IsEhrhartPositive ↔ N.IsEhrhartPositive := by
  simp only [Matroid.isEhrhartPositive_iff, e.ehrhartCount_eq, e.basePolytopeDim_eq]

private lemma coloopShiftEquiv_unimodular (c : α) :
    LatticePolytope.IsUnimodularAffineEquiv
      (AffineEquiv.constVAdd ℝ (α → ℝ) (Set.indicator {c} (1 : α → ℝ))) := by
  classical
  let sZ : α → ℤ := fun i ↦ if i = c then 1 else 0
  have hs : LatticePolytope.intCast sZ = Set.indicator {c} (1 : α → ℝ) := by
    ext i; by_cases hic : i = c <;> simp [sZ, Set.indicator, hic]
  refine ⟨fun z ↦ ⟨sZ + z, ?_⟩, fun w ↦ ⟨-sZ + w, ?_⟩⟩
  · rw [LatticePolytope.intCast_add, hs]; rfl
  · ext i; by_cases hic : i = c <;> simp [sZ, hic]

private lemma image_coloopShiftEquiv {c : α} (hc : M.IsColoop c) :
    (AffineEquiv.constVAdd ℝ (α → ℝ) (Set.indicator {c} (1 : α → ℝ))) '' (M ＼ {c}).basePolytope =
      M.basePolytope := by
  rw [basePolytope_of_isColoop hc]; ext x; simp [add_comm]

/-- Deleting a coloop `c` preserves the Ehrhart counting function of `M`. -/
theorem ehrhartCount_delete_coloop {c : α} (hc : M.IsColoop c) (t : ℕ) :
    (M ＼ {c}).ehrhartCount t = M.ehrhartCount t := by
  rw [ehrhartCount_eq_ehrCount, ehrhartCount_eq_ehrCount, ← image_coloopShiftEquiv hc,
    LatticePolytope.ehrCount_image_affineEquiv (coloopShiftEquiv_unimodular c)]

/-- Deleting a coloop `c` preserves the base polytope affine dimension. -/
theorem basePolytopeDim_delete_coloop {c : α} (hc : M.IsColoop c) :
    (M ＼ {c}).basePolytopeDim = M.basePolytopeDim := by
  rw [basePolytopeDim_eq_affineDim, basePolytopeDim_eq_affineDim, ← image_coloopShiftEquiv hc,
    LatticePolytope.affineDim_image_affineEquiv]

/-- Deleting a coloop `c` preserves Ehrhart positivity. -/
theorem isEhrhartPositive_delete_coloop_iff {c : α} (hc : M.IsColoop c) :
    (M ＼ {c}).IsEhrhartPositive ↔ M.IsEhrhartPositive := by
  simp only [isEhrhartPositive_iff, ehrhartCount_delete_coloop hc,
    basePolytopeDim_delete_coloop hc]

/-- Deleting a loop `l` preserves the Ehrhart counting function of `M`. -/
theorem ehrhartCount_delete_loop {l : α} (hl : M.IsLoop l) (t : ℕ) :
    (M ＼ {l}).ehrhartCount t = M.ehrhartCount t := by
  rw [ehrhartCount_def, ehrhartCount_def, ← basePolytope_of_isLoop hl]

/-- Deleting a loop `l` preserves the base polytope affine dimension. -/
theorem basePolytopeDim_delete_loop {l : α} (hl : M.IsLoop l) :
    (M ＼ {l}).basePolytopeDim = M.basePolytopeDim := by
  rw [basePolytopeDim_def, basePolytopeDim_def, ← basePolytope_of_isLoop hl]

/-- Deleting a loop `l` preserves Ehrhart positivity. -/
theorem isEhrhartPositive_delete_loop_iff {l : α} (hl : M.IsLoop l) :
    (M ＼ {l}).IsEhrhartPositive ↔ M.IsEhrhartPositive := by
  simp only [isEhrhartPositive_iff, ehrhartCount_delete_loop hl, basePolytopeDim_delete_loop hl]

private lemma isSeparator_rk_split [Finite α] {S : Set α} (hS : M.IsSeparator S) (X : Set α) :
    M.rk X = M.rk (X ∩ S) + M.rk (X ∩ (M.E \ S)) := by
  have hdj : Disjoint (M ↾ S).E (M ↾ (M.E \ S)).E := by
    rw [restrict_ground_eq, restrict_ground_eq]; exact disjoint_sdiff_right
  have hM : M = (M ↾ S).disjointSum (M ↾ (M.E \ S)) hdj := hS.eq_disjointSum
  have hrk := congr_arg (fun N : Matroid α ↦ N.rk X) hM
  rw [disjointSum_rk hdj ((M ↾ S).isRkFinite_set X) ((M ↾ (M.E \ S)).isRkFinite_set X),
    restrict_rk_eq', restrict_rk_eq'] at hrk
  exact hrk

/-- Across a separator `S` of `M`, the Ehrhart counting function factors multiplicatively as the
product of the Ehrhart counting functions of `M ↾ S` and `M ↾ (M.E \ S)`. -/
theorem ehrhartCount_of_isSeparator [Finite α] {S : Set α} (hS : M.IsSeparator S) (t : ℕ) :
    M.ehrhartCount t = (M ↾ S).ehrhartCount t * (M ↾ (M.E \ S)).ehrhartCount t := by
  classical
  let _ := Fintype.ofFinite α
  rw [ehrhartCount_eq_card_rankIneq, ehrhartCount_eq_card_rankIneq, ehrhartCount_eq_card_rankIneq,
    ← Set.ncard_prod]
  have htrankZ : (t : ℤ) * (M ↾ S).rank + (t : ℤ) * (M ↾ (M.E \ S)).rank = (t : ℤ) * M.rank := by
    have hZ : ((M ↾ S).rank : ℤ) + ((M ↾ (M.E \ S)).rank : ℤ) = (M.rank : ℤ) := by
      have h1 : (M ↾ S).rank = M.rk S := by
        rw [← rk_ground, restrict_ground_eq, restrict_rk_eq', inter_self]
      have h2 : (M ↾ (M.E \ S)).rank = M.rk (M.E \ S) := by
        rw [← rk_ground, restrict_ground_eq, restrict_rk_eq', inter_self]
      exact_mod_cast (h1 ▸ h2 ▸ (isSeparator_iff_rk_add_rk_compl_eq_rank.mp hS).2)
    linear_combination (t : ℤ) * hZ
  refine (Set.ncard_congr (fun p : (α → ℤ) × (α → ℤ) ↦ fun _ ↦ p.1 + p.2) ?_ ?_ ?_).symm
  · rintro ⟨z₁, z₂⟩ ⟨hz₁, hz₂⟩
    refine ⟨fun i ↦ add_nonneg (hz₁.1 i) (hz₂.1 i), by
      simp only [Pi.add_apply, Finset.sum_add_distrib, hz₁.2.1, hz₂.2.1]; linarith, fun T ↦ ?_⟩
    simp only [Pi.add_apply, Finset.sum_add_distrib]
    have h1 := hz₁.2.2 T; have h2 := hz₂.2.2 T; rw [restrict_rk_eq'] at h1 h2
    have hZ : (M.rk ((T : Set α) ∩ S) : ℤ) + (M.rk ((T : Set α) ∩ (M.E \ S)) : ℤ) =
        (M.rk (T : Set α) : ℤ) := by exact_mod_cast (isSeparator_rk_split hS (T : Set α)).symm
    have : (t : ℤ) * M.rk ((T : Set α) ∩ S) + (t : ℤ) * M.rk ((T : Set α) ∩ (M.E \ S)) =
        (t : ℤ) * M.rk (T : Set α) := by linear_combination (t : ℤ) * hZ
    linarith
  · rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ ⟨hu₁, hu₂⟩ ⟨hv₁, hv₂⟩ hEq
    have hfst : ∀ (w₁ w₂ : α → ℤ),
        ((∀ i, 0 ≤ w₁ i) ∧ (∑ i, w₁ i = (t * (M ↾ S).rank : ℤ)) ∧
          ∀ T : Finset α, ∑ i ∈ T, w₁ i ≤ (t * (M ↾ S).rk (T : Set α) : ℤ)) →
        ((∀ i, 0 ≤ w₂ i) ∧ (∑ i, w₂ i = (t * (M ↾ (M.E \ S)).rank : ℤ)) ∧
          ∀ T : Finset α, ∑ i ∈ T, w₂ i ≤ (t * (M ↾ (M.E \ S)).rk (T : Set α) : ℤ)) →
        ∀ i, w₁ i = if i ∈ S then (w₁ + w₂) i else 0 := fun w₁ w₂ hw₁ hw₂ i ↦ by
      by_cases hiS : i ∈ S
      · have hnot : i ∉ (M ↾ (M.E \ S)).E := by rw [restrict_ground_eq]; exact fun h ↦ h.2 hiS
        simp [hiS, ehrhartLatticeSet_eq_zero_of_notMem hw₂ hnot]
      · simp [hiS, ehrhartLatticeSet_eq_zero_of_notMem hw₁ (by rwa [restrict_ground_eq])]
    have h1 : u₁ = v₁ := funext fun i ↦ by
      rw [hfst u₁ u₂ hu₁ hu₂ i, hfst v₁ v₂ hv₁ hv₂ i, show u₁ + u₂ = v₁ + v₂ from hEq]
    subst h1; exact Prod.ext rfl (funext fun i ↦ by
      have h := congr_fun hEq i; simp only [Pi.add_apply] at h; linarith)
  · intro z hz
    let res : Set α → (α → ℤ) := fun U i ↦ if i ∈ U then z i else 0
    have hres_rk : ∀ (U : Set α) (T : Finset α),
        ∑ i ∈ T, res U i ≤ (t * (M ↾ U).rk (T : Set α) : ℤ) := fun U T ↦ by
      rw [show ∑ i ∈ T, res U i = ∑ i ∈ T with i ∈ U, z i from (Finset.sum_filter _ _).symm,
        restrict_rk_eq',
        show (T : Set α) ∩ U = ((T.filter (· ∈ U) : Finset α) : Set α) by ext i; simp]
      exact hz.2.2 (T.filter (· ∈ U))
    have hres_tot : ∀ U : Set α, ∑ i : α, res U i ≤ (t * (M ↾ U).rank : ℤ) := fun U ↦ by
      have h := hres_rk U Finset.univ
      rwa [Finset.coe_univ, ← rk_inter_ground, univ_inter, rk_ground] at h
    have hsum_add : ∑ i : α, res S i + ∑ i : α, res (M.E \ S) i = ∑ i : α, z i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        by_cases hiS : i ∈ S
        · simp [res, hiS]
        · by_cases hiE : i ∈ M.E <;> simp [res, hiS, hiE, ehrhartLatticeSet_eq_zero_of_notMem hz]
    have hle₁ := hres_tot S; have hle₂ := hres_tot (M.E \ S)
    refine ⟨(res S, res (M.E \ S)),
      ⟨⟨fun i ↦ by by_cases h : i ∈ S <;> simp [res, h, hz.1 i],
          by linarith [hz.2.1], hres_rk S⟩,
        ⟨fun i ↦ by by_cases h : i ∈ M.E \ S <;> simp [res, h, hz.1 i],
          by linarith [hz.2.1], hres_rk (M.E \ S)⟩⟩,
      funext fun i ↦ by
        by_cases hiS : i ∈ S
        · simp [res, hiS]
        · by_cases hiE : i ∈ M.E <;> simp [res, hiS, hiE, ehrhartLatticeSet_eq_zero_of_notMem hz]⟩

/-- Across a separator `S` of `M`, the base polytope affine dimension splits additively as the sum
of the dimensions of `M ↾ S` and `M ↾ (M.E \ S)`. -/
theorem basePolytopeDim_of_isSeparator [Finite α] {S : Set α} (hS : M.IsSeparator S) :
    M.basePolytopeDim = (M ↾ S).basePolytopeDim + (M ↾ (M.E \ S)).basePolytopeDim := by
  classical
  let _ := Fintype.ofFinite α
  have hdj : Disjoint (M ↾ S).E (M ↾ (M.E \ S)).E := by
    rw [restrict_ground_eq, restrict_ground_eq]; exact disjoint_sdiff_right
  have hpoly : M.basePolytope =
      {x : α → ℝ | ∃ y ∈ (M ↾ S).basePolytope, ∃ z ∈ (M ↾ (M.E \ S)).basePolytope, y + z = x} := by
    conv_lhs => rw [hS.eq_disjointSum]
    exact basePolytope_disjointSum_eq_sum (M ↾ S) (M ↾ (M.E \ S)) hdj
  have hvs_sup : vectorSpan ℝ M.basePolytope =
      vectorSpan ℝ (M ↾ S).basePolytope ⊔ vectorSpan ℝ (M ↾ (M.E \ S)).basePolytope := by
    rw [hpoly]
    refine le_antisymm ?_ (sup_le ?_ ?_)
    · rw [vectorSpan_def, Submodule.span_le]
      rintro v ⟨_, ⟨x₁, hx₁, x₂, hx₂, rfl⟩, _, ⟨y₁, hy₁, y₂, hy₂, rfl⟩, rfl⟩; dsimp only
      rw [show (x₁ + x₂) -ᵥ (y₁ + y₂) = (x₁ -ᵥ y₁) + (x₂ -ᵥ y₂) by simp only [vsub_eq_sub]; abel]
      exact Submodule.add_mem_sup (vsub_mem_vectorSpan ℝ hx₁ hy₁) (vsub_mem_vectorSpan ℝ hx₂ hy₂)
    · obtain ⟨z₀, hz₀⟩ := basePolytope_nonempty (M ↾ (M.E \ S))
      rw [vectorSpan_def, Submodule.span_le]; rintro v ⟨x₁, hx₁, y₁, hy₁, rfl⟩; dsimp only
      rw [show x₁ -ᵥ y₁ = (x₁ + z₀) -ᵥ (y₁ + z₀) by simp only [vsub_eq_sub]; abel]
      exact vsub_mem_vectorSpan ℝ ⟨x₁, hx₁, z₀, hz₀, rfl⟩ ⟨y₁, hy₁, z₀, hz₀, rfl⟩
    · obtain ⟨y₀, hy₀⟩ := basePolytope_nonempty (M ↾ S)
      rw [vectorSpan_def, Submodule.span_le]; rintro v ⟨x₂, hx₂, y₂, hy₂, rfl⟩; dsimp only
      rw [show x₂ -ᵥ y₂ = (y₀ + x₂) -ᵥ (y₀ + y₂) by simp only [vsub_eq_sub]; abel]
      exact vsub_mem_vectorSpan ℝ ⟨y₀, hy₀, x₂, hx₂, rfl⟩ ⟨y₀, hy₀, y₂, hy₂, rfl⟩
  have hdisj : Disjoint (vectorSpan ℝ (M ↾ S).basePolytope)
      (vectorSpan ℝ (M ↾ (M.E \ S)).basePolytope) :=
    Submodule.disjoint_def.mpr fun v hv₁ hv₂ ↦ funext fun i ↦
      if hiS : i ∈ S then (vectorSpan_basePolytope_le_groundHyperplane (M ↾ (M.E \ S)) hv₂).1 i
        (by simp [restrict_ground_eq, hiS])
      else (vectorSpan_basePolytope_le_groundHyperplane (M ↾ S) hv₁).1 i
        (by simp [restrict_ground_eq, hiS])
  rw [basePolytopeDim_def, basePolytopeDim_def, basePolytopeDim_def, hvs_sup]
  have hadd := Submodule.finrank_sup_add_finrank_inf_eq (vectorSpan ℝ (M ↾ S).basePolytope)
    (vectorSpan ℝ (M ↾ (M.E \ S)).basePolytope)
  rwa [disjoint_iff.mp hdisj, finrank_bot, add_zero] at hadd

private lemma poly_mul_pos_coeffs {p q : Polynomial ℝ} {d₁ d₂ : ℕ}
    (hpdeg : p.natDegree = d₁) (hqdeg : q.natDegree = d₂)
    (hp : ∀ k ≤ d₁, 0 < p.coeff k) (hq : ∀ k ≤ d₂, 0 < q.coeff k) :
    (p * q).natDegree = d₁ + d₂ ∧ ∀ k ≤ d₁ + d₂, 0 < (p * q).coeff k := by
  have hp0 : p ≠ 0 := fun h0 ↦ by have := hp 0 (Nat.zero_le d₁); simp [h0] at this
  have hq0 : q ≠ 0 := fun h0 ↦ by have := hq 0 (Nat.zero_le d₂); simp [h0] at this
  refine ⟨by rw [Polynomial.natDegree_mul hp0 hq0, hpdeg, hqdeg], fun k hk ↦ ?_⟩
  rw [Polynomial.coeff_mul]
  have hnonneg : ∀ x ∈ Finset.antidiagonal k, 0 ≤ p.coeff x.1 * q.coeff x.2 := fun x _ ↦
    mul_nonneg
      (if h : x.1 ≤ d₁ then (hp x.1 h).le
        else by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)])
      (if h : x.2 ≤ d₂ then (hq x.2 h).le
        else by rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)])
  have hmem : (min k d₁, k - min k d₁) ∈ Finset.antidiagonal k := by
    rw [Finset.mem_antidiagonal]; exact Nat.add_sub_of_le (min_le_left k d₁)
  exact lt_of_lt_of_le (mul_pos (hp (min k d₁) (min_le_right k d₁)) (hq (k - min k d₁) (by omega)))
    (Finset.single_le_sum hnonneg hmem)

/-- Ehrhart positivity is preserved under direct-sum decompositions across a separator `S`. -/
theorem IsEhrhartPositive.of_isSeparator [Finite α] {S : Set α} (hS : M.IsSeparator S)
    (h₁ : (M ↾ S).IsEhrhartPositive) (h₂ : (M ↾ (M.E \ S)).IsEhrhartPositive) :
    M.IsEhrhartPositive := by
  obtain ⟨p, hp_ehr, hp_deg, hp_pos⟩ := h₁
  obtain ⟨q, hq_ehr, hq_deg, hq_pos⟩ := h₂
  obtain ⟨hdeg, hpos⟩ := poly_mul_pos_coeffs hp_deg hq_deg hp_pos hq_pos
  refine ⟨p * q, fun t ↦ ?_, by rw [hdeg, basePolytopeDim_of_isSeparator hS],
    by rwa [basePolytopeDim_of_isSeparator hS]⟩
  rw [Polynomial.eval_mul, hp_ehr t, hq_ehr t, ehrhartCount_of_isSeparator hS t, Nat.cast_mul]

/-! ### 6. Base Cases and Non-Vacuity Witnesses -/

private lemma isEhrhartPositive_of_subsingleton_bases (hsub : {B | M.IsBase B}.Subsingleton) :
    M.IsEhrhartPositive := by
  classical
  obtain ⟨B₀, hB₀⟩ := M.exists_isBase
  have hP : M.basePolytope = {baseIndicator B₀} := by
    rw [basePolytope_def,
      show (fun B : Set α ↦ Set.indicator B (1 : α → ℝ)) '' {B | M.IsBase B} =
        {baseIndicator B₀} by
        ext y; exact ⟨fun ⟨B, hB, h⟩ ↦ h ▸ congr_arg baseIndicator (hsub hB hB₀),
          fun h ↦ ⟨B₀, hB₀, h.symm⟩⟩, convexHull_singleton]
  have hdim : M.basePolytopeDim = 0 := by
    rw [basePolytopeDim_def, hP, vectorSpan_singleton, finrank_bot]
  have hehr : ∀ t : ℕ, M.ehrhartCount t = 1 := fun t ↦ by
    rw [ehrhartCount_def, hP]
    let z₀ : α → ℤ := fun i ↦ if i ∈ B₀ then (t : ℤ) else 0
    rw [show {z : α → ℤ | ∃ x ∈ ({baseIndicator B₀} : Set (α → ℝ)),
        ∀ i, (z i : ℝ) = (t : ℝ) * x i} = {z₀} by
      ext z; simp only [mem_ofPred_eq, mem_singleton_iff, exists_eq_left]
      exact ⟨fun hz ↦ funext fun i ↦ by
        have h := hz i; by_cases hi : i ∈ B₀
        · simp only [hi, baseIndicator_apply_of_mem, mul_one] at h
          have : z i = t := Int.cast_injective (by simpa using h : (z i : ℝ) = ((t : ℤ) : ℝ))
          simp [z₀, hi, this]
        · rw [baseIndicator_apply_of_notMem hi, mul_zero] at h
          simp [z₀, hi, (by exact_mod_cast h : z i = 0)],
        fun h ↦ h ▸ fun i ↦ by by_cases hi : i ∈ B₀ <;> simp [z₀, hi]⟩, ncard_singleton]
  refine ⟨1, fun t ↦ by simp [hehr t], by simp [hdim], fun k hk ↦ ?_⟩
  rw [hdim] at hk; rw [Nat.le_zero.mp hk]; simp

/-- Every rank-`0` matroid is Ehrhart positive (with constant Ehrhart polynomial `1`). -/
theorem isEhrhartPositive_of_rank_eq_zero [Finite α] (hr : M.rank = 0) : M.IsEhrhartPositive :=
  isEhrhartPositive_of_subsingleton_bases fun B₁ hB₁ B₂ hB₂ ↦ by
    rw [(ncard_eq_zero (Set.toFinite B₁)).mp (hB₁.ncard_eq_rank.trans hr),
      (ncard_eq_zero (Set.toFinite B₂)).mp (hB₂.ncard_eq_rank.trans hr)]

/-- Every free matroid (`M.rank = M.E.ncard`) is Ehrhart positive (with constant Ehrhart polynomial
`1`). -/
theorem isEhrhartPositive_of_rank_eq_ground [Finite α] (hr : M.rank = M.E.ncard) :
    M.IsEhrhartPositive :=
  isEhrhartPositive_of_subsingleton_bases fun B₁ hB₁ B₂ hB₂ ↦ by
    rw [eq_of_subset_of_ncard_le hB₁.subset_ground (by rw [hB₁.ncard_eq_rank, hr])
        (Set.toFinite M.E),
      eq_of_subset_of_ncard_le hB₂.subset_ground (by rw [hB₂.ncard_eq_rank, hr])
        (Set.toFinite M.E)]

private lemma ehrhartCount_unifOn_one [Finite α] {E : Set α} (hE : E.Nonempty) (t : ℕ) :
    (unifOn E 1).ehrhartCount t = (t + E.ncard - 1).choose (E.ncard - 1) := by
  classical
  let _ := Fintype.ofFinite α
  have h1le : 1 ≤ E.ncard := (ncard_pos (Set.toFinite E)).mpr hE
  have hrank : (unifOn E 1).rank = 1 := by
    rw [← rk_ground, unifOn_ground, unifOn_rk_eq (Set.toFinite E), inter_self, min_eq_right h1le]
  rw [ehrhartCount_eq_card_rankIneq]
  let S : Set (α → ℤ) := {z | (∀ i, 0 ≤ z i) ∧ (∀ i ∉ E, z i = 0) ∧ ∑ i, z i = (t : ℤ)}
  rw [show {z : α → ℤ | (∀ i, 0 ≤ z i) ∧ (∑ i, z i = (t * (unifOn E 1).rank : ℤ)) ∧
      ∀ T : Finset α, ∑ i ∈ T, z i ≤ (t * (unifOn E 1).rk (T : Set α) : ℤ)} = S by
    ext z; simp only [S, mem_ofPred_eq, hrank, Nat.cast_one, mul_one]
    refine ⟨fun ⟨h0, hsum, hrk⟩ ↦ ⟨h0, fun i hi ↦
      ehrhartLatticeSet_eq_zero_of_notMem ⟨h0, by simp [hrank, hsum], hrk⟩
        (by simpa [unifOn_ground] using hi), hsum⟩,
      fun ⟨h0, hout, hsum⟩ ↦ ⟨h0, hsum, fun T ↦ ?_⟩⟩
    rw [unifOn_rk_eq (Set.toFinite E)]
    by_cases hne : ((T : Set α) ∩ E).Nonempty
    · rw [min_eq_right ((ncard_pos (Set.toFinite _)).mpr hne), Nat.cast_one, mul_one, ← hsum]
      exact Finset.sum_le_univ_sum_of_nonneg h0
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne, ncard_empty, min_eq_left (Nat.zero_le 1), Nat.cast_zero, mul_zero]
      exact (Finset.sum_eq_zero fun i hiT ↦ hout i fun hiE ↦ notMem_empty i (hne ▸ ⟨hiT, hiE⟩)).le]
  have hsum_restrict : ∀ f : α → ℤ, (∀ i ∉ E, f i = 0) →
      ∑ i : α, f i = ∑ x : E, f x.val := fun f hf ↦ by
    rw [← Finset.sum_subtype (Finset.univ.filter (· ∈ E)) (fun _ ↦ by simp) f]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦
      hf i (by simpa using hi)).symm
  let eE : Sym E t ≃ S :=
    { toFun := fun s ↦ ⟨fun i ↦ if hi : i ∈ E then (Multiset.count ⟨i, hi⟩ s.val : ℤ) else 0,
        fun i ↦ by by_cases hi : i ∈ E <;> simp [hi], fun i hi ↦ by simp [hi], by
          rw [hsum_restrict _ fun i hi ↦ by simp [hi]]
          have h1 : ∑ x : E, (if hi : x.val ∈ E then
              (Multiset.count ⟨x.val, hi⟩ s.val : ℤ) else 0) =
              ∑ x : E, (Multiset.count x s.val : ℤ) :=
            Finset.sum_congr rfl fun x _ ↦ by simp [x.property]
          rw [h1, ← Nat.cast_sum,
            show ∑ x : E, Multiset.count x s.val = Multiset.card s.val by
              rw [← Multiset.toFinset_sum_count_eq s.val]
              exact (Finset.sum_subset (Finset.subset_univ _) fun x _ hx ↦
                Multiset.count_eq_zero.mpr (by simpa using hx)).symm, s.property]⟩
      invFun := fun z ↦ ⟨Finset.univ.sum fun x : E ↦ Multiset.replicate (z.val x.val).toNat x, by
        rw [Multiset.card_sum]; simp only [Multiset.card_replicate]
        exact_mod_cast (show ((∑ x : E, (z.val x.val).toNat : ℕ) : ℤ) = (t : ℤ) by
          rw [Nat.cast_sum, Finset.sum_congr rfl fun x _ ↦ Int.toNat_of_nonneg (z.property.1 x.val),
            ← hsum_restrict z.val z.property.2.1, z.property.2.2])⟩
      left_inv := fun s ↦ Subtype.ext <| by
        ext x; simp only [Multiset.count_sum', Multiset.count_replicate]
        rw [Finset.sum_eq_single x (fun _ _ hyx ↦ by simp [hyx])
          (fun hx ↦ absurd (Finset.mem_univ x) hx)]
        simp [x.property]
      right_inv := fun z ↦ Subtype.ext <| funext fun i ↦ by
        by_cases hi : i ∈ E
        · simp only [hi, ↓reduceDIte, Multiset.count_sum', Multiset.count_replicate]
          rw [Finset.sum_eq_single (⟨i, hi⟩ : E) (fun _ _ hy ↦ by simp [hy])
            (fun h ↦ absurd (Finset.mem_univ _) h)]
          simp [Int.toNat_of_nonneg (z.property.1 i)]
        · simp [hi, (z.property.2.1 i hi).symm] }
  rw [← Nat.card_coe_set_eq, Nat.card_congr eE.symm, Nat.card_eq_fintype_card,
    Sym.card_sym_eq_choose, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, add_comm E.ncard t,
    show t + E.ncard - 1 = t + (E.ncard - 1) by omega, Nat.choose_symm_add]

private lemma ehrhartPoly_simplex (d : ℕ) :
    ∃ p : Polynomial ℝ,
      (∀ t : ℕ, p.eval (t : ℝ) = (((t + d).choose d : ℕ) : ℝ)) ∧
      p.natDegree = d ∧ ∀ k ≤ d, 0 < p.coeff k := by
  let q : Polynomial ℝ := ∏ j ∈ Finset.range d, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))
  have hq : ∀ m : ℕ,
      (∏ j ∈ Finset.range m, (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))).natDegree = m ∧
      ∀ k ≤ m, 0 < (∏ j ∈ Finset.range m,
        (Polynomial.X + Polynomial.C ((j + 1 : ℕ) : ℝ))).coeff k := fun m ↦ by
    induction m with
    | zero => exact ⟨by simp, fun k hk ↦ by rw [Nat.le_zero.mp hk]; simp⟩
    | succ m ih =>
      rw [Finset.prod_range_succ]
      exact poly_mul_pos_coeffs ih.1 (Polynomial.natDegree_X_add_C _) ih.2 fun k hk ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
        · rw [Polynomial.coeff_add, Polynomial.coeff_X_zero, Polynomial.coeff_C_zero, zero_add]
          positivity
        · rw [Polynomial.coeff_add, Polynomial.coeff_X_one,
            Polynomial.coeff_C_of_ne_zero (by omega)]
          norm_num
  have hq_eval : ∀ t : ℕ,
      q.eval (t : ℝ) = ((Nat.factorial d : ℕ) : ℝ) * (((t + d).choose d : ℕ) : ℝ) := fun t ↦ by
    have hprod : ∀ m : ℕ,
        (∏ j ∈ Finset.range m, ((t : ℝ) + ((j + 1 : ℕ) : ℝ))) =
          ((Nat.factorial m : ℕ) : ℝ) * (((t + m).choose m : ℕ) : ℝ) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, Nat.factorial_succ]
        have hch : (t + (m + 1)).choose (m + 1) * (m + 1) = (t + (m + 1)) * (t + m).choose m := by
          have := Nat.add_one_mul_choose_eq (t + m) m
          rw [show t + (m + 1) = t + m + 1 by omega]; linarith
        have hchR := congr_arg (Nat.cast (R := ℝ)) hch; push_cast at hchR ⊢; nlinarith
    simp only [q, Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    exact hprod d
  let c : ℝ := ((Nat.factorial d : ℕ) : ℝ)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos d))
  refine ⟨Polynomial.C c * q, fun t ↦ ?_, by rw [Polynomial.natDegree_C_mul hc_pos.ne', (hq d).1],
    fun k hk ↦ by rw [Polynomial.coeff_C_mul]; exact mul_pos hc_pos ((hq d).2 k hk)⟩
  rw [Polynomial.eval_mul, Polynomial.eval_C, hq_eval t, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d)), one_mul]

/-- Every rank-`1` uniform matroid `unifOn E 1` on a nonempty ground set `E` is Ehrhart positive. -/
theorem isEhrhartPositive_unifOn_one [Finite α] {E : Set α} (hE : E.Nonempty) :
    (unifOn E 1).IsEhrhartPositive := by
  have hEcard_pos : 0 < E.ncard := (ncard_pos (Set.toFinite E)).mpr hE
  rcases eq_or_lt_of_le (show 1 ≤ E.ncard from hEcard_pos) with h1 | h2
  · exact isEhrhartPositive_of_rank_eq_ground (by
      rw [unifOn_ground, ← rk_ground, unifOn_ground, unifOn_rk_eq (Set.toFinite E), inter_self,
        ← h1, min_self])
  · have hconn : (unifOn E 1).Connected := unifOn_connected_of_pos le_rfl (by
      rw [← (Set.toFinite E).cast_ncard_eq]; exact Nat.cast_le.mpr h2)
    have hdim : (unifOn E 1).basePolytopeDim = E.ncard - 1 := by
      simpa [unifOn_ground] using
        @basePolytopeDim_eq_card_sub_one_of_connected _ (unifOn E 1) _ hconn
    obtain ⟨p, hp_eval, hp_deg, hp_pos⟩ := ehrhartPoly_simplex (E.ncard - 1)
    refine ⟨p, fun t ↦ ?_, by rw [hp_deg, hdim], by rwa [hdim]⟩
    rw [ehrhartCount_unifOn_one hE t, hp_eval t, show t + (E.ncard - 1) = t + E.ncard - 1 by omega]

/-- Every corank-`1` uniform matroid `unifOn E (E.ncard - 1)` on a nonempty ground set `E` is
Ehrhart positive. -/
theorem isEhrhartPositive_unifOn_sub_one [Finite α] {E : Set α} (hE : E.Nonempty) :
    (unifOn E (E.ncard - 1)).IsEhrhartPositive := by
  classical
  let _ := Fintype.ofFinite α
  have h1le : 1 ≤ E.ncard := (ncard_pos (Set.toFinite E)).mpr hE
  let negEquiv : (α → ℝ) ≃ᵃ[ℝ] (α → ℝ) :=
    (LinearEquiv.neg ℝ (M := α → ℝ)).toAffineEquiv.trans
      (AffineEquiv.constVAdd ℝ (α → ℝ) (baseIndicator E))
  have hneg_apply : ∀ x : α → ℝ, negEquiv x = baseIndicator E - x := fun x ↦ by
    ext i; simp [negEquiv, sub_eq_add_neg]
  have hneg_symm : ∀ x : α → ℝ, negEquiv.symm x = baseIndicator E - x := fun x ↦
    negEquiv.injective (by rw [negEquiv.apply_symm_apply, hneg_apply, sub_sub_cancel])
  have hunimod : LatticePolytope.IsUnimodularAffineEquiv negEquiv := by
    let eZ : α → ℤ := fun i ↦ if i ∈ E then 1 else 0
    have heZ : ∀ z : α → ℤ, baseIndicator E - LatticePolytope.intCast z =
        LatticePolytope.intCast (eZ - z) := fun z ↦ by
      ext i; by_cases hi : i ∈ E <;> simp [eZ, hi]
    exact ⟨fun z ↦ ⟨eZ - z, by rw [hneg_apply, heZ]⟩,
      fun w ↦ ⟨eZ - w, by rw [hneg_symm, heZ]⟩⟩
  have hpoly : (unifOn E (E.ncard - 1)).basePolytope = negEquiv '' (unifOn E 1).basePolytope := by
    rw [basePolytope_unifOn_eq (Nat.sub_le _ _), basePolytope_unifOn_eq h1le]
    ext y; simp only [mem_image, mem_ofPred_eq, hneg_apply]
    have hsumE : ∑ i : α, baseIndicator E i = (E.ncard : ℝ) := sum_baseIndicator E
    refine ⟨fun ⟨hy0, hy1, hyout, hysum⟩ ↦ ⟨baseIndicator E - y,
      ⟨fun i ↦ by by_cases hi : i ∈ E <;> simp [hi, hy1 i, hyout],
        fun i ↦ by by_cases hi : i ∈ E <;> simp [hi, hy0 i, hyout],
        fun i hi ↦ by simp [hi, hyout i hi], by
          simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsumE, hysum]
          rw [Nat.cast_sub h1le, Nat.cast_one]; linarith⟩, by ext i; simp⟩,
      fun ⟨x, ⟨hx0, hx1, hxout, hxsum⟩, hxy⟩ ↦ hxy ▸
        ⟨fun i ↦ by by_cases hi : i ∈ E <;> simp [hi, hx1 i, hxout],
          fun i ↦ by by_cases hi : i ∈ E <;> simp [hi, hx0 i, hxout],
          fun i hi ↦ by simp [hi, hxout i hi], by
            simp only [Pi.sub_apply, Finset.sum_sub_distrib, hsumE, hxsum]
            rw [Nat.cast_sub h1le, Nat.cast_one]⟩⟩
  have hehr : ∀ t : ℕ, (unifOn E (E.ncard - 1)).ehrhartCount t = (unifOn E 1).ehrhartCount t :=
    fun t ↦ by
      rw [ehrhartCount_eq_ehrCount, ehrhartCount_eq_ehrCount, hpoly,
        LatticePolytope.ehrCount_image_affineEquiv hunimod]
  have hdim : (unifOn E (E.ncard - 1)).basePolytopeDim = (unifOn E 1).basePolytopeDim := by
    rw [basePolytopeDim_eq_affineDim, basePolytopeDim_eq_affineDim, hpoly,
      LatticePolytope.affineDim_image_affineEquiv]
  exact (by simp only [isEhrhartPositive_iff, hehr, hdim] :
    (unifOn E (E.ncard - 1)).IsEhrhartPositive ↔ (unifOn E 1).IsEhrhartPositive).mpr
    (isEhrhartPositive_unifOn_one hE)

end Ehrhart

/-- Non-vacuity witness: on any finite nontrivial ambient type `α`, there exists a connected
Ehrhart-positive matroid with strictly positive base polytope dimension. -/
theorem exists_isEhrhartPositive (α : Type*) [Finite α] [Nontrivial α] :
    ∃ M : Matroid α, M.Connected ∧ 0 < M.basePolytopeDim ∧ M.IsEhrhartPositive := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hconn : (unifOn {a, b} 1).Connected :=
    unifOn_connected_of_pos le_rfl (by rw [encard_pair hab]; rfl)
  refine ⟨unifOn {a, b} 1, hconn, ?_, isEhrhartPositive_unifOn_one (Set.insert_nonempty a {b})⟩
  rw [@basePolytopeDim_eq_card_sub_one_of_connected _ (unifOn {a, b} 1) _ hconn,
    unifOn_ground, ncard_pair hab]
  omega

end Matroid

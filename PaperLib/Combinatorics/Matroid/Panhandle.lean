module

public import PaperLib.Combinatorics.Matroid.BasePolytopeEhrhart
public import PaperLib.Combinatorics.Matroid.StressedHyperplane

import Mathlib.Data.Finset.Powerset

/-!
# Panhandle Matroids and Ferroni's Upper-Bound Conjecture

This module develops panhandle matroids $\mathrm{Pan}_{r, s, n}$ on `Fin n` (whose diagonal
specialization $s = r$ realizes Ferroni's minimal connected matroid $T_{r, n}$), their
realization as stressed-hyperplane relaxations of disconnected direct sums
$U_{r - 1, s} \oplus U_{1, n - s}$, their connectedness, rank function, base polytope linear
inequalities, Ehrhart lattice-point enumerators, and Ferroni's Ehrhart-coefficient upper-bound
conjecture for connected matroids:

1. **Panhandle matroids (`Matroid.panhandle`)**:
   For $1 \le r \le s < n$, `Matroid.panhandle r s n` is the rank-$r$ matroid on `Fin n` whose
   bases are the $r$-element subsets $B \subseteq \mathrm{Fin}\,n$ meeting the head
   $H_s = \{i \in \mathrm{Fin}\,n \mid i < s\}$ in at least $r - 1$ elements (falling back to
   `unif r n` outside $1 \le r \le s < n$). Specializing $s = r$ yields the minimal connected
   panhandle matroid `panhandle r r n`, and specializing $s = n - 1$ recovers `unif r n`.
2. **Stressed-hyperplane relaxation, independence, and rank
   (`Matroid.panhandle_eq_relaxSet_disjointSum`, `Matroid.panhandle_indep_iff`,
   `Matroid.panhandle_rk_eq`)**:
   In $M_0 = U_{r - 1, H_s} \oplus U_{1, H_s^{\mathrm{c}}}$, the head $H_s$ is a stressed
   hyperplane of size $s$ and $\mathrm{Pan}_{r, s, n} = \mathrm{Rel}_{H_s}(M_0)$. From this we
   derive exact characterizations of independent sets, ambient rank, subset rank, connectedness,
   and base polytope dimension $n - 1$.
3. **Base polytope and Ehrhart lattice-point description (`Matroid.mem_basePolytope_panhandle_iff`,
   `Matroid.ehrhartCount_panhandle_eq_card`)**:
   The base polytope of $\mathrm{Pan}_{r, s, n}$ is cut out inside the $(r, n)$-hypersimplex by the
   single tail inequality $\sum_{i \ge s} x_i \le 1$, and its $t$-th Ehrhart count counts integer
   points $z \in [0, t]^n \cap \mathbb{Z}^n$ with $\sum_i z_i = t r$ and $\sum_{i \ge s} z_i \le t$.
4. **Ferroni's upper-bound conjecture (`Matroid.FerroniEhrhartUpperBoundConjecture`)**:
   Canonical `Prop` definition of the Ehrhart-coefficient upper-bound conjecture for connected
   matroids (the upper-bound half of Conjecture 1.5 in Ferroni, 2022), its conditional
   specialization to panhandle matroids, and concrete non-vacuity and non-paving witnesses, all
   under standard Lean axioms.

## Literature references

- Derek Hanely, Jeremy L. Martin, Daniel McGinnis, Dane Miyata, George D. Nasr,
  Andrés R. Vindas-Meléndez, and Mei Yin, *"Ehrhart Theory of Paving and Panhandle Matroids"*,
  Advances in Geometry **23**(4), 501–526 (2023).
- Luis Ferroni, *"On the Ehrhart Polynomial of Minimal Matroids"*, Discrete & Computational
  Geometry **68**, 255–273 (2022), Conjecture 1.5.
- Luis Ferroni, *"Matroids Are Not Ehrhart Positive"*, Advances in Mathematics **402**, 108337
  (2022).

## Main declarations

- `Matroid.ncard_panhandleHead`, `Matroid.isStressedHyperplane_disjointSum_unifOn`,
  `Matroid.rank_disjointSum_unifOn`.
- `Matroid.panhandle`, `Matroid.panhandle_def`, `Matroid.panhandle_ground`,
  `Matroid.instFinitePanhandle`, `Matroid.panhandle_isBase_iff`,
  `Matroid.panhandle_eq_relaxSet_disjointSum`, `Matroid.panhandle_indep_iff`,
  `Matroid.panhandle_rank`, `Matroid.panhandle_rk_eq`, `Matroid.panhandle_eq_unif`.
- `Matroid.panhandle_connected`, `Matroid.basePolytopeDim_panhandle`,
  `Matroid.mem_basePolytope_panhandle_iff`, `Matroid.ehrhartCount_panhandle_eq_card`.
- `Matroid.FerroniEhrhartUpperBoundConjecture`,
  `Matroid.ferroniEhrhartUpperBoundConjecture_def`,
  `Matroid.ferroniEhrhartUpperBoundConjecture_iff`,
  `Matroid.FerroniEhrhartUpperBoundConjecture.coeff_le_of_panhandle`,
  `Matroid.panhandle_two_two_four_witness`, `Matroid.panhandle_three_three_five_not_isPaving`.

## References

* Danai Deligeorgaki, Daniel McGinnis, Andrés R. Vindas-Meléndez, *Ehrhart Bounds for Panhandle
  and Paving Matroids through Enumeration of Chain Forests*, arXiv:2311.01640 (2023) (source
  licensed under CC BY 4.0).
-/

public section

open Set

namespace Matroid

/-! ### 1. Disjoint-Sum Stressed Hyperplanes and Definition of Panhandle Matroids -/

section PanhandleDefinition

private lemma disjoint_unifOn_compl_head {α : Type*} (H : Set α) (a b : ℕ) :
    Disjoint (unifOn H a).E (unifOn Hᶜ b).E := by
  rw [unifOn_ground, unifOn_ground]
  exact disjoint_compl_right

/-- For `s ≤ n`, the initial segment `{i : Fin n | i.1 < s}` has cardinality `s`. -/
theorem ncard_panhandleHead {s n : ℕ} (hsn : s ≤ n) :
    ({i : Fin n | i.val < s} : Set (Fin n)).ncard = s := by
  have heq : ({i : Fin n | i.val < s} : Set (Fin n)) = Set.range (Fin.castLE hsn) := by
    ext i
    simp only [mem_ofPred_eq, mem_range]
    exact ⟨fun hi ↦ ⟨⟨i.val, hi⟩, rfl⟩, fun ⟨j, hj⟩ ↦ hj ▸ j.isLt⟩
  rw [heq, ncard_range_of_injective (Fin.castLE_injective hsn), Nat.card_fin]

private lemma disjointSum_panhandle_props {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    let H : Set (Fin n) := {i : Fin n | i.val < s}
    let M₀ : Matroid (Fin n) :=
      (unifOn H (r - 1)).disjointSum (unifOn Hᶜ 1) (disjoint_unifOn_compl_head H (r - 1) 1)
    M₀.E = univ ∧ M₀.rank = r ∧ M₀.IsStressedHyperplane H ∧
      ∀ B : Set (Fin n),
        (M₀.relaxSet H).IsBase B ↔ B.ncard = r ∧ r - 1 ≤ (B ∩ H).ncard := by
  intro H M₀
  have hE : M₀.E = univ := by
    rw [disjointSum_ground_eq, unifOn_ground, unifOn_ground, union_compl_self]
  have hHcard : H.ncard = s := ncard_panhandleHead hsn.le
  have hHccard : Hᶜ.ncard = n - s := by
    have hsum : H.ncard + Hᶜ.ncard = (univ : Set (Fin n)).ncard := by
      rw [← ncard_union_eq disjoint_compl_right (toFinite H) (toFinite Hᶜ), union_compl_self]
    rw [ncard_univ, Nat.card_fin, hHcard] at hsum
    omega
  have hH_enc : ((r - 1 : ℕ) : ℕ∞) ≤ H.encard := by
    rw [← (toFinite H).cast_ncard_eq, hHcard]
    exact Nat.cast_le.mpr (by omega)
  have hHc_enc : (1 : ℕ∞) ≤ Hᶜ.encard := by
    rw [← (toFinite Hᶜ).cast_ncard_eq, hHccard]
    exact Nat.cast_le.mpr (by omega)
  have hM₀_base : ∀ B : Set (Fin n),
      M₀.IsBase B ↔ (B ∩ H).ncard = r - 1 ∧ (B ∩ Hᶜ).ncard = 1 := by
    intro B
    rw [disjointSum_isBase_iff, unifOn_isBase_iff_of_le hH_enc, unifOn_isBase_iff_of_le hHc_enc,
      unifOn_ground, unifOn_ground]
    simp only [inter_subset_right, true_and, union_compl_self, subset_univ, and_true]
    rw [← (toFinite (B ∩ H)).cast_ncard_eq, ← (toFinite (B ∩ Hᶜ)).cast_ncard_eq,
      Nat.cast_inj, Nat.cast_inj]
  let I₀ : Set (Fin n) := {i : Fin n | i.val < r - 1}
  have hI₀H : I₀ ⊆ H := fun i hi ↦ by
    simp only [I₀, H, mem_ofPred_eq] at hi ⊢
    omega
  have hI₀card : I₀.ncard = r - 1 := ncard_panhandleHead (by omega)
  let xs : Fin n := ⟨s, hsn⟩
  have hxs_Hc : xs ∈ Hᶜ := by
    simp [xs, H]
  have hrk : M₀.rank = r := by
    let B₀ : Set (Fin n) := I₀ ∪ {xs}
    have hB₀H : B₀ ∩ H = I₀ := by
      ext i
      simp only [B₀, mem_inter_iff, mem_union, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right (fun hEq ↦ hxs_Hc (hEq ▸ h2)),
        fun hi ↦ ⟨Or.inl hi, hI₀H hi⟩⟩
    have hB₀Hc : B₀ ∩ Hᶜ = {xs} := by
      ext i
      simp only [B₀, mem_inter_iff, mem_union, mem_singleton_iff]
      exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_left (fun hi ↦ h2 (hI₀H hi)),
        fun hEq ↦ ⟨Or.inr hEq, hEq ▸ hxs_Hc⟩⟩
    have hdj₀ : Disjoint I₀ {xs} :=
      disjoint_singleton_right.mpr fun hmem ↦ hxs_Hc (hI₀H hmem)
    have hB₀ : M₀.IsBase B₀ :=
      (hM₀_base B₀).mpr ⟨by rw [hB₀H, hI₀card], by rw [hB₀Hc, ncard_singleton]⟩
    rw [← hB₀.ncard_eq_rank, ncard_union_eq hdj₀ (toFinite I₀) (toFinite {xs}), hI₀card,
      ncard_singleton]
    omega
  have hind_H : ∀ I ⊆ H, M₀.Indep I ↔ I.ncard ≤ r - 1 := by
    intro I hIH
    rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_indep_iff, unifOn_ground, unifOn_ground,
      inter_eq_self_of_subset_left hIH,
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left hIH),
      and_iff_right hIH, ← (toFinite I).cast_ncard_eq]
    simp only [empty_subset, encard_empty, zero_le, and_self, union_compl_self, subset_univ,
      and_true, Nat.cast_le]
  have hI₀basis : M₀.IsBasis I₀ H := by
    have hI₀ind : M₀.Indep I₀ := (hind_H I₀ hI₀H).mpr hI₀card.le
    refine hI₀ind.isBasis_of_forall_insert hI₀H fun e ⟨heH, heI₀⟩ ↦ ?_
    refine (not_indep_iff (insert_subset (hE ▸ mem_univ e) (hE ▸ subset_univ I₀))).mp fun hins ↦ ?_
    have hle := (hind_H (insert e I₀) (insert_subset heH hI₀H)).mp hins
    rw [ncard_insert_of_notMem heI₀ (toFinite I₀), hI₀card] at hle
    omega
  have hrkH : M₀.rk H = r - 1 := by
    rw [hI₀basis.rk_eq_ncard, hI₀card]
  have hFlat : M₀.IsFlat H := by
    rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun e hecl ↦ ?_) (M₀.subset_closure H (hE ▸ subset_univ H))
    by_contra heHc
    rw [← hI₀basis.closure_eq_closure] at hecl
    have hins : M₀.Indep (insert e I₀) := by
      rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_indep_iff, unifOn_ground, unifOn_ground]
      have h1 : insert e I₀ ∩ H = I₀ := by
        ext z; simp only [mem_inter_iff, mem_insert_iff]
        exact ⟨fun ⟨h, hzH⟩ ↦ h.resolve_left (fun hEq ↦ heHc (hEq ▸ hzH)),
          fun hzI₀ ↦ ⟨Or.inr hzI₀, hI₀H hzI₀⟩⟩
      have h2 : insert e I₀ ∩ Hᶜ = {e} := by
        ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_compl_iff]
        exact ⟨fun ⟨h, hzHc⟩ ↦ h.resolve_right (fun hzI₀ ↦ hzHc (hI₀H hzI₀)),
          fun hEq ↦ ⟨Or.inl hEq, hEq ▸ heHc⟩⟩
      refine ⟨⟨inter_subset_right, ?_⟩, ⟨inter_subset_right, by rw [h2]; simp⟩,
        union_compl_self H ▸ subset_univ _⟩
      rw [h1, ← (toFinite I₀).cast_ncard_eq, hI₀card]
    have hnot : e ∉ M₀.closure I₀ := by
      have h := (hI₀basis.indep.insert_indep_iff.mp hins).resolve_right fun heI₀ ↦
        heHc (hI₀H heI₀)
      exact h.2
    exact hnot hecl
  have hHyp : M₀.IsHyperplane H :=
    isHyperplane_iff_rk_add_one_eq_rank.mpr ⟨hFlat, by omega⟩
  have hStressed : M₀.IsStressedHyperplane H := by
    refine isStressedHyperplane_iff.mpr ⟨hHyp, fun C hCH hCfin hCcard ↦ ?_⟩
    rw [hrk] at hCcard
    have hCE : C ⊆ M₀.E := hE ▸ subset_univ C
    have hDep : M₀.Dep C := (not_indep_iff hCE).mp (by rw [hind_H C hCH]; omega)
    refine isCircuit_iff_dep_forall_sdiff_singleton_indep.mpr ⟨hDep, fun x hxC ↦ ?_⟩
    rw [hind_H (C \ {x}) (sdiff_subset.trans hCH)]
    have h := ncard_sdiff_singleton_add_one hxC hCfin
    omega
  refine ⟨hE, hrk, hStressed, fun B ↦ ?_⟩
  rw [hStressed.relaxSet_isBase_iff, hM₀_base, hrk]
  have hpart : (B ∩ H).ncard + (B ∩ Hᶜ).ncard = B.ncard := by
    rw [← ncard_union_eq (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (toFinite _) (toFinite _), ← inter_union_distrib_left, union_compl_self, inter_univ]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨hBH, _, hBcard⟩)
    · exact ⟨by omega, by omega⟩
    · rw [inter_eq_self_of_subset_left hBH, hBcard]
      exact ⟨rfl, by omega⟩
  · rintro ⟨hBcard, hge⟩
    by_cases hBHc0 : (B ∩ Hᶜ).ncard = 0
    · have hemp : B ∩ Hᶜ = ∅ := (ncard_eq_zero (toFinite _)).mp hBHc0
      have hBH : B ⊆ H := fun x hxB ↦ by_contra fun hxH ↦ by
        have : x ∈ (∅ : Set (Fin n)) := hemp ▸ ⟨hxB, hxH⟩
        exact this
      exact Or.inr ⟨hBH, toFinite B, hBcard⟩
    · exact Or.inl ⟨by omega, by omega⟩

/-- For `1 ≤ r ≤ s < n`, the initial segment `H_s = {i : Fin n | i.1 < s}` is a stressed
hyperplane of `(unifOn H_s (r - 1)).disjointSum (unifOn H_sᶜ 1) disjoint_compl_right`. -/
theorem isStressedHyperplane_disjointSum_unifOn {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s)
    (hsn : s < n) :
    ((unifOn {i : Fin n | i.val < s} (r - 1)).disjointSum
      (unifOn {i : Fin n | i.val < s}ᶜ 1) disjoint_compl_right).IsStressedHyperplane
      {i : Fin n | i.val < s} :=
  (disjointSum_panhandle_props hr hrs hsn).2.2.1

/-- For `1 ≤ r ≤ s < n`, the direct sum
`(unifOn H_s (r - 1)).disjointSum (unifOn H_sᶜ 1) disjoint_compl_right` has ambient rank `r`. -/
theorem rank_disjointSum_unifOn {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    ((unifOn {i : Fin n | i.val < s} (r - 1)).disjointSum
      (unifOn {i : Fin n | i.val < s}ᶜ 1) disjoint_compl_right).rank = r :=
  (disjointSum_panhandle_props hr hrs hsn).2.1

/-- The panhandle matroid $\mathrm{Pan}_{r, s, n}$ on `Fin n`: when `1 ≤ r ∧ r ≤ s ∧ s < n`, its
ground set is `Set.univ` and its bases are the `r`-element subsets `B ⊆ Set.univ` satisfying
`r - 1 ≤ (B ∩ {i : Fin n | i.1 < s}).ncard`, constructed by relaxing `{i : Fin n | i.1 < s}` in
`U_{r - 1, H_s} ⊕ U_{1, H_sᶜ}`; outside that parameter range it defaults to `unif r n`. -/
noncomputable def panhandle (r s n : ℕ) : Matroid (Fin n) :=
  if 1 ≤ r ∧ r ≤ s ∧ s < n then
    ((unifOn {i : Fin n | i.val < s} (r - 1)).disjointSum
      (unifOn {i : Fin n | i.val < s}ᶜ 1) disjoint_compl_right).relaxSet
      {i : Fin n | i.val < s}
  else
    unif r n

/-- Unfolded definition of `Matroid.panhandle`. -/
theorem panhandle_def (r s n : ℕ) :
    panhandle r s n =
      if 1 ≤ r ∧ r ≤ s ∧ s < n then
        ((unifOn {i : Fin n | i.val < s} (r - 1)).disjointSum
          (unifOn {i : Fin n | i.val < s}ᶜ 1) disjoint_compl_right).relaxSet
          {i : Fin n | i.val < s}
      else
        unif r n := by
  rfl

/-- The ground set of `panhandle r s n` is `Set.univ : Set (Fin n)`. -/
@[simp] theorem panhandle_ground (r s n : ℕ) : (panhandle r s n).E = univ := by
  rw [panhandle_def]
  split_ifs with h
  · rw [relaxSet_ground]
    exact (disjointSum_panhandle_props h.1 h.2.1 h.2.2).1
  · simp

/-- Every panhandle matroid on `Fin n` is finite. -/
instance instFinitePanhandle (r s n : ℕ) : (panhandle r s n).Finite := inferInstance

/-- Stressed-hyperplane relaxation decomposition of `panhandle r s n`: for `1 ≤ r ≤ s < n`,
`panhandle r s n` coincides with relaxing the stressed hyperplane `H_s = {i : Fin n | i.1 < s}`
in `(unifOn H_s (r - 1)).disjointSum (unifOn H_sᶜ 1) disjoint_compl_right`. -/
theorem panhandle_eq_relaxSet_disjointSum {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    panhandle r s n =
      ((unifOn {i : Fin n | i.val < s} (r - 1)).disjointSum
        (unifOn {i : Fin n | i.val < s}ᶜ 1) disjoint_compl_right).relaxSet
        {i : Fin n | i.val < s} := by
  rw [panhandle_def]
  exact ite_eq_left_iff.mpr fun hnot ↦ absurd ⟨hr, hrs, hsn⟩ hnot

/-- Basis characterization of `panhandle r s n` for `1 ≤ r ≤ s < n`. -/
theorem panhandle_isBase_iff {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    {B : Set (Fin n)} :
    (panhandle r s n).IsBase B ↔
      B.ncard = r ∧ r - 1 ≤ (B ∩ {i : Fin n | i.val < s}).ncard := by
  rw [panhandle_eq_relaxSet_disjointSum hr hrs hsn]
  exact (disjointSum_panhandle_props hr hrs hsn).2.2.2 B

/-- Independence characterization of `panhandle r s n` for `1 ≤ r ≤ s < n`: a subset `I` of
`Fin n` is independent if and only if `I.ncard ≤ r` and `I` meets the tail
`{i : Fin n | s ≤ i.1}` in at most one element. -/
theorem panhandle_indep_iff {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    {I : Set (Fin n)} :
    (panhandle r s n).Indep I ↔
      I.ncard ≤ r ∧ (I ∩ {i : Fin n | s ≤ i.val}).ncard ≤ 1 := by
  let H : Set (Fin n) := {i : Fin n | i.val < s}
  have hHc_eq : Hᶜ = {i : Fin n | s ≤ i.val} := by
    ext i; simp [H]
  have hStressed := isStressedHyperplane_disjointSum_unifOn hr hrs hsn
  have hrkM₀ := rank_disjointSum_unifOn hr hrs hsn
  have hHcard : H.ncard = s := ncard_panhandleHead hsn.le
  have hle_ncard :
      ((unifOn {i : Fin n | i.val < s} (r - 1)).disjointSum
        (unifOn {i : Fin n | i.val < s}ᶜ 1) disjoint_compl_right).rank ≤
        ({i : Fin n | i.val < s} : Set (Fin n)).ncard := by
    rw [hrkM₀]
    exact hrs.trans_eq hHcard.symm
  rw [panhandle_eq_relaxSet_disjointSum hr hrs hsn,
    hStressed.relaxSet_indep_iff_of_le_ncard hle_ncard, hrkM₀, ← hHc_eq]
  change (((unifOn H (r - 1)).disjointSum (unifOn Hᶜ 1)
      (disjoint_unifOn_compl_head H (r - 1) 1)).Indep I ∨ I ⊆ H ∧ I.ncard ≤ r) ↔
    I.ncard ≤ r ∧ (I ∩ Hᶜ).ncard ≤ 1
  rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_indep_iff, unifOn_ground, unifOn_ground]
  simp only [inter_subset_right, true_and, union_compl_self, subset_univ, and_true]
  rw [← (toFinite (I ∩ H)).cast_ncard_eq, ← (toFinite (I ∩ Hᶜ)).cast_ncard_eq,
    Nat.cast_le, Nat.cast_le]
  have hpart : (I ∩ H).ncard + (I ∩ Hᶜ).ncard = I.ncard := by
    rw [← ncard_union_eq (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (toFinite _) (toFinite _), ← inter_union_distrib_left, union_compl_self, inter_univ]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨hIH, hIle⟩)
    · exact ⟨by omega, h2⟩
    · have h0 : I ∩ Hᶜ = ∅ :=
        disjoint_iff_inter_eq_empty.mp (disjoint_compl_right.mono_left hIH)
      rw [h0, ncard_empty]
      exact ⟨hIle, Nat.zero_le 1⟩
  · rintro ⟨hIle, h2⟩
    by_cases h1 : (I ∩ H).ncard ≤ r - 1
    · exact Or.inl ⟨h1, h2⟩
    · have hHc0 : (I ∩ Hᶜ).ncard = 0 := by omega
      have hemp : I ∩ Hᶜ = ∅ := (ncard_eq_zero (toFinite _)).mp hHc0
      have hIH : I ⊆ H := fun x hxI ↦ by_contra fun hxH ↦ by
        have : x ∈ (∅ : Set (Fin n)) := hemp ▸ ⟨hxI, hxH⟩
        exact this
      exact Or.inr ⟨hIH, hIle⟩

/-- For `1 ≤ r ≤ s < n`, the ambient rank of `panhandle r s n` is `r`. -/
theorem panhandle_rank {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (panhandle r s n).rank = r := by
  rw [panhandle_eq_relaxSet_disjointSum hr hrs hsn,
    (isStressedHyperplane_disjointSum_unifOn hr hrs hsn).relaxSet_rank,
    rank_disjointSum_unifOn hr hrs hsn]

/-- Exact subset-rank formula for `panhandle r s n` when `1 ≤ r ≤ s < n`:
`(panhandle r s n).rk S = min S.ncard (min r ((S ∩ {i | i.1 < s}).ncard + 1))`. -/
theorem panhandle_rk_eq {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (S : Set (Fin n)) :
    (panhandle r s n).rk S =
      min S.ncard (min r ((S ∩ {i : Fin n | i.val < s}).ncard + 1)) := by
  let H : Set (Fin n) := {i : Fin n | i.val < s}
  have hStressed := isStressedHyperplane_disjointSum_unifOn hr hrs hsn
  have hrkM₀ := rank_disjointSum_unifOn hr hrs hsn
  have hHcard : H.ncard = s := ncard_panhandleHead hsn.le
  let M₀ : Matroid (Fin n) :=
    (unifOn H (r - 1)).disjointSum (unifOn Hᶜ 1) (disjoint_unifOn_compl_head H (r - 1) 1)
  have hE : M₀.E = univ := by
    rw [disjointSum_ground_eq, unifOn_ground, unifOn_ground, union_compl_self]
  rw [panhandle_eq_relaxSet_disjointSum hr hrs hsn]
  change (M₀.relaxSet H).rk S = min S.ncard (min r ((S ∩ H).ncard + 1))
  rw [hStressed.relaxSet_rk_eq (by rw [hrkM₀, hHcard]; exact hrs) (hE ▸ subset_univ S), hrkM₀]
  split_ifs with hSH
  · rw [inter_eq_self_of_subset_left hSH]
    omega
  · have hpart : (S ∩ H).ncard + (S ∩ Hᶜ).ncard = S.ncard := by
      rw [← ncard_union_eq (disjoint_compl_right.mono inter_subset_right inter_subset_right)
        (toFinite _) (toFinite _), ← inter_union_distrib_left, union_compl_self, inter_univ]
    obtain ⟨y, hyS, hyH⟩ := not_subset.mp hSH
    have hSHc_pos : 1 ≤ (S ∩ Hᶜ).ncard := by
      have hne : (S ∩ Hᶜ).Nonempty := ⟨y, hyS, hyH⟩
      exact Nat.pos_of_ne_zero fun h0 ↦ hne.ne_empty ((ncard_eq_zero (toFinite _)).mp h0)
    have hsep : M₀.IsSeparator H := by
      simpa [unifOn_ground] using disjointSum_isSeparator_left (unifOn H (r - 1)) (unifOn Hᶜ 1)
        (disjoint_unifOn_compl_head H (r - 1) 1)
    have hM₀_rk : M₀.rk S = min (S ∩ H).ncard (r - 1) + 1 := by
      have hL : M₀ ↾ H = unifOn H (r - 1) := by
        simpa [unifOn_ground] using disjointSum_restrict_left (unifOn H (r - 1)) (unifOn Hᶜ 1)
          (disjoint_unifOn_compl_head H (r - 1) 1)
      have hR : M₀ ↾ Hᶜ = unifOn Hᶜ 1 := by
        simpa [unifOn_ground] using disjointSum_restrict_right (unifOn H (r - 1)) (unifOn Hᶜ 1)
          (disjoint_unifOn_compl_head H (r - 1) 1)
      obtain ⟨I, hIS⟩ := M₀.exists_isBasis S (hE ▸ subset_univ S)
      have hI_ind := hsep.indep_iff.mp hIS.indep
      have hIH_le : (I ∩ H).ncard ≤ min (S ∩ H).ncard (r - 1) := by
        have h1 : (I ∩ H).ncard ≤ (S ∩ H).ncard :=
          ncard_le_ncard (inter_subset_inter_left H hIS.subset) (toFinite _)
        have h2 : (unifOn H (r - 1)).Indep (I ∩ H) := by
          rw [← hL, restrict_indep_iff]
          exact ⟨hI_ind.1, inter_subset_right⟩
        rw [unifOn_indep_iff, ← (toFinite (I ∩ H)).cast_ncard_eq, Nat.cast_le] at h2
        exact le_min h1 h2.2
      have hIHc_le : (I \ H).ncard ≤ 1 := by
        have h2 : (unifOn Hᶜ 1).Indep (I \ H) := by
          rw [← hR, restrict_indep_iff]
          exact ⟨hI_ind.2, fun x hx ↦ hx.2⟩
        rw [unifOn_indep_iff, ← (toFinite (I \ H)).cast_ncard_eq, Nat.cast_le] at h2
        exact h2.2
      have hIpart : (I ∩ H).ncard + (I \ H).ncard = I.ncard := by
        rw [← ncard_union_eq (disjoint_sdiff_right.mono_left inter_subset_right)
          (toFinite _) (toFinite _), inter_union_sdiff]
      have hupper : M₀.rk S ≤ min (S ∩ H).ncard (r - 1) + 1 := by
        rw [hIS.rk_eq_ncard]
        omega
      have hle_enc : ((min (S ∩ H).ncard (r - 1) : ℕ) : ℕ∞) ≤ (S ∩ H).encard := by
        rw [← (toFinite (S ∩ H)).cast_ncard_eq]
        exact Nat.cast_le.mpr (min_le_left _ _)
      obtain ⟨J, hJsub, hJenc⟩ := exists_subset_encard_eq hle_enc
      have hJcard : J.ncard = min (S ∩ H).ncard (r - 1) := by
        rw [← (toFinite J).cast_ncard_eq, Nat.cast_inj] at hJenc
        exact hJenc
      have hJy_ind : M₀.Indep (insert y J) := by
        rw [disjointSum_indep_iff, unifOn_indep_iff, unifOn_indep_iff, unifOn_ground, unifOn_ground]
        have h1 : insert y J ∩ H = J := by
          ext z; simp only [mem_inter_iff, mem_insert_iff]
          exact ⟨fun ⟨h, hzH⟩ ↦ h.resolve_left (fun hEq ↦ hyH (hEq ▸ hzH)),
            fun hzJ ↦ ⟨Or.inr hzJ, (hJsub hzJ).2⟩⟩
        have h2 : insert y J ∩ Hᶜ = {y} := by
          ext z; simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_compl_iff]
          exact ⟨fun ⟨h, hzHc⟩ ↦ h.resolve_right (fun hzJ ↦ hzHc (hJsub hzJ).2),
            fun hEq ↦ ⟨Or.inl hEq, hEq ▸ hyH⟩⟩
        refine ⟨⟨inter_subset_right, ?_⟩, ⟨inter_subset_right, by rw [h2]; simp⟩,
          union_compl_self H ▸ subset_univ _⟩
        rw [h1, ← (toFinite J).cast_ncard_eq, hJcard]
        exact Nat.cast_le.mpr (min_le_right _ _)
      have hyJ : y ∉ J := fun hyJ' ↦ hyH (hJsub hyJ').2
      have hlower : min (S ∩ H).ncard (r - 1) + 1 ≤ M₀.rk S := by
        have hcard_ins : (insert y J).ncard = min (S ∩ H).ncard (r - 1) + 1 := by
          rw [ncard_insert_of_notMem hyJ (toFinite J), hJcard]
        rw [← hcard_ins, ← hJy_ind.rk_eq_ncard]
        exact M₀.rk_mono (insert_subset hyS (hJsub.trans inter_subset_left))
      exact le_antisymm hupper hlower
    rw [hM₀_rk]
    omega

/-- When `s = n - 1` (with `1 ≤ r ≤ n - 1` and `2 ≤ n`), `panhandle r (n - 1) n` coincides with
the uniform matroid `unif r n`. -/
theorem panhandle_eq_unif {r n : ℕ} (hr : 1 ≤ r) (hrn : r ≤ n - 1) (hn : 2 ≤ n) :
    panhandle r (n - 1) n = unif r n := by
  refine ext_isBase (by rw [panhandle_ground, unif_ground]) fun B _ ↦ ?_
  rw [panhandle_isBase_iff hr hrn (by omega), unif_isBase_iff (by omega),
    ← (toFinite B).cast_ncard_eq, Nat.cast_inj]
  refine ⟨fun h ↦ h.1, fun hBcard ↦ ⟨hBcard, ?_⟩⟩
  set H : Set (Fin n) := {i : Fin n | i.val < n - 1}
  have hHc_sub : B ∩ Hᶜ ⊆ {⟨n - 1, by omega⟩} := by
    intro i ⟨_, hiHc⟩
    simp only [H, mem_compl_iff, mem_ofPred_eq, not_lt, mem_singleton_iff, Fin.ext_iff] at hiHc ⊢
    have hi := i.isLt
    omega
  have hHc_le : (B ∩ Hᶜ).ncard ≤ 1 := by
    simpa using ncard_le_ncard hHc_sub (toFinite _)
  have hpart : (B ∩ H).ncard + (B ∩ Hᶜ).ncard = B.ncard := by
    rw [← ncard_union_eq (disjoint_compl_right.mono inter_subset_right inter_subset_right)
      (toFinite _) (toFinite _), ← inter_union_distrib_left, union_compl_self, inter_univ]
  omega

end PanhandleDefinition

/-! ### 2. Connectedness, Base Polytope Inequalities, and Ehrhart Lattice-Point Count -/

section PolytopeAndEhrhart

/-- Every panhandle matroid `panhandle r s n` with `1 ≤ r ≤ s < n` is connected. -/
theorem panhandle_connected {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (panhandle r s n).Connected := by
  rw [panhandle_eq_relaxSet_disjointSum hr hrs hsn]
  refine (isStressedHyperplane_disjointSum_unifOn hr hrs hsn).relaxSet_connected ?_
  rw [rank_disjointSum_unifOn hr hrs hsn, ncard_panhandleHead hsn.le]
  exact hrs

/-- For `1 ≤ r ≤ s < n`, the base polytope of `panhandle r s n` has affine dimension `n - 1`. -/
theorem basePolytopeDim_panhandle {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (panhandle r s n).basePolytopeDim = n - 1 := by
  have _ : (panhandle r s n).Connected := panhandle_connected hr hrs hsn
  rw [basePolytopeDim_eq_card_sub_one_of_connected, panhandle_ground, ncard_univ, Nat.card_fin]

private lemma tail_finset_rk_eq_one {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    (panhandle r s n).rk
      ((Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val) : Finset (Fin n)) : Set (Fin n)) = 1 := by
  set T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val)
  have hTH_empty : (T : Set (Fin n)) ∩ {i : Fin n | i.val < s} = ∅ := by
    ext i
    simp only [T, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, mem_inter_iff,
      mem_ofPred_eq, mem_empty_iff_false, iff_false]
    omega
  have hTne : ((T : Set (Fin n))).Nonempty :=
    ⟨⟨s, hsn⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩)⟩
  have hTpos : 1 ≤ (T : Set (Fin n)).ncard :=
    Nat.pos_of_ne_zero fun h0 ↦ hTne.ne_empty ((ncard_eq_zero (toFinite _)).mp h0)
  rw [panhandle_rk_eq hr hrs hsn, hTH_empty, ncard_empty]
  omega

private lemma filter_lt_ncard_eq_card {s n : ℕ} (S : Finset (Fin n)) :
    (S.filter (fun i : Fin n ↦ i.val < s)).card =
      ((S : Set (Fin n)) ∩ {i : Fin n | i.val < s}).ncard := by
  rw [← ncard_coe_finset]
  congr 1
  ext i
  simp

/-- Linear inequality description of the base polytope of `panhandle r s n` for `1 ≤ r ≤ s < n`:
a vector `x : Fin n → ℝ` belongs to `(panhandle r s n).basePolytope` if and only if
`0 ≤ x i ≤ 1` for all `i`, `∑ i, x i = r`, and the tail sum over `s ≤ i.1` is at most `1`. -/
theorem mem_basePolytope_panhandle_iff {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    {x : Fin n → ℝ} :
    x ∈ (panhandle r s n).basePolytope ↔
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ (∑ i, x i = (r : ℝ)) ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), x i ≤ 1) := by
  set T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val)
  constructor
  · intro hx
    have hbounds := (mem_basePolytope_bounds hx).1
    have hsum := sum_eq_rank_of_mem_basePolytope hx
    rw [panhandle_rank hr hrs hsn] at hsum
    have htail := sum_subset_le_rk_of_mem_basePolytope T hx
    rw [tail_finset_rk_eq_one hr hrs hsn, Nat.cast_one] at htail
    exact ⟨hbounds, hsum, htail⟩
  · rintro ⟨hbounds, hsum, htail⟩
    rw [mem_basePolytope_iff, panhandle_rank hr hrs hsn]
    refine ⟨fun i ↦ (hbounds i).1, hsum, fun S ↦ ?_⟩
    rw [panhandle_rk_eq hr hrs hsn, Nat.cast_min, Nat.cast_min]
    refine le_min ?_ (le_min ?_ ?_)
    · calc
        ∑ i ∈ S, x i ≤ ∑ _ ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ (hbounds i).2
        _ = (S.card : ℝ) := by simp
        _ = ((S : Set (Fin n)).ncard : ℝ) := by rw [ncard_coe_finset]
    · rw [← hsum]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hbounds i).1
    · rw [← Finset.sum_filter_add_sum_filter_not S (fun i : Fin n ↦ i.val < s)]
      have hhead : ∑ i ∈ S.filter (fun i : Fin n ↦ i.val < s), x i ≤
          (((S : Set (Fin n)) ∩ {i : Fin n | i.val < s}).ncard : ℝ) := by
        calc
          ∑ i ∈ S.filter (fun i : Fin n ↦ i.val < s), x i
            ≤ ∑ _ ∈ S.filter (fun i : Fin n ↦ i.val < s), (1 : ℝ) :=
              Finset.sum_le_sum fun i _ ↦ (hbounds i).2
          _ = ((S.filter (fun i : Fin n ↦ i.val < s)).card : ℝ) := by simp
          _ = (((S : Set (Fin n)) ∩ {i : Fin n | i.val < s}).ncard : ℝ) := by
              rw [filter_lt_ncard_eq_card]
      have hsubT : S.filter (fun i : Fin n ↦ ¬ i.val < s) ⊆ T := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, T] at hi ⊢
        exact hi.2
      have htailS : ∑ i ∈ S.filter (fun i : Fin n ↦ ¬ i.val < s), x i ≤ 1 :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsubT fun i _ _ ↦ (hbounds i).1).trans htail
      push_cast
      linarith

/-- Integer lattice-point count for the $t$-th dilate of the base polytope of `panhandle r s n`
(`1 ≤ r ≤ s < n`): `(panhandle r s n).ehrhartCount t` counts integer vectors `z : Fin n → ℤ` in
`[0, t]^n` with total sum `t * r` and tail sum at most `t`. -/
theorem ehrhartCount_panhandle_eq_card {r s n : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n)
    (t : ℕ) :
    (panhandle r s n).ehrhartCount t =
      Set.ncard {z : Fin n → ℤ |
        (∀ i, 0 ≤ z i ∧ z i ≤ (t : ℤ)) ∧
        (∑ i, z i = (t * r : ℤ)) ∧
        (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val), z i ≤ (t : ℤ))} := by
  set T : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ s ≤ i.val)
  rw [ehrhartCount_eq_card_rankIneq, panhandle_rank hr hrs hsn]
  congr 1
  ext z
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨hnonneg, hsum, hS⟩
    refine ⟨fun i ↦ ⟨hnonneg i, ?_⟩, hsum, ?_⟩
    · have hi := hS {i}
      rw [Finset.sum_singleton, Finset.coe_singleton] at hi
      have hrk_i : (panhandle r s n).rk ({i} : Set (Fin n)) ≤ 1 := by
        rw [panhandle_rk_eq hr hrs hsn, ncard_singleton]
        exact min_le_left 1 _
      have hti : (t : ℤ) * ((panhandle r s n).rk ({i} : Set (Fin n)) : ℤ) ≤ (t : ℤ) := by
        have := Nat.mul_le_mul_left t hrk_i
        omega
      exact hi.trans hti
    · have hT := hS T
      rw [tail_finset_rk_eq_one hr hrs hsn] at hT
      simpa using hT
  · rintro ⟨hbounds, hsum, htail⟩
    refine ⟨fun i ↦ (hbounds i).1, hsum, fun S ↦ ?_⟩
    rw [panhandle_rk_eq hr hrs hsn]
    have h1 : ∑ i ∈ S, z i ≤ (t : ℤ) * ((S : Set (Fin n)).ncard : ℤ) := by
      calc
        ∑ i ∈ S, z i ≤ ∑ _ ∈ S, (t : ℤ) := Finset.sum_le_sum fun i _ ↦ (hbounds i).2
        _ = (S.card : ℤ) * (t : ℤ) := by simp
        _ = (t : ℤ) * ((S : Set (Fin n)).ncard : ℤ) := by rw [ncard_coe_finset, mul_comm]
    have h2 : ∑ i ∈ S, z i ≤ (t * r : ℤ) := by
      rw [← hsum]
      exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ (hbounds i).1
    have h3 : ∑ i ∈ S, z i ≤
        (t : ℤ) * (((S : Set (Fin n)) ∩ {i : Fin n | i.val < s}).ncard + 1 : ℤ) := by
      rw [← Finset.sum_filter_add_sum_filter_not S (fun i : Fin n ↦ i.val < s)]
      have hhead : ∑ i ∈ S.filter (fun i : Fin n ↦ i.val < s), z i ≤
          (t : ℤ) * (((S : Set (Fin n)) ∩ {i : Fin n | i.val < s}).ncard : ℤ) := by
        calc
          ∑ i ∈ S.filter (fun i : Fin n ↦ i.val < s), z i
            ≤ ∑ _ ∈ S.filter (fun i : Fin n ↦ i.val < s), (t : ℤ) :=
              Finset.sum_le_sum fun i _ ↦ (hbounds i).2
          _ = ((S.filter (fun i : Fin n ↦ i.val < s)).card : ℤ) * (t : ℤ) := by simp
          _ = (t : ℤ) * (((S : Set (Fin n)) ∩ {i : Fin n | i.val < s}).ncard : ℤ) := by
              rw [filter_lt_ncard_eq_card, mul_comm]
      have hsubT : S.filter (fun i : Fin n ↦ ¬ i.val < s) ⊆ T := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, T] at hi ⊢
        exact hi.2
      have htailS : ∑ i ∈ S.filter (fun i : Fin n ↦ ¬ i.val < s), z i ≤ (t : ℤ) :=
        (Finset.sum_le_sum_of_subset_of_nonneg hsubT fun i _ _ ↦ (hbounds i).1).trans htail
      linarith
    set a := (S : Set (Fin n)).ncard
    set b := ((S : Set (Fin n)) ∩ {i : Fin n | i.val < s}).ncard + 1
    rcases le_total a (min r b) with ha | ha
    · rw [min_eq_left ha]
      exact h1
    · rw [min_eq_right ha]
      rcases le_total r b with hr' | hr'
      · rw [min_eq_left hr']
        exact h2
      · rw [min_eq_right hr']
        exact_mod_cast h3

end PolytopeAndEhrhart

/-! ### 3. Ferroni's Ehrhart-Coefficient Upper-Bound Conjecture and Concrete Witnesses -/

section ConjectureAndWitnesses

/-- Ferroni's Ehrhart-coefficient upper-bound conjecture for connected matroids (Luis Ferroni,
*Discrete & Computational Geometry* **68** (2022), 255–273): for every connected matroid `M` of
rank `r` with full ground set `Set.univ` on `Fin n`, the Ehrhart polynomials of `M` and of the
uniform matroid `unif r n` exist and every degree-`d` coefficient (`d ≤ n - 1`) of `M` is bounded
above by the corresponding degree-`d` coefficient of `unif r n`. -/
def FerroniEhrhartUpperBoundConjecture : Prop :=
  ∀ (r n : ℕ) (M : Matroid (Fin n)),
    M.E = Set.univ → M.Connected → M.rank = r →
    ∃ (p q : Polynomial ℝ), M.IsEhrhartPoly p ∧ (unif r n).IsEhrhartPoly q ∧
      ∀ d ≤ n - 1, p.coeff d ≤ q.coeff d

/-- Unfolded definition of `Matroid.FerroniEhrhartUpperBoundConjecture`. -/
theorem ferroniEhrhartUpperBoundConjecture_def :
    FerroniEhrhartUpperBoundConjecture =
      (∀ (r n : ℕ) (M : Matroid (Fin n)),
        M.E = Set.univ → M.Connected → M.rank = r →
        ∃ (p q : Polynomial ℝ), M.IsEhrhartPoly p ∧ (unif r n).IsEhrhartPoly q ∧
          ∀ d ≤ n - 1, p.coeff d ≤ q.coeff d) := by
  rfl

@[simp, grind =] theorem ferroniEhrhartUpperBoundConjecture_iff :
    FerroniEhrhartUpperBoundConjecture ↔
      ∀ (r n : ℕ) (M : Matroid (Fin n)),
        M.E = Set.univ → M.Connected → M.rank = r →
        ∃ (p q : Polynomial ℝ), M.IsEhrhartPoly p ∧ (unif r n).IsEhrhartPoly q ∧
          ∀ d ≤ n - 1, p.coeff d ≤ q.coeff d := by
  rfl

/-- Conditional specialization of `FerroniEhrhartUpperBoundConjecture` to `panhandle r s n` for
`1 ≤ r ≤ s < n`. -/
theorem FerroniEhrhartUpperBoundConjecture.coeff_le_of_panhandle
    (hconj : FerroniEhrhartUpperBoundConjecture) {r s n : ℕ}
    (hr : 1 ≤ r) (hrs : r ≤ s) (hsn : s < n) :
    ∃ (p q : Polynomial ℝ),
      (panhandle r s n).IsEhrhartPoly p ∧ (unif r n).IsEhrhartPoly q ∧
        ∀ d ≤ n - 1, p.coeff d ≤ q.coeff d :=
  (ferroniEhrhartUpperBoundConjecture_iff.mp hconj) r n (panhandle r s n)
    (panhandle_ground r s n) (panhandle_connected hr hrs hsn) (panhandle_rank hr hrs hsn)

/-- Concrete witness for `panhandle 2 2 4` (realizing Ferroni's minimal connected matroid on
`Fin 4`): it is connected of rank `2` and base-polytope dimension `3`, admits `{0, 1}` as a base
while excluding `{2, 3}`, and has `5` bases in total. -/
theorem panhandle_two_two_four_witness :
    (panhandle 2 2 4).Connected ∧
      (panhandle 2 2 4).rank = 2 ∧
      (panhandle 2 2 4).basePolytopeDim = 3 ∧
      (panhandle 2 2 4).IsBase ({(0 : Fin 4), 1} : Set (Fin 4)) ∧
      ¬ (panhandle 2 2 4).IsBase ({(2 : Fin 4), 3} : Set (Fin 4)) ∧
      {B | (panhandle 2 2 4).IsBase B}.ncard = 5 := by
  have hconn := panhandle_connected (r := 2) (s := 2) (n := 4) (by omega) le_rfl (by omega)
  have hrk := panhandle_rank (r := 2) (s := 2) (n := 4) (by omega) le_rfl (by omega)
  have hdim := basePolytopeDim_panhandle (r := 2) (s := 2) (n := 4) (by omega) le_rfl (by omega)
  have hb01 : (panhandle 2 2 4).IsBase ({(0 : Fin 4), 1} : Set (Fin 4)) := by
    rw [panhandle_isBase_iff (by omega) le_rfl (by omega)]
    have hsub : ({(0 : Fin 4), 1} : Set (Fin 4)) ⊆ {i : Fin 4 | i.val < 2} := by
      intro i hi
      rcases hi with rfl | rfl <;> decide
    rw [inter_eq_self_of_subset_left hsub, ncard_pair (by decide)]
    omega
  have hnot23 : ¬ (panhandle 2 2 4).IsBase ({(2 : Fin 4), 3} : Set (Fin 4)) := by
    rw [panhandle_isBase_iff (by omega) le_rfl (by omega)]
    rintro ⟨_, hle⟩
    have hemp : ({(2 : Fin 4), 3} : Set (Fin 4)) ∩ {i : Fin 4 | i.val < 2} = ∅ := by
      ext i
      simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ofPred_eq,
        mem_empty_iff_false, iff_false]
      rintro ⟨rfl | rfl, hlt⟩ <;> exact absurd hlt (by decide)
    rw [hemp, ncard_empty] at hle
    omega
  have hcount : {B | (panhandle 2 2 4).IsBase B}.ncard = 5 := by
    have hsdiff :
        {B : Set (Fin 4) | (panhandle 2 2 4).IsBase B} =
          {B : Set (Fin 4) | B.ncard = 2} \ {{(2 : Fin 4), 3}} := by
      ext B
      simp only [mem_ofPred_eq, mem_sdiff, mem_singleton_iff]
      rw [panhandle_isBase_iff (by omega) le_rfl (by omega)]
      refine ⟨fun ⟨hcard, hle⟩ ↦ ⟨hcard, fun hEq ↦ hnot23 (hEq ▸
        (panhandle_isBase_iff (r := 2) (s := 2) (n := 4)
          (by omega) le_rfl (by omega)).mpr ⟨hcard, hle⟩)⟩,
        fun ⟨hcard, hne⟩ ↦ ⟨hcard, ?_⟩⟩
      by_contra! hlt
      have h0 : (B ∩ {i : Fin 4 | i.val < 2}).ncard = 0 := by omega
      have hemp : B ∩ {i : Fin 4 | i.val < 2} = ∅ := (ncard_eq_zero (toFinite _)).mp h0
      have hsub : B ⊆ {(2 : Fin 4), 3} := by
        intro x hxB
        have hxnot : ¬ x.val < 2 := fun hlt' ↦ by
          have : x ∈ (∅ : Set (Fin 4)) := hemp ▸ ⟨hxB, hlt'⟩
          exact this
        fin_cases x <;> simp_all
      exact hne (eq_of_subset_of_ncard_le hsub
        (by rw [ncard_pair (by decide), hcard]) (toFinite _))
    have h6 : {B : Set (Fin 4) | B.ncard = 2}.ncard = 6 := by
      have himg : {B : Set (Fin 4) | B.ncard = 2} =
          (fun A : Finset (Fin 4) ↦ (A : Set (Fin 4))) ''
            ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 4))) : Set (Finset (Fin 4))) := by
        ext B
        simp only [mem_ofPred_eq, mem_image, Finset.mem_coe, Finset.mem_powersetCard,
          Finset.subset_univ, true_and]
        exact ⟨fun h ↦ ⟨(toFinite B).toFinset,
          by rw [← ncard_coe_finset, (toFinite B).coe_toFinset, h], (toFinite B).coe_toFinset⟩,
          fun ⟨A, hA, hEq⟩ ↦ by rw [← hEq, ncard_coe_finset, hA]⟩
      rw [himg, ncard_image_of_injective _ Finset.coe_injective, ncard_coe_finset,
        Finset.card_powersetCard, Finset.card_fin]
      decide
    have hmem23 : ({(2 : Fin 4), 3} : Set (Fin 4)) ∈ {B : Set (Fin 4) | B.ncard = 2} :=
      ncard_pair (by decide)
    have hadd := ncard_sdiff_singleton_add_one hmem23 (toFinite _)
    rw [hsdiff]
    omega
  exact ⟨hconn, hrk, hdim, hb01, hnot23, hcount⟩

/-- Concrete sharpness witness on `Fin 5`: `panhandle 3 3 5` is connected of rank `3`, yet it is
not a paving matroid because `{3, 4}` is a `2`-element dependent set strictly smaller than the
ambient rank `3`. -/
theorem panhandle_three_three_five_not_isPaving :
    (panhandle 3 3 5).Connected ∧
      (panhandle 3 3 5).rank = 3 ∧
      ¬ (panhandle 3 3 5).IsPaving := by
  refine ⟨panhandle_connected (by omega) (by omega) (by omega),
    panhandle_rank (by omega) (by omega) (by omega), fun hP ↦ ?_⟩
  let C : Set (Fin 5) := {(3 : Fin 5), 4}
  have hCE : C ⊆ (panhandle 3 3 5).E := by simp
  have hCcard : C.ncard < (panhandle 3 3 5).rank := by
    rw [panhandle_rank (by omega) (by omega) (by omega), ncard_pair (by decide)]
    omega
  have hCind : (panhandle 3 3 5).Indep C := hP.indep_of_ncard_lt_rank hCE (toFinite C) hCcard
  rw [panhandle_indep_iff (by omega) (by omega) (by omega)] at hCind
  have htail : C ∩ {i : Fin 5 | 3 ≤ i.val} = C := by
    refine inter_eq_self_of_subset_left fun i hi ↦ ?_
    rcases hi with rfl | rfl <;> decide
  have hle := hCind.2
  rw [htail, ncard_pair (by decide)] at hle
  omega

end ConjectureAndWitnesses

end Matroid

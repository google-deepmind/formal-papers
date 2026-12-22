module

public import PaperLib.Combinatorics.SetFamily.HammingDistance.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Polynomial Bound on Hamming Distance Sets and Subcube Averaging

This module establishes the polynomial-method upper bound on the size of a subset of a finite
Hamming cube `Fin n → α` in terms of its number of distinct positive Hamming distances, together
with its large-alphabet asymptotic consequence and coordinate-subcube averaging identities, all
proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All public declarations live in `namespace PaperLib.Finset`.

## Main results

* `PaperLib.Finset.card_le_sum_choose_mul_pow_of_hammingPosDistSet`: polynomial-method bound
  `#S ≤ ∑ i ∈ range (s + 1), n.choose i * (q - 1) ^ i` where `s = #(hammingPosDistSet S)`.
* `PaperLib.Finset.card_hammingDistSet_ge_of_large_alphabet`: for `α < β`, there exists `Q₀ ≥ 4`
  such that any `S ⊆ Fin n → F` over an alphabet of size `q ≥ Q₀` with `#S ≥ q ^ (β * n)` realizes
  at least `α * n` Hamming distances.
* `PaperLib.Finset.sum_card_filter_mem_powersetCard_pi`: exact double-counting formula summing
  `#(S ∩ ∏ i, T i)` over all product subcubes `∏ i, T i` with `#(T i) = r`.
* `PaperLib.Finset.card_le_of_forall_powersetCard_pi_le`: subcube-averaging upper bound on `#S`
  from a uniform upper bound on all `r`-subcubes.
* `PaperLib.Finset.exists_powersetCard_pi_card_ge`: existence of an `r`-subcube capturing at least
  an `(r / q) ^ n` fraction of `S`.

## References

* F. J. MacWilliams and N. J. A. Sloane (1977), *The Theory of Error-Correcting Codes*,
  North-Holland, `doi:10.1016/s0924-6509(08)x7030-8`.
* P. Frankl and V. Rödl (1987), *Forbidden Intersections*, Transactions of the American
  Mathematical Society **300**, 259–286, `doi:10.1090/s0002-9947-1987-0871675-6`.
* N. Alon and J. H. Spencer (2000), *The Probabilistic Method*, John Wiley & Sons,
  `doi:10.1002/0471722154`.
* P. Keevash, N. Lifshitz, E. Long, and D. Minzer (2023), *Forbidden intersections for codes*,
  Journal of the London Mathematical Society, `doi:10.1112/jlms.12801`.
* Nataly Brukhim, Ariel Bruner, Orit E. Raz, *A note on the distinct distances problem over
  finite fields*, arXiv:2510.10869 (2025) (source licensed under CC BY 4.0).

## Tags

combinatorics, set families, Hamming distance, polynomial method, subcube averaging
-/

public section

open _root_.Finset

namespace PaperLib.Finset

section PolynomialBound

variable {α : Type*} [Fintype α] [DecidableEq α] {n : ℕ}

private def coordSupp (a₀ : α) (z : Fin n → α) : Finset (Fin n) :=
  univ.filter fun i ↦ z i ≠ a₀

private def indicatorMonomial (a₀ : α) (z : Fin n → α) : (Fin n → α) → ℝ :=
  fun y ↦ if ∀ i ∈ coordSupp a₀ z, y i = z i then 1 else 0

private def boundedSupp (a₀ : α) (n k : ℕ) : Finset (Fin n → α) :=
  univ.filter fun z ↦ (coordSupp a₀ z).card ≤ k

private def monSpan (a₀ : α) (n k : ℕ) : Submodule ℝ ((Fin n → α) → ℝ) :=
  Submodule.span ℝ (Set.range fun z : boundedSupp a₀ n k ↦ indicatorMonomial a₀ z.val)

private def coordInd (j : Fin n) (b : α) : (Fin n → α) → ℝ :=
  fun y ↦ if y j = b then 1 else 0

private def distPoly (D : Finset ℕ) (x : Fin n → α) : (Fin n → α) → ℝ :=
  fun y ↦ ∏ d ∈ D, ((hammingDist x y : ℝ) - (d : ℝ))

private lemma card_filter_coordSupp_eq (a₀ : α) (I : Finset (Fin n)) :
    (univ.filter fun z : Fin n → α ↦ coordSupp a₀ z = I).card = (Fintype.card α - 1) ^ I.card := by
  have hEq :
      (univ.filter fun z : Fin n → α ↦ coordSupp a₀ z = I) =
        Fintype.piFinset fun j : Fin n ↦ if j ∈ I then univ.erase a₀ else {a₀} := by
    ext z
    simp only [coordSupp, Finset.ext_iff, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h j
      split_ifs with hI
      · exact mem_erase.mpr ⟨(h j).mpr hI, mem_univ _⟩
      · exact mem_singleton.mpr (by_contra fun hne ↦ hI ((h j).mp hne))
    · intro h j
      have hj := h j
      split_ifs at hj with hI
      · exact ⟨fun _ ↦ hI, fun _ ↦ (mem_erase.mp hj).1⟩
      · exact ⟨fun hne ↦ absurd (mem_singleton.mp hj) hne, fun hI' ↦ absurd hI' hI⟩
  rw [hEq, Fintype.card_piFinset]
  have hprod :
      ∏ j : Fin n, (if j ∈ I then (univ.erase a₀ : Finset α) else {a₀}).card =
        ∏ j : Fin n, if j ∈ I then Fintype.card α - 1 else 1 :=
    Finset.prod_congr rfl fun j _ ↦ by
      split_ifs
      · rw [card_erase_of_mem (mem_univ a₀), card_univ]
      · simp
  rw [hprod, prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

private lemma card_filter_card_coordSupp_eq (a₀ : α) (i : ℕ) :
    (univ.filter fun z : Fin n → α ↦ (coordSupp a₀ z).card = i).card =
      n.choose i * (Fintype.card α - 1) ^ i := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := coordSupp a₀) (t := (univ : Finset (Fin n)).powersetCard i)
    (fun z hz ↦ by
      simp only [mem_coe, mem_filter, mem_univ, true_and] at hz
      exact mem_powersetCard.mpr ⟨subset_univ _, hz⟩)]
  have hsum :
      ∑ I ∈ (univ : Finset (Fin n)).powersetCard i,
        ((univ.filter fun z : Fin n → α ↦ (coordSupp a₀ z).card = i).filter
          fun z ↦ coordSupp a₀ z = I).card =
        ∑ I ∈ (univ : Finset (Fin n)).powersetCard i, (Fintype.card α - 1) ^ i := by
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hIcard : I.card = i := (mem_powersetCard.mp hI).2
    have hfilt :
        ((univ.filter fun z : Fin n → α ↦ (coordSupp a₀ z).card = i).filter
          fun z ↦ coordSupp a₀ z = I) =
          univ.filter fun z : Fin n → α ↦ coordSupp a₀ z = I := by
      ext z; simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      intro hz; rw [hz, hIcard]
    rw [hfilt, card_filter_coordSupp_eq, hIcard]
  rw [hsum, sum_const, card_powersetCard, card_univ, Fintype.card_fin, smul_eq_mul]

private lemma card_boundedSupp (a₀ : α) (k : ℕ) :
    (boundedSupp a₀ n k).card = ∑ i ∈ range (k + 1), n.choose i * (Fintype.card α - 1) ^ i := by
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun z : Fin n → α ↦ (coordSupp a₀ z).card) (t := range (k + 1))
    (fun z hz ↦ by
      simp only [mem_coe, boundedSupp, mem_filter, mem_univ, true_and] at hz
      exact mem_range.mpr (Nat.lt_succ_of_le hz))]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hik : i ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hfilt :
      (boundedSupp a₀ n k).filter (fun z ↦ (coordSupp a₀ z).card = i) =
        univ.filter fun z : Fin n → α ↦ (coordSupp a₀ z).card = i := by
    ext z; simp only [boundedSupp, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hz; omega
  rw [hfilt, card_filter_card_coordSupp_eq]

private lemma monSpan_mono (a₀ : α) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    monSpan a₀ n k₁ ≤ monSpan a₀ n k₂ := by
  refine Submodule.span_mono ?_
  rintro _ ⟨⟨z, hz⟩, rfl⟩
  simp only [boundedSupp, mem_filter, mem_univ, true_and] at hz
  exact ⟨⟨z, mem_filter.mpr ⟨mem_univ _, hz.trans hk⟩⟩, rfl⟩

private lemma one_mem_monSpan_zero (a₀ : α) :
    (1 : (Fin n → α) → ℝ) ∈ monSpan a₀ n 0 := by
  have hsupp : coordSupp a₀ (fun _ : Fin n ↦ a₀) = ∅ := by ext i; simp [coordSupp]
  have hmem : (fun _ : Fin n ↦ a₀) ∈ boundedSupp a₀ n 0 := by simp [boundedSupp, hsupp]
  have h1 : indicatorMonomial a₀ (fun _ : Fin n ↦ a₀) = 1 := by
    ext y; simp [indicatorMonomial, hsupp]
  exact Submodule.subset_span ⟨⟨fun _ ↦ a₀, hmem⟩, h1⟩

private lemma indicatorMonomial_mul_coordInd_mem (a₀ : α) {k : ℕ} {z : Fin n → α}
    (hz : z ∈ boundedSupp a₀ n k) (j : Fin n) {b : α} (hb : b ≠ a₀) :
    indicatorMonomial a₀ z * coordInd j b ∈ monSpan a₀ n (k + 1) := by
  by_cases hj : j ∈ coordSupp a₀ z
  · by_cases hzb : z j = b
    · have hEq : indicatorMonomial a₀ z * coordInd j b = indicatorMonomial a₀ z := by
        ext y; simp only [Pi.mul_apply, indicatorMonomial, coordInd]
        split_ifs with h1 h2
        · ring
        · exact absurd (hzb ▸ h1 j hj) h2
        · ring
        · ring
      rw [hEq]
      exact monSpan_mono a₀ (Nat.le_succ k) (Submodule.subset_span ⟨⟨z, hz⟩, rfl⟩)
    · have hEq : indicatorMonomial a₀ z * coordInd j b = 0 := by
        ext y; simp only [Pi.mul_apply, indicatorMonomial, coordInd, Pi.zero_apply]
        split_ifs with h1 h2
        · exact absurd ((h1 j hj).symm.trans h2) hzb
        · ring
        · ring
        · ring
      rw [hEq]
      exact Submodule.zero_mem _
  · let z' : Fin n → α := Function.update z j b
    have hsupp' : coordSupp a₀ z' = insert j (coordSupp a₀ z) := by
      ext i
      simp only [coordSupp, mem_filter, mem_univ, true_and, mem_insert, z']
      by_cases hij : i = j
      · subst hij; simp [hb]
      · simp [hij]
    have hz' : z' ∈ boundedSupp a₀ n (k + 1) := by
      simp only [boundedSupp, mem_filter, mem_univ, true_and] at hz ⊢
      rw [hsupp', card_insert_of_notMem hj]; omega
    have hEq : indicatorMonomial a₀ z * coordInd j b = indicatorMonomial a₀ z' := by
      ext y
      have hiff :
          ((∀ i ∈ coordSupp a₀ z, y i = z i) ∧ y j = b) ↔
            (∀ i ∈ coordSupp a₀ z', y i = z' i) := by
        rw [hsupp']
        constructor
        · rintro ⟨h1, h2⟩ i hi
          rcases mem_insert.mp hi with rfl | hi
          · simp [z', h2]
          · have hij : i ≠ j := fun h ↦ hj (h ▸ hi)
            simp [z', Function.update_of_ne hij, h1 i hi]
        · intro h
          refine ⟨fun i hi ↦ ?_, by simpa [z'] using h j (mem_insert_self j _)⟩
          have hij : i ≠ j := fun h' ↦ hj (h' ▸ hi)
          simpa [z', Function.update_of_ne hij] using h i (mem_insert_of_mem hi)
      dsimp only [Pi.mul_apply, indicatorMonomial, coordInd]
      simp only [← hiff]
      split_ifs <;> simp_all
    rw [hEq]
    exact Submodule.subset_span ⟨⟨z', hz'⟩, rfl⟩

private lemma mul_coordInd_mem_monSpan (a₀ : α) {k : ℕ} {f : (Fin n → α) → ℝ}
    (hf : f ∈ monSpan a₀ n k) (j : Fin n) {b : α} (hb : b ≠ a₀) :
    f * coordInd j b ∈ monSpan a₀ n (k + 1) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨⟨z, hz⟩, rfl⟩
    exact indicatorMonomial_mul_coordInd_mem a₀ hz j hb
  · simp
  · intro u v _ _ hu hv; rw [add_mul]; exact Submodule.add_mem _ hu hv
  · intro c u _ hu; rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu

private lemma mul_hammingDist_sub_mem_monSpan (a₀ : α) {k : ℕ} {f : (Fin n → α) → ℝ}
    (hf : f ∈ monSpan a₀ n k) (x : Fin n → α) (d : ℕ) :
    f * (fun y ↦ (hammingDist x y : ℝ) - (d : ℝ)) ∈ monSpan a₀ n (k + 1) := by
  have hstep :
      ∀ j : Fin n,
        f * (fun y ↦ if x j ≠ y j then (1 : ℝ) else 0) ∈ monSpan a₀ n (k + 1) := by
    intro j
    by_cases hxj : x j = a₀
    · have hEq :
          f * (fun y ↦ if x j ≠ y j then (1 : ℝ) else 0) =
            ∑ b ∈ univ.erase a₀, f * coordInd j b := by
        ext y
        simp only [Pi.mul_apply, Finset.sum_apply, coordInd, hxj, ← Finset.mul_sum]
        congr 1
        by_cases hy : y j = a₀
        · simp [hy]
        · have hmem : y j ∈ (univ.erase a₀ : Finset α) := mem_erase.mpr ⟨hy, mem_univ _⟩
          have hsum : (∑ b ∈ univ.erase a₀, if y j = b then (1 : ℝ) else 0) = 1 := by
            rw [Finset.sum_ite_eq (univ.erase a₀) (y j) (fun _ ↦ (1 : ℝ))]; simp [hmem]
          simp [hsum, Ne.symm hy]
      rw [hEq]
      exact Submodule.sum_mem _ fun b hb ↦
        mul_coordInd_mem_monSpan a₀ hf j (mem_erase.mp hb).1
    · have hEq :
          f * (fun y ↦ if x j ≠ y j then (1 : ℝ) else 0) = f - f * coordInd j (x j) := by
        ext y
        simp only [Pi.mul_apply, Pi.sub_apply, coordInd]
        by_cases hy : y j = x j
        · simp [hy]
        · simp [hy, Ne.symm hy]
      rw [hEq]
      exact Submodule.sub_mem _
        (monSpan_mono a₀ (Nat.le_succ k) hf) (mul_coordInd_mem_monSpan a₀ hf j hxj)
  have hdecomp :
      f * (fun y ↦ (hammingDist x y : ℝ) - (d : ℝ)) =
        (∑ j : Fin n, f * fun y ↦ if x j ≠ y j then (1 : ℝ) else 0) - (d : ℝ) • f := by
    ext y
    simp only [Pi.mul_apply, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum]
    have hhd : (hammingDist x y : ℝ) = ∑ j : Fin n, if x j ≠ y j then (1 : ℝ) else 0 := by
      rw [hammingDist, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
    rw [hhd]; ring
  rw [hdecomp]
  exact Submodule.sub_mem _ (Submodule.sum_mem _ fun j _ ↦ hstep j)
    (Submodule.smul_mem _ (d : ℝ) (monSpan_mono a₀ (Nat.le_succ k) hf))

private lemma distPoly_mem_monSpan (a₀ : α) (x : Fin n → α) (D : Finset ℕ) :
    distPoly D x ∈ monSpan a₀ n D.card := by
  induction D using Finset.induction_on with
  | empty =>
    have hEq : distPoly ∅ x = (1 : (Fin n → α) → ℝ) := by ext _; simp [distPoly]
    rw [hEq, card_empty]; exact one_mem_monSpan_zero a₀
  | @insert d D hd ih =>
    have hEq :
        distPoly (insert d D) x =
          distPoly D x * fun y ↦ (hammingDist x y : ℝ) - (d : ℝ) := by
      ext y; simp only [distPoly, Pi.mul_apply, prod_insert hd]; ring
    rw [hEq, card_insert_of_notMem hd]
    exact mul_hammingDist_sub_mem_monSpan a₀ ih x d

omit [Fintype α] in
private lemma linearIndependent_distPoly (S : Finset (Fin n → α)) :
    LinearIndependent ℝ (fun x : S ↦ distPoly (hammingPosDistSet S) x.val) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg x₀
  have h0 : (∑ x : S, g x • distPoly (hammingPosDistSet S) x.val) x₀.val = 0 := congrFun hg x₀.val
  rw [Finset.sum_apply] at h0
  have hsingle :
      (∑ x : S, (g x • distPoly (hammingPosDistSet S) x.val) x₀.val) =
        g x₀ * distPoly (hammingPosDistSet S) x₀.val x₀.val := by
    rw [Finset.sum_eq_single x₀]
    · simp
    · intro x _ hne
      have hmem : hammingDist x.val x₀.val ∈ hammingPosDistSet S :=
        mem_hammingPosDistSet.mpr ⟨x.val, x.property, x₀.val, x₀.property, fun h ↦ hne
            (Subtype.ext h), rfl⟩
      have hzero : distPoly (hammingPosDistSet S) x.val x₀.val = 0 :=
        Finset.prod_eq_zero hmem (sub_self _)
      simp [hzero]
    · exact fun h ↦ absurd (mem_univ x₀) h
  rw [hsingle] at h0
  have hne0 : distPoly (hammingPosDistSet S) x₀.val x₀.val ≠ 0 := by
    dsimp only [distPoly]
    rw [Finset.prod_ne_zero_iff]
    intro d hd
    rw [hammingDist_self, Nat.cast_zero, zero_sub, neg_ne_zero, Nat.cast_ne_zero]
    exact fun hd0 ↦ zero_notMem_hammingPosDistSet S (hd0 ▸ hd)
  exact (mul_eq_zero.mp h0).resolve_right hne0

end PolynomialBound

/-- Polynomial-method upper bound on the cardinality of a subset `S` of the Hamming cube
`Fin n → α` in terms of the number `s = #(hammingPosDistSet S)` of distinct positive Hamming
distances realized by `S`. -/
theorem card_le_sum_choose_mul_pow_of_hammingPosDistSet {α : Type*} [Fintype α] [DecidableEq α]
    {n : ℕ} (S : Finset (Fin n → α)) :
    S.card ≤ ∑ i ∈ range ((hammingPosDistSet S).card + 1),
      n.choose i * (Fintype.card α - 1) ^ i := by
  by_cases hα : Nonempty α
  · obtain ⟨a₀⟩ := hα
    set D := hammingPosDistSet S
    let f : S → monSpan a₀ n D.card := fun x ↦ ⟨distPoly D x.val, distPoly_mem_monSpan a₀ x.val D⟩
    have hli : LinearIndependent ℝ f :=
      (linearIndependent_distPoly S).of_comp (monSpan a₀ n D.card).subtype
    calc
      S.card = Fintype.card S := (Fintype.card_coe S).symm
      _ ≤ Module.finrank ℝ (monSpan a₀ n D.card) := hli.fintype_card_le_finrank
      _ ≤ Fintype.card (boundedSupp a₀ n D.card) :=
        finrank_range_le_card (R := ℝ) fun z : boundedSupp a₀ n D.card ↦ indicatorMonomial a₀ z.val
      _ = (boundedSupp a₀ n D.card).card := Fintype.card_coe _
      _ = ∑ i ∈ range (D.card + 1), n.choose i * (Fintype.card α - 1) ^ i :=
        card_boundedSupp a₀ D.card
  · rw [not_nonempty_iff] at hα
    cases n with
    | zero =>
      have hle : S.card ≤ 1 := (card_le_univ S).trans (by simp)
      have hterm :
          1 ≤ ∑ i ∈ range ((hammingPosDistSet S).card + 1),
            Nat.choose 0 i * (Fintype.card α - 1) ^ i := by
        simpa using Finset.single_le_sum
          (f := fun i ↦ Nat.choose 0 i * (Fintype.card α - 1) ^ i)
          (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.succ_pos _))
      exact hle.trans hterm
    | succ m =>
      have hSempty : S = ∅ := by ext x; exact False.elim (hα.false (x 0))
      simp [hSempty]

/-- For `α < β`, there exists an alphabet threshold `Q₀ ≥ 4` such that every subset
`S ⊆ Fin n → F` over an alphabet of size `q ≥ Q₀` with `#S ≥ q ^ (β * n)` realizes at least
`α * n` Hamming distances. -/
theorem card_hammingDistSet_ge_of_large_alphabet {α β : ℝ} (hαβ : α < β) :
    ∃ Q₀ : ℕ, 4 ≤ Q₀ ∧
      ∀ (F : Type*) [Fintype F] [DecidableEq F], Q₀ ≤ Fintype.card F →
        ∀ (n : ℕ) (S : Finset (Fin n → F)),
          (Fintype.card F : ℝ) ^ (β * n) ≤ (S.card : ℝ) →
            α * n ≤ ((hammingDistSet S).card : ℝ) := by
  have hba : 0 < β - α := sub_pos.mpr hαβ
  refine ⟨max 4 (Nat.ceil ((2 : ℝ) ^ (1 / (β - α))) + 1), le_max_left _ _, ?_⟩
  intro F _ _ hQ₀ n S hS
  set q : ℕ := Fintype.card F
  have hq4 : 4 ≤ q := (le_max_left _ _).trans hQ₀
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  have hq0 : (0 : ℝ) < q := by linarith
  have hq_pow : (2 : ℝ) < (q : ℝ) ^ (β - α) := by
    have hlt : (2 : ℝ) ^ (1 / (β - α)) < (q : ℝ) := by
      have h1 := Nat.le_ceil ((2 : ℝ) ^ (1 / (β - α)))
      have h2 : (Nat.ceil ((2 : ℝ) ^ (1 / (β - α))) : ℝ) <
          ((Nat.ceil ((2 : ℝ) ^ (1 / (β - α))) + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_succ_self _
      have h3 : ((Nat.ceil ((2 : ℝ) ^ (1 / (β - α))) + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
        exact_mod_cast (le_max_right _ _).trans hQ₀
      linarith
    have hpow := Real.rpow_lt_rpow (by positivity) hlt hba
    rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hba.ne', Real.rpow_one] at hpow
    exact hpow
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · by_contra hlt
    push Not at hlt
    have hSne : S.Nonempty := by
      rw [← Finset.ne_empty_iff_nonempty]
      intro hE
      rw [hE, card_empty, Nat.cast_zero] at hS
      linarith [Real.rpow_pos_of_pos hq0 (β * n)]
    set s : ℕ := (hammingPosDistSet S).card
    have hds : (hammingDistSet S).card = s + 1 :=
      card_hammingDistSet_eq_card_hammingPosDistSet_add_one hSne
    have hs_lt : (s : ℝ) < α * n := by rw [hds, Nat.cast_add, Nat.cast_one] at hlt; linarith
    have hs_le_n : s ≤ n :=
      (card_le_card (hammingPosDistSet_subset_Icc S)).trans (by simp)
    have hbound_nat : S.card ≤ 2 ^ n * q ^ s := by
      calc
        S.card ≤ ∑ i ∈ range (s + 1), n.choose i * (q - 1) ^ i :=
          card_le_sum_choose_mul_pow_of_hammingPosDistSet S
        _ ≤ ∑ i ∈ range (s + 1), n.choose i * q ^ s := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          have his : i ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hi)
          exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.sub_le q 1) i).trans
            (Nat.pow_le_pow_right (by omega) his))
        _ = (∑ i ∈ range (s + 1), n.choose i) * q ^ s := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑ i ∈ range (n + 1), n.choose i) * q ^ s :=
          Nat.mul_le_mul_right _
            (Finset.sum_le_sum_of_subset (range_mono (Nat.succ_le_succ hs_le_n)))
        _ = 2 ^ n * q ^ s := by rw [Nat.sum_range_choose]
    have hbound_real : (S.card : ℝ) ≤ (2 : ℝ) ^ n * (q : ℝ) ^ (s : ℝ) := by
      have hcast : (S.card : ℝ) ≤ ((2 ^ n * q ^ s : ℕ) : ℝ) := by exact_mod_cast hbound_nat
      simpa [Real.rpow_natCast] using hcast
    have hqs : (q : ℝ) ^ (s : ℝ) ≤ (q : ℝ) ^ (α * n) :=
      Real.rpow_le_rpow_of_exponent_le hq1 hs_lt.le
    have h2n : (2 : ℝ) ^ n < (q : ℝ) ^ ((β - α) * n) := by
      have hlt_n := pow_lt_pow_left₀ hq_pow (by positivity) hn.ne'
      rwa [← Real.rpow_natCast ((q : ℝ) ^ (β - α)) n, ← Real.rpow_mul hq0.le] at hlt_n
    have hstrict : (S.card : ℝ) < (q : ℝ) ^ (β * n) := by
      calc
        (S.card : ℝ) ≤ (2 : ℝ) ^ n * (q : ℝ) ^ (s : ℝ) := hbound_real
        _ ≤ (2 : ℝ) ^ n * (q : ℝ) ^ (α * n) := mul_le_mul_of_nonneg_left hqs (by positivity)
        _ < (q : ℝ) ^ ((β - α) * n) * (q : ℝ) ^ (α * n) :=
          mul_lt_mul_of_pos_right h2n (Real.rpow_pos_of_pos hq0 _)
        _ = (q : ℝ) ^ ((β - α) * n + α * n) := (Real.rpow_add hq0 _ _).symm
        _ = (q : ℝ) ^ (β * n) := by ring_nf
    linarith

private lemma card_powersetCard_filter_mem {α : Type*} [Fintype α] [DecidableEq α]
    {r : ℕ} (hr1 : 1 ≤ r) (a : α) :
    (((univ : Finset α).powersetCard r).filter fun A ↦ a ∈ A).card =
      (Fintype.card α - 1).choose (r - 1) := by
  have hbij :
      (((univ : Finset α).powersetCard r).filter fun A ↦ a ∈ A).card =
        ((univ.erase a).powersetCard (r - 1)).card := by
    refine Finset.card_bij (fun A _ ↦ A.erase a) ?_ ?_ ?_
    · intro A hA
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and] at hA
      refine mem_powersetCard.mpr
        ⟨fun x hx ↦ mem_erase.mpr ⟨(mem_erase.mp hx).1, mem_univ x⟩, ?_⟩
      rw [card_erase_of_mem hA.2, hA.1]
    · intro A₁ hA₁ A₂ hA₂ hEq
      simp only [mem_filter] at hA₁ hA₂
      rw [← insert_erase hA₁.2, ← insert_erase hA₂.2, hEq]
    · intro B hB
      rw [mem_powersetCard] at hB
      have haB : a ∉ B := fun h ↦ (mem_erase.mp (hB.1 h)).1 rfl
      refine ⟨insert a B, ?_, erase_insert haB⟩
      simp only [mem_filter, mem_powersetCard, subset_univ, true_and, mem_insert_self, and_true]
      rw [card_insert_of_notMem haB, hB.2]; omega
  rw [hbij, card_powersetCard, card_erase_of_mem (mem_univ a), card_univ]

/-- Exact double-counting formula for the sum of `#(S ∩ ∏ i, T i)` over all product subcubes
`T : Fin n → Finset α` with `#(T i) = r` for every coordinate `i`. -/
theorem sum_card_filter_mem_powersetCard_pi {α : Type*} [Fintype α] [DecidableEq α]
    {n r : ℕ} (hr1 : 1 ≤ r) (S : Finset (Fin n → α)) :
    ∑ T ∈ Fintype.piFinset (fun _ : Fin n ↦ (univ : Finset α).powersetCard r),
      (S.filter fun x ↦ ∀ i, x i ∈ T i).card =
        ((Fintype.card α - 1).choose (r - 1)) ^ n * S.card := by
  let P := Fintype.piFinset (fun _ : Fin n ↦ (univ : Finset α).powersetCard r)
  have hswap :
      ∑ T ∈ P, (S.filter fun x ↦ ∀ i, x i ∈ T i).card =
        ∑ x ∈ S, (P.filter fun T ↦ ∀ i, x i ∈ T i).card := by
    simp only [Finset.card_filter]; exact Finset.sum_comm
  rw [hswap]
  have hconst :
      ∀ x ∈ S, (P.filter fun T ↦ ∀ i, x i ∈ T i).card =
        ((Fintype.card α - 1).choose (r - 1)) ^ n := by
    intro x _
    have hEq :
        (P.filter fun T ↦ ∀ i, x i ∈ T i) =
          Fintype.piFinset fun i : Fin n ↦
            ((univ : Finset α).powersetCard r).filter fun A ↦ x i ∈ A := by
      ext T; simp only [P, mem_filter, Fintype.mem_piFinset, ← forall_and]
    rw [hEq, Fintype.card_piFinset]
    have hprod :
        ∏ i : Fin n, (((univ : Finset α).powersetCard r).filter fun A ↦ x i ∈ A).card =
          ∏ _ : Fin n, (Fintype.card α - 1).choose (r - 1) :=
      Finset.prod_congr rfl fun i _ ↦ card_powersetCard_filter_mem hr1 (x i)
    rw [hprod, prod_const, card_univ, Fintype.card_fin]
  rw [Finset.sum_congr rfl hconst, sum_const, smul_eq_mul, mul_comm]

/-- Subcube-averaging upper bound: if every coordinate `r`-subcube intersects `S` in at most `B`
points, then `#S ≤ (q / r) ^ n * B`. -/
theorem card_le_of_forall_powersetCard_pi_le {α : Type*} [Fintype α] [DecidableEq α]
    {n r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card α) (S : Finset (Fin n → α))
    {B : ℝ}
    (hB : ∀ T : Fin n → Finset α, (∀ i, (T i).card = r) →
      ((S.filter fun x ↦ ∀ i, x i ∈ T i).card : ℝ) ≤ B) :
    (S.card : ℝ) ≤ ((Fintype.card α : ℝ) / (r : ℝ)) ^ n * B := by
  set q : ℕ := Fintype.card α
  let P := Fintype.piFinset (fun _ : Fin n ↦ (univ : Finset α).powersetCard r)
  have hsum_real :
      (((q - 1).choose (r - 1) : ℝ) ^ n) * (S.card : ℝ) =
        ∑ T ∈ P, ((S.filter fun x ↦ ∀ i, x i ∈ T i).card : ℝ) := by
    have h := congrArg (Nat.cast (R := ℝ)) (sum_card_filter_mem_powersetCard_pi hr1 S)
    push_cast at h; exact h.symm
  have hPcard : (P.card : ℝ) = ((q.choose r : ℝ) ^ n) := by
    have hnat : P.card = (q.choose r) ^ n := by
      simp [P, q, Fintype.card_piFinset, card_powersetCard]
    exact_mod_cast hnat
  have hmul : (((q - 1).choose (r - 1) : ℝ) ^ n) * (S.card : ℝ) ≤ ((q.choose r : ℝ) ^ n) * B := by
    rw [hsum_real, ← hPcard]
    calc
      ∑ T ∈ P, ((S.filter fun x ↦ ∀ i, x i ∈ T i).card : ℝ) ≤ ∑ _T ∈ P, B :=
        Finset.sum_le_sum fun T hT ↦ hB T fun i ↦
          (mem_powersetCard.mp (Fintype.mem_piFinset.mp hT i)).2
      _ = (P.card : ℝ) * B := by simp
  have hchoose_pos : (0 : ℝ) < ((q - 1).choose (r - 1) : ℝ) := by
    exact_mod_cast Nat.choose_pos (Nat.sub_le_sub_right hrq 1)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have habs_nat : r * q.choose r = q * (q - 1).choose (r - 1) := by
    have h1 : (r - 1 + 1) * ((q - 1 + 1).choose (r - 1 + 1)) =
        (q - 1 + 1) * (q - 1).choose (r - 1) := by
      simpa [mul_comm] using (Nat.add_one_mul_choose_eq (q - 1) (r - 1)).symm
    simpa [Nat.sub_add_cancel hr1, Nat.sub_add_cancel (hr1.trans hrq)] using h1
  have hratio : (q.choose r : ℝ) / ((q - 1).choose (r - 1) : ℝ) = (q : ℝ) / (r : ℝ) := by
    have habs_real : (r : ℝ) * (q.choose r : ℝ) = (q : ℝ) * ((q - 1).choose (r - 1) : ℝ) := by
      exact_mod_cast habs_nat
    rw [div_eq_div_iff hchoose_pos.ne' hr_pos.ne']; linarith
  calc
    (S.card : ℝ) ≤ (((q.choose r : ℝ) ^ n) * B) / (((q - 1).choose (r - 1) : ℝ) ^ n) :=
      (le_div_iff₀' (pow_pos hchoose_pos n)).mpr hmul
    _ = ((q.choose r : ℝ) / ((q - 1).choose (r - 1) : ℝ)) ^ n * B := by
      rw [div_pow, div_mul_eq_mul_div]
    _ = ((q : ℝ) / (r : ℝ)) ^ n * B := by rw [hratio]

/-- Existence of a coordinate `r`-subcube capturing at least an `(r / q) ^ n` fraction of `S`. -/
theorem exists_powersetCard_pi_card_ge {α : Type*} [Fintype α] [DecidableEq α]
    {n r : ℕ} (hr1 : 1 ≤ r) (hrq : r ≤ Fintype.card α) (S : Finset (Fin n → α)) :
    ∃ T : Fin n → Finset α, (∀ i, (T i).card = r) ∧
      ((r : ℝ) / (Fintype.card α : ℝ)) ^ n * (S.card : ℝ) ≤
        ((S.filter fun x ↦ ∀ i, x i ∈ T i).card : ℝ) := by
  set q : ℕ := Fintype.card α
  let P := Fintype.piFinset (fun _ : Fin n ↦ (univ : Finset α).powersetCard r)
  have hPne : P.Nonempty := by
    rw [← Finset.card_pos]
    have hnat : P.card = (q.choose r) ^ n := by
      simp [P, q, Fintype.card_piFinset, card_powersetCard]
    rw [hnat]
    exact pow_pos (Nat.choose_pos hrq) n
  have hmax :=
    Finset.exists_max_image P (fun T ↦ ((S.filter fun x ↦ ∀ i, x i ∈ T i).card : ℝ)) hPne
  rcases hmax with ⟨T₀, hT₀_mem, hT₀_max⟩
  refine ⟨T₀, fun i ↦ (mem_powersetCard.mp (Fintype.mem_piFinset.mp hT₀_mem i)).2, ?_⟩
  have hB :
      ∀ T : Fin n → Finset α, (∀ i, (T i).card = r) →
        ((S.filter fun x ↦ ∀ i, x i ∈ T i).card : ℝ) ≤
          ((S.filter fun x ↦ ∀ i, x i ∈ T₀ i).card : ℝ) := fun T hT ↦
    hT₀_max T (Fintype.mem_piFinset.mpr fun i ↦ mem_powersetCard.mpr ⟨subset_univ _, hT i⟩)
  have hle := card_le_of_forall_powersetCard_pi_le hr1 hrq S hB
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr1
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (hr1.trans hrq)
  calc
    ((r : ℝ) / (q : ℝ)) ^ n * (S.card : ℝ) ≤
        ((r : ℝ) / (q : ℝ)) ^ n * (((q : ℝ) / (r : ℝ)) ^ n *
          ((S.filter fun x ↦ ∀ i, x i ∈ T₀ i).card : ℝ)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    _ = (((r : ℝ) / (q : ℝ)) * ((q : ℝ) / (r : ℝ))) ^ n *
          ((S.filter fun x ↦ ∀ i, x i ∈ T₀ i).card : ℝ) := by
      rw [← mul_assoc, ← mul_pow]
    _ = ((S.filter fun x ↦ ∀ i, x i ∈ T₀ i).card : ℝ) := by
      have h1 : ((r : ℝ) / (q : ℝ)) * ((q : ℝ) / (r : ℝ)) = 1 := by
        field_simp [hr_pos.ne', hq_pos.ne']
      rw [h1, one_pow, one_mul]

end PaperLib.Finset

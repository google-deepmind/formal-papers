/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.GroupTheory.Braid.LawrenceKrammer.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Algebraic.Basic

import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber
import Mathlib.Tactic.Linarith

/-!
# Faithfulness of the Lawrence–Krammer Representation and Complex Linearity of Braid Groups

This module proves unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) that the specialized Lawrence–Krammer representation
`PaperLib.BraidGroup.lawrenceKrammerRep` constructed in
`PaperLib.GroupTheory.Braid.LawrenceKrammer.Basic` is faithful whenever the unit parameter
`t : Rˣ` is transcendental over `ℚ`. Specializing to `R = ℂ` at Liouville's transcendental
constant yields Bigelow and Krammer's complex linearity theorem
`BraidGroup n ↪ Matrix.GeneralLinearGroup (Fin d) ℂ` for every `n : ℕ`.

## Main results

- `PaperLib.BraidGroup.permInvSet`, `PaperLib.BraidGroup.allOnesVec`,
  `PaperLib.BraidGroup.positiveBraidZeroSet`: permutation inversion sets and the `t = 0`
  positive-braid zero-set invariant.
- `PaperLib.BraidGroup.simpleLift_leftDvd_iff_invSet_subset_zeroSet`: exact characterization of
  simple left divisors in the positive braid monoid $B_n^+$ via the `t = 0` zero set.
- `PaperLib.BraidGroup.lawrenceKrammerRep_injective`: faithfulness of `lawrenceKrammerRep t n`
  for every unit `t : Rˣ` transcendental over `ℚ`.
- `PaperLib.BraidGroup.exists_injective_generalLinearGroup_complex_of_lawrenceKrammer`: existence
  of a faithful complex matrix representation `BraidGroup n →* GeneralLinearGroup (Fin d) ℂ` for
  every `n : ℕ`.

## References

- R. J. Lawrence, "Homological representations of the Hecke algebra", *Comm. Math. Phys.* **135**
  (1990), no. 1, 141–191 (DOI: `10.1007/BF02097660`).
- S. J. Bigelow, "Braid groups are linear", *J. Amer. Math. Soc.* **14** (2001), no. 2, 471–486,
  Theorem 1.1 (DOI: `10.1090/s0894-0347-00-00361-1`).
- D. Krammer, "Braid groups are linear", *Ann. of Math.* (2) **155** (2002), no. 1, 131–163,
  Theorem 6.1 (DOI: `10.2307/3062152`).
- C. Kassel and V. Turaev, *Braid Groups*, Graduate Texts in Mathematics **247**, Springer, 2008,
  Chapter 3 (DOI: `10.1007/978-0-387-68548-9`).
-/

public section

namespace PaperLib

namespace BraidGroup

open TauCeti TauCeti.BraidGroup

/-! ### 4. Permutation Inversion Sets and Positive-Braid Left Divisibility -/

section InversionAndDivisibility

/-- Inversion set of a permutation `q : Equiv.Perm (Fin n)` inside `LawrenceKrammerIndex n`. -/
def permInvSet {n : ℕ} (q : Equiv.Perm (Fin n)) : Set (LawrenceKrammerIndex n) :=
  {p | q p.snd < q p.fst}

private theorem permInvSet_one (n : ℕ) : permInvSet (1 : Equiv.Perm (Fin n)) = ∅ := by
  ext p; simp [permInvSet, not_lt.mpr (le_of_lt p.lt)]

private theorem permInvSet_eq_empty_iff {n : ℕ} (q : Equiv.Perm (Fin n)) :
    permInvSet q = ∅ ↔ q = 1 := by
  constructor
  · intro h
    have hcard : (TauCeti.permCoxeterSystem n).length q = 0 := by
      rw [TauCeti.permCoxeterSystem_length_eq_card_inversion, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro p _ hinv
      have hmem : (⟨p.1, p.2, hinv.1⟩ : LawrenceKrammerIndex n) ∈ permInvSet q := hinv.2
      rw [h] at hmem; exact hmem
    exact (TauCeti.permCoxeterSystem n).length_eq_zero_iff.mp hcard
  · rintro rfl; exact permInvSet_one n

/-- Inversion-set inclusion `permInvSet u⁻¹ ⊆ permInvSet w⁻¹` implies
`length w = length u + length (u⁻¹ * w)` in `permCoxeterSystem n`. -/
private theorem length_add_of_permInvSet_subset {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (hsub : permInvSet u⁻¹ ⊆ permInvSet w⁻¹) :
    (TauCeti.permCoxeterSystem n).length w =
      (TauCeti.permCoxeterSystem n).length u + (TauCeti.permCoxeterSystem n).length (u⁻¹ * w) := by
  let cs := TauCeti.permCoxeterSystem n
  rw [← cs.length_inv w, ← cs.length_inv u, ← cs.length_inv (u⁻¹ * w)]
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion,
    TauCeti.permCoxeterSystem_length_eq_card_inversion,
    TauCeti.permCoxeterSystem_length_eq_card_inversion]
  -- Re-index pairs (a, b) with a < b via the involution u (putting endpoints in increasing order)
  let Inv (q : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ q p.2 < q p.1
  change (Inv w⁻¹).card = (Inv u⁻¹).card + (Inv (u⁻¹ * w)⁻¹).card
  have hsubF : Inv u⁻¹ ⊆ Inv w⁻¹ := by
    intro p hp
    simp only [Inv, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, hsub (show (⟨p.1, p.2, hp.1⟩ : LawrenceKrammerIndex n) ∈ permInvSet u⁻¹ from hp.2)⟩
  rw [← Finset.card_sdiff_add_card_eq_card hsubF, add_comm]
  congr 1
  symm
  -- Biject Inv (w⁻¹ * u) with Inv w⁻¹ \ Inv u⁻¹ via (a, b) ↦ (u a, u b)
  refine Finset.card_bij (fun p _ ↦ (u p.1, u p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Inv, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply] at hp
    have hlt : u p.1 < u p.2 := by
      by_contra hge
      have hgt : u p.2 < u p.1 := lt_of_le_of_ne (not_lt.mp hge)
        (fun h ↦ ne_of_lt hp.1 (u.injective h.symm))
      have hu : (⟨u p.2, u p.1, hgt⟩ : LawrenceKrammerIndex n) ∈ permInvSet u⁻¹ := by
        simp [permInvSet, hp.1]
      have hw := hsub hu
      simp only [permInvSet] at hw
      exact not_lt.mpr (le_of_lt hp.2) hw
    simp only [Inv, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨hlt, hp.2⟩, ?_⟩
    intro hcontra
    simp only [Equiv.Perm.inv_def, Equiv.symm_apply_apply] at hcontra
    exact not_lt.mpr (le_of_lt hp.1) hcontra.2
  · intro p₁ _ p₂ _ h
    exact Prod.ext (u.injective (congrArg Prod.fst h)) (u.injective (congrArg Prod.snd h))
  · intro q hq
    simp only [Inv, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    have hlt : u⁻¹ q.1 < u⁻¹ q.2 := by
      by_contra hge
      have hgt : u⁻¹ q.2 < u⁻¹ q.1 := lt_of_le_of_ne (not_lt.mp hge)
        (fun h ↦ ne_of_lt hq.1.1 (u⁻¹.injective h.symm))
      exact hq.2 ⟨hq.1.1, hgt⟩
    refine ⟨(u⁻¹ q.1, u⁻¹ q.2), ?_, ?_⟩
    · simp only [Inv, Finset.mem_filter, Finset.mem_univ, true_and]
      have hu : ∀ x, u (u⁻¹ x) = x := fun x ↦ u.apply_symm_apply x
      rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hu, hu]
      exact ⟨hlt, hq.1.2⟩
    · exact Prod.ext (u.apply_symm_apply q.1) (u.apply_symm_apply q.2)

/-- Converse: `length w = length u + length (u⁻¹ * w)` implies `permInvSet u⁻¹ ⊆ permInvSet w⁻¹`. -/
private theorem permInvSet_subset_of_length_add {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (hadd : (TauCeti.permCoxeterSystem n).length w =
      (TauCeti.permCoxeterSystem n).length u + (TauCeti.permCoxeterSystem n).length (u⁻¹ * w)) :
    permInvSet u⁻¹ ⊆ permInvSet w⁻¹ := by
  let cs := TauCeti.permCoxeterSystem n
  have hinv_add : cs.length w⁻¹ = cs.length u⁻¹ + cs.length (u⁻¹ * w)⁻¹ := by
    simpa only [cs.length_inv] using hadd
  let Inv (q : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p ↦ p.1 < p.2 ∧ q p.2 < q p.1
  rw [TauCeti.permCoxeterSystem_length_eq_card_inversion,
    TauCeti.permCoxeterSystem_length_eq_card_inversion,
    TauCeti.permCoxeterSystem_length_eq_card_inversion] at hinv_add
  by_contra hnsub
  rw [Set.not_subset] at hnsub
  obtain ⟨p, hp_u, hp_nw⟩ := hnsub
  let A := Inv u⁻¹
  let B := Inv (u⁻¹ * w)⁻¹
  let C := Inv w⁻¹
  have hpA : (p.fst, p.snd) ∈ A := by
    simp only [A, Inv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p.lt, hp_u⟩
  have hpC : (p.fst, p.snd) ∉ C := by
    simp only [C, Inv, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h ↦ hp_nw h.2
  have hCA_lt : (C ∩ A).card < A.card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.inter_subset_right, ?_⟩)
    intro heq
    have : (p.fst, p.snd) ∈ C ∩ A := heq.symm ▸ hpA
    exact hpC (Finset.mem_inter.mp this).1
  have hCsA_le : (C \ A).card ≤ B.card := by
    refine Finset.card_le_card_of_injOn (fun q ↦ (u⁻¹ q.1, u⁻¹ q.2)) ?_ ?_
    · intro q hq
      simp only [Finset.mem_coe, C, A, B, Inv, Finset.mem_sdiff, Finset.mem_filter,
        Finset.mem_univ, true_and] at hq ⊢
      have hu : ∀ x, u (u⁻¹ x) = x := fun x ↦ u.apply_symm_apply x
      rw [mul_inv_rev, inv_inv, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hu, hu]
      have hlt : u⁻¹ q.1 < u⁻¹ q.2 := by
        by_contra hge
        have hgt : u⁻¹ q.2 < u⁻¹ q.1 := lt_of_le_of_ne (not_lt.mp hge)
          (fun h ↦ ne_of_lt hq.1.1 (u⁻¹.injective h.symm))
        exact hq.2 ⟨hq.1.1, hgt⟩
      exact ⟨hlt, hq.1.2⟩
    · intro q₁ _ q₂ _ h
      exact Prod.ext (u⁻¹.injective (congrArg Prod.fst h)) (u⁻¹.injective (congrArg Prod.snd h))
  have hC_eq : C.card = (C ∩ A).card + (C \ A).card := by
    rw [Finset.card_inter_add_card_sdiff]
  change C.card = A.card + B.card at hinv_add
  omega

/-- Construct a permutation from a transitive, co-transitive subset `T` of `LawrenceKrammerIndex n`
whose inversion set is exactly `T`. -/
private theorem exists_perm_permInvSet_eq {n : ℕ} (T : Set (LawrenceKrammerIndex n))
    (htrans : IsTransitiveIndexSet T)
    (hcotrans : ∀ {a b c : Fin n} (hab : a < b) (hbc : b < c),
      (⟨a, c, lt_trans hab hbc⟩ : LawrenceKrammerIndex n) ∈ T →
      (⟨a, b, hab⟩ : LawrenceKrammerIndex n) ∈ T ∨ (⟨b, c, hbc⟩ : LawrenceKrammerIndex n) ∈ T) :
    ∃ q : Equiv.Perm (Fin n), permInvSet q = T := by
  classical
  rw [isTransitiveIndexSet_iff] at htrans
  let r : Fin n → Fin n → Prop := fun i j ↦
    (∃ h : i < j, (⟨i, j, h⟩ : LawrenceKrammerIndex n) ∉ T) ∨
    (∃ h : j < i, (⟨j, i, h⟩ : LawrenceKrammerIndex n) ∈ T)
  have hirr : ∀ i, ¬ r i i := by
    intro i; rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact lt_irrefl i h
  have htri : ∀ i j, i ≠ j → r i j ∨ r j i := by
    intro i j hne
    rcases lt_or_gt_of_ne hne with h | h
    · by_cases hT : (⟨i, j, h⟩ : LawrenceKrammerIndex n) ∈ T
      · exact Or.inr (Or.inr ⟨h, hT⟩)
      · exact Or.inl (Or.inl ⟨h, hT⟩)
    · by_cases hT : (⟨j, i, h⟩ : LawrenceKrammerIndex n) ∈ T
      · exact Or.inl (Or.inr ⟨h, hT⟩)
      · exact Or.inr (Or.inl ⟨h, hT⟩)
  have htr : ∀ {a b c}, r a b → r b c → r a c := by
    intro a b c hab hbc
    rcases hab with ⟨h1, hn1⟩ | ⟨h1, ht1⟩ <;> rcases hbc with ⟨h2, hn2⟩ | ⟨h2, ht2⟩
    · refine Or.inl ⟨lt_trans h1 h2, fun hT ↦ ?_⟩
      rcases hcotrans h1 h2 hT with h | h
      · exact hn1 h
      · exact hn2 h
    · rcases lt_trichotomy a c with hac | rfl | hca
      · exact Or.inl ⟨hac, fun hT ↦ hn1 (htrans hac h2 hT ht2)⟩
      · exact absurd ht2 hn1
      · refine Or.inr ⟨hca, ?_⟩
        rcases hcotrans hca h1 ht2 with h | h
        · exact h
        · exact absurd h hn1
    · rcases lt_trichotomy a c with hac | rfl | hca
      · exact Or.inl ⟨hac, fun hT ↦ hn2 (htrans h1 hac ht1 hT)⟩
      · exact absurd ht1 hn2
      · refine Or.inr ⟨hca, ?_⟩
        rcases hcotrans h2 hca ht1 with h | h
        · exact absurd h hn2
        · exact h
    · exact Or.inr ⟨lt_trans h2 h1, htrans h2 h1 ht2 ht1⟩
  let rankFin (i : Fin n) : Fin n :=
    ⟨(Finset.univ.filter fun j ↦ r j i).card, by
      have hsub : (Finset.univ.filter fun j ↦ r j i) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq ↦ ?_⟩
        have : i ∈ Finset.univ.filter fun j ↦ r j i := heq.symm ▸ Finset.mem_univ i
        exact hirr i (Finset.mem_filter.mp this).2
      simpa using Finset.card_lt_card hsub⟩
  have hmono : ∀ {i j}, r i j → rankFin i < rankFin j := by
    intro i j hij
    change (Finset.univ.filter fun x ↦ r x i).card < (Finset.univ.filter fun x ↦ r x j).card
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact htr hx hij
    · intro heq
      have hi : i ∈ Finset.univ.filter fun x ↦ r x j := by simp [hij]
      rw [← heq] at hi
      exact hirr i (Finset.mem_filter.mp hi).2
  have hinj : Function.Injective rankFin := by
    intro i j h
    by_contra hne
    rcases htri i j hne with h1 | h2
    · exact ne_of_lt (hmono h1) h
    · exact ne_of_gt (hmono h2) h
  let q : Equiv.Perm (Fin n) := Equiv.ofBijective rankFin ((Finite.injective_iff_bijective).mp hinj)
  refine ⟨q, ?_⟩
  ext p
  simp only [permInvSet, Set.mem_ofPred_eq, q, Equiv.ofBijective_apply]
  constructor
  · intro hlt
    by_contra hnT
    have h1 : r p.fst p.snd := Or.inl ⟨p.lt, hnT⟩
    exact lt_asymm hlt (hmono h1)
  · intro hT
    exact hmono (Or.inr ⟨p.lt, hT⟩)

/-- Key Case-1 equivalence: when `k` is a left descent of `u`, writing `u = s_k * u'`, we have
`permInvSet u⁻¹ ⊆ zeroSetStep k Z ↔ permInvSet u'⁻¹ ⊆ Z` for EVERY set `Z`. -/
private theorem permInvSet_subset_zeroSetStep_of_isLeftDescent {n : ℕ} (k : Fin (n - 1))
    {u : Equiv.Perm (Fin n)} (hdesc : (TauCeti.permCoxeterSystem n).IsLeftDescent u k)
    (Z : Set (LawrenceKrammerIndex n)) :
    permInvSet u⁻¹ ⊆ zeroSetStep k Z ↔
      permInvSet (transposition k * u)⁻¹ ⊆ Z := by
  let q := u⁻¹
  let q' := (transposition k * u)⁻¹
  have hq_desc : q (strandSucc k) < q (strand k) :=
    (TauCeti.isLeftDescent_permCoxeterSystem_iff).mp hdesc
  have hq'_def : ∀ x : Fin n, q' x = q (transposition k x) := by
    intro x
    change (u⁻¹ * (transposition k)⁻¹) x = _
    rw [Equiv.Perm.mul_apply, transposition_eq_swap, Equiv.swap_inv]
  have hq'_k : q' (strand k) = q (strandSucc k) := by
    rw [hq'_def, transposition_apply_strand]
  have hq'_s : q' (strandSucc k) = q (strand k) := by
    rw [hq'_def, transposition_apply_strandSucc]
  have hq'_other : ∀ {x : Fin n}, x ≠ strand k → x ≠ strandSucc k → q' x = q x := by
    intro x h1 h2
    rw [hq'_def, transposition_eq_swap]
    congr 1
    exact Equiv.swap_apply_of_ne_of_ne h1 h2
  have hks := strand_lt_strandSucc k
  constructor
  · intro hsub p hp
    change q' p.snd < q' p.fst at hp
    rcases index_cases_single k p with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
        ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
    · exfalso
      simp only [adjPair_fst, adjPair_snd, hq'_k, hq'_s] at hp
      exact lt_asymm hq_desc hp
    · -- p = (i, k): q' k < q' i  =>  q (k+1) < q i  =>  (i, k+1) ∈ Inv q ⊆ step_k Z => (i, k) ∈ Z
      simp only [hq'_k, hq'_other (ne_of_lt hi) (ne_of_lt (lt_trans hi hks))] at hp
      have hmem : (⟨i, strandSucc k, lt_trans hi hks⟩ : LawrenceKrammerIndex n) ∈
          zeroSetStep k Z := hsub hp
      exact (mem_zeroSetStep_lt_succ k Z hi).mp hmem
    · -- p = (i, k+1): q' (k+1) < q' i => q k < q i => (i, k) ∈ Inv q ⊆ step_k Z => (i, k+1) ∈ Z
      simp only [hq'_s, hq'_other (ne_of_lt hi) (ne_of_lt (lt_trans hi hks))] at hp
      have hmem : (⟨i, strand k, hi⟩ : LawrenceKrammerIndex n) ∈ zeroSetStep k Z := hsub hp
      exact ((mem_zeroSetStep_lt_eq k Z hi).mp hmem).2
    · -- p = (k, j): q' j < q' k => q j < q (k+1) => (k+1, j) ∈ Inv q ⊆ step_k Z => (k, j) ∈ Z
      simp only [hq'_k, hq'_other (ne_of_gt (lt_trans hks hj)) (ne_of_gt hj)] at hp
      have hmem : (⟨strandSucc k, j, hj⟩ : LawrenceKrammerIndex n) ∈ zeroSetStep k Z := hsub hp
      exact ((mem_zeroSetStep_succ_gt k Z hj).mp hmem).1
    · -- p = (k+1, j): q' j < q' (k+1) => q j < q k => (k, j) ∈ Inv q ⊆ step_k Z => (k+1, j) ∈ Z
      simp only [hq'_s, hq'_other (ne_of_gt (lt_trans hks hj)) (ne_of_gt hj)] at hp
      have hmem : (⟨strand k, j, lt_trans hks hj⟩ : LawrenceKrammerIndex n) ∈ zeroSetStep k Z :=
        hsub hp
      exact (mem_zeroSetStep_eq_gt k Z hj).mp hmem
    · have h1 := ne_of_lt hi
      have h2 := ne_of_lt (lt_trans hi hks)
      have h3 := ne_of_gt (lt_trans hks hj)
      have h4 := ne_of_gt hj
      rw [hq'_other h1 h2, hq'_other h3 h4] at hp
      exact (mem_zeroSetStep_other k Z p h1 h2 h3 h4).mp (hsub hp)
    · rcases hdisj with hlt | hgt
      · have h1 := ne_of_lt (lt_trans p.lt hlt)
        have h2 := ne_of_lt (lt_trans (lt_trans p.lt hlt) hks)
        have h3 := ne_of_lt hlt
        have h4 := ne_of_lt (lt_trans hlt hks)
        rw [hq'_other h1 h2, hq'_other h3 h4] at hp
        exact (mem_zeroSetStep_other k Z p h1 h2 h3 h4).mp (hsub hp)
      · have h1 := ne_of_gt (lt_trans hks hgt)
        have h2 := ne_of_gt hgt
        have h3 := ne_of_gt (lt_trans (lt_trans hks hgt) p.lt)
        have h4 := ne_of_gt (lt_trans hgt p.lt)
        rw [hq'_other h1 h2, hq'_other h3 h4] at hp
        exact (mem_zeroSetStep_other k Z p h1 h2 h3 h4).mp (hsub hp)
  · intro hsub p hp
    change q p.snd < q p.fst at hp
    rcases index_cases_single k p with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
        ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
    · exact mem_zeroSetStep_adj k Z
    · rw [mem_zeroSetStep_lt_eq k Z hi]
      have h1 := ne_of_lt hi
      have h2 := ne_of_lt (lt_trans hi hks)
      refine ⟨hsub ?_, hsub ?_⟩
      · change q' (strand k) < q' i
        rw [hq'_k, hq'_other h1 h2]; exact lt_trans hq_desc hp
      · change q' (strandSucc k) < q' i
        rw [hq'_s, hq'_other h1 h2]; exact hp
    · rw [mem_zeroSetStep_lt_succ k Z hi]
      have h1 := ne_of_lt hi
      have h2 := ne_of_lt (lt_trans hi hks)
      refine hsub ?_
      change q' (strand k) < q' i
      rw [hq'_k, hq'_other h1 h2]; exact hp
    · rw [mem_zeroSetStep_eq_gt k Z hj]
      have h3 := ne_of_gt (lt_trans hks hj)
      have h4 := ne_of_gt hj
      refine hsub ?_
      change q' j < q' (strandSucc k)
      rw [hq'_s, hq'_other h3 h4]; exact hp
    · rw [mem_zeroSetStep_succ_gt k Z hj]
      have h3 := ne_of_gt (lt_trans hks hj)
      have h4 := ne_of_gt hj
      refine ⟨hsub ?_, hsub ?_⟩
      · change q' j < q' (strand k)
        rw [hq'_k, hq'_other h3 h4]; exact hp
      · change q' j < q' (strandSucc k)
        rw [hq'_s, hq'_other h3 h4]; exact lt_trans hp hq_desc
    · have h1 := ne_of_lt hi
      have h2 := ne_of_lt (lt_trans hi hks)
      have h3 := ne_of_gt (lt_trans hks hj)
      have h4 := ne_of_gt hj
      rw [mem_zeroSetStep_other k Z p h1 h2 h3 h4]
      refine hsub ?_
      change q' p.snd < q' p.fst
      rw [hq'_other h1 h2, hq'_other h3 h4]; exact hp
    · rcases hdisj with hlt | hgt
      · have h1 := ne_of_lt (lt_trans p.lt hlt)
        have h2 := ne_of_lt (lt_trans (lt_trans p.lt hlt) hks)
        have h3 := ne_of_lt hlt
        have h4 := ne_of_lt (lt_trans hlt hks)
        rw [mem_zeroSetStep_other k Z p h1 h2 h3 h4]
        refine hsub ?_
        change q' p.snd < q' p.fst
        rw [hq'_other h1 h2, hq'_other h3 h4]; exact hp
      · have h1 := ne_of_gt (lt_trans hks hgt)
        have h2 := ne_of_gt hgt
        have h3 := ne_of_gt (lt_trans (lt_trans hks hgt) p.lt)
        have h4 := ne_of_gt (lt_trans hgt p.lt)
        rw [mem_zeroSetStep_other k Z p h1 h2 h3 h4]
        refine hsub ?_
        change q' p.snd < q' p.fst
        rw [hq'_other h1 h2, hq'_other h3 h4]; exact hp

/-- Key Case-2 transitive-closure join: for `u : Equiv.Perm (Fin n)` with `k` not a left descent
of `u`, there exists `w : Equiv.Perm (Fin n)` such that `k` is a left descent of `w`,
`permInvSet u⁻¹ ⊆ permInvSet w⁻¹`, and `permInvSet w⁻¹` is contained in EVERY transitive index set
`Z'` containing `permInvSet u⁻¹` and `adjPair k`. -/
private theorem exists_join_of_not_isLeftDescent {n : ℕ} (k : Fin (n - 1))
    {u : Equiv.Perm (Fin n)} (hndesc : ¬ (TauCeti.permCoxeterSystem n).IsLeftDescent u k) :
    ∃ w : Equiv.Perm (Fin n),
      (TauCeti.permCoxeterSystem n).IsLeftDescent w k ∧
      permInvSet u⁻¹ ⊆ permInvSet w⁻¹ ∧
      ∀ Z' : Set (LawrenceKrammerIndex n),
        IsTransitiveIndexSet Z' → permInvSet u⁻¹ ⊆ Z' → adjPair k ∈ Z' →
        permInvSet w⁻¹ ⊆ Z' := by
  let q := u⁻¹
  have hks := strand_lt_strandSucc k
  have hq_asc : q (strand k) < q (strandSucc k) := by
    have hge : q (strand k) ≤ q (strandSucc k) :=
      not_lt.mp (fun h ↦ hndesc ((TauCeti.isLeftDescent_permCoxeterSystem_iff).mpr h))
    exact lt_of_le_of_ne hge (fun h ↦ ne_of_lt hks (q.injective h))
  -- Explicit transitive closure T of permInvSet q ∪ {adjPair k}
  let T : Set (LawrenceKrammerIndex n) :=
    {p | p ∈ permInvSet q ∨ p = adjPair k ∨
      (∃ (hi : p.fst < strand k), p.snd = strandSucc k ∧
        (⟨p.fst, strand k, hi⟩ : LawrenceKrammerIndex n) ∈ permInvSet q) ∨
      (∃ (hj : strandSucc k < p.snd), p.fst = strand k ∧
        (⟨strandSucc k, p.snd, hj⟩ : LawrenceKrammerIndex n) ∈ permInvSet q) ∨
      (∃ (hi : p.fst < strand k) (hj : strandSucc k < p.snd),
        (⟨p.fst, strand k, hi⟩ : LawrenceKrammerIndex n) ∈ permInvSet q ∧
        (⟨strandSucc k, p.snd, hj⟩ : LawrenceKrammerIndex n) ∈ permInvSet q)}
  have hT_mem_Z' : ∀ Z' : Set (LawrenceKrammerIndex n),
      IsTransitiveIndexSet Z' → permInvSet q ⊆ Z' → adjPair k ∈ Z' → T ⊆ Z' := by
    intro Z' hZ' hsub hadj p hp
    rw [isTransitiveIndexSet_iff] at hZ'
    have hadj' : (⟨strand k, strandSucc k, hks⟩ : LawrenceKrammerIndex n) ∈ Z' := by
      have heq : (⟨strand k, strandSucc k, hks⟩ : LawrenceKrammerIndex n) = adjPair k :=
        LawrenceKrammerIndex.ext (adjPair_fst k).symm (adjPair_snd k).symm
      rwa [heq]
    rcases hp with hq | rfl | ⟨hi, hs, h1⟩ | ⟨hj, hf, h1⟩ | ⟨hi, hj, h1, h2⟩
    · exact hsub hq
    · exact hadj
    · have hp_eq : p = ⟨p.fst, strandSucc k, lt_trans hi hks⟩ := LawrenceKrammerIndex.ext rfl hs
      rw [hp_eq]
      exact hZ' hi hks (hsub h1) hadj'
    · have hp_eq : p = ⟨strand k, p.snd, lt_trans hks hj⟩ := LawrenceKrammerIndex.ext hf rfl
      rw [hp_eq]
      exact hZ' hks hj hadj' (hsub h1)
    · have hmid : (⟨p.fst, strandSucc k, lt_trans hi hks⟩ : LawrenceKrammerIndex n) ∈ Z' :=
        hZ' hi hks (hsub h1) hadj'
      exact hZ' (lt_trans hi hks) hj hmid (hsub h2)
  have hT_trans : IsTransitiveIndexSet T := by
    rw [isTransitiveIndexSet_iff]
    intro a b c hab hbc h1 h2
    have hchar : ∀ {x y : Fin n} (hxy : x < y),
        (⟨x, y, hxy⟩ : LawrenceKrammerIndex n) ∈ T ↔
          q y < q x ∨ (x ≤ strand k ∧ strandSucc k ≤ y ∧
            q (strand k) ≤ q x ∧ q y ≤ q (strandSucc k)) := by
      intro x y hxy
      constructor
      · rintro (h | h | ⟨hi, hs, h⟩ | ⟨hj, hf, h⟩ | ⟨hi, hj, h1, h2⟩)
        · exact Or.inl h
        · right
          have hx : x = strand k :=
            (congrArg LawrenceKrammerIndex.fst h).trans (adjPair_fst k)
          have hy : y = strandSucc k :=
            (congrArg LawrenceKrammerIndex.snd h).trans (adjPair_snd k)
          subst hx; subst hy
          exact ⟨le_rfl, le_rfl, le_rfl, le_rfl⟩
        · right; dsimp only at hs hi; subst hs
          exact ⟨le_of_lt hi, le_rfl, le_of_lt h, le_rfl⟩
        · right; dsimp only at hf hj; subst hf
          exact ⟨le_rfl, le_of_lt hj, le_rfl, le_of_lt h⟩
        · right
          exact ⟨le_of_lt hi, le_of_lt hj, le_of_lt h1, le_of_lt h2⟩
      · rintro (h | ⟨hx, hy, hqx, hqy⟩)
        · exact Or.inl h
        · rcases eq_or_lt_of_le hx with rfl | hxl <;> rcases eq_or_lt_of_le hy with rfl | hyl
          · exact Or.inr (Or.inl (LawrenceKrammerIndex.ext
              (adjPair_fst k).symm (adjPair_snd k).symm))
          · have hqy' : q y < q (strandSucc k) :=
              lt_of_le_of_ne hqy (fun h ↦ ne_of_gt hyl (q.injective h))
            exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hyl, rfl, hqy'⟩)))
          · have hqx' : q (strand k) < q x :=
              lt_of_le_of_ne hqx (fun h ↦ ne_of_lt hxl (q.injective h.symm))
            exact Or.inr (Or.inr (Or.inl ⟨hxl, rfl, hqx'⟩))
          · have hqx' : q (strand k) < q x :=
              lt_of_le_of_ne hqx (fun h ↦ ne_of_lt hxl (q.injective h.symm))
            have hqy' : q y < q (strandSucc k) :=
              lt_of_le_of_ne hqy (fun h ↦ ne_of_gt hyl (q.injective h))
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hxl, hyl, hqx', hqy'⟩)))
    rw [hchar hab] at h1; rw [hchar hbc] at h2; rw [hchar (lt_trans hab hbc)]
    rcases h1 with h1 | ⟨ha, hb1, hqa, hqb1⟩ <;> rcases h2 with h2 | ⟨hb2, hc, hqb2, hqc⟩
    · exact Or.inl (lt_trans h2 h1)
    · exact Or.inr ⟨le_trans (le_of_lt hab) hb2, hc, le_trans hqb2 (le_of_lt h1), hqc⟩
    · exact Or.inr ⟨ha, le_trans hb1 (le_of_lt hbc), hqa, le_trans (le_of_lt h2) hqb1⟩
    · exact absurd (le_trans hb1 hb2) (not_le.mpr hks)
  have hT_cotrans : ∀ {a b c : Fin n} (hab : a < b) (hbc : b < c),
      (⟨a, c, lt_trans hab hbc⟩ : LawrenceKrammerIndex n) ∈ T →
      (⟨a, b, hab⟩ : LawrenceKrammerIndex n) ∈ T ∨ (⟨b, c, hbc⟩ : LawrenceKrammerIndex n) ∈ T := by
    intro a b c hab hbc h
    rcases h with hq | h | ⟨ha, hc, h1⟩ | ⟨hc, ha, h1⟩ | ⟨ha, hc, h1, h2⟩
    · by_cases hqb : q b < q a
      · exact Or.inl (Or.inl hqb)
      · exact Or.inr (Or.inl (lt_of_lt_of_le hq (not_lt.mp hqb)))
    · exfalso
      have ha : a.val = k.val :=
        ((congrArg (fun p : LawrenceKrammerIndex n ↦ p.fst.val) h).trans
          (congrArg Fin.val (adjPair_fst k))).trans (val_strand k)
      have hc : c.val = k.val + 1 :=
        ((congrArg (fun p : LawrenceKrammerIndex n ↦ p.snd.val) h).trans
          (congrArg Fin.val (adjPair_snd k))).trans (val_strandSucc k)
      have h1 : a.val < b.val := hab
      have h2 : b.val < c.val := hbc
      omega
    · dsimp only at ha hc; subst hc
      by_cases hbk : b = strand k
      · subst hbk; exact Or.inl (Or.inl h1)
      · have hbk' : b < strand k := by
          rw [Fin.lt_def, val_strand]
          have hbc' : b.val < k.val + 1 := by rwa [Fin.lt_def, val_strandSucc] at hbc
          have hne : b.val ≠ k.val := fun h ↦ hbk (Fin.ext (h.trans (val_strand k).symm))
          omega
        by_cases hqb : q b < q a
        · exact Or.inl (Or.inl hqb)
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbk', rfl, lt_of_lt_of_le h1 (not_lt.mp hqb)⟩)))
    · dsimp only at ha hc; subst ha
      by_cases hbs : b = strandSucc k
      · subst hbs; exact Or.inr (Or.inl h1)
      · have hbs' : strandSucc k < b :=
          strandSucc_lt_of_ne k (ne_of_gt hab) hbs (not_lt_of_gt hab)
        by_cases hqb : q c < q b
        · exact Or.inr (Or.inl hqb)
        · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbs', rfl,
            lt_of_le_of_lt (not_lt.mp hqb) h1⟩))))
    · dsimp only at ha hc
      by_cases hbk : b < strand k
      · by_cases hqb : q b < q a
        · exact Or.inl (Or.inl hqb)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbk, hc,
            lt_of_lt_of_le h1 (not_lt.mp hqb), h2⟩))))
      · by_cases hbeq : b = strand k
        · subst hbeq; exact Or.inl (Or.inl h1)
        · by_cases hbseq : b = strandSucc k
          · subst hbseq; exact Or.inr (Or.inl h2)
          · have hbs : strandSucc k < b := strandSucc_lt_of_ne k hbeq hbseq hbk
            by_cases hqb : q c < q b
            · exact Or.inr (Or.inl hqb)
            · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨ha, hbs, h1,
                lt_of_le_of_lt (not_lt.mp hqb) h2⟩))))
  obtain ⟨r, hr⟩ := exists_perm_permInvSet_eq T hT_trans hT_cotrans
  refine ⟨r⁻¹, ?_, ?_, ?_⟩
  · rw [TauCeti.isLeftDescent_permCoxeterSystem_iff, inv_inv]
    have hmem : adjPair k ∈ permInvSet r := hr.symm ▸ Or.inr (Or.inl rfl)
    simpa only [permInvSet, Set.mem_ofPred_eq, adjPair_fst, adjPair_snd] using hmem
  · rw [inv_inv, hr]
    intro p hp; exact Or.inl hp
  · intro Z' hZ' hsub hadj
    rw [inv_inv, hr]
    exact hT_mem_Z' Z' hZ' hsub hadj

private theorem coxeterMatrixA_apply {m : ℕ} (i j : Fin m) :
    (CoxeterMatrix.A m) i j =
      if i = j then 1 else if j.val + 1 = i.val ∨ i.val + 1 = j.val then 3 else 2 := by
  simp [CoxeterMatrix.A]

/-- The $t = 0$ monoid representation `ArtinMonoid (CoxeterMatrix.A (n - 1)) →* End_ℚ(V_n)`. -/
noncomputable def lawrenceKrammerZeroMonoidRep (n : ℕ) :
    TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1)) →*
      Module.End ℚ (LawrenceKrammerIndex n → ℚ) :=
  TauCeti.ArtinMonoid.lift (CoxeterMatrix.A (n - 1)) (lawrenceKrammerGen (0 : ℚ)) fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · have hM : (CoxeterMatrix.A (n - 1)) i j = 3 := by
          rw [coxeterMatrixA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd (Or.symm hadj) h)
        have hM' : (CoxeterMatrix.A (n - 1)) j i = 3 := by
          rw [(CoxeterMatrix.A (n - 1)).symmetric j i, hM]
        rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hM, hM']
        simp only [CoxeterSystem.alternatingWord, List.concat_eq_append,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, Module.End.mul_eq_comp]
        exact (lawrenceKrammerGen_braid (0 : ℚ) hadj).symm
      · have hdist : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := by
          have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          omega
        have hM : (CoxeterMatrix.A (n - 1)) i j = 2 := by
          rw [coxeterMatrixA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd (Or.symm h) hadj)
        have hM' : (CoxeterMatrix.A (n - 1)) j i = 2 := by
          rw [(CoxeterMatrix.A (n - 1)).symmetric j i, hM]
        rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hM, hM']
        simp only [CoxeterSystem.alternatingWord, List.concat_eq_append,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, Module.End.mul_eq_comp]
        exact lawrenceKrammerGen_comm (0 : ℚ) hdist

private theorem lawrenceKrammerZeroMonoidRep_gen (n : ℕ) (k : Fin (n - 1)) :
    lawrenceKrammerZeroMonoidRep n (TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) k) =
      lawrenceKrammerGen (0 : ℚ) k :=
  TauCeti.ArtinMonoid.lift_gen _ _ _ k

/-- The constant-one vector $v_0 \in \mathbb{Q}^{I_n}$. -/
def allOnesVec (n : ℕ) : LawrenceKrammerIndex n → ℚ := fun _ ↦ 1

/-- The $t = 0$ zero set $Z(x) \subseteq I_n$ of a positive braid $x \in B_n^+$. -/
def positiveBraidZeroSet {n : ℕ} (x : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    Set (LawrenceKrammerIndex n) :=
  {p | lawrenceKrammerZeroMonoidRep n x (allOnesVec n) p = 0}

private theorem lkZeroRep_allOnes_nonneg {n : ℕ}
    (x : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    ∀ p, 0 ≤ lawrenceKrammerZeroMonoidRep n x (allOnesVec n) p := by
  obtain ⟨l, rfl⟩ := TauCeti.ArtinMonoid.ofWord_surjective (CoxeterMatrix.A (n - 1)) x
  induction l with
  | nil =>
    intro p
    simp [TauCeti.ArtinMonoid.ofWord_nil, allOnesVec]
  | cons k rest ih =>
    rw [TauCeti.ArtinMonoid.ofWord_cons, map_mul, lawrenceKrammerZeroMonoidRep_gen]
    exact fun p ↦ lawrenceKrammerZero_nonneg k ih p

private theorem positiveBraidZeroSet_one (n : ℕ) :
    positiveBraidZeroSet (1 : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) = ∅ := by
  ext p
  simp [positiveBraidZeroSet, allOnesVec]

private theorem positiveBraidZeroSet_gen_mul {n : ℕ} (k : Fin (n - 1))
    (y : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    positiveBraidZeroSet (TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) k * y) =
      zeroSetStep k (positiveBraidZeroSet y) := by
  ext p
  simp only [positiveBraidZeroSet, Set.mem_ofPred_eq, map_mul, lawrenceKrammerZeroMonoidRep_gen]
  exact lawrenceKrammerZero_eq_zero_iff k (lkZeroRep_allOnes_nonneg y) p

private theorem positiveBraidZeroSet_transitive {n : ℕ}
    (x : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    IsTransitiveIndexSet (positiveBraidZeroSet x) := by
  obtain ⟨l, rfl⟩ := TauCeti.ArtinMonoid.ofWord_surjective (CoxeterMatrix.A (n - 1)) x
  induction l with
  | nil =>
    rw [TauCeti.ArtinMonoid.ofWord_nil, positiveBraidZeroSet_one, isTransitiveIndexSet_iff]
    intro _ _ _ _ _ h; exact False.elim h
  | cons k rest ih =>
    rw [TauCeti.ArtinMonoid.ofWord_cons, positiveBraidZeroSet_gen_mul]
    exact zeroSetStep_transitive k ih

/-- **Exact Simple Left-Divisibility Theorem**: for every positive braid $x \in B_n^+$ and every
permutation $u \in \mathfrak{S}_n$, the Matsumoto simple lift `simpleLift (permCoxeterSystem n) u`
left-divides $x$ in $B_n^+$ if and only if $\mathrm{Inv}(u^{-1}) \subseteq Z(x)$. -/
theorem simpleLift_leftDvd_iff_invSet_subset_zeroSet {n : ℕ}
    (x : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) (u : Equiv.Perm (Fin n)) :
    Monoid.LeftDvd (TauCeti.ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) u) x ↔
      permInvSet u⁻¹ ⊆ positiveBraidZeroSet x := by
  let cs := TauCeti.permCoxeterSystem n
  let M := CoxeterMatrix.A (n - 1)
  obtain ⟨l, rfl⟩ := TauCeti.ArtinMonoid.ofWord_surjective M x
  induction l generalizing u with
  | nil =>
    rw [TauCeti.ArtinMonoid.ofWord_nil, positiveBraidZeroSet_one, Set.subset_empty_iff,
      permInvSet_eq_empty_iff, inv_eq_one]
    constructor
    · rintro ⟨z, hz⟩
      have hlen : TauCeti.ArtinMonoid.wordLen M (TauCeti.ArtinMonoid.simpleLift cs u) +
          TauCeti.ArtinMonoid.wordLen M z = 0 := by
        rw [← TauCeti.ArtinMonoid.wordLen_mul, ← hz, TauCeti.ArtinMonoid.wordLen_one]
      have hw : TauCeti.ArtinMonoid.wordLen M (TauCeti.ArtinMonoid.simpleLift cs u) =
          cs.length u := TauCeti.ArtinMonoid.wordLen_simpleLift cs u
      have h0 : cs.length u = 0 := by omega
      exact cs.length_eq_zero_iff.mp h0
    · rintro rfl; rw [TauCeti.ArtinMonoid.simpleLift_one]; exact ⟨1, by simp⟩
  | cons k rest ih =>
    let y := TauCeti.ArtinMonoid.ofWord M rest
    rw [TauCeti.ArtinMonoid.ofWord_cons, positiveBraidZeroSet_gen_mul]
    have hcase1 : ∀ v : Equiv.Perm (Fin n), cs.IsLeftDescent v k →
        (Monoid.LeftDvd (TauCeti.ArtinMonoid.simpleLift cs v) (TauCeti.ArtinMonoid.gen M k * y) ↔
          permInvSet v⁻¹ ⊆ zeroSetStep k (positiveBraidZeroSet y)) := by
      intro v hv
      let v' := transposition k * v
      have hlen : cs.length v = cs.length (cs.simple k) + cs.length v' := by
        have h1 : cs.length (cs.simple k * v) + 1 = cs.length v := cs.isLeftDescent_iff.mp hv
        have h2 : cs.length (cs.simple k) = 1 := cs.length_simple k
        have h3 : cs.simple k * v = v' := by
          dsimp only [v', cs]; rw [TauCeti.permCoxeterSystem_simple]
        rw [h3] at h1
        omega
      have hlift : TauCeti.ArtinMonoid.simpleLift cs v =
          TauCeti.ArtinMonoid.gen M k * TauCeti.ArtinMonoid.simpleLift cs v' := by
        have hmul : cs.simple k * v' = v := by
          dsimp only [v', cs]
          rw [TauCeti.permCoxeterSystem_simple, ← mul_assoc, transposition_mul_self, one_mul]
        have h := TauCeti.ArtinMonoid.simpleLift_mul_of_length_add (cs := cs)
          (u := cs.simple k) (v := v') (by rwa [hmul])
        rw [hmul, TauCeti.ArtinMonoid.simpleLift_simple] at h
        exact h
      rw [hlift, permInvSet_subset_zeroSetStep_of_isLeftDescent k hv]
      constructor
      · rintro ⟨z, hz⟩
        rw [mul_assoc] at hz
        exact (ih v').mp ⟨z, mul_left_cancel hz⟩
      · intro hsub
        obtain ⟨z, hz⟩ := (ih v').mpr hsub
        exact ⟨z, by rw [mul_assoc, ← hz]⟩
    by_cases hdesc : cs.IsLeftDescent u k
    · exact hcase1 u hdesc
    · constructor
      · intro hdvd
        let m := TauCeti.ArtinMonoid.maxSimpleLeftDiv cs (TauCeti.ArtinMonoid.gen M k * y)
        have hm_spec := TauCeti.ArtinMonoid.isMaxSimpleLeftDiv_maxSimpleLeftDiv cs
          (TauCeti.ArtinMonoid.gen M k * y)
        let w := TauCeti.ArtinMonoid.toCoxeterGroup cs m
        have hm_eq : TauCeti.ArtinMonoid.simpleLift cs w = m :=
          TauCeti.ArtinMonoid.simpleLift_toCoxeterGroup_of_mem hm_spec.1
        have hk_dvd_m : Monoid.LeftDvd (TauCeti.ArtinMonoid.gen M k) m :=
          hm_spec.2.2 (TauCeti.ArtinMonoid.gen M k)
            (TauCeti.ArtinMonoid.gen_mem_simpleElements cs k) ⟨y, rfl⟩
        have hw_desc : cs.IsLeftDescent w k := by
          rw [← TauCeti.ArtinMonoid.gen_leftDvd_simpleLift_iff cs w k, hm_eq]
          exact hk_dvd_m
        have hu_dvd_m : Monoid.LeftDvd (TauCeti.ArtinMonoid.simpleLift cs u)
            (TauCeti.ArtinMonoid.simpleLift cs w) := by
          rw [hm_eq]
          exact hm_spec.2.2 _ (TauCeti.ArtinMonoid.simpleLift_mem_simpleElements cs u) hdvd
        have hu_sub_w : permInvSet u⁻¹ ⊆ permInvSet w⁻¹ :=
          permInvSet_subset_of_length_add
            ((TauCeti.ArtinMonoid.simpleLift_leftDvd_simpleLift_iff cs u w).mp hu_dvd_m)
        have hw_sub : permInvSet w⁻¹ ⊆ zeroSetStep k (positiveBraidZeroSet y) :=
          (hcase1 w hw_desc).mp (hm_eq ▸ hm_spec.2.1)
        exact Set.Subset.trans hu_sub_w hw_sub
      · intro hsub
        obtain ⟨w, hw_desc, hu_sub_w, hmin⟩ := exists_join_of_not_isLeftDescent k hdesc
        have htrans : IsTransitiveIndexSet (zeroSetStep k (positiveBraidZeroSet y)) :=
          zeroSetStep_transitive k (positiveBraidZeroSet_transitive y)
        have hw_sub : permInvSet w⁻¹ ⊆ zeroSetStep k (positiveBraidZeroSet y) :=
          hmin _ htrans hsub (mem_zeroSetStep_adj k _)
        have hw_dvd : Monoid.LeftDvd (TauCeti.ArtinMonoid.simpleLift cs w)
            (TauCeti.ArtinMonoid.gen M k * y) := (hcase1 w hw_desc).mpr hw_sub
        have hu_dvd_w : Monoid.LeftDvd (TauCeti.ArtinMonoid.simpleLift cs u)
            (TauCeti.ArtinMonoid.simpleLift cs w) :=
          (TauCeti.ArtinMonoid.simpleLift_leftDvd_simpleLift_iff cs u w).mpr
            (length_add_of_permInvSet_subset hu_sub_w)
        obtain ⟨z₁, hz₁⟩ := hu_dvd_w
        obtain ⟨z₂, hz₂⟩ := hw_dvd
        exact ⟨z₁ * z₂, by rw [← mul_assoc, ← hz₁, hz₂]⟩

/-- Specialization to adjacent generators: `gen k` left-divides `x` in `B_n^+` if and only if
`adjPair k ∈ positiveBraidZeroSet x`. -/
private theorem gen_leftDvd_iff_adjPair_mem_zeroSet {n : ℕ}
    (x : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) (k : Fin (n - 1)) :
    Monoid.LeftDvd (TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) k) x ↔
      adjPair k ∈ positiveBraidZeroSet x := by
  let cs := TauCeti.permCoxeterSystem n
  have h1 : TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) k =
      TauCeti.ArtinMonoid.simpleLift cs (transposition k) := by
    rw [← TauCeti.ArtinMonoid.simpleLift_simple cs k, TauCeti.permCoxeterSystem_simple]
  rw [h1, simpleLift_leftDvd_iff_invSet_subset_zeroSet]
  have hinv : permInvSet (transposition k)⁻¹ = {adjPair k} := by
    ext p
    simp only [permInvSet, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    have hinv_eq : (transposition k)⁻¹ = transposition k := by
      rw [transposition_eq_swap, Equiv.swap_inv]
    rw [hinv_eq]
    have hswap : ∀ {x : Fin n}, x ≠ strand k → x ≠ strandSucc k → transposition k x = x := by
      intro x hx1 hx2
      rw [transposition_eq_swap]
      exact Equiv.swap_apply_of_ne_of_ne hx1 hx2
    constructor
    · intro hp
      by_contra hne
      rcases index_cases_single k p with rfl | ⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩ |
          ⟨j, hj, rfl⟩ | ⟨hi, hj⟩ | hdisj
      · exact hne rfl
      · have h1 := hswap (ne_of_lt hi) (ne_of_lt (lt_trans hi (strand_lt_strandSucc k)))
        have h2 := transposition_apply_strand k
        simp only [h1, h2] at hp
        exact not_lt.mpr (le_of_lt (lt_trans hi (strand_lt_strandSucc k))) hp
      · have h1 := hswap (ne_of_lt hi) (ne_of_lt (lt_trans hi (strand_lt_strandSucc k)))
        have h2 := transposition_apply_strandSucc k
        simp only [h1, h2] at hp
        exact not_lt.mpr (le_of_lt hi) hp
      · have h1 := transposition_apply_strand k
        have h2 := hswap (ne_of_gt (lt_trans (strand_lt_strandSucc k) hj)) (ne_of_gt hj)
        simp only [h1, h2] at hp
        exact not_lt.mpr (le_of_lt hj) hp
      · have h1 := transposition_apply_strandSucc k
        have h2 := hswap (ne_of_gt (lt_trans (strand_lt_strandSucc k) hj)) (ne_of_gt hj)
        simp only [h1, h2] at hp
        exact not_lt.mpr (le_of_lt (lt_trans (strand_lt_strandSucc k) hj)) hp
      · have h1 := hswap (ne_of_lt hi) (ne_of_lt (lt_trans hi (strand_lt_strandSucc k)))
        have h2 := hswap (ne_of_gt (lt_trans (strand_lt_strandSucc k) hj)) (ne_of_gt hj)
        rw [h1, h2] at hp; exact lt_asymm p.lt hp
      · rcases hdisj with hlt | hgt
        · have h1 := hswap (ne_of_lt (lt_trans p.lt hlt))
            (ne_of_lt (lt_trans (lt_trans p.lt hlt) (strand_lt_strandSucc k)))
          have h2 := hswap (ne_of_lt hlt) (ne_of_lt (lt_trans hlt (strand_lt_strandSucc k)))
          rw [h1, h2] at hp; exact lt_asymm p.lt hp
        · have h1 := hswap (ne_of_gt (lt_trans (strand_lt_strandSucc k) hgt)) (ne_of_gt hgt)
          have h2 := hswap (ne_of_gt (lt_trans (lt_trans (strand_lt_strandSucc k) hgt) p.lt))
            (ne_of_gt (lt_trans hgt p.lt))
          rw [h1, h2] at hp; exact lt_asymm p.lt hp
    · rintro rfl
      rw [adjPair_fst, adjPair_snd, transposition_apply_strand, transposition_apply_strandSucc]
      exact strand_lt_strandSucc k
  rw [hinv, Set.singleton_subset_iff]

end InversionAndDivisibility

/-! ### 5. Faithfulness of the Lawrence–Krammer Representation and Complex Linearity -/

section Faithfulness

/-- Polynomial-ring positive-braid representation `B_n^+ →* Matrix (LawrenceKrammerIndex n) _ ℚ[X]`.
-/
private noncomputable def lkPolyMonoidRep (n : ℕ) :
    TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1)) →*
      Matrix (LawrenceKrammerIndex n) (LawrenceKrammerIndex n) (Polynomial ℚ) :=
  TauCeti.ArtinMonoid.lift (CoxeterMatrix.A (n - 1))
    (fun k ↦ lawrenceKrammerMatrix (Polynomial.X : Polynomial ℚ) k) fun i j ↦ by
    by_cases hij : i = j
    · subst hij; rfl
    · by_cases hadj : i.val + 1 = j.val ∨ j.val + 1 = i.val
      · have hM : (CoxeterMatrix.A (n - 1)) i j = 3 := by
          rw [coxeterMatrixA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
          exact ite_eq_left_iff.mpr (fun h ↦ absurd (Or.symm hadj) h)
        have hM' : (CoxeterMatrix.A (n - 1)) j i = 3 := by
          rw [(CoxeterMatrix.A (n - 1)).symmetric j i, hM]
        rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hM, hM']
        simp only [CoxeterSystem.alternatingWord, List.concat_eq_append,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, lawrenceKrammerMatrix_def, ← LinearMap.toMatrix'_comp]
        rw [lawrenceKrammerGen_braid (Polynomial.X : Polynomial ℚ) hadj]
      · have hdist : i.val + 2 ≤ j.val ∨ j.val + 2 ≤ i.val := by
          have : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
          omega
        have hM : (CoxeterMatrix.A (n - 1)) i j = 2 := by
          rw [coxeterMatrixA_apply, ite_eq_right_iff.mpr (fun h ↦ absurd h hij)]
          exact ite_eq_right_iff.mpr (fun h ↦ absurd (Or.symm h) hadj)
        have hM' : (CoxeterMatrix.A (n - 1)) j i = 2 := by
          rw [(CoxeterMatrix.A (n - 1)).symmetric j i, hM]
        rw [CoxeterSystem.braidWord, CoxeterSystem.braidWord, hM, hM']
        simp only [CoxeterSystem.alternatingWord, List.concat_eq_append,
          List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, lawrenceKrammerMatrix_def, ← LinearMap.toMatrix'_comp]
        rw [lawrenceKrammerGen_comm (Polynomial.X : Polynomial ℚ) hdist]

/-- Evaluating `lkPolyMonoidRep n x` at `t : Rˣ` recovers the underlying matrix of
`lawrenceKrammerRep t n (toArtinGroup _ x)`. -/
private theorem map_aeval_lkPolyMonoidRep {R : Type*} [CommRing R] [Algebra ℚ R] (t : Rˣ) (n : ℕ)
    (x : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    (lkPolyMonoidRep n x).map (Polynomial.aeval (R := ℚ) (t : R)).toRingHom =
      (lawrenceKrammerRep t n (TauCeti.ArtinMonoid.toArtinGroup _ x)).val := by
  let f : Polynomial ℚ →+* R := (Polynomial.aeval (R := ℚ) (t : R)).toRingHom
  obtain ⟨l, rfl⟩ := TauCeti.ArtinMonoid.ofWord_surjective (CoxeterMatrix.A (n - 1)) x
  induction l with
  | nil =>
    rw [TauCeti.ArtinMonoid.ofWord_nil, map_one, map_one, map_one]
    apply Matrix.ext; intro p q
    simp [Matrix.one_apply]
  | cons k rest ih =>
    rw [TauCeti.ArtinMonoid.ofWord_cons, map_mul, map_mul, map_mul, Units.val_mul,
      Matrix.map_mul, ih]
    congr 1
    rw [lkPolyMonoidRep, TauCeti.ArtinMonoid.lift_gen]
    have hgen : TauCeti.ArtinMonoid.toArtinGroup (CoxeterMatrix.A (n - 1))
        (TauCeti.ArtinMonoid.gen (CoxeterMatrix.A (n - 1)) k) = sigma k := by
      rw [TauCeti.BraidGroup.sigma_eq_gen, TauCeti.ArtinMonoid.toArtinGroup_gen]
    rw [hgen, lawrenceKrammerRep_sigma, lawrenceKrammerGL_val]
    have hf : ∀ q : ℚ, f (algebraMap ℚ (Polynomial ℚ) q) = algebraMap ℚ R q := fun q ↦
      Polynomial.aeval_C (t : R) q
    rw [map_lawrenceKrammerMatrix f hf]
    have hX : f Polynomial.X = (t : R) := Polynomial.aeval_X (t : R)
    rw [hX]

/-- Evaluating `lkPolyMonoidRep n x` at `0 : ℚ` recovers the matrix of
`lawrenceKrammerZeroMonoidRep n x`. -/
private theorem map_evalZero_lkPolyMonoidRep (n : ℕ)
    (x : TauCeti.ArtinMonoid (CoxeterMatrix.A (n - 1))) :
    (lkPolyMonoidRep n x).map (Polynomial.evalRingHom (0 : ℚ)) =
      LinearMap.toMatrix' (lawrenceKrammerZeroMonoidRep n x) := by
  let f : Polynomial ℚ →+* ℚ := Polynomial.evalRingHom (0 : ℚ)
  obtain ⟨l, rfl⟩ := TauCeti.ArtinMonoid.ofWord_surjective (CoxeterMatrix.A (n - 1)) x
  induction l with
  | nil =>
    rw [TauCeti.ArtinMonoid.ofWord_nil, map_one, map_one, LinearMap.toMatrix'_one]
    apply Matrix.ext; intro p q
    by_cases hpq : p = q <;> simp [Matrix.map_apply, Matrix.one_apply, hpq]
  | cons k rest ih =>
    rw [TauCeti.ArtinMonoid.ofWord_cons, map_mul, map_mul, LinearMap.toMatrix'_mul,
      Matrix.map_mul, ih]
    congr 1
    rw [lkPolyMonoidRep, TauCeti.ArtinMonoid.lift_gen, lawrenceKrammerZeroMonoidRep_gen]
    have hf : ∀ q : ℚ, f (algebraMap ℚ (Polynomial ℚ) q) = algebraMap ℚ ℚ q := fun q ↦ by
      simp [f]
    rw [map_lawrenceKrammerMatrix f hf]
    have hX : f Polynomial.X = (0 : ℚ) := by simp [f]
    rw [hX, lawrenceKrammerMatrix_def]

/-- **Krammer's Faithfulness Theorem**: over any commutative $\mathbb{Q}$-algebra `R` and any unit
`t : Rˣ` transcendental over `ℚ`, the specialized Lawrence–Krammer representation
`lawrenceKrammerRep t n` is injective for every `n : ℕ`. -/
theorem lawrenceKrammerRep_injective {R : Type*} [CommRing R] [Algebra ℚ R]
    {t : Rˣ} (ht : Transcendental ℚ (t : R)) (n : ℕ) :
    Function.Injective (lawrenceKrammerRep t n) := by
  let M := CoxeterMatrix.A (n - 1)
  have haeval_inj : Function.Injective (Polynomial.aeval (R := ℚ) (t : R)) := by
    rw [injective_iff_map_eq_zero]
    exact fun p hp ↦ (transcendental_iff.mp ht) p hp
  have hpos_inj : ∀ (m : ℕ) (x y : TauCeti.ArtinMonoid M),
      TauCeti.ArtinMonoid.wordLen M x = m →
      lawrenceKrammerRep t n (TauCeti.ArtinMonoid.toArtinGroup M x) =
        lawrenceKrammerRep t n (TauCeti.ArtinMonoid.toArtinGroup M y) →
      x = y := by
    intro m
    induction m with
    | zero =>
      intro x y hx hrep
      have hx1 : x = 1 := TauCeti.ArtinMonoid.wordLen_eq_zero_iff.mp hx
      subst hx1
      have hpoly : lkPolyMonoidRep n 1 = lkPolyMonoidRep n y := by
        apply Matrix.ext; intro p q
        apply haeval_inj
        have h := congrArg (fun g : Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) R ↦
          g.val p q) hrep
        rw [← map_aeval_lkPolyMonoidRep, ← map_aeval_lkPolyMonoidRep] at h
        exact h
      have hzero : lawrenceKrammerZeroMonoidRep n 1 = lawrenceKrammerZeroMonoidRep n y := by
        apply LinearMap.toMatrix'.injective
        rw [← map_evalZero_lkPolyMonoidRep, ← map_evalZero_lkPolyMonoidRep, hpoly]
      have hZ : positiveBraidZeroSet y = ∅ := by
        rw [← positiveBraidZeroSet_one n]
        ext p; simp [positiveBraidZeroSet, hzero]
      by_contra hne
      obtain ⟨l, hl⟩ := TauCeti.ArtinMonoid.ofWord_surjective M y
      cases l with
      | nil => exact hne (by rw [← hl, TauCeti.ArtinMonoid.ofWord_nil])
      | cons k rest =>
        have hdvd : Monoid.LeftDvd (TauCeti.ArtinMonoid.gen M k) y :=
          ⟨TauCeti.ArtinMonoid.ofWord M rest, by rw [← hl, TauCeti.ArtinMonoid.ofWord_cons]⟩
        have hmem := (gen_leftDvd_iff_adjPair_mem_zeroSet y k).mp hdvd
        rw [hZ] at hmem
        exact hmem
    | succ m ih =>
      intro x y hx hrep
      have hpoly : lkPolyMonoidRep n x = lkPolyMonoidRep n y := by
        apply Matrix.ext; intro p q
        apply haeval_inj
        have h := congrArg (fun g : Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) R ↦
          g.val p q) hrep
        rw [← map_aeval_lkPolyMonoidRep, ← map_aeval_lkPolyMonoidRep] at h
        exact h
      have hzero : lawrenceKrammerZeroMonoidRep n x = lawrenceKrammerZeroMonoidRep n y := by
        apply LinearMap.toMatrix'.injective
        rw [← map_evalZero_lkPolyMonoidRep, ← map_evalZero_lkPolyMonoidRep, hpoly]
      have hZ : positiveBraidZeroSet x = positiveBraidZeroSet y := by
        ext p; simp [positiveBraidZeroSet, hzero]
      obtain ⟨l, hl⟩ := TauCeti.ArtinMonoid.ofWord_surjective M x
      cases l with
      | nil =>
        have : TauCeti.ArtinMonoid.wordLen M x = 0 := by
          rw [← hl, TauCeti.ArtinMonoid.ofWord_nil, TauCeti.ArtinMonoid.wordLen_one]
        omega
      | cons k rest =>
        let x' := TauCeti.ArtinMonoid.ofWord M rest
        have hx_eq : x = TauCeti.ArtinMonoid.gen M k * x' := by
          rw [← hl, TauCeti.ArtinMonoid.ofWord_cons]
        have hx'_len : TauCeti.ArtinMonoid.wordLen M x' = m := by
          have := hx
          rw [hx_eq, TauCeti.ArtinMonoid.wordLen_mul, TauCeti.ArtinMonoid.wordLen_gen] at this
          omega
        have hk_dvd_y : Monoid.LeftDvd (TauCeti.ArtinMonoid.gen M k) y := by
          rw [gen_leftDvd_iff_adjPair_mem_zeroSet, ← hZ, ← gen_leftDvd_iff_adjPair_mem_zeroSet]
          exact ⟨x', hx_eq⟩
        obtain ⟨y', hy_eq⟩ := hk_dvd_y
        have hrep' : lawrenceKrammerRep t n (TauCeti.ArtinMonoid.toArtinGroup M x') =
            lawrenceKrammerRep t n (TauCeti.ArtinMonoid.toArtinGroup M y') := by
          rw [hx_eq, hy_eq, map_mul, map_mul, map_mul, map_mul] at hrep
          exact mul_left_cancel hrep
        have hxy' : x' = y' := ih x' y' hx'_len hrep'
        rw [hx_eq, hxy', hy_eq]
  rw [injective_iff_map_eq_one]
  intro g hg
  obtain ⟨d, l, hnf⟩ := TauCeti.BraidGroup.exists_isGarsideNormalForm g
  let Δm : TauCeti.ArtinMonoid M :=
    TauCeti.ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n) Fin.revPerm
  have hΔ : TauCeti.ArtinMonoid.toArtinGroup M Δm = halfTwist n := by
    rw [← TauCeti.BraidGroup.positiveLift_revPerm, TauCeti.BraidGroup.positiveLift_def,
      TauCeti.ArtinGroup.simpleLift_def]
  let pm : TauCeti.ArtinMonoid M :=
    (l.map (TauCeti.ArtinMonoid.simpleLift (TauCeti.permCoxeterSystem n))).prod
  have hpm : TauCeti.ArtinMonoid.toArtinGroup M pm = (l.map positiveLift).prod := by
    dsimp only [pm]
    rw [map_list_prod, List.map_map]
    congr 1
    exact List.map_congr_left fun w _ ↦ by
      simp [TauCeti.BraidGroup.positiveLift_def, TauCeti.ArtinGroup.simpleLift_def]; rfl
  let k : ℕ := (-d).toNat
  have hk_add : (k : ℤ) + d ≥ 0 := by omega
  let m : ℕ := ((k : ℤ) + d).toNat
  have hm_eq : (m : ℤ) = (k : ℤ) + d := Int.toNat_of_nonneg hk_add
  have hmul_eq : halfTwist n ^ k * g = TauCeti.ArtinMonoid.toArtinGroup M (Δm ^ m * pm) := by
    have hgnf : g = halfTwist n ^ d * (l.map positiveLift).prod :=
      ((TauCeti.BraidGroup.isGarsideNormalForm_iff g d l).mp hnf).1
    rw [hgnf, ← mul_assoc, ← zpow_natCast, ← zpow_add, ← hm_eq, zpow_natCast, map_mul, map_pow,
      hΔ, hpm]
  have hrep_eq : lawrenceKrammerRep t n (TauCeti.ArtinMonoid.toArtinGroup M (Δm ^ k)) =
      lawrenceKrammerRep t n (TauCeti.ArtinMonoid.toArtinGroup M (Δm ^ m * pm)) := by
    rw [← hmul_eq, map_mul, hg, mul_one, map_pow, hΔ]
  have hmon_eq : Δm ^ k = Δm ^ m * pm := hpos_inj _ _ _ rfl hrep_eq
  have hgrp_eq : halfTwist n ^ k = halfTwist n ^ k * g := by
    rw [hmul_eq, ← hmon_eq, map_pow, hΔ]
  exact mul_left_cancel (hgrp_eq.symm.trans (mul_one _).symm)

/-- **Bigelow–Krammer Complex Linearity Theorem** (proved under standard Lean axioms): for every
`n : ℕ`, there exist a dimension `d : ℕ` (namely $\binom{n}{2}$) and an injective group
homomorphism `ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin d) ℂ`. -/
theorem exists_injective_generalLinearGroup_complex_of_lawrenceKrammer (n : ℕ) :
    ∃ d : ℕ, ∃ ρ : TauCeti.BraidGroup n →* Matrix.GeneralLinearGroup (Fin d) ℂ,
      Function.Injective ρ := by
  have htr_int : Transcendental ℤ (liouvilleNumber (2 : ℝ)) := by
    have := transcendental_liouvilleNumber (m := 2) (by norm_num)
    simpa using this
  have htr_rat_real : Transcendental ℚ (liouvilleNumber (2 : ℝ)) := by
    rw [transcendental_iff]
    intro p hp
    by_contra hp0
    obtain ⟨c, hc_pos, q, hq⟩ : ∃ (c : ℕ), 0 < c ∧ ∃ q : Polynomial ℤ,
        q.map (algebraMap ℤ ℚ) = Polynomial.C (c : ℚ) * p := by
      let denoms : Finset ℕ := p.support.image fun i ↦ (p.coeff i).den
      let c : ℕ := ∏ d ∈ denoms, d
      have hc : 0 < c := Finset.prod_pos fun d hd ↦ by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hd
        exact (p.coeff i).pos
      refine ⟨c, hc, ∑ i ∈ p.support, Polynomial.monomial i
        ((p.coeff i).num * ((c / (p.coeff i).den : ℕ) : ℤ)), ?_⟩
      ext i
      rw [Polynomial.coeff_map, Polynomial.coeff_C_mul]
      have hsum : (∑ j ∈ p.support, Polynomial.monomial j
          ((p.coeff j).num * ((c / (p.coeff j).den : ℕ) : ℤ))).coeff i =
          ∑ j ∈ p.support, (Polynomial.monomial j
            ((p.coeff j).num * ((c / (p.coeff j).den : ℕ) : ℤ))).coeff i :=
        map_sum (Polynomial.lcoeff ℤ i) _ p.support
      rw [hsum]
      simp only [Polynomial.coeff_monomial]
      by_cases hi : i ∈ p.support
      · rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji])
            (fun h ↦ absurd hi h)]
        rw [Finsupp.single_eq_same]
        have hdvd : (p.coeff i).den ∣ c := Finset.dvd_prod_of_mem _ (Finset.mem_image_of_mem _ hi)
        have hc_eq : (c : ℚ) = ((c / (p.coeff i).den : ℕ) : ℚ) * ((p.coeff i).den : ℚ) := by
          exact_mod_cast (Nat.div_mul_cancel hdvd).symm
        rw [hc_eq]
        have hrat : ((p.coeff i).num : ℚ) = p.coeff i * ((p.coeff i).den : ℚ) := by
          have hd0 : ((p.coeff i).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (p.coeff i).den_nz
          calc ((p.coeff i).num : ℚ)
              = ((p.coeff i).num : ℚ) / ((p.coeff i).den : ℚ) * ((p.coeff i).den : ℚ) :=
                (div_mul_cancel₀ _ hd0).symm
            _ = p.coeff i * ((p.coeff i).den : ℚ) := by rw [Rat.num_div_den]
        simp only [map_mul, eq_intCast, Int.cast_natCast]
        rw [hrat]; ring
      · rw [Finset.sum_eq_zero (fun j hj ↦ by
          have hji : j ≠ i := fun h ↦ hi (h ▸ hj)
          simp [hji])]
        have h0 : p.coeff i = 0 := Polynomial.notMem_support_iff.mp hi
        simp [h0]
    have hq_eval : Polynomial.aeval (liouvilleNumber (2 : ℝ)) q = 0 := by
      have h1 : Polynomial.aeval (R := ℚ) (liouvilleNumber (2 : ℝ)) (q.map (algebraMap ℤ ℚ)) =
          Polynomial.aeval (R := ℤ) (liouvilleNumber (2 : ℝ)) q := by
        rw [Polynomial.aeval_map_algebraMap]
      rw [← h1, hq, map_mul, hp, mul_zero]
    have hq0 : q = 0 := (transcendental_iff.mp htr_int) q hq_eval
    rw [hq0, Polynomial.map_zero] at hq
    have hc0 : (c : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hc_pos)
    have hp_zero : p = 0 := by
      ext i
      have hi := congrArg (fun r : Polynomial ℚ ↦ r.coeff i) hq.symm
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero, mul_eq_zero] at hi
      exact hi.resolve_left hc0
    exact hp0 hp_zero
  let tC : ℂ := (liouvilleNumber (2 : ℝ) : ℂ)
  have htr_C : Transcendental ℚ tC := by
    rw [transcendental_iff]
    intro p hp
    have hreal : Polynomial.aeval (liouvilleNumber (2 : ℝ)) p = 0 := by
      apply Complex.ofReal_injective
      have hmap : ((Polynomial.aeval (liouvilleNumber (2 : ℝ)) p : ℝ) : ℂ) =
          Polynomial.aeval tC p := by
        change Complex.ofRealHom (Polynomial.aeval (liouvilleNumber (2 : ℝ)) p) = _
        rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
        congr 1
      rw [hmap, hp, Complex.ofReal_zero]
    exact (transcendental_iff.mp htr_rat_real) p hreal
  have htC_ne : tC ≠ 0 := by
    intro h0
    have hX : Polynomial.aeval tC (Polynomial.X : Polynomial ℚ) = 0 := by simp [h0]
    exact Polynomial.X_ne_zero ((transcendental_iff.mp htr_C) Polynomial.X hX)
  let tUnit : ℂˣ := Units.mk0 tC htC_ne
  let d := Fintype.card (LawrenceKrammerIndex n)
  let e : LawrenceKrammerIndex n ≃ Fin d := Fintype.equivFin (LawrenceKrammerIndex n)
  let reindex : Matrix.GeneralLinearGroup (LawrenceKrammerIndex n) ℂ ≃*
      Matrix.GeneralLinearGroup (Fin d) ℂ :=
    Units.mapEquiv (Matrix.reindexRingEquiv ℂ e).toMulEquiv
  refine ⟨d, reindex.toMonoidHom.comp (lawrenceKrammerRep tUnit n), ?_⟩
  exact reindex.injective.comp (lawrenceKrammerRep_injective htr_C n)

end Faithfulness

end BraidGroup

end PaperLib

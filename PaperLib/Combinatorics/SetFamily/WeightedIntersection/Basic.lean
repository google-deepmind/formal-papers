module

public import PaperLib.Combinatorics.SetFamily.WeightedIntersection.Defs

import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold
import PaperLib.Combinatorics.SetFamily.Katona
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Filmus's Weighted Complete $t$-Intersection Theorem and Witnesses

This module proves Filmus's weighted complete $t$-intersection theorem for $p$-biased product
measures on finite set families (`Finset.pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting_fin`
and `Finset.pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting`), together with concrete
`[Nontrivial]` non-vacuity and phase-transition sharpness witnesses.

For `p ≥ 1 / 2`, the bound follows by slice-by-slice pairing from Katona's intersection shadow
theorem; for `0 < p < 1 / 2`, it proceeds by upward closure, left-compression, last-coordinate trace
splitting, parity/density dichotomic analysis of the difference family `D = finTraceMemLast ℒ \
finTraceNotMemLast ℒ`, and ratio-monotonicity transfer from the critical threshold `p₀ = r / m`.

## Main declarations

- `Finset.pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting_fin`: Filmus's weighted complete
  $t$-intersection theorem on `Fin n`.
- `Finset.pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting`: Filmus's weighted complete
  $t$-intersection theorem on an arbitrary finite type `α`.
- `Finset.exists_ak_witness_fin_four`: concrete `[Nontrivial]` non-vacuity and sharpness witness
  on `Fin 4` attaining `weightedTInterMax 4 2 (1 / 2) = 5 / 16`.
- `Finset.exists_ak_phase_transition_fin_five`: concrete `[Nontrivial]` phase-transition witness
  on `Fin 5` separating `p = 1 / 3` (`akShiftIdx 3 3 = 1`) from `p = 1 / 5` (`akShiftIdx 5 3 = 0`).

## References

* Peter Frankl, Andrey Kupavskii, *Intersection problems and a correlation inequality for
  integer sequences*, arXiv:2408.08221 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped FinsetFamily

namespace Finset

/-! ### 1. Proof of Filmus's complete weighted $t$-intersection theorem -/

section FilmusTheorem

private lemma slice_card_eq_zero_of_lt_of_isTIntersecting {n t k : ℕ} (hk : k < t)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).IsTIntersecting t) :
    #(ℱ # k) = 0 := by
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro A hA
  obtain ⟨hAℱ, hAk⟩ := mem_slice.mp hA
  have hinter := hℱ hAℱ hAℱ
  rw [inter_self, hAk] at hinter
  omega

private lemma pBiasedMeasure_eq_sum_slice_of_isTIntersecting {n t : ℕ} (htn : t ≤ n) (p : ℝ)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).IsTIntersecting t) :
    BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset (Fin n))) =
      ∑ k ∈ Icc t n, (#(ℱ # k) : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
  rw [pBiasedMeasure_eq_sum_slice]
  have hsplit : Icc 0 n = range t ∪ Icc t n := by
    ext k; simp only [mem_Icc, mem_union, mem_range]; omega
  have hdisj : Disjoint (range t) (Icc t n) := by
    rw [disjoint_left]; intro k hk1 hk2; rw [mem_range] at hk1; rw [mem_Icc] at hk2; omega
  rw [hsplit, sum_union hdisj, sum_eq_zero, zero_add]
  intro k hk
  rw [slice_card_eq_zero_of_lt_of_isTIntersecting (mem_range.mp hk) hℱ, Nat.cast_zero, zero_mul]

private lemma pBiasedMeasure_union_of_disjoint {m : ℕ} (p : ℝ)
    {𝒜 ℬ : Finset (Finset (Fin m))} (hdisj : Disjoint 𝒜 ℬ) :
    BooleanFunction.pBiasedMeasure p ((𝒜 ∪ ℬ : Finset (Finset (Fin m))) :
        Set (Finset (Fin m))) =
      BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin m))) +
        BooleanFunction.pBiasedMeasure p (ℬ : Set (Finset (Fin m))) := by
  classical
  rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def,
    BooleanFunction.pBiasedMeasure_def, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun B _ ↦ ?_
  by_cases hA : B ∈ 𝒜
  · have hB : B ∉ ℬ := disjoint_left.mp hdisj hA
    simp [hA, hB]
  · by_cases hB : B ∈ ℬ <;> simp [hA, hB]

private lemma pBiasedMeasure_sub_eq_sdiff {m : ℕ} (p : ℝ) (𝒜 ℬ : Finset (Finset (Fin m))) :
    BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin m))) -
        BooleanFunction.pBiasedMeasure p (ℬ : Set (Finset (Fin m))) =
      BooleanFunction.pBiasedMeasure p ((𝒜 \ ℬ : Finset (Finset (Fin m))) :
          Set (Finset (Fin m))) -
        BooleanFunction.pBiasedMeasure p ((ℬ \ 𝒜 : Finset (Finset (Fin m))) :
          Set (Finset (Fin m))) := by
  classical
  rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def,
    BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine sum_congr rfl fun A _ ↦ ?_
  by_cases hA : A ∈ 𝒜 <;> by_cases hB : A ∈ ℬ <;> simp [hA, hB]

private lemma weight_mono_of_half_le {n j k : ℕ} {p : ℝ} (hp : (1 : ℝ) / 2 ≤ p) (hp1 : p ≤ 1)
    (hjk : j ≤ k) (hkn : k ≤ n) :
    p ^ j * (1 - p) ^ (n - j) ≤ p ^ k * (1 - p) ^ (n - k) := by
  have h01 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have h1p : 1 - p ≤ p := by linarith
  have hpow : (1 - p) ^ (k - j) ≤ p ^ (k - j) := pow_le_pow_left₀ h01 h1p (k - j)
  have hnk : 0 ≤ p ^ j * (1 - p) ^ (n - k) := mul_nonneg (pow_nonneg (by linarith) j)
    (pow_nonneg h01 (n - k))
  calc p ^ j * (1 - p) ^ (n - j)
      = p ^ j * (1 - p) ^ (n - k + (k - j)) := by rw [show n - k + (k - j) = n - j by omega]
    _ = (p ^ j * (1 - p) ^ (n - k)) * (1 - p) ^ (k - j) := by rw [pow_add, mul_assoc]
    _ ≤ (p ^ j * (1 - p) ^ (n - k)) * p ^ (k - j) := mul_le_mul_of_nonneg_left hpow hnk
    _ = p ^ (j + (k - j)) * (1 - p) ^ (n - k) := by rw [pow_add]; ring
    _ = p ^ k * (1 - p) ^ (n - k) := by rw [show j + (k - j) = k by omega]

private lemma akMeasure_odd_expansion {n t m : ℕ} (htn : t ≤ n) (hm : n + t = 2 * m + 1) (p : ℝ) :
    akMeasure t ((n - t) / 2) p =
      ((n - 1).choose m : ℝ) * (p ^ m * (1 - p) ^ (n - m)) +
        ∑ k ∈ Icc (m + 1) n, (n.choose k : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
  classical
  set r := (n - t) / 2
  have htr_n : t + 2 * r = n - 1 := by omega
  have htr_m : t + r = m := by omega
  have hn1 : 1 ≤ n := by omega
  let lastEl : Fin n := ⟨n - 1, by omega⟩
  rw [← pBiasedMeasure_akFamily_eq_akMeasure (n := n) (t := t) (r := r) (by omega) p]
  have hsub : (akFamily n t r : Set (Finset (Fin n))).IsTIntersecting t :=
    isTIntersecting_akFamily (by omega)
  rw [pBiasedMeasure_eq_sum_slice_of_isTIntersecting htn p hsub]
  have hslice_lt : ∀ k ∈ Ico t m, #((akFamily n t r) # k) = 0 := by
    intro k hk
    rw [mem_Ico] at hk
    rw [card_eq_zero, eq_empty_iff_forall_notMem]
    intro A hA
    obtain ⟨hAmem, hAk⟩ := mem_slice.mp hA
    rw [mem_akFamily, htr_m] at hAmem
    have hinter := card_le_card (inter_subset_left : A ∩ finInitialSegment n (t + 2 * r) ⊆ A)
    omega
  have hslice_gt : ∀ k ∈ Icc (m + 1) n, #((akFamily n t r) # k) = n.choose k := by
    intro k hk
    rw [mem_Icc] at hk
    have heq : (akFamily n t r) # k = powersetCard k univ := by
      ext A
      simp only [mem_slice, mem_akFamily, mem_powersetCard, subset_univ, true_and,
        and_iff_right_iff_imp]
      intro hAk
      have hinter_ge : #A - 1 ≤ #(A ∩ finInitialSegment n (n - 1)) := by
        have hun : A ∩ finInitialSegment n (n - 1) ∪ (A ∩ {lastEl}) = A := by
          ext x
          simp only [mem_union, mem_inter, mem_finInitialSegment, mem_singleton]
          constructor
          · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
          · intro hx
            by_cases hlt : x.val < n - 1
            · exact Or.inl ⟨hx, hlt⟩
            · have hlast : x = lastEl := Fin.ext (by simp [lastEl]; omega)
              exact Or.inr ⟨hx, hlast⟩
        have hc := card_union_le (A ∩ finInitialSegment n (n - 1)) (A ∩ {lastEl})
        have hsing : #(A ∩ {lastEl}) ≤ 1 :=
          (card_le_card inter_subset_right).trans_eq (card_singleton _)
        rw [hun] at hc
        omega
      rw [htr_n, htr_m]
      omega
    rw [heq, card_powersetCard, card_univ, Fintype.card_fin]
  have hslice_mid : #((akFamily n t r) # m) = (n - 1).choose m := by
    have heq : (akFamily n t r) # m = powersetCard m (univ.erase lastEl) := by
      ext A
      simp only [mem_slice, mem_akFamily, mem_powersetCard, subset_erase, subset_univ, true_and]
      constructor
      · rintro ⟨hAmem, hAm⟩
        rw [htr_n, htr_m] at hAmem
        have hinter_sub : A ∩ finInitialSegment n (n - 1) ⊆ A := inter_subset_left
        have heqA : A ∩ finInitialSegment n (n - 1) = A :=
          eq_of_subset_of_card_le hinter_sub (by omega)
        refine ⟨fun hlast ↦ ?_, hAm⟩
        have hlt : lastEl.val < n - 1 := (mem_finInitialSegment.mp
          (mem_inter.mp (heqA ▸ hlast)).2)
        simp [lastEl] at hlt
      · rintro ⟨hnot, hAm⟩
        have hsub : A ⊆ finInitialSegment n (n - 1) := by
          intro x hx
          rw [mem_finInitialSegment]
          have hne : x ≠ lastEl := fun h ↦ hnot (h ▸ hx)
          have hval : x.val ≠ n - 1 := fun h ↦ hne (Fin.ext h)
          have hlt := x.isLt
          omega
        rw [htr_n, htr_m, inter_eq_left.mpr hsub]
        exact ⟨hAm.ge, hAm⟩
    rw [heq, card_powersetCard, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have hIcc_split : Icc t n = Ico t m ∪ insert m (Icc (m + 1) n) := by
    ext k; simp only [mem_Icc, mem_union, mem_Ico, mem_insert]; omega
  have hdisj : Disjoint (Ico t m) (insert m (Icc (m + 1) n)) := by
    rw [disjoint_left]; intro k hk1 hk2
    rw [mem_Ico] at hk1; rw [mem_insert, mem_Icc] at hk2; omega
  rw [hIcc_split, sum_union hdisj, sum_eq_zero, zero_add,
    sum_insert (by simp only [mem_Icc]; omega), hslice_mid]
  · congr 1
    exact sum_congr rfl fun k hk ↦ by rw [hslice_gt k hk]
  · intro k hk; rw [hslice_lt k hk, Nat.cast_zero, zero_mul]

private lemma card_slice_middle_le_choose {n t m : ℕ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hm : n + t = 2 * m + 1) {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).IsTIntersecting t) :
    #(ℱ # m) ≤ (n - 1).choose m := by
  have htm : t ≤ m := by omega
  have hmn : m < n := by omega
  have hdisj : Disjoint (∂^[t - 1] (ℱ # m)) ((ℱ # m)ᶜˢ) := by
    rw [disjoint_left]
    intro S hS hSc
    obtain ⟨A, hA, -, hcard⟩ := mem_shadow_iterate_iff_exists_sdiff.mp hS
    have hinter := hℱ (slice_subset hA) (slice_subset (mem_compls.mp hSc))
    have heq : A ∩ Sᶜ = A \ S := by ext x; simp [mem_inter, mem_compl, mem_sdiff]
    rw [heq, hcard] at hinter
    omega
  have hsz1 : (∂^[t - 1] (ℱ # m) : Set (Finset (Fin n))).Sized (m - t + 1) := by
    have h := (sized_slice (𝒜 := ℱ) (r := m)).shadow_iterate (k := t - 1)
    rwa [show m - (t - 1) = m - t + 1 by omega] at h
  have hsz2 : (((ℱ # m)ᶜˢ) : Set (Finset (Fin n))).Sized (m - t + 1) := by
    have h := (sized_slice (𝒜 := ℱ) (r := m)).compls
    rwa [Fintype.card_fin, show n - m = m - t + 1 by omega] at h
  have hsz_union :
      ((∂^[t - 1] (ℱ # m) ∪ (ℱ # m)ᶜˢ : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).Sized (m - t + 1) := by
    rw [coe_union, Set.sized_union]; exact ⟨hsz1, hsz2⟩
  have hcard_le := hsz_union.card_le
  rw [card_union_of_disjoint hdisj, card_compls, Fintype.card_fin,
    ← Nat.choose_symm (show m - t + 1 ≤ n by omega),
    show n - (m - t + 1) = m by omega] at hcard_le
  have hshad := mul_card_le_mul_card_shadow_iterate_of_isTIntersecting ht htm
    (sized_slice (𝒜 := ℱ) (r := m)) (hℱ.mono_right (by exact_mod_cast slice_subset))
  have hmul : n * #(ℱ # m) ≤ (n - m) * n.choose m := by
    calc n * #(ℱ # m)
        = m * #(ℱ # m) + (m - t + 1) * #(ℱ # m) := by
          rw [← Nat.add_mul, show m + (m - t + 1) = n by omega]
      _ ≤ (m - t + 1) * #(∂^[t - 1] (ℱ # m)) + (m - t + 1) * #(ℱ # m) :=
        Nat.add_le_add_right hshad _
      _ = (m - t + 1) * (#(∂^[t - 1] (ℱ # m)) + #(ℱ # m)) := by rw [Nat.mul_add]
      _ ≤ (m - t + 1) * n.choose m := Nat.mul_le_mul_left _ hcard_le
      _ = (n - m) * n.choose m := by rw [show m - t + 1 = n - m by omega]
  have hch : (n - 1).choose m * n = n.choose m * (n - m) := by
    have heq := Nat.choose_mul_succ_eq (n - 1) m
    rwa [show n - 1 + 1 = n by omega] at heq
  refine Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < n)
  calc n * #(ℱ # m) ≤ (n - m) * n.choose m := hmul
    _ = n.choose m * (n - m) := mul_comm _ _
    _ = (n - 1).choose m * n := hch.symm
    _ = n * (n - 1).choose m := mul_comm _ _

private lemma filmus_regime_half_le {n t : ℕ} {p : ℝ} (ht : 1 ≤ t) (htn : t ≤ n)
    (hp : (1 : ℝ) / 2 ≤ p) (hp1 : p ≤ 1) {ℱ : Finset (Finset (Fin n))}
    (hℱ : (ℱ : Set (Finset (Fin n))).IsTIntersecting t) :
    BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset (Fin n))) ≤
      weightedTInterMax n t p := by
  have hsum := pBiasedMeasure_eq_sum_slice_of_isTIntersecting htn p hℱ
  rw [weightedTInterMax_eq_akMeasure_half_le ht htn hp hp1, hsum]
  set w : ℕ → ℝ := fun k ↦ p ^ k * (1 - p) ^ (n - k)
  have hw0 : ∀ k, 0 ≤ w k := fun k ↦ mul_nonneg (pow_nonneg (by linarith) k)
    (pow_nonneg (sub_nonneg.mpr hp1) (n - k))
  have hw_mono : ∀ {j k}, j ≤ k → k ≤ n → w j ≤ w k := fun hjk hkn ↦
    weight_mono_of_half_le hp hp1 hjk hkn
  have hpair : ∀ m, t ≤ m → 2 * m ≤ n + t →
      (∑ k ∈ Ico t m, (#(ℱ # k) : ℝ) * w k) +
        (∑ j ∈ Ico (n + t - m) n, (#(ℱ # j) : ℝ) * w j) ≤
      ∑ j ∈ Ico (n + t - m) n, (n.choose j : ℝ) * w j := by
    intro m htm hm2
    have hbij : ∀ g : ℕ → ℝ,
        ∑ j ∈ Ico (n + t - m) n, g j = ∑ k ∈ Ico t m, g (n + t - 1 - k) := by
      intro g
      refine sum_nbij' (fun j ↦ n + t - 1 - j) (fun k ↦ n + t - 1 - k) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [mem_Ico] at hj ⊢; omega
      · intro k hk; rw [mem_Ico] at hk ⊢; omega
      · intro j hj; rw [mem_Ico] at hj; omega
      · intro k hk; rw [mem_Ico] at hk; omega
      · intro j hj; rw [mem_Ico] at hj; congr 1; omega
    rw [hbij (fun j ↦ (#(ℱ # j) : ℝ) * w j),
      hbij (fun j ↦ (n.choose j : ℝ) * w j), ← sum_add_distrib]
    refine sum_le_sum fun k hk ↦ ?_
    rw [mem_Ico] at hk
    have hk_le : k ≤ n + t - 1 - k := by omega
    have hk'_le : n + t - 1 - k ≤ n := by omega
    have hw_le : w k ≤ w (n + t - 1 - k) := hw_mono hk_le hk'_le
    have hkat_nat : #(ℱ # k) + #(ℱ # (n + t - 1 - k)) ≤ n.choose (n + t - 1 - k) := by
      simpa [Fintype.card_fin] using
        card_slice_add_card_slice_le_choose_of_isTIntersecting ht hk.1 hℱ
    have hkat : (#(ℱ # k) : ℝ) + (#(ℱ # (n + t - 1 - k)) : ℝ) ≤
        (n.choose (n + t - 1 - k) : ℝ) := by exact_mod_cast hkat_nat
    have hmul : (#(ℱ # k) : ℝ) * w k ≤ (#(ℱ # k) : ℝ) * w (n + t - 1 - k) :=
      mul_le_mul_of_nonneg_left hw_le (Nat.cast_nonneg _)
    calc (#(ℱ # k) : ℝ) * w k + (#(ℱ # (n + t - 1 - k)) : ℝ) * w (n + t - 1 - k)
        ≤ (#(ℱ # k) : ℝ) * w (n + t - 1 - k) +
            (#(ℱ # (n + t - 1 - k)) : ℝ) * w (n + t - 1 - k) := add_le_add hmul le_rfl
      _ = ((#(ℱ # k) : ℝ) + (#(ℱ # (n + t - 1 - k)) : ℝ)) * w (n + t - 1 - k) := by ring
      _ ≤ (n.choose (n + t - 1 - k) : ℝ) * w (n + t - 1 - k) :=
          mul_le_mul_of_nonneg_right hkat (hw0 _)
  have htop : (#(ℱ # n) : ℝ) ≤ (n.choose n : ℝ) := by
    exact_mod_cast (by simpa [Fintype.card_fin] using (sized_slice (𝒜 := ℱ) (r := n)).card_le)
  rcases Nat.even_or_odd (n + t) with heven | hodd
  · obtain ⟨m, hm⟩ := heven
    have htm : t ≤ m := by omega
    have hmn : m ≤ n := by omega
    have hpair' := hpair m htm (by omega)
    rw [show n + t - m = m by omega] at hpair'
    have hsplit1 : Icc t n = insert n (Ico t m ∪ Ico m n) := by
      ext k; simp only [mem_Icc, mem_insert, mem_union, mem_Ico]; omega
    have hsplit2 : Icc m n = insert n (Ico m n) := by
      ext k; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have hdisj1 : Disjoint (Ico t m) (Ico m n) := by
      rw [disjoint_left]; intro k ha hb; rw [mem_Ico] at ha hb; omega
    have hak_eval : akMeasure t ((n - t) / 2) p = ∑ k ∈ Icc m n, (n.choose k : ℝ) * w k := by
      have hr_eq : (n - t) / 2 = m - t := by omega
      rw [hr_eq, akMeasure_eq_sum_choose,
        show t + 2 * (m - t) = n by omega, show t + (m - t) = m by omega]
      refine sum_congr rfl fun k _ ↦ ?_
      dsimp [w]; ring
    rw [hak_eval, hsplit1, sum_insert (by simp only [mem_union, mem_Ico]; omega),
      sum_union hdisj1, hsplit2, sum_insert (by simp only [mem_Ico]; omega)]
    linarith [mul_le_mul_of_nonneg_right htop (hw0 n)]
  · obtain ⟨m, hm⟩ := hodd
    have htm : t ≤ m := by omega
    have hmn : m < n := by omega
    have hpair' := hpair m htm (by omega)
    rw [show n + t - m = m + 1 by omega] at hpair'
    have hmid : (#(ℱ # m) : ℝ) ≤ ((n - 1).choose m : ℝ) := by
      exact_mod_cast card_slice_middle_le_choose ht htn hm hℱ
    have hsplit1 : Icc t n = insert n (insert m (Ico t m ∪ Ico (m + 1) n)) := by
      ext k; simp only [mem_Icc, mem_insert, mem_union, mem_Ico]; omega
    have hsplit2 : Icc (m + 1) n = insert n (Ico (m + 1) n) := by
      ext k; simp only [mem_Icc, mem_insert, mem_Ico]; omega
    have hdisj1 : Disjoint (Ico t m) (Ico (m + 1) n) := by
      rw [disjoint_left]; intro k ha hb; rw [mem_Ico] at ha hb; omega
    rw [akMeasure_odd_expansion htn hm p, hsplit1,
      sum_insert (by simp only [mem_insert, mem_union, mem_Ico]; omega),
      sum_insert (by simp only [mem_union, mem_Ico]; omega),
      sum_union hdisj1, hsplit2, sum_insert (by simp only [mem_Ico]; omega)]
    have htop_w : (#(ℱ # n) : ℝ) * w n ≤ (n.choose n : ℝ) * w n :=
      mul_le_mul_of_nonneg_right htop (hw0 n)
    have hmid_w : (#(ℱ # m) : ℝ) * w m ≤ ((n - 1).choose m : ℝ) * w m :=
      mul_le_mul_of_nonneg_right hmid (hw0 m)
    linarith

private lemma isUpperSet_coordShift {α : Type*} [DecidableEq α] {i j : α}
    {𝒜 : Finset (Finset α)} (hus : IsUpperSet (𝒜 : Set (Finset α))) :
    IsUpperSet (coordShift i j 𝒜 : Set (Finset α)) := by
  rw [coe_isUpperSet_iff]
  intro A B hA hAB
  rw [mem_coordShift] at hA ⊢
  by_cases hiB : i ∈ B
  · by_cases hjB : j ∈ B
    · left
      refine ⟨?_, fun hni ↦ (hni hiB).elim⟩
      rcases hA with ⟨hA𝒜, _⟩ | ⟨_, hiA, hjA, hA'𝒜⟩
      · exact hus hAB hA𝒜
      · exact hus (insert_subset_iff.mpr ⟨hjB, (erase_subset _ _).trans hAB⟩) hA'𝒜
    · rcases hA with ⟨hA𝒜, hfix⟩ | ⟨_, hiA, hjA, hA'𝒜⟩
      · by_cases hB𝒜 : B ∈ 𝒜
        · exact Or.inl ⟨hB𝒜, fun hni ↦ (hni hiB).elim⟩
        · exact (hB𝒜 (hus hAB hA𝒜)).elim
      · by_cases hB𝒜 : B ∈ 𝒜
        · exact Or.inl ⟨hB𝒜, fun hni ↦ (hni hiB).elim⟩
        · right
          refine ⟨hB𝒜, hiB, hjB, ?_⟩
          exact hus (insert_subset_insert j (erase_subset_erase i hAB)) hA'𝒜
  · have hiA : i ∉ A := fun hi ↦ hiB (hAB hi)
    rcases hA with ⟨hA𝒜, hfix⟩ | ⟨_, hiA', _, _⟩
    · have hB𝒜 : B ∈ 𝒜 := hus hAB hA𝒜
      left
      refine ⟨hB𝒜, fun _ hjB ↦ ?_⟩
      by_cases hjA : j ∈ A
      · exact hus (insert_subset_insert i (erase_subset_erase j hAB)) (hfix hiA hjA)
      · exact hus ((subset_erase.mpr ⟨hAB, hjA⟩).trans (subset_insert _ _)) hA𝒜
    · exact (hiA hiA').elim

private lemma slice_coordShift_eq {α : Type*} [DecidableEq α] (i j : α)
    (𝒜 : Finset (Finset α)) (k : ℕ) :
    (coordShift i j 𝒜) # k = coordShift i j (𝒜 # k) := by
  ext A
  simp only [mem_slice, mem_coordShift]
  constructor
  · rintro ⟨(⟨hA𝒜, hfix⟩ | ⟨hAnot, hiA, hjA, hins⟩), hAk⟩
    · left
      refine ⟨⟨hA𝒜, hAk⟩, fun hi hj ↦ ⟨hfix hi hj, ?_⟩⟩
      rw [card_insert_of_notMem (mt mem_of_mem_erase hi), card_erase_of_mem hj, hAk]
      have hpos : 0 < k := hAk ▸ card_pos.mpr ⟨j, hj⟩
      omega
    · right
      refine ⟨fun h ↦ hAnot h.1, hiA, hjA, ⟨hins, ?_⟩⟩
      rw [card_insert_of_notMem (mt mem_of_mem_erase hjA), card_erase_of_mem hiA, hAk]
      have hpos : 0 < k := hAk ▸ card_pos.mpr ⟨i, hiA⟩
      omega
  · rintro (⟨⟨hA𝒜, hAk⟩, hfix⟩ | ⟨hnot, hiA, hjA, ⟨hins, hins_card⟩⟩)
    · refine ⟨Or.inl ⟨hA𝒜, fun hi hj ↦ (hfix hi hj).1⟩, hAk⟩
    · have hAk : #A = k := by
        rw [card_insert_of_notMem (mt mem_of_mem_erase hjA), card_erase_of_mem hiA] at hins_card
        have hpos : 0 < #A := card_pos.mpr ⟨i, hiA⟩
        omega
      refine ⟨Or.inr ⟨fun hA𝒜 ↦ hnot ⟨hA𝒜, hAk⟩, hiA, hjA, hins⟩, hAk⟩

private lemma pBiasedMeasure_coordShift {n : ℕ} (i j : Fin n) (p : ℝ)
    (𝒜 : Finset (Finset (Fin n))) :
    BooleanFunction.pBiasedMeasure p (coordShift i j 𝒜 : Set (Finset (Fin n))) =
      BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin n))) := by
  rw [pBiasedMeasure_eq_sum_slice, pBiasedMeasure_eq_sum_slice]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [slice_coordShift_eq, card_coordShift]

private lemma exists_max_isTIntersecting_isUpperSet_isLeftCompressed (n t : ℕ) {p : ℝ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∃ ℒ : Finset (Finset (Fin n)),
      (ℒ : Set (Finset (Fin n))).IsTIntersecting t ∧
      IsUpperSet (ℒ : Set (Finset (Fin n))) ∧
      IsLeftCompressed ℒ ∧
      ∀ 𝒜 : Finset (Finset (Fin n)), (𝒜 : Set (Finset (Fin n))).IsTIntersecting t →
        BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin n))) ≤
          BooleanFunction.pBiasedMeasure p (ℒ : Set (Finset (Fin n))) := by
  classical
  let S : Finset (Finset (Finset (Fin n))) :=
    univ.filter fun 𝒜 ↦ (𝒜 : Set (Finset (Fin n))).IsTIntersecting t
  have hSne : S.Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_univ _, by rw [coe_empty]; simp⟩⟩
  obtain ⟨ℱ₀, hℱ₀S, hmax⟩ := S.exists_max_image
    (fun 𝒜 ↦ BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin n)))) hSne
  have hℱ₀t : (ℱ₀ : Set (Finset (Fin n))).IsTIntersecting t := (mem_filter.mp hℱ₀S).2
  let 𝒰 : Finset (Finset (Fin n)) := univ.filter fun B ↦ ∃ A ∈ ℱ₀, A ⊆ B
  have h𝒰t : (𝒰 : Set (Finset (Fin n))).IsTIntersecting t := by
    intro B₁ hB₁ B₂ hB₂
    obtain ⟨A₁, hA₁, hA₁B₁⟩ := (mem_filter.mp hB₁).2
    obtain ⟨A₂, hA₂, hA₂B₂⟩ := (mem_filter.mp hB₂).2
    exact (hℱ₀t hA₁ hA₂).trans (card_le_card (inter_subset_inter hA₁B₁ hA₂B₂))
  have h𝒰us : IsUpperSet (𝒰 : Set (Finset (Fin n))) := by
    rw [coe_isUpperSet_iff]
    intro B C hB hBC
    obtain ⟨A, hA, hAB⟩ := (mem_filter.mp hB).2
    exact mem_filter.mpr ⟨mem_univ _, ⟨A, hA, hAB.trans hBC⟩⟩
  have hℱ₀𝒰 : (ℱ₀ : Set (Finset (Fin n))) ⊆ 𝒰 := fun A hA ↦
    mem_filter.mpr ⟨mem_univ _, ⟨A, hA, subset_rfl⟩⟩
  have hmeas_le : BooleanFunction.pBiasedMeasure p (ℱ₀ : Set (Finset (Fin n))) ≤
      BooleanFunction.pBiasedMeasure p (𝒰 : Set (Finset (Fin n))) :=
    BooleanFunction.pBiasedMeasure_mono ⟨hp0, hp1⟩ hℱ₀𝒰
  let P : Finset (Finset (Fin n)) → Prop := fun 𝒜 ↦
    (𝒜 : Set (Finset (Fin n))).IsTIntersecting t ∧
    IsUpperSet (𝒜 : Set (Finset (Fin n))) ∧
    BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin n))) =
      BooleanFunction.pBiasedMeasure p (𝒰 : Set (Finset (Fin n)))
  obtain ⟨ℒ, _, hlc, ⟨hℒt, hℒus, hℒmeas⟩, _, _⟩ :=
    exists_isCoordShiftReachable_isLeftCompressed_of_invariant (ℱ := 𝒰) (P := P)
      ⟨h𝒰t, h𝒰us, rfl⟩ fun 𝒜 h𝒜 i j hij ↦
        ⟨h𝒜.1.coordShift hij.ne, isUpperSet_coordShift h𝒜.2.1,
          (pBiasedMeasure_coordShift i j p 𝒜).trans h𝒜.2.2⟩
  refine ⟨ℒ, hℒt, hℒus, hlc, fun 𝒜 h𝒜 ↦ ?_⟩
  have h𝒜_le := hmax 𝒜 (mem_filter.mpr ⟨mem_univ _, h𝒜⟩)
  exact h𝒜_le.trans (hmeas_le.trans hℒmeas.symm.le)

private lemma pBiasedMeasure_trace_split {m : ℕ} (p : ℝ)
    (ℒ : Finset (Finset (Fin (m + 1)))) :
    BooleanFunction.pBiasedMeasure p (ℒ : Set (Finset (Fin (m + 1)))) =
      (1 - p) * BooleanFunction.pBiasedMeasure p
          (finTraceNotMemLast ℒ : Set (Finset (Fin m))) +
        p * BooleanFunction.pBiasedMeasure p
          (finTraceMemLast ℒ : Set (Finset (Fin m))) := by
  classical
  let e : Finset (Fin m) ⊕ Finset (Fin m) ≃ Finset (Fin (m + 1)) :=
    ⟨Sum.elim (fun B ↦ B.map Fin.castSuccEmb) (fun B ↦ insert (Fin.last m) (B.map Fin.castSuccEmb)),
      fun A ↦
        let B := A.preimage Fin.castSucc (Fin.castSucc_injective m).injOn
        if Fin.last m ∈ A then Sum.inr B else Sum.inl B,
      fun s ↦ by
        rcases s with B | B
        · have hnot : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
          simp only [Sum.elim_inl, hnot, ↓reduceIte, Sum.inl.injEq]
          ext x; simp
        · simp only [Sum.elim_inr, mem_insert_self, ↓reduceIte, Sum.inr.injEq]
          ext x; simp,
      fun A ↦ by
        by_cases hlast : Fin.last m ∈ A
        · simp only [hlast, ↓reduceIte, Sum.elim_inr]
          ext z
          rcases eq_or_lt_of_le (Fin.le_last z) with rfl | hlt
          · simp [hlast]
          · have hz : ∃ i : Fin m, Fin.castSucc i = z := ⟨⟨z.val, hlt⟩, Fin.ext rfl⟩
            rcases hz with ⟨i, rfl⟩
            simp
        · simp only [hlast, ↓reduceIte, Sum.elim_inl]
          ext z
          rcases eq_or_lt_of_le (Fin.le_last z) with rfl | hlt
          · simp [hlast]
          · have hz : ∃ i : Fin m, Fin.castSucc i = z := ⟨⟨z.val, hlt⟩, Fin.ext rfl⟩
            rcases hz with ⟨i, rfl⟩
            simp⟩
  rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def,
    BooleanFunction.pBiasedMeasure_def, ← Fintype.sum_equiv e _ _ fun _ ↦ rfl,
    Fintype.sum_sum_type, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · refine sum_congr rfl fun B _ ↦ ?_
    have hnot : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
    have hcard : #(B.map Fin.castSuccEmb) = #B := card_map _
    have hW : BooleanFunction.pBiasedWeight p (e (Sum.inl B)) =
        (1 - p) * BooleanFunction.pBiasedWeight p B := by
      change BooleanFunction.pBiasedWeight p (B.map Fin.castSuccEmb) = _
      have hBm : #B ≤ m := by simpa using B.card_le_univ
      rw [BooleanFunction.pBiasedWeight_def, BooleanFunction.pBiasedWeight_def, hcard,
        Fintype.card_fin, Fintype.card_fin, show m + 1 - #B = (m - #B) + 1 by omega, pow_succ]
      ring
    have hmem : e (Sum.inl B) ∈ (ℒ : Set _) ↔ B ∈ (finTraceNotMemLast ℒ : Set _) := by
      simp [e, mem_finTraceNotMemLast]
    by_cases hB : B ∈ (finTraceNotMemLast ℒ : Set _)
    · rw [ite_eq_left (hmem.mpr hB), ite_eq_left hB, hW]
    · rw [ite_eq_right (mt hmem.mp hB), ite_eq_right hB, mul_zero]
  · refine sum_congr rfl fun B _ ↦ ?_
    have hnot : Fin.last m ∉ B.map Fin.castSuccEmb := by simp
    have hcard : #(insert (Fin.last m) (B.map Fin.castSuccEmb)) = #B + 1 := by
      rw [card_insert_of_notMem hnot, card_map]
    have hW : BooleanFunction.pBiasedWeight p (e (Sum.inr B)) =
        p * BooleanFunction.pBiasedWeight p B := by
      change BooleanFunction.pBiasedWeight p (insert (Fin.last m) (B.map Fin.castSuccEmb)) = _
      have hBm : #B ≤ m := by simpa using B.card_le_univ
      rw [BooleanFunction.pBiasedWeight_def, BooleanFunction.pBiasedWeight_def, hcard,
        Fintype.card_fin, Fintype.card_fin, show m + 1 - (#B + 1) = m - #B by omega, pow_succ]
      ring
    have hmem : e (Sum.inr B) ∈ (ℒ : Set _) ↔ B ∈ (finTraceMemLast ℒ : Set _) := by
      simp [e, mem_finTraceMemLast]
    by_cases hB : B ∈ (finTraceMemLast ℒ : Set _)
    · rw [ite_eq_left (hmem.mpr hB), ite_eq_left hB, hW]
    · rw [ite_eq_right (mt hmem.mp hB), ite_eq_right hB, mul_zero]

private lemma pBiasedMeasure_trace_upper {m : ℕ} (p : ℝ)
    {ℒ : Finset (Finset (Fin (m + 1)))} (hℒus : IsUpperSet (ℒ : Set (Finset (Fin (m + 1))))) :
    finTraceNotMemLast ℒ ⊆ finTraceMemLast ℒ ∧
      BooleanFunction.pBiasedMeasure p (ℒ : Set (Finset (Fin (m + 1)))) =
        BooleanFunction.pBiasedMeasure p (finTraceNotMemLast ℒ : Set (Finset (Fin m))) +
          p * BooleanFunction.pBiasedMeasure p
            ((finTraceMemLast ℒ \ finTraceNotMemLast ℒ : Finset (Finset (Fin m))) :
              Set (Finset (Fin m))) := by
  have hsub : finTraceNotMemLast ℒ ⊆ finTraceMemLast ℒ := by
    intro B hB
    rw [mem_finTraceNotMemLast] at hB
    rw [mem_finTraceMemLast]
    exact coe_isUpperSet_iff.mp hℒus hB (subset_insert _ _)
  refine ⟨hsub, ?_⟩
  have hsplit : BooleanFunction.pBiasedMeasure p (finTraceMemLast ℒ : Set (Finset (Fin m))) =
      BooleanFunction.pBiasedMeasure p (finTraceNotMemLast ℒ : Set (Finset (Fin m))) +
        BooleanFunction.pBiasedMeasure p
          ((finTraceMemLast ℒ \ finTraceNotMemLast ℒ : Finset (Finset (Fin m))) :
            Set (Finset (Fin m))) := by
    have hun := union_sdiff_of_subset hsub
    have heq := pBiasedMeasure_union_of_disjoint p (𝒜 := finTraceNotMemLast ℒ)
      (ℬ := finTraceMemLast ℒ \ finTraceNotMemLast ℒ) disjoint_sdiff_self_right
    rwa [hun] at heq
  rw [pBiasedMeasure_trace_split, hsplit]
  ring

private lemma isTIntersecting_union_trace_lift {m t : ℕ}
    {ℒ : Finset (Finset (Fin (m + 1)))} (hℒt : (ℒ : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    {I : Finset (Finset (Fin m))} (hID : I ⊆ finTraceMemLast ℒ \ finTraceNotMemLast ℒ)
    (hIt : (I : Set (Finset (Fin m))).IsTIntersecting t) :
    ((finTraceNotMemLast ℒ ∪ I : Finset (Finset (Fin m))) :
      Set (Finset (Fin m))).IsTIntersecting t := by
  have hL2t : (finTraceNotMemLast ℒ : Set (Finset (Fin m))).IsTIntersecting t := by
    intro B₁ hB₁ B₂ hB₂
    rw [mem_coe, mem_finTraceNotMemLast] at hB₁ hB₂
    have hinter := hℒt hB₁ hB₂
    rwa [← map_inter, card_map] at hinter
  have hcross : ∀ B₁ ∈ finTraceNotMemLast ℒ, ∀ B₂ ∈ I, t ≤ #(B₁ ∩ B₂) := by
    intro B₁ hB₁ B₂ hB₂
    rw [mem_finTraceNotMemLast] at hB₁
    have hB₂mem := (mem_sdiff.mp (hID hB₂)).1
    rw [mem_finTraceMemLast] at hB₂mem
    have hinter := hℒt hB₁ hB₂mem
    have heq : B₁.map Fin.castSuccEmb ∩ insert (Fin.last m) (B₂.map Fin.castSuccEmb) =
        (B₁ ∩ B₂).map Fin.castSuccEmb := by
      ext z; simp only [mem_inter, mem_insert, mem_map]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hza | ⟨b, hb, hfb⟩⟩
        · exact ((Fin.castSucc_ne_last a) hza).elim
        · exact ⟨a, ⟨ha, Fin.castSucc_injective _ hfb ▸ hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
        exact ⟨⟨a, ha1, rfl⟩, Or.inr ⟨a, ha2, rfl⟩⟩
    rwa [heq, card_map] at hinter
  intro B₁ hB₁ B₂ hB₂
  rw [coe_union, Set.mem_union] at hB₁ hB₂
  rcases hB₁ with h1 | h1 <;> rcases hB₂ with h2 | h2
  · exact hL2t h1 h2
  · exact hcross B₁ h1 B₂ h2
  · rw [inter_comm]; exact hcross B₂ h2 B₁ h1
  · exact hIt h1 h2

private lemma liftTrace_pBiasedMeasure_and_isTIntersecting {m t : ℕ} (p : ℝ)
    {ℬ : Finset (Finset (Fin m))} (hℬt : (ℬ : Set (Finset (Fin m))).IsTIntersecting t) :
    let 𝒜 : Finset (Finset (Fin (m + 1))) :=
      univ.filter fun A ↦
        (A.erase (Fin.last m)).preimage Fin.castSucc (Fin.castSucc_injective m).injOn ∈ ℬ
    (𝒜 : Set (Finset (Fin (m + 1)))).IsTIntersecting t ∧
      BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin (m + 1)))) =
        BooleanFunction.pBiasedMeasure p (ℬ : Set (Finset (Fin m))) := by
  intro 𝒜
  have hpre : ∀ B : Finset (Fin m),
      ((B.map Fin.castSuccEmb).erase (Fin.last m)).preimage
          Fin.castSucc (Fin.castSucc_injective m).injOn = B := by
    intro B; ext x; simp
  have hpre2 : ∀ B : Finset (Fin m),
      ((insert (Fin.last m) (B.map Fin.castSuccEmb)).erase (Fin.last m)).preimage
          Fin.castSucc (Fin.castSucc_injective m).injOn = B := by
    intro B; ext x; simp
  have ht2 : finTraceNotMemLast 𝒜 = ℬ := by
    ext B
    simp only [mem_finTraceNotMemLast, mem_filter, mem_univ, true_and, 𝒜]
    rw [hpre]
  have ht1 : finTraceMemLast 𝒜 = ℬ := by
    ext B
    simp only [mem_finTraceMemLast, mem_filter, mem_univ, true_and, 𝒜]
    rw [hpre2]
  refine ⟨?_, ?_⟩
  · intro A₁ hA₁ A₂ hA₂
    rw [mem_coe, mem_filter] at hA₁ hA₂
    have hinter := hℬt hA₁.2 hA₂.2
    have hsub : ((A₁.erase (Fin.last m)).preimage Fin.castSucc
          (Fin.castSucc_injective m).injOn ∩
        (A₂.erase (Fin.last m)).preimage Fin.castSucc
          (Fin.castSucc_injective m).injOn).map Fin.castSuccEmb ⊆ A₁ ∩ A₂ := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
      rw [mem_inter, mem_preimage, mem_preimage] at hx
      exact mem_inter.mpr ⟨mem_of_mem_erase hx.1, mem_of_mem_erase hx.2⟩
    have hcard := card_le_card hsub
    rw [card_map] at hcard
    exact hinter.trans hcard
  · rw [pBiasedMeasure_trace_split, ht2, ht1]
    ring

private lemma pBiasedMeasure_subfamily_le_of_max {m t : ℕ} {p : ℝ}
    {ℒ : Finset (Finset (Fin (m + 1)))}
    (hℒmax : ∀ 𝒜 : Finset (Finset (Fin (m + 1))),
      (𝒜 : Set (Finset (Fin (m + 1)))).IsTIntersecting t →
        BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin (m + 1)))) ≤
          BooleanFunction.pBiasedMeasure p (ℒ : Set (Finset (Fin (m + 1)))))
    (hℒt : (ℒ : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    (hℒus : IsUpperSet (ℒ : Set (Finset (Fin (m + 1)))))
    {I : Finset (Finset (Fin m))} (hID : I ⊆ finTraceMemLast ℒ \ finTraceNotMemLast ℒ)
    (hIt : (I : Set (Finset (Fin m))).IsTIntersecting t) :
    BooleanFunction.pBiasedMeasure p (I : Set (Finset (Fin m))) ≤
      p * BooleanFunction.pBiasedMeasure p
        ((finTraceMemLast ℒ \ finTraceNotMemLast ℒ : Finset (Finset (Fin m))) :
          Set (Finset (Fin m))) := by
  have htrace := pBiasedMeasure_trace_upper p hℒus
  have hL2I := isTIntersecting_union_trace_lift hℒt hID hIt
  obtain ⟨h𝒜t, h𝒜m⟩ := liftTrace_pBiasedMeasure_and_isTIntersecting p hL2I
  have hle := hℒmax _ h𝒜t
  rw [h𝒜m, htrace.2] at hle
  have hdisj : Disjoint (finTraceNotMemLast ℒ) I :=
    disjoint_sdiff_self_right.mono_right hID
  have hsplit := pBiasedMeasure_union_of_disjoint p hdisj
  linarith

private lemma inter_lt_imp_card_add_card_of_mem_diff {m t : ℕ}
    {ℒ : Finset (Finset (Fin (m + 1)))}
    (hℒt : (ℒ : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    (hlc : IsLeftCompressed ℒ)
    {B₁ B₂ : Finset (Fin m)} (hB₁ : B₁ ∈ finTraceMemLast ℒ \ finTraceNotMemLast ℒ)
    (hB₂ : B₂ ∈ finTraceMemLast ℒ \ finTraceNotMemLast ℒ)
    (hlt : #(B₁ ∩ B₂) < t) :
    B₁ ∪ B₂ = univ ∧ #(B₁ ∩ B₂) = t - 1 ∧ #B₁ + #B₂ = m + t - 1 := by
  have hB₁_1 := mem_finTraceMemLast.mp (mem_sdiff.mp hB₁).1
  have hB₂_1 := mem_finTraceMemLast.mp (mem_sdiff.mp hB₂).1
  have hinter := hℒt hB₁_1 hB₂_1
  have hnot_last : ∀ B : Finset (Fin m), Fin.last m ∉ B.map Fin.castSuccEmb := by simp
  have hinter_eq :
      insert (Fin.last m) (B₁.map Fin.castSuccEmb) ∩
          insert (Fin.last m) (B₂.map Fin.castSuccEmb) =
        insert (Fin.last m) ((B₁ ∩ B₂).map Fin.castSuccEmb) := by
    rw [← insert_inter_distrib, ← map_inter]
  rw [hinter_eq, card_insert_of_notMem (hnot_last _), card_map] at hinter
  have hinter_card : #(B₁ ∩ B₂) = t - 1 := by omega
  have hunion : B₁ ∪ B₂ = univ := by
    by_contra hne
    rw [Finset.eq_univ_iff_forall] at hne
    push Not at hne
    obtain ⟨y, hy⟩ := hne
    have hyB₁ : y ∉ B₁ := fun h ↦ hy (mem_union_left B₂ h)
    have hyB₂ : y ∉ B₂ := fun h ↦ hy (mem_union_right B₁ h)
    have hlt_y : Fin.castSucc y < Fin.last m := Fin.castSucc_lt_last y
    have hy_not : Fin.castSucc y ∉ insert (Fin.last m) (B₁.map Fin.castSuccEmb) := by
      simp only [mem_insert, mem_map, Fin.castSuccEmb_apply, not_or, not_exists, not_and]
      exact ⟨hlt_y.ne, fun x hx heq ↦ hyB₁ (Fin.castSucc_injective m heq ▸ hx)⟩
    have hshift := hlc.insert_erase_mem hlt_y hB₁_1 (mem_insert_self _ _) hy_not
    rw [erase_insert (hnot_last B₁)] at hshift
    have hinter2 := hℒt hshift hB₂_1
    have hinter2_eq :
        insert (Fin.castSucc y) (B₁.map Fin.castSuccEmb) ∩
            insert (Fin.last m) (B₂.map Fin.castSuccEmb) =
          (B₁ ∩ B₂).map Fin.castSuccEmb := by
      ext z; simp only [mem_inter, mem_insert, mem_map]
      constructor
      · rintro ⟨rfl | ⟨a, ha, rfl⟩, hz2 | ⟨b, hb, hfb⟩⟩
        · exact (hlt_y.ne hz2).elim
        · exact (hyB₂ (Fin.castSucc_injective m hfb ▸ hb)).elim
        · exact ((Fin.castSucc_lt_last a).ne hz2).elim
        · exact ⟨a, ⟨ha, Fin.castSucc_injective m hfb ▸ hb⟩, rfl⟩
      · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
        exact ⟨Or.inr ⟨a, ha1, rfl⟩, Or.inr ⟨a, ha2, rfl⟩⟩
    rw [hinter2_eq, card_map] at hinter2
    omega
  have hcu := card_union_add_card_inter B₁ B₂
  rw [hunion, card_univ, Fintype.card_fin, hinter_card] at hcu
  have ht1 : 1 ≤ m + t := by omega
  exact ⟨hunion, hinter_card, by omega⟩

private lemma pBiasedMeasure_pos_of_nonempty {m : ℕ} {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {ℬ : Finset (Finset (Fin m))} (hℬ : ℬ.Nonempty) :
    0 < BooleanFunction.pBiasedMeasure p (ℬ : Set (Finset (Fin m))) := by
  classical
  obtain ⟨B₀, hB₀⟩ := hℬ
  rw [BooleanFunction.pBiasedMeasure_def]
  refine Finset.sum_pos' (fun B _ ↦ ?_) ⟨B₀, mem_univ B₀, ?_⟩
  · by_cases hBD : B ∈ ℬ
    · rw [ite_eq_left (mem_coe.mpr hBD)]
      exact BooleanFunction.pBiasedWeight_nonneg ⟨hp0.le, hp1.le⟩ B
    · rw [ite_eq_right (mt mem_coe.mp hBD)]
  · rw [ite_eq_left (mem_coe.mpr hB₀)]
    exact BooleanFunction.pBiasedWeight_pos ⟨hp0, hp1⟩ B₀

private lemma not_nonempty_diff_of_one_or_odd {m t : ℕ} {p : ℝ}
    (ht : 1 ≤ t) (htn : t ≤ m) (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (hodd : t = 1 ∨ Odd ((m + 1) + t))
    {ℒ : Finset (Finset (Fin (m + 1)))}
    (hℒt : (ℒ : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    (hℒus : IsUpperSet (ℒ : Set (Finset (Fin (m + 1)))))
    (hlc : IsLeftCompressed ℒ)
    (hℒmax : ∀ 𝒜 : Finset (Finset (Fin (m + 1))),
      (𝒜 : Set (Finset (Fin (m + 1)))).IsTIntersecting t →
        BooleanFunction.pBiasedMeasure p (𝒜 : Set (Finset (Fin (m + 1)))) ≤
          BooleanFunction.pBiasedMeasure p (ℒ : Set (Finset (Fin (m + 1))))) :
    finTraceMemLast ℒ \ finTraceNotMemLast ℒ = ∅ := by
  classical
  set D := finTraceMemLast ℒ \ finTraceNotMemLast ℒ
  by_contra hDne
  have hDnon : D.Nonempty := ne_empty_iff_nonempty.mp hDne
  have hm_pos : 0 < m := by omega
  let P : Finset (Fin m) → Prop :=
    if t = 1 then fun B ↦ 2 * #B < m ∨ (2 * #B = m ∧ (⟨0, hm_pos⟩ : Fin m) ∉ B)
    else fun B ↦ 2 * #B < m + t - 1
  let D1 : Finset (Finset (Fin m)) := D.filter P
  let D2 : Finset (Finset (Fin m)) := D.filter fun B ↦ ¬ P B
  have hD1t : (D1 : Set (Finset (Fin m))).IsTIntersecting t := by
    intro B₁ hB₁ B₂ hB₂
    rw [mem_coe, mem_filter] at hB₁ hB₂
    by_contra! hlt
    obtain ⟨hun, _, hsum⟩ :=
      inter_lt_imp_card_add_card_of_mem_diff hℒt hlc hB₁.1 hB₂.1 hlt
    by_cases ht1 : t = 1
    · subst ht1
      simp only [P, ↓reduceIte] at hB₁ hB₂
      have hB1c : 2 * #B₁ = m := by omega
      have hB2c : 2 * #B₂ = m := by omega
      have hnot1 : (⟨0, hm_pos⟩ : Fin m) ∉ B₁ := (hB₁.2.resolve_left (by omega)).2
      have hnot2 : (⟨0, hm_pos⟩ : Fin m) ∉ B₂ := (hB₂.2.resolve_left (by omega)).2
      have h0in : (⟨0, hm_pos⟩ : Fin m) ∈ B₁ ∪ B₂ := hun ▸ mem_univ _
      exact (mem_union.mp h0in).elim hnot1 hnot2
    · simp only [P, ite_eq_right ht1] at hB₁ hB₂
      omega
  have hD2t : (D2 : Set (Finset (Fin m))).IsTIntersecting t := by
    intro B₁ hB₁ B₂ hB₂
    rw [mem_coe, mem_filter] at hB₁ hB₂
    by_contra! hlt
    obtain ⟨_, hinter, hsum⟩ :=
      inter_lt_imp_card_add_card_of_mem_diff hℒt hlc hB₁.1 hB₂.1 hlt
    by_cases ht1 : t = 1
    · subst ht1
      simp only [P, ↓reduceIte, not_or, not_lt, not_and, not_not] at hB₁ hB₂
      have hB1c : 2 * #B₁ = m := by omega
      have hB2c : 2 * #B₂ = m := by omega
      have h0in1 : (⟨0, hm_pos⟩ : Fin m) ∈ B₁ := hB₁.2.2 hB1c
      have h0in2 : (⟨0, hm_pos⟩ : Fin m) ∈ B₂ := hB₂.2.2 hB2c
      have h0in : (⟨0, hm_pos⟩ : Fin m) ∈ B₁ ∩ B₂ := mem_inter.mpr ⟨h0in1, h0in2⟩
      have hc0 : #(B₁ ∩ B₂) ≥ 1 := card_pos.mpr ⟨_, h0in⟩
      omega
    · have hodd' : Odd ((m + 1) + t) := hodd.resolve_left ht1
      simp only [P, ite_eq_right ht1, not_lt] at hB₁ hB₂
      obtain ⟨q, hq⟩ := hodd'
      omega
  have hsumD : BooleanFunction.pBiasedMeasure p (D1 : Set (Finset (Fin m))) +
      BooleanFunction.pBiasedMeasure p (D2 : Set (Finset (Fin m))) =
      BooleanFunction.pBiasedMeasure p (D : Set (Finset (Fin m))) := by
    have hun : D1 ∪ D2 = D := filter_union_filter_not_eq P D
    have hdisj : Disjoint D1 D2 := disjoint_filter_filter_not D D P
    rw [← pBiasedMeasure_union_of_disjoint p hdisj, hun]
  have h1 := pBiasedMeasure_subfamily_le_of_max hℒmax hℒt hℒus (filter_subset _ _) hD1t
  have h2 := pBiasedMeasure_subfamily_le_of_max hℒmax hℒt hℒus (filter_subset _ _) hD2t
  have hD_pos := pBiasedMeasure_pos_of_nonempty hp0 (by linarith) hDnon
  have hlin : BooleanFunction.pBiasedMeasure p (D : Set (Finset (Fin m))) ≤
      2 * p * BooleanFunction.pBiasedMeasure p (D : Set (Finset (Fin m))) := by linarith
  nlinarith

private lemma split_even_trace_ineq {m t r : ℕ} (ht : 2 ≤ t) (hm : m = t + 2 * r - 1)
    (hr : 1 ≤ r) (q : ℝ)
    {ℒ : Finset (Finset (Fin (m + 1)))}
    (hℒt : (ℒ : Set (Finset (Fin (m + 1)))).IsTIntersecting t)
    (hℒus : IsUpperSet (ℒ : Set (Finset (Fin (m + 1)))))
    (hlc : IsLeftCompressed ℒ)
    (hℒmax : ∀ 𝒜 : Finset (Finset (Fin (m + 1))),
      (𝒜 : Set (Finset (Fin (m + 1)))).IsTIntersecting t →
        BooleanFunction.pBiasedMeasure q (𝒜 : Set (Finset (Fin (m + 1)))) ≤
          BooleanFunction.pBiasedMeasure q (ℒ : Set (Finset (Fin (m + 1))))) :
    let D := finTraceMemLast ℒ \ finTraceNotMemLast ℒ
    let c := t + r - 1
    let Dlt := D.filter fun B ↦ #B < c
    let Dgt := D.filter fun B ↦ c < #B
    let Deq := D.filter fun B ↦ #B = c
    (∀ x : Fin m,
      ((Dlt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
        Set (Finset (Fin m))).IsTIntersecting t ∧
      ((Dgt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
        Set (Finset (Fin m))).IsTIntersecting t) ∧
    ((m : ℝ) * BooleanFunction.pBiasedMeasure q
          ((Dlt ∪ Dgt : Finset (Finset (Fin m))) : Set (Finset (Fin m))) +
        (2 * (r : ℝ)) * BooleanFunction.pBiasedMeasure q (Deq : Set (Finset (Fin m))) ≤
      2 * (m : ℝ) * q * BooleanFunction.pBiasedMeasure q (D : Set (Finset (Fin m)))) ∧
    BooleanFunction.pBiasedMeasure q
          ((Dlt ∪ Dgt : Finset (Finset (Fin m))) : Set (Finset (Fin m))) +
        BooleanFunction.pBiasedMeasure q (Deq : Set (Finset (Fin m))) =
      BooleanFunction.pBiasedMeasure q (D : Set (Finset (Fin m))) := by
  classical
  intro D c Dlt Dgt Deq
  have hI : ∀ x : Fin m,
      ((Dlt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
        Set (Finset (Fin m))).IsTIntersecting t ∧
      ((Dgt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
        Set (Finset (Fin m))).IsTIntersecting t := by
    intro x
    constructor <;> intro B₁ hB₁ B₂ hB₂ <;>
    · simp only [Dlt, Dgt, Deq, mem_coe, mem_union, mem_filter] at hB₁ hB₂
      have hB₁D : B₁ ∈ D := by rcases hB₁ with h | h; exact h.1; exact h.1.1
      have hB₂D : B₂ ∈ D := by rcases hB₂ with h | h; exact h.1; exact h.1.1
      by_contra! hlt
      obtain ⟨hun, _, hsum⟩ :=
        inter_lt_imp_card_add_card_of_mem_diff hℒt hlc hB₁D hB₂D hlt
      rcases hB₁ with ⟨_, h1⟩ | ⟨⟨_, h1⟩, hx1⟩ <;> rcases hB₂ with ⟨_, h2⟩ | ⟨⟨_, h2⟩, hx2⟩
      · omega
      · omega
      · omega
      · have hxin : x ∈ B₁ ∪ B₂ := hun ▸ mem_univ _
        exact (mem_union.mp hxin).elim hx1 hx2
  have hsumD : BooleanFunction.pBiasedMeasure q
        ((Dlt ∪ Dgt : Finset (Finset (Fin m))) : Set (Finset (Fin m))) +
      BooleanFunction.pBiasedMeasure q (Deq : Set (Finset (Fin m))) =
      BooleanFunction.pBiasedMeasure q (D : Set (Finset (Fin m))) := by
    have hun : (Dlt ∪ Dgt) ∪ Deq = D := by
      ext B; simp only [Dlt, Dgt, Deq, mem_union, mem_filter]
      constructor
      · rintro ((h | h) | h) <;> exact h.1
      · intro hBD
        rcases lt_trichotomy #B c with hlt | heq | hgt
        · exact Or.inl (Or.inl ⟨hBD, hlt⟩)
        · exact Or.inr ⟨hBD, heq⟩
        · exact Or.inl (Or.inr ⟨hBD, hgt⟩)
    have hdisj : Disjoint (Dlt ∪ Dgt) Deq := by
      rw [disjoint_left]; intro B h1 h2
      simp only [Dlt, Dgt, Deq, mem_union, mem_filter] at h1 h2
      rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
    rw [← pBiasedMeasure_union_of_disjoint q hdisj, hun]
  have hpart_I : ∀ x : Fin m,
      BooleanFunction.pBiasedMeasure q
          ((Dlt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
            Set (Finset (Fin m))) +
        BooleanFunction.pBiasedMeasure q
          ((Dgt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
            Set (Finset (Fin m))) =
      BooleanFunction.pBiasedMeasure q
          ((Dlt ∪ Dgt : Finset (Finset (Fin m))) : Set (Finset (Fin m))) +
        2 * BooleanFunction.pBiasedMeasure q
          ((Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
            Set (Finset (Fin m))) := by
    intro x
    have hdisj1 : Disjoint Dlt (Deq.filter (fun B ↦ x ∉ B)) := by
      rw [disjoint_left]; intro B h1 h2; simp only [Dlt, Deq, mem_filter] at h1 h2; omega
    have hdisj2 : Disjoint Dgt (Deq.filter (fun B ↦ x ∉ B)) := by
      rw [disjoint_left]; intro B h1 h2; simp only [Dgt, Deq, mem_filter] at h1 h2; omega
    have hdisj3 : Disjoint Dlt Dgt := by
      rw [disjoint_left]; intro B h1 h2; simp only [Dlt, Dgt, mem_filter] at h1 h2; omega
    rw [pBiasedMeasure_union_of_disjoint q hdisj1, pBiasedMeasure_union_of_disjoint q hdisj2,
      pBiasedMeasure_union_of_disjoint q hdisj3]
    ring
  have hsum_Deq :
      ∑ x : Fin m,
        BooleanFunction.pBiasedMeasure q
          ((Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
            Set (Finset (Fin m))) =
      (r : ℝ) * BooleanFunction.pBiasedMeasure q (Deq : Set (Finset (Fin m))) := by
    simp only [BooleanFunction.pBiasedMeasure_def]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine sum_congr rfl fun B _ ↦ ?_
    by_cases hB : B ∈ Deq
    · have hBc : #B = c := (mem_filter.mp hB).2
      have hnot_cnt : #(univ.filter fun x : Fin m ↦ x ∉ B) = r := by
        have hcomp : (univ.filter fun x : Fin m ↦ x ∉ B) = Bᶜ := by ext x; simp
        rw [hcomp, card_compl, Fintype.card_fin]
        omega
      simp only [mem_coe, mem_filter, hB, true_and, ↓reduceIte]
      have hite : ∑ x : Fin m,
          (if x ∉ B then BooleanFunction.pBiasedWeight q B else 0) =
          (#(univ.filter fun x : Fin m ↦ x ∉ B) : ℝ) * BooleanFunction.pBiasedWeight q B := by
        rw [← sum_filter, sum_const, nsmul_eq_mul]
      rw [hite, hnot_cnt]
    · simp only [mem_coe, mem_filter, hB, false_and, ↓reduceIte, sum_const_zero, mul_zero]
  have hbound :
      (m : ℝ) * BooleanFunction.pBiasedMeasure q
            ((Dlt ∪ Dgt : Finset (Finset (Fin m))) : Set (Finset (Fin m))) +
          (2 * (r : ℝ)) * BooleanFunction.pBiasedMeasure q (Deq : Set (Finset (Fin m))) ≤
        2 * (m : ℝ) * q * BooleanFunction.pBiasedMeasure q (D : Set (Finset (Fin m))) := by
    have hsum_x : ∑ x : Fin m,
        (BooleanFunction.pBiasedMeasure q
            ((Dlt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
              Set (Finset (Fin m))) +
          BooleanFunction.pBiasedMeasure q
            ((Dgt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
              Set (Finset (Fin m)))) ≤
        ∑ _x : Fin m, 2 * (q * BooleanFunction.pBiasedMeasure q (D : Set (Finset (Fin m)))) := by
      refine sum_le_sum fun x _ ↦ ?_
      have h1 := pBiasedMeasure_subfamily_le_of_max hℒmax hℒt hℒus
        (union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _)))
        (hI x).1
      have h2 := pBiasedMeasure_subfamily_le_of_max hℒmax hℒt hℒus
        (union_subset (filter_subset _ _) ((filter_subset _ _).trans (filter_subset _ _)))
        (hI x).2
      linarith
    have hlhs : ∑ x : Fin m,
        (BooleanFunction.pBiasedMeasure q
            ((Dlt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
              Set (Finset (Fin m))) +
          BooleanFunction.pBiasedMeasure q
            ((Dgt ∪ Deq.filter (fun B ↦ x ∉ B) : Finset (Finset (Fin m))) :
              Set (Finset (Fin m)))) =
        (m : ℝ) * BooleanFunction.pBiasedMeasure q
            ((Dlt ∪ Dgt : Finset (Finset (Fin m))) : Set (Finset (Fin m))) +
          (2 * (r : ℝ)) * BooleanFunction.pBiasedMeasure q (Deq : Set (Finset (Fin m))) := by
      simp_rw [hpart_I]
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        ← Finset.mul_sum, hsum_Deq]
      ring
    have hrhs : ∑ _x : Fin m,
          2 * (q * BooleanFunction.pBiasedMeasure q (D : Set (Finset (Fin m)))) =
        2 * (m : ℝ) * q * BooleanFunction.pBiasedMeasure q (D : Set (Finset (Fin m))) := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    linarith
  exact ⟨hI, hbound, hsumD⟩

private lemma ratio_mono_transfer {n k₀ : ℕ} {p₀ p : ℝ} (hk0 : k₀ ≤ n)
    (hp₀ : 0 < p₀) (hp₀1 : p₀ < 1) (hp0 : p₀ ≤ p) (hp1 : p < 1)
    {ℱ 𝒦 : Finset (Finset (Fin n))}
    (h𝒦_mem : ∀ A : Finset (Fin n), A ∈ 𝒦 ↔ k₀ ≤ #A)
    (hbound : BooleanFunction.pBiasedMeasure p₀ (ℱ : Set (Finset (Fin n))) ≤
      BooleanFunction.pBiasedMeasure p₀ (𝒦 : Set (Finset (Fin n)))) :
    BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset (Fin n))) ≤
      BooleanFunction.pBiasedMeasure p (𝒦 : Set (Finset (Fin n))) := by
  classical
  let α : ℝ := p / p₀
  let β : ℝ := (1 - p) / (1 - p₀)
  have hα_ge : 1 ≤ α := (one_le_div hp₀).mpr hp0
  have hβ_nonneg : 0 ≤ β := div_nonneg (sub_nonneg.mpr hp1.le) (sub_pos.mpr hp₀1).le
  have hβ_le : β ≤ 1 := (div_le_one (sub_pos.mpr hp₀1)).mpr (by linarith)
  have hC0 : 0 ≤ α ^ k₀ * β ^ (n - k₀) :=
    mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hβ_nonneg _)
  have hscale_mono : ∀ {a b : ℕ}, a ≤ b → b ≤ n →
      α ^ a * β ^ (n - a) ≤ α ^ b * β ^ (n - b) := by
    intro a b hab hbn
    have hpowα : α ^ a ≤ α ^ b := pow_le_pow_right₀ hα_ge hab
    have hpowβ : β ^ (n - a) ≤ β ^ (n - b) :=
      pow_le_pow_of_le_one hβ_nonneg hβ_le (by omega)
    exact mul_le_mul hpowα hpowβ (pow_nonneg hβ_nonneg _) (pow_nonneg (by linarith) _)
  have hW_factor : ∀ A : Finset (Fin n),
      BooleanFunction.pBiasedWeight p A =
        BooleanFunction.pBiasedWeight p₀ A * (α ^ #A * β ^ (n - #A)) := by
    intro A
    rw [BooleanFunction.pBiasedWeight_def, BooleanFunction.pBiasedWeight_def, Fintype.card_fin]
    have hp₀_ne : p₀ ≠ 0 := hp₀.ne'
    have h1p₀_ne : 1 - p₀ ≠ 0 := (sub_pos.mpr hp₀1).ne'
    simp only [α, β, div_pow]
    field_simp [hp₀_ne, h1p₀_ne]
  have hW_pos0 : ∀ A : Finset (Fin n), 0 ≤ BooleanFunction.pBiasedWeight p₀ A :=
    BooleanFunction.pBiasedWeight_nonneg ⟨hp₀.le, hp₀1.le⟩
  set C : ℝ := α ^ k₀ * β ^ (n - k₀)
  have hdiff_F := pBiasedMeasure_sub_eq_sdiff p ℱ 𝒦
  have hdiff_0 := pBiasedMeasure_sub_eq_sdiff p₀ ℱ 𝒦
  have hle_left : BooleanFunction.pBiasedMeasure p
        ((ℱ \ 𝒦 : Finset (Finset (Fin n))) : Set (Finset (Fin n))) ≤
      C * BooleanFunction.pBiasedMeasure p₀
        ((ℱ \ 𝒦 : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def, Finset.mul_sum]
    refine sum_le_sum fun A _ ↦ ?_
    by_cases hA : A ∈ ℱ \ 𝒦
    · have hkA : #A ≤ k₀ := by
        have hnot : ¬ k₀ ≤ #A := mt (h𝒦_mem A).mpr (mem_sdiff.mp hA).2
        omega
      rw [ite_eq_left (mem_coe.mpr hA), ite_eq_left (mem_coe.mpr hA), hW_factor A]
      calc BooleanFunction.pBiasedWeight p₀ A * (α ^ #A * β ^ (n - #A))
          ≤ BooleanFunction.pBiasedWeight p₀ A * C :=
            mul_le_mul_of_nonneg_left (hscale_mono hkA hk0) (hW_pos0 A)
        _ = C * BooleanFunction.pBiasedWeight p₀ A := mul_comm _ _
    · rw [ite_eq_right (mt mem_coe.mp hA), ite_eq_right (mt mem_coe.mp hA), mul_zero]
  have hle_right : C * BooleanFunction.pBiasedMeasure p₀
        ((𝒦 \ ℱ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) ≤
      BooleanFunction.pBiasedMeasure p
        ((𝒦 \ ℱ : Finset (Finset (Fin n))) : Set (Finset (Fin n))) := by
    rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def, Finset.mul_sum]
    refine sum_le_sum fun A _ ↦ ?_
    by_cases hA : A ∈ 𝒦 \ ℱ
    · have hkA : k₀ ≤ #A := (h𝒦_mem A).mp (mem_sdiff.mp hA).1
      rw [ite_eq_left (mem_coe.mpr hA), ite_eq_left (mem_coe.mpr hA), hW_factor A]
      calc C * BooleanFunction.pBiasedWeight p₀ A
          = BooleanFunction.pBiasedWeight p₀ A * C := mul_comm _ _
        _ ≤ BooleanFunction.pBiasedWeight p₀ A * (α ^ #A * β ^ (n - #A)) :=
            mul_le_mul_of_nonneg_left
              (hscale_mono hkA (by simpa using A.card_le_univ)) (hW_pos0 A)
    · rw [ite_eq_right (mt mem_coe.mp hA), ite_eq_right (mt mem_coe.mp hA), mul_zero]
  have hsub0 : BooleanFunction.pBiasedMeasure p₀ (ℱ : Set (Finset (Fin n))) -
      BooleanFunction.pBiasedMeasure p₀ (𝒦 : Set (Finset (Fin n))) ≤ 0 :=
    sub_nonpos.mpr hbound
  have hmul : C * (BooleanFunction.pBiasedMeasure p₀ (ℱ : Set (Finset (Fin n))) -
      BooleanFunction.pBiasedMeasure p₀ (𝒦 : Set (Finset (Fin n)))) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hC0 hsub0
  rw [hdiff_0, mul_sub] at hmul
  linarith

private lemma trace_notMemLast_isTIntersecting {m t : ℕ}
    {ℒ : Finset (Finset (Fin (m + 1)))}
    (hℒt : (ℒ : Set (Finset (Fin (m + 1)))).IsTIntersecting t) :
    (finTraceNotMemLast ℒ : Set (Finset (Fin m))).IsTIntersecting t := by
  intro B₁ hB₁ B₂ hB₂
  rw [mem_coe, mem_finTraceNotMemLast] at hB₁ hB₂
  have hinter := hℒt hB₁ hB₂
  rwa [← map_inter, card_map] at hinter

private lemma filmus_regime_small_p {m t : ℕ} {p : ℝ}
    (ht : 1 ≤ t) (htm : t ≤ m) (hp0 : 0 < p) (hp_half : p < 1 / 2)
    (ih_m : ∀ {t' : ℕ} {p' : ℝ}, 0 ≤ p' → p' ≤ 1 →
      ∀ {ℱ' : Finset (Finset (Fin m))}, (ℱ' : Set (Finset (Fin m))).IsTIntersecting t' →
        BooleanFunction.pBiasedMeasure p' (ℱ' : Set (Finset (Fin m))) ≤
          weightedTInterMax m t' p')
    {ℱ : Finset (Finset (Fin (m + 1)))}
    (hℱ : (ℱ : Set (Finset (Fin (m + 1)))).IsTIntersecting t) :
    BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset (Fin (m + 1)))) ≤
      weightedTInterMax (m + 1) t p := by
  have hp1 : p ≤ 1 := by linarith
  have hmono_wt : ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
      weightedTInterMax m t q ≤ weightedTInterMax (m + 1) t q := fun q hq0 hq1 ↦
    weightedTInterMax_mono_left hq0 hq1 (Nat.le_succ m)
  by_cases hodd : t = 1 ∨ Odd ((m + 1) + t)
  · obtain ⟨ℒ, hℒt, hℒus, hlc, hℒmax⟩ :=
      exists_max_isTIntersecting_isUpperSet_isLeftCompressed (m + 1) t hp0.le hp1
    have hD_empty :=
      not_nonempty_diff_of_one_or_odd ht htm hp0 hp_half hodd hℒt hℒus hlc hℒmax
    have hsplit := (pBiasedMeasure_trace_upper p hℒus).2
    rw [hD_empty, coe_empty, BooleanFunction.pBiasedMeasure_empty, mul_zero, add_zero] at hsplit
    have hL2 := ih_m hp0.le hp1 (trace_notMemLast_isTIntersecting hℒt)
    exact (hℒmax ℱ hℱ).trans (hsplit.le.trans (hL2.trans (hmono_wt p hp0.le hp1)))
  · push Not at hodd
    have ht2 : 2 ≤ t := by omega
    have heven : Even ((m + 1) + t) := hodd.2
    obtain ⟨k, hk⟩ := heven
    have hr1 : 1 ≤ (m + 1 - t) / 2 := by omega
    set r := (m + 1 - t) / 2
    have hm_eq : m = t + 2 * r - 1 := by omega
    have hm_pos : 0 < m := by omega
    have h2r_lt : 2 * r < m := by omega
    by_cases hp_lt : p < (r : ℝ) / (m : ℝ)
    · obtain ⟨ℒ, hℒt, hℒus, hlc, hℒmax⟩ :=
        exists_max_isTIntersecting_isUpperSet_isLeftCompressed (m + 1) t hp0.le hp1
      set D := finTraceMemLast ℒ \ finTraceNotMemLast ℒ
      by_cases hD_empty : D = ∅
      · have hsplit := (pBiasedMeasure_trace_upper p hℒus).2
        change BooleanFunction.pBiasedMeasure p (ℒ : Set (Finset (Fin (m + 1)))) =
            BooleanFunction.pBiasedMeasure p (finTraceNotMemLast ℒ : Set (Finset (Fin m))) +
              p * BooleanFunction.pBiasedMeasure p (D : Set (Finset (Fin m))) at hsplit
        rw [hD_empty, coe_empty, BooleanFunction.pBiasedMeasure_empty, mul_zero, add_zero] at hsplit
        have hL2 := ih_m hp0.le hp1 (trace_notMemLast_isTIntersecting hℒt)
        exact (hℒmax ℱ hℱ).trans (hsplit.le.trans (hL2.trans (hmono_wt p hp0.le hp1)))
      · obtain ⟨_, hbound, hsumD⟩ :=
          split_even_trace_ineq ht2 hm_eq hr1 p hℒt hℒus hlc hℒmax
        set c := t + r - 1
        set Dlt := D.filter fun B ↦ #B < c
        set Dgt := D.filter fun B ↦ c < #B
        set Deq := D.filter fun B ↦ #B = c
        have hlt_2mp : 2 * (m : ℝ) * p < 2 * (r : ℝ) := by
          have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
          have := (lt_div_iff₀ hm_posR).mp hp_lt
          linarith
        have hlt_2r_m : 2 * (r : ℝ) < m := by exact_mod_cast h2r_lt
        by_cases hDeq : Deq = ∅
        · have hDne : (Dlt ∪ Dgt).Nonempty := by
            by_contra hne
            rw [not_nonempty_iff_eq_empty] at hne
            have hDpos := pBiasedMeasure_pos_of_nonempty hp0 (by linarith)
              (ne_empty_iff_nonempty.mp hD_empty)
            rw [← hsumD, hne, hDeq, coe_empty, BooleanFunction.pBiasedMeasure_empty, add_zero]
              at hDpos
            linarith
          have hpos_lr := pBiasedMeasure_pos_of_nonempty hp0 (by linarith) hDne
          rw [hDeq, coe_empty, BooleanFunction.pBiasedMeasure_empty, mul_zero, add_zero]
            at hbound
          rw [hDeq, coe_empty, BooleanFunction.pBiasedMeasure_empty, add_zero] at hsumD
          rw [← hsumD] at hbound
          nlinarith
        · have hpos_eq := pBiasedMeasure_pos_of_nonempty hp0 (by linarith)
            (ne_empty_iff_nonempty.mp hDeq)
          have hnonneg_lr :
              0 ≤ BooleanFunction.pBiasedMeasure p
                ((Dlt ∪ Dgt : Finset (Finset (Fin m))) : Set (Finset (Fin m))) :=
            BooleanFunction.pBiasedMeasure_nonneg ⟨hp0.le, hp1⟩ _
          rw [← hsumD] at hbound
          nlinarith
    · push Not at hp_lt
      set p₀ : ℝ := (r : ℝ) / (m : ℝ)
      have hp₀_pos : 0 < p₀ := by positivity
      have hp₀_half : p₀ < 1 / 2 := by
        have hm_posR : (0 : ℝ) < m := by exact_mod_cast hm_pos
        rw [div_lt_div_iff₀ hm_posR (by norm_num)]
        have : (2 * (r : ℝ)) < m := by exact_mod_cast h2r_lt
        linarith
      have hp₀_1 : p₀ ≤ 1 := by linarith
      obtain ⟨ℒ₀, hℒ₀t, hℒ₀us, hlc₀, hℒ₀max⟩ :=
        exists_max_isTIntersecting_isUpperSet_isLeftCompressed (m + 1) t hp₀_pos.le hp₀_1
      set D₀ := finTraceMemLast ℒ₀ \ finTraceNotMemLast ℒ₀
      set c := t + r - 1
      set Dlt₀ := D₀.filter fun B ↦ #B < c
      set Dgt₀ := D₀.filter fun B ↦ c < #B
      set Deq₀ := D₀.filter fun B ↦ #B = c
      obtain ⟨hI₀, hbound₀, hsumD₀⟩ :=
        split_even_trace_ineq ht2 hm_eq hr1 p₀ hℒ₀t hℒ₀us hlc₀ hℒ₀max
      have hm_neR : (m : ℝ) ≠ 0 := by positivity
      have h2mp₀ : 2 * (m : ℝ) * p₀ = 2 * (r : ℝ) := by
        dsimp [p₀]; field_simp [hm_neR]
      have hlr_le0 : ((m : ℝ) - 2 * r) *
          BooleanFunction.pBiasedMeasure p₀
            ((Dlt₀ ∪ Dgt₀ : Finset (Finset (Fin m))) : Set (Finset (Fin m))) ≤ 0 := by
        rw [← hsumD₀, h2mp₀] at hbound₀
        linarith
      have hm_sub_pos : (0 : ℝ) < (m : ℝ) - 2 * r := by
        have : (2 * (r : ℝ)) < m := by exact_mod_cast h2r_lt
        linarith
      have hlr_empty : Dlt₀ ∪ Dgt₀ = ∅ := by
        by_contra hne
        have hpos_lr := pBiasedMeasure_pos_of_nonempty hp₀_pos (by linarith)
          (ne_empty_iff_nonempty.mp hne)
        nlinarith
      have hDlt_empty : Dlt₀ = ∅ := subset_empty.mp (subset_union_left.trans hlr_empty.le)
      have hDgt_empty : Dgt₀ = ∅ := subset_empty.mp (subset_union_right.trans hlr_empty.le)
      have hDeq_eq : Deq₀ = D₀ := by
        ext B
        simp only [Deq₀, mem_filter, and_iff_left_iff_imp]
        intro hBD
        rcases lt_trichotomy #B c with hlt | heq | hgt
        · have hmem : B ∈ Dlt₀ := mem_filter.mpr ⟨hBD, hlt⟩
          exact absurd (hDlt_empty ▸ hmem) (notMem_empty _)
        · exact heq
        · have hmem : B ∈ Dgt₀ := mem_filter.mpr ⟨hBD, hgt⟩
          exact absurd (hDgt_empty ▸ hmem) (notMem_empty _)
      have hℒ₀_le_m : BooleanFunction.pBiasedMeasure p₀ (ℒ₀ : Set (Finset (Fin (m + 1)))) ≤
          weightedTInterMax m t p₀ := by
        have hsplit₀ := (pBiasedMeasure_trace_upper p₀ hℒ₀us).2
        change BooleanFunction.pBiasedMeasure p₀ (ℒ₀ : Set (Finset (Fin (m + 1)))) =
            BooleanFunction.pBiasedMeasure p₀ (finTraceNotMemLast ℒ₀ : Set (Finset (Fin m))) +
              p₀ * BooleanFunction.pBiasedMeasure p₀ (D₀ : Set (Finset (Fin m))) at hsplit₀
        by_cases hD₀_empty : D₀ = ∅
        · rw [hD₀_empty, coe_empty, BooleanFunction.pBiasedMeasure_empty, mul_zero, add_zero]
            at hsplit₀
          rw [hsplit₀]
          exact ih_m hp₀_pos.le hp₀_1 (trace_notMemLast_isTIntersecting hℒ₀t)
        · let x₀ : Fin m := ⟨0, hm_pos⟩
          let I₀ : Fin m → Finset (Finset (Fin m)) := fun x ↦ Deq₀.filter fun B ↦ x ∉ B
          have hIx_le : ∀ x : Fin m,
              BooleanFunction.pBiasedMeasure p₀ (I₀ x : Set (Finset (Fin m))) ≤
                p₀ * BooleanFunction.pBiasedMeasure p₀ (D₀ : Set (Finset (Fin m))) := by
            intro x
            have hIeq : Dlt₀ ∪ I₀ x = I₀ x := by rw [hDlt_empty, empty_union]
            have hIx_t := (hI₀ x).1
            rw [hIeq] at hIx_t
            exact pBiasedMeasure_subfamily_le_of_max hℒ₀max hℒ₀t hℒ₀us
              ((filter_subset _ _).trans (filter_subset _ _)) hIx_t
          have hsum_eq :
              ∑ x : Fin m, BooleanFunction.pBiasedMeasure p₀ (I₀ x : Set (Finset (Fin m))) =
                ∑ _x : Fin m,
                  (p₀ * BooleanFunction.pBiasedMeasure p₀ (D₀ : Set (Finset (Fin m)))) := by
            have hsum_I :
                ∑ x : Fin m, BooleanFunction.pBiasedMeasure p₀ (I₀ x : Set (Finset (Fin m))) =
                  (r : ℝ) * BooleanFunction.pBiasedMeasure p₀ (D₀ : Set (Finset (Fin m))) := by
              simp only [I₀, hDeq_eq, BooleanFunction.pBiasedMeasure_def]
              rw [Finset.sum_comm, Finset.mul_sum]
              refine sum_congr rfl fun B _ ↦ ?_
              by_cases hB : B ∈ D₀
              · have hmem : B ∈ Deq₀ := hDeq_eq.symm ▸ hB
                have hBc : #B = c := (mem_filter.mp hmem).2
                have hnot_cnt : #(univ.filter fun x : Fin m ↦ x ∉ B) = r := by
                  have hcomp : (univ.filter fun x : Fin m ↦ x ∉ B) = Bᶜ := by ext x; simp
                  rw [hcomp, card_compl, Fintype.card_fin]
                  omega
                simp only [mem_coe, mem_filter, hB, true_and, ↓reduceIte]
                have hite : ∑ x : Fin m,
                    (if x ∉ B then BooleanFunction.pBiasedWeight p₀ B else 0) =
                    (#(univ.filter fun x : Fin m ↦ x ∉ B) : ℝ) *
                      BooleanFunction.pBiasedWeight p₀ B := by
                  rw [← sum_filter, sum_const, nsmul_eq_mul]
                rw [hite, hnot_cnt]
              · simp only [mem_coe, mem_filter, hB, false_and, ↓reduceIte, sum_const_zero, mul_zero]
            rw [hsum_I, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            dsimp [p₀]; field_simp [hm_neR]
          have hall_eq :=
            (Finset.sum_eq_sum_iff_of_le (s := (univ : Finset (Fin m)))
              fun x _ ↦ hIx_le x).mp hsum_eq x₀ (mem_univ x₀)
          have hI₀t :
              ((I₀ x₀ : Finset (Finset (Fin m))) : Set (Finset (Fin m))).IsTIntersecting t := by
            have hIeq : Dlt₀ ∪ I₀ x₀ = I₀ x₀ := by rw [hDlt_empty, empty_union]
            have hIx_t := (hI₀ x₀).1
            rwa [hIeq] at hIx_t
          have hI₀sub : I₀ x₀ ⊆ D₀ := (filter_subset _ _).trans (filter_subset _ _)
          have hL2I := isTIntersecting_union_trace_lift hℒ₀t hI₀sub hI₀t
          have hdisj_LI : Disjoint (finTraceNotMemLast ℒ₀) (I₀ x₀) :=
            disjoint_sdiff_self_right.mono_right hI₀sub
          have hsum_LI := pBiasedMeasure_union_of_disjoint p₀ hdisj_LI
          rw [hsplit₀, ← hall_eq, ← hsum_LI]
          exact ih_m hp₀_pos.le hp₀_1 hL2I
      have hwt_p0 : weightedTInterMax (m + 1) t p₀ = akMeasure t r p₀ := by
        refine weightedTInterMax_eq_akMeasure_of_le ht hp₀_pos.le hp₀_1 (by omega)
          (Or.inr ?_) (fun h ↦ by omega)
        rw [show (t : ℝ) + 2 * r - 1 = m by
          have : m + 1 = t + 2 * r := by omega
          have hcast : ((m : ℝ) + 1) = (t : ℝ) + 2 * r := by exact_mod_cast this
          linarith]
      have hℱ_p₀ : BooleanFunction.pBiasedMeasure p₀ (ℱ : Set (Finset (Fin (m + 1)))) ≤
          BooleanFunction.pBiasedMeasure p₀
            (akFamily (m + 1) t r : Set (Finset (Fin (m + 1)))) := by
        rw [pBiasedMeasure_akFamily_eq_akMeasure (by omega), ← hwt_p0]
        exact (hℒ₀max ℱ hℱ).trans (hℒ₀_le_m.trans (hmono_wt p₀ hp₀_pos.le hp₀_1))
      have h𝒦_mem : ∀ A : Finset (Fin (m + 1)), A ∈ akFamily (m + 1) t r ↔ t + r ≤ #A := by
        intro A
        rw [mem_akFamily, finInitialSegment_eq_univ (by omega : m + 1 ≤ t + 2 * r), inter_univ]
      have htransfer := ratio_mono_transfer (k₀ := t + r) (by omega) hp₀_pos (by linarith) hp_lt
        (by linarith) h𝒦_mem hℱ_p₀
      rw [pBiasedMeasure_akFamily_eq_akMeasure (by omega)] at htransfer
      exact htransfer.trans (akMeasure_le_weightedTInterMax p (by omega))

/-- **Filmus's Complete Weighted $t$-Intersection Theorem** on `Fin n`: for every `p ∈ [0, 1]`
and every `t`-intersecting family `ℱ : Finset (Finset (Fin n))`,
`BooleanFunction.pBiasedMeasure p (ℱ : Set _) ≤ weightedTInterMax n t p`. -/
theorem pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting_fin
    {n t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ℱ : Finset (Finset (Fin n))} (hℱ : (ℱ : Set (Finset (Fin n))).IsTIntersecting t) :
    BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset (Fin n))) ≤ weightedTInterMax n t p := by
  have hall : ∀ k : ℕ, ∀ t' : ℕ, ∀ p' : ℝ, 0 ≤ p' → p' ≤ 1 →
      ∀ ℱ' : Finset (Finset (Fin k)), (ℱ' : Set (Finset (Fin k))).IsTIntersecting t' →
        BooleanFunction.pBiasedMeasure p' (ℱ' : Set (Finset (Fin k))) ≤
          weightedTInterMax k t' p' := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro t' p' hp0' hp1' ℱ' hℱ'
      rcases Nat.eq_zero_or_pos t' with rfl | ht'
      · rw [weightedTInterMax_zero_right k hp0' hp1']
        exact BooleanFunction.pBiasedMeasure_le_one ⟨hp0', hp1'⟩ _
      · by_cases hlt : k < t'
        · have hzero : ℱ' = ∅ := by
            rw [eq_empty_iff_forall_notMem]
            intro A hA
            have hinter := hℱ' hA hA
            rw [inter_self] at hinter
            have hle := A.card_le_univ
            rw [Fintype.card_fin] at hle
            omega
          rw [hzero, coe_empty, BooleanFunction.pBiasedMeasure_empty, weightedTInterMax_of_lt hlt]
        · have htk : t' ≤ k := by omega
          by_cases hp_half : 1 / 2 ≤ p'
          · exact filmus_regime_half_le ht' htk hp_half hp1' hℱ'
          · push Not at hp_half
            rcases eq_or_lt_of_le hp0' with rfl | hp_pos'
            · have hnot : (∅ : Finset (Fin k)) ∉ (ℱ' : Set (Finset (Fin k))) := by
                intro hemp
                have hinter := hℱ' hemp hemp
                simp at hinter
                omega
              rw [BooleanFunction.pBiasedMeasure_zero, ite_eq_right hnot]
              exact weightedTInterMax_nonneg hp0' hp1'
            · rcases eq_or_lt_of_le htk with rfl | hkt'
              · have hsub : (ℱ' : Set (Finset (Fin t'))) ⊆ {(univ : Finset (Fin t'))} := by
                  intro A hA
                  rw [Set.mem_singleton_iff]
                  refine eq_of_subset_of_card_le (subset_univ A) ?_
                  have hinter := hℱ' hA hA
                  rw [inter_self] at hinter
                  rwa [card_univ, Fintype.card_fin]
                have hle := BooleanFunction.pBiasedMeasure_mono ⟨hp0', hp1'⟩ hsub
                rw [BooleanFunction.pBiasedMeasure_singleton, BooleanFunction.pBiasedWeight_def,
                  card_univ, Fintype.card_fin, Nat.sub_self, pow_zero, mul_one,
                  ← akMeasure_zero] at hle
                exact hle.trans (akMeasure_le_weightedTInterMax p' (by omega))
              · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
                refine filmus_regime_small_p ht' (by omega) hp_pos' hp_half
                  (fun {t''} {p''} hp0'' hp1'' {ℱ''} hℱ'' ↦
                    ih m (Nat.lt_succ_self m) t'' p'' hp0'' hp1'' ℱ'' hℱ'')
                  hℱ'
  exact hall n t p hp0 hp1 ℱ hℱ

/-- **Filmus's Complete Weighted $t$-Intersection Theorem** on an arbitrary finite type `α`:
for every `p ∈ [0, 1]` and every `t`-intersecting family `ℱ : Finset (Finset α)`,
`BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset α)) ≤ weightedTInterMax (Fintype.card α) t p`. -/
theorem pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting
    {α : Type*} [Fintype α] [DecidableEq α] {t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {ℱ : Finset (Finset α)} (hℱ : (ℱ : Set (Finset α)).IsTIntersecting t) :
    BooleanFunction.pBiasedMeasure p (ℱ : Set (Finset α)) ≤
      weightedTInterMax (Fintype.card α) t p := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  let ℱ' : Finset (Finset (Fin (Fintype.card α))) := ℱ.map e.finsetCongr.toEmbedding
  have hℱ't : (ℱ' : Set (Finset (Fin (Fintype.card α)))).IsTIntersecting t := by
    intro A' hA' B' hB'
    obtain ⟨A, hA, rfl⟩ := mem_map.mp (mem_coe.mp hA')
    obtain ⟨B, hB, rfl⟩ := mem_map.mp (mem_coe.mp hB')
    have hinter := hℱ hA hB
    simpa only [Equiv.finsetCongr_apply, RelIso.coe_fn_toEquiv, Equiv.coe_toEmbedding,
      ← map_inter, card_map] using hinter
  have hmap : (ℱ' : Set (Finset (Fin (Fintype.card α)))) =
      BooleanFunction.mapFamily e (ℱ : Set (Finset α)) := by
    ext A'
    rw [BooleanFunction.mem_mapFamily_iff, mem_coe, mem_coe, mem_map]
    constructor
    · rintro ⟨A, hA, rfl⟩
      convert hA using 1
      ext x; simp [Equiv.finsetCongr_apply]
    · intro hA'
      refine ⟨A'.map e.symm.toEmbedding, hA', ?_⟩
      ext y; simp [Equiv.finsetCongr_apply]
  rw [← BooleanFunction.pBiasedMeasure_mapFamily e p (ℱ : Set (Finset α)), ← hmap]
  exact pBiasedMeasure_le_weightedTInterMax_of_isTIntersecting_fin hp0 hp1 hℱ't

end FilmusTheorem

/-! ### 2. Concrete `[Nontrivial]` non-vacuity and phase-transition witnesses -/

section Witnesses

/-- Concrete `[Nontrivial]` non-vacuity and sharpness witness on `Fin 4`: `Finset.akFamily 4 2 1`
is `2`-intersecting, not `3`-intersecting, and attains
`Finset.weightedTInterMax 4 2 (1 / 2) = 5 / 16`. -/
theorem exists_ak_witness_fin_four :
    let ℱ := akFamily 4 2 1
    Nontrivial (Fin 4) ∧
      (ℱ : Set (Finset (Fin 4))).IsTIntersecting 2 ∧
      ¬ (ℱ : Set (Finset (Fin 4))).IsTIntersecting 3 ∧
      akMeasure 2 1 (1 / 2 : ℝ) = 5 / 16 ∧
      weightedTInterMax 4 2 (1 / 2 : ℝ) = 5 / 16 := by
  dsimp only
  have hwt : weightedTInterMax 4 2 (1 / 2 : ℝ) = akMeasure 2 1 (1 / 2 : ℝ) :=
    weightedTInterMax_eq_akMeasure_half_le (by omega) (by omega) le_rfl (by norm_num)
  have hmeas : akMeasure 2 1 (1 / 2 : ℝ) = 5 / 16 := by
    rw [akMeasure_eq_sum_choose]
    have hIcc : Icc (2 + 1) (2 + 2 * 1) = {3, 4} := by decide
    rw [hIcc, sum_pair (by decide)]
    norm_num [Nat.choose]
  refine ⟨inferInstance, isTIntersecting_akFamily (by omega), ?_, hmeas, hwt.trans hmeas⟩
  intro h3
  have h1 : ({0, 1, 2} : Finset (Fin 4)) ∈ akFamily 4 2 1 := by
    rw [mem_akFamily]; decide
  have h2 : ({0, 1, 3} : Finset (Fin 4)) ∈ akFamily 4 2 1 := by
    rw [mem_akFamily]; decide
  have hinter := h3 h1 h2
  revert hinter
  decide

/-- Concrete `[Nontrivial]` phase-transition witness on `Fin 5`: at `t = 3`, `p = 1 / 3` selects
`akShiftIdx 3 3 = 1` (`akMeasure 3 0 (1 / 3) < akMeasure 3 1 (1 / 3)`), whereas `p = 1 / 5`
selects `akShiftIdx 5 3 = 0` (`akMeasure 3 1 (1 / 5) < akMeasure 3 0 (1 / 5)`). -/
theorem exists_ak_phase_transition_fin_five :
    Nontrivial (Fin 5) ∧
      akShiftIdx 3 3 = 1 ∧
      akShiftIdx 5 3 = 0 ∧
      akMeasure 3 0 (1 / 3 : ℝ) < akMeasure 3 1 (1 / 3 : ℝ) ∧
      akMeasure 3 1 (1 / 5 : ℝ) < akMeasure 3 0 (1 / 5 : ℝ) ∧
      weightedTInterMax 5 3 (1 / 3 : ℝ) = akMeasure 3 1 (1 / 3 : ℝ) ∧
      weightedTInterMax 5 3 (1 / 5 : ℝ) = akMeasure 3 0 (1 / 5 : ℝ) := by
  have hidx3 : akShiftIdx 3 3 = 1 := by
    refine le_antisymm ((akShiftIdx_le_iff (by omega)).mpr (by omega)) ?_
    rw [← not_lt]
    intro hlt
    have h0 : akShiftIdx 3 3 ≤ 0 := by omega
    rw [akShiftIdx_le_iff (by omega)] at h0
    omega
  have hidx5 : akShiftIdx 5 3 = 0 := akShiftIdx_of_le (Or.inr (by omega))
  have h30 : akMeasure 3 0 (1 / 3 : ℝ) = 1 / 27 := by rw [akMeasure_zero]; norm_num
  have h31 : akMeasure 3 1 (1 / 3 : ℝ) = 11 / 243 := by
    rw [akMeasure_eq_sum_choose]
    have hIcc : Icc (3 + 1) (3 + 2 * 1) = {4, 5} := by decide
    rw [hIcc, sum_pair (by decide)]
    norm_num [Nat.choose]
  have h50 : akMeasure 3 0 (1 / 5 : ℝ) = 1 / 125 := by rw [akMeasure_zero]; norm_num
  have h51 : akMeasure 3 1 (1 / 5 : ℝ) = 21 / 3125 := by
    rw [akMeasure_eq_sum_choose]
    have hIcc : Icc (3 + 1) (3 + 2 * 1) = {4, 5} := by decide
    rw [hIcc, sum_pair (by decide)]
    norm_num [Nat.choose]
  have hw3 : weightedTInterMax 5 3 (1 / 3 : ℝ) = akMeasure 3 1 (1 / 3 : ℝ) := by
    simpa [hidx3] using weightedTInterMax_inv_nat_eq_akMeasure (s := 3) (n := 5) (t := 3)
      (by omega) (by rw [hidx3])
  have hw5 : weightedTInterMax 5 3 (1 / 5 : ℝ) = akMeasure 3 0 (1 / 5 : ℝ) := by
    simpa [hidx5] using weightedTInterMax_inv_nat_eq_akMeasure (s := 5) (n := 5) (t := 3)
      (by omega) (by rw [hidx5]; omega)
  refine ⟨inferInstance, hidx3, hidx5, ?_, ?_, hw3, hw5⟩ <;> linarith

end Witnesses

end Finset

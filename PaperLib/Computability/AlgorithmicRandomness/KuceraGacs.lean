module

public import PaperLib.Computability.AlgorithmicRandomness.KTrivial

import PaperLib.Computability.AlgorithmicRandomness.Semimeasure
import TauCeti.Computability.RE

/-!
# The Kučera–Gács Theorem

This module proves the Kučera–Gács theorem
(`PaperLib.Computability.exists_isMartinLofRandom_turingReducible`) under standard Lean axioms:
every binary sequence `X : ℕ → Bool` is Turing reducible to a Martin-Löf random binary sequence
`Z : ℕ → Bool`. The proof uses Kučera's block-coding construction inside the positive-measure
`Π⁰₁` class `(universalMLTest 2)ᶜ`.

## Main results

- `PaperLib.Computability.exists_isMartinLofRandom_turingReducible`: every binary sequence
  `X : ℕ → Bool` is Turing reducible to a Martin-Löf random binary sequence `Z : ℕ → Bool`.

## References

- Antonín Kučera (1985), *"Measure, Π⁰₁-classes and complete extensions of PA"*, in
  *Recursion Theory Week*, Lecture Notes in Mathematics 1141, Springer, Berlin, 245–259,
  DOI `10.1007/bfb0076224`.
- Péter Gács (1986), *"Every sequence is reducible to a random one"*,
  *Information and Control* 70(2–3), 186–192, DOI `10.1016/s0019-9958(86)80004-3`.
- André Nies (2009), *Computability and Randomness*, Oxford Logic Guides 51, Oxford University
  Press, Theorem 3.3.2, ISBN `978-0-19-923076-1`,
  DOI `10.1093/acprof:oso/9780199230761.001.0001`.
-/

open Computability
open scoped ENNReal

public section

namespace PaperLib.Computability

section BlockCodingHelpers

private def blockStart : ℕ → ℕ
  | 0 => 0
  | k + 1 => blockStart k + (k + 3)

private lemma primrec_blockStart : Primrec blockStart := by
  refine (Primrec.nat_rec₁ 0
    (Primrec.nat_add.comp Primrec.snd
      (Primrec.nat_add.comp Primrec.fst (Primrec.const 3))).to₂).of_eq fun k ↦ ?_
  induction k with
  | zero => rfl
  | succ k ih => simp [blockStart, ih]

private lemma blockStart_lt_succ (k : ℕ) : blockStart k < blockStart (k + 1) := by
  simp [blockStart]

private lemma blockStart_le_of_le {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : blockStart k₁ ≤ blockStart k₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => exact ih.trans (Nat.le_of_lt (blockStart_lt_succ m))

private lemma le_blockStart (k : ℕ) : k ≤ blockStart k := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => simp only [blockStart]; omega

private def cylCoverCount (L : List (List Bool)) (u : List Bool) : ℕ :=
  ((coveredWordsOfLength L (max u.length (maxLenList L))).filter
    (fun v ↦ decide (u <+: v))).length

private lemma primrec_cylCoverCount : Primrec₂ cylCoverCount := by
  have hN : Primrec (fun p : List (List Bool) × List Bool ↦
      max p.2.length (maxLenList p.1)) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.snd)
      (primrec_maxLenList.comp Primrec.fst)
  have hcov : Primrec (fun p : List (List Bool) × List Bool ↦
      coveredWordsOfLength p.1 (max p.2.length (maxLenList p.1))) :=
    primrec_coveredWordsOfLength.comp Primrec.fst hN
  have hfilt : Primrec (fun p : List (List Bool) × List Bool ↦
      (coveredWordsOfLength p.1 (max p.2.length (maxLenList p.1))).filter
        (fun v ↦ decide (p.2 <+: v))) := by
    have hR : PrimrecRel (fun (v : List Bool) (p : List (List Bool) × List Bool) ↦ p.2 <+: v) :=
      List.primrecRel_isPrefix.comp (Primrec.snd.comp Primrec.snd) Primrec.fst
    refine (hR.listFilter.comp hcov Primrec.id).of_eq fun p ↦ ?_
    exact List.filter_congr fun v _ ↦ by simp
  exact Primrec.list_length.comp hfilt

private lemma fairCoinMeasure_biUnion_inter_cyl (L : List (List Bool)) (u : List Bool) :
    fairCoinMeasure ((⋃ σ ∈ L, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u) =
      (cylCoverCount L u : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ max u.length (maxLenList L) := by
  let N := max u.length (maxLenList L)
  let C := (coveredWordsOfLength L N).filter (fun v ↦ decide (u <+: v))
  have hEq : (⋃ σ ∈ L, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u =
      ⋃ v ∈ C.toFinset, PiNat.wordCylinder v := by
    rw [biUnion_wordCylinder_eq_coveredWordsOfLength (N := N)
      (fun σ hσ ↦ (length_le_maxLenList hσ).trans (le_max_right _ _))]
    ext X
    simp only [Set.mem_inter_iff, Set.mem_iUnion, exists_prop, List.mem_toFinset, C,
      List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨v, hv, hXv⟩, hXu⟩
      refine ⟨v, ⟨hv, ?_⟩, hXv⟩
      have hvlen : v.length = N := length_mem_coveredWordsOfLength hv
      have huv : u.length ≤ v.length := hvlen ▸ le_max_left _ _
      rw [← mem_wordCylinder_iff_prefixWord.mp hXv]
      exact (mem_wordCylinder_iff_isPrefix huv).mp hXu
    · rintro ⟨v, ⟨hv, huv⟩, hXv⟩
      exact ⟨⟨v, hv, hXv⟩, huv.wordCylinder_subset hXv⟩
  rw [hEq, MeasureTheory.measure_biUnion_finset]
  · have hsum : (∑ v ∈ C.toFinset, fairCoinMeasure (PiNat.wordCylinder v)) =
        ∑ _v ∈ C.toFinset, (2 : ℝ≥0∞)⁻¹ ^ N := by
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [fairCoinMeasure_wordCylinder,
        length_mem_coveredWordsOfLength (List.mem_filter.mp (List.mem_toFinset.mp hv)).1]
    rw [hsum, Finset.sum_const, nsmul_eq_mul,
      List.toFinset_card_of_nodup ((nodup_coveredWordsOfLength L N).filter _)]
    rfl
  · intro v₁ hv₁ v₂ hv₂ hne
    have hpf := isPrefixFree_coveredWordsOfLength L N
    have h1 := (List.mem_filter.mp (List.mem_toFinset.mp hv₁)).1
    have h2 := (List.mem_filter.mp (List.mem_toFinset.mp hv₂)).1
    exact PiNat.disjoint_wordCylinder_iff.mpr fun h ↦
      h.elim (fun h12 ↦ hne (hpf v₁ h1 v₂ h2 h12))
        (fun h21 ↦ hne (hpf v₂ h2 v₁ h1 h21).symm)
  · exact fun v _ ↦ PiNat.measurableSet_wordCylinder v

private lemma length_wordsOfLength (n : ℕ) : (wordsOfLength n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [wordsOfLength_succ, ih, Nat.pow_succ, Nat.mul_two]

private lemma wordCylinder_eq_biUnion_wordsOfLength (σ : List Bool) (d : ℕ) :
    PiNat.wordCylinder σ =
      ⋃ τ ∈ (wordsOfLength d).toFinset, PiNat.wordCylinder (σ ++ τ) := by
  ext X
  simp only [Set.mem_iUnion, List.mem_toFinset, mem_wordsOfLength]
  refine ⟨fun hX ↦ ?_, fun ⟨τ, _, hX⟩ ↦ (List.prefix_append σ τ).wordCylinder_subset hX⟩
  let τ : List Bool := (prefixWord X (σ.length + d)).drop σ.length
  refine ⟨τ, by simp [τ], ?_⟩
  have hEq : σ ++ τ = prefixWord X (σ.length + d) := by
    have hpref : σ <+: prefixWord X (σ.length + d) :=
      (mem_wordCylinder_iff_isPrefix (Nat.le_add_right _ _)).mp hX
    rcases hpref with ⟨r, hr⟩
    have hr' : τ = r := by
      simp only [τ, ← hr, List.drop_left]
    rw [hr', hr]
  rw [hEq]
  exact prefixWord_self_mem_wordCylinder X (σ.length + d)

private lemma exists_two_good_extensions {U : Set (ℕ → Bool)} (hU : MeasurableSet U)
    {σ : List Bool} {k : ℕ}
    (hσ : (2 : ℝ≥0∞) ^ (k + 1) * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder σ) ≥
      fairCoinMeasure (PiNat.wordCylinder σ)) :
    ∃ i₀ i₁ : ℕ, ∃ (h₀ : i₀ < (wordsOfLength (k + 3)).length)
      (h₁ : i₁ < (wordsOfLength (k + 3)).length),
      i₀ < i₁ ∧
      (2 : ℝ≥0∞) ^ (k + 2) *
        fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder (σ ++ (wordsOfLength (k + 3))[i₀])) ≥
        fairCoinMeasure (PiNat.wordCylinder (σ ++ (wordsOfLength (k + 3))[i₀])) ∧
      (2 : ℝ≥0∞) ^ (k + 2) *
        fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder (σ ++ (wordsOfLength (k + 3))[i₁])) ≥
        fairCoinMeasure (PiNat.wordCylinder (σ ++ (wordsOfLength (k + 3))[i₁])) ∧
      (∀ j : ℕ, (hj : j < (wordsOfLength (k + 3)).length) → j < i₀ →
        (2 : ℝ≥0∞) ^ (k + 2) *
          fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder (σ ++ (wordsOfLength (k + 3))[j])) <
          fairCoinMeasure (PiNat.wordCylinder (σ ++ (wordsOfLength (k + 3))[j]))) ∧
      (∀ j : ℕ, (hj : j < (wordsOfLength (k + 3)).length) → i₁ < j →
        (2 : ℝ≥0∞) ^ (k + 2) *
          fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder (σ ++ (wordsOfLength (k + 3))[j])) <
          fairCoinMeasure (PiNat.wordCylinder (σ ++ (wordsOfLength (k + 3))[j]))) := by
  let W := wordsOfLength (k + 3)
  let good : List Bool → Prop := fun τ ↦
    fairCoinMeasure (PiNat.wordCylinder (σ ++ τ)) ≤
      (2 : ℝ≥0∞) ^ (k + 2) * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder (σ ++ τ))
  classical
  let G : Finset (List Bool) := W.toFinset.filter good
  have hsum_eq : fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder σ) =
      ∑ τ ∈ W.toFinset, fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder (σ ++ τ)) := by
    have hsplit : Uᶜ ∩ PiNat.wordCylinder σ =
        ⋃ τ ∈ W.toFinset, Uᶜ ∩ PiNat.wordCylinder (σ ++ τ) := by
      rw [wordCylinder_eq_biUnion_wordsOfLength σ (k + 3), Set.inter_iUnion₂]
    rw [hsplit, MeasureTheory.measure_biUnion_finset]
    · intro τ₁ hτ₁ τ₂ hτ₂ hne
      have hlen1 : τ₁.length = k + 3 := mem_wordsOfLength.mp (List.mem_toFinset.mp hτ₁)
      have hlen2 : τ₂.length = k + 3 := mem_wordsOfLength.mp (List.mem_toFinset.mp hτ₂)
      have hdisj : Disjoint (PiNat.wordCylinder (σ ++ τ₁)) (PiNat.wordCylinder (σ ++ τ₂)) := by
        refine PiNat.disjoint_wordCylinder_iff.mpr fun h ↦ hne ?_
        rcases h with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hr0 : r = [] := List.eq_nil_of_length_eq_zero <| by
            have hlen := congr_arg List.length hr
            simp only [List.length_append, hlen1, hlen2] at hlen; omega
          subst hr0; rw [List.append_nil] at hr; exact List.append_cancel_left hr
        · have hr0 : r = [] := List.eq_nil_of_length_eq_zero <| by
            have hlen := congr_arg List.length hr
            simp only [List.length_append, hlen1, hlen2] at hlen; omega
          subst hr0; rw [List.append_nil] at hr; exact (List.append_cancel_left hr).symm
      exact hdisj.mono Set.inter_subset_right Set.inter_subset_right
    · exact fun τ _ ↦ hU.compl.inter (PiNat.measurableSet_wordCylinder (σ ++ τ))
  have hcardW : W.toFinset.card = 2 ^ (k + 3) := by
    rw [List.toFinset_card_of_nodup (nodup_wordsOfLength (k + 3)), length_wordsOfLength]
  have hcardG : 2 ≤ G.card := by
    by_contra hlt
    have hG_le : G.card ≤ 1 := by omega
    have hmul_sum : (2 : ℝ≥0∞) ^ (k + 2) * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder σ) ≤
        ((G.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (k + 2) + (W.toFinset.card : ℝ≥0∞)) *
          (2 : ℝ≥0∞)⁻¹ ^ (σ.length + (k + 3)) := by
      rw [hsum_eq, Finset.mul_sum]
      calc ∑ τ ∈ W.toFinset, (2 : ℝ≥0∞) ^ (k + 2) *
              fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder (σ ++ τ))
          = ∑ τ ∈ G, (2 : ℝ≥0∞) ^ (k + 2) *
              fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder (σ ++ τ)) +
            ∑ τ ∈ W.toFinset.filter (fun τ ↦ ¬ good τ), (2 : ℝ≥0∞) ^ (k + 2) *
              fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder (σ ++ τ)) :=
            (Finset.sum_filter_add_sum_filter_not W.toFinset good _).symm
        _ ≤ ∑ _τ ∈ G, (2 : ℝ≥0∞) ^ (k + 2) * (2 : ℝ≥0∞)⁻¹ ^ (σ.length + (k + 3)) +
            ∑ _τ ∈ W.toFinset.filter (fun τ ↦ ¬ good τ),
              (2 : ℝ≥0∞)⁻¹ ^ (σ.length + (k + 3)) := by
            gcongr with τ hτ τ hτ
            · have hlen : (σ ++ τ).length = σ.length + (k + 3) := by
                simp [mem_wordsOfLength.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hτ).1)]
              rw [← hlen, ← fairCoinMeasure_wordCylinder]
              exact MeasureTheory.measure_mono Set.inter_subset_right
            · have hnot : ¬ good τ := (Finset.mem_filter.mp hτ).2
              have hlt' := lt_of_not_ge hnot
              have hlen : (σ ++ τ).length = σ.length + (k + 3) := by
                simp [mem_wordsOfLength.mp (List.mem_toFinset.mp (Finset.mem_filter.mp hτ).1)]
              rw [fairCoinMeasure_wordCylinder, hlen] at hlt'
              exact hlt'.le
        _ ≤ (G.card : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ (k + 2) * (2 : ℝ≥0∞)⁻¹ ^ (σ.length + (k + 3))) +
            (W.toFinset.card : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ (σ.length + (k + 3)) := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.sum_const, nsmul_eq_mul]
            gcongr
            exact Finset.filter_subset _ _
        _ = ((G.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (k + 2) + (W.toFinset.card : ℝ≥0∞)) *
              (2 : ℝ≥0∞)⁻¹ ^ (σ.length + (k + 3)) := by
            rw [add_mul, mul_assoc]
    have hlow : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ σ.length ≤
        (2 : ℝ≥0∞) ^ (k + 2) * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder σ) := by
      have hpow : (2 : ℝ≥0∞) ^ (k + 2) = 2 * (2 : ℝ≥0∞) ^ (k + 1) := by
        rw [pow_succ, mul_comm]
      rw [hpow, mul_assoc, ← fairCoinMeasure_wordCylinder]
      gcongr
    have hcomb := hlow.trans hmul_sum
    have h2ne0 : (2 : ℝ≥0∞) ^ (σ.length + (k + 3)) ≠ 0 := pow_ne_zero _ two_ne_zero
    have h2top : (2 : ℝ≥0∞) ^ (σ.length + (k + 3)) ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hmul_both := mul_le_mul_left hcomb ((2 : ℝ≥0∞) ^ (σ.length + (k + 3)))
    have hlhs : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ σ.length * (2 : ℝ≥0∞) ^ (σ.length + (k + 3)) =
        ((2 * 2 ^ (k + 3) : ℕ) : ℝ≥0∞) := by
      rw [pow_add, mul_assoc (2 : ℝ≥0∞), ← mul_assoc ((2 : ℝ≥0∞)⁻¹ ^ σ.length)]
      have h0 : (2 : ℝ≥0∞) ^ σ.length ≠ 0 := pow_ne_zero _ two_ne_zero
      have ht : (2 : ℝ≥0∞) ^ σ.length ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      rw [← ENNReal.inv_pow, ENNReal.inv_mul_cancel h0 ht, one_mul]
      norm_cast
    have hrhs : ((G.card : ℝ≥0∞) * (2 : ℝ≥0∞) ^ (k + 2) + (W.toFinset.card : ℝ≥0∞)) *
        (2 : ℝ≥0∞)⁻¹ ^ (σ.length + (k + 3)) * (2 : ℝ≥0∞) ^ (σ.length + (k + 3)) =
        ((G.card * 2 ^ (k + 2) + 2 ^ (k + 3) : ℕ) : ℝ≥0∞) := by
      rw [mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2ne0 h2top, mul_one, hcardW]
      norm_cast
    rw [hlhs, hrhs, Nat.cast_le] at hmul_both
    have hpow_pos : 0 < 2 ^ (k + 2) := Nat.two_pow_pos (k + 2)
    have hpow3 : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [pow_succ, mul_comm]
    have hle1 : G.card * 2 ^ (k + 2) ≤ 1 * 2 ^ (k + 2) := Nat.mul_le_mul_right _ hG_le
    omega
  let I : Finset (Fin W.length) := Finset.univ.filter fun i ↦ good W[i]
  have hcardI : 2 ≤ I.card := by
    have hbij : I.card = G.card := by
      refine Finset.card_bij (fun i _ ↦ W[i]) ?_ ?_ ?_
      · intro i hi
        exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.getElem_mem i.isLt),
          (Finset.mem_filter.mp hi).2⟩
      · intro i₁ _ i₂ _ hEq
        exact Fin.ext ((List.Nodup.getElem_inj_iff (nodup_wordsOfLength (k + 3))).mp hEq)
      · intro τ hτ
        have hmem : τ ∈ W := List.mem_toFinset.mp (Finset.mem_filter.mp hτ).1
        obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hmem
        exact ⟨⟨idx, hidx⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hτ).2⟩,
          rfl⟩
    omega
  have hI_nonempty : I.Nonempty := Finset.card_pos.mp (by omega)
  let m₀ := I.min' hI_nonempty
  let m₁ := I.max' hI_nonempty
  have hm₀_mem : m₀ ∈ I := Finset.min'_mem I hI_nonempty
  have hm₁_mem : m₁ ∈ I := Finset.max'_mem I hI_nonempty
  have hm₀_lt_m₁ : m₀.val < m₁.val := by
    have hne : m₀ ≠ m₁ := by
      intro hEq
      have hsub : I ⊆ {m₀} := by
        intro x hx
        have h1 : m₀ ≤ x := Finset.min'_le I x hx
        have h2 : x ≤ m₁ := Finset.le_max' I x hx
        rw [Finset.mem_singleton]
        exact le_antisymm (hEq ▸ h2) h1
      have hcard_le := Finset.card_le_card hsub
      simp at hcard_le
      omega
    exact lt_of_le_of_ne (Finset.min'_le I m₁ hm₁_mem) (fun h ↦ hne (Fin.ext h))
  refine ⟨m₀.val, m₁.val, m₀.isLt, m₁.isLt, hm₀_lt_m₁, (Finset.mem_filter.mp hm₀_mem).2,
    (Finset.mem_filter.mp hm₁_mem).2, ?_, ?_⟩
  · intro j hj hlt
    by_contra hge
    have hmem : (⟨j, hj⟩ : Fin W.length) ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hge⟩
    have := Finset.min'_le I ⟨j, hj⟩ hmem
    exact Nat.not_lt_of_ge this hlt
  · intro j hj hgt
    by_contra hge
    have hmem : (⟨j, hj⟩ : Fin W.length) ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_of_not_gt hge⟩
    have := Finset.le_max' I ⟨j, hj⟩ hmem
    exact Nat.not_lt_of_ge this hgt

end BlockCodingHelpers

section MainTheorem

/-- **Kučera–Gács Theorem** (Antonín Kučera (1985), *"Measure, Π⁰₁-classes and complete extensions
of PA"*, *Lecture Notes in Mathematics* 1141, Springer, 245–259; Péter Gács (1986), *"Every sequence
is reducible to a random one"*, *Information and Control* 70(2–3), 186–192; André Nies (2009),
*Computability and Randomness*, Oxford University Press, Theorem 3.3.2): every infinite binary
sequence `X : ℕ → Bool` is Turing reducible to a Martin-Löf random binary sequence
`Z : ℕ → Bool`. -/
theorem exists_isMartinLofRandom_turingReducible (X : ℕ → Bool) :
    ∃ Z : ℕ → Bool, IsMartinLofRandom Z ∧
      TuringReducible (boolSeqSet X).oracle (boolSeqSet Z).oracle := by
  let U : Set (ℕ → Bool) := universalMLTest 2
  have hUce : IsCEOpenSet U := isMartinLofTest_universalMLTest.isUniformCEOpenSeq.isCEOpenSet 2
  obtain ⟨L, hLprim, hLpref, hUEq⟩ := isCEOpenSet_iff_exists_primrec_stageList.mp hUce
  have hUmeas : fairCoinMeasure U ≤ (2 : ℝ≥0∞)⁻¹ ^ 2 := isMartinLofTest_universalMLTest.measure_le 2
  have hbase : (2 : ℝ≥0∞) ^ 1 * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder []) ≥
      fairCoinMeasure (PiNat.wordCylinder []) := by
    rw [PiNat.wordCylinder_nil, Set.inter_univ, fairCoinMeasure_univ, pow_one]
    have hcompl : fairCoinMeasure Uᶜ = 1 - fairCoinMeasure U := by
      rw [MeasureTheory.measure_compl hUce.measurableSet (MeasureTheory.measure_ne_top _ _),
        fairCoinMeasure_univ]
    rw [hcompl]
    have h1 : (2 : ℝ≥0∞)⁻¹ ≤ 1 - fairCoinMeasure U := by
      have hle : fairCoinMeasure U ≤ (2 : ℝ≥0∞)⁻¹ :=
        hUmeas.trans (by rw [sq]; exact mul_le_of_le_one_right zero_le (by norm_num))
      exact ENNReal.le_sub_of_add_le_right (MeasureTheory.measure_ne_top _ _) (by
        calc (2 : ℝ≥0∞)⁻¹ + fairCoinMeasure U ≤ (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ := by gcongr
          _ = 1 := ENNReal.inv_two_add_inv_two)
    calc (1 : ℝ≥0∞) = 2 * (2 : ℝ≥0∞)⁻¹ :=
          (ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top).symm
      _ ≤ 2 * (1 - fairCoinMeasure U) := by gcongr
  let State (k : ℕ) := {σ : List Bool // σ.length = blockStart k ∧
    fairCoinMeasure (PiNat.wordCylinder σ) ≤
      (2 : ℝ≥0∞) ^ (k + 1) * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder σ)}
  let stepFn : ∀ k : ℕ, State k → State (k + 1) := fun k st ↦
    let hex := exists_two_good_extensions hUce.measurableSet st.property.2
    let i₀ := Classical.choose hex
    let hrest₀ := Classical.choose_spec hex
    let i₁ := Classical.choose hrest₀
    let hrest₁ := Classical.choose_spec hrest₀
    let h₀ := Classical.choose hrest₁
    let hrest₂ := Classical.choose_spec hrest₁
    let h₁ := Classical.choose hrest₂
    let hspec := Classical.choose_spec hrest₂
    let τ := if X k = false then (wordsOfLength (k + 3))[i₀]'h₀ else (wordsOfLength (k + 3))[i₁]'h₁
    ⟨st.val ++ τ, by
      constructor
      · rw [List.length_append, st.property.1]
        have hlen : τ.length = k + 3 := by
          dsimp only [τ]
          split_ifs
          · exact mem_wordsOfLength.mp (List.getElem_mem h₀)
          · exact mem_wordsOfLength.mp (List.getElem_mem h₁)
        rw [hlen, blockStart]
      · dsimp only [τ]
        split_ifs
        · exact hspec.2.1
        · exact hspec.2.2.1⟩
  let seq : ∀ k : ℕ, State k := Nat.rec ⟨[], rfl, hbase⟩ stepFn
  have hseq_pref : ∀ k : ℕ, (seq k).val <+: (seq (k + 1)).val := fun k ↦
    List.prefix_append (seq k).val _
  have hseq_pref_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → (seq k₁).val <+: (seq k₂).val := by
    intro k₁ k₂ hle
    induction hle with
    | refl => exact List.prefix_refl _
    | @step m _ ih => exact ih.trans (hseq_pref m)
  let Z : ℕ → Bool := fun n ↦
    (seq (n + 1)).val[n]'(by rw [(seq (n + 1)).property.1]; have := le_blockStart (n + 1); omega)
  have hZ_prefix : ∀ k : ℕ, prefixWord Z (blockStart k) = (seq k).val := by
    intro k
    refine List.ext_getElem (by rw [length_prefixWord, (seq k).property.1]) fun i hi₁ hi₂ ↦ ?_
    rw [getElem_prefixWord Z (blockStart k) i hi₁]
    change (seq (i + 1)).val[i]'_ = (seq k).val[i]'hi₂
    by_cases hle : i + 1 ≤ k
    · exact (hseq_pref_le hle).getElem _
    · have hk : k ≤ i + 1 := Nat.le_of_not_ge hle
      exact ((hseq_pref_le hk).getElem hi₂).symm
  have hZ_mem : ∀ k : ℕ, Z ∈ PiNat.wordCylinder (seq k).val := fun k ↦
    mem_wordCylinder_iff_prefixWord.mpr (by rw [(seq k).property.1]; exact hZ_prefix k)
  have hZ_mlr : IsMartinLofRandom Z := by
    rw [isMartinLofRandom_iff_not_mem_universalMLTest]
    intro hmem
    have hZU : Z ∈ U := Set.mem_iInter.mp hmem 2
    obtain ⟨m, hm⟩ := exists_prefixWord_wordCylinder_subset hUce.isOpen hZU
    have hpref : prefixWord Z m <+: (seq m).val := by
      rw [← hZ_prefix m, ← take_prefixWord Z (le_blockStart m)]
      exact List.take_prefix m (prefixWord Z (blockStart m))
    have hsubU : PiNat.wordCylinder (seq m).val ⊆ U := hpref.wordCylinder_subset.trans hm
    have hempty : Uᶜ ∩ PiNat.wordCylinder (seq m).val = ∅ := by
      ext Y; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false, iff_false]
      exact fun ⟨h1, h2⟩ ↦ h1 (hsubU h2)
    have hge := (seq m).property.2
    rw [hempty, MeasureTheory.measure_empty, mul_zero, fairCoinMeasure_wordCylinder] at hge
    exact pow_ne_zero (seq m).val.length (ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top)
      (le_antisymm hge zero_le)
  refine ⟨Z, hZ_mlr, turingReducible_boolSeqSet_iff_computableIn.mpr ?_⟩
  -- Build a computable-in-Z decoder using stage-wise strict measure tests on wordsOfLength (k + 3).
  let badAtStage : ℕ → List Bool → ℕ → Bool := fun s u d ↦
    decide ((2 ^ d - 1) * 2 ^ (max u.length (maxLenList (L s)) - u.length) <
      2 ^ d * cylCoverCount (L s) u)
  have hbad_iff : ∀ (u : List Bool) (d : ℕ),
      (2 : ℝ≥0∞) ^ d * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder u) <
        fairCoinMeasure (PiNat.wordCylinder u) ↔
      ∃ s : ℕ, badAtStage s u d = true := by
    intro u d
    have hsplit_cyl : fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder u) +
        fairCoinMeasure (U ∩ PiNat.wordCylinder u) = fairCoinMeasure (PiNat.wordCylinder u) := by
      have hunion : (Uᶜ ∩ PiNat.wordCylinder u) ∪ (U ∩ PiNat.wordCylinder u) =
          PiNat.wordCylinder u := by
        ext Y; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        tauto
      have hdisj : Disjoint (Uᶜ ∩ PiNat.wordCylinder u) (U ∩ PiNat.wordCylinder u) :=
        disjoint_compl_left.mono Set.inter_subset_left Set.inter_subset_left
      rw [← MeasureTheory.measure_union hdisj
        (hUce.measurableSet.inter (PiNat.measurableSet_wordCylinder u)), hunion]
    have hlt_U : (2 : ℝ≥0∞) ^ d * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder u) <
        fairCoinMeasure (PiNat.wordCylinder u) ↔
        ((2 ^ d - 1 : ℕ) : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) <
          (2 : ℝ≥0∞) ^ d * fairCoinMeasure (U ∩ PiNat.wordCylinder u) := by
      have hfin_u : fairCoinMeasure (PiNat.wordCylinder u) ≠ ⊤ :=
        MeasureTheory.measure_ne_top _ _
      have hfin_U : fairCoinMeasure (U ∩ PiNat.wordCylinder u) ≠ ⊤ :=
        MeasureTheory.measure_ne_top _ _
      have hfin_Uc : fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder u) ≠ ⊤ :=
        MeasureTheory.measure_ne_top _ _
      have h2d_top : (2 : ℝ≥0∞) ^ d ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      have h1le : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      have hmul_sum : (2 : ℝ≥0∞) ^ d * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder u) +
          (2 : ℝ≥0∞) ^ d * fairCoinMeasure (U ∩ PiNat.wordCylinder u) =
          (2 : ℝ≥0∞) ^ d * fairCoinMeasure (PiNat.wordCylinder u) := by
        rw [← mul_add, hsplit_cyl]
      have hsplit_2d : (2 : ℝ≥0∞) ^ d * fairCoinMeasure (PiNat.wordCylinder u) =
          fairCoinMeasure (PiNat.wordCylinder u) +
            ((2 ^ d - 1 : ℕ) : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) := by
        have hnat : (2 ^ d : ℕ) = 1 + (2 ^ d - 1) := by omega
        have hcast : ((2 ^ d : ℕ) : ℝ≥0∞) = 1 + ((2 ^ d - 1 : ℕ) : ℝ≥0∞) := by
          exact_mod_cast hnat
        calc (2 : ℝ≥0∞) ^ d * fairCoinMeasure (PiNat.wordCylinder u)
            = ((2 ^ d : ℕ) : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) := by norm_cast
          _ = (1 + ((2 ^ d - 1 : ℕ) : ℝ≥0∞)) * fairCoinMeasure (PiNat.wordCylinder u) := by
              rw [hcast]
          _ = fairCoinMeasure (PiNat.wordCylinder u) +
              ((2 ^ d - 1 : ℕ) : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) := by
              rw [add_mul, one_mul]
      have hltop : (2 : ℝ≥0∞) ^ d * fairCoinMeasure (Uᶜ ∩ PiNat.wordCylinder u) ≠ ⊤ :=
        ENNReal.mul_ne_top h2d_top hfin_Uc
      have hrtop : (2 : ℝ≥0∞) ^ d * fairCoinMeasure (U ∩ PiNat.wordCylinder u) ≠ ⊤ :=
        ENNReal.mul_ne_top h2d_top hfin_U
      have hmtop : ((2 ^ d - 1 : ℕ) : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u) ≠ ⊤ :=
        ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hfin_u
      rw [← ENNReal.toReal_lt_toReal hltop hfin_u, ← ENNReal.toReal_lt_toReal hmtop hrtop]
      have hEqR := congr_arg ENNReal.toReal (hmul_sum.trans hsplit_2d)
      rw [ENNReal.toReal_add hltop hrtop, ENNReal.toReal_add hfin_u hmtop] at hEqR
      constructor <;> intro h <;> linarith
    rw [hlt_U]
    let Us : ℕ → Set (ℕ → Bool) :=
      fun s ↦ (⋃ σ ∈ L s, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u
    have hmono : Monotone Us := by
      intro s₁ s₂ hle Y ⟨hY₁, hYu⟩
      rcases Set.mem_iUnion₂.mp hY₁ with ⟨σ, hσ, hYσ⟩
      exact ⟨Set.mem_iUnion₂.mpr ⟨σ, (hLpref hle).subset hσ, hYσ⟩, hYu⟩
    have hEqU : U ∩ PiNat.wordCylinder u = ⋃ s : ℕ, Us s := by rw [hUEq, Set.iUnion_inter]
    have hsup : fairCoinMeasure (U ∩ PiNat.wordCylinder u) = ⨆ s : ℕ, fairCoinMeasure (Us s) := by
      rw [hEqU, hmono.measure_iUnion]
    rw [hsup, ENNReal.mul_iSup, lt_iSup_iff]
    refine exists_congr fun s ↦ ?_
    let N := max u.length (maxLenList (L s))
    have hulen : u.length ≤ N := le_max_left _ _
    have hUs : fairCoinMeasure (Us s) =
        (cylCoverCount (L s) u : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N :=
      fairCoinMeasure_biUnion_inter_cyl (L s) u
    rw [hUs, fairCoinMeasure_wordCylinder]
    have h2N0 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
    have h2Ntop : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hmul_cancel : (2 : ℝ≥0∞)⁻¹ ^ N * (2 : ℝ≥0∞) ^ N = 1 := by
      rw [← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2N0 h2Ntop]
    have hmul_u : (2 : ℝ≥0∞)⁻¹ ^ u.length * (2 : ℝ≥0∞) ^ N =
        ((2 ^ (N - u.length) : ℕ) : ℝ≥0∞) := by
      have hsplit : (2 : ℝ≥0∞) ^ N = (2 : ℝ≥0∞) ^ u.length * (2 : ℝ≥0∞) ^ (N - u.length) := by
        rw [← pow_add, Nat.add_sub_of_le hulen]
      have h2u0 : (2 : ℝ≥0∞) ^ u.length ≠ 0 := pow_ne_zero u.length two_ne_zero
      have h2utop : (2 : ℝ≥0∞) ^ u.length ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      rw [hsplit, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2u0 h2utop, one_mul]
      norm_cast
    rw [← ENNReal.mul_lt_mul_iff_left h2N0 h2Ntop]
    calc (((2 ^ d - 1 : ℕ) : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ u.length) * (2 : ℝ≥0∞) ^ N <
          ((2 : ℝ≥0∞) ^ d * ((cylCoverCount (L s) u : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ ^ N)) *
            (2 : ℝ≥0∞) ^ N
        ↔ (((2 ^ d - 1) * 2 ^ (N - u.length) : ℕ) : ℝ≥0∞) <
            ((2 ^ d * cylCoverCount (L s) u : ℕ) : ℝ≥0∞) := by
          rw [mul_assoc (((2 ^ d - 1 : ℕ) : ℝ≥0∞)), hmul_u, mul_assoc ((2 : ℝ≥0∞) ^ d),
            mul_assoc (cylCoverCount (L s) u : ℝ≥0∞), hmul_cancel, mul_one]
          norm_cast
      _ ↔ (2 ^ d - 1) * 2 ^ (N - u.length) < 2 ^ d * cylCoverCount (L s) u := Nat.cast_lt
      _ ↔ badAtStage s u d = true := by simp [badAtStage, N]
  have hbad_mono : ∀ {s₁ s₂ : ℕ} {u : List Bool} {d : ℕ},
      s₁ ≤ s₂ → badAtStage s₁ u d = true → badAtStage s₂ u d = true := by
    intro s₁ s₂ u d hle h1
    have hlt1 : (((2 ^ d - 1 : ℕ) : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u)) <
        (2 : ℝ≥0∞) ^ d *
          fairCoinMeasure ((⋃ σ ∈ L s₁, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u) := by
      let N := max u.length (maxLenList (L s₁))
      have hulen : u.length ≤ N := le_max_left _ _
      have h2N0 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
      have h2Ntop : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      have hmul_cancel : (2 : ℝ≥0∞)⁻¹ ^ N * (2 : ℝ≥0∞) ^ N = 1 := by
        rw [← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2N0 h2Ntop]
      have hmul_u : (2 : ℝ≥0∞)⁻¹ ^ u.length * (2 : ℝ≥0∞) ^ N =
          ((2 ^ (N - u.length) : ℕ) : ℝ≥0∞) := by
        have hsplit : (2 : ℝ≥0∞) ^ N = (2 : ℝ≥0∞) ^ u.length * (2 : ℝ≥0∞) ^ (N - u.length) := by
          rw [← pow_add, Nat.add_sub_of_le hulen]
        have h2u0 : (2 : ℝ≥0∞) ^ u.length ≠ 0 := pow_ne_zero u.length two_ne_zero
        have h2utop : (2 : ℝ≥0∞) ^ u.length ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
        rw [hsplit, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2u0 h2utop, one_mul]
        norm_cast
      rw [fairCoinMeasure_biUnion_inter_cyl, fairCoinMeasure_wordCylinder,
        ← ENNReal.mul_lt_mul_iff_left h2N0 h2Ntop, mul_assoc (((2 ^ d - 1 : ℕ) : ℝ≥0∞)), hmul_u,
        mul_assoc ((2 : ℝ≥0∞) ^ d), mul_assoc (cylCoverCount (L s₁) u : ℝ≥0∞), hmul_cancel,
        mul_one]
      have hnat : (2 ^ d - 1) * 2 ^ (N - u.length) < 2 ^ d * cylCoverCount (L s₁) u := by
        simpa [badAtStage, N] using h1
      exact_mod_cast hnat
    have hsub : (⋃ σ ∈ L s₁, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u ⊆
        (⋃ σ ∈ L s₂, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u := by
      intro Y ⟨hY1, hYu⟩
      rcases Set.mem_iUnion₂.mp hY1 with ⟨σ, hσ, hYσ⟩
      exact ⟨Set.mem_iUnion₂.mpr ⟨σ, (hLpref hle).subset hσ, hYσ⟩, hYu⟩
    have hlt2 : (((2 ^ d - 1 : ℕ) : ℝ≥0∞) * fairCoinMeasure (PiNat.wordCylinder u)) <
        (2 : ℝ≥0∞) ^ d *
          fairCoinMeasure ((⋃ σ ∈ L s₂, PiNat.wordCylinder σ) ∩ PiNat.wordCylinder u) :=
      hlt1.trans_le (mul_le_mul_right (MeasureTheory.measure_mono hsub) _)
    let N := max u.length (maxLenList (L s₂))
    have hulen : u.length ≤ N := le_max_left _ _
    have h2N0 : (2 : ℝ≥0∞) ^ N ≠ 0 := pow_ne_zero N two_ne_zero
    have h2Ntop : (2 : ℝ≥0∞) ^ N ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
    have hmul_cancel : (2 : ℝ≥0∞)⁻¹ ^ N * (2 : ℝ≥0∞) ^ N = 1 := by
      rw [← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2N0 h2Ntop]
    have hmul_u : (2 : ℝ≥0∞)⁻¹ ^ u.length * (2 : ℝ≥0∞) ^ N =
        ((2 ^ (N - u.length) : ℕ) : ℝ≥0∞) := by
      have hsplit : (2 : ℝ≥0∞) ^ N = (2 : ℝ≥0∞) ^ u.length * (2 : ℝ≥0∞) ^ (N - u.length) := by
        rw [← pow_add, Nat.add_sub_of_le hulen]
      have h2u0 : (2 : ℝ≥0∞) ^ u.length ≠ 0 := pow_ne_zero u.length two_ne_zero
      have h2utop : (2 : ℝ≥0∞) ^ u.length ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofNat_ne_top
      rw [hsplit, ← mul_assoc, ← ENNReal.inv_pow, ENNReal.inv_mul_cancel h2u0 h2utop, one_mul]
      norm_cast
    rw [fairCoinMeasure_biUnion_inter_cyl, fairCoinMeasure_wordCylinder,
      ← ENNReal.mul_lt_mul_iff_left h2N0 h2Ntop, mul_assoc (((2 ^ d - 1 : ℕ) : ℝ≥0∞)), hmul_u,
      mul_assoc ((2 : ℝ≥0∞) ^ d), mul_assoc (cylCoverCount (L s₂) u : ℝ≥0∞), hmul_cancel,
      mul_one] at hlt2
    have hnat : (2 ^ d - 1) * 2 ^ (N - u.length) < 2 ^ d * cylCoverCount (L s₂) u := by
      exact_mod_cast hlt2
    simpa [badAtStage, N] using hnat
  let decPred : (ℕ × Bool) × ℕ → Prop := fun q ↦
    let k := q.1.1
    let b := q.1.2
    let s := q.2
    let pref := prefixWord Z (blockStart (k + 1))
    let σ := pref.take (blockStart k)
    let τ := pref.drop (blockStart k)
    let W := wordsOfLength (k + 3)
    if b = false then
      (W.takeWhile (fun w ↦ decide (w ≠ τ))).all (fun w ↦ badAtStage s (σ ++ w) (k + 2)) = true
    else
      ((W.dropWhile (fun w ↦ decide (w ≠ τ))).drop 1).all
        (fun w ↦ badAtStage s (σ ++ w) (k + 2)) = true
  have hgraph : ∀ k : ℕ, ∀ b : Bool, X k = b ↔ ∃ s : ℕ, decPred ((k, b), s) := by
    intro k b
    set hex := exists_two_good_extensions hUce.measurableSet (seq k).property.2
    set i₀ := Classical.choose hex
    have hrest₀ := Classical.choose_spec hex
    set i₁ := Classical.choose hrest₀
    have hrest₁ := Classical.choose_spec hrest₀
    set h₀ := Classical.choose hrest₁
    have hrest₂ := Classical.choose_spec hrest₁
    set h₁ := Classical.choose hrest₂
    have hspec := Classical.choose_spec hrest₂
    let W := wordsOfLength (k + 3)
    have hnodupW : W.Nodup := nodup_wordsOfLength (k + 3)
    let τ₀ := W[i₀]'h₀
    let τ₁ := W[i₁]'h₁
    let pref := prefixWord Z (blockStart (k + 1))
    have hpref_eq : pref = (seq k).val ++ (if X k = false then τ₀ else τ₁) := hZ_prefix (k + 1)
    have hσ_eq : pref.take (blockStart k) = (seq k).val := by
      calc pref.take (blockStart k)
          = ((seq k).val ++ (if X k = false then τ₀ else τ₁)).take (seq k).val.length := by
            rw [hpref_eq, (seq k).property.1]
        _ = (seq k).val := List.take_left
    have hτ_eq : pref.drop (blockStart k) = if X k = false then τ₀ else τ₁ := by
      calc pref.drop (blockStart k)
          = ((seq k).val ++ (if X k = false then τ₀ else τ₁)).drop (seq k).val.length := by
            rw [hpref_eq, (seq k).property.1]
        _ = if X k = false then τ₀ else τ₁ := List.drop_left
    have htake_aux : ∀ (l₁ l₂ : List (List Bool)) (a : List Bool), a ∉ l₁ →
        (l₁ ++ a :: l₂).takeWhile (fun w ↦ decide (w ≠ a)) = l₁ := by
      intro l₁ l₂ a
      induction l₁ with
      | nil =>
        intro _
        rw [List.nil_append, List.takeWhile_cons]
        simp
      | cons x xs ih =>
        intro hnot
        have hne : x ≠ a := fun h ↦ hnot (h ▸ List.mem_cons_self)
        have hnot' : a ∉ xs := fun h ↦ hnot (List.mem_cons_of_mem x h)
        rw [List.cons_append, List.takeWhile_cons, decide_eq_true hne]
        simp only [↓reduceIte, ih hnot']
    have hdrop_aux : ∀ (l₁ l₂ : List (List Bool)) (a : List Bool), a ∉ l₁ →
        ((l₁ ++ a :: l₂).dropWhile (fun w ↦ decide (w ≠ a))).drop 1 = l₂ := by
      intro l₁ l₂ a
      induction l₁ with
      | nil =>
        intro _
        rw [List.nil_append, List.dropWhile_cons]
        simp
      | cons x xs ih =>
        intro hnot
        have hne : x ≠ a := fun h ↦ hnot (h ▸ List.mem_cons_self)
        have hnot' : a ∉ xs := fun h ↦ hnot (List.mem_cons_of_mem x h)
        rw [List.cons_append, List.dropWhile_cons, decide_eq_true hne]
        simp only [↓reduceIte, ih hnot']
    have htake_eq : ∀ (idx : ℕ) (hidx : idx < W.length),
        W.takeWhile (fun w ↦ decide (w ≠ W[idx]'hidx)) = W.take idx := by
      intro idx hidx
      have hsplit : W.take idx ++ W[idx]'hidx :: W.drop (idx + 1) = W := by
        rw [List.getElem_cons_drop, List.take_append_drop]
      have hnotmem : W[idx]'hidx ∉ W.take idx := by
        intro hmem
        obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hmem
        have hjlt : j < idx := by rw [List.length_take] at hj; omega
        have hjW : j < W.length := hjlt.trans hidx
        rw [List.getElem_take] at hEq
        have := (List.Nodup.getElem_inj_iff hnodupW).mp hEq
        omega
      simpa only [hsplit] using htake_aux (W.take idx) (W.drop (idx + 1)) (W[idx]'hidx) hnotmem
    have hdrop_eq : ∀ (idx : ℕ) (hidx : idx < W.length),
        (W.dropWhile (fun w ↦ decide (w ≠ W[idx]'hidx))).drop 1 = W.drop (idx + 1) := by
      intro idx hidx
      have hsplit : W.take idx ++ W[idx]'hidx :: W.drop (idx + 1) = W := by
        rw [List.getElem_cons_drop, List.take_append_drop]
      have hnotmem : W[idx]'hidx ∉ W.take idx := by
        intro hmem
        obtain ⟨j, hj, hEq⟩ := List.getElem_of_mem hmem
        have hjlt : j < idx := by rw [List.length_take] at hj; omega
        have hjW : j < W.length := hjlt.trans hidx
        rw [List.getElem_take] at hEq
        have := (List.Nodup.getElem_inj_iff hnodupW).mp hEq
        omega
      simpa only [hsplit] using hdrop_aux (W.take idx) (W.drop (idx + 1)) (W[idx]'hidx) hnotmem
    have hex_fin_bad : ∀ (ws : List (List Bool)),
        (∀ w ∈ ws, ∃ s : ℕ, badAtStage s ((seq k).val ++ w) (k + 2) = true) →
        ∃ s : ℕ, ws.all (fun w ↦ badAtStage s ((seq k).val ++ w) (k + 2)) = true := by
      intro ws
      induction ws with
      | nil => intro _; exact ⟨0, rfl⟩
      | cons a as ih =>
        intro hall
        obtain ⟨s₁, hs₁⟩ := hall a (by simp)
        obtain ⟨s₂, hs₂⟩ := ih (fun w hw ↦ hall w (by simp [hw]))
        refine ⟨max s₁ s₂, ?_⟩
        rw [List.all_cons, hbad_mono (le_max_left s₁ s₂) hs₁, Bool.true_and, List.all_eq_true]
        intro w hw
        exact hbad_mono (le_max_right s₁ s₂) ((List.all_eq_true.mp hs₂) w hw)
    have hdec_false : ∀ s : ℕ, decPred ((k, false), s) ↔
        (W.takeWhile (fun w ↦ decide (w ≠ if X k = false then τ₀ else τ₁))).all
          (fun w ↦ badAtStage s ((seq k).val ++ w) (k + 2)) = true := fun s ↦ by
      change (if false = false then
        (W.takeWhile (fun w ↦ decide (w ≠ pref.drop (blockStart k)))).all
          (fun w ↦ badAtStage s (pref.take (blockStart k) ++ w) (k + 2)) = true
        else _) ↔ _
      simp [hσ_eq, hτ_eq]
    have hdec_true : ∀ s : ℕ, decPred ((k, true), s) ↔
        ((W.dropWhile (fun w ↦ decide (w ≠ if X k = false then τ₀ else τ₁))).drop 1).all
          (fun w ↦ badAtStage s ((seq k).val ++ w) (k + 2)) = true := fun s ↦ by
      change (if true = false then _ else
        ((W.dropWhile (fun w ↦ decide (w ≠ pref.drop (blockStart k)))).drop 1).all
          (fun w ↦ badAtStage s (pref.take (blockStart k) ++ w) (k + 2)) = true) ↔ _
      simp [hσ_eq, hτ_eq]
    have hi₀₁ : i₀ < i₁ := hspec.1
    have hi₀W : i₀ < W.length := h₀
    have hi₁W : i₁ < W.length := h₁
    cases hb : b
    · simp only [hdec_false]
      cases hXk : X k
      · simp only [true_iff, ↓reduceIte, τ₀, htake_eq i₀ h₀]
        refine hex_fin_bad (W.take i₀) fun w hw ↦ ?_
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        have hjlt : j < i₀ := by rw [List.length_take] at hj; omega
        have hjW : j < W.length := hjlt.trans h₀
        rw [List.getElem_take]
        exact (hbad_iff ((seq k).val ++ W[j]'hjW) (k + 2)).mp (hspec.2.2.2.1 j hjW hjlt)
      · simp only [Bool.true_eq_false, false_iff, ↓reduceIte, τ₁, htake_eq i₁ h₁, not_exists]
        intro s hall
        have hmem₀ : τ₀ ∈ W.take i₁ := by
          have hlt' : i₀ < (W.take i₁).length := by rw [List.length_take]; omega
          have hEq : (W.take i₁)[i₀]'hlt' = τ₀ := List.getElem_take
          exact hEq ▸ List.getElem_mem hlt'
        have hbad₀ : badAtStage s ((seq k).val ++ τ₀) (k + 2) = true :=
          List.all_eq_true.mp hall τ₀ hmem₀
        have hlt₀ := (hbad_iff ((seq k).val ++ τ₀) (k + 2)).mpr ⟨s, hbad₀⟩
        exact not_lt_of_ge hspec.2.1 hlt₀
    · simp only [hdec_true]
      cases hXk : X k
      · simp only [Bool.false_eq_true, false_iff, ↓reduceIte, τ₀, hdrop_eq i₀ h₀, not_exists]
        intro s hall
        have hmem₁ : τ₁ ∈ W.drop (i₀ + 1) := by
          have hlt' : i₁ - (i₀ + 1) < (W.drop (i₀ + 1)).length := by rw [List.length_drop]; omega
          have hEq : (W.drop (i₀ + 1))[i₁ - (i₀ + 1)]'hlt' = τ₁ := by
            rw [List.getElem_drop]
            congr 1
            omega
          exact hEq ▸ List.getElem_mem hlt'
        have hbad₁ : badAtStage s ((seq k).val ++ τ₁) (k + 2) = true :=
          List.all_eq_true.mp hall τ₁ hmem₁
        have hlt₁ := (hbad_iff ((seq k).val ++ τ₁) (k + 2)).mpr ⟨s, hbad₁⟩
        exact not_lt_of_ge hspec.2.2.1 hlt₁
      · simp only [true_iff, Bool.true_eq_false, ↓reduceIte, τ₁, hdrop_eq i₁ h₁]
        refine hex_fin_bad (W.drop (i₁ + 1)) fun w hw ↦ ?_
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hw
        have hjlt : i₁ + 1 + j < W.length := by rw [List.length_drop] at hj; omega
        rw [List.getElem_drop]
        exact (hbad_iff ((seq k).val ++ W[i₁ + 1 + j]'hjlt) (k + 2)).mp
          (hspec.2.2.2.2 (i₁ + 1 + j) hjlt (by omega))
  -- Show decPred is ComputablePredIn {(boolSeqSet Z).oracle}, hence graph of X is REPredIn.
  have hdec_comp : ComputablePredIn {(boolSeqSet Z).oracle} decPred := by
    let rawPred : ((ℕ × Bool) × ℕ) × List Bool → Bool := fun x ↦
      let k := x.1.1.1
      let b := x.1.1.2
      let s := x.1.2
      let pref := x.2
      let σ := pref.take (blockStart k)
      let τ := pref.drop (blockStart k)
      let W := wordsOfLength (k + 3)
      if b = false then
        (W.takeWhile (fun w ↦ decide (w ≠ τ))).all (fun w ↦ badAtStage s (σ ++ w) (k + 2))
      else
        ((W.dropWhile (fun w ↦ decide (w ≠ τ))).drop 1).all
          (fun w ↦ badAtStage s (σ ++ w) (k + 2))
    have hpow2 : Primrec (fun n : ℕ ↦ 2 ^ n) := by
      refine (Primrec.nat_rec₁ 1
        (Primrec.nat_mul.comp Primrec.snd (Primrec.const 2)).to₂).of_eq fun n ↦ ?_
      induction n with
      | zero => rfl
      | succ n ih => simp [Nat.pow_succ, ih]
    have hbad_prim : Primrec (fun p : (ℕ × List Bool) × ℕ ↦ badAtStage p.1.1 p.1.2 p.2) := by
      have hs : Primrec (fun p : (ℕ × List Bool) × ℕ ↦ p.1.1) := Primrec.fst.comp Primrec.fst
      have hu : Primrec (fun p : (ℕ × List Bool) × ℕ ↦ p.1.2) := Primrec.snd.comp Primrec.fst
      have hd : Primrec (fun p : (ℕ × List Bool) × ℕ ↦ p.2) := Primrec.snd
      have hN : Primrec (fun p : (ℕ × List Bool) × ℕ ↦
          max p.1.2.length (maxLenList (L p.1.1))) :=
        Primrec.nat_max.comp (Primrec.list_length.comp hu)
          (primrec_maxLenList.comp (hLprim.comp hs))
      have hlhs := Primrec.nat_mul.comp
        (Primrec.nat_sub.comp (hpow2.comp hd) (Primrec.const 1))
        (hpow2.comp (Primrec.nat_sub.comp hN (Primrec.list_length.comp hu)))
      have hrhs := Primrec.nat_mul.comp (hpow2.comp hd)
        (primrec_cylCoverCount.comp (hLprim.comp hs) hu)
      exact (Primrec.nat_lt.comp hlhs hrhs).decide
    have hraw_prim : Primrec rawPred := by
      have htakeWhile : Primrec₂ (fun (ws : List (List Bool)) (τ : List Bool) ↦
          ws.takeWhile (fun w ↦ decide (w ≠ τ))) := by
        have hcons : Primrec₂ (fun (q : List (List Bool) × List Bool)
            (p : List Bool × List (List Bool) × List (List Bool)) ↦
            if decide (p.1 ≠ q.2) = true then p.1 :: p.2.2 else []) :=
          (Primrec.ite
            (Primrec.eq.comp
              ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
                (Primrec.snd.comp Primrec.fst)).not.decide)
              (Primrec.const true))
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
            (Primrec.const [])).to₂
        refine (Primrec.list_rec Primrec.fst (Primrec.const []) hcons).of_eq fun ⟨ws, τ⟩ ↦ ?_
        induction ws with
        | nil => rfl
        | cons a as ih =>
          dsimp only at ih ⊢
          rw [List.takeWhile_cons, ih]
      have hdropWhile : Primrec₂ (fun (ws : List (List Bool)) (τ : List Bool) ↦
          ws.dropWhile (fun w ↦ decide (w ≠ τ))) := by
        have hcons : Primrec₂ (fun (q : List (List Bool) × List Bool)
            (p : List Bool × List (List Bool) × List (List Bool)) ↦
            if decide (p.1 ≠ q.2) = true then p.2.2 else p.1 :: p.2.1) :=
          (Primrec.ite
            (Primrec.eq.comp
              ((Primrec.eq.comp (Primrec.fst.comp Primrec.snd)
                (Primrec.snd.comp Primrec.fst)).not.decide)
              (Primrec.const true))
            (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
            (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
              (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))).to₂
        refine (Primrec.list_rec Primrec.fst (Primrec.const []) hcons).of_eq fun ⟨ws, τ⟩ ↦ ?_
        induction ws with
        | nil => rfl
        | cons a as ih =>
          dsimp only at ih ⊢
          rw [List.dropWhile_cons, ih]
      have hallBad : Primrec (fun p : (ℕ × List Bool × ℕ) × List (List Bool) ↦
          p.2.all (fun w ↦ badAtStage p.1.1 (p.1.2.1 ++ w) p.1.2.2)) := by
        have hR : PrimrecRel (fun (w : List Bool) (ctx : ℕ × List Bool × ℕ) ↦
            badAtStage ctx.1 (ctx.2.1 ++ w) ctx.2.2 = true) :=
          Primrec.eq.comp
            (hbad_prim.comp
              (((Primrec.fst.comp Primrec.snd).pair
                (Primrec.list_append.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
                  Primrec.fst)).pair
                (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
            (Primrec.const true)
        refine ((PrimrecRel.forall_mem_list hR).comp Primrec.snd Primrec.fst).decide.of_eq
          fun p ↦ ?_
        apply Bool.eq_iff_iff.mpr
        simp [List.all_eq_true]
      have hk : Primrec (fun x : ((ℕ × Bool) × ℕ) × List Bool ↦ x.1.1.1) :=
        Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
      have hb : Primrec (fun x : ((ℕ × Bool) × ℕ) × List Bool ↦ x.1.1.2) :=
        Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
      have hs : Primrec (fun x : ((ℕ × Bool) × ℕ) × List Bool ↦ x.1.2) :=
        Primrec.snd.comp Primrec.fst
      have hpref : Primrec (fun x : ((ℕ × Bool) × ℕ) × List Bool ↦ x.2) := Primrec.snd
      have hσ : Primrec (fun x : ((ℕ × Bool) × ℕ) × List Bool ↦ x.2.take (blockStart x.1.1.1)) :=
        Primrec.list_take.comp (primrec_blockStart.comp hk) hpref
      have hτ : Primrec (fun x : ((ℕ × Bool) × ℕ) × List Bool ↦ x.2.drop (blockStart x.1.1.1)) :=
        Primrec.list_drop.comp (primrec_blockStart.comp hk) hpref
      have hW : Primrec (fun x : ((ℕ × Bool) × ℕ) × List Bool ↦ wordsOfLength (x.1.1.1 + 3)) :=
        primrec_wordsOfLength.comp (Primrec.nat_add.comp hk (Primrec.const 3))
      have hctx : Primrec (fun x : ((ℕ × Bool) × ℕ) × List Bool ↦
          (x.1.2, x.2.take (blockStart x.1.1.1), x.1.1.1 + 2)) :=
        hs.pair (hσ.pair (Primrec.nat_add.comp hk (Primrec.const 2)))
      have hleft := hallBad.comp (hctx.pair (htakeWhile.comp hW hτ))
      have hright := hallBad.comp (hctx.pair
        (Primrec.list_drop.comp (Primrec.const 1) (hdropWhile.comp hW hτ)))
      exact Primrec.ite (Primrec.eq.comp hb (Primrec.const false)) hleft hright
    have hZpref_comp : ComputableIn {(boolSeqSet Z).oracle}
        (fun q : (ℕ × Bool) × ℕ ↦ prefixWord Z (blockStart (q.1.1 + 1))) :=
      (computableIn_prefixWord (computableIn_self_boolSeqSet Z)).comp
        (primrec_blockStart.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))).computableIn
    have hcomp_bool : ComputableIn {(boolSeqSet Z).oracle}
        (fun q : (ℕ × Bool) × ℕ ↦ rawPred (q, prefixWord Z (blockStart (q.1.1 + 1)))) :=
      hraw_prim.computableIn.comp (ComputableIn.id.pair hZpref_comp)
    refine computablePredIn_iff.mpr ⟨_, hcomp_bool, fun q ↦ ?_⟩
    dsimp only [decPred, rawPred]
    split_ifs <;> rfl
  have hre_graph : REPredIn {(boolSeqSet Z).oracle} (fun p : ℕ × Bool ↦ X p.1 = p.2) := by
    have hex := hdec_comp.rePredIn_exists_nat
    exact hex.of_eq fun p ↦ (hgraph p.1 p.2).symm
  rw [(boolSeqSet Z).oracle_eq_indicator] at hre_graph ⊢
  exact computableIn_iff_rePredIn_graph.mpr hre_graph

end MainTheorem

end PaperLib.Computability

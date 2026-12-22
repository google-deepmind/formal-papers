module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure
public import PaperLib.Combinatorics.SetFamily.UpwardShift

import PaperLib.Combinatorics.BooleanFunction.SpreadThreshold

/-!
# Ahlswede–Khachatrian Shift Families, Weights, and Unimodality

This module introduces the Ahlswede–Khachatrian $t$-intersecting shift families
`Finset.akFamily n t r`, their exact-support $p$-biased product measures
`Finset.akMeasure t r p`, the discrete weighted extremal maximum `Finset.weightedTInterMax n t p`,
and the optimal $(1 / s)$-biased shift index `Finset.akShiftIdx s t`, together with their
`@[simp]` APIs, binomial difference formulas, unimodality characterization, and ground-set
stabilization at $p = 1 / s$.

## Main declarations

- `Finset.akFamily`, `Finset.akFamily_def`, `Finset.mem_akFamily`,
  `Finset.isTIntersecting_akFamily`: Ahlswede–Khachatrian $t$-intersecting families on `Fin n`.
- `Finset.akMeasure`, `Finset.akMeasure_def`, `Finset.akMeasure_nonneg`,
  `Finset.akMeasure_le_one`, `Finset.pBiasedMeasure_eq_sum_slice`,
  `Finset.pBiasedMeasure_akFamily_eq_akMeasure`, `Finset.akMeasure_eq_sum_choose`,
  `Finset.akMeasure_zero`, `Finset.akMeasure_succ_sub_akMeasure`: slice decomposition,
  $n$-independence, binomial evaluation, $r = 0$ value, and adjacent-difference identity.
- `Finset.weightedTInterMax`, `Finset.weightedTInterMax_def`, `Finset.weightedTInterMax_of_lt`,
  `Finset.akMeasure_le_weightedTInterMax`, `Finset.weightedTInterMax_nonneg`,
  `Finset.weightedTInterMax_mono_left`, `Finset.weightedTInterMax_zero_right`,
  `Finset.weightedTInterMax_eq_akMeasure_of_le`, `Finset.weightedTInterMax_eq_akMeasure_half_le`:
  weighted maximum over fitting shift families and unimodal interval characterization.
- `Finset.akShiftIdx`, `Finset.akShiftIdx_def`, `Finset.akShiftIdx_of_le`,
  `Finset.akShiftIdx_le_iff`, `Finset.akShiftIdx_spec`, `Finset.mul_akShiftIdx_add_le`,
  `Finset.weightedTInterMax_inv_nat_eq_akMeasure`, `Finset.weightedTInterMax_inv_nat_congr`:
  $(1 / s)$-threshold index, real-ceiling equivalence, linear upper bound
  `(s - 2) * (t + 2 * akShiftIdx s t) ≤ s * t`, and ground-set stabilization.

## References

* Peter Frankl, Andrey Kupavskii, *Intersection problems and a correlation inequality for
  integer sequences*, arXiv:2408.08221 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Finset

/-! ### 1. Ahlswede–Khachatrian families, $p$-biased measures, and shift index -/

section WeightedDefinitions

/-- The Ahlswede–Khachatrian $t$-intersecting shift family
$\mathcal{F}_{t,r} = \{A \subseteq \mathrm{Fin}\, n \mid t + r \le |A \cap [t + 2r]|\}$. -/
def akFamily (n t r : ℕ) : Finset (Finset (Fin n)) :=
  univ.filter fun A : Finset (Fin n) ↦ t + r ≤ #(A ∩ finInitialSegment n (t + 2 * r))

/-- Definitional unfolding of `Finset.akFamily`. -/
theorem akFamily_def (n t r : ℕ) :
    akFamily n t r =
      univ.filter fun A : Finset (Fin n) ↦ t + r ≤ #(A ∩ finInitialSegment n (t + 2 * r)) := rfl

/-- Membership characterization for `Finset.akFamily`. -/
@[simp, grind =] theorem mem_akFamily {n t r : ℕ} {A : Finset (Fin n)} :
    A ∈ akFamily n t r ↔ t + r ≤ #(A ∩ finInitialSegment n (t + 2 * r)) := by
  simp [akFamily_def]

/-- Whenever `t + 2 * r ≤ n`, `Finset.akFamily n t r` is `t`-intersecting. -/
theorem isTIntersecting_akFamily {n t r : ℕ} (h : t + 2 * r ≤ n) :
    (akFamily n t r : Set (Finset (Fin n))).IsTIntersecting t := by
  intro A hA B hB
  rw [mem_coe, mem_akFamily] at hA hB
  set S := finInitialSegment n (t + 2 * r)
  have hsub : A ∩ S ∪ B ∩ S ⊆ S := union_subset inter_subset_right inter_subset_right
  have hS_card : #S = t + 2 * r := card_finInitialSegment_of_le h
  have hunion : #(A ∩ S ∪ B ∩ S) ≤ t + 2 * r := hS_card ▸ card_le_card hsub
  have hcu := card_union_add_card_inter (A ∩ S) (B ∩ S)
  have hinter : #((A ∩ S) ∩ (B ∩ S)) ≤ #(A ∩ B) :=
    card_le_card (inter_subset_inter inter_subset_left inter_subset_left)
  omega

/-- The $p$-biased Ahlswede–Khachatrian measure $\mu_p(\mathcal{F}_{t,r})$ evaluated on the exact
support `Fin (t + 2 * r)`. -/
noncomputable def akMeasure (t r : ℕ) (p : ℝ) : ℝ :=
  BooleanFunction.pBiasedMeasure p (akFamily (t + 2 * r) t r : Set (Finset (Fin (t + 2 * r))))

/-- Definitional unfolding of `Finset.akMeasure`. -/
theorem akMeasure_def (t r : ℕ) (p : ℝ) :
    akMeasure t r p =
      BooleanFunction.pBiasedMeasure p
        (akFamily (t + 2 * r) t r : Set (Finset (Fin (t + 2 * r)))) := rfl

/-- Nonnegativity of `Finset.akMeasure t r p` for `p ∈ [0, 1]`. -/
theorem akMeasure_nonneg (t r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ akMeasure t r p := by
  rw [akMeasure_def]
  exact BooleanFunction.pBiasedMeasure_nonneg ⟨hp0, hp1⟩ _

/-- Upper bound `akMeasure t r p ≤ 1` for `p ∈ [0, 1]`. -/
theorem akMeasure_le_one (t r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    akMeasure t r p ≤ 1 := by
  rw [akMeasure_def]
  exact BooleanFunction.pBiasedMeasure_le_one ⟨hp0, hp1⟩ _

/-- The Filmus–Ahlswede–Khachatrian weighted $t$-intersection maximum
`max_{0 ≤ r ≤ (n - t) / 2} akMeasure t r p` (and `0` when `n < t`). -/
noncomputable def weightedTInterMax (n t : ℕ) (p : ℝ) : ℝ :=
  if n < t then 0
  else ((Finset.Iic ((n - t) / 2)).image fun r ↦ akMeasure t r p).max'
    (Finset.image_nonempty.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩)

/-- Definitional unfolding of `Finset.weightedTInterMax`. -/
theorem weightedTInterMax_def (n t : ℕ) (p : ℝ) :
    weightedTInterMax n t p =
      if n < t then 0
      else ((Finset.Iic ((n - t) / 2)).image fun r ↦ akMeasure t r p).max'
        (Finset.image_nonempty.mpr ⟨0, Finset.mem_Iic.mpr (Nat.zero_le _)⟩) := rfl

/-- When `n < t`, `Finset.weightedTInterMax n t p = 0`. -/
@[simp] theorem weightedTInterMax_of_lt {n t : ℕ} (h : n < t) (p : ℝ) :
    weightedTInterMax n t p = 0 := by
  rw [weightedTInterMax_def, ite_eq_left h]

/-- Every fitting shift family `akMeasure t r p` (`t + 2 * r ≤ n`) is at most
`weightedTInterMax n t p`. -/
theorem akMeasure_le_weightedTInterMax {n t r : ℕ} (p : ℝ) (h : t + 2 * r ≤ n) :
    akMeasure t r p ≤ weightedTInterMax n t p := by
  have hnot : ¬ n < t := by omega
  have hr : r ∈ Finset.Iic ((n - t) / 2) := Finset.mem_Iic.mpr (by omega)
  rw [weightedTInterMax_def, ite_eq_right hnot]
  exact Finset.le_max' _ _ (Finset.mem_image_of_mem (fun r ↦ akMeasure t r p) hr)

/-- Whenever `p ∈ [0, 1]`, `0 ≤ weightedTInterMax n t p`. -/
theorem weightedTInterMax_nonneg {n t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ weightedTInterMax n t p := by
  by_cases h : n < t
  · rw [weightedTInterMax_of_lt h]
  · exact (akMeasure_nonneg t 0 hp0 hp1).trans (akMeasure_le_weightedTInterMax p (by omega))

/-- Left monotonicity of `Finset.weightedTInterMax` in the ground cardinality `n`. -/
theorem weightedTInterMax_mono_left {m n t : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hmn : m ≤ n) : weightedTInterMax m t p ≤ weightedTInterMax n t p := by
  by_cases hm : m < t
  · rw [weightedTInterMax_of_lt hm]; exact weightedTInterMax_nonneg hp0 hp1
  · have hn : ¬ n < t := by omega
    rw [weightedTInterMax_def, ite_eq_right hm, weightedTInterMax_def, ite_eq_right hn]
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hy
    rw [Finset.mem_Iic] at hr
    exact Finset.le_max' _ _
      (Finset.mem_image_of_mem (fun r ↦ akMeasure t r p) (Finset.mem_Iic.mpr (by omega)))

/-- The nonnegative Ahlswede–Khachatrian threshold index
$\max\bigl(0, \lceil (t - s + 1) / (s - 2) \rceil\bigr)$ for $s \ge 3$. -/
def akShiftIdx (s t : ℕ) : ℕ :=
  if s ≤ 2 ∨ t ≤ s - 1 then 0 else (t - 2) / (s - 2)

/-- Definitional unfolding of `Finset.akShiftIdx`. -/
theorem akShiftIdx_def (s t : ℕ) :
    akShiftIdx s t = if s ≤ 2 ∨ t ≤ s - 1 then 0 else (t - 2) / (s - 2) := rfl

/-- When `s ≤ 2` or `t ≤ s - 1`, `Finset.akShiftIdx s t = 0`. -/
@[simp] theorem akShiftIdx_of_le {s t : ℕ} (h : s ≤ 2 ∨ t ≤ s - 1) : akShiftIdx s t = 0 := by
  rw [akShiftIdx_def, ite_eq_left h]

/-- Universal characterization of `akShiftIdx s t ≤ r` for `3 ≤ s`. -/
theorem akShiftIdx_le_iff {s t r : ℕ} (hs : 3 ≤ s) :
    akShiftIdx s t ≤ r ↔ (t : ℤ) - (s : ℤ) + 1 ≤ ((s : ℤ) - 2) * (r : ℤ) := by
  rw [akShiftIdx_def]
  by_cases hts : t ≤ s - 1
  · have hs0 : (0 : ℤ) ≤ (s : ℤ) - 2 := by omega
    have hpos : (0 : ℤ) ≤ ((s : ℤ) - 2) * (r : ℤ) := mul_nonneg hs0 (Int.natCast_nonneg r)
    rw [ite_eq_left (Or.inr hts)]
    have hneg : (t : ℤ) - (s : ℤ) + 1 ≤ 0 := by omega
    exact iff_of_true (Nat.zero_le r) (hneg.trans hpos)
  · have hnot : ¬ (s ≤ 2 ∨ t ≤ s - 1) := by omega
    rw [ite_eq_right hnot]
    have hs2 : 0 < s - 2 := by omega
    have hiff : (t - 2) / (s - 2) ≤ r ↔ t - 2 ≤ (s - 2) * r + (s - 3) := by
      have hdm := Nat.div_add_mod (t - 2) (s - 2)
      have hmod := Nat.mod_lt (t - 2) hs2
      constructor
      · intro hdiv
        have hmul := Nat.mul_le_mul_left (s - 2) hdiv
        omega
      · intro hmul
        by_contra! hgt
        have hlt : r + 1 ≤ (t - 2) / (s - 2) := by omega
        have hmul' := Nat.mul_le_mul_left (s - 2) hlt
        rw [Nat.mul_add, Nat.mul_one] at hmul'
        omega
    have hz : t - 2 ≤ (s - 2) * r + (s - 3) ↔
        (t : ℤ) - (s : ℤ) + 1 ≤ ((s : ℤ) - 2) * (r : ℤ) := by
      zify [show 2 ≤ t by omega, show 2 ≤ s by omega, hs]
      constructor <;> intro h <;> linarith
    exact hiff.trans hz

/-- Real-ceiling identity for `Finset.akShiftIdx` when `3 ≤ s`. -/
theorem akShiftIdx_spec {s t : ℕ} (hs : 3 ≤ s) :
    akShiftIdx s t = Int.toNat (max 0 ⌈((t : ℝ) - (s : ℝ) + 1) / ((s : ℝ) - 2)⌉) := by
  have hs2 : (0 : ℝ) < (s : ℝ) - 2 := by
    have : (3 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hiff : ∀ r : ℕ, akShiftIdx s t ≤ r ↔
      Int.toNat (max 0 ⌈((t : ℝ) - (s : ℝ) + 1) / ((s : ℝ) - 2)⌉) ≤ r := by
    intro r
    rw [akShiftIdx_le_iff hs, Int.toNat_le, max_le_iff, Int.ceil_le, div_le_iff₀ hs2]
    have hr0 : (0 : ℤ) ≤ r := Int.natCast_nonneg r
    have hz : (t : ℤ) - (s : ℤ) + 1 ≤ ((s : ℤ) - 2) * (r : ℤ) ↔
        (t : ℝ) - (s : ℝ) + 1 ≤ (r : ℝ) * ((s : ℝ) - 2) := by
      rw [← Int.cast_le (R := ℝ)]; push_cast; rw [mul_comm]
    exact hz.trans ⟨fun h ↦ ⟨hr0, h⟩, fun h ↦ h.2⟩
  exact le_antisymm ((hiff _).mpr le_rfl) ((hiff _).mp le_rfl)

/-- Linear upper bound `(s - 2) * (t + 2 * akShiftIdx s t) ≤ s * t` whenever `3 ≤ s`. -/
theorem mul_akShiftIdx_add_le {s t : ℕ} (hs : 3 ≤ s) :
    (s - 2) * (t + 2 * akShiftIdx s t) ≤ s * t := by
  by_cases hts : t ≤ s - 1
  · rw [akShiftIdx_of_le (Or.inr hts), mul_zero, add_zero]
    exact Nat.mul_le_mul_right t (by omega)
  · have hnot : ¬ (s ≤ 2 ∨ t ≤ s - 1) := by omega
    rw [akShiftIdx_def, ite_eq_right hnot]
    have hmul : (s - 2) * ((t - 2) / (s - 2)) ≤ t - 2 := Nat.mul_div_le (t - 2) (s - 2)
    have hmul' : (s - 2) * (2 * ((t - 2) / (s - 2))) ≤ 2 * (t - 2) := by nlinarith
    have hst : (s - 2) * t + 2 * (t - 2) ≤ s * t := by
      zify [show 2 ≤ s by omega, show 2 ≤ t by omega]
      nlinarith
    calc (s - 2) * (t + 2 * ((t - 2) / (s - 2)))
        = (s - 2) * t + (s - 2) * (2 * ((t - 2) / (s - 2))) := by ring
      _ ≤ (s - 2) * t + 2 * (t - 2) := Nat.add_le_add_left hmul' _
      _ ≤ s * t := hst

end WeightedDefinitions

/-! ### 2. Slice decomposition, exact measure identity, and adjacent difference -/

section BinomialAndDifference

/-- Decomposition of the $p$-biased product measure of any family on `Fin n` into uniform slices. -/
theorem pBiasedMeasure_eq_sum_slice {n : ℕ} (p : ℝ) (ℬ : Finset (Finset (Fin n))) :
    BooleanFunction.pBiasedMeasure p (ℬ : Set (Finset (Fin n))) =
      ∑ k ∈ Icc 0 n, (#(ℬ # k) : ℝ) * (p ^ k * (1 - p) ^ (n - k)) := by
  classical
  rw [BooleanFunction.pBiasedMeasure_def]
  have hsum_part :
      (∑ k ∈ Icc 0 n, ∑ A ∈ univ with #A = k,
        if A ∈ (ℬ : Set (Finset (Fin n))) then BooleanFunction.pBiasedWeight p A else 0) =
      ∑ A : Finset (Fin n),
        if A ∈ (ℬ : Set (Finset (Fin n))) then BooleanFunction.pBiasedWeight p A else 0 :=
    Finset.sum_fiberwise_of_maps_to
      (fun A _ ↦ mem_Icc.mpr ⟨Nat.zero_le _, by simpa using A.card_le_univ⟩) _
  rw [← hsum_part]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [← sum_filter]
  have hsub : (univ.filter fun A : Finset (Fin n) ↦ #A = k).filter
      (fun A ↦ A ∈ (ℬ : Set (Finset (Fin n)))) = ℬ # k := by
    ext A; simp [mem_slice, and_comm]
  rw [hsub, sum_congr rfl fun A hA ↦ by
    rw [BooleanFunction.pBiasedWeight_def, (mem_slice.mp hA).2, Fintype.card_fin]]
  rw [sum_const, nsmul_eq_mul]

private noncomputable def splitSuffixEquiv (m k : ℕ) :
    (Finset (Fin m) × Finset (Fin k)) ≃ Finset (Fin m ⊕ Fin k) :=
  let inlEmb : Fin m ↪ Fin m ⊕ Fin k := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : Fin k ↪ Fin m ⊕ Fin k := ⟨Sum.inr, Sum.inr_injective⟩
  ⟨fun q ↦ q.1.map inlEmb ∪ q.2.map inrEmb,
   fun A ↦ (A.preimage Sum.inl Sum.inl_injective.injOn,
     A.preimage Sum.inr Sum.inr_injective.injOn),
   fun q ↦ by ext1 <;> ext z <;> simp [inlEmb, inrEmb],
   fun A ↦ by ext x; rcases x with x | y <;> simp [inlEmb, inrEmb]⟩

private lemma card_splitSuffixEquiv {m k : ℕ} (B : Finset (Fin m)) (C : Finset (Fin k)) :
    #(splitSuffixEquiv m k (B, C)) = #B + #C := by
  let inlEmb : Fin m ↪ Fin m ⊕ Fin k := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : Fin k ↪ Fin m ⊕ Fin k := ⟨Sum.inr, Sum.inr_injective⟩
  have hdisj : Disjoint (B.map inlEmb) (C.map inrEmb) := by
    rw [disjoint_left]; intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := mem_map.mp hx1
    obtain ⟨_, _, hEq⟩ := mem_map.mp hx2
    exact Sum.inl_ne_inr hEq.symm
  change #(B.map inlEmb ∪ C.map inrEmb) = #B + #C
  rw [card_union_of_disjoint hdisj, card_map, card_map]

private lemma pBiasedWeight_splitSuffixEquiv {m k : ℕ} (p : ℝ)
    (B : Finset (Fin m)) (C : Finset (Fin k)) :
    BooleanFunction.pBiasedWeight p (splitSuffixEquiv m k (B, C)) =
      BooleanFunction.pBiasedWeight p B * BooleanFunction.pBiasedWeight p C := by
  have hcard := card_splitSuffixEquiv B C
  have hBm : #B ≤ m := by simpa using B.card_le_univ
  have hCk : #C ≤ k := by simpa using C.card_le_univ
  rw [BooleanFunction.pBiasedWeight_def, BooleanFunction.pBiasedWeight_def,
    BooleanFunction.pBiasedWeight_def, hcard, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin]
  rw [show m + k - (#B + #C) = (m - #B) + (k - #C) by omega, pow_add, pow_add]
  ring

private lemma card_inter_finInitialSegment_splitSuffix {m k n : ℕ} (hmn : m + k = n)
    (B : Finset (Fin m)) (C : Finset (Fin k)) :
    let e : Fin m ⊕ Fin k ≃ Fin n := finSumFinEquiv.trans (finCongr hmn);
    #(((splitSuffixEquiv m k (B, C)).map e.toEmbedding) ∩ finInitialSegment n m) = #B := by
  intro e
  let inlEmb : Fin m ↪ Fin m ⊕ Fin k := ⟨Sum.inl, Sum.inl_injective⟩
  let inrEmb : Fin k ↪ Fin m ⊕ Fin k := ⟨Sum.inr, Sum.inr_injective⟩
  have heq : ((splitSuffixEquiv m k (B, C)).map e.toEmbedding) ∩ finInitialSegment n m =
      (B.map inlEmb).map e.toEmbedding := by
    ext z
    simp only [splitSuffixEquiv, mem_inter, mem_map, mem_finInitialSegment, Equiv.coe_toEmbedding,
      mem_union, Equiv.coe_fn_mk]
    constructor
    · rintro ⟨⟨x, (⟨b, hb, rfl⟩ | ⟨c, _, rfl⟩), rfl⟩, hzm⟩
      · exact ⟨inlEmb b, ⟨b, hb, rfl⟩, rfl⟩
      · have hval : (e (Sum.inr c)).val = m + c.val := by simp [e]
        change (e (Sum.inr c)).val < m at hzm
        omega
    · rintro ⟨x, ⟨b, hb, rfl⟩, rfl⟩
      refine ⟨⟨Sum.inl b, Or.inl ⟨b, hb, rfl⟩, rfl⟩, ?_⟩
      simp [e, inlEmb, finSumFinEquiv_apply_left]
  rw [heq, card_map, card_map]

/-- For every `t + 2 * r ≤ n`, the $p$-biased measure of `Finset.akFamily n t r` equals
`Finset.akMeasure t r p`, independent of `n`. -/
theorem pBiasedMeasure_akFamily_eq_akMeasure {n t r : ℕ} (h : t + 2 * r ≤ n) (p : ℝ) :
    BooleanFunction.pBiasedMeasure p (akFamily n t r : Set (Finset (Fin n))) = akMeasure t r p := by
  classical
  let m := t + 2 * r
  let e : Fin m ⊕ Fin (n - m) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_cancel' h))
  rw [akMeasure_def, ← BooleanFunction.pBiasedMeasure_mapFamily e.symm p
    (akFamily n t r : Set (Finset (Fin n)))]
  rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def]
  rw [← Fintype.sum_equiv (splitSuffixEquiv m (n - m)) _ _ fun _ ↦ rfl, Fintype.sum_prod_type]
  have hsum :
      (∑ B : Finset (Fin m), ∑ C : Finset (Fin (n - m)),
        if splitSuffixEquiv m (n - m) (B, C) ∈
            BooleanFunction.mapFamily e.symm (akFamily n t r : Set (Finset (Fin n))) then
          BooleanFunction.pBiasedWeight p (splitSuffixEquiv m (n - m) (B, C)) else 0) =
      ∑ B : Finset (Fin m),
        (if B ∈ (akFamily m t r : Set (Finset (Fin m))) then
          BooleanFunction.pBiasedWeight p B else 0) *
          ∑ C : Finset (Fin (n - m)), BooleanFunction.pBiasedWeight p C := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun C _ ↦ ?_
    have hmem :
        splitSuffixEquiv m (n - m) (B, C) ∈
            BooleanFunction.mapFamily e.symm (akFamily n t r : Set (Finset (Fin n))) ↔
          B ∈ (akFamily m t r : Set (Finset (Fin m))) := by
      rw [BooleanFunction.mem_mapFamily_iff, mem_coe, mem_coe, Equiv.symm_symm,
        mem_akFamily, mem_akFamily, finInitialSegment_eq_univ (show t + 2 * r ≤ m from le_rfl),
        inter_univ]
      change t + r ≤ #(((splitSuffixEquiv m (n - m) (B, C)).map e.toEmbedding) ∩
          finInitialSegment n m) ↔ t + r ≤ #B
      rw [card_inter_finInitialSegment_splitSuffix (Nat.add_sub_cancel' h) B C]
    rw [pBiasedWeight_splitSuffixEquiv p B C]
    by_cases hB : B ∈ (akFamily m t r : Set (Finset (Fin m)))
    · rw [ite_eq_left (hmem.mpr hB), ite_eq_left hB]
    · rw [ite_eq_right (mt hmem.mp hB), ite_eq_right hB, zero_mul]
  rw [hsum]
  simp [m, BooleanFunction.sum_pBiasedWeight_eq_one]

/-- Exact binomial expansion of `Finset.akMeasure t r p`:
`∑ k ∈ Icc (t + r) (t + 2 * r), ((t + 2 * r).choose k : ℝ) * p ^ k * (1 - p) ^ (t + 2 * r - k)`. -/
theorem akMeasure_eq_sum_choose (t r : ℕ) (p : ℝ) :
    akMeasure t r p =
      ∑ k ∈ Icc (t + r) (t + 2 * r),
        ((t + 2 * r).choose k : ℝ) * p ^ k * (1 - p) ^ (t + 2 * r - k) := by
  let m := t + 2 * r
  rw [akMeasure_def, pBiasedMeasure_eq_sum_slice]
  have hsplit : Icc 0 m = range (t + r) ∪ Icc (t + r) m := by
    ext k; simp only [mem_Icc, mem_union, mem_range]; omega
  have hdisj : Disjoint (range (t + r)) (Icc (t + r) m) := by
    rw [disjoint_left]; intro k hk1 hk2; rw [mem_range] at hk1; rw [mem_Icc] at hk2; omega
  rw [hsplit, sum_union hdisj, sum_eq_zero, zero_add]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk_ge : t + r ≤ k := (mem_Icc.mp hk).1
    have hflt : (akFamily m t r) # k = powersetCard k univ := by
      ext A
      simp only [mem_slice, mem_akFamily, mem_powersetCard, subset_univ, true_and]
      rw [finInitialSegment_eq_univ (show t + 2 * r ≤ m from le_rfl), inter_univ]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hk_ge, h⟩⟩
    rw [hflt, card_powersetCard, card_univ, Fintype.card_fin]
    ring
  · intro k hk
    have hk_lt : k < t + r := mem_range.mp hk
    have hzero : #((akFamily m t r) # k) = 0 := by
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro A hA
      obtain ⟨hAmem, hAk⟩ := mem_slice.mp hA
      rw [mem_akFamily, finInitialSegment_eq_univ (show t + 2 * r ≤ m from le_rfl),
        inter_univ, hAk] at hAmem
      omega
    rw [hzero, Nat.cast_zero, zero_mul]

/-- At `r = 0`, `Finset.akMeasure t 0 p = p ^ t`. -/
@[simp] theorem akMeasure_zero (t : ℕ) (p : ℝ) : akMeasure t 0 p = p ^ t := by
  rw [akMeasure_eq_sum_choose]
  simp

private lemma akMeasure_diff_sum_pair (t r : ℕ) (p : ℝ) (htr : 1 ≤ t + r) :
    akMeasure t (r + 1) p - akMeasure t r p =
      ((t + 2 * r).choose (t + r - 1) : ℝ) * p ^ (t + r + 1) * (1 - p) ^ (r + 1) -
        ((t + 2 * r).choose (t + r) : ℝ) * p ^ (t + r) * (1 - p) ^ (r + 2) := by
  classical
  let m := t + 2 * r
  let m' := m + 2
  have hm_le : m ≤ m' := by omega
  have hm1_le : t + 2 * (r + 1) ≤ m' := by dsimp [m, m']; omega
  rw [← pBiasedMeasure_akFamily_eq_akMeasure hm_le p,
    ← pBiasedMeasure_akFamily_eq_akMeasure hm1_le p]
  let e : Fin m ⊕ Fin 2 ≃ Fin m' := finSumFinEquiv.trans (finCongr rfl)
  rw [← BooleanFunction.pBiasedMeasure_mapFamily e.symm p
      (akFamily m' t (r + 1) : Set (Finset (Fin m'))),
    ← BooleanFunction.pBiasedMeasure_mapFamily e.symm p
      (akFamily m' t r : Set (Finset (Fin m')))]
  rw [BooleanFunction.pBiasedMeasure_def, BooleanFunction.pBiasedMeasure_def]
  rw [← Fintype.sum_equiv (splitSuffixEquiv m 2) _ _ fun _ ↦ rfl,
    ← Fintype.sum_equiv (splitSuffixEquiv m 2) _ _ fun _ ↦ rfl,
    ← Finset.sum_sub_distrib, Fintype.sum_prod_type]
  have hterm : ∀ B : Finset (Fin m),
      (∑ C : Finset (Fin 2),
        ((if splitSuffixEquiv m 2 (B, C) ∈
            BooleanFunction.mapFamily e.symm (akFamily m' t (r + 1) : Set _) then
          BooleanFunction.pBiasedWeight p (splitSuffixEquiv m 2 (B, C)) else 0) -
        (if splitSuffixEquiv m 2 (B, C) ∈
            BooleanFunction.mapFamily e.symm (akFamily m' t r : Set _) then
          BooleanFunction.pBiasedWeight p (splitSuffixEquiv m 2 (B, C)) else 0))) =
      if #B = t + r - 1 then
        BooleanFunction.pBiasedWeight p B * p ^ 2
      else if #B = t + r then
        - (BooleanFunction.pBiasedWeight p B * (1 - p) ^ 2)
      else 0 := by
    intro B
    have hmem0 : ∀ C : Finset (Fin 2),
        splitSuffixEquiv m 2 (B, C) ∈
            BooleanFunction.mapFamily e.symm (akFamily m' t r : Set _) ↔
          t + r ≤ #B := fun C ↦ by
      rw [BooleanFunction.mem_mapFamily_iff, mem_coe, Equiv.symm_symm, mem_akFamily]
      change t + r ≤ #(((splitSuffixEquiv m 2 (B, C)).map e.toEmbedding) ∩
          finInitialSegment m' m) ↔ t + r ≤ #B
      rw [card_inter_finInitialSegment_splitSuffix (show m + 2 = m' from rfl) B C]
    have hmem1 : ∀ C : Finset (Fin 2),
        splitSuffixEquiv m 2 (B, C) ∈
            BooleanFunction.mapFamily e.symm (akFamily m' t (r + 1) : Set _) ↔
          t + r + 1 ≤ #B + #C := fun C ↦ by
      rw [BooleanFunction.mem_mapFamily_iff, mem_coe, Equiv.symm_symm, mem_akFamily]
      rw [show t + 2 * (r + 1) = m' from by omega, finInitialSegment_eq_univ le_rfl,
        inter_univ, card_map, card_splitSuffixEquiv]
      omega
    have hC_card : ∀ C : Finset (Fin 2), #C ≤ 2 := fun C ↦ by simpa using C.card_le_univ
    by_cases hB1 : #B = t + r - 1
    · rw [ite_eq_left hB1]
      have h0_false : ∀ C : Finset (Fin 2), ¬ t + r ≤ #B := fun _ ↦ by omega
      have h1_iff : ∀ C : Finset (Fin 2), t + r + 1 ≤ #B + #C ↔ C = univ := fun C ↦ by
        have hC := hC_card C
        rw [Finset.eq_univ_iff_forall]
        constructor
        · intro hle
          have hC2 : #C = 2 := by omega
          have heq := Finset.eq_of_subset_of_card_le (subset_univ C) (by simp [hC2])
          simp [heq]
        · intro hall
          have hCu : C = univ := Finset.eq_univ_iff_forall.mpr hall
          subst hCu; simp [Fintype.card_fin]; omega
      trans BooleanFunction.pBiasedWeight p (splitSuffixEquiv m 2 (B, univ))
      · rw [Finset.sum_eq_single (univ : Finset (Fin 2))]
        · have hu : (univ : Finset (Fin 2)) = univ := rfl
          rw [ite_eq_left ((hmem1 univ).mpr ((h1_iff univ).mpr hu)),
            ite_eq_right (mt (hmem0 univ).mp (h0_false univ)), sub_zero]
        · intro C _ hCne
          rw [ite_eq_right (mt ((h1_iff C).mp ∘ (hmem1 C).mp) hCne),
            ite_eq_right (mt (hmem0 C).mp (h0_false C)), sub_self]
        · intro hAbs; exact absurd (mem_univ _) hAbs
      · have hwu : BooleanFunction.pBiasedWeight p (univ : Finset (Fin 2)) = p ^ 2 := by
          rw [BooleanFunction.pBiasedWeight_def, card_univ, Fintype.card_fin, Nat.sub_self,
            pow_zero, mul_one]
        rw [pBiasedWeight_splitSuffixEquiv, hwu]
    · by_cases hB2 : #B = t + r
      · rw [ite_eq_right hB1, ite_eq_left hB2]
        have h0_true : ∀ C : Finset (Fin 2), t + r ≤ #B := fun _ ↦ by omega
        have h1_iff : ∀ C : Finset (Fin 2), t + r + 1 ≤ #B + #C ↔ C ≠ ∅ := fun C ↦ by
          rw [ne_eq, ← card_eq_zero]; omega
        trans - BooleanFunction.pBiasedWeight p (splitSuffixEquiv m 2 (B, ∅))
        · rw [Finset.sum_eq_single (∅ : Finset (Fin 2))]
          · have hne : ¬ ((∅ : Finset (Fin 2)) ≠ ∅) := not_not.mpr rfl
            rw [ite_eq_right (mt ((h1_iff ∅).mp ∘ (hmem1 ∅).mp) hne),
              ite_eq_left ((hmem0 ∅).mpr (h0_true ∅)), zero_sub]
          · intro C _ hCne
            rw [ite_eq_left ((hmem1 C).mpr ((h1_iff C).mpr hCne)),
              ite_eq_left ((hmem0 C).mpr (h0_true C)), sub_self]
          · intro hAbs; exact absurd (mem_univ _) hAbs
        · have hw0 : BooleanFunction.pBiasedWeight p (∅ : Finset (Fin 2)) = (1 - p) ^ 2 := by
            rw [BooleanFunction.pBiasedWeight_def, card_empty, Fintype.card_fin, Nat.sub_zero,
              pow_zero, one_mul]
          rw [pBiasedWeight_splitSuffixEquiv, hw0]
      · rw [ite_eq_right hB1, ite_eq_right hB2]
        refine sum_eq_zero fun C _ ↦ ?_
        have hiff : splitSuffixEquiv m 2 (B, C) ∈
            BooleanFunction.mapFamily e.symm (akFamily m' t (r + 1) : Set _) ↔
            splitSuffixEquiv m 2 (B, C) ∈
              BooleanFunction.mapFamily e.symm (akFamily m' t r : Set _) := by
          rw [hmem1, hmem0]
          have hC := hC_card C
          omega
        by_cases hC : splitSuffixEquiv m 2 (B, C) ∈
            BooleanFunction.mapFamily e.symm (akFamily m' t r : Set _)
        · rw [ite_eq_left (hiff.mpr hC), ite_eq_left hC, sub_self]
        · rw [ite_eq_right (mt hiff.mp hC), ite_eq_right hC, sub_self]
  simp_rw [hterm]
  have hpow1 : ∑ B : Finset (Fin m),
      (if #B = t + r - 1 then BooleanFunction.pBiasedWeight p B * p ^ 2 else 0) =
      ((m.choose (t + r - 1) : ℝ) * p ^ (t + r + 1) * (1 - p) ^ (r + 1)) := by
    rw [← sum_filter]
    have hflt : (univ.filter fun B : Finset (Fin m) ↦ #B = t + r - 1) =
        powersetCard (t + r - 1) univ := by ext B; simp
    rw [hflt, sum_congr rfl fun B hB ↦ by
      have hc : #B = t + r - 1 := (mem_powersetCard.mp hB).2
      rw [BooleanFunction.pBiasedWeight_def, hc, Fintype.card_fin]]
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
      show m - (t + r - 1) = r + 1 by omega]
    have hp2 : p ^ (t + r - 1) * p ^ 2 = p ^ (t + r + 1) := by
      rw [← pow_add, show t + r - 1 + 2 = t + r + 1 by omega]
    calc (m.choose (t + r - 1) : ℝ) * (p ^ (t + r - 1) * (1 - p) ^ (r + 1) * p ^ 2)
        = (m.choose (t + r - 1) : ℝ) * ((p ^ (t + r - 1) * p ^ 2) * (1 - p) ^ (r + 1)) := by ring
      _ = (m.choose (t + r - 1) : ℝ) * p ^ (t + r + 1) * (1 - p) ^ (r + 1) := by
          rw [hp2]; ring
  have hpow2 : ∑ B : Finset (Fin m),
      (if #B = t + r then -(BooleanFunction.pBiasedWeight p B * (1 - p) ^ 2) else 0) =
      - ((m.choose (t + r) : ℝ) * p ^ (t + r) * (1 - p) ^ (r + 2)) := by
    rw [← sum_filter]
    have hflt : (univ.filter fun B : Finset (Fin m) ↦ #B = t + r) =
        powersetCard (t + r) univ := by ext B; simp
    rw [hflt, sum_congr rfl fun B hB ↦ by
      have hc : #B = t + r := (mem_powersetCard.mp hB).2
      rw [BooleanFunction.pBiasedWeight_def, hc, Fintype.card_fin]]
    rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul,
      show m - (t + r) = r by omega]
    ring
  calc ∑ B : Finset (Fin m),
        (if #B = t + r - 1 then BooleanFunction.pBiasedWeight p B * p ^ 2
        else if #B = t + r then -(BooleanFunction.pBiasedWeight p B * (1 - p) ^ 2)
        else 0)
      = ∑ B : Finset (Fin m),
          ((if #B = t + r - 1 then BooleanFunction.pBiasedWeight p B * p ^ 2 else 0) +
          (if #B = t + r then -(BooleanFunction.pBiasedWeight p B * (1 - p) ^ 2) else 0)) := by
        refine sum_congr rfl fun B _ ↦ ?_
        by_cases h1 : #B = t + r - 1
        · have h2 : #B ≠ t + r := by omega
          rw [ite_eq_left h1, ite_eq_left h1, ite_eq_right h2, add_zero]
        · by_cases h2 : #B = t + r
          · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_left h2, zero_add]
          · rw [ite_eq_right h1, ite_eq_right h1, ite_eq_right h2, add_zero]
    _ = ((m.choose (t + r - 1) : ℝ) * p ^ (t + r + 1) * (1 - p) ^ (r + 1)) -
        ((m.choose (t + r) : ℝ) * p ^ (t + r) * (1 - p) ^ (r + 2)) := by
        rw [sum_add_distrib, hpow1, hpow2]
        ring

/-- Exact polynomial adjacent-difference identity for `Finset.akMeasure t r p`:
`akMeasure t (r + 1) p - akMeasure t r p =`
`((t + 2 * r).choose (t + r) : ℝ) / (r + 1) * p ^ (t + r) * (1 - p) ^ (r + 1) *`
`((t + 2 * r + 1) * p - (r + 1))`. -/
theorem akMeasure_succ_sub_akMeasure (t r : ℕ) (p : ℝ) :
    akMeasure t (r + 1) p - akMeasure t r p =
      ((t + 2 * r).choose (t + r) : ℝ) / (r + 1 : ℝ) * p ^ (t + r) * (1 - p) ^ (r + 1) *
        ((t + 2 * r + 1 : ℝ) * p - (r + 1 : ℝ)) := by
  rcases Nat.eq_zero_or_pos (t + r) with htr | htr
  · obtain ⟨rfl, rfl⟩ : t = 0 ∧ r = 0 := ⟨by omega, by omega⟩
    rw [akMeasure_zero, akMeasure_eq_sum_choose]
    have h12 : Icc (0 + 1) (0 + 2 * 1) = {1, 2} := by decide
    rw [h12, sum_pair (by decide)]
    norm_num
    ring
  · rw [akMeasure_diff_sum_pair t r p htr]
    have hch_nat : (r + 1) * (t + 2 * r).choose (t + r - 1) =
        (t + r) * (t + 2 * r).choose (t + r) := by
      have h2 := Nat.choose_succ_right_eq (t + 2 * r) (t + r - 1)
      have htr' : t + r - 1 + 1 = t + r := Nat.sub_add_cancel htr
      have hr' : t + 2 * r - (t + r - 1) = r + 1 := by omega
      rw [htr', hr'] at h2
      linarith
    have hch : ((t + 2 * r).choose (t + r - 1) : ℝ) =
        (t + r : ℝ) / (r + 1 : ℝ) * ((t + 2 * r).choose (t + r) : ℝ) := by
      have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
      have hcast : ((r + 1 : ℝ) * ((t + 2 * r).choose (t + r - 1) : ℝ)) =
          (t + r : ℝ) * ((t + 2 * r).choose (t + r) : ℝ) := by
        exact_mod_cast hch_nat
      field_simp [hr1]
      linarith
    have hpow_tr : p ^ (t + r + 1) = p ^ (t + r) * p := pow_succ p (t + r)
    have hpow_r2 : (1 - p) ^ (r + 2) = (1 - p) ^ (r + 1) * (1 - p) := pow_succ (1 - p) (r + 1)
    rw [hch, hpow_tr, hpow_r2]
    have hr1 : (r + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hr1]
    ring

end BinomialAndDifference

/-! ### 3. Unimodality, interval characterization, and stabilization -/

section UnimodalityAndStabilization

/-- At `t = 0`, `Finset.weightedTInterMax n 0 p = 1` for every `p ∈ [0, 1]`. -/
theorem weightedTInterMax_zero_right (n : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    weightedTInterMax n 0 p = 1 := by
  refine le_antisymm ?_ ?_
  · have hlt : ¬ n < 0 := Nat.not_lt_zero n
    rw [weightedTInterMax_def, ite_eq_right hlt]
    refine Finset.max'_le _ _ _ fun y hy ↦ ?_
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hy
    exact akMeasure_le_one 0 r hp0 hp1
  · have h1 : (1 : ℝ) = akMeasure 0 0 p := by simp [akMeasure_zero]
    rw [h1]
    exact akMeasure_le_weightedTInterMax p (by omega)

private lemma threshold_mono {t : ℕ} (ht : 1 ≤ t) :
    Monotone (fun r : ℕ ↦ ((r : ℝ) + 1) / ((t : ℝ) + 2 * r + 1)) := by
  refine monotone_nat_of_le_succ fun r ↦ ?_
  have hd1 : (0 : ℝ) < (t : ℝ) + 2 * r + 1 := by positivity
  have hd2 : (0 : ℝ) < (t : ℝ) + 2 * ((r + 1 : ℕ) : ℝ) + 1 := by positivity
  rw [div_le_div_iff₀ hd1 hd2]
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  push_cast
  nlinarith

private lemma akMeasure_le_succ_of_le (t r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hle : ((r : ℝ) + 1) / ((t : ℝ) + 2 * r + 1) ≤ p) :
    akMeasure t r p ≤ akMeasure t (r + 1) p := by
  rw [← sub_nonneg, akMeasure_succ_sub_akMeasure]
  have hden : (0 : ℝ) < (t : ℝ) + 2 * r + 1 := by positivity
  have hlin : 0 ≤ ((t : ℝ) + 2 * r + 1) * p - (r + 1 : ℝ) := by
    have hmul := (div_le_iff₀ hden).mp hle
    linarith
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  positivity

private lemma akMeasure_succ_le_of_le (t r : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hle : p ≤ ((r : ℝ) + 1) / ((t : ℝ) + 2 * r + 1)) :
    akMeasure t (r + 1) p ≤ akMeasure t r p := by
  rw [← sub_nonpos, akMeasure_succ_sub_akMeasure]
  have hden : (0 : ℝ) < (t : ℝ) + 2 * r + 1 := by positivity
  have hlin : ((t : ℝ) + 2 * r + 1) * p - (r + 1 : ℝ) ≤ 0 := by
    have hmul := (le_div_iff₀ hden).mp hle
    linarith
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hpref : 0 ≤ ((t + 2 * r).choose (t + r) : ℝ) / (r + 1 : ℝ) *
      p ^ (t + r) * (1 - p) ^ (r + 1) := by positivity
  exact mul_nonpos_of_nonneg_of_nonpos hpref hlin

/-- Piecewise interval characterization of `Finset.weightedTInterMax n t p` for `1 ≤ t`. -/
theorem weightedTInterMax_eq_akMeasure_of_le {n t r : ℕ} {p : ℝ}
    (ht : 1 ≤ t) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hr : t + 2 * r ≤ n)
    (hlo : r = 0 ∨ (r : ℝ) / ((t : ℝ) + 2 * r - 1) ≤ p)
    (hhi : r < (n - t) / 2 → p ≤ ((r : ℝ) + 1) / ((t : ℝ) + 2 * r + 1)) :
    weightedTInterMax n t p = akMeasure t r p := by
  refine le_antisymm ?_ (akMeasure_le_weightedTInterMax p hr)
  have hnot : ¬ n < t := by omega
  rw [weightedTInterMax_def, ite_eq_right hnot]
  refine Finset.max'_le _ _ _ fun y hy ↦ ?_
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
  rw [Finset.mem_Iic] at hj
  rcases le_total j r with hjr | hrj
  · have hstep : ∀ k, k < r → akMeasure t k p ≤ akMeasure t (k + 1) p := by
      intro k hk
      refine akMeasure_le_succ_of_le t k hp0 hp1 ?_
      rcases hlo with rfl | hlo'
      · omega
      · have hr1 : 1 ≤ r := by omega
        have hk_lt : k ≤ r - 1 := by omega
        have hmono := threshold_mono ht hk_lt
        dsimp only at hmono
        rw [Nat.cast_sub hr1, Nat.cast_one] at hmono
        rw [show ((r : ℝ) - 1 + 1) = (r : ℝ) by ring,
          show (t : ℝ) + 2 * ((r : ℝ) - 1) + 1 = (t : ℝ) + 2 * r - 1 by ring] at hmono
        exact hmono.trans hlo'
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hjr
    have hall : ∀ d' k', k' + d' = r → akMeasure t k' p ≤ akMeasure t r p := by
      intro d'
      induction d' with
      | zero => intro k' hk'; rw [add_zero] at hk'; rw [hk']
      | succ d' ih =>
        intro k' hk'
        exact (hstep k' (by omega)).trans (ih (k' + 1) (by omega))
    exact hall d j hd.symm
  · have hr_lt : r < (n - t) / 2 ∨ j = r := by omega
    rcases hr_lt with hr_lt | rfl
    · have hhi' := hhi hr_lt
      have hstep : ∀ k, r ≤ k → akMeasure t (k + 1) p ≤ akMeasure t k p := fun k hk ↦
        akMeasure_succ_le_of_le t k hp0 hp1 (hhi'.trans (threshold_mono ht hk))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hrj
      clear hj hrj hy
      induction d with
      | zero => simp
      | succ d ih => exact (hstep (r + d) (by omega)).trans ih
    · exact le_rfl

/-- For `1 ≤ t ≤ n` and `1 / 2 ≤ p ≤ 1`, `weightedTInterMax n t p = akMeasure t ((n - t) / 2) p`.
-/
theorem weightedTInterMax_eq_akMeasure_half_le {n t : ℕ} {p : ℝ}
    (ht : 1 ≤ t) (htn : t ≤ n) (hp0 : (1 : ℝ) / 2 ≤ p) (hp1 : p ≤ 1) :
    weightedTInterMax n t p = akMeasure t ((n - t) / 2) p := by
  refine weightedTInterMax_eq_akMeasure_of_le ht (by linarith) hp1 (by omega) ?_ (fun h ↦ by omega)
  by_cases hr0 : (n - t) / 2 = 0
  · exact Or.inl hr0
  · right
    have hr1 : 1 ≤ (n - t) / 2 := Nat.pos_of_ne_zero hr0
    have hden : (0 : ℝ) < (t : ℝ) + 2 * (((n - t) / 2 : ℕ) : ℝ) - 1 := by
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      have : (1 : ℝ) ≤ ((n - t) / 2 : ℕ) := by exact_mod_cast hr1
      linarith
    have hhalf : (((n - t) / 2 : ℕ) : ℝ) / ((t : ℝ) + 2 * (((n - t) / 2 : ℕ) : ℝ) - 1) ≤
        1 / 2 := by
      rw [div_le_div_iff₀ hden (by norm_num)]
      have : (1 : ℝ) ≤ t := by exact_mod_cast ht
      linarith
    exact hhalf.trans hp0

/-- For `3 ≤ s` and `t + 2 * akShiftIdx s t ≤ n`, `weightedTInterMax n t (1 / s)` equals
`akMeasure t (akShiftIdx s t) (1 / s)`. -/
theorem weightedTInterMax_inv_nat_eq_akMeasure {s n t : ℕ} (hs : 3 ≤ s)
    (hle : t + 2 * akShiftIdx s t ≤ n) :
    weightedTInterMax n t (1 / (s : ℝ)) = akMeasure t (akShiftIdx s t) (1 / (s : ℝ)) := by
  have hs_real : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hp0 : (0 : ℝ) ≤ 1 / (s : ℝ) := by positivity
  have hp1 : 1 / (s : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · rw [akShiftIdx_of_le (Or.inr (Nat.zero_le _)),
      weightedTInterMax_zero_right n hp0 hp1, akMeasure_zero, pow_zero]
  · refine weightedTInterMax_eq_akMeasure_of_le ht hp0 hp1 hle ?_ (fun _ ↦ ?_)
    · by_cases hr0 : akShiftIdx s t = 0
      · exact Or.inl hr0
      · right
        set r := akShiftIdx s t
        have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
        have hlt_neg : ¬ akShiftIdx s t ≤ r - 1 := by omega
        rw [akShiftIdx_le_iff hs] at hlt_neg
        have hr_sub : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := Int.ofNat_sub hr1
        rw [hr_sub] at hlt_neg
        have hmul_int : (s : ℤ) * (r : ℤ) ≤ (t : ℤ) + 2 * (r : ℤ) - 1 := by nlinarith
        have hmul_real : (s : ℝ) * (r : ℝ) ≤ (t : ℝ) + 2 * (r : ℝ) - 1 := by
          exact_mod_cast hmul_int
        have hden : (0 : ℝ) < (t : ℝ) + 2 * (r : ℝ) - 1 := by
          have : (1 : ℝ) ≤ t := by exact_mod_cast ht
          have : (1 : ℝ) ≤ r := by exact_mod_cast hr1
          linarith
        rw [div_le_div_iff₀ hden (by positivity)]
        linarith
    · set r := akShiftIdx s t
      have hle_int := (akShiftIdx_le_iff hs).mp (le_rfl : akShiftIdx s t ≤ r)
      have hmul_int : (t : ℤ) + 2 * (r : ℤ) + 1 ≤ (s : ℤ) * ((r : ℤ) + 1) := by nlinarith
      have hmul_real : (t : ℝ) + 2 * (r : ℝ) + 1 ≤ (s : ℝ) * ((r : ℝ) + 1) := by
        exact_mod_cast hmul_int
      have hden : (0 : ℝ) < (t : ℝ) + 2 * (r : ℝ) + 1 := by positivity
      rw [div_le_div_iff₀ (by positivity) hden]
      linarith

/-- Ground-set stabilization for `weightedTInterMax n t (1 / s)`: whenever `3 ≤ s`,
`t + 2 * akShiftIdx s t ≤ m`, and `m ≤ n, n'`, we have
`weightedTInterMax n t (1 / s) = weightedTInterMax n' t (1 / s)`. -/
theorem weightedTInterMax_inv_nat_congr {s m n n' t : ℕ} (hs : 3 ≤ s)
    (hm : t + 2 * akShiftIdx s t ≤ m) (hmn : m ≤ n) (hmn' : m ≤ n') :
    weightedTInterMax n t (1 / (s : ℝ)) = weightedTInterMax n' t (1 / (s : ℝ)) := by
  rw [weightedTInterMax_inv_nat_eq_akMeasure hs (hm.trans hmn),
    weightedTInterMax_inv_nat_eq_akMeasure hs (hm.trans hmn')]

end UnimodalityAndStabilization

end Finset

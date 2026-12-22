module

public import PaperLib.InformationTheory.Coding.DecreasingMonomial.Basic
public import PaperLib.InformationTheory.Coding.ReedMuller.AffineAction

import PaperLib.LinearAlgebra.Matrix.RowEchelon
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Freedom Partitions, Lower-Triangular Affine Action, and Minimum-Weight Enumeration

This module develops the freedom degree and freedom partition `InformationTheory.monomialFreedomAt`,
  `InformationTheory.monomialFreedomOn`, and `InformationTheory.monomialFreedom` of binary
  square-free monomials,
complement duality and strict monotonicity under `InformationTheory.monomialShiftLE`, the
lower-triangular
affine subgroup `InformationTheory.lowerTriangularAffineSubgroup` ($\mathrm{LTA}(m, 2)$) and its
invariance on
decreasing monomial codes, and Bardet–Dragoi–Otmani–Tillich's closed-form minimum-weight codeword
enumeration theorem `InformationTheory.weightDistribution_hammingMinDist_monomialCode`.

## Main declarations

* `InformationTheory.monomialFreedomAt`, `InformationTheory.monomialFreedomAt_def`,
  `InformationTheory.monomialFreedomAt_apply`,
  `InformationTheory.monomialFreedomAt_zero`, `InformationTheory.monomialFreedomAt_empty`,
  `InformationTheory.monomialFreedomOn`, `InformationTheory.monomialFreedomOn_def`,
  `InformationTheory.monomialFreedomOn_apply`,
  `InformationTheory.monomialFreedomOn_empty`, `InformationTheory.monomialFreedomOn_singleton`,
  `InformationTheory.monomialFreedom`, `InformationTheory.monomialFreedom_def`,
  `InformationTheory.monomialFreedom_apply`,
  `InformationTheory.monomialFreedom_empty`.
* `InformationTheory.monomialFreedomAt_eq_sub`, `InformationTheory.two_mul_monomialFreedom_add`,
  `InformationTheory.monomialFreedom_eq_sum_sub`, `InformationTheory.monomialFreedom_le`,
  `InformationTheory.lowPrefixFinset`, `InformationTheory.lowPrefixFinset_def`,
  `InformationTheory.mem_lowPrefixFinset_iff`,
  `InformationTheory.highSuffixFinset`, `InformationTheory.highSuffixFinset_def`,
  `InformationTheory.mem_highSuffixFinset_iff`,
  `InformationTheory.monomialFreedom_lowPrefixFinset`,
  `InformationTheory.monomialFreedom_highSuffixFinset`,
  `InformationTheory.monomialFreedom_compl`,
  `InformationTheory.monomialFreedom_le_of_monomialShiftLE`,
  `InformationTheory.monomialFreedom_lt_of_monomialShiftLE_ne`.
* `InformationTheory.lowerTriangularAffineSubgroup`,
  `InformationTheory.lowerTriangularAffineSubgroup_def`,
  `InformationTheory.mem_lowerTriangularAffineSubgroup_iff`,
  `InformationTheory.aglActVec_apply_of_mem_lowerTriangularAffineSubgroup`,
  `InformationTheory.aglFuncRep_monomialEval_mem_monomialCode`,
  `InformationTheory.aglFuncRep_mem_monomialCode`.
* `InformationTheory.weightDistribution_hammingMinDist_monomialCode`,
  `InformationTheory.weightDistribution_set_hammingMinDist_monomialCode`,
  `InformationTheory.weightDistribution_reedMullerCode_zmod_two`.
* `InformationTheory.monomialFreedom_zero_one_four`,
  `InformationTheory.monomialFreedom_zero_two_four`,
  `InformationTheory.weightDistribution_four_monomialCode_exampleDecreasingSetFour`.

## References

* Mohammad Rowshan, Vlad-Florin Dragoi, *Towards Weight Distribution-Aware Polar Codes*,
  arXiv:2506.15467 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Finset Matrix Submodule TauCeti
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Freedom degree and freedom partition -/

section FreedomPartition

/-- Freedom degree $\lambda_f(x_i) = |\{j \in [0, i) \mid j \notin \mathrm{ind}(f)\}|$ of a
binary square-free monomial `f : Finset (Fin m)` at coordinate `i : Fin m`. -/
def monomialFreedomAt {m : ℕ} (f : Finset (Fin m)) (i : Fin m) : ℕ :=
  (Finset.Iio i \ f).card

/-- Definitional formula for `InformationTheory.monomialFreedomAt`. -/
theorem monomialFreedomAt_def {m : ℕ} (f : Finset (Fin m)) (i : Fin m) :
    monomialFreedomAt f i = (Finset.Iio i \ f).card :=
  (rfl)

/-- Pointwise evaluation formula for `InformationTheory.monomialFreedomAt`. -/
@[grind =]
theorem monomialFreedomAt_apply {m : ℕ} (f : Finset (Fin m)) (i : Fin m) :
    monomialFreedomAt f i = (Finset.Iio i \ f).card :=
  (rfl)

/-- At coordinate `0`, the freedom degree `monomialFreedomAt f 0` is `0`. -/
@[simp, grind =]
theorem monomialFreedomAt_zero {m : ℕ} [NeZero m] (f : Finset (Fin m)) :
    monomialFreedomAt f 0 = 0 := by
  have h0 : Finset.Iio (0 : Fin m) = ∅ := by ext j; simp
  simp [monomialFreedomAt_def, h0]

/-- For the empty monomial `∅`, `monomialFreedomAt ∅ i` equals `(i : ℕ)`. -/
@[simp, grind =]
theorem monomialFreedomAt_empty {m : ℕ} (i : Fin m) :
    monomialFreedomAt (∅ : Finset (Fin m)) i = (i : ℕ) := by
  simp [monomialFreedomAt_def]

/-- Freedom partition size $|\lambda_f(g)| = \sum_{i \in g} \lambda_f(x_i)$ of `f` restricted to
a subset `g : Finset (Fin m)`. -/
def monomialFreedomOn {m : ℕ} (f g : Finset (Fin m)) : ℕ :=
  ∑ i ∈ g, monomialFreedomAt f i

/-- Definitional formula for `InformationTheory.monomialFreedomOn`. -/
theorem monomialFreedomOn_def {m : ℕ} (f g : Finset (Fin m)) :
    monomialFreedomOn f g = ∑ i ∈ g, monomialFreedomAt f i :=
  (rfl)

/-- Evaluation formula for `InformationTheory.monomialFreedomOn`. -/
@[grind =]
theorem monomialFreedomOn_apply {m : ℕ} (f g : Finset (Fin m)) :
    monomialFreedomOn f g = ∑ i ∈ g, monomialFreedomAt f i :=
  (rfl)

/-- Restricting `monomialFreedomOn` to the empty subset `∅` gives `0`. -/
@[simp, grind =]
theorem monomialFreedomOn_empty {m : ℕ} (f : Finset (Fin m)) :
    monomialFreedomOn f ∅ = 0 := by
  simp [monomialFreedomOn_def]

/-- Restricting `monomialFreedomOn` to a singleton `{i}` recovers `monomialFreedomAt f i`. -/
@[simp, grind =]
theorem monomialFreedomOn_singleton {m : ℕ} (f : Finset (Fin m)) (i : Fin m) :
    monomialFreedomOn f {i} = monomialFreedomAt f i := by
  simp [monomialFreedomOn_def]

/-- Total freedom $|\lambda_f| = \sum_{i \in f} \lambda_f(x_i)$ of a binary square-free monomial
`f : Finset (Fin m)`. -/
def monomialFreedom {m : ℕ} (f : Finset (Fin m)) : ℕ :=
  monomialFreedomOn f f

/-- Definitional formula for `InformationTheory.monomialFreedom`. -/
theorem monomialFreedom_def {m : ℕ} (f : Finset (Fin m)) :
    monomialFreedom f = monomialFreedomOn f f :=
  (rfl)

/-- Evaluation formula for `InformationTheory.monomialFreedom`. -/
@[grind =]
theorem monomialFreedom_apply {m : ℕ} (f : Finset (Fin m)) :
    monomialFreedom f = ∑ i ∈ f, monomialFreedomAt f i :=
  (rfl)

/-- The total freedom of the empty monomial `∅` is `0`. -/
@[simp, grind =]
theorem monomialFreedom_empty {m : ℕ} :
    monomialFreedom (∅ : Finset (Fin m)) = 0 := by
  simp [monomialFreedom_def]

/-- For any `f : Finset (Fin m)` and `i : Fin m` (in particular for `i ∈ f`),
`monomialFreedomAt f i = (i : ℕ) - (f.filter (· < i)).card`. -/
theorem monomialFreedomAt_eq_sub {m : ℕ} (f : Finset (Fin m)) (i : Fin m) :
    monomialFreedomAt f i = (i : ℕ) - (f.filter (· < i)).card := by
  rw [monomialFreedomAt_def]
  have hsub : f.filter (· < i) ⊆ Finset.Iio i := fun j hj ↦
    Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2
  have hsdiff : Finset.Iio i \ f = Finset.Iio i \ f.filter (· < i) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_filter]
    tauto
  rw [hsdiff, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, Fin.card_Iio]

private lemma two_mul_sum_card_filter_lt {m : ℕ} (f : Finset (Fin m)) :
    2 * ∑ i ∈ f, (f.filter (· < i)).card = f.card * (f.card - 1) := by
  induction f using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have has : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    have hfilt_a : (insert a s).filter (· < a) = s := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨hj, hja⟩ ↦ hj.resolve_left (fun h ↦ lt_irrefl a (h ▸ hja)),
        fun hj ↦ ⟨Or.inr hj, ha j hj⟩⟩
    have hfilt_s : ∀ i ∈ s, ((insert a s).filter (· < i)).card = (s.filter (· < i)).card := by
      intro i hi
      congr 1
      ext j
      simp only [Finset.mem_filter, Finset.mem_insert]
      refine ⟨fun ⟨hj, hji⟩ ↦ ⟨hj.resolve_left (fun h ↦ ?_), hji⟩,
        fun ⟨hj, hji⟩ ↦ ⟨Or.inr hj, hji⟩⟩
      exact absurd (h ▸ hji) (not_lt_of_gt (ha i hi))
    rw [Finset.sum_insert has, hfilt_a, Finset.sum_congr rfl hfilt_s, mul_add, ih,
      Finset.card_insert_of_notMem has]
    cases s.card with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      ring

/-- Identity `2 * monomialFreedom f + f.card * (f.card - 1) = 2 * ∑ i ∈ f, (i : ℕ)`. -/
theorem two_mul_monomialFreedom_add {m : ℕ} (f : Finset (Fin m)) :
    2 * monomialFreedom f + f.card * (f.card - 1) = 2 * ∑ i ∈ f, (i : ℕ) := by
  have hsum : monomialFreedom f + ∑ i ∈ f, (f.filter (· < i)).card = ∑ i ∈ f, (i : ℕ) := by
    rw [monomialFreedom_def, monomialFreedomOn_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [monomialFreedomAt_eq_sub]
    have hle : (f.filter (· < i)).card ≤ (i : ℕ) := by
      have hsub : f.filter (· < i) ⊆ Finset.Iio i := fun j hj ↦
        Finset.mem_Iio.mpr (Finset.mem_filter.mp hj).2
      simpa [Fin.card_Iio] using Finset.card_le_card hsub
    omega
  have htwo := two_mul_sum_card_filter_lt f
  omega

/-- Closed-form expression `monomialFreedom f = (∑ i ∈ f, (i : ℕ)) - f.card * (f.card - 1) / 2`.
-/
theorem monomialFreedom_eq_sum_sub {m : ℕ} (f : Finset (Fin m)) :
    monomialFreedom f = (∑ i ∈ f, (i : ℕ)) - f.card * (f.card - 1) / 2 := by
  have heven : Even (f.card * (f.card - 1)) := Nat.even_mul_pred_self f.card
  obtain ⟨k, hk⟩ := heven
  have hdiv : f.card * (f.card - 1) / 2 = k := by omega
  have htwo := two_mul_monomialFreedom_add f
  omega

/-- Upper bound `monomialFreedom f ≤ f.card * (m - f.card)`. -/
theorem monomialFreedom_le {m : ℕ} (f : Finset (Fin m)) :
    monomialFreedom f ≤ f.card * (m - f.card) := by
  rw [monomialFreedom_def, monomialFreedomOn_def]
  have hdiff : (Finset.univ \ f).card = m - f.card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
  calc
    ∑ i ∈ f, monomialFreedomAt f i
      ≤ ∑ _i ∈ f, (m - f.card) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [monomialFreedomAt_def]
        have hsub : Finset.Iio i \ f ⊆ Finset.univ \ f :=
          Finset.sdiff_subset_sdiff (Finset.subset_univ _) Subset.rfl
        exact (Finset.card_le_card hsub).trans_eq hdiff
    _ = f.card * (m - f.card) := by simp

/-- Low-index prefix finset `{j : Fin m | (j : ℕ) < s}`. -/
def lowPrefixFinset (m s : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < s

/-- Definitional formula for `InformationTheory.lowPrefixFinset`. -/
theorem lowPrefixFinset_def (m s : ℕ) :
    lowPrefixFinset m s = Finset.univ.filter fun j : Fin m ↦ (j : ℕ) < s :=
  (rfl)

/-- Membership criterion for `InformationTheory.lowPrefixFinset`. -/
@[simp, grind =]
theorem mem_lowPrefixFinset_iff {m s : ℕ} {j : Fin m} :
    j ∈ lowPrefixFinset m s ↔ (j : ℕ) < s := by
  simp [lowPrefixFinset]

private lemma card_lowPrefixFinset_of_le {m s : ℕ} (hs : s ≤ m) :
    (lowPrefixFinset m s).card = s := by
  have himg : lowPrefixFinset m s = Finset.univ.image (Fin.castLE hs) := by
    ext j
    simp only [mem_lowPrefixFinset_iff, Finset.mem_image, Finset.mem_univ, true_and]
    refine ⟨fun hj ↦ ⟨⟨j.val, hj⟩, rfl⟩, fun ⟨k, hk⟩ ↦ ?_⟩
    rw [← hk, Fin.val_castLE]
    exact k.isLt
  rw [himg, Finset.card_image_of_injective _ (Fin.castLE_injective hs), Finset.card_univ,
    Fintype.card_fin]

/-- High-index suffix finset `{j : Fin m | m - s ≤ (j : ℕ)}`. -/
def highSuffixFinset (m s : ℕ) : Finset (Fin m) :=
  Finset.univ.filter fun j : Fin m ↦ m - s ≤ (j : ℕ)

/-- Definitional formula for `InformationTheory.highSuffixFinset`. -/
theorem highSuffixFinset_def (m s : ℕ) :
    highSuffixFinset m s = Finset.univ.filter fun j : Fin m ↦ m - s ≤ (j : ℕ) :=
  (rfl)

/-- Membership criterion for `InformationTheory.highSuffixFinset`. -/
@[simp, grind =]
theorem mem_highSuffixFinset_iff {m s : ℕ} {j : Fin m} :
    j ∈ highSuffixFinset m s ↔ m - s ≤ (j : ℕ) := by
  simp [highSuffixFinset]

/-- Every low-index prefix finset has total freedom `0`. -/
@[simp]
theorem monomialFreedom_lowPrefixFinset (m s : ℕ) :
    monomialFreedom (lowPrefixFinset m s) = 0 := by
  rw [monomialFreedom_def, monomialFreedomOn_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [monomialFreedomAt_def, Finset.card_eq_zero, Finset.sdiff_eq_empty_iff_subset]
  intro j hj
  rw [mem_lowPrefixFinset_iff] at hi ⊢
  exact Nat.lt_trans (Fin.lt_def.mp (Finset.mem_Iio.mp hj)) hi

/-- Complement duality for `InformationTheory.monomialFreedom`:
`monomialFreedom f + monomialFreedom (Finset.univ \ f) = f.card * (m - f.card)`. -/
theorem monomialFreedom_compl {m : ℕ} (f : Finset (Fin m)) :
    monomialFreedom f + monomialFreedom (Finset.univ \ f) = f.card * (m - f.card) := by
  classical
  let fc : Finset (Fin m) := Finset.univ \ f
  have hf1 : monomialFreedom f = ∑ i ∈ f, ∑ j ∈ fc, if j < i then 1 else 0 := by
    rw [monomialFreedom_def, monomialFreedomOn_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsdiff : Finset.Iio i \ f = fc.filter (· < i) := by
      ext j
      simp only [fc, Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact and_comm
    rw [monomialFreedomAt_def, hsdiff, Finset.card_filter]
  have hf2 : monomialFreedom fc = ∑ i ∈ f, ∑ j ∈ fc, if i < j then 1 else 0 := by
    rw [monomialFreedom_def, monomialFreedomOn_def, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsdiff : Finset.Iio j \ fc = f.filter (· < j) := by
      ext i
      simp only [fc, Finset.mem_sdiff, Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ,
        true_and, not_not]
      exact and_comm
    rw [monomialFreedomAt_def, hsdiff, Finset.card_filter]
  rw [hf1, hf2, ← Finset.sum_add_distrib]
  have hsum_eq : (∑ i ∈ f, ((∑ j ∈ fc, if j < i then 1 else 0) +
      ∑ j ∈ fc, if i < j then 1 else 0)) = ∑ _i ∈ f, fc.card := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [← Finset.sum_add_distrib]
    have hterm : (∑ j ∈ fc, ((if j < i then 1 else 0) + (if i < j then 1 else 0))) =
        ∑ _j ∈ fc, 1 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j ≠ i := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hi)
      rcases lt_trichotomy j i with hlt | rfl | hgt
      · simp [hlt, not_lt_of_gt hlt]
      · exact False.elim (hne rfl)
      · simp [hgt, not_lt_of_gt hgt]
    rw [hterm, Finset.sum_const, smul_eq_mul, mul_one]
  rw [hsum_eq, Finset.sum_const, smul_eq_mul]
  simp only [fc]
  rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]

/-- For `s ≤ m`, the high-index suffix finset `highSuffixFinset m s` attains the maximum freedom
`s * (m - s)`. -/
@[simp]
theorem monomialFreedom_highSuffixFinset {m s : ℕ} (hs : s ≤ m) :
    monomialFreedom (highSuffixFinset m s) = s * (m - s) := by
  have hcompl : Finset.univ \ highSuffixFinset m s = lowPrefixFinset m (m - s) := by
    ext j
    simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, mem_highSuffixFinset_iff,
      mem_lowPrefixFinset_iff, not_le]
  have hcard : (highSuffixFinset m s).card = s := by
    have hlow : (lowPrefixFinset m (m - s)).card = m - s :=
      card_lowPrefixFinset_of_le (Nat.sub_le m s)
    have hdiff : (Finset.univ \ highSuffixFinset m s).card = m - (highSuffixFinset m s).card := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    have hle : (highSuffixFinset m s).card ≤ m := by
      simpa using Finset.card_le_univ (highSuffixFinset m s)
    rw [hcompl, hlow] at hdiff
    omega
  have hduality := monomialFreedom_compl (highSuffixFinset m s)
  rw [hcompl, monomialFreedom_lowPrefixFinset, hcard, add_zero] at hduality
  exact hduality

/-- Weak monotonicity of `InformationTheory.monomialFreedom` under
`InformationTheory.monomialShiftLE`. -/
theorem monomialFreedom_le_of_monomialShiftLE {m : ℕ} {f g : Finset (Fin m)}
    (h : monomialShiftLE f g) :
    monomialFreedom f ≤ monomialFreedom g := by
  have hsum := monomialShiftLE_sum_le h
  have hcard : f.card = g.card := h.1
  have hf := two_mul_monomialFreedom_add f
  have hg := two_mul_monomialFreedom_add g
  rw [hcard] at hf
  omega

/-- Strict monotonicity of `InformationTheory.monomialFreedom` under
`InformationTheory.monomialShiftLE` for distinct
monomials. -/
theorem monomialFreedom_lt_of_monomialShiftLE_ne {m : ℕ} {f g : Finset (Fin m)}
    (h : monomialShiftLE f g) (hne : f ≠ g) :
    monomialFreedom f < monomialFreedom g := by
  have hsum := monomialShiftLE_sum_lt h hne
  have hcard : f.card = g.card := h.1
  have hf := two_mul_monomialFreedom_add f
  have hg := two_mul_monomialFreedom_add g
  rw [hcard] at hf
  omega

end FreedomPartition

noncomputable section

/-! ### 2. Lower-triangular affine subgroup and decreasing monomial code invariance -/

section LowerTriangularAffine

private lemma zmod_two_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  fin_cases a <;> first | exact Or.inl rfl | exact Or.inr rfl

private lemma upperTriangular_inv_spec {m : ℕ} (A C : Matrix (Fin m) (Fin m) (ZMod 2))
    (hA0 : ∀ i j : Fin m, j < i → A i j = 0) (hA1 : ∀ i : Fin m, A i i = 1)
    (hAC : A * C = 1) :
    (∀ i j : Fin m, j < i → C i j = 0) ∧ (∀ i : Fin m, C i i = 1) := by
  have hmain : ∀ d : ℕ, ∀ i j : Fin m, m - 1 - (i : ℕ) = d → j ≤ i →
      C i j = if i = j then 1 else 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | ind d ih =>
      intro i j hd hji
      have hentry := congrFun (congrFun hAC i) j
      rw [Matrix.mul_apply, Matrix.one_apply] at hentry
      rw [← hentry, Finset.sum_eq_single i]
      · rw [hA1 i, one_mul]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · simp [hA0 i k hlt]
        · have hjk : j ≤ k := hji.trans (le_of_lt hgt)
          have hdk : m - 1 - (k : ℕ) < d := by omega
          have hkj : k ≠ j := ne_of_gt (lt_of_le_of_lt hji hgt)
          rw [ih (m - 1 - (k : ℕ)) hdk k j rfl hjk, ite_eq_right hkj, mul_zero]
      · intro h
        exact False.elim (h (Finset.mem_univ i))
  refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
  · rw [hmain (m - 1 - (i : ℕ)) i j rfl (le_of_lt hji), ite_eq_right (ne_of_gt hji)]
  · rw [hmain (m - 1 - (i : ℕ)) i i rfl le_rfl, ite_eq_left rfl]

/-- The lower-triangular affine subgroup $\mathrm{LTA}(m, 2) \le \mathrm{AGL}(m, \mathbb{F}_2)$
consisting of affine transformations $x \mapsto x B + \varepsilon$ whose right-action matrix $B$ is
unit upper-triangular (`B i j = 0` for `j < i` and `B i i = 1`), so that
`(aglActVec σ x) j = x j + ∑ i < j, B i j * x i + ε j`. -/
def lowerTriangularAffineSubgroup (m : ℕ) :
    Subgroup (affineGeneralLinearGroup m (ZMod 2)) where
  carrier :=
    {σ | (∀ i j : Fin m, j < i → (aglLinearPartHom σ).val i j = 0) ∧
      (∀ i : Fin m, (aglLinearPartHom σ).val i i = 1)}
  one_mem' := by
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · simp [Units.val_one, ne_of_gt hji]
    · simp [Units.val_one]
  mul_mem' {σ τ} hσ hτ := by
    refine ⟨fun i j hji ↦ ?_, fun i ↦ ?_⟩
    · simp only [map_mul, Units.val_mul, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rcases lt_or_ge k i with hki | hik
      · simp [hσ.1 i k hki]
      · simp [hτ.1 k j (lt_of_lt_of_le hji hik)]
    · simp only [map_mul, Units.val_mul, Matrix.mul_apply]
      rw [Finset.sum_eq_single i]
      · rw [hσ.2 i, hτ.2 i, mul_one]
      · intro k _ hki
        rcases lt_or_gt_of_ne hki with hlt | hgt
        · simp [hσ.1 i k hlt]
        · simp [hτ.1 k i hgt]
      · simp
  inv_mem' {σ} hσ := by
    have hmul : (aglLinearPartHom σ).val * (aglLinearPartHom σ⁻¹).val = 1 := by
      rw [← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one]
    exact upperTriangular_inv_spec _ _ hσ.1 hσ.2 hmul

/-- Carrier formula for `InformationTheory.lowerTriangularAffineSubgroup`. -/
theorem lowerTriangularAffineSubgroup_def (m : ℕ) :
    (lowerTriangularAffineSubgroup m : Set (affineGeneralLinearGroup m (ZMod 2))) =
      {σ | (∀ i j : Fin m, j < i → (aglLinearPartHom σ).val i j = 0) ∧
        (∀ i : Fin m, (aglLinearPartHom σ).val i i = 1)} :=
  (rfl)

/-- Membership criterion for `InformationTheory.lowerTriangularAffineSubgroup`. -/
@[simp, grind =]
theorem mem_lowerTriangularAffineSubgroup_iff {m : ℕ}
    {σ : affineGeneralLinearGroup m (ZMod 2)} :
    σ ∈ lowerTriangularAffineSubgroup m ↔
      (∀ i j : Fin m, j < i → (aglLinearPartHom σ).val i j = 0) ∧
        (∀ i : Fin m, (aglLinearPartHom σ).val i i = 1) :=
  (Iff.rfl)

/-- Coordinatewise action of `σ ∈ lowerTriangularAffineSubgroup m` on `x : Fin m → ZMod 2`:
`aglActVec σ x j = x j + ∑ i ∈ Iio j, (aglLinearPartHom σ).val i j * x i + aglTranslationVec σ j`.
-/
theorem aglActVec_apply_of_mem_lowerTriangularAffineSubgroup {m : ℕ}
    {σ : affineGeneralLinearGroup m (ZMod 2)}
    (hσ : σ ∈ lowerTriangularAffineSubgroup m) (x : Fin m → ZMod 2) (j : Fin m) :
    aglActVec σ x j =
      x j + (∑ i ∈ Finset.Iio j, (aglLinearPartHom σ).val i j * x i) +
        aglTranslationVec σ j := by
  rw [aglActVec_def, Pi.add_apply, Matrix.vecMul, dotProduct]
  congr 1
  rw [← Finset.add_sum_erase Finset.univ (fun i ↦ x i * (aglLinearPartHom σ).val i j)
    (Finset.mem_univ j), (mem_lowerTriangularAffineSubgroup_iff.mp hσ).2 j, mul_one]
  congr 1
  have hsub : Finset.Iio j ⊆ Finset.univ.erase j := fun i hi ↦
    Finset.mem_erase.mpr ⟨ne_of_lt (Finset.mem_Iio.mp hi), Finset.mem_univ i⟩
  refine (Finset.sum_subset hsub fun i hi_er hi_iio ↦ ?_).symm.trans
    (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
  have hij : j < i := lt_of_le_of_ne (not_lt.mp (by simpa using hi_iio))
    (Finset.mem_erase.mp hi_er).1.symm
  rw [(mem_lowerTriangularAffineSubgroup_iff.mp hσ).1 i j hij, mul_zero]

private lemma monomialShiftLE_insert_of_le {m : ℕ} {g gStar : Finset (Fin m)} {i j₀ : Fin m}
    (hij₀ : i ≤ j₀) (hig : i ∉ g) (hj₀gStar : j₀ ∉ gStar) (hsh : monomialShiftLE g gStar) :
    monomialShiftLE (insert i g) (insert j₀ gStar) := by
  refine ⟨?_, fun t ↦ ?_⟩
  · rw [Finset.card_insert_of_notMem hig, Finset.card_insert_of_notMem hj₀gStar, hsh.1]
  · have hcard_filter : ∀ (s : Finset (Fin m)) (a : Fin m), a ∉ s →
        ((insert a s).filter (· ≤ t)).card =
          (s.filter (· ≤ t)).card + if a ≤ t then 1 else 0 := by
      intro s a has
      by_cases hat : a ≤ t
      · have heq : (insert a s).filter (· ≤ t) = insert a (s.filter (· ≤ t)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hk, hkt⟩ ↦ hk.elim (fun h ↦ Or.inl h) (fun h ↦ Or.inr ⟨h, hkt⟩),
            fun hk ↦ hk.elim (fun h ↦ ⟨Or.inl h, h ▸ hat⟩) (fun ⟨h, hkt⟩ ↦ ⟨Or.inr h, hkt⟩)⟩
        rw [heq, Finset.card_insert_of_notMem (fun h ↦ has (Finset.mem_filter.mp h).1),
          ite_eq_left hat]
      · have heq : (insert a s).filter (· ≤ t) = s.filter (· ≤ t) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_insert]
          exact ⟨fun ⟨hk, hkt⟩ ↦ ⟨hk.resolve_left (fun h ↦ hat (h ▸ hkt)), hkt⟩,
            fun ⟨hk, hkt⟩ ↦ ⟨Or.inr hk, hkt⟩⟩
        rw [heq, ite_eq_right hat, add_zero]
    rw [hcard_filter gStar j₀ hj₀gStar, hcard_filter g i hig]
    have hbase := hsh.2 t
    have hind : (if j₀ ≤ t then 1 else 0) ≤ if i ≤ t then 1 else 0 := by
      split_ifs with h1 h2
      · exact le_rfl
      · exact False.elim (h2 (hij₀.trans h1))
      · exact Nat.zero_le _
      · exact le_rfl
    omega

private lemma forall_lt_of_monomialRelLE {m : ℕ} {g f : Finset (Fin m)} {j₀ : Fin m}
    (hrel : monomialRelLE g f) (hj₀ : ∀ b ∈ f, b < j₀) :
    ∀ b ∈ g, b < j₀ := by
  rw [monomialRelLE_def] at hrel
  obtain ⟨gStar, hsh, hsub⟩ := hrel
  obtain ⟨hcard, hk⟩ := monomialShiftLE_iff_orderEmb.mp hsh
  intro b hb
  have hmem : b ∈ Set.range (g.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact hb
  rcases hmem with ⟨k, rfl⟩
  exact lt_of_le_of_lt (hk k) (hj₀ _ (hsub (Finset.orderEmbOfFin_mem gStar hcard.symm k)))

private lemma x_mul_monomialEval_eq {m : ℕ} (i : Fin m) (g : Finset (Fin m)) :
    (fun x : Fin m → ZMod 2 ↦ x i * monomialEval g x) =
      if i ∈ g then monomialEval g else monomialEval (insert i g) := by
  ext x
  by_cases hig : i ∈ g
  · rw [ite_eq_left hig]
    have hins : insert i (g.erase i) = g := Finset.insert_erase hig
    conv_lhs => rw [← hins]
    conv_rhs => rw [← hins]
    rw [monomialEval_insert (Finset.notMem_erase i g), ← mul_assoc]
    rcases zmod_two_eq_zero_or_one (x i) with h | h <;> simp [h]
  · rw [ite_eq_right hig, monomialEval_insert hig]

private lemma monomialRelLE_insert_of_le {m : ℕ} {f g : Finset (Fin m)} {i j₀ : Fin m}
    (hij₀ : i ≤ j₀) (hj₀ : ∀ b ∈ f, b < j₀) (hgf : monomialRelLE g f) :
    monomialRelLE (insert i g) (insert j₀ f) := by
  have hlt_g := forall_lt_of_monomialRelLE hgf hj₀
  by_cases hig : i ∈ g
  · rw [Finset.insert_eq_of_mem hig]
    exact monomialRelLE_trans hgf (monomialRelLE_of_subset (Finset.subset_insert j₀ f))
  · rw [monomialRelLE_def] at hgf ⊢
    obtain ⟨gStar, hsh, hsub⟩ := hgf
    have hj₀gStar : j₀ ∉ gStar := fun h ↦ lt_irrefl j₀ (hj₀ j₀ (hsub h))
    exact ⟨insert j₀ gStar, monomialShiftLE_insert_of_le hij₀ hig hj₀gStar hsh,
      Finset.insert_subset_insert j₀ hsub⟩

private lemma mul_aglActVec_monomialEval_sub_mem {m : ℕ}
    {σ : affineGeneralLinearGroup m (ZMod 2)} (hσ : σ ∈ lowerTriangularAffineSubgroup m)
    {f g : Finset (Fin m)} {j₀ : Fin m} (hj₀ : ∀ b ∈ f, b < j₀) (hgf : monomialRelLE g f)
    (J : Finset (Finset (Fin m)))
    (hJ : ∀ h, h ∈ J ↔ monomialRelLE h (insert j₀ f) ∧ h ≠ insert j₀ f) :
    (fun x ↦ aglActVec σ x j₀ * monomialEval g x) - monomialEval (insert j₀ g) ∈
      monomialCode J := by
  have hj₀g : j₀ ∉ g := fun h ↦ lt_irrefl j₀ (forall_lt_of_monomialRelLE hgf hj₀ j₀ h)
  have hj₀f : j₀ ∉ f := fun h ↦ lt_irrefl j₀ (hj₀ j₀ h)
  have hdecomp : (fun x ↦ aglActVec σ x j₀ * monomialEval g x) - monomialEval (insert j₀ g) =
      (∑ i ∈ Finset.Iio j₀,
        (aglLinearPartHom σ).val i j₀ • (fun x ↦ x i * monomialEval g x)) +
      aglTranslationVec σ j₀ • monomialEval g := by
    ext x
    simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [aglActVec_apply_of_mem_lowerTriangularAffineSubgroup hσ x j₀,
      monomialEval_insert hj₀g, add_mul, add_mul, Finset.sum_mul]
    have hsum_eq : (∑ i ∈ Finset.Iio j₀, (aglLinearPartHom σ).val i j₀ * x i * monomialEval g x) =
        ∑ i ∈ Finset.Iio j₀, (aglLinearPartHom σ).val i j₀ * (x i * monomialEval g x) :=
      Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
    rw [hsum_eq]
    ring
  rw [hdecomp]
  have hg_mem : monomialEval g ∈ monomialCode J := by
    rw [monomialEval_mem_monomialCode_iff, hJ]
    exact ⟨monomialRelLE_trans hgf (monomialRelLE_of_subset (Finset.subset_insert j₀ f)),
      fun h ↦ hj₀g (h ▸ Finset.mem_insert_self j₀ f)⟩
  refine Submodule.add_mem _ (Submodule.sum_mem _ fun i hi ↦ Submodule.smul_mem _ _ ?_)
    (Submodule.smul_mem _ _ hg_mem)
  rw [x_mul_monomialEval_eq]
  split_ifs with hig
  · exact hg_mem
  · rw [monomialEval_mem_monomialCode_iff, hJ]
    have hij₀ : i < j₀ := Finset.mem_Iio.mp hi
    refine ⟨monomialRelLE_insert_of_le (le_of_lt hij₀) hj₀ hgf, fun h ↦ ?_⟩
    have hj₀_in : j₀ ∈ insert i g := h ▸ Finset.mem_insert_self j₀ f
    rcases Finset.mem_insert.mp hj₀_in with hji | hj₀_in_g
    · exact ne_of_lt hij₀ hji.symm
    · exact hj₀g hj₀_in_g

private lemma aglFuncRep_monomialEval_sub_mem {m : ℕ}
    {σ : affineGeneralLinearGroup m (ZMod 2)} (hσ : σ ∈ lowerTriangularAffineSubgroup m)
    (f : Finset (Fin m)) (J : Finset (Finset (Fin m)))
    (hJ : ∀ g, g ∈ J ↔ monomialRelLE g f ∧ g ≠ f) :
    aglFuncRep (ZMod 2) m σ (monomialEval f) - monomialEval f ∈ monomialCode J := by
  classical
  induction f using Finset.induction_on_max generalizing J with
  | empty =>
    have heq : aglFuncRep (ZMod 2) m σ (monomialEval (∅ : Finset (Fin m))) = monomialEval ∅ := by
      ext x
      simp [aglFuncRep_apply]
    rw [heq, sub_self]
    exact Submodule.zero_mem _
  | insert j₀ f hj₀ ih =>
    have hj₀f : j₀ ∉ f := fun h ↦ lt_irrefl j₀ (hj₀ j₀ h)
    let Jf : Finset (Finset (Fin m)) := Finset.univ.filter fun g ↦
      monomialRelLE g f ∧ g ≠ f
    have hJf : ∀ g, g ∈ Jf ↔ monomialRelLE g f ∧ g ≠ f := fun g ↦ by simp [Jf]
    let w : (Fin m → ZMod 2) → ZMod 2 :=
      aglFuncRep (ZMod 2) m σ (monomialEval f) - monomialEval f
    have hw_mem : w ∈ monomialCode Jf := ih Jf hJf
    have hw_mul : (fun x ↦ aglActVec σ x j₀ * w x) ∈ monomialCode J := by
      rw [monomialCode_def] at hw_mem
      refine Submodule.span_induction ?_
        (by
          have hzero : (fun x ↦ aglActVec σ x j₀ * (0 : (Fin m → ZMod 2) → ZMod 2) x) = 0 := by
            ext x; simp
          rw [hzero]
          exact Submodule.zero_mem _)
        (fun a b _ _ ha hb ↦ by
          have heq : (fun x ↦ aglActVec σ x j₀ * (a + b) x) =
              (fun x ↦ aglActVec σ x j₀ * a x) + (fun x ↦ aglActVec σ x j₀ * b x) := by
            ext x; simp [mul_add]
          rw [heq]
          exact Submodule.add_mem _ ha hb)
        (fun c a _ ha ↦ by
          have heq : (fun x ↦ aglActVec σ x j₀ * (c • a) x) =
              c • (fun x ↦ aglActVec σ x j₀ * a x) := by
            ext x; simp [mul_left_comm]
          rw [heq]
          exact Submodule.smul_mem _ c ha)
        hw_mem
      rintro _ ⟨g, hg, rfl⟩
      rcases (hJf g).mp hg with ⟨hgf, hgne⟩
      have hsub := mul_aglActVec_monomialEval_sub_mem hσ hj₀ hgf J hJ
      have hj₀g : j₀ ∉ g := fun h ↦ lt_irrefl j₀ (forall_lt_of_monomialRelLE hgf hj₀ j₀ h)
      have hins_mem : monomialEval (insert j₀ g) ∈ monomialCode J := by
        rw [monomialEval_mem_monomialCode_iff, hJ]
        refine ⟨monomialRelLE_insert_of_le le_rfl hj₀ hgf, fun heq ↦ hgne ?_⟩
        rw [← Finset.erase_insert hj₀g, heq, Finset.erase_insert hj₀f]
      simpa using Submodule.add_mem _ hsub hins_mem
    have hmain := mul_aglActVec_monomialEval_sub_mem hσ hj₀ (monomialRelLE_refl f) J hJ
    have hsplit : aglFuncRep (ZMod 2) m σ (monomialEval (insert j₀ f)) -
        monomialEval (insert j₀ f) =
        ((fun x ↦ aglActVec σ x j₀ * monomialEval f x) - monomialEval (insert j₀ f)) +
        (fun x ↦ aglActVec σ x j₀ * w x) := by
      ext x
      simp only [w, Pi.sub_apply, Pi.add_apply, aglFuncRep_apply]
      rw [monomialEval_insert hj₀f]
      ring
    rw [hsplit]
    exact Submodule.add_mem _ hmain hw_mul

/-- If `I` is a decreasing monomial set, `f ∈ I`, and `σ ∈ lowerTriangularAffineSubgroup m`,
then `aglFuncRep (ZMod 2) m σ (monomialEval f) ∈ monomialCode I`. -/
theorem aglFuncRep_monomialEval_mem_monomialCode {m : ℕ}
    {I : Finset (Finset (Fin m))} (hdec : IsDecreasingMonomialSet I)
    {f : Finset (Fin m)} (hf : f ∈ I) {σ : affineGeneralLinearGroup m (ZMod 2)}
    (hσ : σ ∈ lowerTriangularAffineSubgroup m) :
    aglFuncRep (ZMod 2) m σ (monomialEval f) ∈ monomialCode I := by
  classical
  let J : Finset (Finset (Fin m)) := Finset.univ.filter fun g : Finset (Fin m) ↦
    monomialRelLE g f ∧ g ≠ f
  have hJ : ∀ g, g ∈ J ↔ monomialRelLE g f ∧ g ≠ f := fun g ↦ by simp [J]
  have hsub : J ⊆ I := fun g hg ↦ hdec hf ((hJ g).mp hg).1
  have hdiff : aglFuncRep (ZMod 2) m σ (monomialEval f) - monomialEval f ∈ monomialCode I :=
    monomialCode_mono hsub (aglFuncRep_monomialEval_sub_mem hσ f J hJ)
  have hf_mem : monomialEval f ∈ monomialCode I := monomialEval_mem_monomialCode_iff.mpr hf
  simpa using Submodule.add_mem _ hdiff hf_mem

/-- Decreasing monomial codes are invariant under the lower-triangular affine group
`InformationTheory.lowerTriangularAffineSubgroup m`. -/
theorem aglFuncRep_mem_monomialCode {m : ℕ} {I : Finset (Finset (Fin m))}
    (hdec : IsDecreasingMonomialSet I) {σ : affineGeneralLinearGroup m (ZMod 2)}
    (hσ : σ ∈ lowerTriangularAffineSubgroup m) {c : (Fin m → ZMod 2) → ZMod 2}
    (hc : c ∈ monomialCode I) :
    aglFuncRep (ZMod 2) m σ c ∈ monomialCode I := by
  rw [monomialCode_def] at hc
  refine Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
    (fun a _ _ ha ↦ by rw [map_smul]; exact Submodule.smul_mem _ a ha) hc
  rintro _ ⟨f, hf, rfl⟩
  exact aglFuncRep_monomialEval_mem_monomialCode hdec hf hσ

end LowerTriangularAffine

/-! ### 3. Minimum-weight codeword enumeration for decreasing monomial codes -/

section MinimumWeightEnumeration

private lemma isTrailingReducedRowEchelon_iff_of_isTrailingEntry {k n : ℕ} {R : Type*}
    [Zero R] [One R] {A : Matrix (Fin k) (Fin n) R} {p : Fin k → Fin n}
    (hp : ∀ i, PaperLib.Matrix.IsTrailingEntry A i (p i)) :
    PaperLib.Matrix.IsTrailingReducedRowEchelon A ↔
      StrictMono p ∧ (∀ i, A i (p i) = 1) ∧ ∀ ⦃i₁ i₂⦄, i₁ < i₂ → A i₂ (p i₁) = 0 := by
  refine ⟨fun hA ↦ ⟨fun _ _ hlt ↦ hA.isTrailingRowEchelon.lt_of_isTrailingEntry hlt (hp _) (hp _),
    fun i ↦ hA.eq_one (hp i), fun _ _ hlt ↦ hA.eq_zero hlt (hp _)⟩, fun ⟨hmono, h1, h0⟩ ↦
    ⟨PaperLib.Matrix.isTrailingRowEchelon_def A ▸ fun i₁ i₂ hlt j₁ hz ↦ ?_,
      fun i c hc ↦ hc.unique (hp i) ▸ h1 i,
      fun i₁ i₂ c hlt hc ↦ hc.unique (hp i₁) ▸ h0 hlt⟩⟩
  exact (lt_or_ge (p i₁) j₁).elim
    (fun hj ↦ (PaperLib.Matrix.isTrailingEntry_iff.mp (hp i₁)).1 j₁ hj)
    fun hj ↦ absurd (hz (p i₂) (hj.trans_lt (hmono hlt)))
      (PaperLib.Matrix.isTrailingEntry_iff.mp (hp i₂)).2

private def trailingPivotMap {r m : ℕ}
    (B : {B : Matrix (Fin r) (Fin m) (ZMod 2) //
      PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ k, B k ≠ 0}) :
    Fin r → Fin m :=
  Classical.choose (B.property.1.isTrailingRowEchelon.existsUnique_strictMono_isTrailingEntry
      B.property.2).exists

private lemma strictMono_trailingPivotMap {r m : ℕ}
    (B : {B : Matrix (Fin r) (Fin m) (ZMod 2) //
      PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ k, B k ≠ 0}) :
    StrictMono (trailingPivotMap B) :=
  (Classical.choose_spec
    (B.property.1.isTrailingRowEchelon.existsUnique_strictMono_isTrailingEntry
        B.property.2).exists).1

private lemma isTrailingEntry_trailingPivotMap {r m : ℕ}
    (B : {B : Matrix (Fin r) (Fin m) (ZMod 2) //
      PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ k, B k ≠ 0})
    (k : Fin r) :
    PaperLib.Matrix.IsTrailingEntry B.val k (trailingPivotMap B k) :=
  (Classical.choose_spec
    (B.property.1.isTrailingRowEchelon.existsUnique_strictMono_isTrailingEntry
        B.property.2).exists).2 k

private lemma trailingPivotMap_eq_of_isTrailingEntry {r m : ℕ}
    (B : {B : Matrix (Fin r) (Fin m) (ZMod 2) //
      PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ k, B k ≠ 0})
    {q : Fin r → Fin m} (hq : ∀ k, PaperLib.Matrix.IsTrailingEntry B.val k (q k)) :
    q = trailingPivotMap B :=
  funext fun k ↦ (hq k).unique (isTrailingEntry_trailingPivotMap B k)

private def trailingPivotSet {r m : ℕ}
    (B : {B : Matrix (Fin r) (Fin m) (ZMod 2) //
      PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ k, B k ≠ 0}) :
    Finset (Fin m) :=
  Finset.univ.image (trailingPivotMap B)

private lemma card_trailingPivotSet {r m : ℕ}
    (B : {B : Matrix (Fin r) (Fin m) (ZMod 2) //
      PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ k, B k ≠ 0}) :
    (trailingPivotSet B).card = r := by
  rw [trailingPivotSet, Finset.card_image_of_injective _ (strictMono_trailingPivotMap B).injective,
    Finset.card_univ, Fintype.card_fin]

private lemma image_orderEmbOfFin_eq {m r : ℕ} (f : Finset (Fin m)) (hf : f.card = r) :
    Finset.univ.image (f.orderEmbOfFin hf) = f := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  rw [← Set.mem_range, Finset.range_orderEmbOfFin f hf, Finset.mem_coe]

private lemma trailingPivotMap_eq_orderEmbOfFin {r m : ℕ}
    (B : {B : Matrix (Fin r) (Fin m) (ZMod 2) //
      PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ k, B k ≠ 0}) :
    trailingPivotMap B = (trailingPivotSet B).orderEmbOfFin (card_trailingPivotSet B) := by
  have hrange : Set.range (trailingPivotMap B) =
      Set.range ((trailingPivotSet B).orderEmbOfFin (card_trailingPivotSet B)) := by
    ext x
    rw [Finset.range_orderEmbOfFin]
    simp [trailingPivotSet]
  exact (StrictMono.range_inj_of_wellFoundedLT (strictMono_trailingPivotMap B)
    ((trailingPivotSet B).orderEmbOfFin (card_trailingPivotSet B)).strictMono).mp hrange

private abbrev TrailingEchelonPair (r m : ℕ) :=
  {B : Matrix (Fin r) (Fin m) (ZMod 2) //
    PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ k, B k ≠ 0} ×
    (Fin r → ZMod 2)

private def flatOfTrailingPair {r m : ℕ} (p : TrailingEchelonPair r m) :
    AffineSubspace (ZMod 2) (Fin m → ZMod 2) where
  carrier := {x : Fin m → ZMod 2 | ∀ k : Fin r, p.1.val k ⬝ᵥ x = p.2 k}
  smul_vsub_vadd_mem' c p₁ p₂ p₃ hp₁ hp₂ hp₃ k := by
    simp only [vsub_eq_sub, vadd_eq_add, dotProduct_add, dotProduct_smul, dotProduct_sub,
      smul_eq_mul]
    rw [hp₁ k, hp₂ k, hp₃ k]
    ring

private lemma mem_flatOfTrailingPair_iff {r m : ℕ} (p : TrailingEchelonPair r m)
    (x : Fin m → ZMod 2) :
    x ∈ flatOfTrailingPair p ↔ ∀ k : Fin r, p.1.val k ⬝ᵥ x = p.2 k :=
  (Iff.rfl)

private lemma flatOfTrailingPair_nonempty {r m : ℕ} (p : TrailingEchelonPair r m) :
    (flatOfTrailingPair p : Set (Fin m → ZMod 2)).Nonempty := by
  classical
  let q := trailingPivotMap p.1
  let b : Fin m → ZMod 2 := fun j ↦ ∑ ℓ : Fin r, if j = q ℓ then p.2 ℓ else 0
  refine ⟨b, fun k ↦ ?_⟩
  simp only [dotProduct, b]
  have hswap : (∑ j : Fin m, p.1.val k j * ∑ ℓ : Fin r, if j = q ℓ then p.2 ℓ else 0) =
      ∑ ℓ : Fin r, p.2 ℓ * ∑ j : Fin m, if j = q ℓ then p.1.val k j else 0 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  rw [hswap]
  refine (Finset.sum_eq_single k (fun ℓ _ hlk ↦ ?_)
    (fun h ↦ False.elim (h (Finset.mem_univ k)))).trans ?_
  · have hzero : p.1.val k (q ℓ) = 0 :=
      p.1.property.1.eq_zero_of_ne_of_isTrailingEntry hlk.symm
          (isTrailingEntry_trailingPivotMap p.1 ℓ)
    simp [hzero]
  · have hone : p.1.val k (q k) = 1 :=
      p.1.property.1.eq_one (isTrailingEntry_trailingPivotMap p.1 k)
    simp [hone]

private lemma direction_flatOfTrailingPair {r m : ℕ} (p : TrailingEchelonPair r m) :
    (flatOfTrailingPair p).direction =
      Submodule.euclideanDual (Submodule.span (ZMod 2) (Set.range p.1.val)) := by
  obtain ⟨b, hb⟩ := flatOfTrailingPair_nonempty p
  ext v
  rw [← AffineSubspace.vadd_mem_iff_mem_direction v hb, vadd_eq_add, mem_flatOfTrailingPair_iff]
  change (∀ k : Fin r, p.1.val k ⬝ᵥ (v + b) = p.2 k) ↔
    v ∈ Submodule.euclideanDual (Submodule.span (ZMod 2) (Set.range p.1.val))
  rw [Submodule.mem_euclideanDual_span]
  constructor
  · intro hv u hu
    rcases hu with ⟨k, rfl⟩
    have hvk := hv k
    rw [dotProduct_add, hb k] at hvk
    have h0 : p.1.val k ⬝ᵥ v = 0 := by simpa using congrArg (· - p.2 k) hvk
    simpa [dotProduct_comm] using h0
  · intro hv k
    have h0 : p.1.val k ⬝ᵥ v = 0 := by
      simpa [dotProduct_comm] using hv (Set.mem_range_self k)
    rw [dotProduct_add, hb k, h0, zero_add]

private lemma finrank_direction_flatOfTrailingPair {r m : ℕ} (hrm : r ≤ m)
    (p : TrailingEchelonPair r m) :
    Module.finrank (ZMod 2) (flatOfTrailingPair p).direction = m - r := by
  have hsum := Submodule.finrank_add_finrank_euclideanDual
    (Submodule.span (ZMod 2) (Set.range p.1.val))
  rw [← direction_flatOfTrailingPair p, p.1.property.1.finrank_span_range p.1.property.2,
    Fintype.card_fin] at hsum
  omega

private def trailingEchelonPairEquivFlat {r m : ℕ} (hrm : r ≤ m) :
    TrailingEchelonPair r m ≃
      {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2) //
        (L : Set (Fin m → ZMod 2)).Nonempty ∧
        Module.finrank (ZMod 2) L.direction = m - r} where
  toFun p := ⟨flatOfTrailingPair p, flatOfTrailingPair_nonempty p,
    finrank_direction_flatOfTrailingPair hrm p⟩
  invFun L :=
    let U := Submodule.euclideanDual L.val.direction
    have hU : Module.finrank (ZMod 2) U = r := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual L.val.direction
      change Module.finrank (ZMod 2) L.val.direction + Module.finrank (ZMod 2) U =
        Fintype.card (Fin m) at hsum
      rw [L.property.2, Fintype.card_fin] at hsum
      omega
    let B := (PaperLib.Matrix.trailingReducedRowEchelonEquivSubspace (ZMod 2) r m).symm ⟨U, hU⟩
    (B, fun k ↦ B.val k ⬝ᵥ L.property.1.some)
  left_inv p := by
    rcases p with ⟨B, β⟩
    dsimp only
    have hU_eq : Submodule.euclideanDual (flatOfTrailingPair (B, β)).direction =
        Submodule.span (ZMod 2) (Set.range B.val) := by
      rw [direction_flatOfTrailingPair, Submodule.euclideanDual_euclideanDual]
    have hU : Module.finrank (ZMod 2)
        (Submodule.euclideanDual (flatOfTrailingPair (B, β)).direction) = r := by
      rw [hU_eq, B.property.1.finrank_span_range B.property.2]
    have hB_eq : (PaperLib.Matrix.trailingReducedRowEchelonEquivSubspace (ZMod 2) r m).symm
        ⟨Submodule.euclideanDual (flatOfTrailingPair (B, β)).direction, hU⟩ = B := by
      rw [PaperLib.Matrix.trailingReducedRowEchelonEquivSubspace_symm_apply_eq_iff]
      exact hU_eq.symm
    refine Prod.ext hB_eq (funext fun k ↦ ?_)
    have hmem : (flatOfTrailingPair_nonempty (B, β)).some ∈ flatOfTrailingPair (B, β) :=
      (flatOfTrailingPair_nonempty (B, β)).some_mem
    rw [mem_flatOfTrailingPair_iff] at hmem
    simpa [hB_eq] using hmem k
  right_inv L := by
    rcases L with ⟨L, hL_ne, hL_dim⟩
    dsimp only
    ext x
    change x ∈ flatOfTrailingPair _ ↔ x ∈ L
    rw [mem_flatOfTrailingPair_iff]
    set p₀ := hL_ne.some
    have hp₀ : p₀ ∈ L := hL_ne.some_mem
    have hU : Module.finrank (ZMod 2) (Submodule.euclideanDual L.direction) = r := by
      have hsum := Submodule.finrank_add_finrank_euclideanDual L.direction
      rw [hL_dim, Fintype.card_fin] at hsum
      omega
    have hspan := PaperLib.Matrix.span_range_trailingReducedRowEchelonEquivSubspace_symm_apply
      (F := ZMod 2) (k := r) (n := m) ⟨Submodule.euclideanDual L.direction, hU⟩
    dsimp only at hspan
    conv_rhs =>
      rw [← AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ x, vsub_eq_sub,
        ← Submodule.euclideanDual_euclideanDual L.direction, ← hspan,
        Submodule.mem_euclideanDual_span]
    constructor
    · intro hx u hu
      rcases hu with ⟨k, rfl⟩
      have hdot : ((((PaperLib.Matrix.trailingReducedRowEchelonEquivSubspace (ZMod 2) r m).symm
          ⟨Submodule.euclideanDual L.direction, hU⟩).val k) ⬝ᵥ (x - p₀)) = 0 := by
        rw [dotProduct_sub, hx k, sub_self]
      simpa [dotProduct_comm] using hdot
    · intro hx k
      have hdot : ((((PaperLib.Matrix.trailingReducedRowEchelonEquivSubspace (ZMod 2) r m).symm
          ⟨Submodule.euclideanDual L.direction, hU⟩).val k) ⬝ᵥ (x - p₀)) = 0 := by
        simpa [dotProduct_comm] using hx (Set.mem_range_self k)
      rw [dotProduct_sub] at hdot
      have ha : ∀ a b : ZMod 2, a - b = 0 → a = b := fun a b h ↦ by
        rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
          rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp_all
      exact ha _ _ hdot

private lemma trailingEchelonPairEquivFlat_apply_coe {r m : ℕ} (hrm : r ≤ m)
    (p : TrailingEchelonPair r m) :
    ((trailingEchelonPairEquivFlat hrm p :
      {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2) //
        (L : Set (Fin m → ZMod 2)).Nonempty ∧
        Module.finrank (ZMod 2) L.direction = m - r}) :
      AffineSubspace (ZMod 2) (Fin m → ZMod 2)) = flatOfTrailingPair p :=
  (rfl)

private def ltaOfTrailingPair {r m : ℕ} (p : TrailingEchelonPair r m) :
    {σ : affineGeneralLinearGroup m (ZMod 2) // σ ∈ lowerTriangularAffineSubgroup m} :=
  let q := trailingPivotMap p.1
  let f := trailingPivotSet p.1
  let M : Matrix (Fin m) (Fin m) (ZMod 2) := Matrix.of fun i j ↦
    (∑ k : Fin r, if j = q k then p.1.val k i else 0) + (if j ∉ f ∧ i = j then 1 else 0)
  let ε : Fin m → ZMod 2 := fun j ↦ ∑ k : Fin r, if j = q k then p.2 k else 0
  have hM_lt : ∀ i j : Fin m, j < i → M i j = 0 := by
    intro i j hji
    simp only [M, Matrix.of_apply]
    have hsum0 : (∑ k : Fin r, if j = q k then p.1.val k i else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with hjk
      · subst hjk
        exact (PaperLib.Matrix.isTrailingEntry_iff.mp
          (isTrailingEntry_trailingPivotMap p.1 k)).1 i hji
      · rfl
    have hij : i ≠ j := ne_of_gt hji
    simp [hsum0, hij]
  have hM_diag : ∀ i : Fin m, M i i = 1 := by
    intro i
    simp only [M, Matrix.of_apply]
    by_cases hif : i ∈ f
    · obtain ⟨k₀, _, hk₀⟩ := Finset.mem_image.mp hif
      have hsum1 : (∑ k : Fin r, if i = q k then p.1.val k i else 0) = 1 := by
        rw [Finset.sum_eq_single k₀]
        · rw [ite_eq_left hk₀.symm, ← hk₀]
          exact p.1.property.1.eq_one (isTrailingEntry_trailingPivotMap p.1 k₀)
        · intro k _ hkk₀
          have hne : i ≠ q k := fun h ↦
            hkk₀ ((strictMono_trailingPivotMap p.1).injective (hk₀.trans h)).symm
          rw [ite_eq_right hne]
        · intro h
          exact False.elim (h (Finset.mem_univ k₀))
      simp [hif, hsum1]
    · have hsum0 : (∑ k : Fin r, if i = q k then p.1.val k i else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hne : i ≠ q k := fun h ↦ hif (h ▸ Finset.mem_image_of_mem q (Finset.mem_univ k))
        rw [ite_eq_right hne]
      simp [hif, hsum0]
  have hdet : M.det = 1 := by
    have htri : M.BlockTriangular id := fun i j hji ↦ hM_lt i j hji
    rw [Matrix.det_of_isUpperTriangular htri]
    exact Finset.prod_eq_one fun i _ ↦ hM_diag i
  let A : GL (Fin m) (ZMod 2) := Matrix.nonsingInvUnit M (by rw [hdet]; exact isUnit_one)
  ⟨aglOfBlock A ε, (mem_lowerTriangularAffineSubgroup_iff).mpr
    (by simpa [A] using ⟨hM_lt, hM_diag⟩)⟩

private lemma ltaOfTrailingPair_linearPart {r m : ℕ} (p : TrailingEchelonPair r m) (i j : Fin m) :
    (aglLinearPartHom (ltaOfTrailingPair p).val).val i j =
      (∑ k : Fin r, if j = trailingPivotMap p.1 k then p.1.val k i else 0) +
        (if j ∉ trailingPivotSet p.1 ∧ i = j then 1 else 0) := by
  dsimp only [ltaOfTrailingPair]
  rw [aglLinearPartHom_ofBlock]
  rfl

private lemma ltaOfTrailingPair_translation {r m : ℕ} (p : TrailingEchelonPair r m) (j : Fin m) :
    aglTranslationVec (ltaOfTrailingPair p).val j =
      ∑ k : Fin r, if j = trailingPivotMap p.1 k then p.2 k else 0 := by
  dsimp only [ltaOfTrailingPair]
  rw [aglTranslationVec_ofBlock]

private lemma aglActVec_ltaOfTrailingPair_pivot {r m : ℕ} (p : TrailingEchelonPair r m)
    (x : Fin m → ZMod 2) (k : Fin r) :
    aglActVec (ltaOfTrailingPair p).val x (trailingPivotMap p.1 k) = p.1.val k ⬝ᵥ x + p.2 k := by
  let q := trailingPivotMap p.1
  let f := trailingPivotSet p.1
  rw [aglActVec_def, Pi.add_apply, Matrix.vecMul, dotProduct, ltaOfTrailingPair_translation]
  simp_rw [ltaOfTrailingPair_linearPart]
  have hcol : ∀ i : Fin m,
      ((∑ k' : Fin r, if q k = q k' then p.1.val k' i else 0) +
        (if q k ∉ f ∧ i = q k then 1 else 0)) = p.1.val k i := by
    intro i
    have hqf : q k ∈ f := Finset.mem_image_of_mem q (Finset.mem_univ k)
    have hsum : (∑ k' : Fin r, if q k = q k' then p.1.val k' i else 0) = p.1.val k i := by
      rw [Finset.sum_eq_single k]
      · rw [ite_eq_left rfl]
      · intro k' _ hkk'
        rw [ite_eq_right (fun h ↦ hkk' ((strictMono_trailingPivotMap p.1).injective h.symm))]
      · intro h
        exact False.elim (h (Finset.mem_univ k))
    have hnot : ¬ (q k ∉ f ∧ i = q k) := fun h ↦ h.1 hqf
    rw [hsum, ite_eq_right hnot, add_zero]
  have heps : (∑ k' : Fin r, if q k = q k' then p.2 k' else 0) = p.2 k := by
    rw [Finset.sum_eq_single k]
    · rw [ite_eq_left rfl]
    · intro k' _ hkk'
      rw [ite_eq_right (fun h ↦ hkk' ((strictMono_trailingPivotMap p.1).injective h.symm))]
    · intro h
      exact False.elim (h (Finset.mem_univ k))
  rw [heps]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hcol i, mul_comm]

private lemma flatIndicator_flatOfTrailingPair_eq {r m : ℕ} (p : TrailingEchelonPair r m) :
    flatIndicator (ZMod 2) (flatOfTrailingPair p : Set (Fin m → ZMod 2)) =
      aglFuncRep (ZMod 2) m (ltaOfTrailingPair p).val
        (flatIndicator (ZMod 2) (coordZeroFlat (trailingPivotSet p.1) : Set (Fin m → ZMod 2))) := by
  classical
  ext x
  rw [aglFuncRep_apply, flatIndicator_apply, flatIndicator_apply]
  have hiff : x ∈ (flatOfTrailingPair p : Set (Fin m → ZMod 2)) ↔
      aglActVec (ltaOfTrailingPair p).val x ∈
        (coordZeroFlat (trailingPivotSet p.1) : Set (Fin m → ZMod 2)) := by
    rw [SetLike.mem_coe, SetLike.mem_coe, mem_flatOfTrailingPair_iff, mem_coordZeroFlat_iff]
    simp only [trailingPivotSet, Finset.mem_image, Finset.mem_univ, true_and,
      forall_exists_index, forall_apply_eq_imp_iff]
    refine forall_congr' fun k ↦ ?_
    rw [aglActVec_ltaOfTrailingPair_pivot]
    rcases zmod_two_eq_zero_or_one (p.1.val k ⬝ᵥ x) with h1 | h1 <;>
      rcases zmod_two_eq_zero_or_one (p.2 k) with h2 | h2
    · rw [h1, h2]; decide
    · rw [h1, h2]; decide
    · rw [h1, h2]; decide
    · rw [h1, h2]; decide
  by_cases hx : x ∈ (flatOfTrailingPair p : Set (Fin m → ZMod 2))
  · rw [ite_eq_left hx, ite_eq_left (hiff.mp hx)]
  · rw [ite_eq_right hx, ite_eq_right (mt hiff.mpr hx)]

private lemma flatIndicator_coordZeroFlat_eq_sum {m : ℕ} (f : Finset (Fin m)) :
    flatIndicator (ZMod 2) (coordZeroFlat f : Set (Fin m → ZMod 2)) =
      ∑ g ∈ f.powerset, monomialEval g := by
  classical
  ext x
  rw [flatIndicator_apply, Finset.sum_apply]
  have hprod : (∏ j ∈ f, (1 + x j)) = ∑ g ∈ f.powerset, monomialEval g x := by
    rw [Finset.prod_one_add]
    rfl
  rw [← hprod]
  by_cases hx : x ∈ (coordZeroFlat f : Set (Fin m → ZMod 2))
  · rw [ite_eq_left hx]
    rw [SetLike.mem_coe, mem_coordZeroFlat_iff] at hx
    exact (Finset.prod_eq_one fun j hj ↦ by simp [hx j hj]).symm
  · rw [ite_eq_right hx]
    rw [SetLike.mem_coe, mem_coordZeroFlat_iff] at hx
    push Not at hx
    rcases hx with ⟨j₀, hj₀, hxj₀⟩
    refine (Finset.prod_eq_zero hj₀ ?_).symm
    rcases zmod_two_eq_zero_or_one (x j₀) with h0 | h1
    · exact False.elim (hxj₀ h0)
    · rw [h1]; decide

private lemma flatIndicator_flatOfTrailingPair_sub_mem {r m : ℕ} (p : TrailingEchelonPair r m)
    (J : Finset (Finset (Fin m)))
    (hJ : ∀ h, h ∈ J ↔ monomialRelLE h (trailingPivotSet p.1) ∧ h ≠ trailingPivotSet p.1) :
    flatIndicator (ZMod 2) (flatOfTrailingPair p : Set (Fin m → ZMod 2)) -
        monomialEval (trailingPivotSet p.1) ∈
      monomialCode J := by
  classical
  let f := trailingPivotSet p.1
  let σ := ltaOfTrailingPair p
  rw [flatIndicator_flatOfTrailingPair_eq p, flatIndicator_coordZeroFlat_eq_sum f, map_sum]
  have hf_mem : f ∈ f.powerset := Finset.mem_powerset.mpr Subset.rfl
  rw [← Finset.add_sum_erase f.powerset (fun g ↦ aglFuncRep (ZMod 2) m σ.val (monomialEval g))
    hf_mem]
  have hsplit : (aglFuncRep (ZMod 2) m σ.val (monomialEval f) +
      ∑ g ∈ f.powerset.erase f, aglFuncRep (ZMod 2) m σ.val (monomialEval g)) - monomialEval f =
      (aglFuncRep (ZMod 2) m σ.val (monomialEval f) - monomialEval f) +
      ∑ g ∈ f.powerset.erase f, aglFuncRep (ZMod 2) m σ.val (monomialEval g) := by
    ring
  rw [hsplit]
  refine Submodule.add_mem _ (aglFuncRep_monomialEval_sub_mem σ.property f J hJ)
    (Submodule.sum_mem _ fun g hg ↦ ?_)
  have hg_sub : g ⊆ f := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hg)
  have hg_ne : g ≠ f := Finset.ne_of_mem_erase hg
  let Jg : Finset (Finset (Fin m)) := Finset.univ.filter fun h ↦ monomialRelLE h g ∧ h ≠ g
  have hJg : ∀ h, h ∈ Jg ↔ monomialRelLE h g ∧ h ≠ g := fun h ↦ by simp [Jg]
  have hJg_sub : Jg ⊆ J := by
    intro h hh
    rcases (hJg h).mp hh with ⟨hhg, hhne⟩
    have hhf : monomialRelLE h f := monomialRelLE_trans hhg (monomialRelLE_of_subset hg_sub)
    refine (hJ h).mpr ⟨hhf, fun h_eq ↦ hhne ?_⟩
    exact monomialRelLE_antisymm hhg (h_eq ▸ monomialRelLE_of_subset hg_sub)
  have hdiff_g : aglFuncRep (ZMod 2) m σ.val (monomialEval g) - monomialEval g ∈ monomialCode J :=
    monomialCode_mono hJg_sub (aglFuncRep_monomialEval_sub_mem σ.property g Jg hJg)
  have hg_mem : monomialEval g ∈ monomialCode J :=
    monomialEval_mem_monomialCode_iff.mpr ((hJ g).mpr ⟨monomialRelLE_of_subset hg_sub, hg_ne⟩)
  simpa using Submodule.add_mem _ hdiff_g hg_mem

private lemma flatIndicator_flatOfTrailingPair_mem_monomialCode_iff {r m : ℕ}
    {I : Finset (Finset (Fin m))} (hdec : IsDecreasingMonomialSet I)
    (p : TrailingEchelonPair r m) :
    flatIndicator (ZMod 2) (flatOfTrailingPair p : Set (Fin m → ZMod 2)) ∈ monomialCode I ↔
      trailingPivotSet p.1 ∈ I := by
  classical
  let f := trailingPivotSet p.1
  let J : Finset (Finset (Fin m)) := Finset.univ.filter fun h : Finset (Fin m) ↦
    monomialRelLE h f ∧ h ≠ f
  have hJ : ∀ h, h ∈ J ↔ monomialRelLE h f ∧ h ≠ f := fun h ↦ by simp [J]
  have hdiff := flatIndicator_flatOfTrailingPair_sub_mem p J hJ
  constructor
  · intro hmem
    have h1 : flatIndicator (ZMod 2) (flatOfTrailingPair p : Set (Fin m → ZMod 2)) ∈
        monomialCode (I ∪ J) :=
      monomialCode_mono Finset.subset_union_left hmem
    have h2 : flatIndicator (ZMod 2) (flatOfTrailingPair p : Set (Fin m → ZMod 2)) -
        monomialEval f ∈ monomialCode (I ∪ J) :=
      monomialCode_mono Finset.subset_union_right hdiff
    have hmon : monomialEval f ∈ monomialCode (I ∪ J) := by
      simpa using Submodule.sub_mem _ h1 h2
    rw [monomialEval_mem_monomialCode_iff, Finset.mem_union] at hmon
    rcases hmon with hfI | hfJ
    · exact hfI
    · exact False.elim (((hJ f).mp hfJ).2 rfl)
  · intro hfI
    have hJI : J ⊆ I := fun h hh ↦ hdec hfI ((hJ h).mp hh).1
    have h1 : flatIndicator (ZMod 2) (flatOfTrailingPair p : Set (Fin m → ZMod 2)) -
        monomialEval f ∈ monomialCode I :=
      monomialCode_mono hJI hdiff
    have h2 : monomialEval f ∈ monomialCode I := monomialEval_mem_monomialCode_iff.mpr hfI
    simpa using Submodule.add_mem _ h1 h2

private abbrev FreeTrailingIndex {m r : ℕ} (f : Finset (Fin m)) (hf : f.card = r) :=
  Σ k : Fin r, {j : Fin m // j ∈ Finset.Iio (f.orderEmbOfFin hf k) \ f}

private def trailingMatrixOfFreeBits {m r : ℕ} (f : Finset (Fin m)) (hf : f.card = r)
    (α : FreeTrailingIndex f hf → ZMod 2) :
    {B : Matrix (Fin r) (Fin m) (ZMod 2) //
      PaperLib.Matrix.IsTrailingReducedRowEchelon B ∧ ∀ k, B k ≠ 0} := by
  classical
  let q := f.orderEmbOfFin hf
  let B : Matrix (Fin r) (Fin m) (ZMod 2) := Matrix.of fun k j ↦
    if j = q k then 1 else if hj : j < q k ∧ j ∉ f then α ⟨k, j, Finset.mem_sdiff.mpr
      ⟨Finset.mem_Iio.mpr hj.1, hj.2⟩⟩ else 0
  have htrail : ∀ k : Fin r, PaperLib.Matrix.IsTrailingEntry B k (q k) := by
    intro k
    rw [PaperLib.Matrix.isTrailingEntry_iff]
    refine ⟨fun j hj ↦ ?_, ?_⟩
    · have h1 : j ≠ q k := ne_of_gt hj
      have h2 : ¬ (j < q k ∧ j ∉ f) := fun h ↦ lt_asymm hj h.1
      simp [B, h1, h2]
    · simp [B]
  have hred : PaperLib.Matrix.IsTrailingReducedRowEchelon B := by
    rw [isTrailingReducedRowEchelon_iff_of_isTrailingEntry htrail]
    refine ⟨q.strictMono, fun k ↦ by simp [B], fun k₁ k₂ hlt ↦ ?_⟩
    have h1 : q k₁ ≠ q k₂ := ne_of_lt (q.strictMono hlt)
    have h2 : q k₁ ∈ f := Finset.orderEmbOfFin_mem f hf k₁
    simp [B, h1, h2]
  exact ⟨B, hred, fun k ↦ (htrail k).row_ne_zero⟩

private lemma trailingPivotMap_trailingMatrixOfFreeBits {m r : ℕ} (f : Finset (Fin m))
    (hf : f.card = r) (α : FreeTrailingIndex f hf → ZMod 2) :
    trailingPivotMap (trailingMatrixOfFreeBits f hf α) = f.orderEmbOfFin hf := by
  classical
  refine (trailingPivotMap_eq_of_isTrailingEntry (trailingMatrixOfFreeBits f hf α)
    (q := f.orderEmbOfFin hf) fun k ↦
      PaperLib.Matrix.isTrailingEntry_iff.mpr ⟨fun j hj ↦ ?_, ?_⟩).symm
  · have h1 : j ≠ f.orderEmbOfFin hf k := ne_of_gt hj
    have h2 : ¬ (j < f.orderEmbOfFin hf k ∧ j ∉ f) := fun h ↦ lt_asymm hj h.1
    simp [trailingMatrixOfFreeBits, h1, h2]
  · simp [trailingMatrixOfFreeBits]

private lemma trailingPivotSet_trailingMatrixOfFreeBits {m r : ℕ} (f : Finset (Fin m))
    (hf : f.card = r) (α : FreeTrailingIndex f hf → ZMod 2) :
    trailingPivotSet (trailingMatrixOfFreeBits f hf α) = f := by
  rw [trailingPivotSet, trailingPivotMap_trailingMatrixOfFreeBits, image_orderEmbOfFin_eq f hf]

private lemma sigma_freeTrailingIndex_ext {m r : ℕ} {I : Finset (Finset (Fin m))}
    {f₁ f₂ : {f : Finset (Fin m) // f ∈ I.filter (·.card = r)}}
    (hf : f₁.val = f₂.val)
    {β₁ β₂ : Fin r → ZMod 2} (hβ : β₁ = β₂)
    {α₁ : FreeTrailingIndex f₁.val (Finset.mem_filter.mp f₁.property).2 → ZMod 2}
    {α₂ : FreeTrailingIndex f₂.val (Finset.mem_filter.mp f₂.property).2 → ZMod 2}
    (hα : ∀ (k : Fin r) (j : Fin m)
      (h₁ : j ∈ Finset.Iio (f₁.val.orderEmbOfFin (Finset.mem_filter.mp f₁.property).2 k) \ f₁.val)
      (h₂ : j ∈ Finset.Iio (f₂.val.orderEmbOfFin (Finset.mem_filter.mp f₂.property).2 k) \ f₂.val),
      α₁ ⟨k, j, h₁⟩ = α₂ ⟨k, j, h₂⟩) :
    (⟨f₁, (β₁, α₁)⟩ : Σ f : {f // f ∈ I.filter (·.card = r)},
      (Fin r → ZMod 2) × (FreeTrailingIndex f.val (Finset.mem_filter.mp f.property).2 → ZMod 2)) =
    ⟨f₂, (β₂, α₂)⟩ := by
  obtain ⟨f₁, hf₁⟩ := f₁
  obtain ⟨f₂, hf₂⟩ := f₂
  dsimp at hf
  subst hf
  subst hβ
  congr 1
  congr 1
  funext ⟨k, j, h⟩
  exact hα k j h h

private def trailingPairInCodeEquivFreeBits {m r : ℕ} (I : Finset (Finset (Fin m))) :
    {p : TrailingEchelonPair r m // trailingPivotSet p.1 ∈ I} ≃
      Σ f : {f : Finset (Fin m) // f ∈ I.filter (·.card = r)},
        (Fin r → ZMod 2) × (FreeTrailingIndex f.val (Finset.mem_filter.mp f.property).2 →
            ZMod 2) where
  toFun p :=
    let B := p.val.1
    let β := p.val.2
    let f := trailingPivotSet B
    have hf_card : f.card = r := card_trailingPivotSet B
    have hf_mem : f ∈ I.filter (·.card = r) := Finset.mem_filter.mpr ⟨p.property, hf_card⟩
    let α : FreeTrailingIndex f hf_card → ZMod 2 := fun ⟨k, j, _⟩ ↦ B.val k j
    ⟨⟨f, hf_mem⟩, (β, α)⟩
  invFun s :=
    let f := s.1.val
    have hf_card : f.card = r := (Finset.mem_filter.mp s.1.property).2
    let B := trailingMatrixOfFreeBits f hf_card s.2.2
    ⟨(B, s.2.1), by
      rw [trailingPivotSet_trailingMatrixOfFreeBits]
      exact (Finset.mem_filter.mp s.1.property).1⟩
  left_inv p := by
    classical
    rcases p with ⟨⟨B, β⟩, hmem⟩
    refine Subtype.ext (Prod.ext (Subtype.ext (Matrix.ext fun k j ↦ ?_)) rfl)
    dsimp only [trailingMatrixOfFreeBits, Matrix.of_apply]
    have hq_apply : ∀ k' : Fin r,
        (trailingPivotSet B).orderEmbOfFin (card_trailingPivotSet B) k' =
          trailingPivotMap B k' :=
      fun k' ↦ (congrFun (trailingPivotMap_eq_orderEmbOfFin B) k').symm
    simp_rw [hq_apply]
    rcases lt_trichotomy j (trailingPivotMap B k) with hlt | rfl | hgt
    · have hne : j ≠ trailingPivotMap B k := ne_of_lt hlt
      rw [ite_eq_right hne]
      by_cases hjf : j ∈ trailingPivotSet B
      · have hnot : ¬ (j < trailingPivotMap B k ∧ j ∉ trailingPivotSet B) := fun h ↦ h.2 hjf
        rw [dite_eq_right hnot]
        obtain ⟨ℓ, _, hjl⟩ := Finset.mem_image.mp hjf
        have hkl : k ≠ ℓ := fun h ↦
          ne_of_lt hlt (hjl.symm.trans (congrArg (trailingPivotMap B) h.symm))
        rw [← hjl]
        exact (B.property.1.eq_zero_of_ne_of_isTrailingEntry hkl
          (isTrailingEntry_trailingPivotMap B ℓ)).symm
      · rw [dite_eq_left ⟨hlt, hjf⟩]
    · rw [ite_eq_left rfl]
      exact (B.property.1.eq_one (isTrailingEntry_trailingPivotMap B k)).symm
    · have hne : j ≠ trailingPivotMap B k := ne_of_gt hgt
      have hnot : ¬ (j < trailingPivotMap B k ∧ j ∉ trailingPivotSet B) :=
        fun h ↦ lt_asymm hgt h.1
      rw [ite_eq_right hne, dite_eq_right hnot]
      exact ((PaperLib.Matrix.isTrailingEntry_iff.mp
        (isTrailingEntry_trailingPivotMap B k)).1 j hgt).symm
  right_inv s := by
    classical
    rcases s with ⟨⟨f, hf⟩, ⟨β, α⟩⟩
    have hf_eq : trailingPivotSet (trailingMatrixOfFreeBits f
        (Finset.mem_filter.mp hf).2 α) = f :=
      trailingPivotSet_trailingMatrixOfFreeBits f _ α
    refine sigma_freeTrailingIndex_ext hf_eq rfl fun k j h₁ h₂ ↦ ?_
    dsimp only [trailingMatrixOfFreeBits, Matrix.of_apply]
    have hj_lt : j < f.orderEmbOfFin (Finset.mem_filter.mp hf).2 k :=
      Finset.mem_Iio.mp (Finset.mem_sdiff.mp h₂).1
    have hj_not : j ∉ f := (Finset.mem_sdiff.mp h₂).2
    rw [ite_eq_right (ne_of_lt hj_lt), dite_eq_left ⟨hj_lt, hj_not⟩]

private lemma card_freeTrailingIndex_eq_monomialFreedom {m r : ℕ} (f : Finset (Fin m))
    (hf : f.card = r) :
    Fintype.card (FreeTrailingIndex f hf) = monomialFreedom f := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_coe]
  rw [monomialFreedom_def, monomialFreedomOn_def]
  have hcoe : (∑ i : f, monomialFreedomAt f i) = ∑ i ∈ f, monomialFreedomAt f i :=
    Finset.sum_coe_sort f (monomialFreedomAt f)
  rw [← hcoe]
  convert Fintype.sum_equiv (f.orderIsoOfFin hf).toEquiv
    (fun k : Fin r ↦ (Finset.Iio (f.orderEmbOfFin hf k) \ f).card)
    (fun i : f ↦ monomialFreedomAt f i.val) fun k ↦ rfl

/-- **Minimum-weight codeword enumeration for decreasing monomial codes**: for any
decreasing monomial set `I : Finset (Finset (Fin m))`, letting `r = I.sup Finset.card`, the
number of codewords in `monomialCode I` of minimum Hamming weight `2 ^ (m - r)` equals
`∑ f ∈ I.filter (·.card = r), 2 ^ (r + monomialFreedom f)`. -/
theorem weightDistribution_hammingMinDist_monomialCode {m : ℕ}
    {I : Finset (Finset (Fin m))} (hdec : IsDecreasingMonomialSet I) :
    (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
        (2 ^ (m - I.sup Finset.card)) =
      ∑ f ∈ I.filter (·.card = I.sup Finset.card), 2 ^ (I.sup Finset.card + monomialFreedom f) := by
  classical
  let r : ℕ := I.sup Finset.card
  change (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution (2 ^ (m - r)) =
    ∑ f ∈ I.filter (·.card = r), 2 ^ (r + monomialFreedom f)
  have hrm : r ≤ m := Finset.sup_le fun S _ ↦ by simpa using Finset.card_le_univ S
  have hsub_rm : monomialCode I ≤ reedMullerCode (ZMod 2) (r : ℤ) m :=
    monomialCode_le_reedMullerCode fun S hS ↦ Finset.le_sup hS
  let e1 : {c : (Fin m → ZMod 2) → ZMod 2 //
        c ∈ (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)) ∧
        hammingNorm c = 2 ^ (m - r)} ≃
      {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2) //
        (L : Set (Fin m → ZMod 2)).Nonempty ∧
        Module.finrank (ZMod 2) L.direction = m - r ∧
        flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) ∈ monomialCode I} :=
    { toFun := fun c ↦
        have hex := (mem_reedMullerCode_and_hammingNorm_eq_iff hrm c.val).mp
          ⟨hsub_rm c.property.1, c.property.2⟩
        ⟨Classical.choose hex, (Classical.choose_spec hex).1, (Classical.choose_spec hex).2.1,
          (Classical.choose_spec hex).2.2 ▸ c.property.1⟩
      invFun := fun L ↦
        ⟨flatIndicator (ZMod 2) (L.val : Set (Fin m → ZMod 2)), L.property.2.2,
          ((mem_reedMullerCode_and_hammingNorm_eq_iff hrm _).mpr
            ⟨L.val, L.property.1, L.property.2.1, rfl⟩).2⟩
      left_inv := fun c ↦ Subtype.ext
        (Classical.choose_spec ((mem_reedMullerCode_and_hammingNorm_eq_iff hrm c.val).mp
          ⟨hsub_rm c.property.1, c.property.2⟩)).2.2.symm
      right_inv := fun L ↦ by
        apply Subtype.ext
        apply SetLike.coe_injective
        apply flatIndicator_injective (ZMod 2) (Fin m → ZMod 2)
        exact (Classical.choose_spec ((mem_reedMullerCode_and_hammingNorm_eq_iff hrm _).mp
          ⟨hsub_rm L.property.2.2, ((mem_reedMullerCode_and_hammingNorm_eq_iff hrm _).mpr
            ⟨L.val, L.property.1, L.property.2.1, rfl⟩).2⟩)).2.2.symm }
  let e2 : {L : AffineSubspace (ZMod 2) (Fin m → ZMod 2) //
        (L : Set (Fin m → ZMod 2)).Nonempty ∧
        Module.finrank (ZMod 2) L.direction = m - r ∧
        flatIndicator (ZMod 2) (L : Set (Fin m → ZMod 2)) ∈ monomialCode I} ≃
      {p : TrailingEchelonPair r m // trailingPivotSet p.1 ∈ I} :=
    { toFun := fun L ↦
        let p := (trailingEchelonPairEquivFlat hrm).symm ⟨L.val, L.property.1, L.property.2.1⟩
        have hL_eq : flatOfTrailingPair p = L.val := by
          rw [← trailingEchelonPairEquivFlat_apply_coe hrm p]
          exact congrArg Subtype.val ((trailingEchelonPairEquivFlat hrm).apply_symm_apply
            ⟨L.val, L.property.1, L.property.2.1⟩)
        ⟨p, (flatIndicator_flatOfTrailingPair_mem_monomialCode_iff hdec p).mp
          (hL_eq ▸ L.property.2.2)⟩
      invFun := fun p ↦
        ⟨flatOfTrailingPair p.val, flatOfTrailingPair_nonempty p.val,
          finrank_direction_flatOfTrailingPair hrm p.val,
          (flatIndicator_flatOfTrailingPair_mem_monomialCode_iff hdec p.val).mpr p.property⟩
      left_inv := fun L ↦ by
        apply Subtype.ext
        change flatOfTrailingPair ((trailingEchelonPairEquivFlat hrm).symm
          ⟨L.val, L.property.1, L.property.2.1⟩) = L.val
        rw [← trailingEchelonPairEquivFlat_apply_coe hrm]
        exact congrArg Subtype.val
          ((trailingEchelonPairEquivFlat hrm).apply_symm_apply ⟨L.val, L.property.1,
              L.property.2.1⟩)
      right_inv := fun p ↦ by
        apply Subtype.ext
        exact (trailingEchelonPairEquivFlat hrm).symm_apply_apply p.val }
  let eTotal := (e1.trans e2).trans (trailingPairInCodeEquivFreeBits I)
  rw [Set.weightDistribution_def, Nat.card_congr eTotal, Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hterm : ∀ f : {f : Finset (Fin m) // f ∈ I.filter (·.card = r)},
      Fintype.card ((Fin r → ZMod 2) ×
        (FreeTrailingIndex f.val (Finset.mem_filter.mp f.property).2 → ZMod 2)) =
      2 ^ (r + monomialFreedom f.val) := by
    intro f
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, ZMod.card 2,
      Fintype.card_fin, card_freeTrailingIndex_eq_monomialFreedom, ← pow_add]
  simp_rw [hterm]
  exact Finset.sum_coe_sort (I.filter (·.card = r)) fun f ↦ 2 ^ (r + monomialFreedom f)

/-- Minimum-weight codeword enumeration for a nonempty decreasing monomial code expressed directly
in terms of `Set.hammingMinDist`. -/
theorem weightDistribution_set_hammingMinDist_monomialCode {m : ℕ}
    {I : Finset (Finset (Fin m))} (hI : I.Nonempty) (hdec : IsDecreasingMonomialSet I) :
    (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
        (Set.hammingMinDist (monomialCode I : Set ((Fin m → ZMod 2) → ZMod 2))) =
      ∑ f ∈ I.filter (·.card = I.sup Finset.card), 2 ^ (I.sup Finset.card + monomialFreedom f) := by
  rw [hammingMinDist_monomialCode hI hdec]
  exact weightDistribution_hammingMinDist_monomialCode hdec

/-- Minimum-weight codeword enumeration for binary Reed–Muller codes
$\mathcal{R}_2(r, m)$ with $r \le m$: the number of codewords of minimum Hamming weight
$2^{m - r}$ equals $\sum_{|f| = r} 2^{r + |\lambda_f|}$. -/
theorem weightDistribution_reedMullerCode_zmod_two {r m : ℕ} (hrm : r ≤ m) :
    (reedMullerCode (ZMod 2) (r : ℤ) m : Set ((Fin m → ZMod 2) → ZMod 2)).weightDistribution
        (2 ^ (m - r)) =
      ∑ f ∈ Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = r),
        2 ^ (r + monomialFreedom f) := by
  let I : Finset (Finset (Fin m)) := Finset.univ.filter fun S : Finset (Fin m) ↦ S.card ≤ r
  have hdec : IsDecreasingMonomialSet I := fun f g hf hgf ↦
    Finset.mem_filter.mpr ⟨Finset.mem_univ g,
      (monomialRelLE_card_le hgf).trans (Finset.mem_filter.mp hf).2⟩
  have hsup : I.sup Finset.card = r := by
    refine le_antisymm (Finset.sup_le fun S hS ↦ (Finset.mem_filter.mp hS).2) ?_
    have hmem : lowPrefixFinset m r ∈ I :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (card_lowPrefixFinset_of_le hrm).le⟩
    exact (card_lowPrefixFinset_of_le hrm).symm.trans_le (Finset.le_sup hmem)
  have hfilt : I.filter (·.card = r) =
      Finset.univ.filter (fun S : Finset (Fin m) ↦ S.card = r) := by
    ext S
    simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hmain := weightDistribution_hammingMinDist_monomialCode hdec
  rw [monomialCode_filter_card_le_eq_reedMullerCode m r, hsup, hfilt] at hmain
  exact hmain

end MinimumWeightEnumeration

/-! ### 4. Concrete non-degenerate witnesses -/

section ConcreteWitnesses

/-- Concrete freedom witness in `m = 4` variables: `monomialFreedom {0, 1} = 0`. -/
theorem monomialFreedom_zero_one_four :
    monomialFreedom ({0, 1} : Finset (Fin 4)) = 0 := by
  decide

/-- Concrete freedom witness in `m = 4` variables: `monomialFreedom {0, 2} = 1`. -/
theorem monomialFreedom_zero_two_four :
    monomialFreedom ({0, 2} : Finset (Fin 4)) = 1 := by
  decide

/-- The monomial code of `exampleDecreasingSetFour` contains exactly `12` codewords of minimum
Hamming weight `4`. -/
theorem weightDistribution_four_monomialCode_exampleDecreasingSetFour :
    (monomialCode exampleDecreasingSetFour :
      Set ((Fin 4 → ZMod 2) → ZMod 2)).weightDistribution 4 = 12 := by
  have hsup : exampleDecreasingSetFour.sup Finset.card = 2 := by decide
  have hmin := weightDistribution_hammingMinDist_monomialCode
    isDecreasingMonomialSet_exampleDecreasingSetFour
  rw [hsup] at hmin
  have hpow : 2 ^ (4 - 2) = 4 := by decide
  have hfilt : exampleDecreasingSetFour.filter (·.card = 2) = {{0, 1}, {0, 2}} := by decide
  rw [hpow, hfilt, Finset.sum_pair (by decide), monomialFreedom_zero_one_four,
    monomialFreedom_zero_two_four] at hmin
  exact hmin.trans (by decide)

end ConcreteWitnesses

end

end InformationTheory

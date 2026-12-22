module

public import PaperLib.Analysis.CantorDyadicGroup.FejerKernel

import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Toledo's Sharp `L¹` Bound and Supremum for Walsh–Fejér Kernels

This file establishes Toledo's sharp `L¹(haar)` upper bound `17 / 15` and exact supremum
`sSup_{n ≥ 1} ∫ x, |fejerKernel n x| ∂haar = 17 / 15` for the Walsh–Fejér kernels on
`CantorDyadicGroup`.

## Main declarations

* `CantorDyadicGroup.integral_abs_fejerKernel_le_seventeen_div_fifteen`: Toledo's sharp uniform `L¹`
  upper bound `∫ x, |fejerKernel n x| ∂haar ≤ 17 / 15` for all `n : ℕ`.
* `CantorDyadicGroup.sSup_integral_abs_fejerKernel`: exact supremum
  `sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = ∫ x, |fejerKernel n x| ∂haar} = 17 / 15`.

## References

* István Blahota, *Approximation by a special de la Vall\'ee Poussin type matrix transform mean
  of Walsh-Fourier series*, arXiv:2304.06003 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace CantorDyadicGroup

private theorem zmod2_cases : ∀ a : ZMod 2, a = 0 ∨ a = 1
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl
  | ⟨n + 2, h⟩ => by change n + 2 < 2 at h; omega

private def fejerSum (n : ℕ) (x : CantorDyadicGroup) : ℝ :=
  ∑ k ∈ Finset.Icc 1 n, dirichletKernel k x

private theorem fejerSum_zero (x : CantorDyadicGroup) : fejerSum 0 x = 0 := by
  simp [fejerSum]

private theorem fejerSum_one (x : CantorDyadicGroup) : fejerSum 1 x = 1 := by
  simp [fejerSum]

private theorem fejerSum_succ (n : ℕ) (x : CantorDyadicGroup) :
    fejerSum (n + 1) x = fejerSum n x + dirichletKernel (n + 1) x := by
  simp only [fejerSum, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]

private theorem fejerKernel_eq_inv_mul_fejerSum (n : ℕ) (x : CantorDyadicGroup) :
    fejerKernel n x = (n : ℝ)⁻¹ * fejerSum n x := rfl

private theorem fejerSum_two_pow_add {m j : ℕ} (hj : j < 2 ^ m) (x : CantorDyadicGroup) :
    fejerSum (2 ^ m + j) x =
      fejerSum (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x +
        rademacher m x * fejerSum j x := by
  induction j with
  | zero => simp [fejerSum_zero]
  | succ i ih =>
    have hi : i < 2 ^ m := Nat.lt_of_succ_lt hj
    have hsucc : 2 ^ m + (i + 1) = (2 ^ m + i) + 1 := by ring
    rw [hsucc, fejerSum_succ, ih hi, fejerSum_succ i, ← hsucc, dirichletKernel_two_pow_add hj]
    push_cast
    ring

private theorem fejerSum_two_pow_succ (m : ℕ) (x : CantorDyadicGroup) :
    fejerSum (2 ^ (m + 1)) x =
      (1 + rademacher m x) * fejerSum (2 ^ m) x + (2 : ℝ) ^ m * dirichletKernel (2 ^ m) x := by
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsplit : 2 ^ (m + 1) = (2 ^ m + (2 ^ m - 1)) + 1 := by
    have : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  have hprev : fejerSum (2 ^ m) x = fejerSum (2 ^ m - 1) x + dirichletKernel (2 ^ m) x := by
    conv_lhs => rw [show 2 ^ m = (2 ^ m - 1) + 1 by omega, fejerSum_succ,
      show (2 ^ m - 1) + 1 = 2 ^ m by omega]
  have hdir_succ : dirichletKernel (2 ^ (m + 1)) x =
      (1 + rademacher m x) * dirichletKernel (2 ^ m) x := by
    rw [dirichletKernel_two_pow, dirichletKernel_two_pow]
    by_cases hxm : x ∈ dyadicSubgroup m
    · simp only [hxm, ↓reduceIte]
      rcases zmod2_cases (x m) with hx0 | hx1
      · have hmem : x ∈ dyadicSubgroup (m + 1) := by
          rw [mem_dyadicSubgroup_iff] at hxm ⊢
          intro i hi
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
          · exact hx0
          · exact hxm i hlt
        have hv0 : (0 : ZMod 2).val = 0 := rfl
        simp [rademacher_eq_neg_one_pow, hmem, hx0, hv0, pow_add]; ring
      · have hnot : x ∉ dyadicSubgroup (m + 1) := fun h ↦ by
          have h0 := mem_dyadicSubgroup_iff.mp h m (Nat.lt_succ_self m)
          exact (by decide : (1 : ZMod 2) ≠ 0) (hx1 ▸ h0)
        have hv1 : (1 : ZMod 2).val = 1 := rfl
        simp [rademacher_eq_neg_one_pow, hnot, hx1, hv1]
    · have hnot : x ∉ dyadicSubgroup (m + 1) := fun h ↦
        hxm (dyadicSubgroup_antitone (Nat.le_succ m) h)
      simp [hxm, hnot]
  rw [hsplit, fejerSum_succ, fejerSum_two_pow_add (by omega), ← hsplit, hdir_succ]
  have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast]
  linear_combination -(rademacher m x * hprev)

private theorem fejerSum_two_pow_nonneg (m : ℕ) (x : CantorDyadicGroup) :
    0 ≤ fejerSum (2 ^ m) x := by
  have h := fejerKernel_two_pow_nonneg m x
  rw [fejerKernel_eq_inv_mul_fejerSum] at h
  exact nonneg_of_mul_nonneg_right h (by positivity)

private theorem integral_fejerSum_two_pow (m : ℕ) :
    ∫ x, fejerSum (2 ^ m) x ∂haar = (2 : ℝ) ^ m := by
  have h1 := integral_fejerKernel (2 ^ m)
  have hne : (2 : ℕ) ^ m ≠ 0 := by positivity
  simp only [fejerKernel_eq_inv_mul_fejerSum, hne, ↓reduceIte, integral_const_mul,
    Nat.cast_pow, Nat.cast_ofNat] at h1
  have hpos : ((2 : ℝ) ^ m) ≠ 0 := by positivity
  calc
    ∫ x, fejerSum (2 ^ m) x ∂haar
      = (2 : ℝ) ^ m * (((2 : ℝ) ^ m)⁻¹ * ∫ x, fejerSum (2 ^ m) x ∂haar) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos, one_mul]
    _ = (2 : ℝ) ^ m := by rw [h1, mul_one]

private theorem integrable_fejerSum (n : ℕ) : Integrable (fejerSum n) haar :=
  integrable_finsetSum _ fun _ _ ↦ integrable_dirichletKernel _

/-! ### Toledo's Sharp `L¹` Bound -/

private def basisVec (r : ℕ) : CantorDyadicGroup :=
  ofSeq fun i ↦ if i = r then 1 else 0

@[simp]
private theorem basisVec_apply (r i : ℕ) :
    basisVec r i = if i = r then 1 else 0 := rfl

private def singleBitCoset (m r : ℕ) : Set CantorDyadicGroup :=
  {x | x r = 1 ∧ ∀ i < m, i ≠ r → x i = 0}

private theorem mem_singleBitCoset_iff {m r : ℕ} {x : CantorDyadicGroup} :
    x ∈ singleBitCoset m r ↔ x r = 1 ∧ ∀ i < m, i ≠ r → x i = 0 := Iff.rfl

private theorem singleBitCoset_eq_dyadicCoset {m r : ℕ} (hr : r < m) :
    singleBitCoset m r = dyadicCoset m (basisVec r) := by
  ext x
  simp only [mem_singleBitCoset_iff, mem_dyadicCoset_iff, basisVec_apply]
  constructor
  · rintro ⟨hxr, hrest⟩ i hi
    split_ifs with hir
    · exact hir ▸ hxr
    · exact hrest i hi hir
  · intro h
    refine ⟨?_, fun i hi hir ↦ ?_⟩
    · have := h r hr
      simpa using this
    · have := h i hi
      simpa [hir] using this

private theorem measurableSet_singleBitCoset {m r : ℕ} (hr : r < m) :
    MeasurableSet (singleBitCoset m r) := by
  rw [singleBitCoset_eq_dyadicCoset hr]
  exact measurableSet_dyadicCoset m _

private theorem haarReal_singleBitCoset {m r : ℕ} (hr : r < m) :
    haar.real (singleBitCoset m r) = (2 : ℝ)⁻¹ ^ m := by
  rw [singleBitCoset_eq_dyadicCoset hr]
  exact haarReal_dyadicCoset m _

private theorem disjoint_dyadicSubgroup_singleBitCoset {m r : ℕ} (hr : r < m) :
    Disjoint (dyadicSubgroup m : Set CantorDyadicGroup) (singleBitCoset m r) := by
  rw [Set.disjoint_left]
  intro x hx0 hxr
  have h0 : x r = 0 := mem_dyadicSubgroup_iff.mp hx0 r hr
  have h1 : x r = 1 := ((mem_singleBitCoset_iff).mp hxr).1
  exact (by decide : (0 : ZMod 2) ≠ 1) (h0.symm.trans h1)

private theorem pairwise_disjoint_singleBitCoset (m : ℕ) :
    Set.Pairwise (Finset.range m : Set ℕ)
      (fun r s ↦ Disjoint (singleBitCoset m r) (singleBitCoset m s)) := by
  intro r hr s hs hrs
  rw [Finset.coe_range, Set.mem_Iio] at hr hs
  rw [Set.disjoint_left]
  intro x hxr hxs
  have h1 : x r = 1 := (mem_singleBitCoset_iff.mp hxr).1
  have h0 : x r = 0 := (mem_singleBitCoset_iff.mp hxs).2 r hr hrs
  exact (by decide : (0 : ZMod 2) ≠ 1) (h0.symm.trans h1)

private theorem fejerSum_two_pow_of_mem_dyadicSubgroup {m : ℕ} {x : CantorDyadicGroup}
    (hx : x ∈ dyadicSubgroup m) :
    2 * fejerSum (2 ^ m) x = (2 : ℝ) ^ m * ((2 : ℝ) ^ m + 1) := by
  induction m with
  | zero =>
    simp [fejerSum_one]
    norm_num
  | succ m ih =>
    have hxm : x ∈ dyadicSubgroup m := dyadicSubgroup_antitone (Nat.le_succ m) hx
    have hx_bit : x m = 0 := mem_dyadicSubgroup_iff.mp hx m (Nat.lt_succ_self m)
    have hv0 : (0 : ZMod 2).val = 0 := rfl
    have hr : rademacher m x = 1 := by simp [rademacher_eq_neg_one_pow, hx_bit, hv0]
    have hd : dirichletKernel (2 ^ m) x = (2 : ℝ) ^ m := by simp [dirichletKernel_two_pow, hxm]
    rw [fejerSum_two_pow_succ, hr, hd]
    have hih := ih hxm; have hpow : (2 : ℝ) ^ (m + 1) = 2 * (2 : ℝ) ^ m := by ring
    rw [hpow]; linear_combination 2 * hih

private theorem fejerSum_two_pow_of_mem_singleBitCoset {m r : ℕ} (hr : r < m)
    {x : CantorDyadicGroup} (hx : x ∈ singleBitCoset m r) :
    fejerSum (2 ^ m) x = (2 : ℝ) ^ (m + r - 1) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [fejerSum_two_pow_succ]
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hr) with hrm | hrm
    · subst hrm
      have hxm : x ∈ dyadicSubgroup r := mem_dyadicSubgroup_iff.mpr fun i hi ↦
        (mem_singleBitCoset_iff.mp hx).2 i (Nat.lt_succ_of_lt hi) (ne_of_lt hi)
      have hx_bit : x r = 1 := (mem_singleBitCoset_iff.mp hx).1
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hrad : rademacher r x = -1 := by simp [rademacher_eq_neg_one_pow, hx_bit, hv1]
      have hd : dirichletKernel (2 ^ r) x = (2 : ℝ) ^ r := by simp [dirichletKernel_two_pow, hxm]
      rw [hrad, hd]
      have hexp : r + 1 + r - 1 = r + r := by omega
      rw [hexp, pow_add]; ring
    · have hxr : x ∈ singleBitCoset m r := mem_singleBitCoset_iff.mpr
        ⟨(mem_singleBitCoset_iff.mp hx).1, fun i hi hir ↦
          (mem_singleBitCoset_iff.mp hx).2 i (Nat.lt_succ_of_lt hi) hir⟩
      have hx_bit : x m = 0 :=
        (mem_singleBitCoset_iff.mp hx).2 m (Nat.lt_succ_self m) (ne_of_gt hrm)
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      have hrad : rademacher m x = 1 := by simp [rademacher_eq_neg_one_pow, hx_bit, hv0]
      have hnot : x ∉ dyadicSubgroup m := fun h ↦ by
        have h0 := mem_dyadicSubgroup_iff.mp h r hrm
        have h1 := (mem_singleBitCoset_iff.mp hxr).1
        exact (by decide : (0 : ZMod 2) ≠ 1) (h0.symm.trans h1)
      have hd : dirichletKernel (2 ^ m) x = 0 := by simp [dirichletKernel_two_pow, hnot]
      rw [hrad, hd, ih hrm hxr]
      have hexp : m + 1 + r - 1 = (m + r - 1) + 1 := by omega
      rw [hexp, pow_succ']; ring

private theorem fejerSum_two_pow_eq_zero_of_not_mem {m : ℕ} {x : CantorDyadicGroup}
    (hx0 : x ∉ dyadicSubgroup m) (hxr : ∀ r < m, x ∉ singleBitCoset m r) :
    fejerSum (2 ^ m) x = 0 := by
  induction m with
  | zero => exact absurd (by simp) hx0
  | succ m ih =>
    rw [fejerSum_two_pow_succ]
    by_cases hxm : x ∈ dyadicSubgroup m
    · exfalso
      rcases zmod2_cases (x m) with hb0 | hb1
      · apply hx0; rw [mem_dyadicSubgroup_iff] at hxm ⊢
        intro i hi
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
        · exact hb0
        · exact hxm i hlt
      · apply hxr m (Nat.lt_succ_self m)
        exact mem_singleBitCoset_iff.mpr
          ⟨hb1, fun i hi _ ↦ mem_dyadicSubgroup_iff.mp hxm i (by omega)⟩
    · have hd : dirichletKernel (2 ^ m) x = 0 := by simp [dirichletKernel_two_pow, hxm]
      rw [hd, mul_zero, add_zero]
      rcases zmod2_cases (x m) with hb0 | hb1
      · have hxr' : ∀ r < m, x ∉ singleBitCoset m r := by
          intro r hr hmem
          apply hxr r (Nat.lt_succ_of_lt hr)
          refine mem_singleBitCoset_iff.mpr ⟨(mem_singleBitCoset_iff.mp hmem).1, fun i hi hir ↦ ?_⟩
          rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
          · exact hb0
          · exact (mem_singleBitCoset_iff.mp hmem).2 i hlt hir
        rw [ih hxm hxr', mul_zero]
      · have hv1 : (1 : ZMod 2).val = 1 := rfl
        have hrad : rademacher m x = -1 := by simp [rademacher_eq_neg_one_pow, hb1, hv1]
        rw [hrad]; ring

private theorem integral_abs_add_rademacher_mul {m : ℕ} {A B : CantorDyadicGroup → ℝ}
    (hA : IsCosetConst m A) (hB : IsCosetConst m B) (hA_nn : ∀ x, 0 ≤ A x) :
    ∫ x, |A x + rademacher m x * B x| ∂haar = ∫ x, max (A x) |B x| ∂haar := by
  have hA1 : IsCosetConst (m + 1) A := hA.mono (Nat.le_succ m)
  have hB1 : IsCosetConst (m + 1) B := hB.mono (Nat.le_succ m)
  have hr1 : IsCosetConst (m + 1) (rademacher m) := isCosetConst_rademacher (Nat.lt_succ_self m)
  have hint_f : Integrable (fun x ↦ |A x + rademacher m x * B x|) haar :=
    (hA1.add (hr1.mul hB1)).integrable.abs
  have hint_shift : Integrable (fun x ↦ |A (x + basisVec m) +
      rademacher m (x + basisVec m) * B (x + basisVec m)|) haar :=
    hint_f.comp_add_right (basisVec m)
  have hshift_eq : ∫ x, |A x + rademacher m x * B x| ∂haar =
      ∫ x, |A (x + basisVec m) + rademacher m (x + basisVec m) * B (x + basisVec m)| ∂haar :=
    (integral_add_right_eq_self (fun x ↦ |A x + rademacher m x * B x|) (basisVec m)).symm
  have hcoset : ∀ x, x + basisVec m ∈ dyadicCoset m x := fun x ↦
    mem_dyadicCoset_iff.mpr fun i hi ↦ by simp [ne_of_lt hi]
  have hrad_flip : ∀ x, rademacher m (x + basisVec m) = -rademacher m x := fun x ↦ by
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have he : rademacher m (basisVec m) = -1 := by simp [rademacher_eq_neg_one_pow, hv1]
    rw [rademacher_add, he]; ring
  have hpoint : ∀ x, |A x + rademacher m x * B x| +
      |A (x + basisVec m) + rademacher m (x + basisVec m) * B (x + basisVec m)| =
      2 * max (A x) |B x| := by
    intro x; rw [hA (hcoset x), hB (hcoset x), hrad_flip x]; have ha := hA_nn x
    rcases rademacher_eq_one_or_neg_one m x with hr | hr <;>
      rcases le_total (A x) |B x| with hle | hle <;>
      rcases abs_cases (B x) with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
      rcases abs_cases (A x + rademacher m x * B x) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases abs_cases (A x + -rademacher m x * B x) with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
      simp only [hr, hb1] at hle h1 h2 h3 h4 ⊢ <;> rw [h1, h3] <;>
      simp only [max_eq_left, max_eq_right, hle] <;> linarith
  have hsum_int : 2 * ∫ x, |A x + rademacher m x * B x| ∂haar =
      2 * ∫ x, max (A x) |B x| ∂haar := by
    calc 2 * ∫ x, |A x + rademacher m x * B x| ∂haar
           = ∫ x, |A x + rademacher m x * B x| ∂haar +
               ∫ x, |A (x + basisVec m) +
                 rademacher m (x + basisVec m) * B (x + basisVec m)| ∂haar := by
               rw [← hshift_eq]; ring
         _ = ∫ x, (|A x + rademacher m x * B x| +
               |A (x + basisVec m) +
                 rademacher m (x + basisVec m) * B (x + basisVec m)|) ∂haar :=
               (integral_add hint_f hint_shift).symm
         _ = ∫ x, (2 * max (A x) |B x|) ∂haar :=
               integral_congr_ae (Filter.Eventually.of_forall hpoint)
         _ = 2 * ∫ x, max (A x) |B x| ∂haar := integral_const_mul 2 _
  linarith

private theorem isCosetConst_fejerSum {n m : ℕ} (hnm : n ≤ 2 ^ m) :
    IsCosetConst m (fejerSum n) :=
  IsCosetConst.finset_sum (Finset.Icc 1 n) fun _ hk ↦
    isCosetConst_dirichletKernel ((Finset.mem_Icc.mp hk).2.trans hnm)

private theorem fejerSum_of_mem_dyadicSubgroup {m j : ℕ} (hj : j ≤ 2 ^ m)
    {x : CantorDyadicGroup} (hx : x ∈ dyadicSubgroup m) :
    2 * fejerSum j x = (j : ℝ) * ((j : ℝ) + 1) := by
  have hd : ∀ k ≤ j, dirichletKernel k x = (k : ℝ) := fun k hkj ↦ by
    rw [dirichletKernel_def]
    have hterm : ∀ i ∈ Finset.range k, walsh i x = 1 := fun i hi ↦
      walsh_eq_one_of_mem_dyadicFirstCoset ((Finset.mem_range.mp hi).trans_le (hkj.trans hj)) hx
    rw [Finset.sum_congr rfl hterm]; simp
  induction j with
  | zero => simp [fejerSum_zero]
  | succ i ih =>
    rw [fejerSum_succ, hd (i + 1) le_rfl]
    have hih := ih (Nat.le_of_succ_le hj) fun k hk ↦ hd k (Nat.le_succ_of_le hk)
    push_cast; linarith

private theorem dirichletKernel_basisVec (k r : ℕ) :
    dirichletKernel k (basisVec r) =
      ((min (k % 2 ^ (r + 1)) (2 ^ (r + 1) - k % 2 ^ (r + 1)) : ℕ) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [dirichletKernel_succ, ih]
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
    have hw : walsh k (basisVec r) = (-1 : ℝ) ^ ((k / 2 ^ r) % 2) := by
      have hk_lt : k < 2 ^ (max (Nat.log 2 k) r + 1) :=
        (Nat.lt_pow_succ_log_self (by decide) k).trans_le
          (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ (le_max_left _ _)))
      have hr_lt : r < max (Nat.log 2 k) r + 1 := Nat.lt_succ_of_le (le_max_right _ _)
      rw [walsh_eq_neg_one_pow_sum_of_lt_two_pow hk_lt,
        Finset.sum_eq_single r (fun i _ hir ↦ by simp [hir])
          (fun hnr ↦ absurd (Finset.mem_range.mpr hr_lt) hnr)]
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      simp [hv1]
    rw [hw]
    set M := 2 ^ r
    have hM_pos : 0 < M := by positivity
    have h2M : 2 ^ (r + 1) = 2 * M := hpow
    have hmod_lt : k % (2 * M) < 2 * M := Nat.mod_lt k (by omega)
    have hdiv_mod : (k / M) % 2 = if k % (2 * M) < M then 0 else 1 := by
      have h1 : k = (2 * M) * (k / (2 * M)) + k % (2 * M) := (Nat.div_add_mod k (2 * M)).symm
      have h2 : k / M = 2 * (k / (2 * M)) + (k % (2 * M)) / M := by
        conv_lhs => rw [h1, show (2 * M) * (k / (2 * M)) + k % (2 * M) =
          k % (2 * M) + (2 * (k / (2 * M))) * M by ring]
        rw [Nat.add_mul_div_right _ _ hM_pos]; ring
      rw [h2]
      split_ifs with hlt
      · rw [Nat.div_eq_of_lt hlt]; omega
      · have hge : M ≤ k % (2 * M) := not_lt.mp hlt
        have hq : (k % (2 * M)) / M = 1 := le_antisymm
          (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hM_pos).mpr (by omega)))
          ((Nat.le_div_iff_mul_le hM_pos).mpr (by omega))
        rw [hq]; omega
    rw [h2M, hdiv_mod]
    by_cases hlt : k % (2 * M) < M
    · simp only [hlt, ↓reduceIte, pow_zero]
      have hsucc_mod : (k + 1) % (2 * M) = k % (2 * M) + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M), Nat.mod_eq_of_lt (by omega)]
      have hmin1 : min (k % (2 * M)) (2 * M - k % (2 * M)) = k % (2 * M) := by omega
      have hmin2 : min (k % (2 * M) + 1) (2 * M - (k % (2 * M) + 1)) = k % (2 * M) + 1 := by omega
      rw [hsucc_mod, hmin1, hmin2]; push_cast; ring
    · simp only [hlt, ↓reduceIte, pow_one]
      have hge : M ≤ k % (2 * M) := not_lt.mp hlt
      by_cases htop : k % (2 * M) + 1 = 2 * M
      · have hsucc_mod : (k + 1) % (2 * M) = 0 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M), htop, Nat.mod_self]
        have hmin1 : min (k % (2 * M)) (2 * M - k % (2 * M)) = 1 := by omega
        have hmin2 : min 0 (2 * M - 0) = 0 := by omega
        rw [hsucc_mod, hmin1, hmin2]; push_cast; ring
      · have hsucc_mod : (k + 1) % (2 * M) = k % (2 * M) + 1 := by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < 2 * M), Nat.mod_eq_of_lt (by omega)]
        have hmin1 : min (k % (2 * M)) (2 * M - k % (2 * M)) = 2 * M - k % (2 * M) := by omega
        have hmin2 : min (k % (2 * M) + 1) (2 * M - (k % (2 * M) + 1)) =
            2 * M - (k % (2 * M) + 1) := by omega
        have hcast : ((2 * M - (k % (2 * M) + 1) : ℕ) : ℝ) =
            ((2 * M - k % (2 * M) : ℕ) : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
        rw [hsucc_mod, hmin1, hmin2, hcast]; ring

private theorem fejerSum_basisVec_nonneg (j r : ℕ) :
    0 ≤ fejerSum j (basisVec r) :=
  Finset.sum_nonneg fun k _ ↦ by rw [dirichletKernel_basisVec]; exact Nat.cast_nonneg _

private theorem fejerSum_basisVec_le_two_pow {m j r : ℕ} (hj : j ≤ 2 ^ m) (hr : r < m) :
    fejerSum j (basisVec r) ≤ (2 : ℝ) ^ (m + r - 1) := by
  calc
    fejerSum j (basisVec r) ≤ fejerSum (2 ^ m) (basisVec r) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hj)
          fun k _ _ ↦ by rw [dirichletKernel_basisVec]; exact Nat.cast_nonneg _
    _ = (2 : ℝ) ^ (m + r - 1) := by
        apply fejerSum_two_pow_of_mem_singleBitCoset hr
        refine mem_singleBitCoset_iff.mpr ⟨?_, fun i _ hir ↦ ?_⟩
        · simp
        · simp [hir]

private noncomputable def toledoDelta (m j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) + 1) / 2 + ∑ r ∈ Finset.range m, fejerSum j (basisVec r)

private theorem toledoDelta_succ_left {m j : ℕ} (hj : j ≤ 2 ^ m) :
    toledoDelta (m + 1) j = toledoDelta m j + (j : ℝ) * ((j : ℝ) + 1) / 2 := by
  simp only [toledoDelta, Finset.sum_range_succ]
  have hm : basisVec m ∈ dyadicSubgroup m :=
    mem_dyadicSubgroup_iff.mpr fun i hi ↦ by simp [ne_of_lt hi]
  have hfm : fejerSum j (basisVec m) = (j : ℝ) * ((j : ℝ) + 1) / 2 := by
    have h1 := fejerSum_of_mem_dyadicSubgroup hj hm
    linarith
  rw [hfm]
  ring

private theorem sum_two_pow_add_sub_one (m : ℕ) :
    ∑ r ∈ Finset.range m, (2 : ℝ) ^ (m + r - 1) = ((4 : ℝ) ^ m - (2 : ℝ) ^ m) / 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hshift : ∑ r ∈ Finset.range m, (2 : ℝ) ^ (m + 1 + r - 1) =
        2 * ∑ r ∈ Finset.range m, (2 : ℝ) ^ (m + r - 1) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hrm : r < m := Finset.mem_range.mp hr
      have hexp : m + 1 + r - 1 = (m + r - 1) + 1 := by omega
      rw [hexp, pow_succ']
    have hlast : (2 : ℝ) ^ (m + 1 + m - 1) = (4 : ℝ) ^ m := by
      have hexp : m + 1 + m - 1 = 2 * m := by omega
      calc
        (2 : ℝ) ^ (m + 1 + m - 1) = (2 : ℝ) ^ (2 * m) := by rw [hexp]
        _ = ((2 : ℝ) ^ 2) ^ m := pow_mul _ 2 m
        _ = (4 : ℝ) ^ m := by norm_num
    rw [hshift, ih, hlast, pow_succ (4 : ℝ), pow_succ (2 : ℝ)]
    ring

private theorem four_pow_eq (m : ℕ) : (4 : ℝ) ^ m = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
  calc
    (4 : ℝ) ^ m = ((2 : ℝ) * 2) ^ m := by norm_num
    _ = (2 : ℝ) ^ m * (2 : ℝ) ^ m := mul_pow 2 2 m

private theorem toledoDelta_succ_add {m j : ℕ} (hj : j ≤ 2 ^ m) :
    toledoDelta (m + 1) (2 ^ m + j) =
      toledoDelta m j + (3 * (4 : ℝ) ^ m + (2 : ℝ) ^ m) / 2 +
        2 * (2 : ℝ) ^ m * (j : ℝ) - (j : ℝ) * ((j : ℝ) + 1) / 2 := by
  simp only [toledoDelta, Finset.sum_range_succ]
  have hr_sum : ∑ r ∈ Finset.range m, fejerSum (2 ^ m + j) (basisVec r) =
      ∑ r ∈ Finset.range m, ((2 : ℝ) ^ (m + r - 1) + fejerSum j (basisVec r)) := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrm : r < m := Finset.mem_range.mp hr
    by_cases hjm : j = 2 ^ m
    · subst hjm
      have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by ring
      have hmem : basisVec r ∈ singleBitCoset (m + 1) r :=
        mem_singleBitCoset_iff.mpr ⟨by simp, fun i _ hir ↦ by simp [hir]⟩
      have hmem_m : basisVec r ∈ singleBitCoset m r :=
        mem_singleBitCoset_iff.mpr ⟨by simp, fun i _ hir ↦ by simp [hir]⟩
      rw [hpow, fejerSum_two_pow_of_mem_singleBitCoset (Nat.lt_succ_of_lt hrm) hmem,
        fejerSum_two_pow_of_mem_singleBitCoset hrm hmem_m]
      have hexp : m + 1 + r - 1 = (m + r - 1) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    · have hj_lt : j < 2 ^ m := lt_of_le_of_ne hj hjm
      rw [fejerSum_two_pow_add hj_lt]
      have hmem_m : basisVec r ∈ singleBitCoset m r :=
        mem_singleBitCoset_iff.mpr ⟨by simp, fun i _ hir ↦ by simp [hir]⟩
      have hnot : basisVec r ∉ dyadicSubgroup m := fun h ↦ by
        have h0 := mem_dyadicSubgroup_iff.mp h r hrm
        simp at h0
      have hd : dirichletKernel (2 ^ m) (basisVec r) = 0 := by simp [dirichletKernel_two_pow, hnot]
      have hne : m ≠ r := ne_of_gt hrm
      have hv0 : (0 : ZMod 2).val = 0 := rfl
      have hrad : rademacher m (basisVec r) = 1 := by
        simp [rademacher_eq_neg_one_pow, hne, hv0]
      rw [fejerSum_two_pow_of_mem_singleBitCoset hrm hmem_m, hd, hrad]
      ring
  have hm_mem : basisVec m ∈ dyadicSubgroup m :=
    mem_dyadicSubgroup_iff.mpr fun i hi ↦ by simp [ne_of_lt hi]
  have hlast_term : fejerSum (2 ^ m + j) (basisVec m) =
      (2 : ℝ) ^ m * ((2 : ℝ) ^ m + 1) / 2 + (j : ℝ) * (2 : ℝ) ^ m -
        (j : ℝ) * ((j : ℝ) + 1) / 2 := by
    by_cases hjm : j = 2 ^ m
    · subst hjm
      have hpow : 2 ^ m + 2 ^ m = 2 ^ (m + 1) := by ring
      have hmem1 : basisVec m ∈ singleBitCoset (m + 1) m :=
        mem_singleBitCoset_iff.mpr ⟨by simp, fun i _ him ↦ by simp [him]⟩
      rw [hpow, fejerSum_two_pow_of_mem_singleBitCoset (Nat.lt_succ_self m) hmem1]
      have hexp : m + 1 + m - 1 = 2 * m := by omega
      have h2m : (2 : ℝ) ^ (m + 1 + m - 1) = (2 : ℝ) ^ m * (2 : ℝ) ^ m := by
        rw [hexp, two_mul, pow_add]
      rw [h2m]
      push_cast
      ring
    · have hj_lt : j < 2 ^ m := lt_of_le_of_ne hj hjm
      rw [fejerSum_two_pow_add hj_lt]
      have hf2m : fejerSum (2 ^ m) (basisVec m) = (2 : ℝ) ^ m * ((2 : ℝ) ^ m + 1) / 2 := by
        have h1 := fejerSum_of_mem_dyadicSubgroup le_rfl hm_mem
        push_cast at h1
        linarith
      have hfj : fejerSum j (basisVec m) = (j : ℝ) * ((j : ℝ) + 1) / 2 := by
        have h1 := fejerSum_of_mem_dyadicSubgroup hj hm_mem
        linarith
      have hd : dirichletKernel (2 ^ m) (basisVec m) = (2 : ℝ) ^ m := by
        simp [dirichletKernel_two_pow, hm_mem]
      have hv1 : (1 : ZMod 2).val = 1 := rfl
      have hrad : rademacher m (basisVec m) = -1 := by simp [rademacher_eq_neg_one_pow, hv1]
      rw [hf2m, hfj, hd, hrad]
      ring
  rw [hr_sum, Finset.sum_add_distrib, sum_two_pow_add_sub_one, hlast_term, four_pow_eq]
  push_cast
  ring

private theorem integral_abs_fejerSum_two_pow_add {m j : ℕ} (hj : j < 2 ^ m) :
    ∫ x, |fejerSum (2 ^ m + j) x| ∂haar =
      (2 : ℝ) ^ m + (j : ℝ) + ∫ x, |fejerSum j x| ∂haar -
        (2 : ℝ)⁻¹ ^ m * toledoDelta m j := by
  let A : CantorDyadicGroup → ℝ := fun x ↦ fejerSum (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x
  let B : CantorDyadicGroup → ℝ := fejerSum j
  have hA_coset : IsCosetConst m A :=
    (isCosetConst_fejerSum le_rfl).add ((isCosetConst_dirichletKernel le_rfl).smul (j : ℝ))
  have hB_coset : IsCosetConst m B := isCosetConst_fejerSum hj.le
  have hA_nn : ∀ x, 0 ≤ A x := fun x ↦ by
    refine add_nonneg (fejerSum_two_pow_nonneg m x) ?_
    rw [dirichletKernel_two_pow]
    split_ifs <;> positivity
  have heq : (fun x ↦ |fejerSum (2 ^ m + j) x|) = fun x ↦ |A x + rademacher m x * B x| :=
    funext fun x ↦ by simp only [A, B, fejerSum_two_pow_add hj]
  rw [heq, integral_abs_add_rademacher_mul hA_coset hB_coset hA_nn]
  have hmax : ∀ x, max (A x) |B x| = A x + |B x| - min (A x) |B x| := fun x ↦ by
    rcases le_total (A x) |B x| with h | h
    · rw [max_eq_right h, min_eq_left h]
      ring
    · rw [max_eq_left h, min_eq_right h]
      ring
  simp_rw [hmax]
  have hintA : Integrable A haar := hA_coset.integrable
  have hintB : Integrable (fun x ↦ |B x|) haar := hB_coset.integrable.abs
  have hintMin : Integrable (fun x ↦ min (A x) |B x|) haar := hintA.inf hintB
  rw [integral_sub (f := fun x ↦ A x + |B x|) (g := fun x ↦ min (A x) |B x|)
    (hintA.add hintB) hintMin,
    integral_add (f := A) (g := fun x ↦ |B x|) hintA hintB]
  have hA_int : ∫ x, A x ∂haar = (2 : ℝ) ^ m + (j : ℝ) := by
    simp only [A]
    rw [integral_add (f := fejerSum (2 ^ m))
      (g := fun x ↦ (j : ℝ) * dirichletKernel (2 ^ m) x)
      (integrable_fejerSum _) ((integrable_dirichletKernel _).const_mul _),
      integral_const_mul, integral_fejerSum_two_pow, integral_dirichletKernel]
    simp
  have hmin_eq : (fun x ↦ min (A x) |B x|) =
      fun x ↦ (dyadicSubgroup m : Set CantorDyadicGroup).indicator
        (fun _ ↦ (j : ℝ) * ((j : ℝ) + 1) / 2) x +
        ∑ r ∈ Finset.range m, (singleBitCoset m r).indicator
          (fun _ ↦ fejerSum j (basisVec r)) x := by
    funext x
    by_cases hx0 : x ∈ dyadicSubgroup m
    · have hnot_r : ∀ r ∈ Finset.range m, x ∉ singleBitCoset m r := fun r hr ↦
        Set.disjoint_left.mp (disjoint_dyadicSubgroup_singleBitCoset (Finset.mem_range.mp hr)) hx0
      have hsum0 : ∑ r ∈ Finset.range m,
          (singleBitCoset m r).indicator (fun _ ↦ fejerSum j (basisVec r)) x = 0 :=
        Finset.sum_eq_zero fun r hr ↦ Set.indicator_of_notMem (hnot_r r hr) _
      rw [Set.indicator_of_mem hx0, hsum0, add_zero]
      have hAx : A x = (2 : ℝ) ^ m * ((2 : ℝ) ^ m + 1) / 2 + (j : ℝ) * (2 : ℝ) ^ m := by
        have h1 := fejerSum_two_pow_of_mem_dyadicSubgroup hx0
        simp only [A, dirichletKernel_two_pow, hx0, ↓reduceIte]
        linarith
      have hBx : |B x| = (j : ℝ) * ((j : ℝ) + 1) / 2 := by
        have h1 := fejerSum_of_mem_dyadicSubgroup hj.le hx0
        have hnn : 0 ≤ B x := by
          have : 0 ≤ (j : ℝ) * ((j : ℝ) + 1) := by positivity
          linarith
        rw [abs_of_nonneg hnn]
        linarith
      have hj_real : (j : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hj.le
      have hle : |B x| ≤ A x := by
        rw [hAx, hBx]
        nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ m by positivity]
      rw [min_eq_right hle, hBx]
    · rw [Set.indicator_of_notMem hx0, zero_add]
      by_cases hex : ∃ r < m, x ∈ singleBitCoset m r
      · obtain ⟨r₀, hr₀m, hxr₀⟩ := hex
        have hAx : A x = (2 : ℝ) ^ (m + r₀ - 1) := by
          simp only [A, dirichletKernel_two_pow, hx0, ↓reduceIte, mul_zero, add_zero]
          exact fejerSum_two_pow_of_mem_singleBitCoset hr₀m hxr₀
        have hcoset_r₀ : x ∈ dyadicCoset m (basisVec r₀) :=
          singleBitCoset_eq_dyadicCoset hr₀m ▸ hxr₀
        have hBx : |B x| = fejerSum j (basisVec r₀) := by
          rw [hB_coset hcoset_r₀, abs_of_nonneg (fejerSum_basisVec_nonneg j r₀)]
        have hle : |B x| ≤ A x := by
          rw [hAx, hBx]
          exact fejerSum_basisVec_le_two_pow hj.le hr₀m
        have hsum_single : ∑ r ∈ Finset.range m,
            (singleBitCoset m r).indicator (fun _ ↦ fejerSum j (basisVec r)) x =
            fejerSum j (basisVec r₀) := by
          rw [Finset.sum_eq_single r₀]
          · exact Set.indicator_of_mem hxr₀ _
          · intro r hr hne
            have hdisj := pairwise_disjoint_singleBitCoset m
              (Finset.mem_coe.mpr (Finset.mem_range.mpr hr₀m)) (Finset.mem_coe.mpr hr) hne.symm
            exact Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hxr₀) _
          · intro hnr
            exact absurd (Finset.mem_range.mpr hr₀m) hnr
        rw [min_eq_right hle, hBx, hsum_single]
      · push Not at hex
        have hAx : A x = 0 := by
          simp only [A, dirichletKernel_two_pow, hx0, ↓reduceIte, mul_zero, add_zero]
          exact fejerSum_two_pow_eq_zero_of_not_mem hx0 hex
        have hsum0 : ∑ r ∈ Finset.range m,
            (singleBitCoset m r).indicator (fun _ ↦ fejerSum j (basisVec r)) x = 0 :=
          Finset.sum_eq_zero fun r hr ↦ Set.indicator_of_notMem (hex r (Finset.mem_range.mp hr)) _
        rw [hAx, min_eq_left (abs_nonneg _), hsum0]
  have hmin_int : ∫ x, min (A x) |B x| ∂haar = (2 : ℝ)⁻¹ ^ m * toledoDelta m j := by
    rw [hmin_eq]
    have hint0 : Integrable ((dyadicSubgroup m : Set CantorDyadicGroup).indicator
        (fun _ ↦ (j : ℝ) * ((j : ℝ) + 1) / 2)) haar :=
      (integrableOn_const (hs := measure_ne_top haar _)).integrable_indicator
        (measurableSet_dyadicSubgroup m)
    have hint_r : ∀ r ∈ Finset.range m,
        Integrable ((singleBitCoset m r).indicator (fun _ ↦ fejerSum j (basisVec r))) haar :=
      fun r hr ↦ (integrableOn_const (hs := measure_ne_top haar _)).integrable_indicator
        (measurableSet_singleBitCoset (Finset.mem_range.mp hr))
    rw [integral_add (f := (dyadicSubgroup m : Set CantorDyadicGroup).indicator
          (fun _ ↦ (j : ℝ) * ((j : ℝ) + 1) / 2))
        (g := fun x ↦ ∑ r ∈ Finset.range m, (singleBitCoset m r).indicator
          (fun _ ↦ fejerSum j (basisVec r)) x)
        hint0 (integrable_finsetSum _ hint_r),
      integral_finsetSum _ hint_r,
      integral_indicator_const _ (measurableSet_dyadicSubgroup m),
      ← dyadicCoset_zero_right, haarReal_dyadicCoset, smul_eq_mul]
    have hsum_r : ∑ r ∈ Finset.range m,
        ∫ x, (singleBitCoset m r).indicator (fun _ ↦ fejerSum j (basisVec r)) x ∂haar =
        (2 : ℝ)⁻¹ ^ m * ∑ r ∈ Finset.range m, fejerSum j (basisVec r) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      rw [integral_indicator_const _ (measurableSet_singleBitCoset (Finset.mem_range.mp hr)),
        haarReal_singleBitCoset (Finset.mem_range.mp hr), smul_eq_mul]
    rw [hsum_r, toledoDelta]
    ring
  rw [hA_int, hmin_int]

private noncomputable def toledoDeficit : ℕ → ℝ :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih ↦
    if hn : n = 0 then 0
    else
      let m := Nat.log 2 n
      let j := n - 2 ^ m
      have hj_lt : j < n := by
        have hm_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn
        have hm_pos : 0 < 2 ^ m := Nat.two_pow_pos m
        omega
      ih j hj_lt + (j : ℝ) - (2 : ℝ)⁻¹ ^ m * toledoDelta m j

private theorem toledoDeficit_zero : toledoDeficit 0 = 0 := by
  unfold toledoDeficit; rw [WellFounded.fix_eq]; simp

private theorem toledoDeficit_two_pow_add {m j : ℕ} (hj : j < 2 ^ m) :
    toledoDeficit (2 ^ m + j) =
      toledoDeficit j + (j : ℝ) - (2 : ℝ)⁻¹ ^ m * toledoDelta m j := by
  have hne : 2 ^ m + j ≠ 0 := by have := Nat.two_pow_pos m; omega
  have hlog : Nat.log 2 (2 ^ m + j) = m := le_antisymm
    (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by decide) hne).mpr (by rw [pow_succ']; omega)))
    ((Nat.le_log_iff_pow_le (by decide) hne).mpr (by omega))
  conv_lhs => unfold toledoDeficit; rw [WellFounded.fix_eq]
  simp only [hne, ↓reduceDIte]; rw [hlog, Nat.add_sub_cancel_left]; rfl

private theorem toledoDeficit_two_pow (d : ℕ) : toledoDeficit (2 ^ d) = 0 := by
  have h := toledoDeficit_two_pow_add (m := d) (j := 0) (Nat.two_pow_pos d)
  have hdel0 : toledoDelta d 0 = 0 := by simp [toledoDelta, fejerSum_zero]
  simp only [toledoDeficit_zero, Nat.cast_zero, add_zero, zero_sub, hdel0, mul_zero, neg_zero] at h
  exact h

private theorem integral_abs_fejerSum_eq_add_toledoDeficit (n : ℕ) :
    ∫ x, |fejerSum n x| ∂haar = (n : ℝ) + toledoDeficit n := by
  refine Nat.strongRecOn (motive := fun n ↦
    ∫ x, |fejerSum n x| ∂haar = (n : ℝ) + toledoDeficit n) n fun n ih ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [fejerSum_zero, toledoDeficit_zero]
  · set m := Nat.log 2 n
    have hm_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn
    have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hj_lt : n - 2 ^ m < 2 ^ m := by omega
    have hj_lt_n : n - 2 ^ m < n := by have := Nat.two_pow_pos m; omega
    have hn_eq : n = 2 ^ m + (n - 2 ^ m) := (Nat.add_sub_of_le hm_le).symm
    rw [hn_eq, integral_abs_fejerSum_two_pow_add hj_lt, toledoDeficit_two_pow_add hj_lt,
      ih (n - 2 ^ m) hj_lt_n]
    push_cast; ring

private theorem toledoDelta_ge_sq {m j : ℕ} (hj : j ≤ 2 ^ m) :
    (j : ℝ) ^ 2 ≤ toledoDelta m j := by
  induction m generalizing j with
  | zero => interval_cases j <;> simp [toledoDelta]
  | succ m ih =>
    rcases le_or_gt j (2 ^ m) with hle | hgt
    · rw [toledoDelta_succ_left hle]
      have h1 := ih hle; have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith
    · have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
      have hj' : j ≤ 2 ^ m + 2 ^ m := h2m ▸ hj
      have hi_le : j - 2 ^ m ≤ 2 ^ m := by omega
      set i := j - 2 ^ m
      have hj_eq : j = 2 ^ m + i := (Nat.add_sub_of_le hgt.le).symm
      rw [hj_eq, toledoDelta_succ_add hi_le]
      have h1 := ih hi_le; have hi_le_r : (i : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast hi_le
      rw [four_pow_eq]; push_cast; nlinarith

private theorem toledoDelta_ge_two_mul_sq {m j : ℕ} (hm : 2 ≤ m) (hj : j ≤ 2 ^ (m - 2)) :
    2 * (j : ℝ) ^ 2 ≤ toledoDelta m j := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  simp only [Nat.add_sub_cancel] at hj
  have hj1 : j ≤ 2 ^ (k + 1) := hj.trans (Nat.pow_le_pow_right (by decide) (by omega))
  rw [toledoDelta_succ_left hj1, toledoDelta_succ_left hj]
  have h1 := toledoDelta_ge_sq hj; have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j; nlinarith

private theorem toledoDelta_quarter_add_eq {k r : ℕ} (hr : r ≤ 2 ^ k) :
    toledoDelta (k + 2) (2 ^ k + r) =
      toledoDelta k r + 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) + (2 : ℝ) ^ k +
        3 * ((2 : ℝ) ^ k * (r : ℝ)) := by
  have hr1 : 2 ^ k + r ≤ 2 ^ (k + 1) := by rw [pow_succ']; omega
  rw [toledoDelta_succ_left hr1, toledoDelta_succ_add hr, four_pow_eq]; push_cast; ring

private theorem toledoDelta_half_add {m s : ℕ} (hm : 1 ≤ m) (hs : s ≤ 2 ^ (m - 1)) :
    (3 / 8 : ℝ) * (4 : ℝ) ^ m + (1 / 4 : ℝ) * (2 : ℝ) ^ m +
      (2 : ℝ) ^ m * (s : ℝ) + (s : ℝ) ^ 2 - (s : ℝ) * ((s : ℝ) + 1) / 2 ≤
      toledoDelta m (2 ^ (m - 1) + s) := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hs ⊢; rw [toledoDelta_succ_add hs]
  have h1 := toledoDelta_ge_sq hs
  have h4_eq : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by ring
  have h2_eq : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by ring
  rw [h4_eq, h2_eq]; linarith

private theorem toledoDelta_ge_three_halves_sq {n s : ℕ} (hn : 1 ≤ n) (hs : s ≤ 2 ^ (n - 1)) :
    (3 / 2 : ℝ) * (s : ℝ) ^ 2 ≤ toledoDelta n s := by
  have hn_split : n = (n - 1) + 1 := by omega
  rw [hn_split, toledoDelta_succ_left hs]
  have h1 := toledoDelta_ge_sq hs; have hs_nn : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s; nlinarith

private theorem inv_two_pow_mul_two_pow (m : ℕ) : (2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m = 1 := by
  rw [← mul_pow, inv_mul_cancel₀ (by norm_num), one_pow]

private theorem inv_two_pow_mul_two_pow_sq (m : ℕ) :
    (2 : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m) = (2 : ℝ) ^ m := by
  rw [← mul_assoc, inv_two_pow_mul_two_pow, one_mul]

private theorem inv_two_pow_mul_two_pow_mul (m : ℕ) (x : ℝ) :
    (2 : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ m * x) = x := by
  rw [← mul_assoc, inv_two_pow_mul_two_pow, one_mul]

private theorem toledo_quad_le (q : ℕ) (v a b c : ℝ) (ha : 0 < a) (hc : b ^ 2 / (4 * a) = c) :
    b * v - c * (2 : ℝ) ^ q ≤ a * ((2 : ℝ)⁻¹ ^ q * v ^ 2) := by
  subst hc
  have hsq : 0 ≤ a * (2 : ℝ)⁻¹ ^ q * (v - (b / (2 * a)) * (2 : ℝ) ^ q) ^ 2 := by positivity
  have hinv_sq := inv_two_pow_mul_two_pow_sq q
  have hinv_v := inv_two_pow_mul_two_pow_mul q v
  have heq : a * ((2 : ℝ)⁻¹ ^ q * v ^ 2) - b * v + (b ^ 2 / (4 * a)) * (2 : ℝ) ^ q =
      a * (2 : ℝ)⁻¹ ^ q * (v - (b / (2 * a)) * (2 : ℝ) ^ q) ^ 2 := by
    calc _ = a * ((2 : ℝ)⁻¹ ^ q * v ^ 2) - b * ((2 : ℝ)⁻¹ ^ q * ((2 : ℝ) ^ q * v)) +
               (b ^ 2 / (4 * a)) * ((2 : ℝ)⁻¹ ^ q * ((2 : ℝ) ^ q * (2 : ℝ) ^ q)) := by
             rw [hinv_sq, hinv_v]
         _ = _ := by field_simp; ring
  linarith

private theorem toledoDeficit_step_of_le_quarter {m j : ℕ} (hm : 2 ≤ m) (hj : j ≤ 2 ^ (m - 2)) :
    (j : ℝ) - (2 / 15 : ℝ) * (2 : ℝ) ^ m - (2 : ℝ)⁻¹ ^ m * toledoDelta m j ≤ 0 := by
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hdel := toledoDelta_ge_two_mul_sq hm hj
  have hdel_mul : (2 : ℝ)⁻¹ ^ m * (2 * (j : ℝ) ^ 2) ≤ (2 : ℝ)⁻¹ ^ m * toledoDelta m j :=
    mul_le_mul_of_nonneg_left hdel (by positivity)
  have hquad := toledo_quad_le m (j : ℝ) 2 1 (1 / 8) (by norm_num) (by norm_num)
  linarith

private def basisFejer (j r : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 j, min (k % 2 ^ (r + 1)) (2 ^ (r + 1) - k % 2 ^ (r + 1))

private theorem fejerSum_basisVec_eq_basisFejer (j r : ℕ) :
    fejerSum j (basisVec r) = (basisFejer j r : ℝ) := by
  simp [fejerSum, basisFejer, dirichletKernel_basisVec]

private theorem toledoDeficit_eval_step {m j : ℕ} (hj : j < 2 ^ m) :
    toledoDeficit (2 ^ m + j) = toledoDeficit j + (j : ℝ) -
      (2 : ℝ)⁻¹ ^ m * ((j : ℝ) * ((j : ℝ) + 1) / 2 +
        ((∑ r ∈ Finset.range m, basisFejer j r : ℕ) : ℝ)) := by
  rw [toledoDeficit_two_pow_add hj, toledoDelta]
  simp only [fejerSum_basisVec_eq_basisFejer, Nat.cast_sum]

private theorem toledoDeficit_step_val {m j B : ℕ} {dj val : ℝ} (hj : j < 2 ^ m)
    (hdj : toledoDeficit j = dj) (hb : ∑ r ∈ Finset.range m, basisFejer j r = B)
    (hval : dj + (j : ℝ) - (2 : ℝ)⁻¹ ^ m * ((j : ℝ) * ((j : ℝ) + 1) / 2 + (B : ℝ)) = val) :
    toledoDeficit (2 ^ m + j) = val := by
  rw [toledoDeficit_eval_step hj, hdj, hb, hval]

private theorem toledoDeficit_le_of_lt_sixteen {n : ℕ} (hn16 : n < 16) :
    toledoDeficit n ≤ (2 / 15 : ℝ) * (n : ℝ) := by
  let st (m j B : ℕ) {dj : ℝ} (v : ℝ) :=
    toledoDeficit_step_val (m := m) (j := j) (B := B) (dj := dj) (val := v)
  have h0 : toledoDeficit 0 = 0 := toledoDeficit_zero
  have h1 : toledoDeficit 1 = 0 := by simpa using toledoDeficit_two_pow 0
  have h2 : toledoDeficit 2 = 0 := by simpa using toledoDeficit_two_pow 1
  have h3 : toledoDeficit 3 = 0 := st 1 1 1 0 (by decide) h1 (by decide) (by norm_num)
  have h4 : toledoDeficit 4 = 0 := by simpa using toledoDeficit_two_pow 2
  have h5 : toledoDeficit 5 = 1 / 4 := st 2 1 2 (1 / 4) (by decide) h1 (by decide) (by norm_num)
  have h6 : toledoDeficit 6 = 1 / 4 := st 2 2 4 (1 / 4) (by decide) h2 (by decide) (by norm_num)
  have h7 : toledoDeficit 7 = 0 := st 2 3 6 0 (by decide) h3 (by decide) (by norm_num)
  have h8 : toledoDeficit 8 = 0 := by simpa using toledoDeficit_two_pow 3
  have h9 : toledoDeficit 9 = 1 / 2 := st 3 1 3 (1 / 2) (by decide) h1 (by decide) (by norm_num)
  have h10 : toledoDeficit 10 = 3 / 4 := st 3 2 7 (3 / 4) (by decide) h2 (by decide) (by norm_num)
  have h11 : toledoDeficit 11 = 3 / 4 := st 3 3 12 (3 / 4) (by decide) h3 (by decide) (by norm_num)
  have h12 : toledoDeficit 12 = 3 / 4 := st 3 4 16 (3 / 4) (by decide) h4 (by decide) (by norm_num)
  have h13 : toledoDeficit 13 = 3 / 4 := st 3 5 21 (3 / 4) (by decide) h5 (by decide) (by norm_num)
  have h14 : toledoDeficit 14 = 1 / 2 := st 3 6 25 (1 / 2) (by decide) h6 (by decide) (by norm_num)
  have h15 : toledoDeficit 15 = 0 := st 3 7 28 0 (by decide) h7 (by decide) (by norm_num)
  interval_cases n <;>
    norm_num [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15]

private theorem toledo_quarter_add_lin {k r : ℕ} (hr : r ≤ 2 ^ k) :
    (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k * toledoDelta (k + 2) (2 ^ k + r) =
      (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ k * toledoDelta k r) +
        (1 / 2 : ℝ) * (2 : ℝ) ^ k + 1 / 4 + (3 / 4 : ℝ) * (r : ℝ) := by
  rw [toledoDelta_quarter_add_eq hr]
  calc
    _ = (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ k * toledoDelta k r) +
          (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) +
          (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) +
          (3 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * (r : ℝ))) := by ring
    _ = _ := by
          rw [inv_two_pow_mul_two_pow_sq, inv_two_pow_mul_two_pow, inv_two_pow_mul_two_pow_mul,
            mul_one]

private theorem toledo_half_add_lin {k u : ℕ} (hk : 1 ≤ k) (hu : u ≤ 2 ^ (k - 1)) :
    (3 / 8 : ℝ) * (2 : ℝ) ^ k + 1 / 4 + (u : ℝ) +
      (2 : ℝ)⁻¹ ^ k * ((u : ℝ) ^ 2 - (u : ℝ)) / 2 ≤
    (2 : ℝ)⁻¹ ^ k * toledoDelta k (2 ^ (k - 1) + u) := by
  have hdel := toledoDelta_half_add hk hu
  rw [four_pow_eq] at hdel
  have h1 := mul_le_mul_of_nonneg_left hdel (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
  have h2 : (3 / 8 : ℝ) * (2 : ℝ) ^ k + 1 / 4 + (u : ℝ) +
      (2 : ℝ)⁻¹ ^ k * ((u : ℝ) ^ 2 - (u : ℝ)) / 2 =
      (2 : ℝ)⁻¹ ^ k *
        ((3 / 8 : ℝ) * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) + (1 / 4 : ℝ) * (2 : ℝ) ^ k +
          (2 : ℝ) ^ k * (u : ℝ) + (u : ℝ) ^ 2 - (u : ℝ) * ((u : ℝ) + 1) / 2) := by
    calc
      _ = (3 / 8 : ℝ) * ((2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * (2 : ℝ) ^ k)) +
          (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ k * (2 : ℝ) ^ k) +
          ((2 : ℝ)⁻¹ ^ k * ((2 : ℝ) ^ k * (u : ℝ))) +
          (2 : ℝ)⁻¹ ^ k * ((u : ℝ) ^ 2 - (u : ℝ)) / 2 := by
            rw [inv_two_pow_mul_two_pow_sq, inv_two_pow_mul_two_pow, inv_two_pow_mul_two_pow_mul,
              mul_one]
      _ = _ := by ring
  linarith

private theorem toledo_half_step_bound {k u : ℕ} (hk : 1 ≤ k) (hu1 : 1 ≤ u)
    (hu_le : u ≤ 2 ^ (k - 1)) :
    (3 / 8 : ℝ) * (2 : ℝ) ^ k + 1 / 4 + (u : ℝ) ≤
      (2 : ℝ)⁻¹ ^ k * toledoDelta k (2 ^ (k - 1) + u) := by
  have h1 := toledo_half_add_lin hk hu_le
  have hu1' : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
  have hle : (u : ℝ) ≤ (u : ℝ) ^ 2 := by rw [sq]; exact le_mul_of_one_le_left (by positivity) hu1'
  have hsq : 0 ≤ (2 : ℝ)⁻¹ ^ k * ((u : ℝ) ^ 2 - (u : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  linarith

private theorem two_pow_sub_one_eq_half {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k / 2 := by
  obtain ⟨c, rfl⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; ring

private theorem toledo_eq_half_bound {n : ℕ} (hn : 1 ≤ n) :
    (3 / 8 : ℝ) * (2 : ℝ) ^ n ≤ (2 : ℝ)⁻¹ ^ n * toledoDelta n (2 ^ (n - 1)) := by
  obtain ⟨c, rfl⟩ : ∃ c, n = c + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]; rw [toledoDelta_succ_left le_rfl]
  have h1 := toledoDelta_ge_sq (m := c) le_rfl
  have hc_nn : (0 : ℝ) ≤ (2 : ℝ) ^ c := by positivity
  have h2 : (3 / 2 : ℝ) * ((2 : ℝ) ^ c) ^ 2 ≤
      toledoDelta c (2 ^ c) + (2 : ℝ) ^ c * ((2 : ℝ) ^ c + 1) / 2 := by
    push_cast at h1 ⊢; nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ (c + 1))
  have h4 : (2 : ℝ)⁻¹ ^ (c + 1) * ((3 / 2 : ℝ) * ((2 : ℝ) ^ c) ^ 2) =
      (3 / 8 : ℝ) * (2 : ℝ) ^ (c + 1) := by
    calc
      _ = (3 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ c * ((2 : ℝ) ^ c * (2 : ℝ) ^ c)) := by rw [pow_succ]; ring
      _ = (3 / 8 : ℝ) * (2 : ℝ) ^ (c + 1) := by
            rw [inv_two_pow_mul_two_pow_sq, pow_succ]; ring
  push_cast at h3 ⊢; linarith

private theorem toledo_level_q_bound {q v : ℕ} (hq1 : 1 ≤ q) (hv_lt_h : v < 2 ^ (q - 1))
    (ih : ∀ i ≤ v, toledoDeficit i ≤ (2 / 15 : ℝ) * (i : ℝ)) :
    toledoDeficit v + (1147 / 960 : ℝ) * (v : ℝ) -
      (85 / 64 : ℝ) * ((2 : ℝ)⁻¹ ^ q * toledoDelta q v) -
      (17 / 96 : ℝ) * (2 : ℝ) ^ q - 57 / 64 ≤ 0 := by
  let F (k u : ℕ) : ℝ :=
    (85 / 64 : ℝ) * (u : ℝ) - (85 / 64 : ℝ) * ((2 : ℝ)⁻¹ ^ k * toledoDelta k u)
  have hF : ∀ k, ∀ u, 1 ≤ k → u < 2 ^ (k - 1) → F k u ≤ (17 / 96 : ℝ) * (2 : ℝ) ^ k := by
    intro k
    refine Nat.strongRecOn (motive := fun k ↦ ∀ u, 1 ≤ k → u < 2 ^ (k - 1) →
      F k u ≤ (17 / 96 : ℝ) * (2 : ℝ) ^ k) k fun k ih_k u hk1 hu_lt_h ↦ ?_
    rcases eq_or_lt_of_le hk1 with hk_eq1 | hk2
    · have hu0 : u = 0 := by rw [← hk_eq1] at hu_lt_h; simp at hu_lt_h; omega
      have hdel0 : toledoDelta k 0 = 0 := by simp [toledoDelta, fejerSum_zero]
      dsimp only [F]; rw [hu0, hdel0]; simp only [Nat.cast_zero, mul_zero, sub_self]; positivity
    · rcases le_or_gt u (2 ^ (k - 2)) with hu_q | hu_gt_q
      · have hdel_u := toledoDelta_ge_two_mul_sq hk2 hu_q
        have hdel_u_mul : (85 / 32 : ℝ) * ((2 : ℝ)⁻¹ ^ k * (u : ℝ) ^ 2) ≤
            (85 / 64 : ℝ) * ((2 : ℝ)⁻¹ ^ k * toledoDelta k u) := by
          have h1 := mul_le_mul_of_nonneg_left hdel_u (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
          linarith
        have hquad_u := toledo_quad_le k (u : ℝ) (85 / 32) (85 / 64) (85 / 512)
          (by norm_num) (by norm_num)
        have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
        dsimp only [F]; linarith
      · obtain ⟨c, hc⟩ : ∃ c, k = c + 2 := ⟨k - 2, by omega⟩
        have hw_lt : u - 2 ^ c < 2 ^ c := by
          have : 2 ^ (k - 1) = 2 ^ c + 2 ^ c := by
            rw [hc]; simp only [show c + 2 - 1 = c + 1 by omega]; ring
          omega
        set w := u - 2 ^ c
        have hu_w : u = 2 ^ c + w := by
          have : 2 ^ c < u := by
            rw [hc] at hu_gt_q; simp only [Nat.add_sub_cancel] at hu_gt_q; exact hu_gt_q
          omega
        have hlin_c : (2 : ℝ)⁻¹ ^ k * toledoDelta k u =
            (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ c * toledoDelta c w) +
              (1 / 2 : ℝ) * (2 : ℝ) ^ c + 1 / 4 + (3 / 4 : ℝ) * (w : ℝ) := by
          rw [hc, hu_w, pow_add]; norm_num
          have h := toledo_quarter_add_lin hw_lt.le; linarith
        have h2k_c : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ c := by rw [hc]; ring
        have hu_cast : (u : ℝ) = (2 : ℝ) ^ c + (w : ℝ) := by exact_mod_cast hu_w
        have hF_step : F k u =
            (85 / 128 : ℝ) * (2 : ℝ) ^ c + (85 / 256 : ℝ) * (w : ℝ) -
              (85 / 256 : ℝ) * ((2 : ℝ)⁻¹ ^ c * toledoDelta c w) - 85 / 256 := by
          dsimp only [F]; rw [hlin_c, hu_cast]; ring
        rw [hF_step, h2k_c]
        rcases eq_or_ne c 0 with rfl | hc0
        · have hw0 : w = 0 := by omega
          have hdel0 : toledoDelta 0 0 = 0 := by simp [toledoDelta, fejerSum_zero]
          rw [hw0, hdel0]; push_cast; norm_num
        · rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Nat.pos_of_ne_zero hc0)) with hc1 | hc2
          · have hc1' : c = 1 := hc1.symm
            have hw_lt2 : w < 2 := by
              have : 2 ^ c = 2 := by rw [hc1']; norm_num
              omega
            interval_cases w
            · have hdel0 : toledoDelta c 0 = 0 := by simp [toledoDelta, fejerSum_zero]
              rw [hdel0, hc1']; push_cast; norm_num
            · have hdel1 : toledoDelta c 1 = 2 := by
                rw [hc1']; simp [toledoDelta, fejerSum_one]; norm_num
              have hinv1 : (2 : ℝ)⁻¹ ^ c = 1 / 2 := by rw [hc1']; norm_num
              rw [hdel1, hinv1, hc1']; push_cast; norm_num
          · have h2c_nn : (0 : ℝ) ≤ (2 : ℝ) ^ c := by positivity
            rcases lt_trichotomy w (2 ^ (c - 1)) with hw_lt_h | hw_eq_h | hw_gt_h
            · rcases le_or_gt w (2 ^ (c - 2)) with hw_q | hw_gt_q
              · have hdel_c := toledoDelta_ge_two_mul_sq hc2 hw_q
                have hdel_c_mul : (85 / 128 : ℝ) * ((2 : ℝ)⁻¹ ^ c * (w : ℝ) ^ 2) ≤
                    (85 / 256 : ℝ) * ((2 : ℝ)⁻¹ ^ c * toledoDelta c w) := by
                  have h1 := mul_le_mul_of_nonneg_left hdel_c
                    (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ c)
                  linarith
                have hquad_w := toledo_quad_le c (w : ℝ) (85 / 128) (85 / 256) (85 / 2048)
                  (by norm_num) (by norm_num)
                linarith
              · obtain ⟨d, hd⟩ : ∃ d, c = d + 2 := ⟨c - 2, by omega⟩
                have hd_lt_w : 2 ^ d < w := by
                  rw [hd] at hw_gt_q; simp only [Nat.add_sub_cancel] at hw_gt_q; exact hw_gt_q
                have hz_lt : (w - 2 ^ d) < 2 ^ d := by
                  have hpow : 2 ^ (c - 1) = 2 ^ d + 2 ^ d := by
                    rw [hd]; simp only [show d + 2 - 1 = d + 1 by omega]; ring
                  have hw_lt2 : w < 2 ^ d + 2 ^ d := by rw [← hpow]; exact hw_lt_h
                  omega
                set z := w - 2 ^ d
                have hw_z : w = 2 ^ d + z := (Nat.add_sub_of_le hd_lt_w.le).symm
                have hd1 : 1 ≤ d := by
                  by_contra hd0
                  have hd_zero : d = 0 := by omega
                  rw [hd_zero] at hz_lt; simp only [pow_zero] at hz_lt; omega
                have hlin_d : (2 : ℝ)⁻¹ ^ c * toledoDelta c w =
                    (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ d * toledoDelta d z) +
                      (1 / 2 : ℝ) * (2 : ℝ) ^ d + 1 / 4 + (3 / 4 : ℝ) * (z : ℝ) := by
                  rw [hd, hw_z, pow_add]; norm_num
                  have h := toledo_quarter_add_lin hz_lt.le; linarith
                have h2c_d : (2 : ℝ) ^ c = 4 * (2 : ℝ) ^ d := by rw [hd]; ring
                have hw_cast : (w : ℝ) = (2 : ℝ) ^ d + (z : ℝ) := by exact_mod_cast hw_z
                have h2d_nn : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
                have hFd : F d z ≤ (17 / 96 : ℝ) * (2 : ℝ) ^ d := by
                  rcases lt_trichotomy z (2 ^ (d - 1)) with hz_lt_h | hz_eq_h | hz_gt_h
                  · exact ih_k d (by omega) z hd1 hz_lt_h
                  · have hz_c : (z : ℝ) = (2 : ℝ) ^ d / 2 := by
                      rw [hz_eq_h]; push_cast; exact two_pow_sub_one_eq_half hd1
                    have hdel_z : (3 / 8 : ℝ) * (2 : ℝ) ^ d ≤ (2 : ℝ)⁻¹ ^ d * toledoDelta d z :=
                      hz_eq_h ▸ toledo_eq_half_bound hd1
                    dsimp only [F]; rw [hz_c]; linarith
                  · have hpow : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
                      conv_lhs => rw [← Nat.sub_add_cancel hd1, pow_succ', two_mul]
                    set y := z - 2 ^ (d - 1)
                    have hz_y : z = 2 ^ (d - 1) + y := (Nat.add_sub_of_le hz_gt_h.le).symm
                    have hz_cast_y : (z : ℝ) = (2 : ℝ) ^ d / 2 + (y : ℝ) := by
                      have : (z : ℝ) = (2 : ℝ) ^ (d - 1) + (y : ℝ) := by exact_mod_cast hz_y
                      linarith [two_pow_sub_one_eq_half hd1]
                    have hdel_z := hz_y ▸
                      toledo_half_step_bound hd1 (by omega : 1 ≤ y) (by omega : y ≤ 2 ^ (d - 1))
                    dsimp only [F]; rw [hz_cast_y]; linarith
                dsimp only [F] at hFd
                rw [hlin_d, h2c_d, hw_cast]; linarith
            · have hw_c : (w : ℝ) = (2 : ℝ) ^ c / 2 := by
                rw [hw_eq_h]; push_cast; exact two_pow_sub_one_eq_half (by omega)
              have hdel_c_mul : (3 / 8 : ℝ) * (2 : ℝ) ^ c ≤ (2 : ℝ)⁻¹ ^ c * toledoDelta c w :=
                hw_eq_h ▸ toledo_eq_half_bound (by omega)
              rw [hw_c]; linarith
            · have hpow : 2 ^ c = 2 ^ (c - 1) + 2 ^ (c - 1) := by
                conv_lhs => rw [← Nat.sub_add_cancel (by omega : 1 ≤ c), pow_succ', two_mul]
              set z := w - 2 ^ (c - 1)
              have hw_z : w = 2 ^ (c - 1) + z := (Nat.add_sub_of_le hw_gt_h.le).symm
              have hw_cast : (w : ℝ) = (2 : ℝ) ^ c / 2 + (z : ℝ) := by
                have : (w : ℝ) = (2 : ℝ) ^ (c - 1) + (z : ℝ) := by exact_mod_cast hw_z
                linarith [two_pow_sub_one_eq_half (by omega : 1 ≤ c)]
              have hdel_z := hw_z ▸ toledo_half_step_bound
                (by omega : 1 ≤ c) (by omega : 1 ≤ z) (by omega : z ≤ 2 ^ (c - 1))
              rw [hw_cast]; linarith
  have hih_v := ih v le_rfl
  have hFq := hF q v hq1 hv_lt_h
  dsimp only [F] at hFq; linarith

private theorem toledoDeficit_two_pow_add_case2 {m j : ℕ} (hm4 : 4 ≤ m)
    (hgt1 : 2 ^ (m - 2) < j) (hq2 : j ≤ 2 ^ (m - 1))
    (ih : ∀ i < 2 ^ m + j, toledoDeficit i ≤ (2 / 15 : ℝ) * (i : ℝ)) :
    toledoDeficit (2 ^ m + j) ≤ (2 / 15 : ℝ) * ((2 ^ m + j : ℕ) : ℝ) := by
  have hj_lt : j < 2 ^ m := hq2.trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [toledoDeficit_two_pow_add hj_lt]
  obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have hk2 : 2 ≤ k := by omega
  have hr_le : j - 2 ^ k ≤ 2 ^ k := by
    have : 2 ^ (m - 1) = 2 ^ k + 2 ^ k := by
      rw [hk]; simp only [show k + 2 - 1 = k + 1 by omega]; ring
    omega
  set r := j - 2 ^ k
  have hj_r : j = 2 ^ k + r := by
    have : 2 ^ (m - 2) = 2 ^ k := by rw [hk]; simp only [Nat.add_sub_cancel]
    omega
  have h2m_k : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ k := by rw [hk]; ring
  have hinv_k : (2 : ℝ)⁻¹ ^ m = (1 / 4 : ℝ) * (2 : ℝ)⁻¹ ^ k := by rw [hk]; ring
  have hinv_k_sq := inv_two_pow_mul_two_pow_sq k
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rcases eq_or_lt_of_le hr_le with hr_eq | hr_lt
  · have hj_two_pow : j = 2 ^ (k + 1) := by rw [hj_r, hr_eq]; ring
    have hj_def0 : toledoDeficit j = 0 := by rw [hj_two_pow]; exact toledoDeficit_two_pow _
    have hdel_eq : toledoDelta m j =
        toledoDelta k (2 ^ k) + 2 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) + (2 : ℝ) ^ k +
          3 * ((2 : ℝ) ^ k * (2 : ℝ) ^ k) := by
      rw [hk, hj_r, hr_eq]; simpa using toledoDelta_quarter_add_eq (k := k) (r := 2 ^ k) le_rfl
    have hdel_k : ((2 : ℝ) ^ k) ^ 2 ≤ toledoDelta k (2 ^ k) := by
      simpa using toledoDelta_ge_sq (m := k) le_rfl
    have hj_cast : (j : ℝ) = 2 * (2 : ℝ) ^ k := by rw [hj_two_pow]; push_cast; ring
    rw [hj_def0, hdel_eq, hinv_k]; push_cast; rw [h2m_k, hj_cast]; nlinarith
  · have hj_def : toledoDeficit j =
        toledoDeficit r + (r : ℝ) - (2 : ℝ)⁻¹ ^ k * toledoDelta k r := by
      rw [hj_r]; exact toledoDeficit_two_pow_add hr_lt
    have hsimp_k : (2 : ℝ)⁻¹ ^ m * toledoDelta m j =
        (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ k * toledoDelta k r) +
          (1 / 2 : ℝ) * (2 : ℝ) ^ k + 1 / 4 + (3 / 4 : ℝ) * (r : ℝ) := by
      rw [hinv_k, hk, hj_r]; exact toledo_quarter_add_lin hr_le
    have hih_r := ih r (by omega)
    have hj_cast : (j : ℝ) = (2 : ℝ) ^ k + (r : ℝ) := by exact_mod_cast hj_r
    have h2k_nn : (0 : ℝ) ≤ (2 : ℝ) ^ k := by positivity
    rcases le_or_gt r (2 ^ (k - 1)) with hr_half | hr_gt_half
    · rcases le_or_gt r (2 ^ (k - 2)) with hr_q | hr_gt_q
      · have hdel_k := toledoDelta_ge_two_mul_sq hk2 hr_q
        have hdel_k_mul : 2 * ((2 : ℝ)⁻¹ ^ k * (r : ℝ) ^ 2) ≤ (2 : ℝ)⁻¹ ^ k * toledoDelta k r := by
          have h1 := mul_le_mul_of_nonneg_left hdel_k (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ k)
          linarith
        have hquad := toledo_quad_le k (r : ℝ) (5 / 2) (5 / 4) (5 / 32) (by norm_num) (by norm_num)
        rw [hj_def, hsimp_k]; push_cast; rw [h2m_k, hj_cast]; linarith
      · rcases eq_or_lt_of_le hr_half with hr_eq_h | hr_lt_h
        · have hdef_r : toledoDeficit r = 0 := hr_eq_h ▸ toledoDeficit_two_pow (k - 1)
          have hr_c : (r : ℝ) = (2 : ℝ) ^ k / 2 := by
            rw [hr_eq_h]; push_cast; exact two_pow_sub_one_eq_half (by omega)
          have hdel_mul : (3 / 8 : ℝ) * (2 : ℝ) ^ k ≤ (2 : ℝ)⁻¹ ^ k * toledoDelta k r :=
            hr_eq_h ▸ toledo_eq_half_bound (by omega)
          rw [hj_def, hsimp_k]; push_cast; rw [h2m_k, hj_cast]; linarith
        · set p := k - 2
          have hp : k = p + 2 := by omega
          have hp1 : 1 ≤ p := by
            by_contra hp0
            have hk2' : k = 2 := by omega
            subst hk2'; simp only [p] at hr_gt_q hr_lt_h; norm_num at hr_gt_q hr_lt_h; omega
          have hu_lt : r - 2 ^ p < 2 ^ p := by
            have hpow : 2 ^ (k - 1) = 2 ^ p + 2 ^ p := by
              rw [show k - 1 = p + 1 by omega, pow_succ']; ring
            omega
          set u := r - 2 ^ p
          have hr_u : r = 2 ^ p + u := (Nat.add_sub_of_le hr_gt_q.le).symm
          have hr_def : toledoDeficit r =
              toledoDeficit u + (u : ℝ) - (2 : ℝ)⁻¹ ^ p * toledoDelta p u := by
            rw [hr_u]; exact toledoDeficit_two_pow_add hu_lt
          have hsimp_p : (2 : ℝ)⁻¹ ^ k * toledoDelta k r =
              (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ p * toledoDelta p u) +
                (1 / 2 : ℝ) * (2 : ℝ) ^ p + 1 / 4 + (3 / 4 : ℝ) * (u : ℝ) := by
            rw [hp, hr_u, pow_add]; norm_num
            have h := toledo_quarter_add_lin hu_lt.le; linarith
          have h2k_p : (2 : ℝ) ^ k = 4 * (2 : ℝ) ^ p := by rw [hp, pow_add]; norm_num; ring
          have hr_cast_u : (r : ℝ) = (2 : ℝ) ^ p + (u : ℝ) := by exact_mod_cast hr_u
          have h2p_nn : (0 : ℝ) ≤ (2 : ℝ) ^ p := by positivity
          have hih_u := ih u (by omega)
          rcases lt_trichotomy u (2 ^ (p - 1)) with hu_lt_h | hu_eq_h | hu_gt_h
          · have hp2 : 2 ≤ p := by
              by_contra hp1'
              have hk3 : k = 3 := by omega
              subst hk3; simp only [u, p] at hu_lt_h; norm_num at hu_lt_h; omega
            rcases le_or_gt u (2 ^ (p - 2)) with hu_q | hu_gt_q
            · have hdel_p := toledoDelta_ge_two_mul_sq hp2 hu_q
              have hdel_p_mul : 2 * ((2 : ℝ)⁻¹ ^ p * (u : ℝ) ^ 2) ≤
                  (2 : ℝ)⁻¹ ^ p * toledoDelta p u := by
                have h1 := mul_le_mul_of_nonneg_left hdel_p
                  (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ p)
                linarith
              have hquad := toledo_quad_le p (u : ℝ) (21 / 8) (21 / 16) (21 / 128)
                (by norm_num) (by norm_num)
              rw [hj_def, hsimp_k]; push_cast; rw [h2m_k, hj_cast]
              rw [hr_def, hsimp_p, h2k_p, hr_cast_u]; linarith
            · set q := p - 2
              have hq : p = q + 2 := by omega
              have hv_lt : u - 2 ^ q < 2 ^ q := by
                have hpow : 2 ^ (p - 1) = 2 ^ q + 2 ^ q := by
                  rw [show p - 1 = q + 1 by omega, pow_succ']; ring
                rw [hpow] at hu_lt_h; omega
              set v := u - 2 ^ q
              have hu_v : u = 2 ^ q + v := (Nat.add_sub_of_le hu_gt_q.le).symm
              have hq1 : 1 ≤ q := by
                by_contra hq0
                have hq_zero : q = 0 := by omega
                rw [hq_zero] at hv_lt; simp only [pow_zero] at hv_lt; omega
              have hu_def : toledoDeficit u =
                  toledoDeficit v + (v : ℝ) - (2 : ℝ)⁻¹ ^ q * toledoDelta q v := by
                rw [hu_v]; exact toledoDeficit_two_pow_add hv_lt
              have hsimp_q : (2 : ℝ)⁻¹ ^ p * toledoDelta p u =
                  (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ q * toledoDelta q v) +
                    (1 / 2 : ℝ) * (2 : ℝ) ^ q + 1 / 4 + (3 / 4 : ℝ) * (v : ℝ) := by
                rw [hq, hu_v, pow_add]; norm_num
                have h := toledo_quarter_add_lin hv_lt.le; linarith
              have h2p_q : (2 : ℝ) ^ p = 4 * (2 : ℝ) ^ q := by rw [hq, pow_add]; norm_num; ring
              have hu_cast_v : (u : ℝ) = (2 : ℝ) ^ q + (v : ℝ) := by exact_mod_cast hu_v
              have h2q_nn : (0 : ℝ) ≤ (2 : ℝ) ^ q := by positivity
              have hih_v := ih v (by omega)
              have hbase : toledoDeficit j + (j : ℝ) - (2 : ℝ)⁻¹ ^ m * toledoDelta m j -
                  (2 / 15 : ℝ) * ((2 ^ m + j : ℕ) : ℝ) =
                  toledoDeficit v + (1147 / 960 : ℝ) * (v : ℝ) -
                    (85 / 64 : ℝ) * ((2 : ℝ)⁻¹ ^ q * toledoDelta q v) -
                    (17 / 96 : ℝ) * (2 : ℝ) ^ q - 57 / 64 := by
                rw [hj_def, hsimp_k]; push_cast; rw [h2m_k, hj_cast]
                rw [hr_def, hsimp_p, h2k_p, hr_cast_u, hu_def, hsimp_q, h2p_q, hu_cast_v]; ring
              suffices hgoal : toledoDeficit v + (1147 / 960 : ℝ) * (v : ℝ) -
                  (85 / 64 : ℝ) * ((2 : ℝ)⁻¹ ^ q * toledoDelta q v) -
                  (17 / 96 : ℝ) * (2 : ℝ) ^ q - 57 / 64 ≤ 0 by linarith
              rcases lt_trichotomy v (2 ^ (q - 1)) with hv_lt_h | hv_eq_h | hv_gt_h
              · exact toledo_level_q_bound hq1 hv_lt_h (fun i hi ↦ ih i (by omega))
              · have hdef_v : toledoDeficit v = 0 := hv_eq_h ▸ toledoDeficit_two_pow (q - 1)
                have hv_c : (v : ℝ) = (2 : ℝ) ^ q / 2 := by
                  rw [hv_eq_h]; push_cast; exact two_pow_sub_one_eq_half hq1
                have hdel_v_mul : (3 / 8 : ℝ) * (2 : ℝ) ^ q ≤ (2 : ℝ)⁻¹ ^ q * toledoDelta q v :=
                  hv_eq_h ▸ toledo_eq_half_bound hq1
                linarith
              · have hpow : 2 ^ q = 2 ^ (q - 1) + 2 ^ (q - 1) := by
                  conv_lhs => rw [← Nat.sub_add_cancel hq1, pow_succ', two_mul]
                set w' := v - 2 ^ (q - 1)
                have hv_w' : v = 2 ^ (q - 1) + w' := (Nat.add_sub_of_le hv_gt_h.le).symm
                have hv_cast_w' : (v : ℝ) = (2 : ℝ) ^ q / 2 + (w' : ℝ) := by
                  have : (v : ℝ) = (2 : ℝ) ^ (q - 1) + (w' : ℝ) := by exact_mod_cast hv_w'
                  linarith [two_pow_sub_one_eq_half hq1]
                have hdel_v_simp := hv_w' ▸
                  toledo_half_step_bound hq1 (by omega : 1 ≤ w') (by omega : w' ≤ 2 ^ (q - 1))
                rw [hv_cast_w']; linarith
          · have hdef_u : toledoDeficit u = 0 := hu_eq_h ▸ toledoDeficit_two_pow (p - 1)
            have hu_c : (u : ℝ) = (2 : ℝ) ^ p / 2 := by
              rw [hu_eq_h]; push_cast; exact two_pow_sub_one_eq_half hp1
            have hdel_p_mul : (3 / 8 : ℝ) * (2 : ℝ) ^ p ≤ (2 : ℝ)⁻¹ ^ p * toledoDelta p u :=
              hu_eq_h ▸ toledo_eq_half_bound hp1
            rw [hj_def, hsimp_k]; push_cast; rw [h2m_k, hj_cast]
            rw [hr_def, hsimp_p, h2k_p, hr_cast_u]; linarith
          · have hpow : 2 ^ p = 2 ^ (p - 1) + 2 ^ (p - 1) := by
              conv_lhs => rw [← Nat.sub_add_cancel hp1, pow_succ', two_mul]
            set w := u - 2 ^ (p - 1)
            have hu_w : u = 2 ^ (p - 1) + w := (Nat.add_sub_of_le hu_gt_h.le).symm
            have hu_cast_w : (u : ℝ) = (2 : ℝ) ^ p / 2 + (w : ℝ) := by
              have : (u : ℝ) = (2 : ℝ) ^ (p - 1) + (w : ℝ) := by exact_mod_cast hu_w
              linarith [two_pow_sub_one_eq_half hp1]
            have hdel_p_simp := hu_w ▸
              toledo_half_step_bound hp1 (by omega : 1 ≤ w) (by omega : w ≤ 2 ^ (p - 1))
            rw [hj_def, hsimp_k]; push_cast; rw [h2m_k, hj_cast]
            rw [hr_def, hsimp_p, h2k_p, hr_cast_u, hu_cast_w]; linarith
    · have hk1 : 1 ≤ k := by omega
      have hpow : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel hk1, pow_succ', two_mul]
      set u := r - 2 ^ (k - 1)
      have hr_u : r = 2 ^ (k - 1) + u := (Nat.add_sub_of_le hr_gt_half.le).symm
      have hr_cast : (r : ℝ) = (2 : ℝ) ^ k / 2 + (u : ℝ) := by
        have : (r : ℝ) = (2 : ℝ) ^ (k - 1) + (u : ℝ) := by exact_mod_cast hr_u
        linarith [two_pow_sub_one_eq_half hk1]
      have hdel_k_simp := hr_u ▸
        toledo_half_step_bound hk1 (by omega : 1 ≤ u) (by omega : u ≤ 2 ^ (k - 1))
      rw [hj_def, hsimp_k]; push_cast; rw [h2m_k, hj_cast, hr_cast]; linarith

private theorem toledoDeficit_two_pow_add_case3_pos {m s : ℕ} (hm4 : 4 ≤ m) (hq3 : s < 2 ^ (m - 2))
    (ih : ∀ i < 2 ^ m + (2 ^ (m - 1) + s), toledoDeficit i ≤ (2 / 15 : ℝ) * (i : ℝ)) :
    toledoDeficit (2 ^ (m - 1) + s) + (2 ^ (m - 1) + s : ℕ) -
      (2 : ℝ)⁻¹ ^ m * toledoDelta m (2 ^ (m - 1) + s) ≤
      (2 / 15 : ℝ) * ((2 ^ m + (2 ^ (m - 1) + s) : ℕ) : ℝ) := by
  have hm_sub_add : (m - 1) + 1 = m := by omega
  have hm_split2 : 2 ^ m = 4 * 2 ^ (m - 2) := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
    rw [hk]; simp only [Nat.add_sub_cancel]; ring
  have hs_le : s ≤ 2 ^ (m - 1) := hq3.le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hs_lt1 : s < 2 ^ (m - 1) := hq3.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have hj_def := toledoDeficit_two_pow_add (m := m - 1) (j := s) hs_lt1
  have hdel_m : toledoDelta m (2 ^ (m - 1) + s) = toledoDelta (m - 1) s +
      (3 * (4 : ℝ) ^ (m - 1) + (2 : ℝ) ^ (m - 1)) / 2 +
      2 * (2 : ℝ) ^ (m - 1) * (s : ℝ) - (s : ℝ) * ((s : ℝ) + 1) / 2 := by
    have h1 := toledoDelta_succ_add (m := m - 1) (j := s) hs_le; rwa [hm_sub_add] at h1
  have hinv_half : (2 : ℝ)⁻¹ ^ (m - 1) = 2 * (2 : ℝ)⁻¹ ^ m := by
    have : (2 : ℝ)⁻¹ ^ m = (2 : ℝ)⁻¹ ^ (m - 1) * (2 : ℝ)⁻¹ := by
      conv_lhs => rw [← hm_sub_add, pow_succ]
    linarith
  have h2_half : (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m / 2 := two_pow_sub_one_eq_half (by omega)
  have h4_quarter : (4 : ℝ) ^ (m - 1) = (4 : ℝ) ^ m / 4 := by
    have : (4 : ℝ) ^ m = 4 * (4 : ℝ) ^ (m - 1) := by conv_lhs => rw [← hm_sub_add, pow_succ']
    linarith
  have hih_s : toledoDeficit s ≤ (2 / 15 : ℝ) * (s : ℝ) := ih s (by omega)
  have hdel_s := toledoDelta_ge_three_halves_sq (by omega : 1 ≤ m - 1) hq3.le
  have hdel_s_mul : (3 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (s : ℝ) ^ 2) ≤
      (2 : ℝ)⁻¹ ^ m * toledoDelta (m - 1) s := by
    have h1 := mul_le_mul_of_nonneg_left hdel_s (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m); linarith
  have hs_le_q2 : (s : ℝ) ≤ (2 : ℝ) ^ m / 4 := by
    have : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by exact_mod_cast hm_split2
    have : (s : ℝ) ≤ (2 : ℝ) ^ (m - 2) := by exact_mod_cast hq3.le
    linarith
  have h4_eq := four_pow_eq m; have hinv_mul := inv_two_pow_mul_two_pow m
  have hs_inv_le : (2 : ℝ)⁻¹ ^ m * (s : ℝ) ≤ 1 / 4 := by
    have h1 := mul_le_mul_of_nonneg_left hs_le_q2 (by positivity : (0 : ℝ) ≤ (2 : ℝ)⁻¹ ^ m)
    have h2 : (2 : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ m / 4) = 1 / 4 := by
      calc _ = (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m) := by ring
           _ = 1 / 4 := by rw [hinv_mul, mul_one]
    linarith
  have hs_tri : (2 : ℝ)⁻¹ ^ m * ((s : ℝ) * ((s : ℝ) + 1) / 2) ≤
      (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (s : ℝ) ^ 2) + 1 / 8 := by
    have heq : (2 : ℝ)⁻¹ ^ m * ((s : ℝ) * ((s : ℝ) + 1) / 2) =
        (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (s : ℝ) ^ 2) + (1 / 2 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (s : ℝ)) := by
      ring
    linarith
  have hquad := toledo_quad_le m (s : ℝ) 4 1 (1 / 16) (by norm_num) (by norm_num)
  have hsimp_m : (2 : ℝ)⁻¹ ^ m *
      (toledoDelta (m - 1) s + (3 * ((2 : ℝ) ^ m * (2 : ℝ) ^ m / 4) + (2 : ℝ) ^ m / 2) / 2 +
        2 * ((2 : ℝ) ^ m / 2) * (s : ℝ) - (s : ℝ) * ((s : ℝ) + 1) / 2) =
      (2 : ℝ)⁻¹ ^ m * toledoDelta (m - 1) s + (3 / 8 : ℝ) * (2 : ℝ) ^ m + 1 / 4 + (s : ℝ) -
        (2 : ℝ)⁻¹ ^ m * ((s : ℝ) * ((s : ℝ) + 1) / 2) := by
    calc _ = (2 : ℝ)⁻¹ ^ m * toledoDelta (m - 1) s +
             (3 / 8 : ℝ) * ((2 : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ m * (2 : ℝ) ^ m)) +
             (1 / 4 : ℝ) * ((2 : ℝ)⁻¹ ^ m * (2 : ℝ) ^ m) +
             ((2 : ℝ)⁻¹ ^ m * ((2 : ℝ) ^ m * (s : ℝ))) -
             (2 : ℝ)⁻¹ ^ m * ((s : ℝ) * ((s : ℝ) + 1) / 2) := by ring
         _ = _ := by
             rw [inv_two_pow_mul_two_pow_sq, hinv_mul, inv_two_pow_mul_two_pow_mul, mul_one]
  have h2m_nn : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  rw [hj_def, hdel_m, h4_quarter, h4_eq]; push_cast; rw [hinv_half, h2_half, hsimp_m]; linarith

private theorem toledoDeficit_two_pow_add_case3 {m j : ℕ} (hm4 : 4 ≤ m)
    (hgt2 : 2 ^ (m - 1) < j) (hj_lt : j < 2 ^ m)
    (ih : ∀ i < 2 ^ m + j, toledoDeficit i ≤ (2 / 15 : ℝ) * (i : ℝ)) :
    toledoDeficit (2 ^ m + j) ≤ (2 / 15 : ℝ) * ((2 ^ m + j : ℕ) : ℝ) := by
  rw [toledoDeficit_two_pow_add hj_lt]
  have hinv_mul := inv_two_pow_mul_two_pow m; have hlin1 := inv_two_pow_mul_two_pow_sq m
  have h4_eq := four_pow_eq m; have hm_sub_add : (m - 1) + 1 = m := by omega
  have hm_split1 : 2 ^ m = 2 * 2 ^ (m - 1) := by
    obtain ⟨k, hk⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [hk]; simp only [Nat.add_sub_cancel]; ring
  have hs_le : j - 2 ^ (m - 1) ≤ 2 ^ (m - 1) := by omega
  set s := j - 2 ^ (m - 1)
  have hj_s : j = 2 ^ (m - 1) + s := (Nat.add_sub_of_le hgt2.le).symm
  have hj_cast : (j : ℝ) = (2 : ℝ) ^ m / 2 + (s : ℝ) := by
    have : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) := by exact_mod_cast hm_split1
    have : (j : ℝ) = (2 : ℝ) ^ (m - 1) + (s : ℝ) := by exact_mod_cast hj_s
    linarith
  have hlin2 := inv_two_pow_mul_two_pow_mul m (s : ℝ)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  rcases le_or_gt (2 ^ (m - 2)) s with hq4 | hq3
  · have hih_j := ih j (by omega)
    have hdel := toledoDelta_half_add (by omega : 1 ≤ m) hs_le; rw [← hj_s] at hdel
    have hdel_mul : (2 : ℝ)⁻¹ ^ m *
        ((3 / 8 : ℝ) * (4 : ℝ) ^ m + (1 / 4 : ℝ) * (2 : ℝ) ^ m +
          (2 : ℝ) ^ m * (s : ℝ) + (s : ℝ) ^ 2 - (s : ℝ) * ((s : ℝ) + 1) / 2) ≤
        (2 : ℝ)⁻¹ ^ m * toledoDelta m j := mul_le_mul_of_nonneg_left hdel (by positivity)
    have hs1 : (1 : ℝ) ≤ (s : ℝ) := by
      have : 1 ≤ s := (Nat.one_le_two_pow).trans hq4; exact_mod_cast this
    have hs_sq : 0 ≤ (2 : ℝ)⁻¹ ^ m * ((s : ℝ) ^ 2 - (s : ℝ)) :=
      mul_nonneg (by positivity) (by nlinarith)
    rw [h4_eq] at hdel_mul; rw [hj_cast] at hih_j; push_cast; nlinarith
  · rw [hj_s] at ih ⊢; exact toledoDeficit_two_pow_add_case3_pos hm4 hq3 ih

private theorem toledoDeficit_le (n : ℕ) : toledoDeficit n ≤ (2 / 15 : ℝ) * (n : ℝ) := by
  refine Nat.strongRecOn (motive := fun n ↦ toledoDeficit n ≤ (2 / 15 : ℝ) * (n : ℝ)) n
    fun n ih ↦ ?_
  by_cases hn16 : n < 16
  · exact toledoDeficit_le_of_lt_sixteen hn16
  · push Not at hn16
    have hn0 : n ≠ 0 := by omega
    set m := Nat.log 2 n
    have hm4 : 4 ≤ m := (Nat.le_log_iff_pow_le (by decide) hn0).mpr hn16
    have hm_le : 2 ^ m ≤ n := Nat.pow_log_le_self 2 hn0
    have hn_lt : n < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have h2m : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    have hj_lt : n - 2 ^ m < 2 ^ m := by omega
    set j := n - 2 ^ m
    have hn_eq : n = 2 ^ m + j := (Nat.add_sub_of_le hm_le).symm
    rw [hn_eq] at ih ⊢
    rcases le_or_gt j (2 ^ (m - 2)) with hq1 | hgt1
    · rw [toledoDeficit_two_pow_add hj_lt]
      have hih_j := ih j (by omega)
      have hstep := toledoDeficit_step_of_le_quarter (by omega : 2 ≤ m) hq1
      push_cast; linarith
    · rcases le_or_gt j (2 ^ (m - 1)) with hq2 | hgt2
      · exact toledoDeficit_two_pow_add_case2 hm4 hgt1 hq2 ih
      · exact toledoDeficit_two_pow_add_case3 hm4 hgt2 hj_lt ih

private theorem integral_abs_fejerKernel_eq_inv_mul (n : ℕ) :
    ∫ x, |fejerKernel n x| ∂haar = (n : ℝ)⁻¹ * ∫ x, |fejerSum n x| ∂haar := by
  have habs : (fun x ↦ |fejerKernel n x|) = fun x ↦ (n : ℝ)⁻¹ * |fejerSum n x| :=
    funext fun x ↦ by
      rw [fejerKernel_eq_inv_mul_fejerSum, abs_mul, abs_of_nonneg (by positivity)]
  rw [habs, integral_const_mul]

/-- Toledo's sharp `L¹` upper bound (2018): for every `n : ℕ`, the `L¹(haar)` norm of
`fejerKernel n` is at most `17 / 15`. -/
theorem integral_abs_fejerKernel_le_seventeen_div_fifteen (n : ℕ) :
    ∫ x, |fejerKernel n x| ∂haar ≤ 17 / 15 := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp; norm_num
  · have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [integral_abs_fejerKernel_eq_inv_mul, integral_abs_fejerSum_eq_add_toledoDeficit]
    have h1 := mul_le_mul_of_nonneg_left
      (show (n : ℝ) + toledoDeficit n ≤ (17 / 15 : ℝ) * (n : ℝ) by linarith [toledoDeficit_le n])
      (inv_nonneg.mpr hpos.le)
    have h2 : (n : ℝ)⁻¹ * ((17 / 15 : ℝ) * (n : ℝ)) = 17 / 15 := by field_simp
    linarith

private def toledoSample : ℕ → ℕ
  | 0 => 1
  | k + 1 => 2 ^ (2 * (k + 1)) + toledoSample k

private theorem toledoSample_pos (k : ℕ) : 1 ≤ toledoSample k := by
  induction k with
  | zero => decide
  | succ k ih =>
    have hpos : 0 < 2 ^ (2 * (k + 1)) := by positivity
    simp only [toledoSample]; omega

private theorem three_mul_toledoSample (k : ℕ) : 3 * toledoSample k = 4 ^ (k + 1) - 1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    simp only [toledoSample]
    have h2 : 2 ^ (2 * (k + 1)) = 4 ^ (k + 1) := by rw [pow_mul]; norm_num
    have hpow_ge : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have hpow_succ : 4 ^ (k + 1 + 1) = 4 * 4 ^ (k + 1) := by ring
    rw [h2, hpow_succ]; omega

private theorem toledoSample_lt_two_pow (k : ℕ) : toledoSample k < 2 ^ (2 * (k + 1)) := by
  have h3 := three_mul_toledoSample k
  have h2 : 2 ^ (2 * (k + 1)) = 4 ^ (k + 1) := by rw [pow_mul]; norm_num
  have hpos : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide); omega

private theorem five_mul_toledoDelta_sample (k : ℕ) :
    5 * toledoDelta (2 * (k + 1)) (toledoSample k) = (16 : ℝ) ^ (k + 1) - 1 := by
  induction k with
  | zero =>
    have h1 : toledoDelta 2 1 = 3 := by
      simp only [toledoDelta, Finset.sum_range_succ, Finset.sum_range_zero, fejerSum_one]; norm_num
    change 5 * toledoDelta 2 1 = (16 : ℝ) ^ 1 - 1; linarith
  | succ k ih =>
    have hk1 : toledoSample (k + 1) ≤ 2 ^ (2 * (k + 1) + 1) := by
      simp only [toledoSample]; have hlt := toledoSample_lt_two_pow k
      have hpow : 2 ^ (2 * (k + 1) + 1) = 2 ^ (2 * (k + 1)) + 2 ^ (2 * (k + 1)) := by ring
      omega
    rw [show 2 * (k + 1 + 1) = (2 * (k + 1) + 1) + 1 by omega, toledoDelta_succ_left hk1]
    simp only [toledoSample]; rw [toledoDelta_succ_add (toledoSample_lt_two_pow k).le]
    have h4 : (4 : ℝ) ^ (2 * (k + 1)) = (16 : ℝ) ^ (k + 1) := by rw [pow_mul]; norm_num
    have h2 : (2 : ℝ) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) := by rw [pow_mul]; norm_num
    have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have h3s : 3 * (toledoSample k : ℝ) = (4 : ℝ) ^ (k + 1) - 1 := by
      exact_mod_cast three_mul_toledoSample k
    have h16_step : (16 : ℝ) ^ (k + 1 + 1) = 16 * (16 : ℝ) ^ (k + 1) := by ring
    have h16 : (16 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 1) * (4 : ℝ) ^ (k + 1) := by
      rw [← h4, two_mul, pow_add]
    push_cast; rw [h4, h2, h16_step]; nlinarith

private theorem fifteen_mul_toledoDeficit_sample_ge (k : ℕ) :
    2 * (toledoSample k : ℝ) - 5 * (k : ℝ) - 2 ≤ 15 * toledoDeficit (toledoSample k) := by
  induction k with
  | zero =>
    have h0 : toledoDeficit 1 = 0 := by simpa using toledoDeficit_two_pow 0
    simp [toledoSample, h0]
  | succ k ih =>
    have hstep := toledoDeficit_two_pow_add (m := 2 * (k + 1)) (j := toledoSample k)
      (toledoSample_lt_two_pow k)
    have h2 : (2 : ℝ) ^ (2 * (k + 1)) = (4 : ℝ) ^ (k + 1) := by rw [pow_mul]; norm_num
    have hsamp : (toledoSample (k + 1) : ℝ) = (4 : ℝ) ^ (k + 1) + (toledoSample k : ℝ) := by
      simp only [toledoSample, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]; rw [h2]
    have h5 := five_mul_toledoDelta_sample k
    have hinv4 : (2 : ℝ)⁻¹ ^ (2 * (k + 1)) = (4 : ℝ)⁻¹ ^ (k + 1) := by rw [pow_mul]; norm_num
    have h16_4 : (4 : ℝ)⁻¹ ^ (k + 1) * (16 : ℝ) ^ (k + 1) = (4 : ℝ) ^ (k + 1) := by
      rw [← mul_pow]; norm_num
    have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    have h3s : 3 * (toledoSample k : ℝ) = (4 : ℝ) ^ (k + 1) - 1 := by
      exact_mod_cast three_mul_toledoSample k
    have hinv_nn : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ (k + 1) := by positivity
    change 2 * (toledoSample (k + 1) : ℝ) - 5 * ((k + 1 : ℕ) : ℝ) - 2 ≤
      15 * toledoDeficit (2 ^ (2 * (k + 1)) + toledoSample k)
    rw [hstep, hinv4]; push_cast; nlinarith

private theorem sq_succ_le_four_pow_succ (k : ℕ) : ((k : ℝ) + 1) ^ 2 ≤ (4 : ℝ) ^ (k + 1) := by
  induction k with
  | zero => norm_num
  | succ m ihm =>
    have hm : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; have hsq : 0 ≤ (m : ℝ) ^ 2 := sq_nonneg _
    rw [pow_succ]; push_cast; ring_nf at ihm ⊢; linarith

/-- Toledo's sharp `L¹` supremum (2018):
`sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = ∫ x, |fejerKernel n x| ∂haar} = 17 / 15`. -/
theorem sSup_integral_abs_fejerKernel :
    sSup {r : ℝ | ∃ n : ℕ, 1 ≤ n ∧ r = ∫ x, |fejerKernel n x| ∂haar} = 17 / 15 := by
  refine csSup_eq_of_forall_le_of_forall_lt_exists_gt ⟨1, ⟨1, le_rfl, by simp⟩⟩
    (by rintro r ⟨n, _, rfl⟩; exact integral_abs_fejerKernel_le_seventeen_div_fifteen n) ?_
  intro w hw
  have hdiff_pos : 0 < 17 / 15 - w := sub_pos.mpr hw
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (17 / 15 - w))
  let n := toledoSample k
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (toledoSample_pos k)
  have hfour_ge := sq_succ_le_four_pow_succ k
  have h3n : 3 * (n : ℝ) = (4 : ℝ) ^ (k + 1) - 1 := by
    have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by decide)
    exact_mod_cast three_mul_toledoSample k
  have hdef := fifteen_mul_toledoDeficit_sample_ge k
  refine ⟨∫ x, |fejerKernel n x| ∂haar, ⟨n, toledoSample_pos k, rfl⟩, ?_⟩
  rw [integral_abs_fejerKernel_eq_inv_mul, integral_abs_fejerSum_eq_add_toledoDeficit]
  have hkd : 1 < (k : ℝ) * (17 / 15 - w) := (div_lt_iff₀ hdiff_pos).mp hk
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hk_bound : 5 * (k : ℝ) + 2 < 15 * (17 / 15 - w) * (n : ℝ) := by
    have h3n_ge : (k : ℝ) * ((k : ℝ) + 2) ≤ 3 * (n : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h3n_ge (by positivity : 0 ≤ 5 * (17 / 15 - w)); nlinarith
  have hnum : w * (15 * (n : ℝ)) < 15 * ((n : ℝ) + toledoDeficit n) := by linarith
  have hdiv := (lt_div_iff₀ (by positivity : (0 : ℝ) < 15 * (n : ℝ))).mpr hnum
  have heq_div : 15 * ((n : ℝ) + toledoDeficit n) / (15 * (n : ℝ)) =
      (n : ℝ)⁻¹ * ((n : ℝ) + toledoDeficit n) := by field_simp
  linarith

end CantorDyadicGroup

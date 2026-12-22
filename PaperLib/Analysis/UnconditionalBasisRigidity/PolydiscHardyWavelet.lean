module

public import PaperLib.Analysis.UnconditionalBasisRigidity.PolydiscHardyBell

import Mathlib.Analysis.Fourier.AddCircle

/-!
# Analytic Malvar–Coifman–Meyer DCT-IV Polynomial Wavelet Basis

This module assembles the 1D orthonormal basis `{wavPoly e}` of analytic trigonometric polynomials
from the smooth bells and DCT-IV matrix in `PolydiscHardyBell`:

1. **Index bijection `wavIdxEquivNat : WavIdx ≃ ℕ`** sending `(j, k) ↦ scaleStart j + k`.
2. **Exact discrete and $L^2(\mathbb{T})$ orthonormality**: `sum_wavCoeff_mul_wavCoeff` and
   `integral_wavPoly_mul_conj`.
3. **Exact finite Parseval reconstruction**: `sum_wavCoeff_mode_mul` and
   `monomial_eq_sum_wavPoly`.
4. **Arbitrary-order rapid spatial decay**: `exists_wavPoly_decay` around the symmetric pair of
   centers `±wavCenter e` on `AddCircle (1 : ℝ)`.
5. **Associated dyadic intervals `wavInterval e ⊆ [0, 1)`** satisfying exact dyadic dichotomy
   `wavInterval_dyadic_dichotomy`.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real ComplexConjugate
open PolydiscHardyCore

namespace PolydiscHardyWavelet

/-! ### Section 1: Wavelet Index and Polynomials -/

section WaveletDefs

/-- Index type for the 1D analytic Malvar–Coifman–Meyer wavelet basis: pairs `(j, k)` with
`k < scaleLen j`. -/
abbrev WavIdx : Type := {e : ℕ × ℕ // e.2 < scaleLen e.1}

/-- Explicit bijection `WavIdx ≃ ℕ` sending `(j, k) ↦ scaleStart j + k`. -/
def wavIdxEquivNat : WavIdx ≃ ℕ where
  toFun e := scaleStart e.val.1 + e.val.2
  invFun n := ⟨(scaleOfNat n, n - scaleStart (scaleOfNat n)), by
    dsimp only
    have h1 := scaleStart_le_of_scaleOfNat n
    have h2 := lt_scaleStart_succ_of_scaleOfNat n
    have h3 := scaleStart_add_scaleLen (scaleOfNat n)
    omega⟩
  left_inv e := by
    rcases e with ⟨⟨j, k⟩, hk⟩
    apply Subtype.ext
    have hj : scaleOfNat (scaleStart j + k) = j := by
      dsimp only at hk
      rw [scaleOfNat_eq_iff]
      have h3 := scaleStart_add_scaleLen j
      exact ⟨Nat.le_add_right _ _, by omega⟩
    dsimp only
    ext
    · exact hj
    · dsimp only; rw [hj]; omega
  right_inv n := by
    dsimp only
    have h1 := scaleStart_le_of_scaleOfNat n
    omega

/-- Real Fourier coefficient `wavCoeff e n = bell j n * dctCos j k n` of the `e`-th wavelet. -/
noncomputable def wavCoeff (e : WavIdx) (n : ℕ) : ℝ :=
  bell e.val.1 n * dctCos e.val.1 e.val.2 n

/-- Analytic polynomial wavelet `w_e(z) = ∑_{n ∈ wavSupp j} wavCoeff e n * z ^ n`. -/
noncomputable def wavPoly (e : WavIdx) (z : ℂ) : ℂ :=
  ∑ n ∈ wavSupp e.val.1, (wavCoeff e n : ℂ) * z ^ n

theorem wavPoly_def (e : WavIdx) (z : ℂ) :
    wavPoly e z = ∑ n ∈ wavSupp e.val.1, (wavCoeff e n : ℂ) * z ^ n := rfl

/-- Finite set of wavelets at scale `j`. -/
def wavIdxOfScale (j : ℕ) : Finset WavIdx :=
  (Finset.range (scaleLen j)).attach.map
    ⟨fun k ↦ ⟨(j, k.val), Finset.mem_range.mp k.property⟩,
      fun a b h ↦ Subtype.ext (by simpa using congrArg (fun x : WavIdx ↦ x.val.2) h)⟩

/-- Finite set of all wavelets whose frequency support can contain mode `m`. -/
def wavIdxOfMode (m : ℕ) : Finset WavIdx :=
  (Finset.range (scaleOfNat m + 2)).biUnion wavIdxOfScale

@[simp]
theorem mem_wavIdxOfScale_iff (j : ℕ) (e : WavIdx) :
    e ∈ wavIdxOfScale j ↔ e.val.1 = j := by
  simp only [wavIdxOfScale, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨k, _, rfl⟩; rfl
  · intro hj
    refine ⟨e.val.2, Finset.mem_range.mpr (hj ▸ e.property), ?_⟩
    apply Subtype.ext; ext
    · exact hj.symm
    · rfl

theorem sum_wavIdxOfScale {α : Type*} [AddCommMonoid α] (j : ℕ) (f : WavIdx → α) :
    ∑ e ∈ wavIdxOfScale j, f e =
      ∑ k ∈ (Finset.range (scaleLen j)).attach, f ⟨(j, k.val), Finset.mem_range.mp k.property⟩ := by
  unfold wavIdxOfScale
  rw [Finset.sum_map]
  rfl

theorem wavCoeff_eq_zero_of_notMem {e : WavIdx} {n : ℕ} (hn : n ∉ wavSupp e.val.1) :
    wavCoeff e n = 0 := by
  rw [wavCoeff, bell_eq_zero_of_notMem hn, zero_mul]

theorem wavCoeff_eq_zero_of_notMem_mode {e : WavIdx} {m : ℕ} (he : e ∉ wavIdxOfMode m) :
    wavCoeff e m = 0 := by
  apply wavCoeff_eq_zero_of_notMem
  intro hm
  apply he
  simp only [wavIdxOfMode, Finset.mem_biUnion, Finset.mem_range, mem_wavIdxOfScale_iff]
  refine ⟨e.val.1, ?_, rfl⟩
  by_contra hge
  exact notMem_wavSupp_of_lt (not_lt.mp hge) (lt_scaleStart_succ_of_scaleOfNat m) hm

theorem differentiable_wavPoly (e : WavIdx) : Differentiable ℂ (wavPoly e) := by
  unfold wavPoly
  fun_prop

theorem continuous_wavPoly (e : WavIdx) : Continuous (wavPoly e) :=
  (differentiable_wavPoly e).continuous

end WaveletDefs

/-! ### Section 2: Exact Discrete and $L^2(\mathbb{T})$ Orthonormality -/

section Orthonormality

/-- Folding sum identity over a symmetric overlap interval `[a - ε, a + ε)`. -/
private lemma sum_Ico_reflect (a ε : ℕ) (hε : ε ≤ a) (f : ℕ → ℝ) :
    ∑ n ∈ Finset.Ico (a - ε) a, f n =
      ∑ m ∈ Finset.Ico a (a + ε), f (2 * a - 1 - m) := by
  refine Finset.sum_bij (fun n _ ↦ 2 * a - 1 - n) ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_Ico] at hn ⊢; omega
  · intro n₁ hn₁ n₂ hn₂ h
    simp only [Finset.mem_Ico] at hn₁ hn₂; omega
  · intro m hm
    simp only [Finset.mem_Ico] at hm
    refine ⟨2 * a - 1 - m, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro n hn
    simp only [Finset.mem_Ico] at hn
    congr 1; omega

private lemma sum_wavCoeff_same_scale (j k k' : ℕ) (hk : k < scaleLen j) (hk' : k' < scaleLen j) :
    ∑ n ∈ wavSupp j, bell j n * dctCos j k n * (bell j n * dctCos j k' n) =
      if k = k' then 1 else 0 := by
  have hsq : ∀ n, bell j n * dctCos j k n * (bell j n * dctCos j k' n) =
      bell j n ^ 2 * (dctCos j k n * dctCos j k' n) := fun n ↦ by ring
  simp_rw [hsq]
  set a1 := scaleStart (j + 1)
  set ε1 := scaleOverlap (j + 1)
  have ha1_eq := scaleStart_succ_eq_four_mul_overlap j
  have hε1_le : ε1 ≤ a1 := scaleOverlap_succ_le_scaleStart j
  have hsplit_right :
      ∑ n ∈ Finset.Ico a1 (a1 + ε1), bell j n ^ 2 * (dctCos j k n * dctCos j k' n) =
        ∑ m ∈ Finset.Ico (a1 - ε1) a1,
          bell (j + 1) m ^ 2 * (dctCos j k m * dctCos j k' m) := by
    symm
    rw [sum_Ico_reflect a1 ε1 hε1_le]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    simp only [Finset.mem_Ico] at hm
    have href_b := bell_succ_reflect_eq j m (by omega) hm.2
    have href_int : ((2 * a1 - 1 - m : ℕ) : ℤ) = 2 * (a1 : ℤ) - 1 - (m : ℤ) := by omega
    rw [href_b, href_int, dctCos_reflect_right j k m, dctCos_reflect_right j k' m]
    ring
  cases j with
  | zero =>
    have ha1_val : a1 = 4 := by simp [a1, scaleStart_def]
    have hε1_val : ε1 = 1 := by simp [ε1, scaleOverlap_def]
    have hsupp : wavSupp 0 =
        Finset.Ico 0 (a1 - ε1) ∪ Finset.Ico (a1 - ε1) a1 ∪ Finset.Ico a1 (a1 + ε1) := by
      ext n; simp only [wavSupp_def, ↓reduceIte, Finset.mem_union, Finset.mem_Ico]; omega
    have hd1 : Disjoint (Finset.Ico 0 (a1 - ε1)) (Finset.Ico (a1 - ε1) a1) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (Finset.Ico 0 (a1 - ε1) ∪ Finset.Ico (a1 - ε1) a1)
        (Finset.Ico a1 (a1 + ε1)) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
    rw [hsupp, Finset.sum_union hd2, Finset.sum_union hd1, hsplit_right,
      add_assoc, ← Finset.sum_add_distrib]
    have hint : ∑ n ∈ Finset.Ico 0 (a1 - ε1),
        bell 0 n ^ 2 * (dctCos 0 k n * dctCos 0 k' n) =
        ∑ n ∈ Finset.Ico 0 (a1 - ε1), dctCos 0 k n * dctCos 0 k' n := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      simp only [Finset.mem_Ico] at hn
      have hb1 : bell 0 n = 1 := by
        apply bellReal_eq_one_of_interior 0 (Or.inl rfl)
        have hcast : ((n + 1 : ℕ) : ℝ) ≤ ((a1 - ε1 : ℕ) : ℝ) := Nat.cast_le.mpr hn.2
        rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hε1_le] at hcast
        linarith
      rw [hb1, one_pow, one_mul]
    have hmid : ∑ m ∈ Finset.Ico (a1 - ε1) a1,
        (bell 0 m ^ 2 * (dctCos 0 k m * dctCos 0 k' m) +
         bell 1 m ^ 2 * (dctCos 0 k m * dctCos 0 k' m)) =
        ∑ m ∈ Finset.Ico (a1 - ε1) a1, dctCos 0 k m * dctCos 0 k' m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      have hpu : bell 0 m ^ 2 + bell 1 m ^ 2 = 1 := by
        apply bellReal_sq_add_succ 0
        · have hcast : ((a1 - ε1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
          rw [Nat.cast_sub hε1_le] at hcast; linarith
        · have hcast : ((m + 1 : ℕ) : ℝ) ≤ (a1 : ℝ) := Nat.cast_le.mpr hm.2
          push_cast at hcast; linarith [show (0 : ℝ) ≤ (ε1 : ℝ) by positivity]
      calc
        _ = (bell 0 m ^ 2 + bell 1 m ^ 2) * (dctCos 0 k m * dctCos 0 k' m) := by ring
        _ = _ := by rw [hpu, one_mul]
    rw [hint, hmid, ← Finset.sum_union hd1]
    have hunion : Finset.Ico 0 (a1 - ε1) ∪ Finset.Ico (a1 - ε1) a1 =
        Finset.Ico (scaleStart 0) (scaleStart 1) := by
      have ha1_1 : a1 = scaleStart 1 := rfl
      ext n; simp only [Finset.mem_union, Finset.mem_Ico, scaleStart_zero]; omega
    rw [hunion]
    exact sum_dctCos_mul_Ico_col 0 hk hk'
  | succ j0 =>
    set a0 := scaleStart (j0 + 1)
    set ε0 := scaleOverlap (j0 + 1)
    have ha0_eq := scaleStart_succ_eq_four_mul_overlap j0
    have hε0_le : ε0 ≤ a0 := scaleOverlap_succ_le_scaleStart j0
    have ha1_2 : a1 = 2 * a0 := scaleStart_succ_succ j0
    have hε1_2 : ε1 = 2 * ε0 := scaleOverlap_succ_succ j0
    have hsplit_left :
        ∑ n ∈ Finset.Ico (a0 - ε0) a0,
          bell (j0 + 1) n ^ 2 * (dctCos (j0 + 1) k n * dctCos (j0 + 1) k' n) =
        ∑ m ∈ Finset.Ico a0 (a0 + ε0),
          bell j0 m ^ 2 * (dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m) := by
      rw [sum_Ico_reflect a0 ε0 hε0_le]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      have href_b := bell_succ_reflect_eq j0 m (by omega) hm.2
      have href_int : ((2 * a0 - 1 - m : ℕ) : ℤ) = 2 * (a0 : ℤ) - 1 - (m : ℤ) := by omega
      rw [href_b, href_int, dctCos_reflect_left (j0 + 1) k m, dctCos_reflect_left (j0 + 1) k' m]
    have hsupp : wavSupp (j0 + 1) =
        Finset.Ico (a0 - ε0) a0 ∪ Finset.Ico a0 (a0 + ε0) ∪
        Finset.Ico (a0 + ε0) (a1 - ε1) ∪ Finset.Ico (a1 - ε1) a1 ∪
        Finset.Ico a1 (a1 + ε1) := by
      ext n
      simp only [wavSupp_def, Nat.succ_ne_zero, ↓reduceIte, Finset.mem_union, Finset.mem_Ico]
      change (a0 - ε0 ≤ n ∧ n < a1 + ε1) ↔ _
      omega
    have hd1 : Disjoint (Finset.Ico (a0 - ε0) a0) (Finset.Ico a0 (a0 + ε0)) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
    have hd2 : Disjoint (Finset.Ico (a0 - ε0) a0 ∪ Finset.Ico a0 (a0 + ε0))
        (Finset.Ico (a0 + ε0) (a1 - ε1)) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
    have hd3 : Disjoint (Finset.Ico (a0 - ε0) a0 ∪ Finset.Ico a0 (a0 + ε0) ∪
        Finset.Ico (a0 + ε0) (a1 - ε1)) (Finset.Ico (a1 - ε1) a1) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
    have hd4 : Disjoint (Finset.Ico (a0 - ε0) a0 ∪ Finset.Ico a0 (a0 + ε0) ∪
        Finset.Ico (a0 + ε0) (a1 - ε1) ∪ Finset.Ico (a1 - ε1) a1)
        (Finset.Ico a1 (a1 + ε1)) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
    rw [hsupp, Finset.sum_union hd4, Finset.sum_union hd3, Finset.sum_union hd2,
      Finset.sum_union hd1, hsplit_left, hsplit_right]
    have hleft_sum :
        ∑ m ∈ Finset.Ico a0 (a0 + ε0),
          bell j0 m ^ 2 * (dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m) +
        ∑ m ∈ Finset.Ico a0 (a0 + ε0),
          bell (j0 + 1) m ^ 2 * (dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m) =
        ∑ m ∈ Finset.Ico a0 (a0 + ε0),
          dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      have hpu : bell j0 m ^ 2 + bell (j0 + 1) m ^ 2 = 1 := by
        apply bellReal_sq_add_succ j0
        · have : (a0 : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
          linarith [show (0 : ℝ) ≤ (ε0 : ℝ) by positivity]
        · have : ((m + 1 : ℕ) : ℝ) ≤ ((a0 + ε0 : ℕ) : ℝ) := Nat.cast_le.mpr hm.2
          push_cast at this; linarith
      calc
        _ = (bell j0 m ^ 2 + bell (j0 + 1) m ^ 2) *
              (dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m) := by ring
        _ = _ := by rw [hpu, one_mul]
    have hmid_sum :
        ∑ m ∈ Finset.Ico (a0 + ε0) (a1 - ε1),
          bell (j0 + 1) m ^ 2 * (dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m) =
        ∑ m ∈ Finset.Ico (a0 + ε0) (a1 - ε1),
          dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m := by
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      have hb1 : bell (j0 + 1) m = 1 := by
        apply bellReal_eq_one_of_interior (j0 + 1)
        · right
          have : ((a0 + ε0 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
          push_cast at this; linarith
        · have : ((m + 1 : ℕ) : ℝ) ≤ ((a1 - ε1 : ℕ) : ℝ) := Nat.cast_le.mpr hm.2
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hε1_le] at this; linarith
      rw [hb1, one_pow, one_mul]
    have hright_sum :
        ∑ m ∈ Finset.Ico (a1 - ε1) a1,
          bell (j0 + 1) m ^ 2 * (dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m) +
        ∑ m ∈ Finset.Ico (a1 - ε1) a1,
          bell (j0 + 2) m ^ 2 * (dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m) =
        ∑ m ∈ Finset.Ico (a1 - ε1) a1,
          dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      simp only [Finset.mem_Ico] at hm
      have hpu : bell (j0 + 1) m ^ 2 + bell (j0 + 2) m ^ 2 = 1 := by
        apply bellReal_sq_add_succ (j0 + 1)
        · have : ((a1 - ε1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm.1
          rw [Nat.cast_sub hε1_le] at this; linarith
        · have : ((m + 1 : ℕ) : ℝ) ≤ (a1 : ℝ) := Nat.cast_le.mpr hm.2
          push_cast at this; linarith [show (0 : ℝ) ≤ (ε1 : ℝ) by positivity]
      calc
        _ = (bell (j0 + 1) m ^ 2 + bell (j0 + 2) m ^ 2) *
              (dctCos (j0 + 1) k m * dctCos (j0 + 1) k' m) := by ring
        _ = _ := by rw [hpu, one_mul]
    have hrearr : ∀ x1 x2 x3 x4 x5 : ℝ,
        x1 + x2 + x3 + x4 + x5 = (x1 + x2) + x3 + (x4 + x5) := fun _ _ _ _ _ ↦ by ring
    rw [hrearr, hleft_sum, hmid_sum, hright_sum]
    have hdA : Disjoint (Finset.Ico a0 (a0 + ε0)) (Finset.Ico (a0 + ε0) (a1 - ε1)) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
    have hdB : Disjoint (Finset.Ico a0 (a0 + ε0) ∪ Finset.Ico (a0 + ε0) (a1 - ε1))
        (Finset.Ico (a1 - ε1) a1) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by
        simp only [Finset.mem_union, Finset.mem_Ico] at h1 h2; omega
    rw [← Finset.sum_union hdA, ← Finset.sum_union hdB]
    have hunion : Finset.Ico a0 (a0 + ε0) ∪ Finset.Ico (a0 + ε0) (a1 - ε1) ∪
        Finset.Ico (a1 - ε1) a1 = Finset.Ico (scaleStart (j0 + 1)) (scaleStart (j0 + 2)) := by
      have ha1_eq' : a1 = scaleStart (j0 + 2) := rfl
      ext n; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    rw [hunion]
    exact sum_dctCos_mul_Ico_col (j0 + 1) hk hk'

private lemma sum_wavCoeff_adj_scale (r k k' : ℕ) :
    ∑ n ∈ wavSupp r ∪ wavSupp (r + 1),
      bell r n * dctCos r k n * (bell (r + 1) n * dctCos (r + 1) k' n) = 0 := by
  set a1 := scaleStart (r + 1)
  set ε1 := scaleOverlap (r + 1)
  have ha1_eq := scaleStart_succ_eq_four_mul_overlap r
  have hε1_le : ε1 ≤ a1 := scaleOverlap_succ_le_scaleStart r
  have ha2_eq : scaleStart (r + 1 + 1) = 2 * a1 := scaleStart_succ_succ r
  have hε2_eq : scaleOverlap (r + 1 + 1) = 2 * ε1 := scaleOverlap_succ_succ r
  have hsub : Finset.Ico (a1 - ε1) (a1 + ε1) ⊆ wavSupp r ∪ wavSupp (r + 1) := by
    intro n hn
    simp only [Finset.mem_union, wavSupp_def, Finset.mem_Ico] at hn ⊢
    right; simp only [Nat.succ_ne_zero, ↓reduceIte]
    omega
  rw [← Finset.sum_subset hsub]
  · have hpart : Finset.Ico (a1 - ε1) (a1 + ε1) =
        Finset.Ico (a1 - ε1) a1 ∪ Finset.Ico a1 (a1 + ε1) := by
      ext n; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hd : Disjoint (Finset.Ico (a1 - ε1) a1) (Finset.Ico a1 (a1 + ε1)) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦ by simp only [Finset.mem_Ico] at h1 h2; omega
    rw [hpart, Finset.sum_union hd, sum_Ico_reflect a1 ε1 hε1_le, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    simp only [Finset.mem_Ico] at hm
    have hb1 := bell_reflect_eq_succ r m (by omega) hm.2
    have hb2 := bell_succ_reflect_eq r m (by omega) hm.2
    have href_int : ((2 * a1 - 1 - m : ℕ) : ℤ) = 2 * (a1 : ℤ) - 1 - (m : ℤ) := by omega
    rw [hb1, hb2, href_int, dctCos_reflect_right r k m, dctCos_reflect_left (r + 1) k' m]
    ring
  · intro n _ hn
    simp only [Finset.mem_Ico, not_and_or, not_le, not_lt] at hn
    rcases hn with hlt | hge
    · have hnot : n ∉ wavSupp (r + 1) := by
        simp only [wavSupp_def, Nat.succ_ne_zero, ↓reduceIte, Finset.mem_Ico, not_and_or, not_le]
        left; exact hlt
      rw [bell_eq_zero_of_notMem hnot, zero_mul, mul_zero]
    · have hnot : n ∉ wavSupp r := by
        simp only [wavSupp_def, Finset.mem_Ico, not_and_or, not_lt]
        right; exact hge
      rw [bell_eq_zero_of_notMem hnot, zero_mul, zero_mul]

/-- Exact discrete orthonormality of wavelet coefficients on `ℕ`. -/
theorem sum_wavCoeff_mul_wavCoeff (e e' : WavIdx) :
    ∑ n ∈ wavSupp e.val.1 ∪ wavSupp e'.val.1, wavCoeff e n * wavCoeff e' n =
      if e = e' then 1 else 0 := by
  rcases e with ⟨⟨j, k⟩, hk⟩
  rcases e' with ⟨⟨j', k'⟩, hk'⟩
  rcases lt_trichotomy j j' with hlt | rfl | hgt
  · have hne : (⟨(j, k), hk⟩ : WavIdx) ≠ ⟨(j', k'), hk'⟩ := fun h ↦
      hlt.ne (congrArg (fun x : WavIdx ↦ x.val.1) h)
    simp only [hne, ↓reduceIte]
    by_cases h1 : j' = j + 1
    · subst h1
      simpa [wavCoeff] using sum_wavCoeff_adj_scale j k k'
    · refine Finset.sum_eq_zero fun n _ ↦ ?_
      have h0 := bell_mul_eq_zero_of_two_le (j := j) (j' := j') (by omega) n
      calc
        wavCoeff ⟨(j, k), hk⟩ n * wavCoeff ⟨(j', k'), hk'⟩ n =
            (bell j n * bell j' n) * (dctCos j k n * dctCos j' k' n) := by
          simp [wavCoeff]; ring
        _ = 0 := by rw [h0, zero_mul]
  · simp only [Finset.union_self]
    have hsum := sum_wavCoeff_same_scale j k k' hk hk'
    have hcongr : ∑ n ∈ wavSupp j,
        wavCoeff ⟨(j, k), hk⟩ n * wavCoeff ⟨(j, k'), hk'⟩ n =
        ∑ n ∈ wavSupp j, bell j n * dctCos j k n * (bell j n * dctCos j k' n) := rfl
    rw [hcongr, hsum]
    by_cases hkk : k = k'
    · subst hkk; simp
    · have hne : (⟨(j, k), hk⟩ : WavIdx) ≠ ⟨(j, k'), hk'⟩ := fun h ↦
        hkk (congrArg (fun x : WavIdx ↦ x.val.2) h)
      simp [hkk, hne]
  · have hne : (⟨(j, k), hk⟩ : WavIdx) ≠ ⟨(j', k'), hk'⟩ := fun h ↦
      hgt.ne' (congrArg (fun x : WavIdx ↦ x.val.1) h)
    simp only [hne, ↓reduceIte]
    by_cases h1 : j = j' + 1
    · subst h1
      rw [Finset.union_comm]
      have hcomm : ∑ n ∈ wavSupp j' ∪ wavSupp (j' + 1),
          wavCoeff ⟨(j' + 1, k), hk⟩ n * wavCoeff ⟨(j', k'), hk'⟩ n =
          ∑ n ∈ wavSupp j' ∪ wavSupp (j' + 1),
            bell j' n * dctCos j' k' n * (bell (j' + 1) n * dctCos (j' + 1) k n) :=
        Finset.sum_congr rfl fun n _ ↦ by simp [wavCoeff]; ring
      rw [hcomm]
      exact sum_wavCoeff_adj_scale j' k' k
    · refine Finset.sum_eq_zero fun n _ ↦ ?_
      have h0 := bell_mul_eq_zero_of_two_le (j := j') (j' := j) (by omega) n
      calc
        wavCoeff ⟨(j, k), hk⟩ n * wavCoeff ⟨(j', k'), hk'⟩ n =
            (bell j' n * bell j n) * (dctCos j k n * dctCos j' k' n) := by
          simp [wavCoeff]; ring
        _ = 0 := by rw [h0, zero_mul]

/-- Orthonormality of unit-circle characters `circleChar θ ^ n` with respect to
`unitCircleMeasure`. -/
theorem integral_circleChar_pow_mul_conj (m n : ℕ) :
    ∫ θ : AddCircle (1 : ℝ), circleChar θ ^ m * starRingEnd ℂ (circleChar θ ^ n)
      ∂unitCircleMeasure = if m = n then 1 else 0 := by
  have horth := (orthonormal_iff_ite.mp (@AddCircle.orthonormal_fourier 1 ⟨zero_lt_one⟩)) (n : ℤ)
      (m : ℤ)
  rw [ContinuousMap.inner_toLp (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩)
    (AddCircle.fourier (T := 1) (n : ℤ)) (AddCircle.fourier (T := 1) (m : ℤ))] at horth
  have hcongr : (∫ θ : AddCircle (1 : ℝ), circleChar θ ^ m * starRingEnd ℂ (circleChar θ ^ n)
      ∂unitCircleMeasure) =
      ∫ θ : AddCircle (1 : ℝ),
        AddCircle.fourier (T := 1) (m : ℤ) θ *
          starRingEnd ℂ (AddCircle.fourier (T := 1) (n : ℤ) θ)
          ∂(@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) := by
    rw [unitCircleMeasure_def]
    refine integral_congr_ae (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [circleChar_pow, circleChar_pow]
  rw [hcongr, horth]
  by_cases h : m = n
  · subst h; simp
  · simp [h, Ne.symm h]

/-- Exact $L^2(\mathbb{T})$ orthonormality of the analytic wavelet polynomials `wavPoly e`. -/
theorem integral_wavPoly_mul_conj (e e' : WavIdx) :
    ∫ θ : AddCircle (1 : ℝ), wavPoly e (circleChar θ) * starRingEnd ℂ (wavPoly e' (circleChar θ))
      ∂unitCircleMeasure = if e = e' then 1 else 0 := by
  have hexpand : ∀ θ : AddCircle (1 : ℝ),
      wavPoly e (circleChar θ) * starRingEnd ℂ (wavPoly e' (circleChar θ)) =
        ∑ m ∈ wavSupp e.val.1, ∑ n ∈ wavSupp e'.val.1,
          ((wavCoeff e m * wavCoeff e' n : ℝ) : ℂ) *
            (circleChar θ ^ m * starRingEnd ℂ (circleChar θ ^ n)) := fun θ ↦ by
    unfold wavPoly
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    simp [map_mul, Complex.conj_ofReal]
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ fun m _ ↦
    Continuous.integrable_of_hasCompactSupport
      (by have := continuous_circleChar; fun_prop) (HasCompactSupport.of_compactSpace _)]
  have hinner : ∀ m ∈ wavSupp e.val.1,
      (∫ θ : AddCircle (1 : ℝ), ∑ n ∈ wavSupp e'.val.1,
        ((wavCoeff e m * wavCoeff e' n : ℝ) : ℂ) *
          (circleChar θ ^ m * starRingEnd ℂ (circleChar θ ^ n)) ∂unitCircleMeasure) =
      if m ∈ wavSupp e'.val.1 then ((wavCoeff e m * wavCoeff e' m : ℝ) : ℂ) else 0 := by
    intro m _
    rw [integral_finsetSum _ fun n _ ↦
      Continuous.integrable_of_hasCompactSupport
        (by have := continuous_circleChar; fun_prop) (HasCompactSupport.of_compactSpace _)]
    have hterm : ∀ n ∈ wavSupp e'.val.1,
        (∫ θ : AddCircle (1 : ℝ), ((wavCoeff e m * wavCoeff e' n : ℝ) : ℂ) *
          (circleChar θ ^ m * starRingEnd ℂ (circleChar θ ^ n)) ∂unitCircleMeasure) =
        if m = n then ((wavCoeff e m * wavCoeff e' m : ℝ) : ℂ) else 0 := by
      intro n _
      rw [integral_const_mul, integral_circleChar_pow_mul_conj]
      split_ifs with h
      · subst h; simp
      · simp
    rw [Finset.sum_congr rfl hterm]
    by_cases hm' : m ∈ wavSupp e'.val.1
    · simp only [hm', ↓reduceIte]
      rw [Finset.sum_eq_single m (fun n _ hne ↦ by simp [Ne.symm hne])
        (fun hnot ↦ absurd hm' hnot)]
      simp
    · simp only [hm', ↓reduceIte]
      refine Finset.sum_eq_zero fun n hn ↦ ?_
      have hne : m ≠ n := fun h ↦ hm' (h ▸ hn)
      simp [hne]
  rw [Finset.sum_congr rfl hinner]
  have hsub : wavSupp e.val.1 ⊆ wavSupp e.val.1 ∪ wavSupp e'.val.1 := Finset.subset_union_left
  have heq : ∑ m ∈ wavSupp e.val.1,
      (if m ∈ wavSupp e'.val.1 then ((wavCoeff e m * wavCoeff e' m : ℝ) : ℂ) else 0) =
      ∑ m ∈ wavSupp e.val.1 ∪ wavSupp e'.val.1, ((wavCoeff e m * wavCoeff e' m : ℝ) : ℂ) := by
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      split_ifs with hm'
      · rfl
      · rw [wavCoeff_eq_zero_of_notMem hm', mul_zero, Complex.ofReal_zero]
    · intro m _ hm
      rw [wavCoeff_eq_zero_of_notMem hm, zero_mul, Complex.ofReal_zero]
  rw [heq, ← Complex.ofReal_sum, sum_wavCoeff_mul_wavCoeff]
  split_ifs <;> simp

end Orthonormality

/-! ### Section 3: Exact Finite Parseval Reconstruction -/

section ParsevalReconstruction

private lemma sum_dctCos_row_fold (j m n : ℕ) (hm : m ∈ wavSupp j) (hn : n ∈ wavSupp j) :
    ∑ k ∈ Finset.range (scaleLen j), dctCos j k m * dctCos j k n =
      (if m = n then 1 else 0) +
      (if j ≠ 0 ∧ m + n + 1 = 2 * scaleStart j then 1 else 0) -
      (if m + n + 1 = 2 * scaleStart (j + 1) then 1 else 0) := by
  have hfold : ∀ x ∈ wavSupp j,
      ∃ (y : ℕ) (s : ℝ), y < scaleLen j ∧ (s = 1 ∨ s = -1) ∧
        (∀ k, dctCos j k x = s * dctCos j k ((scaleStart j : ℤ) + y)) ∧
        ((x = scaleStart j + y ∧ s = 1) ∨
         (j ≠ 0 ∧ x + (scaleStart j + y) + 1 = 2 * scaleStart j ∧ s = 1) ∨
         (x + (scaleStart j + y) + 1 = 2 * scaleStart (j + 1) ∧ s = -1)) := by
    intro x hx
    simp only [wavSupp_def, Finset.mem_Ico] at hx
    have hadd := scaleStart_add_scaleLen j
    by_cases hlt : x < scaleStart j
    · have hj0 : j ≠ 0 := by intro h; subst h; simp [scaleStart_def] at hlt
      rcases (⟨j - 1, by omega⟩ : ∃ r, j = r + 1) with ⟨r, hr⟩
      have ha : scaleStart j = 4 * scaleOverlap j := hr ▸ scaleStart_succ_eq_four_mul_overlap r
      have hL : scaleLen j = 4 * scaleOverlap j := hr ▸ scaleLen_succ_eq_four_mul_overlap r
      simp only [hj0, ↓reduceIte] at hx
      refine ⟨scaleStart j - 1 - x, 1, by omega, Or.inl rfl, fun k ↦ ?_,
        Or.inr (Or.inl ⟨hj0, by omega, rfl⟩)⟩
      rw [one_mul, ← dctCos_reflect_left j k x]
      congr 1; omega
    · by_cases hmid : x < scaleStart (j + 1)
      · refine ⟨x - scaleStart j, 1, by omega, Or.inl rfl, fun k ↦ ?_,
          Or.inl ⟨by omega, rfl⟩⟩
        rw [one_mul]; congr 1; omega
      · have ha1 := scaleStart_succ_eq_four_mul_overlap j
        have hlt_len : scaleOverlap (j + 1) ≤ scaleLen j := by
          cases j with
          | zero => simp [scaleOverlap_def, scaleLen_def, scaleStart_def]
          | succ r =>
            have h1 := scaleLen_succ_eq_four_mul_overlap r
            have h2 : scaleOverlap (r + 1 + 1) = 2 * scaleOverlap (r + 1) :=
              scaleOverlap_succ_succ r
            omega
        refine ⟨2 * scaleStart (j + 1) - 1 - x - scaleStart j, -1, by omega, Or.inr rfl,
          fun k ↦ ?_, Or.inr (Or.inr ⟨by omega, rfl⟩)⟩
        rw [neg_one_mul, ← neg_eq_iff_eq_neg, ← dctCos_reflect_right j k x]
        congr 1; omega
  obtain ⟨ym, sm, hym, _, hsm_eq, hsm_case⟩ := hfold m hm
  obtain ⟨yn, sn, hyn, _, hsn_eq, hsn_case⟩ := hfold n hn
  have hsum : ∑ k ∈ Finset.range (scaleLen j), dctCos j k m * dctCos j k n =
      sm * sn * (if ym = yn then 1 else 0) := by
    have hterm : ∀ k, dctCos j k m * dctCos j k n =
        sm * sn * (dctCos j k ((scaleStart j : ℤ) + ym) *
          dctCos j k ((scaleStart j : ℤ) + yn)) := fun k ↦ by
      rw [hsm_eq k, hsn_eq k]; ring
    simp_rw [hterm, ← Finset.mul_sum]
    rw [sum_dctCos_mul_row j hym hyn]
  rw [hsum]
  have hadd := scaleStart_add_scaleLen j
  have hLpos := scaleLen_pos j
  have hL_ov : j ≠ 0 → scaleOverlap j + scaleOverlap (j + 1) ≤ scaleLen j := fun hj0 ↦ by
    rcases (⟨j - 1, by omega⟩ : ∃ r, j = r + 1) with ⟨r, rfl⟩
    have h1 := scaleLen_succ_eq_four_mul_overlap r
    have h2 : scaleOverlap (r + 1 + 1) = 2 * scaleOverlap (r + 1) := scaleOverlap_succ_succ r
    omega
  simp only [wavSupp_def, Finset.mem_Ico] at hm hn
  rcases hsm_case with ⟨hm_eq, rfl⟩ | ⟨hj0, hm_eq, rfl⟩ | ⟨hm_eq, rfl⟩ <;>
  rcases hsn_case with ⟨hn_eq, rfl⟩ | ⟨_, hn_eq, rfl⟩ | ⟨hn_eq, rfl⟩
  all_goals
    by_cases hy : ym = yn
    · subst hy
      by_cases hjz : j = 0
      · subst hjz; simp only [↓reduceIte] at hm hn; split_ifs <;> first | omega | norm_num
      · have hov := hL_ov hjz
        simp only [hjz, ↓reduceIte] at hm hn
        split_ifs <;> first | omega | norm_num
    · have hne1 : m ≠ n := by omega
      have hne2 : ¬ (j ≠ 0 ∧ m + n + 1 = 2 * scaleStart j) := by omega
      have hne3 : m + n + 1 ≠ 2 * scaleStart (j + 1) := by omega
      simp [hy, hne1, hne2, hne3]

private lemma sum_bell_sq_eq_one (m : ℕ) :
    ∑ j ∈ Finset.range (scaleOfNat m + 2), bell j m ^ 2 = 1 := by
  set j0 := scaleOfNat m
  set N := j0 + 2
  have hm_lo : scaleStart j0 ≤ m := scaleStart_le_of_scaleOfNat m
  have hm_hi : m < scaleStart (j0 + 1) := lt_scaleStart_succ_of_scaleOfNat m
  by_cases hleft : j0 ≠ 0 ∧ m < scaleStart j0 + scaleOverlap j0
  · rcases (⟨j0 - 1, by omega⟩ : ∃ r, j0 = r + 1) with ⟨r, hr⟩
    have honly : ∀ j ∈ Finset.range N, j ≠ r → j ≠ r + 1 → bell j m ^ 2 = 0 := by
      intro j _ h1 h2
      have hb0 : bell j m = 0 := by
        apply bell_eq_zero_of_notMem
        rcases lt_or_gt_of_ne h1 with hlt | hgt
        · exact notMem_wavSupp_of_ge (by omega) (hr ▸ hm_lo)
        · by_cases hjeq : j = r + 2
          · rw [hjeq]
            simp only [wavSupp_def, Nat.succ_ne_zero, ↓reduceIte, Finset.mem_Ico,
              not_and_or, not_le]
            left
            have ha1 := scaleStart_succ_eq_four_mul_overlap r
            have ha2 := scaleStart_succ_succ r
            have hε2 := scaleOverlap_succ_succ r
            have hm_lt : m < scaleStart (r + 1) + scaleOverlap (r + 1) := hr ▸ hleft.2
            omega
          · exact notMem_wavSupp_of_lt (by omega) (hr ▸ hm_hi)
      rw [hb0, sq, zero_mul]
    have hsub : ({r, r + 1} : Finset ℕ) ⊆ Finset.range N := by
      intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
      omega
    rw [← Finset.sum_subset hsub (fun j hj hnot ↦
      honly j hj (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))),
      Finset.sum_pair (by omega)]
    apply bellReal_sq_add_succ r
    · have : (scaleStart (r + 1) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (hr ▸ hm_lo)
      linarith [show (0 : ℝ) ≤ (scaleOverlap (r + 1) : ℝ) by positivity]
    · have : ((m + 1 : ℕ) : ℝ) ≤ ((scaleStart (r + 1) + scaleOverlap (r + 1) : ℕ) : ℝ) :=
        Nat.cast_le.mpr (hr ▸ hleft.2)
      push_cast at this; linarith
  · by_cases hright : scaleStart (j0 + 1) - scaleOverlap (j0 + 1) ≤ m
    · have honly : ∀ j ∈ Finset.range N, j ≠ j0 → j ≠ j0 + 1 → bell j m ^ 2 = 0 := by
        intro j _ h1 h2
        have hb0 : bell j m = 0 := by
          apply bell_eq_zero_of_notMem
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · by_cases hjeq : j + 1 = j0
            · simp only [wavSupp_def, Finset.mem_Ico, not_and_or, not_lt]
              right; rw [hjeq]; omega
            · exact notMem_wavSupp_of_ge (by omega) hm_lo
          · exact notMem_wavSupp_of_lt (by omega) hm_hi
        rw [hb0, sq, zero_mul]
      have hsub : ({j0, j0 + 1} : Finset ℕ) ⊆ Finset.range N := by
        intro j hj; simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_range] at hj ⊢
        omega
      rw [← Finset.sum_subset hsub (fun j hj hnot ↦
        honly j hj (fun h ↦ hnot (by simp [h])) (fun h ↦ hnot (by simp [h]))),
        Finset.sum_pair (by omega)]
      apply bellReal_sq_add_succ j0
      · have hle := scaleOverlap_succ_le_scaleStart j0
        have : ((scaleStart (j0 + 1) - scaleOverlap (j0 + 1) : ℕ) : ℝ) ≤ (m : ℝ) :=
          Nat.cast_le.mpr hright
        rw [Nat.cast_sub hle] at this; linarith
      · have : ((m + 1 : ℕ) : ℝ) ≤ (scaleStart (j0 + 1) : ℝ) := Nat.cast_le.mpr hm_hi
        push_cast at this; linarith [show (0 : ℝ) ≤ (scaleOverlap (j0 + 1) : ℝ) by positivity]
    · have honly : ∀ j ∈ Finset.range N, j ≠ j0 → bell j m ^ 2 = 0 := by
        intro j _ h1
        have hb0 : bell j m = 0 := by
          apply bell_eq_zero_of_notMem
          rcases lt_or_gt_of_ne h1 with hlt | hgt
          · by_cases hjeq : j + 1 = j0
            · simp only [wavSupp_def, Finset.mem_Ico, not_and_or, not_lt]
              right; rw [hjeq]; omega
            · exact notMem_wavSupp_of_ge (by omega) hm_lo
          · by_cases hjeq : j = j0 + 1
            · rw [hjeq]
              simp only [wavSupp_def, Nat.succ_ne_zero, ↓reduceIte, Finset.mem_Ico,
                not_and_or, not_le]
              left; omega
            · exact notMem_wavSupp_of_lt (by omega) hm_hi
        rw [hb0, sq, zero_mul]
      rw [Finset.sum_eq_single j0 (fun j hj hne ↦ honly j hj hne)
        (fun hnot ↦ absurd (Finset.mem_range.mpr (by omega)) hnot)]
      have hb1 : bell j0 m = 1 := by
        apply bellReal_eq_one_of_interior j0
        · by_cases hj00 : j0 = 0
          · exact Or.inl hj00
          · right
            have hge : scaleStart j0 + scaleOverlap j0 ≤ m := by omega
            have : ((scaleStart j0 + scaleOverlap j0 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hge
            push_cast at this; linarith
        · have hle := scaleOverlap_succ_le_scaleStart j0
          have hlt' : m + 1 ≤ scaleStart (j0 + 1) - scaleOverlap (j0 + 1) := by omega
          have : ((m + 1 : ℕ) : ℝ) ≤ ((scaleStart (j0 + 1) - scaleOverlap (j0 + 1) : ℕ) : ℝ) :=
            Nat.cast_le.mpr hlt'
          rw [Nat.cast_add, Nat.cast_one, Nat.cast_sub hle] at this; linarith
      rw [hb1, one_pow]

/-- Exact finite Parseval completeness of wavelet coefficients on `ℕ`. -/
theorem sum_wavCoeff_mode_mul (m n : ℕ) :
    ∑ e ∈ wavIdxOfMode m, wavCoeff e m * wavCoeff e n = if m = n then 1 else 0 := by
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (scaleOfNat m + 2))) wavIdxOfScale := by
    intro j1 _ j2 _ hne
    refine Finset.disjoint_left.mpr fun e h1 h2 ↦ hne ?_
    rw [← (mem_wavIdxOfScale_iff j1 e).mp h1, (mem_wavIdxOfScale_iff j2 e).mp h2]
  rw [wavIdxOfMode, Finset.sum_biUnion hdisj]
  have hscale : ∀ j : ℕ,
      ∑ e ∈ wavIdxOfScale j, wavCoeff e m * wavCoeff e n =
        bell j m * bell j n *
          ∑ k ∈ Finset.range (scaleLen j), dctCos j k m * dctCos j k n := fun j ↦ by
    rw [sum_wavIdxOfScale]
    have h1 : ∑ k ∈ (Finset.range (scaleLen j)).attach,
        wavCoeff ⟨(j, k.val), Finset.mem_range.mp k.property⟩ m *
          wavCoeff ⟨(j, k.val), Finset.mem_range.mp k.property⟩ n =
        ∑ k ∈ (Finset.range (scaleLen j)).attach,
          bell j m * bell j n * (dctCos j k.val m * dctCos j k.val n) :=
      Finset.sum_congr rfl fun k _ ↦ by simp [wavCoeff]; ring
    rw [h1, ← Finset.mul_sum, Finset.sum_attach (Finset.range (scaleLen j))
      (fun k ↦ dctCos j k m * dctCos j k n)]
  simp_rw [hscale]
  have hterm_eval : ∀ j : ℕ,
      bell j m * bell j n *
        ∑ k ∈ Finset.range (scaleLen j), dctCos j k m * dctCos j k n =
      bell j m * bell j n *
        ((if m = n then (1 : ℝ) else 0) +
         (if j ≠ 0 ∧ m + n + 1 = 2 * scaleStart j then 1 else 0) -
         (if m + n + 1 = 2 * scaleStart (j + 1) then 1 else 0)) := fun j ↦ by
    by_cases hm : m ∈ wavSupp j
    · by_cases hn : n ∈ wavSupp j
      · rw [sum_dctCos_row_fold j m n hm hn]
      · rw [bell_eq_zero_of_notMem hn, mul_zero, zero_mul, zero_mul]
    · rw [bell_eq_zero_of_notMem hm, zero_mul, zero_mul, zero_mul]
  simp_rw [hterm_eval]
  set N := scaleOfNat m + 2
  have hcancel : ∀ r : ℕ,
      (∑ j ∈ Finset.range r,
        bell j m * bell j n *
          ((if j ≠ 0 ∧ m + n + 1 = 2 * scaleStart j then (1 : ℝ) else 0) -
           (if m + n + 1 = 2 * scaleStart (j + 1) then 1 else 0))) =
      -(bell r m * bell r n * (if r ≠ 0 ∧ m + n + 1 = 2 * scaleStart r then (1 : ℝ) else 0)) := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      by_cases hmatch : m + n + 1 = 2 * scaleStart (r + 1)
      · have hnot_r : ¬ (r ≠ 0 ∧ m + n + 1 = 2 * scaleStart r) := by
          intro ⟨_, h1⟩
          have := scaleStart_lt_succ r; omega
        have hyes : r + 1 ≠ 0 ∧ m + n + 1 = 2 * scaleStart (r + 1) :=
          ⟨Nat.succ_ne_zero r, hmatch⟩
        have hbell_eq : bell r m * bell r n = bell (r + 1) m * bell (r + 1) n := by
          have ha := scaleStart_succ_eq_four_mul_overlap r
          by_cases hm_in : scaleStart (r + 1) - scaleOverlap (r + 1) ≤ m ∧
              m < scaleStart (r + 1) + scaleOverlap (r + 1)
          · have hn_eq : n = 2 * scaleStart (r + 1) - 1 - m := by omega
            rw [hn_eq, bell_reflect_eq_succ r m hm_in.1 hm_in.2,
              bell_succ_reflect_eq r m hm_in.1 hm_in.2]
            ring
          · rcases lt_or_ge m (scaleStart (r + 1) - scaleOverlap (r + 1)) with hlt | hge
            · have hn_ge : scaleStart (r + 1) + scaleOverlap (r + 1) ≤ n := by omega
              have hb1 : bell r n = 0 := bell_eq_zero_of_notMem (by
                simp only [wavSupp_def, Finset.mem_Ico, not_and_or, not_lt]; right; exact hn_ge)
              have hb2 : bell (r + 1) m = 0 := bell_eq_zero_of_notMem (by
                simp only [wavSupp_def, Nat.succ_ne_zero, ↓reduceIte, Finset.mem_Ico, not_and_or,
                  not_le]; left; exact hlt)
              rw [hb1, hb2, mul_zero, zero_mul]
            · have hm_ge : scaleStart (r + 1) + scaleOverlap (r + 1) ≤ m := by omega
              have hn_lt : n < scaleStart (r + 1) - scaleOverlap (r + 1) := by omega
              have hb1 : bell r m = 0 := bell_eq_zero_of_notMem (by
                simp only [wavSupp_def, Finset.mem_Ico, not_and_or, not_lt]; right; exact hm_ge)
              have hb2 : bell (r + 1) n = 0 := bell_eq_zero_of_notMem (by
                simp only [wavSupp_def, Nat.succ_ne_zero, ↓reduceIte, Finset.mem_Ico, not_and_or,
                  not_le]; left; exact hn_lt)
              rw [hb1, hb2, zero_mul, mul_zero]
        simp only [hnot_r, ↓reduceIte]
        rw [show (if r + 1 ≠ 0 ∧ m + n + 1 = 2 * scaleStart (r + 1) then (1 : ℝ) else 0) = 1 from
            by simp [hyes],
          show (if m + n + 1 = 2 * scaleStart (r + 1) then (1 : ℝ) else 0) = 1 from
            by simp [hmatch],
          hbell_eq]
        ring
      · simp [hmatch]
  have hsplit_sum :
      (∑ j ∈ Finset.range N,
        bell j m * bell j n *
          ((if m = n then (1 : ℝ) else 0) +
           (if j ≠ 0 ∧ m + n + 1 = 2 * scaleStart j then 1 else 0) -
           (if m + n + 1 = 2 * scaleStart (j + 1) then 1 else 0))) =
      (∑ j ∈ Finset.range N, bell j m * bell j n * (if m = n then (1 : ℝ) else 0)) +
      (∑ j ∈ Finset.range N,
        bell j m * bell j n *
          ((if j ≠ 0 ∧ m + n + 1 = 2 * scaleStart j then (1 : ℝ) else 0) -
           (if m + n + 1 = 2 * scaleStart (j + 1) then 1 else 0))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hbellN : bell N m = 0 :=
    bell_eq_zero_of_notMem (notMem_wavSupp_of_lt le_rfl (lt_scaleStart_succ_of_scaleOfNat m))
  rw [hsplit_sum, hcancel N, hbellN, zero_mul, zero_mul, neg_zero, add_zero]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, mul_one]
    simpa only [sq] using sum_bell_sq_eq_one m
  · simp [hmn]

/-- Exact finite expansion of every monomial `z ^ m` in the wavelet polynomial basis. -/
theorem monomial_eq_sum_wavPoly (m : ℕ) (z : ℂ) :
    z ^ m = ∑ e ∈ wavIdxOfMode m, (wavCoeff e m : ℂ) * wavPoly e z := by
  set M := scaleStart (scaleOfNat m + 2) + scaleOverlap (scaleOfNat m + 2)
  have hsub : ∀ e ∈ wavIdxOfMode m, wavSupp e.val.1 ⊆ Finset.range M := by
    intro e he n hn
    simp only [wavIdxOfMode, Finset.mem_biUnion, Finset.mem_range, mem_wavIdxOfScale_iff] at he
    rcases he with ⟨j, hj, hje⟩
    rw [hje] at hn
    simp only [wavSupp_def, Finset.mem_Ico] at hn
    simp only [Finset.mem_range]
    have h1 : scaleStart (j + 1) ≤ scaleStart (scaleOfNat m + 2) :=
      scaleStart_strictMono.monotone (by omega)
    have h2 : scaleOverlap (j + 1) ≤ scaleOverlap (scaleOfNat m + 2) := by
      rw [scaleOverlap_succ, scaleOverlap_succ]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hm_mem : m ∈ Finset.range M := by
    simp only [Finset.mem_range]
    have h1 := lt_scaleStart_succ_of_scaleOfNat m
    have h2 : scaleStart (scaleOfNat m + 1) < scaleStart (scaleOfNat m + 2) :=
      scaleStart_lt_succ (scaleOfNat m + 1)
    omega
  have h1 : ∑ e ∈ wavIdxOfMode m, (wavCoeff e m : ℂ) * wavPoly e z =
      ∑ e ∈ wavIdxOfMode m, ∑ n ∈ Finset.range M,
        ((wavCoeff e m * wavCoeff e n : ℝ) : ℂ) * z ^ n := by
    refine Finset.sum_congr rfl fun e he ↦ ?_
    unfold wavPoly
    rw [Finset.mul_sum, ← Finset.sum_subset (hsub e he)]
    · refine Finset.sum_congr rfl fun n _ ↦ by push_cast; ring
    · intro n _ hnot
      rw [wavCoeff_eq_zero_of_notMem hnot, mul_zero, Complex.ofReal_zero, zero_mul]
  rw [h1, Finset.sum_comm]
  have h2 : ∑ n ∈ Finset.range M,
      ∑ e ∈ wavIdxOfMode m, ((wavCoeff e m * wavCoeff e n : ℝ) : ℂ) * z ^ n =
      ∑ n ∈ Finset.range M, (if m = n then (1 : ℂ) else 0) * z ^ n := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_wavCoeff_mode_mul m n]
    split_ifs <;> simp
  rw [h2, Finset.sum_eq_single m]
  · simp
  · intro n _ hne; simp [Ne.symm hne]
  · intro hnot; exact absurd hm_mem hnot

end ParsevalReconstruction

/-! ### Section 4: Rapid Spatial Decay and Dyadic Intervals -/

section SpatialDecayAndIntervals

/-- Spatial center `x_e = (k + 1/2) / (2 L_j) ∈ (0, 1/2)` of the wavelet `e = (j, k)` on the
unit circle `AddCircle (1 : ℝ)`. -/
noncomputable def wavCenter (e : WavIdx) : ℝ :=
  ((e.val.2 : ℝ) + 1 / 2) / (2 * (scaleLen e.val.1 : ℝ))

theorem wavCenter_def (e : WavIdx) :
    wavCenter e = ((e.val.2 : ℝ) + 1 / 2) / (2 * (scaleLen e.val.1 : ℝ)) := rfl

/-- Arbitrary-order rapid spatial decay of the analytic wavelet polynomials `wavPoly e` around
the symmetric pair of centers `±wavCenter e` on `AddCircle (1 : ℝ)`. -/
theorem exists_wavPoly_decay (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (e : WavIdx) (θ : AddCircle (1 : ℝ)),
      ‖wavPoly e (circleChar θ)‖ ≤
        C * Real.sqrt (scaleLen e.val.1 : ℝ) *
          (1 / (1 + (scaleLen e.val.1 : ℝ) * ‖θ - (wavCenter e : AddCircle (1 : ℝ))‖) ^ M +
           1 / (1 + (scaleLen e.val.1 : ℝ) * ‖θ + (wavCenter e : AddCircle (1 : ℝ))‖) ^ M) := by
  obtain ⟨Cb, hCb_nn, hCb⟩ := exists_bell_sum_decay M
  set C : ℝ := max Cb (5 * (3 : ℝ) ^ M)
  refine ⟨C, le_trans hCb_nn (le_max_left _ _), fun e θ ↦ ?_⟩
  rcases e with ⟨⟨j, k⟩, hk⟩
  cases j with
  | zero =>
    have hL : (scaleLen 0 : ℝ) = 4 := by exact_mod_cast scaleLen_zero
    have hnorm_le : ‖wavPoly ⟨(0, k), hk⟩ (circleChar θ)‖ ≤ 5 := by
      unfold wavPoly
      calc
        ‖∑ n ∈ wavSupp 0, (wavCoeff ⟨(0, k), hk⟩ n : ℂ) * circleChar θ ^ n‖
            ≤ ∑ n ∈ wavSupp 0, ‖(wavCoeff ⟨(0, k), hk⟩ n : ℂ) * circleChar θ ^ n‖ :=
              norm_sum_le _ _
        _ ≤ ∑ _ ∈ wavSupp 0, (1 : ℝ) := by
              refine Finset.sum_le_sum fun n _ ↦ ?_
              rw [norm_mul, Complex.norm_real, norm_pow, norm_circleChar, one_pow, mul_one,
                Real.norm_eq_abs, wavCoeff, abs_mul, dctCos_def, abs_mul,
                abs_of_nonneg (bell_nonneg _ _), abs_of_nonneg (Real.sqrt_nonneg _)]
              have hs : Real.sqrt (2 / (scaleLen 0 : ℝ)) ≤ 1 := by
                rw [hL]; exact Real.sqrt_le_one.mpr (by norm_num)
              calc
                bell 0 n * (Real.sqrt (2 / (scaleLen 0 : ℝ)) * |Real.cos _|)
                    ≤ 1 * (1 * 1) := mul_le_mul (bell_le_one _ _)
                      (mul_le_mul hs (Real.abs_cos_le_one _) (abs_nonneg _) zero_le_one)
                      (by positivity) zero_le_one
                _ = 1 := by norm_num
        _ = 5 := by rw [wavSupp_zero]; simp
    have hdist : ‖θ - (wavCenter ⟨(0, k), hk⟩ : AddCircle (1 : ℝ))‖ ≤ 1 / 2 := by
      induction (θ - (wavCenter ⟨(0, k), hk⟩ : AddCircle (1 : ℝ))) using
          QuotientAddGroup.induction_on with
      | H x =>
        simpa [AddCircle.norm_eq' (p := (1 : ℝ)) zero_lt_one] using abs_sub_round x
    have hden1 : (1 + (scaleLen 0 : ℝ) * ‖θ - (wavCenter ⟨(0, k), hk⟩ : AddCircle (1 : ℝ))‖) ^ M ≤
        (3 : ℝ) ^ M := by
      rw [hL]
      exact pow_le_pow_left₀ (by positivity) (by linarith) M
    have hinv : (1 : ℝ) / (3 : ℝ) ^ M ≤
        1 / (1 + (scaleLen 0 : ℝ) * ‖θ - (wavCenter ⟨(0, k), hk⟩ : AddCircle (1 : ℝ))‖) ^ M :=
      one_div_le_one_div_of_le (by positivity) hden1
    have hsqrt : (1 : ℝ) ≤ Real.sqrt (scaleLen 0 : ℝ) := by
      rw [hL]; exact Real.one_le_sqrt.mpr (by norm_num)
    have hC_ge : 5 * (3 : ℝ) ^ M ≤ C := le_max_right _ _
    have hpos2 : 0 ≤
        1 / (1 + (scaleLen 0 : ℝ) * ‖θ + (wavCenter ⟨(0, k), hk⟩ : AddCircle (1 : ℝ))‖) ^ M := by
      positivity
    calc
      ‖wavPoly ⟨(0, k), hk⟩ (circleChar θ)‖ ≤ 5 := hnorm_le
      _ = 5 * (3 : ℝ) ^ M * 1 * (1 / (3 : ℝ) ^ M) := by field_simp
      _ ≤ C * Real.sqrt (scaleLen 0 : ℝ) *
            (1 / (1 + (scaleLen 0 : ℝ) *
              ‖θ - (wavCenter ⟨(0, k), hk⟩ : AddCircle (1 : ℝ))‖) ^ M +
             1 / (1 + (scaleLen 0 : ℝ) *
              ‖θ + (wavCenter ⟨(0, k), hk⟩ : AddCircle (1 : ℝ))‖) ^ M) := by
            refine mul_le_mul
              (mul_le_mul hC_ge hsqrt zero_le_one (le_trans hCb_nn (le_max_left _ _)))
              (le_trans hinv (le_add_of_nonneg_right hpos2)) (by positivity) ?_
            exact mul_nonneg (le_trans hCb_nn (le_max_left _ _)) (Real.sqrt_nonneg _)
  | succ j =>
    set L : ℝ := (scaleLen (j + 1) : ℝ)
    have hL_pos : 0 < L := Nat.cast_pos.mpr (scaleLen_pos (j + 1))
    set x : ℝ := wavCenter ⟨(j + 1, k), hk⟩
    set φ0 : ℝ := 2 * Real.pi * x * (-(scaleStart (j + 1) : ℝ) + 1 / 2)
    set cPlus : ℂ := Complex.exp ((φ0 : ℂ) * Complex.I)
    set cMinus : ℂ := Complex.exp ((-(φ0 : ℝ) : ℂ) * Complex.I)
    have hdecomp : wavPoly ⟨(j + 1, k), hk⟩ (circleChar θ) =
        ((Real.sqrt (2 / L) / 2 : ℝ) : ℂ) *
          (cPlus * (∑ n ∈ wavSupp (j + 1),
            (bell (j + 1) n : ℂ) * circleChar (θ + (x : AddCircle (1 : ℝ))) ^ n) +
           cMinus * (∑ n ∈ wavSupp (j + 1),
            (bell (j + 1) n : ℂ) * circleChar (θ - (x : AddCircle (1 : ℝ))) ^ n)) := by
      unfold wavPoly
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [wavCoeff, dctCos_def]
      have harg : Real.pi * ((k : ℝ) + 1 / 2) *
          ((n : ℝ) - (scaleStart (j + 1) : ℝ) + 1 / 2) / L =
          2 * Real.pi * x * (n : ℝ) + φ0 := by
        dsimp [x, φ0, wavCenter, L]
        have hLne : (scaleLen (j + 1) : ℝ) ≠ 0 := hL_pos.ne'
        field_simp [hLne]; ring
      have hcos : (Real.cos (2 * Real.pi * x * (n : ℝ) + φ0) : ℂ) =
          (cPlus * circleChar (x : AddCircle (1 : ℝ)) ^ n +
           cMinus * circleChar (-(x : AddCircle (1 : ℝ))) ^ n) / 2 := by
        rw [Complex.ofReal_cos, Complex.cos]
        have h1 : cPlus * circleChar (x : AddCircle (1 : ℝ)) ^ n =
            Complex.exp (((2 * Real.pi * x * (n : ℝ) + φ0 : ℝ) : ℂ) * Complex.I) := by
          dsimp [cPlus]
          rw [circleChar_coe_real, ← Complex.exp_natCast_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        have h2 : cMinus * circleChar (-(x : AddCircle (1 : ℝ))) ^ n =
            Complex.exp (-((2 * Real.pi * x * (n : ℝ) + φ0 : ℝ) : ℂ) * Complex.I) := by
          dsimp [cMinus]
          have hneg : (-(x : AddCircle (1 : ℝ))) = ((-x : ℝ) : AddCircle (1 : ℝ)) := rfl
          rw [hneg, circleChar_coe_real, ← Complex.exp_natCast_mul, ← Complex.exp_add]
          congr 1; push_cast; ring
        rw [h1, h2]
      rw [show (((n : ℕ) : ℤ) : ℝ) = (n : ℝ) by norm_cast, harg,
        Complex.ofReal_mul, Complex.ofReal_mul, hcos,
        circleChar_add, sub_eq_add_neg θ, circleChar_add, mul_pow, mul_pow]
      push_cast; ring
    rw [hdecomp, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hc1 : ‖cPlus‖ = 1 := Complex.norm_exp_ofReal_mul_I φ0
    have hc2 : ‖cMinus‖ = 1 := by simpa [cMinus] using Complex.norm_exp_ofReal_mul_I (-φ0)
    have htri :
        ‖cPlus * (∑ n ∈ wavSupp (j + 1),
            (bell (j + 1) n : ℂ) * circleChar (θ + (x : AddCircle (1 : ℝ))) ^ n) +
         cMinus * (∑ n ∈ wavSupp (j + 1),
            (bell (j + 1) n : ℂ) * circleChar (θ - (x : AddCircle (1 : ℝ))) ^ n)‖ ≤
        Cb * L / (1 + L * ‖θ + (x : AddCircle (1 : ℝ))‖) ^ M +
        Cb * L / (1 + L * ‖θ - (x : AddCircle (1 : ℝ))‖) ^ M := by
      calc
        _ ≤ ‖cPlus * _‖ + ‖cMinus * _‖ := norm_add_le _ _
        _ = ‖∑ n ∈ wavSupp (j + 1),
              (bell (j + 1) n : ℂ) * circleChar (θ + (x : AddCircle (1 : ℝ))) ^ n‖ +
            ‖∑ n ∈ wavSupp (j + 1),
              (bell (j + 1) n : ℂ) * circleChar (θ - (x : AddCircle (1 : ℝ))) ^ n‖ := by
              rw [norm_mul, norm_mul, hc1, hc2, one_mul, one_mul]
        _ ≤ _ := add_le_add (hCb j (θ + (x : AddCircle (1 : ℝ))))
              (hCb j (θ - (x : AddCircle (1 : ℝ))))
    have hcoef : Real.sqrt (2 / L) / 2 * L ≤ Real.sqrt L := by
      have hsq : Real.sqrt (2 / L) / 2 * L = Real.sqrt L / Real.sqrt 2 := by
        rw [Real.sqrt_div zero_le_two]
        have hsqrtL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
        have hsqrt2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt zero_le_two
        have hLne : Real.sqrt L ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
        have h2ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
        field_simp [hLne, h2ne]
        nlinarith [hsqrtL, hsqrt2]
      rw [hsq]
      exact div_le_self (Real.sqrt_nonneg L) (Real.one_le_sqrt.mpr (by norm_num))
    calc
      Real.sqrt (2 / L) / 2 * _
          ≤ Real.sqrt (2 / L) / 2 *
              (Cb * L / (1 + L * ‖θ + (x : AddCircle (1 : ℝ))‖) ^ M +
               Cb * L / (1 + L * ‖θ - (x : AddCircle (1 : ℝ))‖) ^ M) :=
            mul_le_mul_of_nonneg_left htri (by positivity)
      _ = Cb * (Real.sqrt (2 / L) / 2 * L) *
            (1 / (1 + L * ‖θ - (x : AddCircle (1 : ℝ))‖) ^ M +
             1 / (1 + L * ‖θ + (x : AddCircle (1 : ℝ))‖) ^ M) := by ring
      _ ≤ C * Real.sqrt L *
            (1 / (1 + L * ‖θ - (x : AddCircle (1 : ℝ))‖) ^ M +
             1 / (1 + L * ‖θ + (x : AddCircle (1 : ℝ))‖) ^ M) := by
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul (le_max_left _ _) hcoef (by positivity)
                (le_trans hCb_nn (le_max_left _ _)))
              (by positivity)

/-- Dyadic interval `I_e = [k / L_j, (k + 1) / L_j) ⊆ [0, 1)` associated to `e = (j, k)`. -/
noncomputable def wavInterval (e : WavIdx) : Set ℝ :=
  Set.Ico ((e.val.2 : ℝ) / (scaleLen e.val.1 : ℝ)) (((e.val.2 : ℝ) + 1) / (scaleLen e.val.1 : ℝ))

theorem wavInterval_def (e : WavIdx) :
    wavInterval e =
      Set.Ico ((e.val.2 : ℝ) / (scaleLen e.val.1 : ℝ)) (((e.val.2 : ℝ) +
          1) / (scaleLen e.val.1 : ℝ)) :=
  rfl

theorem measurableSet_wavInterval (e : WavIdx) : MeasurableSet (wavInterval e) :=
  measurableSet_Ico

theorem wavInterval_subset_Ico (e : WavIdx) : wavInterval e ⊆ Set.Ico (0 : ℝ) 1 := by
  intro t ht
  have hL : (0 : ℝ) < (scaleLen e.val.1 : ℝ) := Nat.cast_pos.mpr (scaleLen_pos _)
  have hk : ((e.val.2 : ℝ) + 1) ≤ (scaleLen e.val.1 : ℝ) := by
    exact_mod_cast (e.property : e.val.2 + 1 ≤ scaleLen e.val.1)
  refine ⟨le_trans (by positivity) ht.1, lt_of_lt_of_le ht.2 ?_⟩
  exact (div_le_one hL).mpr hk

theorem volume_wavInterval (e : WavIdx) :
    MeasureTheory.volume (wavInterval e) = ENNReal.ofReal (1 / (scaleLen e.val.1 : ℝ)) := by
  unfold wavInterval
  rw [Real.volume_Ico]
  congr 1
  have hL : (scaleLen e.val.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (scaleLen_pos _).ne'
  field_simp [hL]
  ring

theorem volume_wavInterval_toReal (e : WavIdx) :
    (MeasureTheory.volume (wavInterval e)).toReal = 1 / (scaleLen e.val.1 : ℝ) := by
  rw [volume_wavInterval, ENNReal.toReal_ofReal (by positivity)]

/-- Exact dyadic dichotomy: any two intervals `wavInterval e` and `wavInterval e'` are either
disjoint or nested. -/
theorem wavInterval_dyadic_dichotomy (e e' : WavIdx) :
    Disjoint (wavInterval e) (wavInterval e') ∨
      wavInterval e ⊆ wavInterval e' ∨ wavInterval e' ⊆ wavInterval e := by
  have haux : ∀ (s s' k k' : ℕ), s ≤ s' →
      Disjoint (Set.Ico ((k : ℝ) / (2 ^ s : ℕ)) (((k : ℝ) + 1) / (2 ^ s : ℕ)))
        (Set.Ico ((k' : ℝ) / (2 ^ s' : ℕ)) (((k' : ℝ) + 1) / (2 ^ s' : ℕ))) ∨
      Set.Ico ((k' : ℝ) / (2 ^ s' : ℕ)) (((k' : ℝ) + 1) / (2 ^ s' : ℕ)) ⊆
        Set.Ico ((k : ℝ) / (2 ^ s : ℕ)) (((k : ℝ) + 1) / (2 ^ s : ℕ)) := by
    intro s s' k k' hss'
    set r : ℕ := 2 ^ (s' - s)
    have hr_pos : (0 : ℝ) < (r : ℝ) := by dsimp [r]; positivity
    have h2s'_pos : (0 : ℝ) < ((2 ^ s' : ℕ) : ℝ) := by positivity
    have hpow : ((2 ^ s' : ℕ) : ℝ) = ((2 ^ s : ℕ) : ℝ) * (r : ℝ) := by
      dsimp [r]
      exact_mod_cast (by rw [← pow_add, Nat.add_sub_of_le hss'] : 2 ^ s' = 2 ^ s * 2 ^ (s' - s))
    have hlo_eq : (k : ℝ) / ((2 ^ s : ℕ) : ℝ) = ((k * r : ℕ) : ℝ) / ((2 ^ s' : ℕ) : ℝ) := by
      rw [hpow, Nat.cast_mul, mul_div_mul_right _ _ hr_pos.ne']
    have hhi_eq : ((k : ℝ) + 1) / ((2 ^ s : ℕ) : ℝ) =
        (((k + 1) * r : ℕ) : ℝ) / ((2 ^ s' : ℕ) : ℝ) := by
      rw [hpow, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_div_mul_right _ _ hr_pos.ne']
    by_cases h1 : k' + 1 ≤ k * r
    · left
      refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have hle : ((k' : ℝ) + 1) / ((2 ^ s' : ℕ) : ℝ) ≤ (k : ℝ) / ((2 ^ s : ℕ) : ℝ) := by
        rw [hlo_eq]
        exact div_le_div_of_nonneg_right (by exact_mod_cast h1) h2s'_pos.le
      linarith [ht1.1, ht2.2]
    · by_cases h2 : (k + 1) * r ≤ k'
      · left
        refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
        have hle : ((k : ℝ) + 1) / ((2 ^ s : ℕ) : ℝ) ≤ (k' : ℝ) / ((2 ^ s' : ℕ) : ℝ) := by
          rw [hhi_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast h2) h2s'_pos.le
        linarith [ht1.2, ht2.1]
      · right
        intro t ht
        refine ⟨le_trans ?_ ht.1, lt_of_lt_of_le ht.2 ?_⟩
        · rw [hlo_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : k * r ≤ k')) h2s'_pos.le
        · rw [hhi_eq]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast (by omega : k' + 1 ≤ (k + 1) * r)) h2s'_pos.le
  unfold wavInterval
  rw [scaleLen_eq_two_pow e.val.1, scaleLen_eq_two_pow e'.val.1]
  rcases le_total (scalePow e.val.1) (scalePow e'.val.1) with hle | hle
  · rcases haux (scalePow e.val.1) (scalePow e'.val.1) e.val.2 e'.val.2 hle with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  · rcases haux (scalePow e'.val.1) (scalePow e.val.1) e'.val.2 e.val.2 hle with h | h
    · exact Or.inl h.symm
    · exact Or.inr (Or.inl h)

end SpatialDecayAndIntervals

end PolydiscHardyWavelet

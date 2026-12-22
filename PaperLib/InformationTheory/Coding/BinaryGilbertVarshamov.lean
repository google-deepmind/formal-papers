module

public import PaperLib.InformationTheory.Coding.CoveringRate

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Binary Gilbert–Varshamov Lower Bounds at Rate $1/8$

This module derives concrete non-asymptotic binary Gilbert–Varshamov lower bounds from the general
nonlinear Gilbert packing bound and the non-asymptotic $q$-ary entropy Hamming-ball volume bound:

1. **Zero-containing Gilbert packing bound**:
   `InformationTheory.exists_finset_zero_mem_gilbert_bound` proves that over any finite coordinate
   type `ι` and finite alphabet `α` with `0 : α`, for every `1 ≤ d` there exists a maximal
   `d`-separated code `S : Finset (ι → α)` containing `0` that satisfies
   `|α| ^ |ι| ≤ |S| * V_{|α|}(|ι|, d - 1)`.
2. **Binary Gilbert–Varshamov existence at relative distance $1/8$**: for `m ≥ 8` and any binary
   alphabet `α` with `Fintype.card α = 2` (and specialized to `ZMod 2`),
   `InformationTheory.exists_binary_gilbert_varshamov_finset`,
   `InformationTheory.exists_binary_gilbert_varshamov_finset_sixteenth`,
   `InformationTheory.exists_binary_gilbert_varshamov_indexed`, and their `ZMod 2`
   specializations construct a code `Ω' ⊆ Fin m → α` (and an injective family
   `ω : Fin M → (Fin m → α)` with `M = Ω'.card ≥ 2`) having `|Ω'| ≥ 2 ^ (m / 8)`, Hamming weights
   `wt_H(ω) ≥ m / 8` (hence `≥ m / 16`), and Hamming distances `d_H(ω, ω') ≥ m / 8` (hence
   `≥ m / 16`).
3. **Concrete witnesses and sharpness**:
   `InformationTheory.binary_gilbert_varshamov_witness_eight` exhibits an explicit `2`-element
   witness at `m = 8` in `Fin 8 → ZMod 2`, and
   `InformationTheory.not_exists_binary_gilbert_varshamov_finset_one` proves sharpness at `m = 1`,
   where even the weakened `1 / 16` weight threshold admits at most one nonzero word while
   `2 ^ (1 / 8) > 1`.

## Main declarations

* `InformationTheory.exists_finset_zero_mem_gilbert_bound`
* `InformationTheory.exists_binary_gilbert_varshamov_finset`
* `InformationTheory.exists_binary_gilbert_varshamov_finset_sixteenth`
* `InformationTheory.exists_binary_gilbert_varshamov_indexed`
* `InformationTheory.exists_binary_gilbert_varshamov_indexed_sixteenth`
* `InformationTheory.exists_binary_gilbert_varshamov_finset_zmod_two`
* `InformationTheory.exists_binary_gilbert_varshamov_finset_zmod_two_sixteenth`
* `InformationTheory.exists_binary_gilbert_varshamov_indexed_zmod_two`
* `InformationTheory.exists_binary_gilbert_varshamov_indexed_zmod_two_sixteenth`
* `InformationTheory.binary_gilbert_varshamov_witness_eight`
* `InformationTheory.not_exists_binary_gilbert_varshamov_finset_one`

## References

* Reihaneh Malekian, Hao Xing, Arian Maleki, *Is speckle noise more challenging to mitigate than
  additive noise?*, arXiv:2409.16585 (2025) (source licensed under CC BY 4.0).
-/

public section

open Finset TauCeti

namespace InformationTheory

/-! ### Zero-containing Gilbert packing bound -/

section GilbertPacking

/-- **Zero-containing Gilbert packing bound**: for any finite coordinate type `ι`, finite alphabet
`α` with a distinguished zero element `0 : α`, and minimum distance `1 ≤ d`, there exists
`S : Finset (ι → α)` containing `0` whose distinct elements have pairwise Hamming distance at least
`d` and whose cardinality satisfies `|α| ^ |ι| ≤ |S| * V_{|α|}(|ι|, d - 1)`. -/
theorem exists_finset_zero_mem_gilbert_bound {ι α : Type*} [Fintype ι] [Fintype α] [Zero α]
    [DecidableEq α] {d : ℕ} (hd : 1 ≤ d) :
    ∃ S : Finset (ι → α), (0 : ι → α) ∈ S ∧
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y) ∧
      Fintype.card α ^ Fintype.card ι ≤
        S.card * hammingBallVolume (Fintype.card α) (Fintype.card ι) (d - 1) := by
  classical
  let fam : Finset (Finset (ι → α)) :=
    Finset.univ.filter fun S : Finset (ι → α) ↦
      (0 : ι → α) ∈ S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → d ≤ hammingDist x y
  have hsing : ({(0 : ι → α)} : Finset (ι → α)) ∈ fam :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self _,
      fun _ hx _ hy hne ↦ False.elim
        (hne ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm))⟩
  obtain ⟨S, hS_mem, hS_max⟩ := fam.exists_max_image Finset.card ⟨_, hsing⟩
  obtain ⟨h0, hsep⟩ := (Finset.mem_filter.mp hS_mem).2
  have hcov : ∀ y : ι → α, ∃ c ∈ S, y ∈ hammingBall c (d - 1) := by
    intro y
    by_contra hnot
    push Not at hnot
    have hy_notMem : y ∉ S := fun hyS ↦ hnot y hyS (self_mem_hammingBall y (d - 1))
    have hins : insert y S ∈ fam := by
      refine Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.mem_insert_of_mem h0, fun u hu v hv huv ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | huS <;>
        rcases Finset.mem_insert.mp hv with rfl | hvS
      · exact False.elim (huv rfl)
      · have hnb := mt mem_hammingBall.mpr (hnot v hvS)
        rw [hammingDist_comm]
        omega
      · have hnb := mt mem_hammingBall.mpr (hnot u huS)
        omega
      · exact hsep u huS v hvS huv
    have hle := hS_max (insert y S) hins
    rw [Finset.card_insert_of_notMem hy_notMem] at hle
    omega
  have huniv : (Finset.univ : Finset (ι → α)) ⊆ S.biUnion fun c ↦ hammingBall c (d - 1) :=
    fun y _ ↦ Finset.mem_biUnion.mpr (hcov y)
  refine ⟨S, h0, hsep, ?_⟩
  calc
    Fintype.card α ^ Fintype.card ι
        = (Finset.univ : Finset (ι → α)).card := by simp [Fintype.card_pi]
    _ ≤ (S.biUnion fun c ↦ hammingBall c (d - 1)).card := Finset.card_le_card huniv
    _ ≤ ∑ c ∈ S, (hammingBall c (d - 1)).card := Finset.card_biUnion_le
    _ = S.card * hammingBallVolume (Fintype.card α) (Fintype.card ι) (d - 1) := by simp

end GilbertPacking

/-! ### Binary Gilbert–Varshamov theorem at relative distance $1/8$ -/

section BinaryGilbertVarshamov

private lemma hammingBallVolume_mono_radius {q n r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    hammingBallVolume q n r₁ ≤ hammingBallVolume q n r₂ := by
  rw [hammingBallVolume_eq_sum_hammingSphereVolume, hammingBallVolume_eq_sum_hammingSphereVolume]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hr))

private lemma qaryEntropyBase_two_one_eighth_le : Real.qaryEntropyBase 2 (1 / 8) ≤ 5 / 8 := by
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog87 : Real.log (8 / 7 : ℝ) ≤ 1 / 7 :=
    (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog_inv : Real.log (7 / 8 : ℝ) = -Real.log (8 / 7 : ℝ) := by
    rw [← Real.log_inv]
    norm_num
  have hlog_eighth : Real.logb 2 (1 / 8 : ℝ) = -3 := by
    rw [show (1 / 8 : ℝ) = (2 : ℝ) ^ (-3 : ℝ) by norm_num,
      Real.logb_rpow (by norm_num) (by norm_num)]
  have hlog_seven_eighths : Real.logb 2 (7 / 8 : ℝ) = -(Real.log (8 / 7 : ℝ) / Real.log 2) := by
    rw [Real.logb, hlog_inv, neg_div]
  rw [Real.qaryEntropyBase_eq_logb, show ((2 : ℕ) : ℝ) - 1 = 1 by norm_num,
    show (1 : ℝ) - 1 / 8 = 7 / 8 by norm_num, Real.logb_one, mul_zero, zero_sub]
  simp only [Nat.cast_ofNat]
  rw [hlog_eighth, hlog_seven_eighths]
  have hdiv : Real.log (8 / 7 : ℝ) / Real.log 2 ≤ (1 / 7 : ℝ) / (1 / 2 : ℝ) :=
    div_le_div₀ (by norm_num) hlog87 (by norm_num) hlog2_half.le
  linarith

private lemma binary_gilbert_size_lower_bound {m s : ℕ} (hm : 8 ≤ m) (hs : 1 ≤ s)
    (hvol : 2 ^ m ≤ s * hammingBallVolume 2 m (Nat.ceil ((m : ℝ) / 8) - 1)) :
    (2 : ℝ) ^ ((m : ℝ) / 8) ≤ ((s - 1 : ℕ) : ℝ) := by
  set d : ℕ := Nat.ceil ((m : ℝ) / 8)
  by_cases hm16 : m < 16
  · have hm15 : m ≤ 15 := by omega
    have hd_le : d ≤ 2 := Nat.ceil_le.mpr (by
      have hm_r : (m : ℝ) ≤ 15 := by exact_mod_cast hm15
      linarith)
    have hball_le_one : hammingBallVolume 2 m (d - 1) ≤ hammingBallVolume 2 m 1 :=
      hammingBallVolume_mono_radius (by omega)
    have hball_one : hammingBallVolume 2 m 1 = 1 + m := by
      rw [hammingBallVolume_succ, hammingBallVolume_zero_right, hammingSphereVolume_def]
      simp
    have hball_le : hammingBallVolume 2 m (d - 1) ≤ 16 := by
      have : hammingBallVolume 2 m 1 ≤ 16 := by omega
      exact hball_le_one.trans this
    have h256 : 256 ≤ 2 ^ m := by
      simpa using Nat.pow_le_pow_right (by decide : 0 < 2) hm
    have hs16 : 16 ≤ s := by
      have hmul : s * hammingBallVolume 2 m (d - 1) ≤ s * 16 :=
        Nat.mul_le_mul_left s hball_le
      nlinarith
    have h4 : (4 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) := by
      have hs4 : 4 ≤ s - 1 := by omega
      exact_mod_cast hs4
    have hexp : (m : ℝ) / 8 ≤ 2 := by
      have hm_r : (m : ℝ) ≤ 15 := by exact_mod_cast hm15
      linarith
    have hrpow : (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (4 : ℝ) := by
      calc
        (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (2 : ℝ) ^ (2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
        _ = 4 := by norm_num
    exact hrpow.trans h4
  · push Not at hm16
    have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    have hd_lt : ((d - 1 : ℕ) : ℝ) < (m : ℝ) / 8 :=
      Nat.lt_ceil.mp (Nat.sub_lt hd_pos Nat.one_pos)
    have hd_floor : d - 1 ≤ ⌊(1 / 8 : ℝ) * m⌋₊ :=
      Nat.le_floor (by linarith)
    have hball : (hammingBallVolume 2 m (d - 1) : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) * (5 / 8)) := by
      have h1 : (hammingBallVolume 2 m (d - 1) : ℝ) ≤
          (hammingBallVolume 2 m ⌊(1 / 8 : ℝ) * m⌋₊ : ℝ) :=
        Nat.cast_le.mpr (hammingBallVolume_mono_radius hd_floor)
      have h2 : (hammingBallVolume 2 m ⌊(1 / 8 : ℝ) * m⌋₊ : ℝ) ≤
          (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 (1 / 8)) :=
        hammingBallVolume_floor_le_rpow_qaryEntropyBase (by decide) (by omega)
          ⟨by norm_num, by norm_num⟩
      have h3 : (2 : ℝ) ^ ((m : ℝ) * Real.qaryEntropyBase 2 (1 / 8)) ≤
          (2 : ℝ) ^ ((m : ℝ) * (5 / 8)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num)
          (mul_le_mul_of_nonneg_left qaryEntropyBase_two_one_eighth_le (Nat.cast_nonneg m))
      exact h1.trans (h2.trans h3)
    have hcast : (2 : ℝ) ^ (m : ℝ) ≤ (s : ℝ) * (2 : ℝ) ^ ((m : ℝ) * (5 / 8)) := by
      have hvol_r : (2 : ℝ) ^ m ≤ (s : ℝ) * (hammingBallVolume 2 m (d - 1) : ℝ) := by
        exact_mod_cast hvol
      rw [← Real.rpow_natCast (2 : ℝ) m] at hvol_r
      exact hvol_r.trans (mul_le_mul_of_nonneg_left hball (Nat.cast_nonneg s))
    set u : ℝ := (2 : ℝ) ^ ((m : ℝ) / 8)
    have hprod : u ^ 3 * (2 : ℝ) ^ ((m : ℝ) * (5 / 8)) = (2 : ℝ) ^ (m : ℝ) := by
      have hu3 : u ^ 3 = (2 : ℝ) ^ ((3 : ℝ) * ((m : ℝ) / 8)) := by
        dsimp [u]
        rw [← Real.rpow_natCast ((2 : ℝ) ^ ((m : ℝ) / 8)) 3,
          ← Real.rpow_mul (by norm_num)]
        ring_nf
      rw [hu3, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hpos_rhs : 0 < (2 : ℝ) ^ ((m : ℝ) * (5 / 8)) := by positivity
    have hu3_le : u ^ 3 ≤ (s : ℝ) :=
      le_of_mul_le_mul_right (hprod.symm ▸ hcast) hpos_rhs
    have hu_ge : (4 : ℝ) ≤ u := by
      have hm_r : (2 : ℝ) ≤ (m : ℝ) / 8 := by
        have hm16_r : (16 : ℝ) ≤ m := by exact_mod_cast hm16
        linarith
      calc
        (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ u := Real.rpow_le_rpow_of_exponent_le (by norm_num) hm_r
    have hu2 : (16 : ℝ) ≤ u ^ 2 := by nlinarith
    have hmul : 16 * u ≤ u ^ 3 := by nlinarith
    have hu_add : u + 1 ≤ u ^ 3 := by linarith
    rw [Nat.cast_sub hs, Nat.cast_one]
    linarith

/-- **Binary Gilbert–Varshamov finset bound at relative distance $1/8$**: for `m ≥ 8` and any
binary alphabet `α` with `[Zero α]` and `Fintype.card α = 2`, there exists
`Ω' : Finset (Fin m → α)` of cardinality `|Ω'| ≥ 2 ^ (m / 8)` such that every codeword `ω ∈ Ω'`
has Hamming weight `wt_H(ω) ≥ m / 8` and every pair of distinct codewords `ω, ω' ∈ Ω'` has
Hamming distance `d_H(ω, ω') ≥ m / 8`. -/
theorem exists_binary_gilbert_varshamov_finset {α : Type*} [Fintype α] [Zero α] [DecidableEq α]
    (hα : Fintype.card α = 2) {m : ℕ} (hm : 8 ≤ m) :
    ∃ Ω' : Finset (Fin m → α),
      (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (Ω'.card : ℝ) ∧
      (∀ ω ∈ Ω', (m : ℝ) / 8 ≤ (hammingNorm ω : ℝ)) ∧
      (∀ ω ∈ Ω', ∀ ω' ∈ Ω', ω ≠ ω' → (m : ℝ) / 8 ≤ (hammingDist ω ω' : ℝ)) := by
  set d : ℕ := Nat.ceil ((m : ℝ) / 8)
  have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
  obtain ⟨S, h0, hsep, hvol⟩ :=
    exists_finset_zero_mem_gilbert_bound (ι := Fin m) (α := α) hd_pos
  rw [hα, Fintype.card_fin] at hvol
  have hS_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨0, h0⟩
  have hcard_ge : (2 : ℝ) ^ ((m : ℝ) / 8) ≤ ((S.erase 0).card : ℝ) := by
    rw [Finset.card_erase_of_mem h0]
    exact binary_gilbert_size_lower_bound hm hS_pos hvol
  have hd_ge_r : (m : ℝ) / 8 ≤ (d : ℝ) := Nat.le_ceil ((m : ℝ) / 8)
  refine ⟨S.erase 0, hcard_ge, fun ω hω ↦ ?_, fun ω hω ω' hω' hne ↦ ?_⟩
  · obtain ⟨hne0, hωS⟩ := Finset.mem_erase.mp hω
    have hdist : d ≤ hammingNorm ω := by
      simpa [hammingDist_zero_left] using hsep 0 h0 ω hωS hne0.symm
    have hdist_r : (d : ℝ) ≤ (hammingNorm ω : ℝ) := Nat.cast_le.mpr hdist
    exact hd_ge_r.trans hdist_r
  · have hωS := Finset.erase_subset 0 S hω
    have hω'S := Finset.erase_subset 0 S hω'
    have hdist_r : (d : ℝ) ≤ (hammingDist ω ω' : ℝ) :=
      Nat.cast_le.mpr (hsep ω hωS ω' hω'S hne)
    exact hd_ge_r.trans hdist_r

/-- **Binary Gilbert–Varshamov finset bound at relative distance $1/16$**: weakening of
`InformationTheory.exists_binary_gilbert_varshamov_finset` replacing the `m / 8` weight and
distance bounds with `m / 16`. -/
theorem exists_binary_gilbert_varshamov_finset_sixteenth {α : Type*} [Fintype α] [Zero α]
    [DecidableEq α] (hα : Fintype.card α = 2) {m : ℕ} (hm : 8 ≤ m) :
    ∃ Ω' : Finset (Fin m → α),
      (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (Ω'.card : ℝ) ∧
      (∀ ω ∈ Ω', (m : ℝ) / 16 ≤ (hammingNorm ω : ℝ)) ∧
      (∀ ω ∈ Ω', ∀ ω' ∈ Ω', ω ≠ ω' → (m : ℝ) / 16 ≤ (hammingDist ω ω' : ℝ)) := by
  obtain ⟨Ω', hcard, hwt, hdist⟩ := exists_binary_gilbert_varshamov_finset hα hm
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨Ω', hcard, fun ω hω ↦ ?_, fun ω hω ω' hω' hne ↦ ?_⟩
  · linarith [hwt ω hω]
  · linarith [hdist ω hω ω' hω' hne]

/-- **Indexed binary Gilbert–Varshamov bound at relative distance $1/8$**: for `m ≥ 8` and any
binary alphabet `α` with `[Zero α]` and `Fintype.card α = 2`, there exist `M : ℕ` with `2 ≤ M` and
`(2 : ℝ) ^ ((m : ℝ) / 8) ≤ M` and an injective family `ω : Fin M → (Fin m → α)` satisfying
`wt_H(ω j) ≥ m / 8` and `d_H(ω j, ω k) ≥ m / 8` for all `j ≠ k`. -/
theorem exists_binary_gilbert_varshamov_indexed {α : Type*} [Fintype α] [Zero α] [DecidableEq α]
    (hα : Fintype.card α = 2) {m : ℕ} (hm : 8 ≤ m) :
    ∃ (M : ℕ) (ω : Fin M → (Fin m → α)),
      2 ≤ M ∧ (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (M : ℝ) ∧ Function.Injective ω ∧
      (∀ j, (m : ℝ) / 8 ≤ (hammingNorm (ω j) : ℝ)) ∧
      (∀ j k, j ≠ k → (m : ℝ) / 8 ≤ (hammingDist (ω j) (ω k) : ℝ)) := by
  obtain ⟨Ω', hcard, hwt, hdist⟩ := exists_binary_gilbert_varshamov_finset hα hm
  let e : Fin Ω'.card ≃ Ω' := Ω'.equivFin.symm
  let ω : Fin Ω'.card → (Fin m → α) := fun j ↦ (e j).val
  have hinj : Function.Injective ω := Subtype.val_injective.comp e.injective
  have h2_le_r : (2 : ℝ) ≤ (Ω'.card : ℝ) := by
    have hm8 : (1 : ℝ) ≤ (m : ℝ) / 8 := by
      have hm_r : (8 : ℝ) ≤ m := by exact_mod_cast hm
      linarith
    have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) / 8) := by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm8
    exact hpow.trans hcard
  have h2_le : 2 ≤ Ω'.card := by exact_mod_cast h2_le_r
  refine ⟨Ω'.card, ω, h2_le, hcard, hinj, fun j ↦ hwt _ (e j).property, fun j k hjk ↦ ?_⟩
  exact hdist _ (e j).property _ (e k).property (fun heq ↦ hjk (hinj heq))

/-- **Indexed binary Gilbert–Varshamov bound at relative distance $1/16$**: weakening of
`InformationTheory.exists_binary_gilbert_varshamov_indexed` replacing `m / 8` with `m / 16` in the
Hamming weight and distance lower bounds. -/
theorem exists_binary_gilbert_varshamov_indexed_sixteenth {α : Type*} [Fintype α] [Zero α]
    [DecidableEq α] (hα : Fintype.card α = 2) {m : ℕ} (hm : 8 ≤ m) :
    ∃ (M : ℕ) (ω : Fin M → (Fin m → α)),
      2 ≤ M ∧ (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (M : ℝ) ∧ Function.Injective ω ∧
      (∀ j, (m : ℝ) / 16 ≤ (hammingNorm (ω j) : ℝ)) ∧
      (∀ j k, j ≠ k → (m : ℝ) / 16 ≤ (hammingDist (ω j) (ω k) : ℝ)) := by
  obtain ⟨M, ω, hM2, hMcard, hinj, hwt, hdist⟩ :=
    exists_binary_gilbert_varshamov_indexed hα hm
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  refine ⟨M, ω, hM2, hMcard, hinj, fun j ↦ ?_, fun j k hjk ↦ ?_⟩
  · linarith [hwt j]
  · linarith [hdist j k hjk]

/-- Specialization of `InformationTheory.exists_binary_gilbert_varshamov_finset` to
`Fin m → ZMod 2`. -/
theorem exists_binary_gilbert_varshamov_finset_zmod_two {m : ℕ} (hm : 8 ≤ m) :
    ∃ Ω' : Finset (Fin m → ZMod 2),
      (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (Ω'.card : ℝ) ∧
      (∀ ω ∈ Ω', (m : ℝ) / 8 ≤ (hammingNorm ω : ℝ)) ∧
      (∀ ω ∈ Ω', ∀ ω' ∈ Ω', ω ≠ ω' → (m : ℝ) / 8 ≤ (hammingDist ω ω' : ℝ)) :=
  exists_binary_gilbert_varshamov_finset (ZMod.card 2) hm

/-- Specialization of `InformationTheory.exists_binary_gilbert_varshamov_finset_sixteenth` to
`Fin m → ZMod 2`. -/
theorem exists_binary_gilbert_varshamov_finset_zmod_two_sixteenth {m : ℕ} (hm : 8 ≤ m) :
    ∃ Ω' : Finset (Fin m → ZMod 2),
      (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (Ω'.card : ℝ) ∧
      (∀ ω ∈ Ω', (m : ℝ) / 16 ≤ (hammingNorm ω : ℝ)) ∧
      (∀ ω ∈ Ω', ∀ ω' ∈ Ω', ω ≠ ω' → (m : ℝ) / 16 ≤ (hammingDist ω ω' : ℝ)) :=
  exists_binary_gilbert_varshamov_finset_sixteenth (ZMod.card 2) hm

/-- Specialization of `InformationTheory.exists_binary_gilbert_varshamov_indexed` to
`Fin m → ZMod 2`. -/
theorem exists_binary_gilbert_varshamov_indexed_zmod_two {m : ℕ} (hm : 8 ≤ m) :
    ∃ (M : ℕ) (ω : Fin M → (Fin m → ZMod 2)),
      2 ≤ M ∧ (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (M : ℝ) ∧ Function.Injective ω ∧
      (∀ j, (m : ℝ) / 8 ≤ (hammingNorm (ω j) : ℝ)) ∧
      (∀ j k, j ≠ k → (m : ℝ) / 8 ≤ (hammingDist (ω j) (ω k) : ℝ)) :=
  exists_binary_gilbert_varshamov_indexed (ZMod.card 2) hm

/-- Specialization of `InformationTheory.exists_binary_gilbert_varshamov_indexed_sixteenth` to
`Fin m → ZMod 2`. -/
theorem exists_binary_gilbert_varshamov_indexed_zmod_two_sixteenth {m : ℕ} (hm : 8 ≤ m) :
    ∃ (M : ℕ) (ω : Fin M → (Fin m → ZMod 2)),
      2 ≤ M ∧ (2 : ℝ) ^ ((m : ℝ) / 8) ≤ (M : ℝ) ∧ Function.Injective ω ∧
      (∀ j, (m : ℝ) / 16 ≤ (hammingNorm (ω j) : ℝ)) ∧
      (∀ j k, j ≠ k → (m : ℝ) / 16 ≤ (hammingDist (ω j) (ω k) : ℝ)) :=
  exists_binary_gilbert_varshamov_indexed_sixteenth (ZMod.card 2) hm

end BinaryGilbertVarshamov

/-! ### Concrete $m = 8$ witness and $m = 1$ sharpness counterexample -/

section Witnesses

/-- **Concrete `m = 8` positive witness**: in `Fin 8 → ZMod 2`, the explicit two-word set
`{Pi.single 0 1, Pi.single 1 1}` satisfies the binary Gilbert–Varshamov cardinality bound `≥ 2`,
Hamming-weight bound `≥ 8 / 8 = 1`, and pairwise Hamming-distance bound `≥ 8 / 8 = 1`. -/
theorem binary_gilbert_varshamov_witness_eight :
    let Ω' : Finset (Fin 8 → ZMod 2) := {Pi.single (0 : Fin 8) 1, Pi.single (1 : Fin 8) 1}
    (2 : ℝ) ^ ((8 : ℝ) / 8) ≤ (Ω'.card : ℝ) ∧
      (∀ ω ∈ Ω', (8 : ℝ) / 8 ≤ (hammingNorm ω : ℝ)) ∧
      (∀ ω ∈ Ω', ∀ ω' ∈ Ω', ω ≠ ω' → (8 : ℝ) / 8 ≤ (hammingDist ω ω' : ℝ)) := by
  intro Ω'
  have hne : (Pi.single (0 : Fin 8) (1 : ZMod 2) : Fin 8 → ZMod 2) ≠ Pi.single 1 1 := by
    intro h
    have h0 := congrFun h 0
    simp at h0
  have hcard : Ω'.card = 2 := Finset.card_pair hne
  have hpow : (2 : ℝ) ^ ((8 : ℝ) / 8) = 2 := by norm_num
  have hnorm : ∀ i : Fin 8,
      (1 : ℕ) ≤ hammingNorm (Pi.single i (1 : ZMod 2) : Fin 8 → ZMod 2) := fun i ↦
    hammingNorm_pos_iff.mpr fun h0 ↦ by
      have hi := congrFun h0 i
      simp at hi
  refine ⟨?_, fun ω hω ↦ ?_, fun ω hω ω' hω' hne_pair ↦ ?_⟩
  · rw [hpow, hcard]
    norm_num
  · simp only [Ω', Finset.mem_insert, Finset.mem_singleton] at hω
    rcases hω with rfl | rfl
    · exact (by norm_num : (8 : ℝ) / 8 ≤ 1).trans (by exact_mod_cast hnorm 0)
    · exact (by norm_num : (8 : ℝ) / 8 ≤ 1).trans (by exact_mod_cast hnorm 1)
  · have h1 : 1 ≤ hammingDist ω ω' := hammingDist_pos.mpr hne_pair
    have h1_r : (1 : ℝ) ≤ (hammingDist ω ω' : ℝ) := by exact_mod_cast h1
    linarith

/-- **Sharpness counterexample at `m = 1`**: in `Fin 1 → ZMod 2`, no code `Ω'` satisfies both
`2 ^ (1 / 8) ≤ |Ω'|` and `wt_H(ω) ≥ 1 / 16` for all `ω ∈ Ω'`, because `2 ^ (1 / 8) > 1` forces
`|Ω'| ≥ 2` while `Fin 1 → ZMod 2` contains only `2 ^ 1 - 1 = 1` nonzero vector. -/
theorem not_exists_binary_gilbert_varshamov_finset_one :
    ¬ ∃ Ω' : Finset (Fin 1 → ZMod 2),
      (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ (Ω'.card : ℝ) ∧
      ∀ ω ∈ Ω', (1 : ℝ) / 16 ≤ (hammingNorm ω : ℝ) := by
  rintro ⟨Ω', hcard, hwt⟩
  have h1_lt : (1 : ℝ) < (2 : ℝ) ^ ((1 : ℝ) / 8) :=
    Real.one_lt_rpow (by norm_num) (by norm_num)
  have hcard_ge2 : 2 ≤ Ω'.card := by
    have h1_lt_card : (1 : ℝ) < (Ω'.card : ℝ) := h1_lt.trans_le hcard
    have h1_lt_nat : 1 < Ω'.card := by exact_mod_cast h1_lt_card
    omega
  have hsub : Ω' ⊆ Finset.univ.erase (0 : Fin 1 → ZMod 2) := by
    intro ω hω
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ ω⟩
    intro h0
    have hwt_pos : (0 : ℝ) < (hammingNorm ω : ℝ) := by linarith [hwt ω hω]
    rw [h0, hammingNorm_zero, Nat.cast_zero] at hwt_pos
    exact lt_irrefl 0 hwt_pos
  have hcard_le1 : Ω'.card ≤ 1 := by
    refine (Finset.card_le_card hsub).trans_eq ?_
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_pi]
    simp
  omega

end Witnesses

end InformationTheory

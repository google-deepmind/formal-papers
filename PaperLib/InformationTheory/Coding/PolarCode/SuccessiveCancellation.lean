/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.Coding.PolarCode.ChannelUpgrading

import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Successive-Cancellation Polar Decoding and Block Error Bound

This module formalizes Arıkan's successive-cancellation (SC) polar decoder, the genie-aided
single-bit error reduction, the Bhattacharyya upper bound on average block decoding error
probability over frozen-bit assignments, and a concrete non-vacuity witness on the binary
symmetric channel, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `InformationTheory.polarSCBitDecision`: single-bit maximum-likelihood decision rule at synthetic
  subchannel index `i : Fin (2 ^ n)`.
* `InformationTheory.polarChannelSCDecodePrefix`, `InformationTheory.polarChannelSCDecode`:
  sequential prefix recursion and full-block successive-cancellation polar decoder.
* `InformationTheory.polarMergeBits`, `InformationTheory.polarMergeBitsEquiv`: merging and
  bijective decomposition of a binary word along active indices `A : Finset (Fin N)` and their
  frozen complement.
* `InformationTheory.polarSCBlockCode`: deterministic `(2^n, 2^|A|)` polar block code built on
  `polarEncodeEquiv` and `polarChannelSCDecode`.

## Main results

* `InformationTheory.polarChannelSCDecode_eq_frozen_of_notMem`,
  `InformationTheory.polarChannelSCDecode_eq_decision_of_mem`: coordinate evaluation of the
  successive-cancellation decoder on frozen and active indices.
* `InformationTheory.polarChannelSCDecode_ne_imp_exists_genie_error`: genie-aided reduction from
  any SC decoding failure to a first active-coordinate single-bit error.
* `InformationTheory.geniePolarSCError_prob_le_bhattacharyya`: Bhattacharyya upper bound
  `(1 / 2) * bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1` on each genie-aided error
  probability.
* `InformationTheory.mean_avgBlockError_polarSCBlockCode_le`,
  `InformationTheory.exists_polarSCBlockCode_avgBlockError_le`: Arıkan's ensemble average and
  deterministic `(2^n, 2^|A|)` block error upper bound
  `(1 / 2) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1`.
* `InformationTheory.exists_binarySymmetricChannel_sc_blockCode_witness`: concrete non-vacuity
  witness on `BSC(1/4)` at polarization depth `n = 1` and active set `A = {1}`.

## References

* E. Arıkan, *Channel Polarization: A Method for Constructing Capacity-Achieving Codes for
  Symmetric Binary-Input Memoryless Channels*, IEEE Trans. Inform. Theory 55 (2009), no. 7,
  3051–3073. `doi:10.1109/tit.2009.2021379`.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed., Wiley-Interscience,
  Hoboken, NJ, 2006. `doi:10.1002/047174882x`.
* T. Richardson and R. Urbanke, *Modern Coding Theory*, Cambridge University Press, 2008.
  `doi:10.1017/cbo9780511791338`.
* Jincheng Dai, Jinnan Piao, Kai Niu, *Progressive Rate-Filling: A Framework for Agile
  Construction of Multilevel Polar-Coded Modulation*, arXiv:2011.10308 (2020) (source licensed
  under CC BY 4.0).

## Tags

polar codes, successive-cancellation decoding, Bhattacharyya bound, channel polarization
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace InformationTheory

/-! ### 1. Successive-cancellation decision rule and sequential decoder -/

/-- Single-bit maximum-likelihood decision rule for Arıkan's successive-cancellation decoder at
synthetic subchannel index `i : Fin (2 ^ n)`, given received channel output `z : Fin (2 ^ n) → Z`
and previously decoded prefix bits `uPre : Fin i.val → ZMod 2`. Returns `0` when
$V_{2^n}^{(i)}(z, u_{<i} \mid 0) \ge V_{2^n}^{(i)}(z, u_{<i} \mid 1)$ and `1` otherwise. -/
def polarSCBitDecision {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (i : Fin (2 ^ n)) (z : Fin (2 ^ n) → Z) (uPre : Fin i.val → ZMod 2) : ZMod 2 :=
  if (polarizedSubchannel V n i 1 (z, uPre)).toReal ≤
      (polarizedSubchannel V n i 0 (z, uPre)).toReal then 0 else 1

/-- Definitional unfolding of `InformationTheory.polarSCBitDecision`. -/
theorem polarSCBitDecision_def {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (i : Fin (2 ^ n)) (z : Fin (2 ^ n) → Z) (uPre : Fin i.val → ZMod 2) :
    polarSCBitDecision V n i z uPre =
      if (polarizedSubchannel V n i 1 (z, uPre)).toReal ≤
          (polarizedSubchannel V n i 0 (z, uPre)).toReal then 0 else 1 := (rfl)

/-- Prefix recursion for Arıkan's successive-cancellation polar decoder: given active information
index set `A : Finset (Fin (2 ^ n))`, frozen bit assignment `frozen : Fin (2 ^ n) → ZMod 2`, and
received channel output `z : Fin (2 ^ n) → Z`, computes the first `k` decoded bits
`Fin k → ZMod 2` sequentially. -/
def polarChannelSCDecodePrefix {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2)
    (z : Fin (2 ^ n) → Z) : (k : ℕ) → (Fin k → ZMod 2)
  | 0 => fun j ↦ Fin.elim0 j
  | k + 1 => fun j ↦
      if hj : j.val < k then
        polarChannelSCDecodePrefix V n A frozen z k ⟨j.val, hj⟩
      else if hk : k < 2 ^ n then
        if (⟨k, hk⟩ : Fin (2 ^ n)) ∈ A then
          polarSCBitDecision V n ⟨k, hk⟩ z (polarChannelSCDecodePrefix V n A frozen z k)
        else
          frozen ⟨k, hk⟩
      else
        0

end InformationTheory

section

open InformationTheory

namespace PaperLib.InformationTheory

/-- Zero-length base evaluation of `InformationTheory.polarChannelSCDecodePrefix`. -/
theorem polarChannelSCDecodePrefix_zero {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2)
    (z : Fin (2 ^ n) → Z) (j : Fin 0) :
    polarChannelSCDecodePrefix V n A frozen z 0 j = Fin.elim0 j := (rfl)

/-- Recursive step evaluation of `InformationTheory.polarChannelSCDecodePrefix`. -/
theorem polarChannelSCDecodePrefix_succ {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2)
    (z : Fin (2 ^ n) → Z) (k : ℕ) (j : Fin (k + 1)) :
    polarChannelSCDecodePrefix V n A frozen z (k + 1) j =
      if hj : j.val < k then
        polarChannelSCDecodePrefix V n A frozen z k ⟨j.val, hj⟩
      else if hk : k < 2 ^ n then
        if (⟨k, hk⟩ : Fin (2 ^ n)) ∈ A then
          polarSCBitDecision V n ⟨k, hk⟩ z (polarChannelSCDecodePrefix V n A frozen z k)
        else
          frozen ⟨k, hk⟩
      else
        0 := (rfl)

end PaperLib.InformationTheory

end

namespace InformationTheory

/-- Prefix consistency of `polarChannelSCDecodePrefix`: for `k ≤ m` and `j : Fin m` with
`j.val < k`, coordinate `j` of `polarChannelSCDecodePrefix V n A frozen z m` agrees with coordinate
`⟨j.val, hj⟩` of `polarChannelSCDecodePrefix V n A frozen z k`. -/
theorem polarChannelSCDecodePrefix_lt {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2) (z : Fin (2 ^ n) → Z)
    {k m : ℕ} (hkm : k ≤ m) (j : Fin m) (hj : j.val < k) :
    polarChannelSCDecodePrefix V n A frozen z m j =
      polarChannelSCDecodePrefix V n A frozen z k ⟨j.val, hj⟩ := by
  induction m with
  | zero => omega
  | succ m ih =>
      rcases eq_or_lt_of_le hkm with rfl | hlt
      · rfl
      · have hjm : j.val < m := by omega
        rw [PaperLib.InformationTheory.polarChannelSCDecodePrefix_succ, dite_eq_left hjm]
        exact ih (Nat.le_of_lt_succ hlt) ⟨j.val, hjm⟩ hj

/-- Full-block successive-cancellation polar decoder `Fin (2 ^ n) → ZMod 2` for active information
index set `A : Finset (Fin (2 ^ n))` and frozen bit vector `frozen : Fin (2 ^ n) → ZMod 2`. -/
def polarChannelSCDecode {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2)
    (z : Fin (2 ^ n) → Z) : Fin (2 ^ n) → ZMod 2 :=
  fun i ↦ polarChannelSCDecodePrefix V n A frozen z (2 ^ n) i

/-- Definitional unfolding of `InformationTheory.polarChannelSCDecode`. -/
theorem polarChannelSCDecode_def {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2)
    (z : Fin (2 ^ n) → Z) (i : Fin (2 ^ n)) :
    polarChannelSCDecode V n A frozen z i = polarChannelSCDecodePrefix V n A frozen z (2 ^ n) i :=
  (rfl)

private theorem polarChannelSCDecode_eq_step {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2)
    (z : Fin (2 ^ n) → Z) (i : Fin (2 ^ n)) :
    polarChannelSCDecode V n A frozen z i =
      if i ∈ A then
        polarSCBitDecision V n i z (polarChannelSCDecodePrefix V n A frozen z i.val)
      else
        frozen i := by
  rw [polarChannelSCDecode_def,
    polarChannelSCDecodePrefix_lt V n A frozen z (Nat.succ_le_of_lt i.isLt) i
      (Nat.lt_succ_self i.val)]
  simp only [PaperLib.InformationTheory.polarChannelSCDecodePrefix_succ,
    dite_eq_right (Nat.lt_irrefl i.val), dite_eq_left i.isLt, Fin.eta]

/-- On any frozen coordinate `i ∉ A`, the successive-cancellation polar decoder outputs the
frozen bit `frozen i`. -/
theorem polarChannelSCDecode_eq_frozen_of_notMem {Z : Type*} (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2)
    (z : Fin (2 ^ n) → Z) {i : Fin (2 ^ n)} (hi : i ∉ A) :
    polarChannelSCDecode V n A frozen z i = frozen i := by
  rw [polarChannelSCDecode_eq_step]
  exact ite_eq_right hi

/-- On any active information coordinate `i ∈ A`, the successive-cancellation polar decoder
outputs the single-bit ML decision using its previously decoded prefix bits. -/
theorem polarChannelSCDecode_eq_decision_of_mem {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2)
    (z : Fin (2 ^ n) → Z) {i : Fin (2 ^ n)} (hi : i ∈ A) :
    polarChannelSCDecode V n A frozen z i =
      polarSCBitDecision V n i z
        (fun j : Fin i.val ↦ polarChannelSCDecode V n A frozen z ⟨j.val,
          lt_trans j.isLt i.isLt⟩) := by
  rw [polarChannelSCDecode_eq_step, ite_eq_left hi]
  congr 1
  funext j
  rw [polarChannelSCDecode_def]
  exact (polarChannelSCDecodePrefix_lt V n A frozen z (le_of_lt i.isLt)
    ⟨j.val, lt_trans j.isLt i.isLt⟩ j.isLt).symm

/-! ### 2. Genie-aided reduction and Bhattacharyya single-bit error bound -/

/-- If `u : Fin (2 ^ n) → ZMod 2` matches `frozen` outside `A` and the successive-cancellation
decoder fails (`polarChannelSCDecode V n A frozen z ≠ u`), then at the first coordinate where
decoding errs, `i ∈ A` and the genie-aided single-bit ML decision given the true prefix `u_{<i}`
errs. -/
theorem polarChannelSCDecode_ne_imp_exists_genie_error {Z : Type*} (V : DiscreteChannel (ZMod 2) Z)
    (n : ℕ) (A : Finset (Fin (2 ^ n))) (frozen : Fin (2 ^ n) → ZMod 2)
    (z : Fin (2 ^ n) → Z) (u : Fin (2 ^ n) → ZMod 2)
    (hfrozen : ∀ i ∉ A, u i = frozen i) (hne : polarChannelSCDecode V n A frozen z ≠ u) :
    ∃ i ∈ A, polarSCBitDecision V n i z
      (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u i := by
  let S : Finset (Fin (2 ^ n)) :=
    Finset.univ.filter fun k : Fin (2 ^ n) ↦ polarChannelSCDecode V n A frozen z k ≠ u k
  have hS : S.Nonempty := by
    rw [Function.ne_iff] at hne
    rcases hne with ⟨k, hk⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩⟩
  let i : Fin (2 ^ n) := S.min' hS
  have hiNe : polarChannelSCDecode V n A frozen z i ≠ u i :=
    (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
  have hiA : i ∈ A := by
    by_contra hiNotA
    exact hiNe ((polarChannelSCDecode_eq_frozen_of_notMem V n A frozen z hiNotA).trans
      (hfrozen i hiNotA).symm)
  refine ⟨i, hiA, ?_⟩
  have hpre :
      (fun j : Fin i.val ↦ polarChannelSCDecode V n A frozen z ⟨j.val, lt_trans j.isLt i.isLt⟩) =
        (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) := by
    funext j
    let j' : Fin (2 ^ n) := ⟨j.val, lt_trans j.isLt i.isLt⟩
    by_contra hjeq
    exact Nat.not_lt_of_ge (Finset.min'_le S j' (Finset.mem_filter.mpr ⟨Finset.mem_univ j', hjeq⟩))
      j.isLt
  rw [← hpre, ← polarChannelSCDecode_eq_decision_of_mem V n A frozen z hiA]
  exact hiNe

private theorem sum_zmod2_eq_add {M : Type*} [AddCommMonoid M] (f : ZMod 2 → M) :
    ∑ u : ZMod 2, f u = f 0 + f 1 := by
  rw [← (ZMod.finEquiv 2).toEquiv.sum_comp, Fin.sum_univ_two]
  rfl

private theorem sum_uSuf_dmcExtend_eq {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (i : Fin (2 ^ n)) (uPre : Fin i.val → ZMod 2) (ui : ZMod 2) (z : Fin (2 ^ n) → Z) :
    ∑ uSuf : Fin (2 ^ n - (i.val + 1)) → ZMod 2,
        (dmcExtend (2 ^ n) V (polarEncodeEquiv n (assemblePolarInput i uPre ui uSuf)) z).toReal =
      (2 : ℝ) ^ (2 ^ n - 1) * (polarizedSubchannel V n i ui (z, uPre)).toReal := by
  rw [toReal_polarizedSubchannel_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun uSuf _ ↦ ?_
  rw [dmcExtend_apply, PMF.pi_apply, ENNReal.toReal_prod, polarEncodeEquiv_apply, ← mul_assoc,
    one_div, mul_inv_cancel₀ (pow_ne_zero _ (by norm_num)), one_mul]

private theorem sum_zmod2_bitDecision_error {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (i : Fin (2 ^ n)) (z : Fin (2 ^ n) → Z) (uPre : Fin i.val → ZMod 2) :
    (∑ ui : ZMod 2,
        (polarizedSubchannel V n i ui (z, uPre)).toReal *
          (if polarSCBitDecision V n i z uPre ≠ ui then (1 : ℝ) else 0)) ≤
      Real.sqrt
        ((polarizedSubchannel V n i 0 (z, uPre)).toReal *
          (polarizedSubchannel V n i 1 (z, uPre)).toReal) := by
  set p0 : ℝ := (polarizedSubchannel V n i 0 (z, uPre)).toReal
  set p1 : ℝ := (polarizedSubchannel V n i 1 (z, uPre)).toReal
  have hp0 : 0 ≤ p0 := ENNReal.toReal_nonneg
  have hp1 : 0 ≤ p1 := ENNReal.toReal_nonneg
  have hsum :
      (∑ ui : ZMod 2,
          (polarizedSubchannel V n i ui (z, uPre)).toReal *
            (if polarSCBitDecision V n i z uPre ≠ ui then (1 : ℝ) else 0)) =
        min p0 p1 := by
    rw [sum_zmod2_eq_add, polarSCBitDecision_def]
    by_cases hle : p1 ≤ p0
    · simp [p0, p1, hle]
    · simp [p0, p1, hle, min_eq_left (lt_of_not_ge hle).le]
  rw [hsum]
  refine Real.le_sqrt_of_sq_le ?_
  rw [sq]
  exact mul_le_mul (min_le_left p0 p1) (min_le_right p0 p1) (le_min hp0 hp1) hp0

/-- Arıkan's genie-aided single-bit error bound: under uniformly distributed
`u : Fin (2 ^ n) → ZMod 2`, the error probability of the single-bit ML decision rule on synthetic
subchannel `i` given the true prefix `u_{<i}` is at most
`(1 / 2) * bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1`. -/
theorem geniePolarSCError_prob_le_bhattacharyya {Z : Type*} [Fintype Z]
    (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (i : Fin (2 ^ n)) :
    (1 / (2 : ℝ) ^ (2 ^ n)) *
        ∑ u : Fin (2 ^ n) → ZMod 2, ∑ z : Fin (2 ^ n) → Z,
          (dmcExtend (2 ^ n) V (polarEncodeEquiv n u) z).toReal *
            (if polarSCBitDecision V n i z
                (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u i then 1 else 0) ≤
      (1 / 2 : ℝ) * bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1 := by
  -- Step 1: Decompose `u` into prefix `uPre`, target bit `ui`, and suffix `uSuf`.
  rw [← (assemblePolarInputEquiv (2 ^ n) i).sum_comp]
  simp_rw [Fintype.sum_prod_type, assemblePolarInputEquiv_apply]
  have hprefix_eq :
      ∀ (uPre : Fin i.val → ZMod 2) (ui : ZMod 2)
        (uSuf : Fin (2 ^ n - (i.val + 1)) → ZMod 2),
        (fun j : Fin i.val ↦
            assemblePolarInput i uPre ui uSuf ⟨j.val, lt_trans j.isLt i.isLt⟩) = uPre := by
    intro uPre ui uSuf
    funext j
    exact assemblePolarInput_apply_lt i uPre ui uSuf ⟨j.val, lt_trans j.isLt i.isLt⟩ j.isLt
  simp_rw [hprefix_eq, assemblePolarInput_apply_eq i _ _ _ i rfl]
  -- Step 2: Marginalize over `uSuf` to express the average in terms of `polarizedSubchannel V n i`.
  have hinner :
      ∀ (uPre : Fin i.val → ZMod 2) (ui : ZMod 2),
        (∑ uSuf : Fin (2 ^ n - (i.val + 1)) → ZMod 2,
            ∑ z : Fin (2 ^ n) → Z,
              (dmcExtend (2 ^ n) V
                (polarEncodeEquiv n (assemblePolarInput i uPre ui uSuf)) z).toReal *
                (if polarSCBitDecision V n i z uPre ≠ ui then (1 : ℝ) else 0)) =
          (2 : ℝ) ^ (2 ^ n - 1) *
            ∑ z : Fin (2 ^ n) → Z,
              (polarizedSubchannel V n i ui (z, uPre)).toReal *
                (if polarSCBitDecision V n i z uPre ≠ ui then (1 : ℝ) else 0) := by
    intro uPre ui
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, sum_uSuf_dmcExtend_eq, mul_assoc, ← Finset.mul_sum]
  simp_rw [hinner, ← Finset.mul_sum]
  have hpow : (1 / (2 : ℝ) ^ (2 ^ n)) * (2 : ℝ) ^ (2 ^ n - 1) = 1 / 2 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have hsplit : (2 : ℝ) ^ (2 ^ n) = (2 : ℝ) * (2 : ℝ) ^ (2 ^ n - 1) := by
      conv_lhs => rw [show 2 ^ n = 1 + (2 ^ n - 1) by omega, pow_add, pow_one]
    rw [hsplit]
    field_simp
  rw [← mul_assoc, hpow, bhattacharyyaCoeff_def, Fintype.sum_prod_type]
  -- Step 3: Bound the binary ML error indicator sum `min p0 p1` by `√(p0 * p1)`.
  refine mul_le_mul_of_nonneg_left (a := (1 / 2 : ℝ)) ?_ (by norm_num)
  calc
    (∑ uPre : Fin i.val → ZMod 2, ∑ ui : ZMod 2, ∑ z : Fin (2 ^ n) → Z,
        (polarizedSubchannel V n i ui (z, uPre)).toReal *
          (if polarSCBitDecision V n i z uPre ≠ ui then (1 : ℝ) else 0))
      = ∑ uPre : Fin i.val → ZMod 2, ∑ z : Fin (2 ^ n) → Z, ∑ ui : ZMod 2,
          (polarizedSubchannel V n i ui (z, uPre)).toReal *
            (if polarSCBitDecision V n i z uPre ≠ ui then (1 : ℝ) else 0) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    _ ≤ ∑ uPre : Fin i.val → ZMod 2, ∑ z : Fin (2 ^ n) → Z,
          Real.sqrt
            ((polarizedSubchannel V n i 0 (z, uPre)).toReal *
              (polarizedSubchannel V n i 1 (z, uPre)).toReal) :=
        Finset.sum_le_sum fun uPre _ ↦ Finset.sum_le_sum fun z _ ↦
          sum_zmod2_bitDecision_error V n i z uPre
    _ = ∑ z : Fin (2 ^ n) → Z, ∑ uPre : Fin i.val → ZMod 2,
          Real.sqrt
            ((polarizedSubchannel V n i 0 (z, uPre)).toReal *
              (polarizedSubchannel V n i 1 (z, uPre)).toReal) :=
        Finset.sum_comm

/-! ### 3. Polar block code and average block error bound -/

/-- Combine information bits `msg : A → ZMod 2` on `A : Finset (Fin N)` and frozen bits
`frozen : {j : Fin N // j ∉ A} → ZMod 2` on the complement into a full input word
`Fin N → ZMod 2`. -/
def polarMergeBits {N : ℕ} (A : Finset (Fin N)) (msg : A → ZMod 2)
    (frozen : {j : Fin N // j ∉ A} → ZMod 2) : Fin N → ZMod 2 :=
  fun j ↦ if h : j ∈ A then msg ⟨j, h⟩ else frozen ⟨j, h⟩

/-- Definitional unfolding of `InformationTheory.polarMergeBits`. -/
theorem polarMergeBits_def {N : ℕ} (A : Finset (Fin N)) (msg : A → ZMod 2)
    (frozen : {j : Fin N // j ∉ A} → ZMod 2) (j : Fin N) :
    polarMergeBits A msg frozen j =
      if h : j ∈ A then msg ⟨j, h⟩ else frozen ⟨j, h⟩ := (rfl)

/-- Coordinate evaluation of `polarMergeBits` on an information index `j ∈ A`. -/
@[simp]
theorem polarMergeBits_mem {N : ℕ} (A : Finset (Fin N)) (msg : A → ZMod 2)
    (frozen : {j : Fin N // j ∉ A} → ZMod 2) {j : Fin N} (hj : j ∈ A) :
    polarMergeBits A msg frozen j = msg ⟨j, hj⟩ :=
  dite_eq_left hj

/-- Coordinate evaluation of `polarMergeBits` on a frozen index `j ∉ A`. -/
@[simp]
theorem polarMergeBits_notMem {N : ℕ} (A : Finset (Fin N)) (msg : A → ZMod 2)
    (frozen : {j : Fin N // j ∉ A} → ZMod 2) {j : Fin N} (hj : j ∉ A) :
    polarMergeBits A msg frozen j = frozen ⟨j, hj⟩ :=
  dite_eq_right hj

/-- Equivalence decomposing a binary word `Fin N → ZMod 2` into its restriction to
`A : Finset (Fin N)` and its restriction to `{j : Fin N // j ∉ A}`. -/
def polarMergeBitsEquiv (N : ℕ) (A : Finset (Fin N)) :
    ((A → ZMod 2) × ({j : Fin N // j ∉ A} → ZMod 2)) ≃ (Fin N → ZMod 2) where
  toFun p := polarMergeBits A p.1 p.2
  invFun u := (fun j ↦ u j.val, fun j ↦ u j.val)
  left_inv := fun ⟨msg, frozen⟩ ↦
    Prod.ext (funext fun j ↦ polarMergeBits_mem A msg frozen j.property)
      (funext fun j ↦ polarMergeBits_notMem A msg frozen j.property)
  right_inv u := funext fun j ↦ by
    by_cases hj : j ∈ A
    · exact polarMergeBits_mem A _ _ hj
    · exact polarMergeBits_notMem A _ _ hj

/-- Evaluation of `polarMergeBitsEquiv N A`. -/
@[simp]
theorem polarMergeBitsEquiv_apply (N : ℕ) (A : Finset (Fin N))
    (p : (A → ZMod 2) × ({j : Fin N // j ∉ A} → ZMod 2)) :
    polarMergeBitsEquiv N A p = polarMergeBits A p.1 p.2 := (rfl)

end InformationTheory

section

open InformationTheory

namespace PaperLib.InformationTheory

/-- Inverse evaluation of `polarMergeBitsEquiv N A`. -/
theorem polarMergeBitsEquiv_symm_apply (N : ℕ) (A : Finset (Fin N)) (u : Fin N → ZMod 2) :
    (polarMergeBitsEquiv N A).symm u = (fun j ↦ u j.val, fun j ↦ u j.val) := (rfl)

end PaperLib.InformationTheory

end

namespace InformationTheory

private def polarMsgEquiv {N : ℕ} (A : Finset (Fin N)) :
    (A → ZMod 2) ≃ Fin (2 ^ A.card) :=
  Fintype.equivFinOfCardEq (by simp : Fintype.card (A → ZMod 2) = 2 ^ A.card)

private def polarExtendFrozen {N : ℕ} (A : Finset (Fin N))
    (frozen : {j : Fin N // j ∉ A} → ZMod 2) : Fin N → ZMod 2 :=
  fun j ↦ if h : j ∈ A then 0 else frozen ⟨j, h⟩

/-- Deterministic `(2^n, 2^|A|)` polar block code for channel `V`, active information index set
`A : Finset (Fin (2 ^ n))`, and frozen-bit vector `frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2`,
using Arıkan's polar encoder `polarEncodeEquiv n` and successive-cancellation decoder
`polarChannelSCDecode`. -/
def polarSCBlockCode {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2) :
    ChannelBlockCode (ZMod 2) Z (2 ^ n) (2 ^ A.card) where
  encoder m := polarEncodeEquiv n (polarMergeBits A ((polarMsgEquiv A).symm m) frozen)
  decoder z :=
    polarMsgEquiv A (fun j : A ↦ polarChannelSCDecode V n A (polarExtendFrozen A frozen) z j.val)

private theorem polarSCBlockCode_indicator_le {Z : Type*} (V : DiscreteChannel (ZMod 2) Z) (n : ℕ)
    (A : Finset (Fin (2 ^ n))) (msg : A → ZMod 2)
    (frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2) (z : Fin (2 ^ n) → Z) :
    (if (polarSCBlockCode V n A frozen).decoder z ≠ polarMsgEquiv A msg then (1 : ℝ) else 0) ≤
      ∑ i ∈ A,
        if polarSCBitDecision V n i z
            (fun j : Fin i.val ↦
              polarMergeBits A msg frozen ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠
            polarMergeBits A msg frozen i then 1 else 0 := by
  by_cases hdec : (polarSCBlockCode V n A frozen).decoder z = polarMsgEquiv A msg
  · simp only [hdec, ne_eq, not_true_eq_false, ↓reduceIte]
    exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num
  · simp only [hdec, ne_eq, not_false_eq_true, ↓reduceIte]
    have hne_u :
        polarChannelSCDecode V n A (polarExtendFrozen A frozen) z ≠
          polarMergeBits A msg frozen := by
      intro heq
      apply hdec
      dsimp [polarSCBlockCode]
      congr 1
      funext j
      rw [congrFun heq j.val, polarMergeBits_mem A msg frozen j.property]
    have hfrozen_u : ∀ i ∉ A, polarMergeBits A msg frozen i = polarExtendFrozen A frozen i :=
      fun i hi ↦ by rw [polarMergeBits_notMem A msg frozen hi]; simp [polarExtendFrozen, hi]
    rcases polarChannelSCDecode_ne_imp_exists_genie_error V n A (polarExtendFrozen A frozen) z
      (polarMergeBits A msg frozen) hfrozen_u hne_u with ⟨i₀, hi₀A, hi₀_err⟩
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun i ↦
        if polarSCBitDecision V n i z
            (fun j : Fin i.val ↦
              polarMergeBits A msg frozen ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠
            polarMergeBits A msg frozen i then (1 : ℝ) else 0)
      (fun _ _ ↦ by split_ifs <;> norm_num) hi₀A)
    exact (ite_eq_left hi₀_err).symm.le

/-- Averaged over all `2^(2^n - |A|)` frozen-bit assignments, the average block decoding error
probability of `polarSCBlockCode V n A frozen` is bounded above by
`(1 / 2) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1`. -/
theorem mean_avgBlockError_polarSCBlockCode_le {Z : Type*} [Fintype Z]
    (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (A : Finset (Fin (2 ^ n))) :
    (1 / (2 : ℝ) ^ (2 ^ n - A.card)) *
        ∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
          avgBlockError V (polarSCBlockCode V n A frozen) ≤
      (1 / 2 : ℝ) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1 := by
  -- Step 1: Expand the uniform average over frozen vectors and messages to `(1 / 2^(2^n)) * ∑`.
  have hcardA : A.card ≤ 2 ^ n := by simpa using Finset.card_le_univ A
  have hpow_comb :
      (1 / (2 : ℝ) ^ (2 ^ n - A.card)) * ((1 : ℝ) / (2 : ℝ) ^ A.card) = 1 / (2 : ℝ) ^ (2 ^ n) := by
    have hsplit : (2 : ℝ) ^ (2 ^ n) = (2 : ℝ) ^ (2 ^ n - A.card) * (2 : ℝ) ^ A.card := by
      conv_lhs => rw [show 2 ^ n = (2 ^ n - A.card) + A.card by omega, pow_add]
    rw [hsplit]
    field_simp
  have hrew :
      (1 / (2 : ℝ) ^ (2 ^ n - A.card)) *
          ∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
            avgBlockError V (polarSCBlockCode V n A frozen) =
        (1 / (2 : ℝ) ^ (2 ^ n)) *
          ∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
            ∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ n) → Z,
              (dmcExtend (2 ^ n) V (polarEncodeEquiv n (polarMergeBits A msg frozen)) z).toReal *
                (if (polarSCBlockCode V n A frozen).decoder z ≠
                  polarMsgEquiv A msg then 1 else 0) := by
    simp_rw [avgBlockError_def, codeWordError_def, div_eq_inv_mul, ← Finset.mul_sum]
    have hconst :
        ((2 : ℝ) ^ (2 ^ n - A.card))⁻¹ * 1 * ((2 : ℝ) ^ A.card)⁻¹ =
          ((2 : ℝ) ^ (2 ^ n))⁻¹ * 1 := by
      simpa [one_div] using hpow_comb
    rw [← mul_assoc, Nat.cast_pow, Nat.cast_ofNat, hconst]
    congr 1
    refine Finset.sum_congr rfl fun frozen _ ↦ ?_
    rw [← (polarMsgEquiv A).sum_comp]
    refine Finset.sum_congr rfl fun msg _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [Equiv.symm_apply_apply, polarSCBlockCode]
    by_cases h :
        (polarMsgEquiv A
          (fun j : A ↦ polarChannelSCDecode V n A (polarExtendFrozen A frozen) z j.val)) ≠
          polarMsgEquiv A msg <;> simp [h]
  rw [hrew]
  -- Step 2: Union-bound decoder failure by genie errors and reindex via `polarMergeBitsEquiv`.
  let term (u : Fin (2 ^ n) → ZMod 2) (z : Fin (2 ^ n) → Z) (i : Fin (2 ^ n)) : ℝ :=
    (dmcExtend (2 ^ n) V (polarEncodeEquiv n u) z).toReal *
      (if polarSCBitDecision V n i z
          (fun j : Fin i.val ↦ u ⟨j.val, lt_trans j.isLt i.isLt⟩) ≠ u i then 1 else 0)
  have hunion :
      (∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
          ∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ n) → Z,
            (dmcExtend (2 ^ n) V (polarEncodeEquiv n (polarMergeBits A msg frozen)) z).toReal *
              (if (polarSCBlockCode V n A frozen).decoder z ≠ polarMsgEquiv A msg then 1 else 0)) ≤
        ∑ i ∈ A, ∑ u : Fin (2 ^ n) → ZMod 2, ∑ z : Fin (2 ^ n) → Z, term u z i := by
    calc
      (∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
          ∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ n) → Z,
            (dmcExtend (2 ^ n) V (polarEncodeEquiv n (polarMergeBits A msg frozen)) z).toReal *
              (if (polarSCBlockCode V n A frozen).decoder z ≠ polarMsgEquiv A msg then 1 else 0))
        ≤ ∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
            ∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ n) → Z,
              ∑ i ∈ A, term (polarMergeBits A msg frozen) z i := by
          refine Finset.sum_le_sum fun frozen _ ↦ Finset.sum_le_sum fun msg _ ↦
            Finset.sum_le_sum fun z _ ↦ ?_
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left
            (polarSCBlockCode_indicator_le V n A msg frozen z) ENNReal.toReal_nonneg
      _ = ∑ p : ({j : Fin (2 ^ n) // j ∉ A} → ZMod 2) × (A → ZMod 2),
            ∑ z : Fin (2 ^ n) → Z, ∑ i ∈ A, term (polarMergeBits A p.2 p.1) z i :=
          (Fintype.sum_prod_type fun p : ({j : Fin (2 ^ n) // j ∉ A} → ZMod 2) × (A → ZMod 2) ↦
            ∑ z : Fin (2 ^ n) → Z, ∑ i ∈ A, term (polarMergeBits A p.2 p.1) z i).symm
      _ = ∑ p : ({j : Fin (2 ^ n) // j ∉ A} → ZMod 2) × (A → ZMod 2),
            ∑ i ∈ A, ∑ z : Fin (2 ^ n) → Z, term (polarMergeBits A p.2 p.1) z i :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      _ = ∑ i ∈ A,
            ∑ p : ({j : Fin (2 ^ n) // j ∉ A} → ZMod 2) × (A → ZMod 2),
              ∑ z : Fin (2 ^ n) → Z, term (polarMergeBits A p.2 p.1) z i :=
          Finset.sum_comm
      _ = ∑ i ∈ A, ∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
            ∑ msg : A → ZMod 2, ∑ z : Fin (2 ^ n) → Z, term (polarMergeBits A msg frozen) z i :=
          Finset.sum_congr rfl fun _ _ ↦ Fintype.sum_prod_type _
      _ = ∑ i ∈ A, ∑ u : Fin (2 ^ n) → ZMod 2, ∑ z : Fin (2 ^ n) → Z, term u z i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← (polarMergeBitsEquiv (2 ^ n) A).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
          rfl
  -- Step 3: Apply the single-bit Bhattacharyya bound to each active coordinate `i ∈ A`.
  calc
    _ ≤ (1 / (2 : ℝ) ^ (2 ^ n)) *
          ∑ i ∈ A, ∑ u : Fin (2 ^ n) → ZMod 2, ∑ z : Fin (2 ^ n) → Z, term u z i :=
        mul_le_mul_of_nonneg_left hunion (by positivity)
    _ = ∑ i ∈ A,
          (1 / (2 : ℝ) ^ (2 ^ n)) *
            ∑ u : Fin (2 ^ n) → ZMod 2, ∑ z : Fin (2 ^ n) → Z, term u z i :=
        Finset.mul_sum _ _ _
    _ ≤ ∑ i ∈ A, (1 / 2 : ℝ) * bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1 :=
        Finset.sum_le_sum fun i _ ↦ geniePolarSCError_prob_le_bhattacharyya V n i
    _ = (1 / 2 : ℝ) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1 :=
        (Finset.mul_sum _ _ _).symm

/-- Existence of a deterministic `(2^n, 2^|A|)` polar block code achieving Arıkan's successive-
cancellation Bhattacharyya error bound
`avgBlockError V C ≤ (1 / 2) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1`. -/
theorem exists_polarSCBlockCode_avgBlockError_le {Z : Type*} [Fintype Z]
    (V : DiscreteChannel (ZMod 2) Z) (n : ℕ) (A : Finset (Fin (2 ^ n))) :
    ∃ C : ChannelBlockCode (ZMod 2) Z (2 ^ n) (2 ^ A.card),
      avgBlockError V C ≤
        (1 / 2 : ℝ) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1 := by
  by_contra! hall
  have hcard_frozen :
      Fintype.card ({j : Fin (2 ^ n) // j ∉ A} → ZMod 2) = 2 ^ (2 ^ n - A.card) := by
    rw [Fintype.card_fun, ZMod.card 2, Fintype.card_subtype_compl]
    simp
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (2 ^ n - A.card) := by positivity
  have hsum_gt :
      (2 : ℝ) ^ (2 ^ n - A.card) *
          ((1 / 2 : ℝ) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1) <
        ∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
          avgBlockError V (polarSCBlockCode V n A frozen) := by
    calc
      (2 : ℝ) ^ (2 ^ n - A.card) *
          ((1 / 2 : ℝ) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1)
        = ∑ _frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
            ((1 / 2 : ℝ) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1) := by
          rw [Finset.sum_const, Finset.card_univ, hcard_frozen, nsmul_eq_mul, Nat.cast_pow,
            Nat.cast_ofNat]
      _ < ∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
            avgBlockError V (polarSCBlockCode V n A frozen) :=
          Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun frozen _ ↦
            hall (polarSCBlockCode V n A frozen)
  have hmean_gt :
      (1 / 2 : ℝ) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V n i) 0 1 <
        (1 / (2 : ℝ) ^ (2 ^ n - A.card)) *
          ∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
            avgBlockError V (polarSCBlockCode V n A frozen) := by
    rw [show (1 / (2 : ℝ) ^ (2 ^ n - A.card)) *
          ∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
            avgBlockError V (polarSCBlockCode V n A frozen) =
        (∑ frozen : {j : Fin (2 ^ n) // j ∉ A} → ZMod 2,
          avgBlockError V (polarSCBlockCode V n A frozen)) / (2 : ℝ) ^ (2 ^ n - A.card) by ring,
      lt_div_iff₀ hpos, mul_comm]
    exact hsum_gt
  exact not_lt_of_ge (mean_avgBlockError_polarSCBlockCode_le V n A) hmean_gt

/-! ### 4. Concrete non-vacuity witness on `BSC(1/4)` -/

section BSCWitness

private def zmod2BoolEquiv : ZMod 2 ≃ Bool where
  toFun b := b.val == 1
  invFun b := if b then 1 else 0
  left_inv b := by fin_cases b <;> rfl
  right_inv b := by cases b <;> rfl

private theorem vecMul_polarTransformMatrix_one_coord (uPre : Fin (1 : Fin (2 ^ 1)).val → ZMod 2)
    (ui : ZMod 2) (uSuf : Fin (2 ^ 1 - ((1 : Fin (2 ^ 1)).val + 1)) → ZMod 2) :
    Matrix.vecMul (assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf)
        (polarTransformMatrix 1) 0 = uPre ⟨0, by decide⟩ + ui ∧
      Matrix.vecMul (assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf)
          (polarTransformMatrix 1) 1 = ui := by
  have hm00 : polarTransformMatrix 1 0 0 = 1 := polarTransformMatrix_diag 1 0
  have hm10 : polarTransformMatrix 1 1 0 = 1 := by
    rw [polarTransformMatrix_eq_one_iff_testBit]
    intro k hk
    simp at hk
  have hm01 : polarTransformMatrix 1 0 1 = 0 := by
    rw [polarTransformMatrix_eq_zero_iff, Finset.subset_iff]
    push Not
    exact ⟨0, by decide, by decide⟩
  have hm11 : polarTransformMatrix 1 1 1 = 1 := polarTransformMatrix_diag 1 1
  have ha0 := assemblePolarInput_apply_lt (1 : Fin (2 ^ 1)) uPre ui uSuf 0 (by decide)
  have ha1 := assemblePolarInput_apply_eq (1 : Fin (2 ^ 1)) uPre ui uSuf 1 rfl
  have hsum0 :
      (∑ i : Fin (2 ^ 1),
          assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf i * polarTransformMatrix 1 i 0) =
        assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf 0 * polarTransformMatrix 1 0 0 +
          assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf 1 * polarTransformMatrix 1 1 0 :=
    Fin.sum_univ_two _
  have hsum1 :
      (∑ i : Fin (2 ^ 1),
          assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf i * polarTransformMatrix 1 i 1) =
        assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf 0 * polarTransformMatrix 1 0 1 +
          assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf 1 * polarTransformMatrix 1 1 1 :=
    Fin.sum_univ_two _
  constructor
  · rw [Matrix.vecMul, dotProduct, hsum0, ha0, ha1, hm00, hm10]
    simp only [Fin.val_zero]
    ring
  · rw [Matrix.vecMul, dotProduct, hsum1, ha0, ha1, hm01, hm11]
    ring

private theorem toReal_polarizedSubchannel_one_one {Z : Type*} (V : DiscreteChannel (ZMod 2) Z)
    (ui : ZMod 2) (z : Fin (2 ^ 1) → Z) (uPre : Fin (1 : Fin (2 ^ 1)).val → ZMod 2) :
    (polarizedSubchannel V 1 1 ui (z, uPre)).toReal =
      (1 / 2 : ℝ) * ((V (uPre ⟨0, by decide⟩ + ui) (z 0)).toReal * (V ui (z 1)).toReal) := by
  rw [toReal_polarizedSubchannel_apply]
  have _ : IsEmpty (Fin (2 ^ 1 - ((1 : Fin (2 ^ 1)).val + 1))) :=
    ⟨fun j ↦ by have := j.isLt; simp at this⟩
  have _ : Unique (Fin (2 ^ 1 - ((1 : Fin (2 ^ 1)).val + 1)) → ZMod 2) :=
    Pi.uniqueOfIsEmpty _
  let uSuf0 : Fin (2 ^ 1 - ((1 : Fin (2 ^ 1)).val + 1)) → ZMod 2 := default
  rw [Fintype.sum_subsingleton _ uSuf0]
  have hprod2 :
      (∏ j : Fin (2 ^ 1),
          (V (Matrix.vecMul (assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf0)
            (polarTransformMatrix 1) j) (z j)).toReal) =
        (V (Matrix.vecMul (assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf0)
          (polarTransformMatrix 1) 0) (z 0)).toReal *
        (V (Matrix.vecMul (assemblePolarInput (1 : Fin (2 ^ 1)) uPre ui uSuf0)
          (polarTransformMatrix 1) 1) (z 1)).toReal :=
    Fin.prod_univ_two _
  rcases vecMul_polarTransformMatrix_one_coord uPre ui uSuf0 with ⟨hv0, hv1⟩
  rw [hprod2, hv0, hv1]
  norm_num

/-- Concrete non-vacuity witness on the binary symmetric channel `BSC(1/4)` (transported to input
alphabet `ZMod 2`) at polarization depth `n = 1` and active index set `A = {1}`: the good synthetic
subchannel $V_2^{(1)}$ has Bhattacharyya coefficient `3 / 4`, and there exists a deterministic
`(2, 2)` polar block code achieving average block decoding error probability at most `3 / 8`. -/
theorem exists_binarySymmetricChannel_sc_blockCode_witness :
    ∃ (V : DiscreteChannel (ZMod 2) Bool)
      (C : ChannelBlockCode (ZMod 2) Bool (2 ^ 1)
        (2 ^ ({(1 : Fin (2 ^ 1))} : Finset (Fin (2 ^ 1))).card)),
      bhattacharyyaCoeff V 0 1 = Real.sqrt 3 / 2 ∧
      bhattacharyyaCoeff (polarizedSubchannel V 1 1) 0 1 = 3 / 4 ∧
      avgBlockError V C ≤ 3 / 8 := by
  -- Step 1: Construct the transported `BSC(1/4)` channel and evaluate its Bhattacharyya parameter.
  let W := binarySymmetricChannel (1 / 4 : ℝ) (by norm_num) (by norm_num)
  let V : DiscreteChannel (ZMod 2) Bool := fun b ↦ W (zmod2BoolEquiv b)
  have hbhatV : bhattacharyyaCoeff V 0 1 = Real.sqrt 3 / 2 := by
    change bhattacharyyaCoeff W false true = Real.sqrt 3 / 2
    rw [bhattacharyyaCoeff_binarySymmetricChannel,
      show (1 / 4 : ℝ) * (1 - 1 / 4) = 3 / 4 ^ 2 by norm_num,
      Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
    ring
  have hvalV : ∀ (u : ZMod 2) (z : Bool),
      (V u z).toReal = if zmod2BoolEquiv u = z then (3 / 4 : ℝ) else 1 / 4 := by
    intro u z
    change (W (zmod2BoolEquiv u) z).toReal = _
    fin_cases u <;> cases z <;>
      simp [W, binarySymmetricChannel_apply] <;> split_ifs <;> norm_num
  -- Step 2: Evaluate `bhattacharyyaCoeff (polarizedSubchannel V 1 1) 0 1 = 3 / 4`.
  have hbhatSub : bhattacharyyaCoeff (polarizedSubchannel V 1 1) 0 1 = 3 / 4 := by
    rw [bhattacharyyaCoeff_def, Fintype.sum_prod_type]
    simp_rw [toReal_polarizedSubchannel_one_one]
    let eZ : (Fin (2 ^ 1) → Bool) ≃ Bool × Bool :=
      { toFun := fun z ↦ (z 0, z 1)
        invFun := fun p j ↦ if j = 0 then p.1 else p.2
        left_inv := fun z ↦ funext fun j ↦ by fin_cases j <;> rfl
        right_inv := fun p ↦ Prod.ext rfl rfl }
    let ePre : (Fin (1 : Fin (2 ^ 1)).val → ZMod 2) ≃ ZMod 2 :=
      { toFun := fun uPre ↦ uPre ⟨0, by decide⟩
        invFun := fun b _ ↦ b
        left_inv := fun uPre ↦ funext fun j ↦ by fin_cases j; rfl
        right_inv := fun _ ↦ rfl }
    rw [← eZ.symm.sum_comp]
    simp_rw [← ePre.symm.sum_comp]
    rw [Fintype.sum_prod_type]
    have h0 : zmod2BoolEquiv 0 = false := rfl
    have h1 : zmod2BoolEquiv 1 = true := rfl
    have h11 : (1 : ZMod 2) + 1 = 0 := rfl
    simp_rw [sum_zmod2_eq_add, Fintype.sum_bool, hvalV]
    simp only [eZ, ePre, Equiv.coe_fn_symm_mk, ↓reduceIte, add_zero, zero_add, h11, h0, h1,
      Bool.false_eq_true]
    have hsqrt9 : Real.sqrt 9 = 3 := by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt1024 : Real.sqrt 1024 = 32 := by
      rw [show (1024 : ℝ) = 32 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [hsqrt9, hsqrt1024]
  -- Step 3: Conclude existence of a `(2, 2)` polar block code with error probability at most `3/8`.
  let A : Finset (Fin (2 ^ 1)) := {(1 : Fin (2 ^ 1))}
  rcases exists_polarSCBlockCode_avgBlockError_le V 1 A with ⟨C, hC⟩
  refine ⟨V, C, hbhatV, hbhatSub, ?_⟩
  have hsumA :
      (1 / 2 : ℝ) * ∑ i ∈ A, bhattacharyyaCoeff (polarizedSubchannel V 1 i) 0 1 = 3 / 8 := by
    simp only [A, Finset.sum_singleton, hbhatSub]
    norm_num
  linarith

end BSCWitness

end InformationTheory

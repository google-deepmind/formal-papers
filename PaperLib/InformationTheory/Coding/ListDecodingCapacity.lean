module

public import PaperLib.InformationTheory.Coding.EpsilonBalanced
public import PaperLib.InformationTheory.Coding.ListRecovery
public import PaperLib.InformationTheory.Coding.SpherePacking
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import PaperLib.InformationTheory.Coding.PlessPierceBound
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Order.IntermediateValue

/-!
# Random Linear Codes, List-Decoding Capacity, and the Zyablov–Pinsker Theorem

This module establishes Hamming-ball characterizations of list-decodability, the converse upper
bound on list-decoding capacity above `1 - 1 / q`, linear-algebraic counting lemmas for random
parity-check matrices, and the finite-blocklength and asymptotic Zyablov–Pinsker existence
theorems for capacity-achieving linear codes with positive relative minimum distance.

## Main declarations

* `InformationTheory.isListDecodable_iff_ncard_hammingDist`,
  `InformationTheory.isListDecodable_iff_card_filter_hammingDist`,
  `InformationTheory.isListDecodable_iff_ncard_inter_hammingBall`:
  equivalences between `IsListDecodable C ρ L` and uniform upper bounds on Hamming ball
  intersections.
* `InformationTheory.natCard_mul_hammingBallVolume_le_of_isListDecodable`:
  volume packing bound `|C| · V_q(n, ⌊ρ n⌋) ≤ q^n · L` for `(ρ, L)`-list-decodable codes.
* `InformationTheory.rate_le_zero_of_isListDecodable_of_gt_threshold`:
  list-decoding converse showing that any code family list-decodable at radius exceeding
  `1 - 1 / q` with sub-exponential list size has asymptotic rate at most `0`.
* `InformationTheory.exists_linearIndependent_of_pow_lt_card`:
  every finite subset of a vector space over a finite field `F` of cardinality strictly greater
  than `|F|^r` contains `r + 1` linearly independent vectors.
* `InformationTheory.card_matrix_mulVec_eq_zero_of_linearIndependent`:
  the number of `m × n` matrices over `F` annihilating `r` linearly independent vectors in `F^n`
  equals `|F|^(m (n - r))`.
* `InformationTheory.exists_linearCode_zyablovPinsker_finite`:
  finite-blocklength probabilistic existence of a linear code of dimension `n - m` with relative
  minimum distance `> δ` and simultaneous `(ρ r, |F|^r)`-list-decodability for `r ∈ I`.
* `InformationTheory.exists_linearCode_seq_zyablovPinsker`:
  asymptotic Zyablov–Pinsker theorem yielding linear codes over `F` of rate tending to
  `1 - H_q(p)`, positive asymptotic relative minimum distance, and `(p - ε n, L n)`-list-
  decodability with `ε n → 0` for every diverging list-size sequence `L`.
* `InformationTheory.AchievesListDecodingCapacity`,
  `InformationTheory.zyablovPinskerCodeFamily_achievesListDecodingCapacity`,
  `InformationTheory.repetitionCode_achievesListDecodingCapacity`,
  `InformationTheory.not_achievesListDecodingCapacity_of_gt_threshold`:
  list-decoding capacity achievement predicate, non-vacuity via Zyablov–Pinsker and repetition
  code families, and converse impossibility above `1 - 1 / q`.
-/

public section

noncomputable section

namespace InformationTheory

section PrivateHelpers

private theorem codingCodeRate_linearCode_eq_finrank_div
    {F : Type*} [Field F] [Fintype F] {n : ℕ} (C : TauCeti.LinearCode F (Fin n)) :
    Coding.codeRate (C : Set (Fin n → F)) = (Module.finrank F C : ℝ) / (n : ℝ) := by
  classical
  rw [Coding.codeRate_def, Fintype.card_fin]
  have hcard : Nat.card (C : Set (Fin n → F)) = Fintype.card F ^ Module.finrank F C := by
    change Nat.card C = _
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F) (V := C)]
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr Fintype.one_lt_card
  rw [hcard, Nat.cast_pow, Real.logb_pow, Real.logb_self_eq_one hq1, mul_one]

private lemma qaryEntropy_eq_explicit {q : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    Real.qaryEntropy q δ =
      δ * Real.log ((q : ℝ) - 1) - δ * Real.log δ - (1 - δ) * Real.log (1 - δ) := by
  let f : ℝ → ℝ :=
    fun p ↦ Real.qaryEntropy q p - (p * Real.log ((q : ℝ) - 1) + Real.binEntropy p)
  have hcont : ContinuousOn f (Set.Icc 0 δ) :=
    (Real.qaryEntropy_continuous.sub
      ((continuous_id.mul continuous_const).add Real.binEntropy_continuous)).continuousOn
  have hderiv : ∀ x ∈ Set.Ioo 0 δ, HasDerivAt f 0 x := by
    intro x hx
    have hx0 : x ≠ 0 := hx.1.ne'
    have hx1 : x ≠ 1 := (hx.2.trans hδ1).ne
    have h2 :
        HasDerivAt (fun p : ℝ ↦ p * Real.log ((q : ℝ) - 1)) (Real.log ((q : ℝ) - 1)) x := by
      simpa using (hasDerivAt_id x).mul_const (Real.log ((q : ℝ) - 1))
    have hsub := (Real.hasDerivAt_qaryEntropy (q := q) hx0 hx1).sub
      (h2.add (Real.hasDerivAt_binEntropy hx0 hx1))
    have hzero : Real.log ((q : ℝ) - 1) + Real.log (1 - x) - Real.log x -
        (Real.log ((q : ℝ) - 1) + (Real.log (1 - x) - Real.log x)) = 0 := by ring
    rwa [hzero] at hsub
  obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hδ0 hcont hderiv
  have hfδ : f δ = 0 := by
    have hf0 : f 0 = 0 := by simp [f]
    rw [hf0, sub_zero, sub_zero] at hslope
    exact (div_eq_zero_iff.mp hslope.symm).resolve_right hδ0.ne'
  have hbin : Real.binEntropy δ = -δ * Real.log δ + -(1 - δ) * Real.log (1 - δ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
  rw [sub_eq_zero.mp hfδ, hbin]; ring

private lemma qaryEntropy_one_sub_inv_div_log {q : ℕ} (hq : 2 ≤ q) :
    Real.qaryEntropy q (1 - 1 / (q : ℝ)) / Real.log q = 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_sub : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hp0 : 0 < 1 - 1 / (q : ℝ) := sub_pos.mpr ((div_lt_one hq0).mpr hq1)
  have hp1 : 1 - 1 / (q : ℝ) < 1 := sub_lt_self 1 (by positivity)
  have hp_eq : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hq0.ne']
  have h1mp : 1 - (1 - 1 / (q : ℝ)) = 1 / (q : ℝ) := by ring
  have hlog_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos hq1).ne'
  rw [qaryEntropy_eq_explicit hp0 hp1, h1mp, hp_eq,
    Real.log_div hq_sub.ne' hq0.ne', Real.log_div one_ne_zero hq0.ne', Real.log_one, zero_sub]
  field_simp [hq0.ne', hlog_ne]
  ring

private lemma qaryEntropy_div_log_lt_one {q : ℕ} {x : ℝ}
    (hq : 2 ≤ q) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hne : x ≠ 1 - 1 / (q : ℝ)) :
    Real.qaryEntropy q x / Real.log q < 1 := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hp0 : 0 ≤ 1 - 1 / (q : ℝ) := sub_nonneg.mpr ((div_le_one hq0).mpr hq1.le)
  have hp1 : 1 - 1 / (q : ℝ) ≤ 1 := sub_le_self 1 (by positivity)
  rw [← qaryEntropy_one_sub_inv_div_log hq]
  refine div_lt_div_of_pos_right ?_ (Real.log_pos hq1)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Real.qaryEntropy_strictMonoOn hq ⟨hx0, hlt.le⟩ ⟨hp0, le_rfl⟩ hlt
  · exact Real.qaryEntropy_strictAntiOn hq ⟨le_rfl, hp1⟩ ⟨hgt.le, hx1⟩ hgt

private lemma hammingBallVolume_floor_le_rpow_qaryEntropy {q n : ℕ} {ρ : ℝ}
    (hq : 2 ≤ q) (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 - 1 / (q : ℝ))) :
    (TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ : ℝ) ≤
      (q : ℝ) ^ ((n : ℝ) * (Real.qaryEntropy q ρ / Real.log q)) := by
  rcases hρ.1.eq_or_lt with rfl | hρ0
  · simp [TauCeti.hammingBallVolume_zero_right]
  · have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
    have hlog_ne : Real.log (q : ℝ) ≠ 0 := (Real.log_pos hq1).ne'
    have hfloor : (⌊ρ * (n : ℝ)⌋₊ : ℝ) ≤ ρ * (n : ℝ) :=
      Nat.floor_le (mul_nonneg hρ0.le (Nat.cast_nonneg n))
    refine (hammingBallVolume_le_exp_mul_qaryEntropy hq hρ0 hρ.2 hfloor).trans_eq ?_
    rw [Real.rpow_def_of_pos hq0]
    congr 1; field_simp [hlog_ne]

private lemma tendsto_logb_hammingBallVolume_div_of_ge {q : ℕ} {ρ : ℝ}
    (hq : 2 ≤ q) (hρ : 1 - 1 / (q : ℝ) ≤ ρ) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.logb q (TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊) / (n : ℝ))
      Filter.atTop (nhds 1) := by
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hball_le_pow : ∀ n r : ℕ, TauCeti.hammingBallVolume q n r ≤ q ^ n := by
    intro n r
    rw [TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume,
      ← TauCeti.sum_hammingSphereVolume_eq_pow (by omega : 1 ≤ q) n]
    rcases le_or_gt r n with hrn | hnr
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hrn))
        fun _ _ _ ↦ Nat.zero_le _
    · rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hnr.le))]
      intro j _ hj
      rw [Finset.mem_range, not_lt] at hj
      exact TauCeti.hammingSphereVolume_eq_zero_of_lt q (Nat.lt_of_succ_le hj)
  have hratio : ∀ n j : ℕ,
      (j + 1) * TauCeti.hammingSphereVolume q n (j + 1) =
        (n - j) * (q - 1) * TauCeti.hammingSphereVolume q n j := by
    intro n j
    rw [TauCeti.hammingSphereVolume_def, TauCeti.hammingSphereVolume_def, pow_succ]
    have hch := Nat.choose_succ_right_eq n j
    calc
      (j + 1) * (n.choose (j + 1) * ((q - 1) ^ j * (q - 1)))
          = (n.choose (j + 1) * (j + 1)) * ((q - 1) * (q - 1) ^ j) := by ring
      _ = (n.choose j * (n - j)) * ((q - 1) * (q - 1) ^ j) := by rw [hch]
      _ = (n - j) * (q - 1) * (n.choose j * (q - 1) ^ j) := by ring
  have hk_le_n : ∀ n : ℕ, ((n + 1) * (q - 1)) / q ≤ n := fun n ↦
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < q)).mpr
      (Nat.mul_lt_mul_of_pos_left (by omega : q - 1 < q) (Nat.succ_pos n)))
  have hstep_up : ∀ n j : ℕ, j + 1 ≤ ((n + 1) * (q - 1)) / q →
      TauCeti.hammingSphereVolume q n j ≤ TauCeti.hammingSphereVolume q n (j + 1) := by
    intro n j hj
    have hmul : (j + 1) * q ≤ (n + 1) * (q - 1) :=
      (Nat.mul_le_mul_right q hj).trans (Nat.div_mul_le_self _ q)
    have hjn : j ≤ n := hj.trans (hk_le_n n) |>.trans' (Nat.le_succ j)
    have hid : (n - j) * (q - 1) + (j + 1) * (q - 1) = (n + 1) * (q - 1) := by
      rw [← Nat.add_mul, show n - j + (j + 1) = n + 1 by omega]
    have hq_eq : (j + 1) * q = (j + 1) + (j + 1) * (q - 1) := by
      calc (j + 1) * q = (j + 1) * (1 + (q - 1)) := by congr 1; omega
        _ = (j + 1) + (j + 1) * (q - 1) := by ring
    exact Nat.le_of_mul_le_mul_left
      (by rw [hratio]; exact Nat.mul_le_mul_right _ (by omega)) (Nat.succ_pos j)
  have hstep_down : ∀ n j : ℕ, ((n + 1) * (q - 1)) / q ≤ j → j < n →
      TauCeti.hammingSphereVolume q n (j + 1) ≤ TauCeti.hammingSphereVolume q n j := by
    intro n j hj hjn
    have hmod := Nat.div_add_mod ((n + 1) * (q - 1)) q
    have hrem := Nat.mod_lt ((n + 1) * (q - 1)) (by omega : 0 < q)
    have hmul1 : q * (((n + 1) * (q - 1)) / q) ≤ q * j := Nat.mul_le_mul_left q hj
    have hmul : (n + 1) * (q - 1) < (j + 1) * q := by nlinarith
    have hid : (n - j) * (q - 1) + (j + 1) * (q - 1) = (n + 1) * (q - 1) := by
      rw [← Nat.add_mul, show n - j + (j + 1) = n + 1 by omega]
    have hq_eq : (j + 1) * q = (j + 1) + (j + 1) * (q - 1) := by
      calc (j + 1) * q = (j + 1) * (1 + (q - 1)) := by congr 1; omega
        _ = (j + 1) + (j + 1) * (q - 1) := by ring
    exact Nat.le_of_mul_le_mul_left
      (by rw [hratio]; exact Nat.mul_le_mul_right _ (by omega)) (Nat.succ_pos j)
  have hmax_sphere : ∀ n j : ℕ, j ≤ n →
      TauCeti.hammingSphereVolume q n j ≤
        TauCeti.hammingSphereVolume q n (((n + 1) * (q - 1)) / q) := by
    intro n j hjn
    set k₀ := ((n + 1) * (q - 1)) / q
    rcases le_or_gt j k₀ with hjk | hkj
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le' hjk
      clear hjn
      induction d generalizing j with
      | zero => rw [hd, Nat.zero_add]
      | succ d ih =>
        have hj1 : j + 1 ≤ k₀ := by omega
        exact (hstep_up n j hj1).trans (ih (j + 1) hj1 (by omega))
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hkj.le
      subst hd; clear hkj
      induction d with
      | zero => simp
      | succ d ih =>
        have hkdn : k₀ + d < n := by omega
        exact (hstep_down n (k₀ + d) (Nat.le_add_right k₀ d) hkdn).trans (ih (by omega))
  have hlow_nat : ∀ n : ℕ,
      q ^ n ≤ (n + 1) ^ 2 * q * TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ := by
    intro n
    set k₀ := ((n + 1) * (q - 1)) / q
    have hsum_le : q ^ n ≤ (n + 1) * TauCeti.hammingSphereVolume q n k₀ := by
      rw [← TauCeti.sum_hammingSphereVolume_eq_pow (by omega : 1 ≤ q) n]
      calc
        ∑ j ∈ Finset.range (n + 1), TauCeti.hammingSphereVolume q n j
            ≤ ∑ _j ∈ Finset.range (n + 1), TauCeti.hammingSphereVolume q n k₀ :=
          Finset.sum_le_sum fun j hj ↦
            hmax_sphere n j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
        _ = (n + 1) * TauCeti.hammingSphereVolume q n k₀ := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    have hk_le_floor : k₀ - 1 ≤ ⌊ρ * (n : ℝ)⌋₊ := by
      rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
      · simp [hk0]
      · have hmul : (k₀ : ℝ) * (q : ℝ) ≤ ((n : ℝ) + 1) * ((q : ℝ) - 1) := by
          have hcast : ((k₀ * q : ℕ) : ℝ) ≤ (((n + 1) * (q - 1) : ℕ) : ℝ) := by
            exact_mod_cast Nat.div_mul_le_self ((n + 1) * (q - 1)) q
          push_cast [Nat.cast_sub (by omega : 1 ≤ q)] at hcast; exact hcast
        have hk_real : (k₀ : ℝ) ≤ ((n : ℝ) + 1) * (1 - 1 / (q : ℝ)) := by
          have hq1_eq : 1 - 1 / (q : ℝ) = ((q : ℝ) - 1) / (q : ℝ) := by field_simp [hq0.ne']
          rw [hq1_eq, ← mul_div_assoc, le_div_iff₀ hq0]; exact hmul
        have hk1_real : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
          rw [Nat.cast_sub hkpos, Nat.cast_one]
        have hlt : ((k₀ - 1 : ℕ) : ℝ) ≤ ρ * (n : ℝ) := by
          have hinv : 0 < 1 / (q : ℝ) := by positivity
          have hρn : (1 - 1 / (q : ℝ)) * (n : ℝ) ≤ ρ * (n : ℝ) :=
            mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg n)
          linarith
        have hρ_nonneg : 0 ≤ ρ := le_trans (sub_nonneg.mpr ((div_le_one hq0).mpr hq1.le)) hρ
        exact (Nat.le_floor_iff (mul_nonneg hρ_nonneg (Nat.cast_nonneg n))).mpr hlt
    have hsphere_le_ball :
        TauCeti.hammingSphereVolume q n k₀ ≤
          (n + 1) * q * TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ := by
      rcases Nat.eq_zero_or_pos k₀ with hk0 | hkpos
      · rw [hk0, TauCeti.hammingSphereVolume_zero_right]
        have h1 : 1 ≤ TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ :=
          TauCeti.hammingBallVolume_pos q n _
        nlinarith [show 1 ≤ (n + 1) * q by nlinarith]
      · have hkn : k₀ ≤ n := hk_le_n n
        have hrat := hratio n (k₀ - 1)
        rw [Nat.sub_add_cancel hkpos] at hrat
        have h1 : TauCeti.hammingSphereVolume q n k₀ ≤
            (n - (k₀ - 1)) * (q - 1) * TauCeti.hammingSphereVolume q n (k₀ - 1) :=
          (Nat.le_mul_of_pos_left _ hkpos).trans_eq hrat
        have h2 : (n - (k₀ - 1)) * (q - 1) ≤ (n + 1) * q :=
          Nat.mul_le_mul (by omega) (by omega)
        have h3 : TauCeti.hammingSphereVolume q n (k₀ - 1) ≤
            TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ := by
          rw [TauCeti.hammingBallVolume_eq_sum_hammingSphereVolume]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_floor))
        exact h1.trans (Nat.mul_le_mul h2 h3)
    calc
      q ^ n ≤ (n + 1) * TauCeti.hammingSphereVolume q n k₀ := hsum_le
      _ ≤ (n + 1) * ((n + 1) * q * TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊) :=
        Nat.mul_le_mul_left _ hsphere_le_ball
      _ = (n + 1) ^ 2 * q * TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ := by ring
  have hlo_lim : Filter.Tendsto
      (fun n : ℕ ↦ 1 - (2 * Real.logb q (n + 1 : ℝ) + 1) / (n : ℝ))
      Filter.atTop (nhds 1) := by
    have hlog_div : Filter.Tendsto
        (fun n : ℕ ↦ Real.log (n + 1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h0 : Filter.Tendsto
          (fun x : ℝ ↦ Real.log x ^ 1 / (1 * x + (-1))) Filter.atTop (nhds 0) :=
        Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero
      have hsucc : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
        (tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds
      refine (h0.comp hsucc).congr fun n ↦ ?_
      simp [pow_one]
    have hlogb_div : Filter.Tendsto
        (fun n : ℕ ↦ (2 * Real.logb q (n + 1 : ℝ) + 1) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have hsum : Filter.Tendsto
          (fun n : ℕ ↦ (2 / Real.log q) * (Real.log (n + 1 : ℝ) / (n : ℝ)) + 1 / (n : ℝ))
          Filter.atTop (nhds 0) := by
        simpa using ((tendsto_const_nhds (x := 2 / Real.log q)).mul hlog_div).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_natCast_atTop_atTop (R := ℝ)))
      refine hsum.congr fun n ↦ ?_
      rw [Real.logb]; ring
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlogb_div
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hVpos : (0 : ℝ) < (TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast TauCeti.hammingBallVolume_pos q n _
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hlowR :
        (q : ℝ) ^ n ≤ ((n : ℝ) + 1) ^ 2 * (q : ℝ) *
          (TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast hlow_nat n
    have hlog := Real.logb_le_logb_of_le hq1 (pow_pos hq0 n) hlowR
    rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one,
      Real.logb_mul (by positivity) hVpos.ne',
      Real.logb_mul (pow_pos hn1_pos 2).ne' hq0.ne',
      Real.logb_pow, Real.logb_self_eq_one hq1] at hlog
    have hdiv := div_le_div_of_nonneg_right hlog hn0.le
    rw [div_self hn0.ne'] at hdiv
    push_cast at hdiv ⊢
    linarith [show (2 * Real.logb q ((n : ℝ) + 1) + 1 +
        Real.logb q (TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ : ℝ)) / (n : ℝ) =
      (2 * Real.logb q ((n : ℝ) + 1) + 1) / (n : ℝ) +
        Real.logb q (TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ : ℝ) / (n : ℝ) by ring]
  · filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hVpos : (0 : ℝ) < (TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ : ℝ) := by
      exact_mod_cast TauCeti.hammingBallVolume_pos q n _
    have hballR : (TauCeti.hammingBallVolume q n ⌊ρ * (n : ℝ)⌋₊ : ℝ) ≤ (q : ℝ) ^ n := by
      exact_mod_cast hball_le_pow n ⌊ρ * (n : ℝ)⌋₊
    have hlog := Real.logb_le_logb_of_le hq1 hVpos hballR
    rw [Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog
    exact (div_le_one hn0).mpr hlog

end PrivateHelpers

/-! ### List-decodability characterizations and volume packing converse -/

section ListDecodableBalls

/-- A code `C` is `(ρ, L)`-list-decodable if and only if every Hamming ball of relative radius `ρ`
contains at most `L` codewords of `C`. -/
theorem isListDecodable_iff_ncard_hammingDist
    {ι α : Type*} [Fintype ι] [Finite α] [DecidableEq α]
    {C : Set (ι → α)} {ρ : ℝ} {L : ℕ} :
    IsListDecodable C ρ L ↔
      ∀ w : ι → α, ({c ∈ C | (hammingDist w c : ℝ) ≤ ρ * Fintype.card ι}).ncard ≤ L := by
  have hball : ∀ w : ι → α,
      C ∩ listRecoveryBall ρ (fun i ↦ {w i}) =
        {c ∈ C | (hammingDist w c : ℝ) ≤ ρ * Fintype.card ι} := by
    intro w
    ext c
    simp only [Set.mem_inter_iff, mem_listRecoveryBall, Set.mem_ofPred_eq]
    refine and_congr_right fun _ ↦ ?_
    have hsum :
        ((agreementFinset c (fun i ↦ {w i})).card : ℝ) + (hammingDist c w : ℝ) =
          (Fintype.card ι : ℝ) := by
      exact_mod_cast card_agreementFinset_singleton c w
    rw [hammingDist_comm w c]
    constructor <;> intro h <;> linarith
  rw [isListDecodable_iff, isListRecoverable_iff_ncard]
  constructor
  · intro h w
    rw [← hball w]
    exact h (fun i ↦ {w i}) (fun _ ↦ Finset.card_singleton _)
  · intro h S hS
    choose w hw using fun i ↦ Finset.card_eq_one.mp (hS i)
    have hSeq : S = fun i ↦ {w i} := funext hw
    rw [hSeq, hball w]
    exact h w

/-- Finset-filter characterization of `(ρ, L)`-list-decodability over finite alphabets. -/
theorem isListDecodable_iff_card_filter_hammingDist
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq ι] [DecidableEq α]
    {C : Set (ι → α)} {ρ : ℝ} {L : ℕ}
    [∀ w c : ι → α, Decidable (c ∈ C ∧ (hammingDist w c : ℝ) ≤ ρ * Fintype.card ι)] :
    IsListDecodable C ρ L ↔
      ∀ w : ι → α,
        (Finset.univ.filter fun c : ι → α ↦
          c ∈ C ∧ (hammingDist w c : ℝ) ≤ ρ * Fintype.card ι).card ≤ L := by
  rw [isListDecodable_iff_ncard_hammingDist]
  refine forall_congr' fun w ↦ ?_
  let s : Finset (ι → α) :=
    Finset.univ.filter fun c : ι → α ↦ c ∈ C ∧ (hammingDist w c : ℝ) ≤ ρ * Fintype.card ι
  have hs : (s : Set (ι → α)) = {c ∈ C | (hammingDist w c : ℝ) ≤ ρ * Fintype.card ι} := by
    ext c; simp [s]
  rw [← hs, Set.ncard_coe_finset]

/-- For `0 ≤ ρ`, `(ρ, L)`-list-decodability is equivalent to bounding the intersection of `C` with
every discrete Hamming ball `TauCeti.hammingBall w ⌊ρ * Fintype.card ι⌋₊` by `L`. -/
theorem isListDecodable_iff_ncard_inter_hammingBall
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {ρ : ℝ} {L : ℕ} (hρ : 0 ≤ ρ) :
    IsListDecodable C ρ L ↔
      ∀ w : ι → α,
        (C ∩ (TauCeti.hammingBall w ⌊ρ * Fintype.card ι⌋₊ : Set (ι → α))).ncard ≤ L := by
  rw [isListDecodable_iff_ncard_hammingDist]
  refine forall_congr' fun w ↦ ?_
  have hset :
      {c ∈ C | (hammingDist w c : ℝ) ≤ ρ * Fintype.card ι} =
        C ∩ (TauCeti.hammingBall w ⌊ρ * Fintype.card ι⌋₊ : Set (ι → α)) := by
    ext c
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Finset.mem_coe, TauCeti.mem_hammingBall]
    exact and_congr_right fun _ ↦
      (Nat.le_floor_iff (mul_nonneg hρ (Nat.cast_nonneg _))).symm
  rw [hset]

/-- Volume packing upper bound for `(ρ, L)`-list-decodable codes:
`Nat.card C * V_q(n, ⌊ρ n⌋) ≤ q ^ n * L`. -/
theorem natCard_mul_hammingBallVolume_le_of_isListDecodable
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    {C : Set (ι → α)} {ρ : ℝ} {L : ℕ} (hρ : 0 ≤ ρ) (hL : IsListDecodable C ρ L) :
    Nat.card C *
        TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) ⌊ρ * Fintype.card ι⌋₊ ≤
      Fintype.card α ^ Fintype.card ι * L := by
  classical
  let r : ℕ := ⌊ρ * Fintype.card ι⌋₊
  let Cfin : Finset (ι → α) := Finset.univ.filter (· ∈ C)
  have hCfin_coe : (Cfin : Set (ι → α)) = C := by ext c; simp [Cfin]
  have hCcard : Nat.card C = Cfin.card := by
    rw [← hCfin_coe, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  have hLball : ∀ w : ι → α,
      (Cfin.filter fun c ↦ c ∈ TauCeti.hammingBall w r).card ≤ L := by
    intro w
    have hcoe :
        ((Cfin.filter fun c ↦ c ∈ TauCeti.hammingBall w r : Finset (ι → α)) : Set (ι → α)) =
          C ∩ (TauCeti.hammingBall w r : Set (ι → α)) := by
      ext c; simp [Cfin]
    rw [← Set.ncard_coe_finset, hcoe]
    exact (isListDecodable_iff_ncard_inter_hammingBall hρ).mp hL w
  have hdouble :
      ∑ c ∈ Cfin, (TauCeti.hammingBall c r).card =
        ∑ w : ι → α, (Cfin.filter fun c ↦ c ∈ TauCeti.hammingBall w r).card := by
    calc
      ∑ c ∈ Cfin, (TauCeti.hammingBall c r).card
          = ∑ c ∈ Cfin, ∑ w : ι → α, if w ∈ TauCeti.hammingBall c r then 1 else 0 := by
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_boole, Nat.cast_id]
            congr 1; ext w; simp
      _ = ∑ w : ι → α, ∑ c ∈ Cfin, if w ∈ TauCeti.hammingBall c r then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ w : ι → α, (Cfin.filter fun c ↦ c ∈ TauCeti.hammingBall w r).card := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            rw [Finset.card_filter]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            simp [TauCeti.mem_hammingBall, hammingDist_comm]
  have hlhs :
      ∑ c ∈ Cfin, (TauCeti.hammingBall c r).card =
        Nat.card C * TauCeti.hammingBallVolume (Fintype.card α) (Fintype.card ι) r := by
    rw [hCcard, Finset.sum_congr rfl fun c _ ↦ TauCeti.card_hammingBall c r,
      Finset.sum_const, smul_eq_mul]
  have hrhs :
      ∑ w : ι → α, (Cfin.filter fun c ↦ c ∈ TauCeti.hammingBall w r).card ≤
        Fintype.card α ^ Fintype.card ι * L := by
    calc
      ∑ w : ι → α, (Cfin.filter fun c ↦ c ∈ TauCeti.hammingBall w r).card
          ≤ ∑ _w : ι → α, L := Finset.sum_le_sum fun w _ ↦ hLball w
      _ = Fintype.card α ^ Fintype.card ι * L := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, smul_eq_mul]
  linarith

/-- List-decoding capacity converse above the threshold `1 - 1 / q`: any sequence of codes
`(p - ε n, L n)`-list-decodable with `p > 1 - 1 / q`, `ε n → 0`, and sub-exponential list size
`log_q(L n) / n → 0` has asymptotic rate `R ≤ 0`. -/
theorem rate_le_zero_of_isListDecodable_of_gt_threshold
    {α : Type*} [Fintype α] [DecidableEq α] (hα : 2 ≤ Fintype.card α)
    {p R : ℝ} (hpq : 1 - 1 / (Fintype.card α : ℝ) < p)
    {C : ∀ n, Set (Fin n → α)} {L : ℕ → ℕ} {ε : ℕ → ℝ}
    (hR : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb (Fintype.card α) (Nat.card (C n)) / n)
      Filter.atTop (nhds R))
    (hε : Filter.Tendsto ε Filter.atTop (nhds 0))
    (hL_rate : Filter.Tendsto
      (fun n : ℕ ↦ Real.logb (Fintype.card α) (L n) / n)
      Filter.atTop (nhds 0))
    (hdec : ∀ᶠ n : ℕ in Filter.atTop, IsListDecodable (C n) (p - ε n) (L n)) :
    R ≤ 0 := by
  by_cases hne : ∀ᶠ n : ℕ in Filter.atTop, (C n).Nonempty
  · set q : ℕ := Fintype.card α
    have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
    set p₁ : ℝ := (1 - 1 / (q : ℝ) + p) / 2
    have hp₁_gt : 1 - 1 / (q : ℝ) < p₁ := by dsimp [p₁]; linarith
    have hp₁_lt : p₁ < p := by dsimp [p₁]; linarith
    have hinv_le : 1 / (q : ℝ) ≤ 1 := (div_le_one hq0).mpr hq1.le
    have hp₁_nonneg : 0 ≤ p₁ := by linarith
    have hε_ev : ∀ᶠ n : ℕ in Filter.atTop, ε n < p - p₁ :=
      hε.eventually (Iio_mem_nhds (sub_pos.mpr hp₁_lt))
    have hvol := tendsto_logb_hammingBallVolume_div_of_ge hα hp₁_gt.le
    have hle_ev :
        ∀ᶠ n : ℕ in Filter.atTop,
          Real.logb q (Nat.card (C n)) / (n : ℝ) +
            Real.logb q (TauCeti.hammingBallVolume q n ⌊p₁ * (n : ℝ)⌋₊) / (n : ℝ) ≤
          1 + Real.logb q (L n) / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1, hne, hdec, hε_ev] with n hn hCn hdecn hεn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hdecp₁ : IsListDecodable (C n) p₁ (L n) := by
        rw [isListDecodable_iff] at hdecn ⊢
        exact hdecn.mono_radius (by linarith)
      have hpack := natCard_mul_hammingBallVolume_le_of_isListDecodable hp₁_nonneg hdecp₁
      simp only [Fintype.card_fin] at hpack
      have hCpos_nat : 0 < Nat.card (C n) := by
        have : Nonempty (C n) := hCn.to_subtype
        exact Nat.card_pos
      have hVpos_nat : 0 < TauCeti.hammingBallVolume q n ⌊p₁ * (n : ℝ)⌋₊ :=
        TauCeti.hammingBallVolume_pos q n _
      have hLpos_nat : 0 < L n := by
        by_contra hL0
        have hLeq : L n = 0 := Nat.eq_zero_of_not_pos hL0
        rw [hLeq, mul_zero] at hpack
        exact Nat.not_lt_zero _ (lt_of_lt_of_le (Nat.mul_pos hCpos_nat hVpos_nat) hpack)
      have hpackR :
          ((Nat.card (C n) : ℝ) * (TauCeti.hammingBallVolume q n ⌊p₁ * (n : ℝ)⌋₊ : ℝ)) ≤
            (q : ℝ) ^ n * (L n : ℝ) := by
        exact_mod_cast hpack
      have hCpos : (0 : ℝ) < (Nat.card (C n) : ℝ) := by exact_mod_cast hCpos_nat
      have hVpos : (0 : ℝ) < (TauCeti.hammingBallVolume q n ⌊p₁ * (n : ℝ)⌋₊ : ℝ) := by
        exact_mod_cast hVpos_nat
      have hLpos : (0 : ℝ) < (L n : ℝ) := by exact_mod_cast hLpos_nat
      have hlog := Real.logb_le_logb_of_le hq1 (mul_pos hCpos hVpos) hpackR
      rw [Real.logb_mul hCpos.ne' hVpos.ne',
        Real.logb_mul (pow_pos hq0 n).ne' hLpos.ne',
        Real.logb_pow, Real.logb_self_eq_one hq1, mul_one] at hlog
      have hdiv := div_le_div_of_nonneg_right hlog hn0.le
      rwa [add_div, add_div, div_self hn0.ne'] at hdiv
    have hlim : R + 1 ≤ 1 + 0 :=
      le_of_tendsto_of_tendsto (hR.add hvol) (tendsto_const_nhds.add hL_rate) hle_ev
    linarith
  · have hfreq : ∃ᶠ n : ℕ in Filter.atTop, ¬ (C n).Nonempty := Filter.not_eventually.mp hne
    have hR0 : R = 0 := by
      by_contra hRne
      refine hfreq ?_
      filter_upwards [hR.eventually_ne hRne] with n hn hnotne
      have hCempty : C n = ∅ := Set.not_nonempty_iff_eq_empty.mp hnotne
      exact hn (by simp [hCempty])
    linarith

end ListDecodableBalls

/-! ### Linear-algebraic counting lemmas for random parity-check matrices -/

section LinearAlgebraCounting

/-- Any finite subset `S` of a vector space `V` over a finite field `F` with
`|F|^r < |S|` contains `r + 1` linearly independent vectors. -/
theorem exists_linearIndependent_of_pow_lt_card
    {F V : Type*} [Field F] [Fintype F] [AddCommGroup V] [Module F V]
    {r : ℕ} {S : Finset V} (hS : Fintype.card F ^ r < S.card) :
    ∃ v : Fin (r + 1) → V, (∀ j, v j ∈ S) ∧ LinearIndependent F v := by
  classical
  have hstep : ∀ k : ℕ, k ≤ r + 1 →
      ∃ v : Fin k → V, (∀ j, v j ∈ S) ∧ LinearIndependent F v := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Fin.elim0, fun j ↦ j.elim0, linearIndependent_empty_type⟩
    | succ k ih =>
      intro hk
      obtain ⟨v, hvS, hvlin⟩ := ih (Nat.le_of_succ_le hk)
      let W : Submodule F V := Submodule.span F (Set.range v)
      let eW : W ≃ (Fin k → F) := (Module.Basis.span hvlin).equivFun.toEquiv
      have hWfin : (W : Set V).Finite := Finite.of_equiv (Fin k → F) eW.symm
      have hWcard : Nat.card W = Fintype.card F ^ k := by
        rw [Nat.card_congr eW, Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin]
      have hWlt : Nat.card W < S.card := by
        rw [hWcard]
        exact lt_of_le_of_lt
          (Nat.pow_le_pow_right Fintype.card_pos (Nat.le_of_succ_le_succ hk)) hS
      have hex : ∃ w ∈ S, w ∉ W := by
        by_contra hall
        push Not at hall
        have hsub : (S : Set V) ⊆ (W : Set V) := fun w hw ↦ hall w hw
        have hle : S.card ≤ Nat.card W := by
          rw [← Set.ncard_coe_finset S, ← Nat.card_coe_set_eq]
          exact Set.ncard_le_ncard hsub hWfin
        omega
      obtain ⟨w, hwS, hwW⟩ := hex
      refine ⟨Fin.snoc v w, ?_, ?_⟩
      · intro j
        refine Fin.lastCases ?_ (fun i ↦ ?_) j <;> simp [hwS, hvS]
      · rw [Fintype.linearIndependent_iff]
        intro g hg
        rw [Fin.sum_univ_castSucc] at hg
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hg
        have hglast : g (Fin.last k) = 0 := by
          by_contra hne
          have hmem : w ∈ W := by
            have h1 : g (Fin.last k) • w = - ∑ i : Fin k, g i.castSucc • v i :=
              eq_neg_of_add_eq_zero_right hg
            have heq : w = -(g (Fin.last k))⁻¹ • ∑ i : Fin k, g i.castSucc • v i := by
              rw [neg_smul, ← smul_neg, ← h1, inv_smul_smul₀ hne]
            rw [heq]
            refine Submodule.smul_mem W _ (Submodule.sum_mem W fun i _ ↦ ?_)
            exact Submodule.smul_mem W _ (Submodule.subset_span ⟨i, rfl⟩)
          exact hwW hmem
        rw [hglast, zero_smul, add_zero] at hg
        have hgcast : ∀ i : Fin k, g i.castSucc = 0 :=
          (Fintype.linearIndependent_iff.mp hvlin) (fun i ↦ g i.castSucc) hg
        exact fun j ↦ Fin.lastCases hglast hgcast j
  exact hstep (r + 1) le_rfl

/-- The number of `m × n` matrices over a finite field `F` whose right kernel contains `r`
linearly independent vectors in `F^n` equals `|F| ^ (m * (n - r))`. -/
theorem card_matrix_mulVec_eq_zero_of_linearIndependent
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m n r : ℕ} {v : Fin r → (Fin n → F)} (hv : LinearIndependent F v) :
    (Finset.univ.filter fun H : Matrix (Fin m) (Fin n) F ↦
      ∀ j : Fin r, H.mulVec (v j) = 0).card = Fintype.card F ^ (m * (n - r)) := by
  classical
  let M : Matrix (Fin r) (Fin n) F := Matrix.of v
  let L : (Fin n → F) →ₗ[F] (Fin r → F) := M.mulVecLin
  have hLsurj : Function.Surjective L := by
    intro y
    let W : Submodule F (Fin n → F) := Submodule.span F (Set.range v)
    let bW : Module.Basis (Fin r) F W := Module.Basis.span hv
    let ψ : W →ₗ[F] F := bW.constr F y
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    let φ : (Fin n → F) →ₗ[F] F := ψ.comp (Submodule.projectionOnto W W' hcompl)
    have hφv : ∀ j : Fin r, φ (v j) = y j := by
      intro j
      have hvj : v j ∈ W := Submodule.subset_span ⟨j, rfl⟩
      have hproj : Submodule.projectionOnto W W' hcompl (v j) = ⟨v j, hvj⟩ :=
        Submodule.projectionOnto_apply_left hcompl ⟨v j, hvj⟩
      change ψ (Submodule.projectionOnto W W' hcompl (v j)) = y j
      rw [hproj, ← Module.Basis.span_apply hv j]
      exact bW.constr_basis F y j
    let u : Fin n → F := fun k ↦ φ (Pi.single k 1)
    refine ⟨u, ?_⟩
    ext j
    have hdecomp : v j = ∑ k : Fin n, v j k • Pi.single k (1 : F) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    have hφeval : φ (v j) = ∑ k : Fin n, v j k * u k := by
      conv_lhs => rw [hdecomp]
      simp [map_sum, map_smul, smul_eq_mul, u]
    simpa [L, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, hφeval] using hφv j
  let A : Submodule F (Fin n → F) := LinearMap.ker L
  have hfinrank : Module.finrank F A = n - r := by
    have hdim := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hLsurj, finrank_top,
      Module.finrank_fin_fun F, Module.finrank_fin_fun F] at hdim
    change r + Module.finrank F A = n at hdim
    omega
  have hAcard : Fintype.card A = Fintype.card F ^ (n - r) := by
    rw [Module.card_eq_pow_finrank (K := F) (V := A), hfinrank]
  let S : Finset (Matrix (Fin m) (Fin n) F) :=
    Finset.univ.filter fun H : Matrix (Fin m) (Fin n) F ↦ ∀ j : Fin r, H.mulVec (v j) = 0
  have hmemS : ∀ H : Matrix (Fin m) (Fin n) F, H ∈ S ↔ ∀ i : Fin m, H i ∈ A := by
    intro H
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, A, LinearMap.mem_ker]
    constructor
    · intro h i; ext j
      simpa [L, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using
        congr_fun (h j) i
    · intro h j; ext i
      simpa [L, M, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using
        congr_fun (h i) j
  let e : {H : Matrix (Fin m) (Fin n) F // H ∈ S} ≃ (Fin m → A) :=
    { toFun := fun ⟨H, hH⟩ i ↦ ⟨H i, (hmemS H).mp hH i⟩
      invFun := fun f ↦
        ⟨Matrix.of fun i k ↦ (f i : Fin n → F) k, (hmemS _).mpr fun i ↦ (f i).property⟩
      left_inv := fun ⟨_, _⟩ ↦ by ext i k; rfl
      right_inv := fun _ ↦ by ext i k; rfl }
  calc
    S.card = Fintype.card {H : Matrix (Fin m) (Fin n) F // H ∈ S} := (Fintype.card_coe S).symm
    _ = Fintype.card (Fin m → A) := Fintype.card_congr e
    _ = (Fintype.card A) ^ m := by rw [Fintype.card_fun, Fintype.card_fin]
    _ = (Fintype.card F ^ (n - r)) ^ m := by rw [hAcard]
    _ = Fintype.card F ^ (m * (n - r)) := by rw [← pow_mul, mul_comm]

end LinearAlgebraCounting

/-! ### Finite-blocklength and asymptotic Zyablov–Pinsker theorems -/

section ZyablovPinsker

private lemma exists_submodule_finrank_eq
    {F V : Type*} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (K : Submodule F V) {k : ℕ} (hk : k ≤ Module.finrank F K) :
    ∃ C : Submodule F V, C ≤ K ∧ Module.finrank F C = k := by
  let b : Module.Basis (Fin (Module.finrank F K)) F K := Module.finBasis F K
  let g : Fin k → V := fun i ↦ (b (Fin.castLE hk i) : V)
  have hg : LinearIndependent F g :=
    (b.linearIndependent.comp (Fin.castLE hk) (Fin.castLE_injective hk)).map'
      K.subtype K.ker_subtype
  refine ⟨Submodule.span F (Set.range g), ?_, by rw [finrank_span_eq_card hg, Fintype.card_fin]⟩
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  exact (b (Fin.castLE hk i)).property

private lemma card_badList_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m r : ℕ} (hn : 1 ≤ n) (hrn : r < n)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card F : ℝ)))
    (bad : Finset (Matrix (Fin m) (Fin n) F))
    (hbad : ∀ H ∈ bad,
      ¬ IsListDecodable (LinearMap.ker H.mulVecLin : Set (Fin n → F)) ρ (Fintype.card F ^ r)) :
    (bad.card : ℝ) / (Fintype.card F : ℝ) ^ (m * n) ≤
      (Fintype.card F : ℝ) ^
        ((n : ℝ) * (1 + ((r : ℝ) + 1) *
          (Real.qaryEntropy (Fintype.card F) ρ / Real.log (Fintype.card F) -
            (m : ℝ) / n))) := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  set rad : ℕ := ⌊ρ * (n : ℝ)⌋₊
  let ann (v : Fin (r + 1) → (Fin n → F)) : Finset (Matrix (Fin m) (Fin n) F) :=
    Finset.univ.filter fun H : Matrix (Fin m) (Fin n) F ↦ ∀ j : Fin (r + 1), H.mulVec (v j) = 0
  let goodTuples (w : Fin n → F) : Finset (Fin (r + 1) → TauCeti.hammingBall w rad) :=
    Finset.univ.filter fun u ↦ LinearIndependent F (fun j ↦ (u j : Fin n → F))
  have hsub :
      bad ⊆ Finset.univ.biUnion fun w : Fin n → F ↦
        (goodTuples w).biUnion fun u ↦ ann (fun j ↦ (u j : Fin n → F)) := by
    intro H hH
    have hnot := hbad H hH
    rw [isListDecodable_iff_ncard_inter_hammingBall hρ.1] at hnot
    push Not at hnot
    obtain ⟨w, hw⟩ := hnot
    simp only [Fintype.card_fin] at hw
    let S : Finset (Fin n → F) := (TauCeti.hammingBall w rad).filter fun c ↦ H.mulVec c = 0
    have hScoe :
        (S : Set (Fin n → F)) =
          (LinearMap.ker H.mulVecLin : Set (Fin n → F)) ∩
            (TauCeti.hammingBall w rad : Set (Fin n → F)) := by ext c; simp [S, and_comm]
    have hScard : q ^ r < S.card := by rwa [← Set.ncard_coe_finset, hScoe]
    obtain ⟨v, hvS, hvlin⟩ := exists_linearIndependent_of_pow_lt_card hScard
    refine Finset.mem_biUnion.mpr ⟨w, Finset.mem_univ w, ?_⟩
    let u : Fin (r + 1) → TauCeti.hammingBall w rad :=
      fun j ↦ ⟨v j, (Finset.mem_filter.mp (hvS j)).1⟩
    refine Finset.mem_biUnion.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hvlin⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ H, fun j ↦ (Finset.mem_filter.mp (hvS j)).2⟩
  have hcard_nat :
      bad.card ≤
        q ^ n * (TauCeti.hammingBallVolume q n rad) ^ (r + 1) * q ^ (m * (n - (r + 1))) := by
    calc
      bad.card
          ≤ ∑ w : Fin n → F,
              ((goodTuples w).biUnion fun u ↦ ann (fun j ↦ (u j : Fin n → F))).card :=
            (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ ≤ ∑ w : Fin n → F, ∑ u ∈ goodTuples w, (ann (fun j ↦ (u j : Fin n → F))).card :=
            Finset.sum_le_sum fun _ _ ↦ Finset.card_biUnion_le
      _ = ∑ w : Fin n → F, ∑ _u ∈ goodTuples w, q ^ (m * (n - (r + 1))) :=
            Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ hu ↦
              card_matrix_mulVec_eq_zero_of_linearIndependent (Finset.mem_filter.mp hu).2
      _ ≤ ∑ _w : Fin n → F,
            (TauCeti.hammingBallVolume q n rad) ^ (r + 1) * q ^ (m * (n - (r + 1))) := by
            refine Finset.sum_le_sum fun w _ ↦ ?_
            rw [Finset.sum_const, smul_eq_mul]
            refine Nat.mul_le_mul_right _ ((Finset.card_filter_le _ _).trans_eq ?_)
            rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
              TauCeti.card_hammingBall, Fintype.card_fin]
      _ = q ^ n * (TauCeti.hammingBallVolume q n rad) ^ (r + 1) * q ^ (m * (n - (r + 1))) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              smul_eq_mul, mul_assoc]
  have hcardR :
      (bad.card : ℝ) ≤
        (q : ℝ) ^ n * (TauCeti.hammingBallVolume q n rad : ℝ) ^ (r + 1) *
          (q : ℝ) ^ (m * (n - (r + 1))) := by exact_mod_cast hcard_nat
  have hvol_pow :
      (TauCeti.hammingBallVolume q n rad : ℝ) ^ (r + 1) ≤
        (q : ℝ) ^ (((r : ℝ) + 1) * ((n : ℝ) * (Real.qaryEntropy q ρ / Real.log q))) := by
    calc
      (TauCeti.hammingBallVolume q n rad : ℝ) ^ (r + 1)
          ≤ ((q : ℝ) ^ ((n : ℝ) * (Real.qaryEntropy q ρ / Real.log q))) ^ (r + 1) :=
            pow_le_pow_left₀ (Nat.cast_nonneg _)
              (hammingBallVolume_floor_le_rpow_qaryEntropy hq2 hρ) (r + 1)
      _ = (q : ℝ) ^ (((n : ℝ) * (Real.qaryEntropy q ρ / Real.log q)) *
            ((r + 1 : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hq0.le]
      _ = (q : ℝ) ^ (((r : ℝ) + 1) * ((n : ℝ) * (Real.qaryEntropy q ρ / Real.log q))) := by
            push_cast; ring_nf
  have hmn_sub : m * (n - (r + 1)) + m * (r + 1) = m * n := by
    rw [← Nat.mul_add, Nat.sub_add_cancel hrn]
  have hpow_ratio :
      (q : ℝ) ^ (m * (n - (r + 1))) / (q : ℝ) ^ (m * n) =
        (q : ℝ) ^ (-((m : ℝ) * ((r : ℝ) + 1))) := by
    rw [← hmn_sub, pow_add, div_mul_eq_div_div, div_self (pow_pos hq0 _).ne',
      Real.rpow_neg hq0.le, inv_eq_one_div]
    congr 1; rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hdiv_le :
      (bad.card : ℝ) / (q : ℝ) ^ (m * n) ≤
        (q : ℝ) ^ n *
            (q : ℝ) ^ (((r : ℝ) + 1) * ((n : ℝ) * (Real.qaryEntropy q ρ / Real.log q))) *
          ((q : ℝ) ^ (m * (n - (r + 1))) / (q : ℝ) ^ (m * n)) := by
    rw [← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (pow_nonneg hq0.le _)
    exact hcardR.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvol_pow (pow_nonneg hq0.le _)) (pow_nonneg hq0.le _))
  calc
    (bad.card : ℝ) / (q : ℝ) ^ (m * n)
        ≤ (q : ℝ) ^ (n : ℝ) *
            (q : ℝ) ^ (((r : ℝ) + 1) * ((n : ℝ) * (Real.qaryEntropy q ρ / Real.log q))) *
            (q : ℝ) ^ (-((m : ℝ) * ((r : ℝ) + 1))) := by
          simpa [hpow_ratio, Real.rpow_natCast] using hdiv_le
    _ = (q : ℝ) ^ ((n : ℝ) +
            ((r : ℝ) + 1) * ((n : ℝ) * (Real.qaryEntropy q ρ / Real.log q)) +
          -((m : ℝ) * ((r : ℝ) + 1))) := by
          rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]
    _ = (q : ℝ) ^ ((n : ℝ) * (1 + ((r : ℝ) + 1) *
          (Real.qaryEntropy q ρ / Real.log q - (m : ℝ) / n))) := by
          congr 1; field_simp [hn0]; ring

private lemma card_badDist_le
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card F : ℝ)))
    (bad : Finset (Matrix (Fin m) (Fin n) F))
    (hbad : ∀ H ∈ bad,
      ∃ c ∈ LinearMap.ker H.mulVecLin, c ≠ 0 ∧ (hammingNorm c : ℝ) ≤ δ * n) :
    (bad.card : ℝ) / (Fintype.card F : ℝ) ^ (m * n) ≤
      (Fintype.card F : ℝ) ^
        ((n : ℝ) *
          (Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) -
            (m : ℝ) / n)) := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  set rad : ℕ := ⌊δ * (n : ℝ)⌋₊
  let ballNZ : Finset (Fin n → F) := (TauCeti.hammingBall (0 : Fin n → F) rad).erase 0
  let ann1 (c : Fin n → F) : Finset (Matrix (Fin m) (Fin n) F) :=
    Finset.univ.filter fun H : Matrix (Fin m) (Fin n) F ↦ ∀ _j : Fin 1, H.mulVec c = 0
  have hsub : bad ⊆ ballNZ.biUnion ann1 := by
    intro H hH
    obtain ⟨c, hcKer, hc0, hcnorm⟩ := hbad H hH
    refine Finset.mem_biUnion.mpr ⟨c, ?_, ?_⟩
    · refine Finset.mem_erase.mpr ⟨hc0, ?_⟩
      rw [TauCeti.mem_hammingBall, hammingDist_zero_left]
      exact (Nat.le_floor_iff (mul_nonneg hδ.1 (Nat.cast_nonneg _))).mpr hcnorm
    · exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ H, fun _ ↦ by simpa [LinearMap.mem_ker] using hcKer⟩
  have hcard_nat :
      bad.card ≤ TauCeti.hammingBallVolume q n rad * q ^ (m * (n - 1)) := by
    calc
      bad.card ≤ ∑ c ∈ ballNZ, (ann1 c).card :=
        (Finset.card_le_card hsub).trans Finset.card_biUnion_le
      _ = ∑ _c ∈ ballNZ, q ^ (m * (n - 1)) := by
        refine Finset.sum_congr rfl fun c hc ↦ ?_
        have hc0 : c ≠ 0 := (Finset.mem_erase.mp hc).1
        have hlin : LinearIndependent F (fun _j : Fin 1 ↦ c) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg j; fin_cases j
          simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
            smul_eq_zero] at hg
          exact hg.resolve_right hc0
        exact card_matrix_mulVec_eq_zero_of_linearIndependent hlin
      _ = ballNZ.card * q ^ (m * (n - 1)) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ TauCeti.hammingBallVolume q n rad * q ^ (m * (n - 1)) :=
        Nat.mul_le_mul_right _
          (Finset.card_erase_le.trans_eq (by rw [TauCeti.card_hammingBall, Fintype.card_fin]))
  have hcardR :
      (bad.card : ℝ) ≤ (TauCeti.hammingBallVolume q n rad : ℝ) * (q : ℝ) ^ (m * (n - 1)) := by
    exact_mod_cast hcard_nat
  have hmn_sub : m * (n - 1) + m = m * n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, Nat.mul_add, mul_one]
  have hpow_ratio : (q : ℝ) ^ (m * (n - 1)) / (q : ℝ) ^ (m * n) = (q : ℝ) ^ (-(m : ℝ)) := by
    rw [← hmn_sub, pow_add, div_mul_eq_div_div, div_self (pow_pos hq0 _).ne',
      Real.rpow_neg hq0.le, Real.rpow_natCast, inv_eq_one_div]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  calc
    (bad.card : ℝ) / (q : ℝ) ^ (m * n)
        ≤ (TauCeti.hammingBallVolume q n rad : ℝ) *
            ((q : ℝ) ^ (m * (n - 1)) / (q : ℝ) ^ (m * n)) := by
          simpa [mul_div_assoc] using div_le_div_of_nonneg_right hcardR (pow_nonneg hq0.le _)
    _ ≤ (q : ℝ) ^ ((n : ℝ) * (Real.qaryEntropy q δ / Real.log q)) * (q : ℝ) ^ (-(m : ℝ)) := by
          rw [hpow_ratio]
          exact mul_le_mul_of_nonneg_right
            (hammingBallVolume_floor_le_rpow_qaryEntropy hq2 hδ)
            (Real.rpow_nonneg hq0.le _)
    _ = (q : ℝ) ^ ((n : ℝ) * (Real.qaryEntropy q δ / Real.log q) + -(m : ℝ)) := by
          rw [← Real.rpow_add hq0]
    _ = (q : ℝ) ^ ((n : ℝ) * (Real.qaryEntropy q δ / Real.log q - (m : ℝ) / n)) := by
          congr 1; field_simp [hn0]; ring

/-- **Finite-blocklength Zyablov–Pinsker existence theorem**: if the union-bound sum of bad
probabilities over list radii `ρ r` (`r ∈ I`) and minimum distance `δ` is strictly less than `1`,
then there exists a linear code `C ≤ F^n` of dimension `n - m` with minimum weight strictly
exceeding `δ n` that is simultaneously `(ρ r, |F|^r)`-list-decodable for every `r ∈ I`. -/
theorem exists_linearCode_zyablovPinsker_finite
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ n)
    {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card F : ℝ)))
    {ρ : ℕ → ℝ} {I : Finset ℕ}
    (hI : ∀ r ∈ I, r < n ∧ ρ r ∈ Set.Icc (0 : ℝ) (1 - 1 / (Fintype.card F : ℝ)))
    (hsum :
      (∑ r ∈ I, (Fintype.card F : ℝ) ^
        ((n : ℝ) * (1 + ((r : ℝ) + 1) *
          (Real.qaryEntropy (Fintype.card F) (ρ r) / Real.log (Fintype.card F) -
            (m : ℝ) / n)))) +
      (Fintype.card F : ℝ) ^
        ((n : ℝ) *
          (Real.qaryEntropy (Fintype.card F) δ / Real.log (Fintype.card F) -
            (m : ℝ) / n)) < 1) :
    ∃ C : TauCeti.LinearCode F (Fin n),
      Module.finrank F C = n - m ∧
      (∀ c ∈ C, c ≠ 0 → δ * n < (hammingNorm c : ℝ)) ∧
      ∀ r ∈ I, IsListDecodable (C : Set (Fin n → F)) (ρ r) (Fintype.card F ^ r) := by
  classical
  set q : ℕ := Fintype.card F
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast Fintype.card_pos (α := F)
  let badList (r : ℕ) : Finset (Matrix (Fin m) (Fin n) F) :=
    Finset.univ.filter fun H : Matrix (Fin m) (Fin n) F ↦
      ¬ IsListDecodable (LinearMap.ker H.mulVecLin : Set (Fin n → F)) (ρ r) (q ^ r)
  let badDist : Finset (Matrix (Fin m) (Fin n) F) :=
    Finset.univ.filter fun H : Matrix (Fin m) (Fin n) F ↦
      ∃ c ∈ LinearMap.ker H.mulVecLin, c ≠ 0 ∧ (hammingNorm c : ℝ) ≤ δ * n
  let bad : Finset (Matrix (Fin m) (Fin n) F) := (I.biUnion badList) ∪ badDist
  have hbad_le : bad.card ≤ (∑ r ∈ I, (badList r).card) + badDist.card :=
    (Finset.card_union_le _ _).trans (Nat.add_le_add_right Finset.card_biUnion_le _)
  have hbad_lt : (bad.card : ℝ) / (q : ℝ) ^ (m * n) < 1 := by
    have h1 :
        (bad.card : ℝ) / (q : ℝ) ^ (m * n) ≤
          (∑ r ∈ I, ((badList r).card : ℝ) / (q : ℝ) ^ (m * n)) +
            (badDist.card : ℝ) / (q : ℝ) ^ (m * n) := by
      have hcast : (bad.card : ℝ) ≤ (∑ r ∈ I, ((badList r).card : ℝ)) + (badDist.card : ℝ) := by
        exact_mod_cast hbad_le
      calc
        (bad.card : ℝ) / (q : ℝ) ^ (m * n)
            ≤ ((∑ r ∈ I, ((badList r).card : ℝ)) + (badDist.card : ℝ)) / (q : ℝ) ^ (m * n) :=
              div_le_div_of_nonneg_right hcast (pow_nonneg hq0.le _)
        _ = (∑ r ∈ I, ((badList r).card : ℝ) / (q : ℝ) ^ (m * n)) +
              (badDist.card : ℝ) / (q : ℝ) ^ (m * n) := by
              rw [add_div, div_eq_mul_inv, Finset.sum_mul]
              simp only [div_eq_mul_inv]
    have h2 :
        ∑ r ∈ I, ((badList r).card : ℝ) / (q : ℝ) ^ (m * n) ≤
          ∑ r ∈ I, (q : ℝ) ^
            ((n : ℝ) * (1 + ((r : ℝ) + 1) *
              (Real.qaryEntropy q (ρ r) / Real.log q - (m : ℝ) / n))) :=
      Finset.sum_le_sum fun r hr ↦
        card_badList_le hn (hI r hr).1 (hI r hr).2 (badList r) fun _ hH ↦
          (Finset.mem_filter.mp hH).2
    have h3 := card_badDist_le (F := F) (m := m) hn hδ badDist fun _ hH ↦
      (Finset.mem_filter.mp hH).2
    linarith
  have hcard_lt : bad.card < (Finset.univ : Finset (Matrix (Fin m) (Fin n) F)).card := by
    have hltN : bad.card < q ^ (m * n) := by
      exact_mod_cast (div_lt_one (pow_pos hq0 _)).mp hbad_lt
    have huniv : (Finset.univ : Finset (Matrix (Fin m) (Fin n) F)).card = q ^ (m * n) := by
      change Fintype.card (Fin m → Fin n → F) = q ^ (m * n)
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_mul,
        mul_comm]
    omega
  obtain ⟨H, _, hHnotbad⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  let K : TauCeti.LinearCode F (Fin n) := LinearMap.ker H.mulVecLin
  have hKdim : n - m ≤ Module.finrank F K := by
    have hdim := LinearMap.finrank_range_add_finrank_ker H.mulVecLin
    have hrange : Module.finrank F (LinearMap.range H.mulVecLin) ≤ m :=
      (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F)
    rw [Module.finrank_fin_fun F] at hdim
    change Module.finrank F (LinearMap.range H.mulVecLin) + Module.finrank F K = n at hdim
    omega
  obtain ⟨C, hCK, hCdim⟩ := exists_submodule_finrank_eq K hKdim
  refine ⟨C, hCdim, ?_, ?_⟩
  · intro c hcC hc0
    by_contra hle; push Not at hle
    exact hHnotbad (Finset.mem_union_right _
      (Finset.mem_filter.mpr ⟨Finset.mem_univ H, ⟨c, hCK hcC, hc0, hle⟩⟩))
  · intro r hr
    have hKdec : IsListDecodable (K : Set (Fin n → F)) (ρ r) (q ^ r) := by
      by_contra hnot
      exact hHnotbad (Finset.mem_union_left _
        (Finset.mem_biUnion.mpr ⟨r, hr, Finset.mem_filter.mpr ⟨Finset.mem_univ H, hnot⟩⟩))
    rw [isListDecodable_iff] at hKdec ⊢
    exact hKdec.mono_code hCK

private lemma isListDecodable_of_pow_le
    {ι α : Type*} [Fintype ι] [Fintype α] [DecidableEq α]
    (C : Set (ι → α)) (ρ : ℝ) {L : ℕ} (hL : Fintype.card α ^ Fintype.card ι ≤ L) :
    IsListDecodable C ρ L := by
  classical
  rw [isListDecodable_iff_ncard_hammingDist]
  intro w
  calc
    ({c ∈ C | (hammingDist w c : ℝ) ≤ ρ * Fintype.card ι}).ncard
        ≤ (Set.univ : Set (ι → α)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    _ = Fintype.card α ^ Fintype.card ι := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
    _ ≤ L := hL

/-- **Asymptotic Zyablov–Pinsker theorem**: for every finite field `F` of size `q` and every
radius `p ∈ (0, 1 - 1 / q)`, there exists a sequence of linear codes `C n ≤ F^n` and a constant
`δ > 0` such that:
1. the rate `dim_F(C n) / n` converges to the list-decoding capacity `1 - H_q(p)`;
2. the minimum distance eventually satisfies `d_H(C n) ≥ δ n`;
3. for every diverging list-size sequence `L n → ∞`, there exists `ε n → 0` with `ε n ≥ 0` such
   that `C n` is eventually `(p - ε n, L n)`-list-decodable. -/
theorem exists_linearCode_seq_zyablovPinsker
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 < p) (hpq : p < 1 - 1 / (Fintype.card F : ℝ)) :
    ∃ (C : ∀ n, TauCeti.LinearCode F (Fin n)) (δ : ℝ),
      0 < δ ∧
      Filter.Tendsto (fun n : ℕ ↦ (Module.finrank F (C n) : ℝ) / n)
        Filter.atTop
        (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
      (∀ᶠ n : ℕ in Filter.atTop, δ * n ≤ (Set.hammingMinDist (C n : Set (Fin n → F)) : ℝ)) ∧
      (∀ L : ℕ → ℕ, Filter.Tendsto L Filter.atTop Filter.atTop →
        ∃ ε : ℕ → ℝ, Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          ∀ᶠ n : ℕ in Filter.atTop,
            0 ≤ ε n ∧ IsListDecodable (C n : Set (Fin n → F)) (p - ε n) (L n)) := by
  classical
  set q : ℕ := Fintype.card F
  have hq2 : 2 ≤ q := Fintype.one_lt_card
  have hq1 : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by positivity
  have hp1 : p < 1 := by linarith [show 0 < 1 / (q : ℝ) by positivity]
  set H : ℝ := Real.qaryEntropy q p / Real.log q
  have hHpos : 0 < H := div_pos (Real.qaryEntropy_pos hp0 hp1) (Real.log_pos hq1)
  have hHlt1 : H < 1 := qaryEntropy_div_log_lt_one hq2 hp0.le hp1.le hpq.ne
  have hcont : Continuous (fun x ↦ Real.qaryEntropy q x / Real.log q) :=
    Real.qaryEntropy_continuous.div_const _
  have hmono :
      StrictMonoOn (fun x ↦ Real.qaryEntropy q x / Real.log q) (Set.Icc 0 (1 - 1 / (q : ℝ))) :=
    fun _ ha _ hb hab ↦
      div_lt_div_of_pos_right (Real.qaryEntropy_strictMonoOn hq2 ha hb hab) (Real.log_pos hq1)
  obtain ⟨δ, hδIoo, hHδ⟩ :
      ∃ δ ∈ Set.Ioo (0 : ℝ) p, Real.qaryEntropy q δ / Real.log q = H / 2 :=
    intermediate_value_Ioo hp0.le hcont.continuousOn
      (by simp only [Real.qaryEntropy_zero, zero_div]; exact ⟨by linarith, by linarith⟩)
  have hδ0 : 0 < δ := hδIoo.1
  have hδIcc : δ ∈ Set.Icc (0 : ℝ) (1 - 1 / (q : ℝ)) := ⟨hδ0.le, hδIoo.2.le.trans hpq.le⟩
  have hρ_ex : ∀ r : ℕ, 2 / ((r : ℝ) + 1) < H →
      ∃ x ∈ Set.Ioo (0 : ℝ) p, Real.qaryEntropy q x / Real.log q = H - 2 / ((r : ℝ) + 1) := by
    intro r hr
    refine intermediate_value_Ioo hp0.le hcont.continuousOn ?_
    simp only [Real.qaryEntropy_zero, zero_div]
    exact ⟨by linarith, by linarith [show 0 < 2 / ((r : ℝ) + 1) by positivity]⟩
  let ρ : ℕ → ℝ := fun r ↦
    if h : 2 / ((r : ℝ) + 1) < H then Classical.choose (hρ_ex r h) else 0
  have hρ_Icc : ∀ r : ℕ, ρ r ∈ Set.Icc (0 : ℝ) (1 - 1 / (q : ℝ)) := by
    intro r; dsimp [ρ]; split_ifs with h
    · have hspec := (Classical.choose_spec (hρ_ex r h)).1
      exact ⟨hspec.1.le, hspec.2.le.trans hpq.le⟩
    · exact ⟨le_rfl, by linarith⟩
  have hρ_lt_p : ∀ r : ℕ, ρ r < p := by
    intro r; dsimp [ρ]; split_ifs with h
    · exact (Classical.choose_spec (hρ_ex r h)).1.2
    · exact hp0
  have hHρ : ∀ r : ℕ, 2 / ((r : ℝ) + 1) < H →
      Real.qaryEntropy q (ρ r) / Real.log q = H - 2 / ((r : ℝ) + 1) := by
    intro r h; simp only [ρ, h, ↓reduceDIte]; exact (Classical.choose_spec (hρ_ex r h)).2
  have hρ_tendsto : Filter.Tendsto ρ Filter.atTop (nhds p) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    let p' : ℝ := max (p / 2) (p - η / 2)
    have hp'0 : 0 < p' := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have hp'p : p' < p := max_lt (by linarith) (by linarith)
    have hp'_sub : p - η < p' := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have hHp' : Real.qaryEntropy q p' / Real.log q < H :=
      hmono ⟨hp'0.le, hp'p.le.trans hpq.le⟩ ⟨hp0.le, hpq.le⟩ hp'p
    let gap : ℝ := min H (H - Real.qaryEntropy q p' / Real.log q)
    have hgap : 0 < gap := lt_min hHpos (sub_pos.mpr hHp')
    obtain ⟨R, hR⟩ := exists_nat_gt (2 / gap)
    refine ⟨R, fun r hr ↦ ?_⟩
    have hr_pos : (0 : ℝ) < (r : ℝ) + 1 := by positivity
    have h2r : 2 / ((r : ℝ) + 1) < gap := by
      rw [div_lt_iff₀ hr_pos]
      have hRle : (R : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have h2lt : 2 < gap * (R : ℝ) := by linarith [(div_lt_iff₀ hgap).mp hR]
      nlinarith
    have h2H : 2 / ((r : ℝ) + 1) < H := lt_of_lt_of_le h2r (min_le_left _ _)
    have hHgt : Real.qaryEntropy q p' / Real.log q < Real.qaryEntropy q (ρ r) / Real.log q := by
      rw [hHρ r h2H]; linarith [lt_of_lt_of_le h2r (min_le_right _ _)]
    have hp'_lt_ρ : p' < ρ r := by
      by_contra hle; push Not at hle
      linarith [hmono.monotoneOn (hρ_Icc r) ⟨hp'0.le, hp'p.le.trans hpq.le⟩ hle]
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr (hρ_lt_p r))]; linarith
  let m : ℕ → ℕ := fun n ↦ ⌈H * (n : ℝ)⌉₊
  let I : ℕ → Finset ℕ := fun n ↦ (Finset.range n).filter fun r ↦ 2 / ((r : ℝ) + 1) < H
  have hterm1 :
      Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) * ((q : ℝ)⁻¹) ^ n) Filter.atTop (nhds 0) := by
    simpa [pow_one] using tendsto_pow_const_mul_const_pow_of_lt_one 1
      (inv_nonneg.mpr hq0.le) (inv_lt_one_of_one_lt₀ hq1)
  have hterm2 :
      Filter.Tendsto (fun n : ℕ ↦ ((q : ℝ) ^ (-(H / 2))) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hq0.le _)
      (Real.rpow_lt_one_of_one_lt_of_neg hq1 (by linarith))
  have hsum_ev :
      ∀ᶠ n : ℕ in Filter.atTop,
        1 ≤ n ∧ m n + 1 ≤ n ∧
        (∑ r ∈ I n, (q : ℝ) ^
          ((n : ℝ) * (1 + ((r : ℝ) + 1) *
            (Real.qaryEntropy q (ρ r) / Real.log q - (m n : ℝ) / n)))) +
        (q : ℝ) ^ ((n : ℝ) * (Real.qaryEntropy q δ / Real.log q - (m n : ℝ) / n)) < 1 := by
    have hlt1 :
        ∀ᶠ n : ℕ in Filter.atTop,
          (n : ℝ) * ((q : ℝ)⁻¹) ^ n + ((q : ℝ) ^ (-(H / 2))) ^ n < 1 := by
      have hadd := hterm1.add hterm2
      rw [add_zero] at hadd
      exact hadd.eventually (Iio_mem_nhds one_pos)
    have hdim_ev : ∀ᶠ n : ℕ in Filter.atTop, m n + 1 ≤ n := by
      obtain ⟨N1, hN1⟩ := exists_nat_gt (1 / (1 - H))
      filter_upwards [Filter.eventually_ge_atTop (N1 + 1)] with n hn
      have h1H : 0 < 1 - H := sub_pos.mpr hHlt1
      have hN1le : (N1 : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hn
      have h1lt : 1 < (1 - H) * (N1 : ℝ) := by linarith [(div_lt_iff₀ h1H).mp hN1]
      have hHn : H * (n : ℝ) ≤ (n - 1 : ℕ) := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; nlinarith
      have hmle : m n ≤ n - 1 := Nat.ceil_le.mpr hHn
      omega
    filter_upwards [Filter.eventually_ge_atTop 1, hdim_ev, hlt1] with n hn hmn hbound
    refine ⟨hn, hmn, ?_⟩
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hH_le_mn : H ≤ (m n : ℝ) / (n : ℝ) := (le_div_iff₀ hn0).mpr (Nat.le_ceil _)
    have hsum1 :
        ∑ r ∈ I n, (q : ℝ) ^
          ((n : ℝ) * (1 + ((r : ℝ) + 1) *
            (Real.qaryEntropy q (ρ r) / Real.log q - (m n : ℝ) / n))) ≤
          (n : ℝ) * ((q : ℝ)⁻¹) ^ n := by
      calc
        ∑ r ∈ I n, (q : ℝ) ^
            ((n : ℝ) * (1 + ((r : ℝ) + 1) *
              (Real.qaryEntropy q (ρ r) / Real.log q - (m n : ℝ) / n)))
            ≤ ∑ _r ∈ I n, ((q : ℝ)⁻¹) ^ n := by
              refine Finset.sum_le_sum fun r hr ↦ ?_
              have hrH : 2 / ((r : ℝ) + 1) < H := (Finset.mem_filter.mp hr).2
              have hr1 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
              have hexp :
                  (n : ℝ) * (1 + ((r : ℝ) + 1) *
                    (Real.qaryEntropy q (ρ r) / Real.log q - (m n : ℝ) / n)) ≤ -(n : ℝ) := by
                rw [hHρ r hrH]
                have hdiff :
                    H - 2 / ((r : ℝ) + 1) - (m n : ℝ) / n ≤ -(2 / ((r : ℝ) + 1)) := by linarith
                have hmul :
                    ((r : ℝ) + 1) * (H - 2 / ((r : ℝ) + 1) - (m n : ℝ) / n) ≤ -2 :=
                  (mul_le_mul_of_nonneg_left hdiff hr1.le).trans_eq (by field_simp [hr1.ne'])
                nlinarith
              exact (Real.rpow_le_rpow_of_exponent_le hq1.le hexp).trans_eq
                (by rw [Real.rpow_neg hq0.le, Real.rpow_natCast, inv_pow])
        _ = ((I n).card : ℝ) * ((q : ℝ)⁻¹) ^ n := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * ((q : ℝ)⁻¹) ^ n := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (inv_nonneg.mpr hq0.le) _)
              exact_mod_cast (Finset.card_filter_le _ _).trans_eq (Finset.card_range n)
    have hsum2 :
        (q : ℝ) ^ ((n : ℝ) * (Real.qaryEntropy q δ / Real.log q - (m n : ℝ) / n)) ≤
          ((q : ℝ) ^ (-(H / 2))) ^ n := by
      have hexp :
          (n : ℝ) * (Real.qaryEntropy q δ / Real.log q - (m n : ℝ) / n) ≤ -(H / 2) * (n : ℝ) := by
        rw [hHδ]; nlinarith
      exact (Real.rpow_le_rpow_of_exponent_le hq1.le hexp).trans_eq
        (by rw [Real.rpow_mul hq0.le, Real.rpow_natCast])
    linarith
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hsum_ev
  have hexCode : ∀ n : ℕ, N₀ ≤ n →
      ∃ Cn : TauCeti.LinearCode F (Fin n),
        Module.finrank F Cn = n - m n ∧
        (∀ c ∈ Cn, c ≠ 0 → δ * n < (hammingNorm c : ℝ)) ∧
        ∀ r ∈ I n, IsListDecodable (Cn : Set (Fin n → F)) (ρ r) (q ^ r) := by
    intro n hn
    obtain ⟨hn1, hmn, hsum⟩ := hN₀ n hn
    refine exists_linearCode_zyablovPinsker_finite hn1 (by omega) hδIcc ?_ hsum
    exact fun r hr ↦ ⟨Finset.mem_range.mp (Finset.mem_filter.mp hr).1, hρ_Icc r⟩
  let C : ∀ n, TauCeti.LinearCode F (Fin n) := fun n ↦
    if h : N₀ ≤ n then Classical.choose (hexCode n h) else ⊥
  have hCspec : ∀ n (hN : N₀ ≤ n),
      Module.finrank F (C n) = n - m n ∧
      (∀ c ∈ C n, c ≠ 0 → δ * n < (hammingNorm c : ℝ)) ∧
      ∀ r ∈ I n, IsListDecodable (C n : Set (Fin n → F)) (ρ r) (q ^ r) := by
    intro n hN
    generalize hCn : C n = Cn
    have heq : Cn = Classical.choose (hexCode n hN) := by rw [← hCn]; simp [C, hN]
    subst heq
    exact Classical.choose_spec (hexCode n hN)
  refine ⟨C, δ, hδ0, ?_, ?_, ?_⟩
  · have hrate_lo :
        Filter.Tendsto (fun n : ℕ ↦ 1 - H - 1 / (n : ℝ)) Filter.atTop (nhds (1 - H)) := by
      simpa [sub_zero] using (tendsto_const_nhds (x := 1 - H)).sub
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
          (tendsto_natCast_atTop_atTop (R := ℝ)))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hrate_lo tendsto_const_nhds ?_ ?_
    · filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
      have hN : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hmn : m n ≤ n := by have := (hN₀ n hN).2.1; omega
      have hceil_lt : (m n : ℝ) < H * (n : ℝ) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hHpos.le hn0.le)
      rw [(hCspec n hN).1, Nat.cast_sub hmn, sub_div, div_self hn0.ne']
      have hdiv_lt : (m n : ℝ) / (n : ℝ) < H + 1 / (n : ℝ) := by
        rw [div_lt_iff₀ hn0]
        have : (H + 1 / (n : ℝ)) * (n : ℝ) = H * (n : ℝ) + 1 := by field_simp [hn0.ne']
        linarith
      linarith
    · filter_upwards [Filter.eventually_ge_atTop (max N₀ 1)] with n hn
      have hN : N₀ ≤ n := le_trans (le_max_left _ _) hn
      have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have hmn : m n ≤ n := by have := (hN₀ n hN).2.1; omega
      rw [(hCspec n hN).1, Nat.cast_sub hmn, sub_div, div_self hn0.ne']
      linarith [(le_div_iff₀ hn0).mpr (Nat.le_ceil (H * (n : ℝ)))]
  · filter_upwards [Filter.eventually_ge_atTop N₀] with n hN
    have hCdim : Module.finrank F (C n) = n - m n := (hCspec n hN).1
    have hmn : m n + 1 ≤ n := (hN₀ n hN).2.1
    have hCne : (C n).toAddSubgroup ≠ ⊥ := by
      intro hbot
      have hCbot : C n = ⊥ := by
        ext x
        simpa [Submodule.mem_bot, AddSubgroup.mem_bot] using
          congrArg (fun S : AddSubgroup (Fin n → F) ↦ x ∈ S) hbot
      rw [hCbot, finrank_bot] at hCdim
      omega
    obtain ⟨c, hcC, hc0, hcnorm⟩ := Set.exists_hammingNorm_eq_hammingMinDist hCne
    rw [show ((C n).toAddSubgroup : Set (Fin n → F)) = (C n : Set (Fin n → F)) from rfl] at hcnorm
    rw [← hcnorm]
    exact ((hCspec n hN).2.1 c hcC hc0).le
  · intro L hL
    let r : ℕ → ℕ := fun n ↦ Nat.log q (L n)
    have hr_top : Filter.Tendsto r Filter.atTop Filter.atTop := by
      rw [Filter.tendsto_atTop_atTop]
      intro K
      obtain ⟨N1, hN1⟩ := Filter.tendsto_atTop_atTop.mp hL (q ^ K)
      exact ⟨N1, fun n hn ↦ Nat.le_log_of_pow_le hq2 (hN1 n hn)⟩
    refine ⟨fun n ↦ p - ρ (r n), ?_, ?_⟩
    · simpa [sub_self] using (tendsto_const_nhds (x := p)).sub (hρ_tendsto.comp hr_top)
    · have hL1 : ∀ᶠ n : ℕ in Filter.atTop, 1 ≤ L n :=
        hL.eventually (Filter.eventually_ge_atTop 1)
      have hrH : ∀ᶠ n : ℕ in Filter.atTop, 2 / ((r n : ℝ) + 1) < H := by
        obtain ⟨R, hR⟩ := exists_nat_gt (2 / H)
        filter_upwards [hr_top.eventually (Filter.eventually_ge_atTop R)] with n hrR
        have hr_pos : (0 : ℝ) < (r n : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hr_pos]
        have hRle : (R : ℝ) ≤ (r n : ℝ) := by exact_mod_cast hrR
        have h2lt : 2 < H * (R : ℝ) := by linarith [(div_lt_iff₀ hHpos).mp hR]
        nlinarith
      filter_upwards [Filter.eventually_ge_atTop N₀, hL1, hrH] with n hN hLn1 hrHn
      refine ⟨by linarith [hρ_lt_p (r n)], ?_⟩
      have hpow_le : q ^ r n ≤ L n := Nat.pow_log_le_self q (by omega)
      rw [show p - (p - ρ (r n)) = ρ (r n) by ring]
      by_cases hrn : r n < n
      · have hrin : r n ∈ I n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrn, hrHn⟩
        have hCdec := (hCspec n hN).2.2 (r n) hrin
        rw [isListDecodable_iff] at hCdec ⊢
        exact hCdec.mono_listSize hpow_le
      · have hqn : q ^ n ≤ L n :=
          (Nat.pow_le_pow_right (by omega : 1 ≤ q) (not_lt.mp hrn)).trans hpow_le
        exact isListDecodable_of_pow_le _ _ (by simpa [Fintype.card_fin] using hqn)

end ZyablovPinsker

/-! ### List-decoding capacity and canonical capacity-achieving code families -/

@[expose] public section

section ListDecodingCapacity

/-- A sequence of linear codes `{C_n ⊆ F^n}` over a finite field `F` of size `q` achieves
list-decoding capacity at noise fraction `p` if
`Coding.codeRate (C_n : Set (Fin n → F)) → 1 - H_q(p)` and for every diverging list-size
function `L(n) → ∞`, there exists `ε(n) → 0` with `ε(n) ≥ 0` such that eventually `C_n` is
`(p - ε(n), L(n))`-list-decodable. -/
def AchievesListDecodingCapacity {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℝ) (C : ∀ n, TauCeti.LinearCode F (Fin n)) : Prop :=
  Filter.Tendsto (fun n ↦ Coding.codeRate (C n : Set (Fin n → F))) Filter.atTop
    (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
  ∀ L : ℕ → ℕ, Filter.Tendsto L Filter.atTop Filter.atTop →
    ∃ ε : ℕ → ℝ,
      Filter.Tendsto ε Filter.atTop (nhds 0) ∧
      ∀ᶠ n in Filter.atTop,
        0 ≤ ε n ∧ IsListDecodable (C n : Set (Fin n → F)) (p - ε n) (L n)

/-- Definitional unfolding of `InformationTheory.AchievesListDecodingCapacity`. -/
theorem achievesListDecodingCapacity_def {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (p : ℝ) (C : ∀ n, TauCeti.LinearCode F (Fin n)) :
    AchievesListDecodingCapacity p C =
      (Filter.Tendsto (fun n ↦ Coding.codeRate (C n : Set (Fin n → F))) Filter.atTop
        (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
      ∀ L : ℕ → ℕ, Filter.Tendsto L Filter.atTop Filter.atTop →
        ∃ ε : ℕ → ℝ,
          Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          ∀ᶠ n in Filter.atTop,
            0 ≤ ε n ∧ IsListDecodable (C n : Set (Fin n → F)) (p - ε n) (L n)) :=
  rfl

/-- Characterization of `InformationTheory.AchievesListDecodingCapacity`. -/
@[simp, grind =]
theorem achievesListDecodingCapacity_iff {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} {C : ∀ n, TauCeti.LinearCode F (Fin n)} :
    AchievesListDecodingCapacity p C ↔
      Filter.Tendsto (fun n ↦ Coding.codeRate (C n : Set (Fin n → F))) Filter.atTop
        (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) ∧
      ∀ L : ℕ → ℕ, Filter.Tendsto L Filter.atTop Filter.atTop →
        ∃ ε : ℕ → ℝ,
          Filter.Tendsto ε Filter.atTop (nhds 0) ∧
          ∀ᶠ n in Filter.atTop,
            0 ≤ ε n ∧ IsListDecodable (C n : Set (Fin n → F)) (p - ε n) (L n) :=
  Iff.rfl

/-- Canonical Zyablov–Pinsker linear code family over a finite field `F` for
`0 < p < 1 - 1 / |F|`, chosen via `exists_linearCode_seq_zyablovPinsker`. -/
def zyablovPinskerCodeFamily (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 < p) (hpq : p < 1 - 1 / (Fintype.card F : ℝ)) :
    ∀ n : ℕ, TauCeti.LinearCode F (Fin n) :=
  (exists_linearCode_seq_zyablovPinsker F hp0 hpq).choose

/-- For any finite field `F` and `p ∈ (0, 1 - 1 / |F|)`, the Zyablov–Pinsker linear code family
achieves list-decoding capacity at noise fraction `p`. -/
theorem zyablovPinskerCodeFamily_achievesListDecodingCapacity
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 < p) (hpq : p < 1 - 1 / (Fintype.card F : ℝ)) :
    AchievesListDecodingCapacity p (zyablovPinskerCodeFamily F hp0 hpq) := by
  obtain ⟨δ, hδ0, hrate, hdist, hlist⟩ :=
    (exists_linearCode_seq_zyablovPinsker F hp0 hpq).choose_spec
  refine ⟨?_, hlist⟩
  simpa [zyablovPinskerCodeFamily, codingCodeRate_linearCode_eq_finrank_div] using hrate

/-- At the threshold `p = (|F| - 1) / |F|`, the repetition code family
`fun n ↦ TauCeti.repetitionCode F (Fin n)` achieves list-decoding capacity. -/
theorem repetitionCode_achievesListDecodingCapacity
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    AchievesListDecodingCapacity (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))
      (fun n ↦ TauCeti.repetitionCode F (Fin n)) := by
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by positivity
  have h_thr_eq :
      1 - 1 / (Fintype.card F : ℝ) = ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) := by
    field_simp [hq0.ne']
  have hH_eq :
      Real.qaryEntropy (Fintype.card F) (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) /
        Real.log (Fintype.card F) = 1 := by
    rw [← h_thr_eq, qaryEntropy_one_sub_inv_div_log hq2]
  have h_rep_card : ∀ n : ℕ, 1 ≤ n →
      Nat.card (TauCeti.repetitionCode F (Fin n) : Set (Fin n → F)) = Fintype.card F := by
    intro n hn
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    change Nat.card (TauCeti.repetitionCode F (Fin n)) = Fintype.card F
    have h1 := TauCeti.natCard_repetitionCode (R := F) (ι := Fin n)
    rwa [Nat.card_eq_fintype_card (α := F)] at h1
  refine ⟨?_, ?_⟩
  · rw [hH_eq, sub_self]
    have h_ev :
        ∀ᶠ n : ℕ in Filter.atTop,
          Coding.codeRate (TauCeti.repetitionCode F (Fin n) : Set (Fin n → F)) =
            1 / (n : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      rw [Coding.codeRate_def, h_rep_card n hn, Fintype.card_fin]
      have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr hq2
      rw [Real.logb_self_eq_one hq1]
    have h_lim :
        Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop
    exact h_lim.congr' (h_ev.mono fun _ h ↦ h.symm)
  · intro L hL
    refine ⟨fun _ ↦ 0, tendsto_const_nhds, ?_⟩
    filter_upwards [hL.eventually (Filter.eventually_ge_atTop (Fintype.card F)),
      Filter.eventually_ge_atTop 1] with n hLn hn
    refine ⟨le_rfl, ?_⟩
    rw [sub_zero, isListDecodable_iff_ncard_hammingDist]
    intro w
    have hsub :
        {c ∈ (TauCeti.repetitionCode F (Fin n) : Set (Fin n → F)) |
          (hammingDist w c : ℝ) ≤
            (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) * Fintype.card (Fin n)} ⊆
          (TauCeti.repetitionCode F (Fin n) : Set (Fin n → F)) :=
      fun _ hc ↦ hc.1
    have h_ncard_le :
        ({c ∈ (TauCeti.repetitionCode F (Fin n) : Set (Fin n → F)) |
          (hammingDist w c : ℝ) ≤
            (((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) * Fintype.card (Fin n)}).ncard ≤
          Nat.card (TauCeti.repetitionCode F (Fin n) : Set (Fin n → F)) := by
      rw [← Nat.card_coe_set_eq]
      exact Set.ncard_le_ncard hsub (Set.toFinite _)
    have hcard := h_rep_card n hn
    omega

/-- No sequence of linear codes over `F` can achieve list-decoding capacity at noise fraction
`p ∈ ((|F| - 1) / |F|, 1)`. -/
theorem not_achievesListDecodingCapacity_of_gt_threshold
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp1 : p < 1)
    (hpq : ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) < p)
    (C : ∀ n, TauCeti.LinearCode F (Fin n)) :
    ¬ AchievesListDecodingCapacity p C := by
  intro hCap
  have hq2 : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq0 : (0 : ℝ) < (Fintype.card F : ℝ) := by positivity
  have hq1 : (1 : ℝ) < (Fintype.card F : ℝ) := Nat.one_lt_cast.mpr hq2
  have h_thr_eq :
      1 - 1 / (Fintype.card F : ℝ) = ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) := by
    field_simp [hq0.ne']
  have hpq' : 1 - 1 / (Fintype.card F : ℝ) < p := by rwa [h_thr_eq]
  have hp0 : 0 ≤ p := by
    have hinv : 1 / (Fintype.card F : ℝ) ≤ 1 := (div_le_one hq0).mpr hq1.le
    linarith
  obtain ⟨ε, hε, hε_ev⟩ := hCap.2 (fun n ↦ n) Filter.tendsto_id
  have hL_rate :
      Filter.Tendsto (fun n : ℕ ↦ Real.logb (Fintype.card F) (n : ℝ) / (n : ℝ))
        Filter.atTop (nhds 0) := by
    have h_log_div :
        Filter.Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) := by
      have h0 :
          Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ (1 : ℝ)) Filter.atTop (nhds 0) :=
        Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero |>.congr fun x ↦ by
          simp [Real.rpow_one]
      exact (h0.comp tendsto_natCast_atTop_atTop).congr fun n ↦ by simp [Real.rpow_one]
    have h_eq :
        (fun n : ℕ ↦ Real.logb (Fintype.card F) (n : ℝ) / (n : ℝ)) =
          fun n : ℕ ↦ (Real.log (n : ℝ) / (n : ℝ)) / Real.log (Fintype.card F) := by
      ext n
      rw [Real.logb, div_right_comm]
    rw [h_eq]
    simpa using h_log_div.div_const (Real.log (Fintype.card F))
  have hR :
      Filter.Tendsto
        (fun n : ℕ ↦ Real.logb (Fintype.card F) (Nat.card (C n : Set (Fin n → F))) / n)
        Filter.atTop
        (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) := by
    simpa [Coding.codeRate_def, Fintype.card_fin] using hCap.1
  have hle : 1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F) ≤ 0 :=
    rate_le_zero_of_isListDecodable_of_gt_threshold hq2 hpq' hR hε hL_rate
      (hε_ev.mono fun _ h ↦ h.2)
  have hlt : Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F) < 1 :=
    qaryEntropy_div_log_lt_one hq2 hp0 hp1.le hpq'.ne'
  linarith

end ListDecodingCapacity

end

end InformationTheory

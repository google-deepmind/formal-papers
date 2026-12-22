/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.LatticeFlow.Basic

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Discrete Divergence Flows on Integer Lattices: `L¹`/`L²` Energy Bounds and Smoothed Flows

Sharp dimension-dependent `L¹` and `L²` energy bounds for the Jara–Menezes dyadic discrete
divergence flow `Ψ_ℓ` (`latticeFlow`) on `ℤ^d` (`Fin d → ℤ`, `[NeZero d]`), together with the
convolved flow `Ψ_ℓ * p_ℓ` (`convolvedLatticeFlow`), the full smoothed flow
`Φ_ℓ = Ψ_ℓ + Ψ_ℓ * p_ℓ` (`smoothedLatticeFlow`) connecting `δ₀` to the self-convolved box kernel
`q_ℓ = p_ℓ * p_ℓ` (`boxUniformConv`), local finite-set `L¹` bounds, global `L¹` conservation and
`L²` Cauchy–Schwarz contraction, and explicit non-vacuity witnesses in dimensions `d = 1, 2, 3`.

## Main declarations

In `namespace ProbabilityTheory`:
- **Dyadic flow `L¹` and `L²` bounds**: `sum_boxStepFlow_le`, `exists_latticeFlow_l1_bound`
  (`≤ C_d * ℓ`), and `exists_latticeFlow_l2_bound` (`≤ C_d * jaraMenezesGauge d ℓ`).
- **Convolved and smoothed flows**: `convolvedLatticeFlow` (`Ψ_ℓ * p_ℓ`) and
  `smoothedLatticeFlow` (`Φ_ℓ = Ψ_ℓ + Ψ_ℓ * p_ℓ`), satisfying antisymmetry, forward-bond
  nonnegativity, exact divergence connecting `δ₀` to `boxUniformConv d ℓ`, support inside
  `latticeBlock d (2 * ℓ - 1)`, local box `L¹` bound `sum_abs_convolvedLatticeFlow_le`, exact
  `L¹` conservation `sum_abs_convolvedLatticeFlow_eq`, `L²` contraction
  `sum_sq_convolvedLatticeFlow_le`, global `L¹` bounds `≤ C * ℓ`, and global `L²` bounds
  `≤ C * jaraMenezesGauge d ℓ`.
- **Non-vacuity witnesses**: `latticeFlow_witness_dim1`, `latticeFlow_witness_dim2`, and
  `latticeFlow_witness_dim3` in dimensions `d = 1, 2, 3`.

## References

* Florent Barret, Niccolo Torri, *Hydrodynamic limit of the Schelling model with spontaneous
  Glauber and Kawasaki dynamics*, arXiv:2302.09866 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace ProbabilityTheory

/-! ### 1. Sharp `L¹` and `L²` Energy Bounds for `latticeFlow` -/

section DyadicEnergy

/-- `L¹` bound for a single scale step `boxStepFlow d m n`. -/
theorem sum_boxStepFlow_le {d m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ x ∈ latticeBlock d n, ∑ k : Fin d, |boxStepFlow d m n x (x + latticeBasis k)| ≤
      (d : ℝ) * ((n : ℝ) / (m : ℝ)) ^ (d - 1) * (n : ℝ) := by
  calc
    ∑ x ∈ latticeBlock d n, ∑ k : Fin d, |boxStepFlow d m n x (x + latticeBasis k)|
        ≤ ∑ _x ∈ latticeBlock d n, ∑ _k : Fin d, ((m : ℝ) ^ (d - 1))⁻¹ :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun k _ ↦ by
            rw [abs_of_nonneg (boxStepFlow_nonneg hm hmn x k)]; exact boxStepFlow_le hm hmn x k
    _ = ((n : ℝ) ^ d) * ((d : ℝ) * ((m : ℝ) ^ (d - 1))⁻¹) := by simp [card_latticeBlock]
    _ = (d : ℝ) * ((n : ℝ) / (m : ℝ)) ^ (d - 1) * (n : ℝ) := by
          cases d with
          | zero => simp
          | succ d' => rw [Nat.add_sub_cancel, div_pow, div_eq_mul_inv, pow_succ]; ring

/-- Sharp `L¹` bound for `latticeFlow d ℓ`: `∑_{x ∈ Λ_ℓ} ∑_k |Ψ_ℓ(x, x + e_k)| ≤ C_d * ℓ`. -/
theorem exists_latticeFlow_l1_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ℓ ≥ 1,
      ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, |latticeFlow d ℓ x (x + latticeBasis k)| ≤
        C * (ℓ : ℝ) := by
  refine ⟨(d : ℝ) * (2 : ℝ) ^ d * 2, by
    have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d); positivity, fun ℓ hℓ ↦ ?_⟩
  have h0 : ℓ ≠ 0 := by omega
  set K := Nat.log 2 ℓ
  have h2K_le : 2 ^ K ≤ ℓ := Nat.pow_log_le_self 2 h0
  have hℓ_lt : ℓ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
  have hstep_sum : ∀ x ∈ latticeBlock d ℓ, ∀ k : Fin d,
      |latticeFlow d ℓ x (x + latticeBasis k)| =
        (∑ s ∈ Finset.range K, |boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis k)|) +
          |boxStepFlow d (2 ^ K) ℓ x (x + latticeBasis k)| := fun x _ k ↦ by
    rw [abs_of_nonneg (latticeFlow_nonneg d ℓ x k)]
    simp only [latticeFlow_def, h0, ↓reduceIte]
    congr 1
    · exact Finset.sum_congr rfl fun s _ ↦
        (abs_of_nonneg (boxStepFlow_nonneg (Nat.one_le_pow s 2 (by norm_num))
          (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)) x k)).symm
    · exact (abs_of_nonneg (boxStepFlow_nonneg (Nat.one_le_pow K 2 (by norm_num))
        h2K_le x k)).symm
  rw [Finset.sum_congr rfl fun x hx ↦ Finset.sum_congr rfl fun k _ ↦ hstep_sum x hx k]
  simp_rw [Finset.sum_add_distrib]
  have hdyad :
      ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, ∑ s ∈ Finset.range K,
          |boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis k)| ≤
        (d : ℝ) * (2 : ℝ) ^ (d - 1) * (2 * (2 ^ K : ℝ)) := by
    calc
      ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, ∑ s ∈ Finset.range K,
            |boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis k)|
          = ∑ s ∈ Finset.range K, ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d,
              |boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis k)| := by
            simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.range K)]; rw [Finset.sum_comm]
      _ = ∑ s ∈ Finset.range K, ∑ x ∈ latticeBlock d (2 ^ (s + 1)), ∑ k : Fin d,
            |boxStepFlow d (2 ^ s) (2 ^ (s + 1)) x (x + latticeBasis k)| := by
            refine Finset.sum_congr rfl fun s hs ↦ ?_
            have hle : 2 ^ (s + 1) ≤ ℓ :=
              (Nat.pow_le_pow_right (by norm_num) (Finset.mem_range.mp hs)).trans h2K_le
            rw [Finset.sum_subset (latticeBlock_mono hle)]
            intro x _ hxnot
            exact Finset.sum_eq_zero fun k _ ↦ by
              rw [boxStepFlow_eq_zero_of_not_mem (Nat.one_le_pow s 2 (by norm_num))
                (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)) (fun h ↦ hxnot h.1), abs_zero]
      _ ≤ ∑ s ∈ Finset.range K,
            (d : ℝ) * (((2 ^ (s + 1) : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ)) ^ (d - 1) *
              ((2 ^ (s + 1) : ℕ) : ℝ) :=
            Finset.sum_le_sum fun s _ ↦ sum_boxStepFlow_le (Nat.one_le_pow s 2 (by norm_num))
              (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s))
      _ = (d : ℝ) * (2 : ℝ) ^ (d - 1) * (2 * ∑ s ∈ Finset.range K, (2 : ℝ) ^ s) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun s _ ↦ ?_
            have h2s : ((2 : ℝ) ^ s) ≠ 0 := by positivity
            have hdiv : ((2 ^ (s + 1) : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ) = 2 := by
              push_cast; rw [pow_succ, mul_div_cancel_left₀ _ h2s]
            rw [hdiv]; push_cast; rw [pow_succ]; ring
      _ ≤ (d : ℝ) * (2 : ℝ) ^ (d - 1) * (2 * (2 ^ K : ℝ)) := by
            have hgeom : ∑ s ∈ Finset.range K, (2 : ℝ) ^ s = (2 : ℝ) ^ K - 1 := by
              rw [geom_sum_eq (by norm_num : (2 : ℝ) ≠ 1)]; norm_num
            rw [hgeom]
            have : 0 ≤ (d : ℝ) * (2 : ℝ) ^ (d - 1) := by positivity
            nlinarith
  have hlast :
      ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, |boxStepFlow d (2 ^ K) ℓ x (x + latticeBasis k)| ≤
        (d : ℝ) * (2 : ℝ) ^ (d - 1) * (ℓ : ℝ) := by
    refine (sum_boxStepFlow_le (Nat.one_le_pow K 2 (by norm_num)) h2K_le).trans ?_
    have hratio : (ℓ : ℝ) / ((2 ^ K : ℕ) : ℝ) ≤ 2 := by
      rw [div_le_iff₀ (by positivity)]
      have hcast : (ℓ : ℝ) ≤ ((2 ^ (K + 1) : ℕ) : ℝ) := Nat.cast_le.mpr (le_of_lt hℓ_lt)
      push_cast at hcast ⊢; linarith [pow_succ (2 : ℝ) K]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio (d - 1))
        (Nat.cast_nonneg d)) (Nat.cast_nonneg ℓ)
  have h2K_real : (2 : ℝ) ^ K ≤ (ℓ : ℝ) := by exact_mod_cast h2K_le
  have hpow_d : (2 : ℝ) ^ (d - 1) * 2 = (2 : ℝ) ^ d := by
    cases d with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ d' => rw [Nat.add_sub_cancel, pow_succ]
  have hcoeff : 0 ≤ (d : ℝ) * (2 : ℝ) ^ (d - 1) := by positivity
  have hℓ0 : 0 ≤ (ℓ : ℝ) := Nat.cast_nonneg ℓ
  have h4 : (d : ℝ) * (2 : ℝ) ^ d * 2 * (ℓ : ℝ) =
      (d : ℝ) * (2 : ℝ) ^ (d - 1) * (4 * (ℓ : ℝ)) := by rw [← hpow_d]; ring
  rw [h4]
  nlinarith

/-- Geometric sum bound `∑_{t < N} (2⁻¹)^t ≤ 2`. -/
private lemma geom_sum_half_le_two (N : ℕ) :
    ∑ t ∈ Finset.range N, ((2 : ℝ)⁻¹) ^ t ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (2 : ℝ)⁻¹ ≠ 1)]
  have hpow : 0 ≤ ((2 : ℝ)⁻¹) ^ N := by positivity
  have heq : (((2 : ℝ)⁻¹) ^ N - 1) / ((2 : ℝ)⁻¹ - 1) = 2 - 2 * ((2 : ℝ)⁻¹) ^ N := by ring
  linarith

/-- Geometric-tail bound for dyadic sums `∑_{s = r}^K (2^s)^(-(d - 1)) ≤ 2 * (2^r)^(-(d - 1))`
when `d ≥ 2`. -/
private lemma sum_dyadic_tail_le {d r K : ℕ} (hd : 2 ≤ d) :
    ∑ s ∈ Finset.Icc r K, (((2 ^ s : ℕ) : ℝ) ^ (d - 1))⁻¹ ≤
      2 * (((2 ^ r : ℕ) : ℝ) ^ (d - 1))⁻¹ := by
  by_cases hrK : r ≤ K
  · have hshift : ∑ s ∈ Finset.Icc r K, (((2 ^ s : ℕ) : ℝ) ^ (d - 1))⁻¹ =
        (((2 ^ r : ℕ) : ℝ) ^ (d - 1))⁻¹ *
          ∑ t ∈ Finset.range (K - r + 1), (((2 : ℝ) ^ (d - 1))⁻¹) ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun s _ ↦ s - r)
        (fun s hs ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hs; omega))
        (fun s₁ hs₁ s₂ hs₂ h ↦ by
          have := (Finset.mem_Icc.mp hs₁).1; have := (Finset.mem_Icc.mp hs₂).1; omega)
        (fun t ht ↦ ⟨r + t, Finset.mem_Icc.mpr
          ⟨by omega, by have := Finset.mem_range.mp ht; omega⟩, by omega⟩)
        (fun s hs ↦ ?_)
      have hpow : s = r + (s - r) := by have := (Finset.mem_Icc.mp hs).1; omega
      push_cast
      conv_lhs => rw [hpow, pow_add, mul_pow, mul_inv]
      rw [inv_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (s - r) (d - 1)]
    rw [hshift]
    have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 1) := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ d - 1 by omega)
    have hq_le : ((2 : ℝ) ^ (d - 1))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2le
    have hgeom : ∑ t ∈ Finset.range (K - r + 1), (((2 : ℝ) ^ (d - 1))⁻¹) ^ t ≤ 2 :=
      (Finset.sum_le_sum fun t _ ↦ pow_le_pow_left₀ (by positivity) hq_le t).trans
        (geom_sum_half_le_two _)
    have hpref : 0 ≤ (((2 ^ r : ℕ) : ℝ) ^ (d - 1))⁻¹ := by positivity
    nlinarith
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

/-- Upper bound `Nat.log 2 ℓ + 1 ≤ 2 * (1 + Real.log (max 1 ℓ))` for `ℓ ≥ 1`. -/
private lemma nat_log_two_add_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((Nat.log 2 ℓ + 1 : ℕ) : ℝ) ≤ 2 * (1 + Real.log (max 1 (ℓ : ℝ))) := by
  have h2K : ((2 ^ Nat.log 2 ℓ : ℕ) : ℝ) ≤ (ℓ : ℝ) :=
    Nat.cast_le.mpr (Nat.pow_log_le_self 2 (by omega))
  rw [max_eq_right (Nat.one_le_cast.mpr hℓ)]
  have hlog_le : (Nat.log 2 ℓ : ℝ) * Real.log 2 ≤ Real.log (ℓ : ℝ) := by
    have h := Real.log_le_log (by positivity : (0 : ℝ) < ((2 ^ Nat.log 2 ℓ : ℕ) : ℝ)) h2K
    push_cast at h; rwa [Real.log_pow] at h
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hK_nonneg : 0 ≤ (Nat.log 2 ℓ : ℝ) := Nat.cast_nonneg _
  push_cast; nlinarith

/-- In dimension `d = 1`, `latticeFlow 1 ℓ x (x + e₀)` collapses to `flow1D 1 ℓ (x 0)` on `Λ_ℓ`. -/
private lemma latticeFlow_dim1_eq_flow1D {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {x : Fin 1 → ℤ}
    (hx : x ∈ latticeBlock 1 ℓ) :
    latticeFlow 1 ℓ x (x + latticeBasis (0 : Fin 1)) = flow1D 1 ℓ (x 0) := by
  have h0 : ℓ ≠ 0 := by omega
  have hx0 : 0 ≤ x 0 ∧ x 0 < (ℓ : ℤ) := mem_latticeBlock.mp hx 0
  have hstep1 : ∀ m n : ℕ, boxStepFlow 1 m n x (x + latticeBasis 0) = flow1D m n (x 0) :=
    fun m n ↦ by
      rw [boxStepFlow_add_basis, boxStepFlowDir_def]
      have hlt : Finset.univ.filter (· < (0 : Fin 1)) = ∅ := by ext j; simp
      have hgt : Finset.univ.filter ((0 : Fin 1) < ·) = ∅ := by ext j; simp [Fin.eq_zero j]
      rw [hlt, hgt]; simp
  have hflow_sum : ∀ m n : ℕ, 1 ≤ m → m ≤ n →
      flow1D m n (x 0) =
        ∑ b ∈ Finset.Icc (0 : ℤ) (x 0), (boxUniform1D m b - boxUniform1D n b) := by
    intro m n hm hmn
    by_cases hxn : x 0 < (n : ℤ)
    · rw [flow1D_def, ite_eq_left ⟨hx0.1, hxn⟩]
    · rw [flow1D_eq_zero_of_not_mem hm hmn (Or.inr (by omega)), Finset.sum_sub_distrib]
      have hsub : ∀ p : ℕ, p ≤ n → Finset.Ico (0 : ℤ) (p : ℤ) ⊆ Finset.Icc (0 : ℤ) (x 0) :=
        fun p hp _ hb ↦ Finset.mem_Icc.mpr
          ⟨(Finset.mem_Ico.mp hb).1, by have := (Finset.mem_Ico.mp hb).2; omega⟩
      rw [← Finset.sum_subset (hsub m hmn) (fun _ _ hbn ↦
        boxUniform1D_of_not_mem fun h ↦ hbn (Finset.mem_Ico.mpr h)),
        ← Finset.sum_subset (hsub n le_rfl) (fun _ _ hbn ↦
        boxUniform1D_of_not_mem fun h ↦ hbn (Finset.mem_Ico.mpr h)),
        sum_boxUniform1D hm, sum_boxUniform1D (le_trans hm hmn), sub_self]
  simp only [latticeFlow_def, h0, ↓reduceIte, hstep1]
  have hterm : ∀ s ∈ Finset.range (Nat.log 2 ℓ),
      flow1D (2 ^ s) (2 ^ (s + 1)) (x 0) =
        (∑ b ∈ Finset.Icc (0 : ℤ) (x 0), boxUniform1D (2 ^ s) b) -
        (∑ b ∈ Finset.Icc (0 : ℤ) (x 0), boxUniform1D (2 ^ (s + 1)) b) := fun s _ ↦ by
    rw [hflow_sum _ _ (Nat.one_le_pow s 2 (by norm_num))
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ s)), Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl hterm,
    Finset.sum_range_sub' (fun s ↦ ∑ b ∈ Finset.Icc (0 : ℤ) (x 0), boxUniform1D (2 ^ s) b),
    hflow_sum _ _ (Nat.one_le_pow _ 2 (by norm_num)) (Nat.pow_log_le_self 2 h0),
    Finset.sum_sub_distrib, pow_zero, flow1D_def, ite_eq_left hx0,
    Finset.sum_sub_distrib]
  ring

/-- Sharp `L²` bound for `latticeFlow d ℓ`:
`∑_{x ∈ Λ_ℓ} ∑_k Ψ_ℓ(x, x + e_k)^2 ≤ C_d * jaraMenezesGauge d ℓ`. -/
theorem exists_latticeFlow_l2_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ℓ ≥ 1,
      ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 ≤
        C * jaraMenezesGauge d ℓ := by
  by_cases hd1 : d = 1
  · subst hd1
    refine ⟨4, by norm_num, fun ℓ hℓ ↦ ?_⟩
    rw [jaraMenezesGauge_one]
    calc
      ∑ x ∈ latticeBlock 1 ℓ, ∑ k : Fin 1, (latticeFlow 1 ℓ x (x + latticeBasis k)) ^ 2
          ≤ ∑ _x ∈ latticeBlock 1 ℓ, ∑ _k : Fin 1, (1 : ℝ) :=
            Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun k _ ↦ by
              have hk : k = 0 := Subsingleton.elim k 0; subst hk
              have hnn := latticeFlow_nonneg 1 ℓ x 0
              have hle : latticeFlow 1 ℓ x (x + latticeBasis 0) ≤ 1 := by
                rw [latticeFlow_dim1_eq_flow1D hℓ hx]; exact flow1D_le_one le_rfl (x 0)
              nlinarith
      _ = (ℓ : ℝ) := by simp [card_latticeBlock]
      _ ≤ 4 * (ℓ : ℝ) := by linarith
  · have hd2 : 2 ≤ d := by have := NeZero.pos d; omega
    refine ⟨(d : ℝ) * 8 * (2 : ℝ) ^ d * 4, by
      have : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (NeZero.pos d); positivity, fun ℓ hℓ ↦ ?_⟩
    set K := Nat.log 2 ℓ
    have hℓ_lt : ℓ < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num) ℓ
    let shell : ℕ → Finset (Fin d → ℤ) := fun r ↦
      if r = 0 then latticeBlock d 1
      else latticeBlock d (2 ^ r) \ latticeBlock d (2 ^ (r - 1))
    have hdisj_lt : ∀ {a b : ℕ}, a < b → Disjoint (shell a) (shell b) := by
      intro a b hlt
      have hb0 : b ≠ 0 := by omega
      rw [Finset.disjoint_left]
      intro x hxa hxb
      simp only [shell, hb0, ↓reduceIte, Finset.mem_sdiff] at hxb
      apply hxb.2
      by_cases ha0 : a = 0
      · subst ha0; simp only [shell, ↓reduceIte] at hxa
        exact latticeBlock_mono (Nat.one_le_pow _ 2 (by norm_num)) hxa
      · simp only [shell, ha0, ↓reduceIte, Finset.mem_sdiff] at hxa
        exact latticeBlock_mono (Nat.pow_le_pow_right (by norm_num) (by omega)) hxa.1
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 2))) shell :=
      fun _ _ _ _ hab ↦ (lt_or_gt_of_ne hab).elim hdisj_lt fun h ↦ (hdisj_lt h).symm
    have hcover : latticeBlock d ℓ ⊆ (Finset.range (K + 2)).biUnion shell := by
      intro x hx
      rw [Finset.mem_biUnion]
      by_cases hx1 : x ∈ latticeBlock d 1
      · exact ⟨0, Finset.mem_range.mpr (by omega), by simp [shell, hx1]⟩
      · have hex : ∃ m : ℕ, 1 ≤ m ∧ m ≤ K + 1 ∧ x ∈ latticeBlock d (2 ^ m) :=
          ⟨K + 1, by omega, le_rfl, latticeBlock_mono (le_of_lt hℓ_lt) hx⟩
        let m := Nat.find hex
        have hm := Nat.find_spec hex
        have hprev : x ∉ latticeBlock d (2 ^ (m - 1)) := by
          by_cases hm1 : m = 1
          · simpa [hm1] using hx1
          · exact fun hmem ↦ Nat.find_min hex (by omega : m - 1 < m) ⟨by omega, by omega, hmem⟩
        have hm0 : m ≠ 0 := by omega
        exact ⟨m, Finset.mem_range.mpr (by omega), by
          simp only [shell, hm0, ↓reduceIte, Finset.mem_sdiff]; exact ⟨hm.2.2, hprev⟩⟩
    have hshell_bound : ∀ r ∈ Finset.range (K + 2),
        ∑ x ∈ shell r, ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 ≤
          (d : ℝ) * 4 * (2 : ℝ) ^ d * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 2))⁻¹ := fun r _ ↦ by
      by_cases hr0 : r = 0
      · subst hr0
        have hpt : ∀ x ∈ shell 0, ∀ k : Fin d,
            (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 ≤ 4 := fun x _ k ↦ by
          have hnn := latticeFlow_nonneg d ℓ x k
          have hle : latticeFlow d ℓ x (x + latticeBasis k) ≤ 2 :=
            (latticeFlow_le_full_sum hℓ x k).trans
              (by simpa using sum_dyadic_tail_le (d := d) (r := 0) (K := K) hd2)
          nlinarith
        calc
          ∑ x ∈ shell 0, ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2
              ≤ ∑ _x ∈ shell 0, ∑ _k : Fin d, (4 : ℝ) :=
                Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun k _ ↦ hpt x hx k
          _ = (d : ℝ) * 4 := by simp [shell, card_latticeBlock]
          _ ≤ (d : ℝ) * 4 * (2 : ℝ) ^ d * (((2 ^ (0 - 1) : ℕ) : ℝ) ^ (d - 2))⁻¹ := by
                have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ d := by
                  exact_mod_cast Nat.one_le_pow d 2 (by norm_num)
                have hd0 : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
                simp only [Nat.zero_sub, pow_zero, Nat.cast_one, one_pow, inv_one, mul_one]
                nlinarith
      · have hpt : ∀ x ∈ shell r, ∀ k : Fin d,
            (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 ≤
              4 * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ 2 := fun x hx k ↦ by
          simp only [shell, hr0, ↓reduceIte, Finset.mem_sdiff] at hx
          have hex : ∃ j : Fin d, ((2 ^ (r - 1) : ℕ) : ℤ) ≤ x j := by
            have hnot := hx.2; rw [mem_latticeBlock] at hnot; push Not at hnot
            rcases hnot with ⟨j, hj⟩
            exact ⟨j, hj (mem_latticeBlock.mp hx.1 j).1⟩
          have hle : latticeFlow d ℓ x (x + latticeBasis k) ≤
              2 * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 1))⁻¹ :=
            (latticeFlow_le_shell_sum hℓ hex k).trans (sum_dyadic_tail_le hd2)
          calc
            (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2
                ≤ (2 * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 1))⁻¹) ^ 2 :=
                  pow_le_pow_left₀ (latticeFlow_nonneg d ℓ x k) hle 2
            _ = 4 * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ 2 := by ring
        have hcard : (shell r).card ≤ (2 ^ r) ^ d := by
          simp only [shell, hr0, ↓reduceIte]
          exact (Finset.card_le_card Finset.sdiff_subset).trans (by rw [card_latticeBlock])
        calc
          ∑ x ∈ shell r, ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2
              ≤ ∑ _x ∈ shell r, ∑ _k : Fin d,
                  (4 * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ 2) :=
                Finset.sum_le_sum fun x hx ↦ Finset.sum_le_sum fun k _ ↦ hpt x hx k
          _ = ((shell r).card : ℝ) * ((d : ℝ) *
                (4 * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ 2)) := by simp
          _ ≤ (((2 ^ r) ^ d : ℕ) : ℝ) * ((d : ℝ) *
                (4 * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 1))⁻¹ ^ 2)) :=
                mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) (by positivity)
          _ = (d : ℝ) * 4 * (2 : ℝ) ^ d * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 2))⁻¹ := by
                let a : ℝ := ((2 ^ (r - 1) : ℕ) : ℝ)
                have h2r : ((2 ^ r : ℕ) : ℝ) = 2 * a := by
                  have hreq : r = (r - 1) + 1 := by omega
                  rw [hreq, pow_succ, Nat.cast_mul, Nat.cast_ofNat, mul_comm]
                have hcast1 : (((2 ^ r) ^ d : ℕ) : ℝ) = (2 * a) ^ d := by
                  rw [Nat.cast_pow, h2r]
                rw [hcast1]
                have hpow_d1 : 2 * (d - 1) = (d - 2) + d := by omega
                have ha_ne : a ≠ 0 := by positivity
                have halg : (2 * a) ^ d * (a ^ (d - 1))⁻¹ ^ 2 =
                    (2 : ℝ) ^ d * (a ^ (d - 2))⁻¹ := by
                  have had_ne : a ^ d ≠ 0 := pow_ne_zero d ha_ne
                  rw [mul_pow, ← inv_pow, ← pow_mul, mul_comm (d - 1) 2, hpow_d1, pow_add,
                    inv_pow, inv_pow]
                  calc
                    (2 : ℝ) ^ d * a ^ d * ((a ^ (d - 2))⁻¹ * (a ^ d)⁻¹)
                        = (2 : ℝ) ^ d * (a ^ (d - 2))⁻¹ * (a ^ d * (a ^ d)⁻¹) := by ring
                    _ = (2 : ℝ) ^ d * (a ^ (d - 2))⁻¹ := by rw [mul_inv_cancel₀ had_ne, mul_one]
                calc
                  ((2 * a) ^ d) * ((d : ℝ) * (4 * (a ^ (d - 1))⁻¹ ^ 2))
                      = (d : ℝ) * 4 * ((2 * a) ^ d * (a ^ (d - 1))⁻¹ ^ 2) := by ring
                  _ = (d : ℝ) * 4 * ((2 : ℝ) ^ d * (a ^ (d - 2))⁻¹) := by rw [halg]
                  _ = (d : ℝ) * 4 * (2 : ℝ) ^ d * (a ^ (d - 2))⁻¹ := by ring
    have htotal :
        ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 ≤
          (d : ℝ) * 4 * (2 : ℝ) ^ d *
            ∑ r ∈ Finset.range (K + 2), (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 2))⁻¹ := by
      calc
        ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2
            ≤ ∑ x ∈ (Finset.range (K + 2)).biUnion shell,
                ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        _ = ∑ r ∈ Finset.range (K + 2),
              ∑ x ∈ shell r, ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 :=
              Finset.sum_biUnion hdisj
        _ ≤ ∑ r ∈ Finset.range (K + 2),
              (d : ℝ) * 4 * (2 : ℝ) ^ d * (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 2))⁻¹ :=
              Finset.sum_le_sum hshell_bound
        _ = (d : ℝ) * 4 * (2 : ℝ) ^ d *
              ∑ r ∈ Finset.range (K + 2), (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 2))⁻¹ :=
              (Finset.mul_sum _ _ _).symm
    have hcoeff_nonneg : 0 ≤ (d : ℝ) * 4 * (2 : ℝ) ^ d := by positivity
    by_cases hd2_eq : d = 2
    · subst hd2_eq
      rw [jaraMenezesGauge_two]
      have hsum2 : ∑ r ∈ Finset.range (K + 2), (((2 ^ (r - 1) : ℕ) : ℝ) ^ (2 - 2))⁻¹ =
          ((K + 2 : ℕ) : ℝ) := by simp
      have hK_bd : ((K + 2 : ℕ) : ℝ) ≤ 4 * (1 + Real.log (max 1 (ℓ : ℝ))) := by
        have h1 := nat_log_two_add_one_le hℓ
        have hlog0 : 0 ≤ Real.log (max 1 (ℓ : ℝ)) := Real.log_nonneg (le_max_left 1 _)
        push_cast at h1 ⊢; linarith
      have hpos : 0 ≤ 1 + Real.log (max 1 (ℓ : ℝ)) := by
        linarith [Real.log_nonneg (le_max_left (1 : ℝ) (ℓ : ℝ))]
      calc
        ∑ x ∈ latticeBlock 2 ℓ, ∑ k : Fin 2, (latticeFlow 2 ℓ x (x + latticeBasis k)) ^ 2
            ≤ (2 : ℝ) * 4 * (2 : ℝ) ^ 2 * ((K + 2 : ℕ) : ℝ) := by simpa [hsum2] using htotal
        _ ≤ (2 : ℝ) * 4 * (2 : ℝ) ^ 2 * (4 * (1 + Real.log (max 1 (ℓ : ℝ)))) :=
              mul_le_mul_of_nonneg_left hK_bd (by positivity)
        _ ≤ (2 : ℝ) * 8 * (2 : ℝ) ^ 2 * 4 * (1 + Real.log (max 1 (ℓ : ℝ))) := by linarith
    · have hd3 : 3 ≤ d := by omega
      rw [jaraMenezesGauge_of_three_le hd3, mul_one]
      have hsum3 : ∑ r ∈ Finset.range (K + 2), (((2 ^ (r - 1) : ℕ) : ℝ) ^ (d - 2))⁻¹ ≤ 3 := by
        have hsplit : Finset.range (K + 2) = insert 0 ((Finset.range (K + 1)).image (· + 1)) := by
          ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
          cases r <;> simp
        rw [hsplit, Finset.sum_insert (by simp),
          Finset.sum_image fun _ _ _ _ h ↦ Nat.succ.inj h]
        simp only [Nat.zero_sub, pow_zero, Nat.cast_one, one_pow, inv_one, Nat.succ_sub_one]
        have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ (d - 2) := by
          simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (show 1 ≤ d - 2 by omega)
        have hq_le : ((2 : ℝ) ^ (d - 2))⁻¹ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h2le
        have hgeom : ∑ m ∈ Finset.range (K + 1), (((2 ^ m : ℕ) : ℝ) ^ (d - 2))⁻¹ ≤ 2 := by
          have hrew : ∑ m ∈ Finset.range (K + 1), (((2 ^ m : ℕ) : ℝ) ^ (d - 2))⁻¹ =
              ∑ m ∈ Finset.range (K + 1), (((2 : ℝ) ^ (d - 2))⁻¹) ^ m :=
            Finset.sum_congr rfl fun m _ ↦ by push_cast; rw [inv_pow, pow_right_comm]
          rw [hrew]
          exact (Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (by positivity) hq_le m).trans
            (geom_sum_half_le_two _)
        linarith
      calc
        ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2
            ≤ (d : ℝ) * 4 * (2 : ℝ) ^ d * 3 :=
              htotal.trans (mul_le_mul_of_nonneg_left hsum3 hcoeff_nonneg)
        _ ≤ (d : ℝ) * 8 * (2 : ℝ) ^ d * 4 := by
              have h4 : (d : ℝ) * 8 * (2 : ℝ) ^ d * 4 = (d : ℝ) * 4 * (2 : ℝ) ^ d * 8 := by ring
              rw [h4]; linarith

end DyadicEnergy

/-! ### 2. Convolved Flow `Ψ_ℓ * p_ℓ` and Smoothed Flow `Φ_ℓ = Ψ_ℓ + Ψ_ℓ * p_ℓ` -/

section SmoothedFlow

/-- Convolved discrete flow `Ψ_ℓ * p_ℓ` transporting `p_ℓ` to `q_ℓ = p_ℓ * p_ℓ`. -/
def convolvedLatticeFlow (d ℓ : ℕ) (x y : Fin d → ℤ) : ℝ :=
  ∑ i ∈ latticeBlock d ℓ, latticeFlow d ℓ (x - i) (y - i) * boxUniform d ℓ i

/-- Definitional expansion of `convolvedLatticeFlow`. -/
theorem convolvedLatticeFlow_def (d ℓ : ℕ) (x y : Fin d → ℤ) :
    convolvedLatticeFlow d ℓ x y =
      ∑ i ∈ latticeBlock d ℓ, latticeFlow d ℓ (x - i) (y - i) * boxUniform d ℓ i := rfl

/-- Antisymmetry of `convolvedLatticeFlow d ℓ`. -/
theorem convolvedLatticeFlow_antisymm (d ℓ : ℕ) (x y : Fin d → ℤ) :
    convolvedLatticeFlow d ℓ y x = -convolvedLatticeFlow d ℓ x y := by
  rw [convolvedLatticeFlow_def, convolvedLatticeFlow_def, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by rw [latticeFlow_antisymm, neg_mul]

/-- Nonnegativity of `convolvedLatticeFlow d ℓ` on forward bonds `x → x + e_k`. -/
theorem convolvedLatticeFlow_nonneg (d ℓ : ℕ) (x : Fin d → ℤ) (k : Fin d) :
    0 ≤ convolvedLatticeFlow d ℓ x (x + latticeBasis k) := by
  rw [convolvedLatticeFlow_def]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  have hsub : x + latticeBasis k - i = (x - i) + latticeBasis k := by abel
  rw [hsub]; exact mul_nonneg (latticeFlow_nonneg d ℓ (x - i) k) (boxUniform_nonneg d ℓ i)

/-- Exact divergence identity `flowDiv (convolvedLatticeFlow d ℓ) x = p_ℓ(x) - q_ℓ(x)`
for `ℓ ≥ 1`. -/
theorem flowDiv_convolvedLatticeFlow {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin d → ℤ) :
    flowDiv (convolvedLatticeFlow d ℓ) x = boxUniform d ℓ x - boxUniformConv d ℓ x := by
  have hfun : convolvedLatticeFlow d ℓ = fun u v ↦
      ∑ i ∈ latticeBlock d ℓ, latticeFlow d ℓ (u - i) (v - i) * boxUniform d ℓ i := rfl
  rw [hfun, flowDiv_sum]
  have hterm : ∀ i ∈ latticeBlock d ℓ,
      flowDiv (fun u v ↦ latticeFlow d ℓ (u - i) (v - i) * boxUniform d ℓ i) x =
        ((if x - i = 0 then 1 else 0) - boxUniform d ℓ (x - i)) * boxUniform d ℓ i :=
    fun i _ ↦ by
      rw [flowDiv_mul_const]; congr 1
      have hshift : flowDiv (fun u v ↦ latticeFlow d ℓ (u - i) (v - i)) x =
          flowDiv (latticeFlow d ℓ) (x - i) := by
        rw [flowDiv_def, flowDiv_def]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have h1 : x + latticeBasis k - i = (x - i) + latticeBasis k := by abel
        have h2 : x - latticeBasis k - i = (x - i) - latticeBasis k := by abel
        rw [h1, h2]
      rw [hshift, flowDiv_latticeFlow hℓ (x - i)]
  rw [Finset.sum_congr rfl hterm]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  congr 1
  · by_cases hx : x ∈ latticeBlock d ℓ
    · rw [Finset.sum_eq_single x]
      · simp [boxUniform_of_mem hx]
      · intro i _ hix; simp [sub_ne_zero.mpr (Ne.symm hix)]
      · intro hxnot; exact (hxnot hx).elim
    · rw [boxUniform_of_not_mem hx]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hne : x - i ≠ 0 := sub_ne_zero.mpr fun heq ↦ hx (heq ▸ hi)
      simp [hne]
  · rw [boxUniformConv_def]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Support of `convolvedLatticeFlow d ℓ`: vanishes on forward bond `x → x + e_k` unless both
endpoints lie in `Λ_{2ℓ - 1}`. -/
theorem convolvedLatticeFlow_eq_zero_of_not_mem {d ℓ : ℕ}
    {x : Fin d → ℤ} {k : Fin d}
    (hx : ¬ (x ∈ latticeBlock d (2 * ℓ - 1) ∧ x + latticeBasis k ∈ latticeBlock d (2 * ℓ - 1))) :
    convolvedLatticeFlow d ℓ x (x + latticeBasis k) = 0 := by
  rw [convolvedLatticeFlow_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hsub : x + latticeBasis k - i = (x - i) + latticeBasis k := by abel
  rw [hsub]
  have hzero : latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k) = 0 :=
    latticeFlow_eq_zero_of_not_mem fun hmem ↦ hx
      ⟨image_add_latticeBlock_subset hi (Finset.mem_image.mpr ⟨x - i, hmem.1, sub_add_cancel x i⟩),
        image_add_latticeBlock_subset hi (Finset.mem_image.mpr
          ⟨x + latticeBasis k - i, hsub ▸ hmem.2, sub_add_cancel (x + latticeBasis k) i⟩)⟩
  rw [hzero, zero_mul]

/-- Local box `L¹` bound for `convolvedLatticeFlow`: for any finite set `S : Finset (Fin d → ℤ)`,
`∑ j ∈ S, |convolvedLatticeFlow d ℓ j (j + e_k)| ≤ |S| * ℓ^(-d) * ∑ i ∈ Λ_ℓ, |Ψ_ℓ(i, i + e_k)|`. -/
theorem sum_abs_convolvedLatticeFlow_le {d ℓ : ℕ} (S : Finset (Fin d → ℤ)) (k : Fin d) :
    ∑ j ∈ S, |convolvedLatticeFlow d ℓ j (j + latticeBasis k)| ≤
      (S.card : ℝ) * ((ℓ : ℝ) ^ d)⁻¹ *
        ∑ i ∈ latticeBlock d ℓ, |latticeFlow d ℓ i (i + latticeBasis k)| := by
  have hterm : ∀ j ∈ S, |convolvedLatticeFlow d ℓ j (j + latticeBasis k)| ≤
      ((ℓ : ℝ) ^ d)⁻¹ * ∑ i ∈ latticeBlock d ℓ, |latticeFlow d ℓ i (i + latticeBasis k)| := by
    intro j _
    rw [abs_of_nonneg (convolvedLatticeFlow_nonneg d ℓ j k), convolvedLatticeFlow_def]
    have hrew : ∀ i ∈ latticeBlock d ℓ,
        latticeFlow d ℓ (j - i) (j + latticeBasis k - i) * boxUniform d ℓ i =
          ((ℓ : ℝ) ^ d)⁻¹ * |latticeFlow d ℓ (j - i) ((j - i) + latticeBasis k)| := fun i hi ↦ by
      have hsub : j + latticeBasis k - i = (j - i) + latticeBasis k := by abel
      rw [hsub, boxUniform_of_mem hi, abs_of_nonneg (latticeFlow_nonneg d ℓ (j - i) k), mul_comm]
    rw [Finset.sum_congr rfl hrew, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have himg : ∑ i ∈ latticeBlock d ℓ, |latticeFlow d ℓ (j - i) ((j - i) + latticeBasis k)| =
        ∑ u ∈ (latticeBlock d ℓ).image (fun i ↦ j - i),
          |latticeFlow d ℓ u (u + latticeBasis k)| :=
      (Finset.sum_image (f := fun u ↦ |latticeFlow d ℓ u (u + latticeBasis k)|)
        fun _ _ _ _ hab ↦ sub_right_inj.mp hab).symm
    rw [himg]
    have hsplit : ∑ u ∈ (latticeBlock d ℓ).image (fun i ↦ j - i),
          |latticeFlow d ℓ u (u + latticeBasis k)| =
        ∑ u ∈ ((latticeBlock d ℓ).image (fun i ↦ j - i)) ∩ latticeBlock d ℓ,
          |latticeFlow d ℓ u (u + latticeBasis k)| := by
      symm; refine Finset.sum_subset Finset.inter_subset_left fun u hu hunot ↦ ?_
      have hnot : u ∉ latticeBlock d ℓ := fun h ↦ hunot (Finset.mem_inter.mpr ⟨hu, h⟩)
      rw [latticeFlow_eq_zero_of_not_mem (fun h ↦ hnot h.1), abs_zero]
    rw [hsplit]
    exact Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right fun _ _ _ ↦ abs_nonneg _
  calc
    ∑ j ∈ S, |convolvedLatticeFlow d ℓ j (j + latticeBasis k)|
        ≤ ∑ _j ∈ S, (((ℓ : ℝ) ^ d)⁻¹ *
            ∑ i ∈ latticeBlock d ℓ, |latticeFlow d ℓ i (i + latticeBasis k)|) :=
          Finset.sum_le_sum hterm
    _ = (S.card : ℝ) * ((ℓ : ℝ) ^ d)⁻¹ *
          ∑ i ∈ latticeBlock d ℓ, |latticeFlow d ℓ i (i + latticeBasis k)| := by simp [mul_assoc]

/-- Helper: shifting a function vanishing outside `Λ_ℓ` preserves sums over `Λ_{2ℓ - 1}`. -/
private lemma sum_shift_latticeBlock {d ℓ : ℕ} {i : Fin d → ℤ} (hi : i ∈ latticeBlock d ℓ)
    {f : (Fin d → ℤ) → ℝ} (hf : ∀ u, u ∉ latticeBlock d ℓ → f u = 0) :
    ∑ x ∈ latticeBlock d (2 * ℓ - 1), f (x - i) = ∑ u ∈ latticeBlock d ℓ, f u := by
  rw [← Finset.sum_subset (image_add_latticeBlock_subset hi)]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ add_right_cancel h]; simp_rw [add_sub_cancel_right]
  · intro x _ hxnot
    exact hf (x - i) fun h ↦ hxnot (Finset.mem_image.mpr ⟨x - i, h, sub_add_cancel x i⟩)

/-- Exact `L¹` conservation for `convolvedLatticeFlow` on `Λ_{2ℓ - 1}` (for `ℓ ≥ 1`). -/
theorem sum_abs_convolvedLatticeFlow_eq {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : Fin d) :
    ∑ x ∈ latticeBlock d (2 * ℓ - 1), |convolvedLatticeFlow d ℓ x (x + latticeBasis k)| =
      ∑ u ∈ latticeBlock d ℓ, |latticeFlow d ℓ u (u + latticeBasis k)| := by
  have h1 : ∀ x ∈ latticeBlock d (2 * ℓ - 1),
      |convolvedLatticeFlow d ℓ x (x + latticeBasis k)| =
        ∑ i ∈ latticeBlock d ℓ,
          |latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k)| * boxUniform d ℓ i := fun x _ ↦ by
    rw [abs_of_nonneg (convolvedLatticeFlow_nonneg d ℓ x k), convolvedLatticeFlow_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : x + latticeBasis k - i = (x - i) + latticeBasis k := by abel
    rw [hsub, abs_of_nonneg (latticeFlow_nonneg d ℓ (x - i) k)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have hinner : ∀ i ∈ latticeBlock d ℓ,
      ∑ x ∈ latticeBlock d (2 * ℓ - 1),
          |latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k)| * boxUniform d ℓ i =
        (∑ u ∈ latticeBlock d ℓ, |latticeFlow d ℓ u (u + latticeBasis k)|) * boxUniform d ℓ i :=
    fun i hi ↦ by
      rw [← Finset.sum_mul,
        sum_shift_latticeBlock (f := fun u ↦ |latticeFlow d ℓ u (u + latticeBasis k)|) hi
          fun u hu ↦ by rw [latticeFlow_eq_zero_of_not_mem (fun h ↦ hu h.1), abs_zero]]
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, sum_boxUniform hℓ, mul_one]

/-- `L²` contraction for `convolvedLatticeFlow`: by Cauchy–Schwarz, the `L²` energy of
`Ψ_ℓ * p_ℓ` on `Λ_{2ℓ - 1}` is bounded by that of `Ψ_ℓ` on `Λ_ℓ` (for `ℓ ≥ 1`). -/
theorem sum_sq_convolvedLatticeFlow_le {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (k : Fin d) :
    ∑ x ∈ latticeBlock d (2 * ℓ - 1), (convolvedLatticeFlow d ℓ x (x + latticeBasis k)) ^ 2 ≤
      ∑ u ∈ latticeBlock d ℓ, (latticeFlow d ℓ u (u + latticeBasis k)) ^ 2 := by
  have hpoint : ∀ x ∈ latticeBlock d (2 * ℓ - 1),
      (convolvedLatticeFlow d ℓ x (x + latticeBasis k)) ^ 2 ≤
        ∑ i ∈ latticeBlock d ℓ,
          (latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k)) ^ 2 * boxUniform d ℓ i :=
    fun x _ ↦ by
      rw [convolvedLatticeFlow_def]
      have hrew : ∑ i ∈ latticeBlock d ℓ,
            latticeFlow d ℓ (x - i) (x + latticeBasis k - i) * boxUniform d ℓ i =
          ((ℓ : ℝ) ^ d)⁻¹ *
            ∑ i ∈ latticeBlock d ℓ, latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hsub : x + latticeBasis k - i = (x - i) + latticeBasis k := by abel
        rw [hsub, boxUniform_of_mem hi, mul_comm]
      rw [hrew, mul_pow]
      have hcs := sq_sum_le_card_mul_sum_sq (s := latticeBlock d ℓ)
        (f := fun i ↦ latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k))
      have hcard : ((latticeBlock d ℓ).card : ℝ) = (ℓ : ℝ) ^ d := by
        rw [card_latticeBlock, Nat.cast_pow]
      have hpos : ((ℓ : ℝ) ^ d) ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
      calc
        (((ℓ : ℝ) ^ d)⁻¹) ^ 2 *
            (∑ i ∈ latticeBlock d ℓ, latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k)) ^ 2
            ≤ (((ℓ : ℝ) ^ d)⁻¹) ^ 2 * (((latticeBlock d ℓ).card : ℝ) *
                ∑ i ∈ latticeBlock d ℓ,
                  (latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k)) ^ 2) :=
              mul_le_mul_of_nonneg_left hcs (by positivity)
        _ = ((ℓ : ℝ) ^ d)⁻¹ * ∑ i ∈ latticeBlock d ℓ,
              (latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k)) ^ 2 := by
              rw [hcard]; field_simp [hpos]
        _ = ∑ i ∈ latticeBlock d ℓ,
              (latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k)) ^ 2 * boxUniform d ℓ i := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun i hi ↦ by rw [boxUniform_of_mem hi, mul_comm]
  calc
    ∑ x ∈ latticeBlock d (2 * ℓ - 1), (convolvedLatticeFlow d ℓ x (x + latticeBasis k)) ^ 2
        ≤ ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ i ∈ latticeBlock d ℓ,
            (latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k)) ^ 2 * boxUniform d ℓ i :=
          Finset.sum_le_sum hpoint
    _ = ∑ i ∈ latticeBlock d ℓ, ∑ x ∈ latticeBlock d (2 * ℓ - 1),
          (latticeFlow d ℓ (x - i) ((x - i) + latticeBasis k)) ^ 2 * boxUniform d ℓ i :=
          Finset.sum_comm
    _ = ∑ i ∈ latticeBlock d ℓ,
          (∑ u ∈ latticeBlock d ℓ, (latticeFlow d ℓ u (u + latticeBasis k)) ^ 2) *
            boxUniform d ℓ i := Finset.sum_congr rfl fun i hi ↦ by
          rw [← Finset.sum_mul,
            sum_shift_latticeBlock
              (f := fun u ↦ (latticeFlow d ℓ u (u + latticeBasis k)) ^ 2) hi fun u hu ↦ by
                rw [latticeFlow_eq_zero_of_not_mem (fun h ↦ hu h.1), zero_pow (by norm_num)]]
    _ = (∑ u ∈ latticeBlock d ℓ, (latticeFlow d ℓ u (u + latticeBasis k)) ^ 2) *
          ∑ i ∈ latticeBlock d ℓ, boxUniform d ℓ i := (Finset.mul_sum _ _ _).symm
    _ = ∑ u ∈ latticeBlock d ℓ, (latticeFlow d ℓ u (u + latticeBasis k)) ^ 2 := by
          rw [sum_boxUniform hℓ, mul_one]

/-- Sharp `L¹` bound for `convolvedLatticeFlow d ℓ` on `Λ_{2ℓ - 1}`. -/
theorem exists_convolvedLatticeFlow_l1_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ℓ ≥ 1,
      ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
          |convolvedLatticeFlow d ℓ x (x + latticeBasis k)| ≤
        C * (ℓ : ℝ) := by
  rcases exists_latticeFlow_l1_bound d with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun ℓ hℓ ↦ ?_⟩
  rw [Finset.sum_comm]; simp_rw [sum_abs_convolvedLatticeFlow_eq hℓ]; rw [Finset.sum_comm]
  exact hbound ℓ hℓ

/-- Sharp `L²` bound for `convolvedLatticeFlow d ℓ` on `Λ_{2ℓ - 1}`. -/
theorem exists_convolvedLatticeFlow_l2_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ℓ ≥ 1,
      ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
          (convolvedLatticeFlow d ℓ x (x + latticeBasis k)) ^ 2 ≤
        C * jaraMenezesGauge d ℓ := by
  rcases exists_latticeFlow_l2_bound d with ⟨C, hC, hbound⟩
  refine ⟨C, hC, fun ℓ hℓ ↦ ?_⟩
  rw [Finset.sum_comm]
  calc
    ∑ k : Fin d, ∑ x ∈ latticeBlock d (2 * ℓ - 1),
        (convolvedLatticeFlow d ℓ x (x + latticeBasis k)) ^ 2
        ≤ ∑ k : Fin d, ∑ u ∈ latticeBlock d ℓ, (latticeFlow d ℓ u (u + latticeBasis k)) ^ 2 :=
          Finset.sum_le_sum fun k _ ↦ sum_sq_convolvedLatticeFlow_le hℓ k
    _ = ∑ u ∈ latticeBlock d ℓ, ∑ k : Fin d, (latticeFlow d ℓ u (u + latticeBasis k)) ^ 2 :=
          Finset.sum_comm
    _ ≤ C * jaraMenezesGauge d ℓ := hbound ℓ hℓ

/-- Full smoothed discrete flow `Φ_ℓ = Ψ_ℓ + Ψ_ℓ * p_ℓ` connecting `δ₀` to `q_ℓ = p_ℓ * p_ℓ`. -/
def smoothedLatticeFlow (d ℓ : ℕ) (x y : Fin d → ℤ) : ℝ :=
  latticeFlow d ℓ x y + convolvedLatticeFlow d ℓ x y

/-- Definitional expansion of `smoothedLatticeFlow`. -/
theorem smoothedLatticeFlow_def (d ℓ : ℕ) (x y : Fin d → ℤ) :
    smoothedLatticeFlow d ℓ x y = latticeFlow d ℓ x y + convolvedLatticeFlow d ℓ x y := rfl

/-- Antisymmetry of `smoothedLatticeFlow d ℓ`. -/
theorem smoothedLatticeFlow_antisymm (d ℓ : ℕ) (x y : Fin d → ℤ) :
    smoothedLatticeFlow d ℓ y x = -smoothedLatticeFlow d ℓ x y := by
  rw [smoothedLatticeFlow_def, smoothedLatticeFlow_def,
    latticeFlow_antisymm, convolvedLatticeFlow_antisymm]; ring

/-- Nonnegativity of `smoothedLatticeFlow d ℓ` on forward bonds `x → x + e_k`. -/
theorem smoothedLatticeFlow_nonneg (d ℓ : ℕ) (x : Fin d → ℤ) (k : Fin d) :
    0 ≤ smoothedLatticeFlow d ℓ x (x + latticeBasis k) :=
  add_nonneg (latticeFlow_nonneg d ℓ x k) (convolvedLatticeFlow_nonneg d ℓ x k)

/-- Exact divergence identity `flowDiv (smoothedLatticeFlow d ℓ) x = δ₀(x) - q_ℓ(x)` for `ℓ ≥ 1`. -/
theorem flowDiv_smoothedLatticeFlow {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) (x : Fin d → ℤ) :
    flowDiv (smoothedLatticeFlow d ℓ) x = (if x = 0 then 1 else 0) - boxUniformConv d ℓ x := by
  have hfun : smoothedLatticeFlow d ℓ =
      fun u v ↦ latticeFlow d ℓ u v + convolvedLatticeFlow d ℓ u v := rfl
  rw [hfun, flowDiv_add, flowDiv_latticeFlow hℓ, flowDiv_convolvedLatticeFlow hℓ]; ring

/-- Support of `smoothedLatticeFlow d ℓ`: vanishes on forward bond `x → x + e_k` unless both
endpoints lie in `Λ_{2ℓ - 1}`. -/
theorem smoothedLatticeFlow_eq_zero_of_not_mem {d ℓ : ℕ}
    {x : Fin d → ℤ} {k : Fin d}
    (hx : ¬ (x ∈ latticeBlock d (2 * ℓ - 1) ∧ x + latticeBasis k ∈ latticeBlock d (2 * ℓ - 1))) :
    smoothedLatticeFlow d ℓ x (x + latticeBasis k) = 0 := by
  rw [smoothedLatticeFlow_def, convolvedLatticeFlow_eq_zero_of_not_mem hx, add_zero]
  exact latticeFlow_eq_zero_of_not_mem fun hmem ↦
    hx ⟨latticeBlock_mono (by omega) hmem.1, latticeBlock_mono (by omega) hmem.2⟩

/-- Sharp `L¹` bound for `smoothedLatticeFlow d ℓ` on `Λ_{2ℓ - 1}`. -/
theorem exists_smoothedLatticeFlow_l1_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ℓ ≥ 1,
      ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
          |smoothedLatticeFlow d ℓ x (x + latticeBasis k)| ≤
        C * (ℓ : ℝ) := by
  rcases exists_latticeFlow_l1_bound d with ⟨C₁, hC₁, h1⟩
  rcases exists_convolvedLatticeFlow_l1_bound d with ⟨C₂, hC₂, h2⟩
  refine ⟨C₁ + C₂, add_pos hC₁ hC₂, fun ℓ hℓ ↦ ?_⟩
  have hsub : ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
        |latticeFlow d ℓ x (x + latticeBasis k)| =
      ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, |latticeFlow d ℓ x (x + latticeBasis k)| := by
    symm; refine Finset.sum_subset (latticeBlock_mono (by omega)) fun x _ hxnot ↦
      Finset.sum_eq_zero fun k _ ↦ by
        rw [latticeFlow_eq_zero_of_not_mem (fun h ↦ hxnot h.1), abs_zero]
  calc
    ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
        |smoothedLatticeFlow d ℓ x (x + latticeBasis k)|
        ≤ ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
            (|latticeFlow d ℓ x (x + latticeBasis k)| +
              |convolvedLatticeFlow d ℓ x (x + latticeBasis k)|) :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦ abs_add_le _ _
    _ = (∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
            |latticeFlow d ℓ x (x + latticeBasis k)|) +
          (∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
            |convolvedLatticeFlow d ℓ x (x + latticeBasis k)|) := by
          simp_rw [Finset.sum_add_distrib]
    _ ≤ C₁ * (ℓ : ℝ) + C₂ * (ℓ : ℝ) := by rw [hsub]; exact add_le_add (h1 ℓ hℓ) (h2 ℓ hℓ)
    _ = (C₁ + C₂) * (ℓ : ℝ) := by ring

/-- Sharp `L²` bound for `smoothedLatticeFlow d ℓ` on `Λ_{2ℓ - 1}`. -/
theorem exists_smoothedLatticeFlow_l2_bound (d : ℕ) [NeZero d] :
    ∃ C > 0, ∀ ℓ ≥ 1,
      ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
          (smoothedLatticeFlow d ℓ x (x + latticeBasis k)) ^ 2 ≤
        C * jaraMenezesGauge d ℓ := by
  rcases exists_latticeFlow_l2_bound d with ⟨C₁, hC₁, h1⟩
  rcases exists_convolvedLatticeFlow_l2_bound d with ⟨C₂, hC₂, h2⟩
  refine ⟨2 * (C₁ + C₂), by positivity, fun ℓ hℓ ↦ ?_⟩
  have hsub : ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
        (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 =
      ∑ x ∈ latticeBlock d ℓ, ∑ k : Fin d, (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 := by
    symm; refine Finset.sum_subset (latticeBlock_mono (by omega)) fun x _ hxnot ↦
      Finset.sum_eq_zero fun k _ ↦ by
        rw [latticeFlow_eq_zero_of_not_mem (fun h ↦ hxnot h.1), zero_pow (by norm_num)]
  calc
    ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
        (smoothedLatticeFlow d ℓ x (x + latticeBasis k)) ^ 2
        ≤ ∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
            (2 * (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2 +
              2 * (convolvedLatticeFlow d ℓ x (x + latticeBasis k)) ^ 2) :=
          Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun k _ ↦ by
            rw [smoothedLatticeFlow_def]
            nlinarith [sq_nonneg (latticeFlow d ℓ x (x + latticeBasis k) -
              convolvedLatticeFlow d ℓ x (x + latticeBasis k))]
    _ = 2 * (∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
              (latticeFlow d ℓ x (x + latticeBasis k)) ^ 2) +
          2 * (∑ x ∈ latticeBlock d (2 * ℓ - 1), ∑ k : Fin d,
              (convolvedLatticeFlow d ℓ x (x + latticeBasis k)) ^ 2) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (C₁ * jaraMenezesGauge d ℓ) + 2 * (C₂ * jaraMenezesGauge d ℓ) := by
          rw [hsub]
          exact add_le_add (mul_le_mul_of_nonneg_left (h1 ℓ hℓ) (by norm_num))
            (mul_le_mul_of_nonneg_left (h2 ℓ hℓ) (by norm_num))
    _ = 2 * (C₁ + C₂) * jaraMenezesGauge d ℓ := by ring

end SmoothedFlow

/-! ### 3. Non-Vacuity Witnesses in Dimensions `d = 1, 2, 3` -/

section Witnesses

/-- Helper: value of `boxUniformConv d ℓ 0 = ℓ^(-2d)` for `ℓ ≥ 1`. -/
private lemma boxUniformConv_zero {d ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    boxUniformConv d ℓ 0 = ((ℓ : ℝ) ^ d)⁻¹ * ((ℓ : ℝ) ^ d)⁻¹ := by
  have h0 : (0 : Fin d → ℤ) ∈ latticeBlock d ℓ := zero_mem_latticeBlock hℓ
  rw [boxUniformConv_def, Finset.sum_eq_single (0 : Fin d → ℤ)]
  · rw [sub_zero, boxUniform_of_mem h0]
  · intro y hy hy0
    have hnot : (0 - y) ∉ latticeBlock d ℓ := fun hmem ↦ hy0 <| funext fun j ↦ by
      have h1 := mem_latticeBlock.mp hy j
      have h2 := mem_latticeBlock.mp hmem j
      simp only [Pi.sub_apply, Pi.zero_apply, zero_sub] at h2 ⊢; omega
    rw [boxUniform_of_not_mem hnot, mul_zero]
  · intro h; exact (h h0).elim

/-- Dimension-1 non-vacuity witness at `ℓ = 2`: `Ψ₂` has positive divergence `1/2` at `0` and
`Φ₂` has positive divergence `3/4` at `0`. -/
theorem latticeFlow_witness_dim1 :
    flowDiv (latticeFlow 1 2) 0 = 1 / 2 ∧
      flowDiv (smoothedLatticeFlow 1 2) 0 = 3 / 4 ∧
      jaraMenezesGauge 1 2 = 2 := by
  refine ⟨?_, ?_, by simp⟩
  · rw [flowDiv_latticeFlow (by norm_num), boxUniform_of_mem (zero_mem_latticeBlock (by norm_num))]
    norm_num
  · rw [flowDiv_smoothedLatticeFlow (by norm_num), boxUniformConv_zero (by norm_num)]
    norm_num

/-- Dimension-2 non-vacuity witness at `ℓ = 2`: exact divergence `3/4` of `Ψ₂` at `0`, positivity
of the logarithmic gauge `g₂(2)`, and nontriviality of the bond flow at `0`. -/
theorem latticeFlow_witness_dim2 :
    flowDiv (latticeFlow 2 2) 0 = 3 / 4 ∧
      0 < jaraMenezesGauge 2 2 ∧
      latticeFlow 2 2 0 (0 + latticeBasis (0 : Fin 2)) ≠ 0 := by
  refine ⟨?_, jaraMenezesGauge_pos (by norm_num), ?_⟩
  · rw [flowDiv_latticeFlow (by norm_num), boxUniform_of_mem (zero_mem_latticeBlock (by norm_num))]
    norm_num
  · intro hzero
    have hlog : Nat.log 2 2 = 1 := by decide
    have hflow22 : flow1D 2 2 (0 : ℤ) = 0 := by
      rw [flow1D_closed_form (by norm_num) le_rfl (by norm_num)]; norm_num
    have hflow12 : flow1D 1 2 (0 : ℤ) = 1 / 2 := by
      rw [flow1D_closed_form le_rfl le_rfl (by norm_num)]; norm_num
    have hlt : Finset.univ.filter (· < (0 : Fin 2)) = ∅ := by ext j; simp
    have hgt : Finset.univ.filter ((0 : Fin 2) < ·) = {(1 : Fin 2)} := by
      ext j; fin_cases j <;> simp
    have hpos : latticeFlow 2 2 0 (0 + latticeBasis (0 : Fin 2)) = 1 / 2 := by
      simp only [latticeFlow_def, OfNat.ofNat_ne_zero, ↓reduceIte, hlog, Finset.sum_range_one,
        Nat.zero_add, pow_zero, pow_one]
      rw [boxStepFlow_add_basis, boxStepFlow_add_basis, boxStepFlowDir_def, boxStepFlowDir_def,
        hlt, hgt, Finset.prod_empty, Finset.prod_singleton, Pi.zero_apply, Pi.zero_apply,
        hflow22, mul_zero, add_zero, one_mul, hflow12, boxUniform1D_of_mem le_rfl (by norm_num)]
      norm_num
    linarith

/-- Dimension-3 non-vacuity witness at `ℓ = 2`: exact divergence `7/8` of `Ψ₂` at `0`, constant
gauge `g₃(2) = 1`, and exact divergence `63/64` of `Φ₂` at `0`. -/
theorem latticeFlow_witness_dim3 :
    flowDiv (latticeFlow 3 2) 0 = 7 / 8 ∧
      flowDiv (smoothedLatticeFlow 3 2) 0 = 63 / 64 ∧
      jaraMenezesGauge 3 2 = 1 := by
  refine ⟨?_, ?_, jaraMenezesGauge_of_three_le le_rfl 2⟩
  · rw [flowDiv_latticeFlow (by norm_num), boxUniform_of_mem (zero_mem_latticeBlock (by norm_num))]
    norm_num
  · rw [flowDiv_smoothedLatticeFlow (by norm_num), boxUniformConv_zero (by norm_num)]
    norm_num

end Witnesses

end ProbabilityTheory

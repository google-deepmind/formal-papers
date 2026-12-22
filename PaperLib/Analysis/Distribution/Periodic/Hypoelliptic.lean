/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Distribution.Periodic.Differential
public import Mathlib.NumberTheory.Transcendental.Liouville.Basic
public import Mathlib.NumberTheory.Transcendental.Liouville.LiouvilleNumber

import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

/-!
# Global Hypoellipticity on the Torus and Greenfield–Wallach Criteria

This module defines global hypoellipticity (`TorusDistribution.IsGloballyHypoelliptic`) for
operators on `TorusDistribution d T`, proves conjugation invariance under invertible smooth
exponential multipliers, establishes the Greenfield–Wallach Fourier-multiplier lower bound
characterization, specializes it to constant-coefficient first-order differential operators
(`D_t + ∑ α_j D_{x_j} - λ`), and proves the two-dimensional real and complex vector field
theorems together with concrete positive and negative witnesses.

## Main declarations

* `TorusDistribution.IsGloballyHypoelliptic`: global hypoellipticity predicate asserting that
  `P u ∈ Set.range ofSmooth` implies `u ∈ Set.range ofSmooth` for every periodic distribution `u`.
* `TorusDistribution.isGloballyHypoelliptic_iff_of_mul_exp`: invariance of global hypoellipticity
  under exponential conjugation `P (mul g.exp u) = mul g.exp (Q u)`.
* `TorusDistribution.isGloballyHypoelliptic_iff_lower_bound`,
  `TorusDistribution.isGloballyHypoelliptic_iff_sumAbs_lower_bound`: Greenfield–Wallach symbolic
  characterization for any Fourier-multiplier operator
  `(P u).fourierCoeff n = σ n * u.fourierCoeff n`.
* `TorusDistribution.isGloballyHypoelliptic_constFirstOrderOp_two_pi`,
  `TorusDistribution.isGloballyHypoelliptic_shiftedVectorField_iff`: explicit polynomial lower
  bound criterion for `D_t + ∑ α_j D_{x_j} - λ` on `TorusDistribution (Fin (N + 1)) (2 * π)`.
* `TorusDistribution.isGloballyHypoelliptic_twoDim_real_iff`,
  `TorusDistribution.isGloballyHypoelliptic_twoDim_nonreal`: Greenfield–Wallach characterizations of
  two-dimensional real (`Irrational α ∧ ¬ Liouville α`) and non-real (`α.im ≠ 0`) vector fields.
* `TorusDistribution.isGloballyHypoelliptic_twoDim_sqrt_two`,
  `TorusDistribution.isGloballyHypoelliptic_twoDim_I`,
  `TorusDistribution.not_isGloballyHypoelliptic_twoDim_one`,
  `TorusDistribution.not_isGloballyHypoelliptic_twoDim_liouvilleNumber`: concrete positive and
  negative global hypoellipticity witnesses on `(Fin 2) (2 * Real.pi)`.

## References

* Maria V. Bartmeyer, Paulo L. Dattori da Silva, Rafael B. Gonzalez, *Global hypoellipticity for
  perturbations of complex vector fields on the torus*, arXiv:2602.21159 (2026) (source licensed
  under CC BY 4.0).
-/

public section

open Complex Filter Function Set
open scoped Real Topology

noncomputable section

namespace PaperLib

namespace TorusDistribution

section DefinitionAndConjugation

variable {d : Type*} [Fintype d] {T : ℝ} [Fact (0 < T)]

/-- A linear or distributional operator `P : TorusDistribution d T → TorusDistribution d T` is
**globally hypoelliptic** (`IsGloballyHypoelliptic P`) if every periodic distribution `u` such
that `P u` is regular (`P u ∈ Set.range ofSmooth`) is itself regular. -/
def IsGloballyHypoelliptic (P : TorusDistribution d T → TorusDistribution d T) : Prop :=
  ∀ u : TorusDistribution d T,
    P u ∈ Set.range (ofSmooth (d := d) (T := T)) →
      u ∈ Set.range (ofSmooth (d := d) (T := T))

/-- Definitional unfolding of `TorusDistribution.IsGloballyHypoelliptic`. -/
theorem isGloballyHypoelliptic_def (P : TorusDistribution d T → TorusDistribution d T) :
    IsGloballyHypoelliptic P =
      (∀ u : TorusDistribution d T,
        P u ∈ Set.range (ofSmooth (d := d) (T := T)) →
          u ∈ Set.range (ofSmooth (d := d) (T := T))) := by
  rfl

/-- Characterization of `TorusDistribution.IsGloballyHypoelliptic`. -/
@[grind =]
theorem isGloballyHypoelliptic_iff (P : TorusDistribution d T → TorusDistribution d T) :
    IsGloballyHypoelliptic P ↔
      ∀ u : TorusDistribution d T,
        P u ∈ Set.range (ofSmooth (d := d) (T := T)) →
          u ∈ Set.range (ofSmooth (d := d) (T := T)) := by
  exact Iff.rfl

/-- Negation characterization of `TorusDistribution.IsGloballyHypoelliptic`. -/
theorem not_isGloballyHypoelliptic_iff (P : TorusDistribution d T → TorusDistribution d T) :
    ¬ IsGloballyHypoelliptic P ↔
      ∃ u : TorusDistribution d T,
        P u ∈ Set.range (ofSmooth (d := d) (T := T)) ∧
          u ∉ Set.range (ofSmooth (d := d) (T := T)) := by
  simp [IsGloballyHypoelliptic]

/-- Exponential conjugation invariance of global hypoellipticity: if `P (e^g u) = e^g (Q u)` for
all periodic distributions `u`, then `P` is globally hypoelliptic if and only if `Q` is. -/
theorem isGloballyHypoelliptic_iff_of_mul_exp
    (P Q : TorusDistribution d T → TorusDistribution d T) (g : SmoothTorusFun d T)
    (hconj : ∀ u : TorusDistribution d T, P (mul g.exp u) = mul g.exp (Q u)) :
    IsGloballyHypoelliptic P ↔ IsGloballyHypoelliptic Q := by
  constructor
  · intro hP u hu
    have hPu : P (mul g.exp u) ∈ Set.range (ofSmooth (d := d) (T := T)) := by
      rw [hconj u, mem_range_ofSmooth_mul_exp_iff]
      exact hu
    exact (mem_range_ofSmooth_mul_exp_iff g u).1 (hP (mul g.exp u) hPu)
  · intro hQ v hv
    have hv_eq : mul g.exp (mul (-g).exp v) = v := by
      rw [← mul_mul, ← SmoothTorusFun.exp_add, add_neg_cancel, SmoothTorusFun.exp_zero, mul_one]
    have hQv : mul g.exp (Q (mul (-g).exp v)) ∈ Set.range (ofSmooth (d := d) (T := T)) := by
      rw [← hconj (mul (-g).exp v), hv_eq]
      exact hv
    have hreg := hQ (mul (-g).exp v) ((mem_range_ofSmooth_mul_exp_iff g _).1 hQv)
    rw [← hv_eq, mem_range_ofSmooth_mul_exp_iff]
    exact hreg

end DefinitionAndConjugation

section FourierMultiplierGW

variable {d : Type*} [Fintype d] {T : ℝ} [Fact (0 < T)]

private lemma norm_le_sumAbs (n : d → ℤ) : ‖n‖ ≤ ∑ i : d, |(n i : ℝ)| := by
  refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)).2 fun i ↦ ?_
  calc ‖n i‖ = |(n i : ℝ)| := by simp [Int.norm_eq_abs]
    _ ≤ ∑ j : d, |(n j : ℝ)| :=
        Finset.single_le_sum (fun j _ ↦ abs_nonneg (n j : ℝ)) (Finset.mem_univ i)

private lemma sumAbs_le_card_mul_norm (n : d → ℤ) :
    (∑ i : d, |(n i : ℝ)|) ≤ (Fintype.card d : ℝ) * ‖n‖ := by
  calc (∑ i : d, |(n i : ℝ)|)
      ≤ ∑ _i : d, ‖n‖ := Finset.sum_le_sum fun i _ ↦ by
        simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
    _ = (Fintype.card d : ℝ) * ‖n‖ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private lemma finite_norm_lt (R : ℝ) : Set.Finite {n : d → ℤ | ‖n‖ < R} := by
  let K : ℤ := Int.ceil (max R 0)
  have hsub : {n : d → ℤ | ‖n‖ < R} ⊆ Set.pi Set.univ (fun _ : d ↦ Set.Icc (-K) K) := by
    intro n hn i _
    have hni : |(n i : ℝ)| < R := lt_of_le_of_lt
      (by simpa [Int.norm_eq_abs] using norm_le_pi_norm n i) hn
    have hle : |(n i : ℝ)| ≤ (K : ℝ) :=
      (le_trans hni.le (le_max_left R 0)).trans (Int.le_ceil _)
    rw [Set.mem_Icc, ← abs_le]
    exact_mod_cast hle
  have hfin : (Set.pi Set.univ (fun _ : d ↦ Set.Icc (-K) K)).Finite := by
    let : Finite (∀ _ : d, ↥(Set.Icc (-K) K)) := by
      let : ∀ _ : d, Finite ↥(Set.Icc (-K) K) := fun _ ↦ (Set.finite_Icc (-K) K).to_subtype
      infer_instance
    have hset : Set.Finite (Set.range fun f : (∀ _ : d, ↥(Set.Icc (-K) K)) ↦ fun i ↦ (f i).val) :=
      Set.finite_range _
    refine hset.subset fun n hn ↦ ⟨fun i ↦ ⟨n i, hn i (Set.mem_univ i)⟩, rfl⟩
  exact hfin.subset hsub

private lemma rpow_neg_natCast_eq (x : ℝ) (M : ℕ) : x ^ (-(M : ℝ)) = (x ^ M)⁻¹ := by
  rw [Real.rpow_neg_eq_inv_rpow, Real.rpow_natCast, inv_pow]

/-- **Greenfield–Wallach criterion for Fourier-multiplier operators.** An operator `P` on
`TorusDistribution d T` satisfying `(P u).fourierCoeff n = σ n * u.fourierCoeff n` is globally
hypoelliptic if and only if `‖σ n‖` admits a polynomial lower bound `C * (1 + ‖n‖)^(-M)` outside a
bounded ball of frequencies. -/
theorem isGloballyHypoelliptic_iff_lower_bound
    (P : TorusDistribution d T → TorusDistribution d T) (σ : (d → ℤ) → ℂ)
    (hσ : ∀ (u : TorusDistribution d T) (n : d → ℤ),
      (P u).fourierCoeff n = σ n * u.fourierCoeff n) :
    IsGloballyHypoelliptic P ↔
      ∃ C > (0 : ℝ), ∃ (M : ℕ) (R : ℝ),
        ∀ n : d → ℤ, R ≤ ‖n‖ → C * (1 + ‖n‖) ^ (-(M : ℝ)) ≤ ‖σ n‖ := by
  classical
  constructor
  · intro hGH
    by_contra hneg
    push Not at hneg
    have hstep : ∀ (k : ℕ) (R : ℝ), ∃ n : d → ℤ, R ≤ ‖n‖ ∧
        ‖σ n‖ < (1 + ‖n‖) ^ (-(k : ℝ)) := fun k R ↦ by
      let R' : ℝ := max R (k + 1 : ℝ)
      obtain ⟨n, hnR, hlt⟩ := hneg 1 zero_lt_one k R'
      refine ⟨n, (le_max_left _ _).trans hnR, ?_⟩
      simpa only [one_mul] using hlt
    choose chooseN hchooseN using hstep
    let seq : ℕ → d → ℤ := Nat.rec (chooseN 0 0) fun k prev ↦ chooseN (k + 1) (‖prev‖ + 1)
    have hseq_norm : ∀ k : ℕ, ‖seq k‖ + 1 ≤ ‖seq (k + 1)‖ := fun k ↦
      (hchooseN (k + 1) (‖seq k‖ + 1)).1
    have hseq_bound (k : ℕ) : ‖σ (seq k)‖ < (1 + ‖seq k‖) ^ (-(k : ℝ)) := by
      cases k with
      | zero => exact (hchooseN 0 0).2
      | succ k => exact (hchooseN (k + 1) (‖seq k‖ + 1)).2
    have hseq_ge_nat (k : ℕ) : (k : ℝ) ≤ ‖seq k‖ := by
      induction k with
      | zero => simp
      | succ k ih =>
        push_cast
        linarith [hseq_norm k]
    let c : (d → ℤ) → ℂ := Set.indicator (Set.range seq) (fun _ ↦ 1)
    have hc_poly : ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ n : d → ℤ, ‖c n‖ ≤ C * (1 + ‖n‖) ^ k :=
      ⟨0, 1, zero_le_one, fun n ↦ by
        simp only [c, pow_zero]
        by_cases hn : n ∈ Set.range seq <;> simp [hn]⟩
    let u : TorusDistribution d T := ofFourierCoeffs c hc_poly
    have hu_sing : u ∉ Set.range (ofSmooth (d := d) (T := T)) := by
      intro hmem
      obtain ⟨C, hC⟩ := (mem_range_ofSmooth_iff_rapidDecay u).1 hmem 1
      let k : ℕ := Nat.ceil (max C 0) + 1
      have hle := hC (seq k)
      have huc : u.fourierCoeff (seq k) = 1 := by
        simp [u, c]
      rw [huc, norm_one, _root_.mul_one, pow_one] at hle
      have hceil : max C 0 ≤ (Nat.ceil (max C 0) : ℝ) := Nat.le_ceil _
      have hk_lt : C < (k : ℝ) := by
        push_cast [k]
        linarith [le_max_left C 0]
      linarith [hseq_ge_nat k]
    have hPu_smooth : P u ∈ Set.range (ofSmooth (d := d) (T := T)) := by
      refine (mem_range_ofSmooth_iff_rapidDecay_one_add (P u)).2 fun m ↦ ?_
      let C₁ : ℝ := ∑ j ∈ Finset.range m, (1 + ‖seq j‖) ^ m * ‖σ (seq j)‖
      refine ⟨max C₁ 1, fun n ↦ ?_⟩
      rw [hσ u n]
      have huc : u.fourierCoeff n = c n := fourierCoeff_ofFourierCoeffs c hc_poly n
      rw [huc]
      rcases em (n ∈ Set.range seq) with ⟨k, rfl⟩ | hn
      · dsimp only [c]
        rw [Set.indicator_of_mem (Set.mem_range_self k), _root_.mul_one]
        by_cases hkm : k < m
        · have hterm : (1 + ‖seq k‖) ^ m * ‖σ (seq k)‖ ≤ C₁ :=
            Finset.single_le_sum (f := fun j : ℕ ↦ (1 + ‖seq j‖) ^ m * ‖σ (seq j)‖)
              (fun _ _ ↦ by positivity) (Finset.mem_range.2 hkm)
          exact hterm.trans (le_max_left _ _)
        · have hmk : m ≤ k := Nat.le_of_not_lt hkm
          have h1 : (1 : ℝ) ≤ 1 + ‖seq k‖ := le_add_of_nonneg_right (norm_nonneg _)
          have hlt := hseq_bound k
          have hmul : (1 + ‖seq k‖) ^ m * ‖σ (seq k)‖ ≤ (1 + ‖seq k‖) ^ m *
              (1 + ‖seq k‖) ^ (-(k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlt.le (by positivity)
          have hle1 : (1 + ‖seq k‖) ^ m * (1 + ‖seq k‖) ^ (-(k : ℝ)) ≤ 1 := by
            rw [← Real.rpow_natCast (1 + ‖seq k‖) m, ← Real.rpow_add (by linarith)]
            refine Real.rpow_le_one_of_one_le_of_nonpos h1 ?_
            have : (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hmk
            linarith
          exact (hmul.trans hle1).trans (le_max_right _ _)
      · dsimp only [c]
        rw [Set.indicator_of_notMem hn, MulZeroClass.mul_zero, norm_zero, MulZeroClass.mul_zero]
        exact le_trans zero_le_one (le_max_right _ _)
    exact hu_sing (hGH u hPu_smooth)
  · rintro ⟨C, hC, M, R, hbd⟩ u ⟨f, hf⟩
    refine (mem_range_ofSmooth_iff_rapidDecay_one_add u).2 fun k ↦ ?_
    obtain ⟨C₀, _, hf_decay⟩ :=
      SmoothTorusFun.exists_bound_one_add_norm_pow_mul_norm_fourierCoeff (d := d) (T := T) (k + M)
    let S : Set (d → ℤ) := {n : d → ℤ | ‖n‖ < R}
    have hS_fin : S.Finite := finite_norm_lt R
    let Cfin : ℝ := ∑ n ∈ hS_fin.toFinset, (1 + ‖n‖) ^ k * ‖u.fourierCoeff n‖
    let B : ℝ := max Cfin (C⁻¹ * (C₀ * SmoothTorusFun.seminorm (k + M) f))
    refine ⟨B, fun n ↦ ?_⟩
    by_cases hn : ‖n‖ < R
    · have hmem : n ∈ hS_fin.toFinset := hS_fin.mem_toFinset.2 hn
      have hterm : (1 + ‖n‖) ^ k * ‖u.fourierCoeff n‖ ≤ Cfin :=
        Finset.single_le_sum (f := fun m ↦ (1 + ‖m‖) ^ k * ‖u.fourierCoeff m‖)
          (fun _ _ ↦ by positivity) hmem
      exact hterm.trans (le_max_left Cfin _)
    · have hR : R ≤ ‖n‖ := le_of_not_gt hn
      have hlow := hbd n hR
      have hpos1 : (0 : ℝ) < 1 + ‖n‖ := by linarith [norm_nonneg n]
      have hσ_pos : 0 < ‖σ n‖ := lt_of_lt_of_le (by positivity) hlow
      have hcoeff : σ n * u.fourierCoeff n = f.fourierCoeff n := by
        rw [← hσ u n, ← hf, fourierCoeff_ofSmooth]
      have hu_le : ‖u.fourierCoeff n‖ ≤ C⁻¹ * (1 + ‖n‖) ^ M * ‖f.fourierCoeff n‖ := by
        have hnorm : ‖σ n‖ * ‖u.fourierCoeff n‖ = ‖f.fourierCoeff n‖ := by
          rw [← norm_mul, hcoeff]
        have hinv : C * ((1 + ‖n‖) ^ M)⁻¹ ≤ ‖σ n‖ := by
          rwa [rpow_neg_natCast_eq] at hlow
        have hdiv : ‖u.fourierCoeff n‖ = ‖σ n‖⁻¹ * ‖f.fourierCoeff n‖ := by
          rw [← hnorm, inv_mul_cancel_left₀ hσ_pos.ne']
        have hinv_le : ‖σ n‖⁻¹ ≤ C⁻¹ * (1 + ‖n‖) ^ M := by
          calc ‖σ n‖⁻¹ ≤ (C * ((1 + ‖n‖) ^ M)⁻¹)⁻¹ :=
                inv_anti₀ (by positivity) hinv
            _ = C⁻¹ * (1 + ‖n‖) ^ M := by rw [mul_inv, inv_inv]
        rw [hdiv]
        exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _)
      have hf_bound := hf_decay f n
      calc (1 + ‖n‖) ^ k * ‖u.fourierCoeff n‖
          ≤ (1 + ‖n‖) ^ k * (C⁻¹ * (1 + ‖n‖) ^ M * ‖f.fourierCoeff n‖) :=
            mul_le_mul_of_nonneg_left hu_le (by positivity)
        _ = C⁻¹ * ((1 + ‖n‖) ^ (k + M) * ‖f.fourierCoeff n‖) := by rw [pow_add]; ring
        _ ≤ C⁻¹ * (C₀ * SmoothTorusFun.seminorm (k + M) f) :=
            mul_le_mul_of_nonneg_left hf_bound (by positivity)
        _ ≤ B := le_max_right _ _

/-- Equivalent `ℓ¹`-sum lower-bound form of the Greenfield–Wallach criterion with strictly positive
constants `C > 0`, `M > 0`, and `R > 0`. -/
theorem isGloballyHypoelliptic_iff_sumAbs_lower_bound
    (P : TorusDistribution d T → TorusDistribution d T) (σ : (d → ℤ) → ℂ)
    (hσ : ∀ (u : TorusDistribution d T) (n : d → ℤ),
      (P u).fourierCoeff n = σ n * u.fourierCoeff n) :
    IsGloballyHypoelliptic P ↔
      ∃ C > (0 : ℝ), ∃ M : ℕ, ∃ R > (0 : ℝ), 0 < M ∧
        ∀ n : d → ℤ, R ≤ (∑ i : d, |(n i : ℝ)|) →
          C * (∑ i : d, |(n i : ℝ)|) ^ (-(M : ℝ)) ≤ ‖σ n‖ := by
  rw [isGloballyHypoelliptic_iff_lower_bound P σ hσ]
  constructor
  · rintro ⟨C, hC, M, R, hbd⟩
    let R' : ℝ := max ((Fintype.card d : ℝ) * max R 0) 1
    refine ⟨C * (2 : ℝ) ^ (-(M : ℝ)), by positivity, max M 1, R', by positivity,
      lt_max_of_lt_right Nat.one_pos, fun n hn ↦ ?_⟩
    have hsum1 : 1 ≤ ∑ i : d, |(n i : ℝ)| := (le_max_right _ _).trans hn
    have hcard_norm : (Fintype.card d : ℝ) * max R 0 ≤ (Fintype.card d : ℝ) * ‖n‖ :=
      ((le_max_left _ _).trans hn).trans (sumAbs_le_card_mul_norm n)
    have hnorm_ge_1 : 1 ≤ ‖n‖ := by
      by_contra hlt
      have hzero : ‖n‖ = 0 := by
        by_contra hne
        have hpos_n : 0 < ‖n‖ := lt_of_le_of_ne (norm_nonneg n) (Ne.symm hne)
        obtain ⟨i, hi⟩ : ∃ i : d, n i ≠ 0 := by
          by_contra hall
          push Not at hall
          have hn0 : n = 0 := funext hall
          simp [hn0] at hpos_n
        have h1 : (1 : ℝ) ≤ ‖n i‖ := by
          simpa [Int.norm_eq_abs] using (show (1 : ℝ) ≤ |(n i : ℝ)| from by
            exact_mod_cast Int.one_le_abs hi)
        exact hlt (h1.trans (norm_le_pi_norm n i))
      have hsum0 : (∑ i : d, |(n i : ℝ)|) ≤ 0 := by
        calc (∑ i : d, |(n i : ℝ)|) ≤ (Fintype.card d : ℝ) * ‖n‖ := sumAbs_le_card_mul_norm n
          _ = 0 := by rw [hzero, MulZeroClass.mul_zero]
      linarith
    have hcard_pos : (0 : ℝ) < Fintype.card d := by
      by_contra h0
      have hc0 : Fintype.card d = 0 := by
        have : (Fintype.card d : ℝ) = 0 := le_antisymm (not_lt.1 h0) (Nat.cast_nonneg _)
        exact_mod_cast this
      have : IsEmpty d := Fintype.card_eq_zero_iff.1 hc0
      have hsum0 : (∑ i : d, |(n i : ℝ)|) = 0 := Fintype.sum_empty (f := fun i : d ↦ |(n i : ℝ)|)
      linarith
    have hR : R ≤ ‖n‖ :=
      (le_max_left R 0).trans ((mul_le_mul_iff_of_pos_left hcard_pos).1 hcard_norm)
    have h1n : 1 + ‖n‖ ≤ 2 * ∑ i : d, |(n i : ℝ)| := by
      linarith [norm_le_sumAbs n]
    have hpow_le : (2 * ∑ i : d, |(n i : ℝ)|) ^ (-(M : ℝ)) ≤ (1 + ‖n‖) ^ (-(M : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg n]) h1n (by simp)
    have hpow_max : (∑ i : d, |(n i : ℝ)|) ^ (-((max M 1 : ℕ) : ℝ)) ≤
        (∑ i : d, |(n i : ℝ)|) ^ (-(M : ℝ)) := by
      refine Real.rpow_le_rpow_of_exponent_le hsum1 ?_
      have : (M : ℝ) ≤ ((max M 1 : ℕ) : ℝ) := by exact_mod_cast le_max_left M 1
      linarith
    calc C * (2 : ℝ) ^ (-(M : ℝ)) * (∑ i : d, |(n i : ℝ)|) ^ (-((max M 1 : ℕ) : ℝ))
        ≤ C * (2 : ℝ) ^ (-(M : ℝ)) * (∑ i : d, |(n i : ℝ)|) ^ (-(M : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_max (by positivity)
      _ = C * ((2 * ∑ i : d, |(n i : ℝ)|) ^ (-(M : ℝ))) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ ≤ C * (1 + ‖n‖) ^ (-(M : ℝ)) := mul_le_mul_of_nonneg_left hpow_le hC.le
      _ ≤ ‖σ n‖ := hbd n hR
  · rintro ⟨C, hC, M, R, hR0, _, hbd⟩
    let D : ℝ := max (Fintype.card d : ℝ) 1
    refine ⟨C * D ^ (-(M : ℝ)), by positivity, M, max R 1, fun n hn ↦ ?_⟩
    have h1n : 1 ≤ ‖n‖ := (le_max_right R 1).trans hn
    have hR : R ≤ ∑ i : d, |(n i : ℝ)| :=
      (le_max_left R 1).trans (hn.trans (norm_le_sumAbs n))
    have hsum_pos : 0 < ∑ i : d, |(n i : ℝ)| := lt_of_lt_of_le hR0 hR
    have hsum_le : ∑ i : d, |(n i : ℝ)| ≤ D * (1 + ‖n‖) := by
      calc ∑ i : d, |(n i : ℝ)|
          ≤ (Fintype.card d : ℝ) * ‖n‖ := sumAbs_le_card_mul_norm n
        _ ≤ D * ‖n‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg n)
        _ ≤ D * (1 + ‖n‖) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hpow : (D * (1 + ‖n‖)) ^ (-(M : ℝ)) ≤ (∑ i : d, |(n i : ℝ)|) ^ (-(M : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hsum_pos hsum_le (by simp)
    calc C * D ^ (-(M : ℝ)) * (1 + ‖n‖) ^ (-(M : ℝ))
        = C * (D * (1 + ‖n‖)) ^ (-(M : ℝ)) := by
          rw [Real.mul_rpow (by positivity) (by linarith [norm_nonneg n])]
          ring
      _ ≤ C * (∑ i : d, |(n i : ℝ)|) ^ (-(M : ℝ)) := mul_le_mul_of_nonneg_left hpow hC.le
      _ ≤ ‖σ n‖ := hbd n hR

end FourierMultiplierGW

section ConstantCoefficientOperators

local instance instFactTwoPiPosConst : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- **Greenfield–Wallach criterion for constant-coefficient first-order operators**
$\sum_j \alpha_j D_j + \mu$ on `(d → AddCircle (2 * π))`. -/
theorem isGloballyHypoelliptic_constFirstOrderOp_two_pi {d : Type*} [Fintype d] [DecidableEq d]
    (α : d → ℂ) (μ : ℂ) :
    IsGloballyHypoelliptic
        (firstOrderOp (d := d) (T := 2 * π) (fun j ↦ SmoothTorusFun.const (α j))
          (SmoothTorusFun.const μ)) ↔
      ∃ C > (0 : ℝ), ∃ M : ℕ, ∃ R > (0 : ℝ), 0 < M ∧
        ∀ n : d → ℤ, R ≤ (∑ j : d, |(n j : ℝ)|) →
          C * (∑ j : d, |(n j : ℝ)|) ^ (-(M : ℝ)) ≤ ‖(∑ j : d, α j * (n j : ℂ)) + μ‖ :=
  isGloballyHypoelliptic_iff_sumAbs_lower_bound _ _
    (fun u n ↦ fourierCoeff_firstOrderOp_const_two_pi α μ u n)

/-- **Greenfield–Wallach criterion for shifted complex vector fields**
$D_t + \sum_{j=1}^N \alpha_j D_{x_j} - \lambda$ on $\mathbb{T}^{N+1}$, expressed explicitly in the
frequency coordinates $(\tau, \xi) \in \mathbb{Z} \times \mathbb{Z}^N$. -/
theorem isGloballyHypoelliptic_shiftedVectorField_iff {N : ℕ} (α : Fin N → ℂ) (μ : ℂ) :
    IsGloballyHypoelliptic
        (firstOrderOp (T := 2 * π)
          (Fin.cons (SmoothTorusFun.const 1) (fun j ↦ SmoothTorusFun.const (α j)))
          (SmoothTorusFun.const (-μ))) ↔
      ∃ C > (0 : ℝ), ∃ M : ℕ, ∃ R > (0 : ℝ), 0 < M ∧
        ∀ (τ : ℤ) (ξ : Fin N → ℤ), R ≤ |(τ : ℝ)| + ∑ j : Fin N, |(ξ j : ℝ)| →
          C * (|(τ : ℝ)| + ∑ j : Fin N, |(ξ j : ℝ)|) ^ (-(M : ℝ)) ≤
            ‖(τ : ℂ) + (∑ j : Fin N, α j * (ξ j : ℂ)) - μ‖ := by
  let σ : (Fin (N + 1) → ℤ) → ℂ := fun n ↦
    ((n 0 : ℂ) + ∑ j : Fin N, α j * (n j.succ : ℂ)) - μ
  have hσ : ∀ (u : TorusDistribution (Fin (N + 1)) (2 * π)) (n : Fin (N + 1) → ℤ),
      (firstOrderOp (T := 2 * π)
        (Fin.cons (SmoothTorusFun.const 1) (fun j ↦ SmoothTorusFun.const (α j)))
        (SmoothTorusFun.const (-μ)) u).fourierCoeff n = σ n * u.fourierCoeff n := fun u n ↦ by
    have hcoeff := fourierCoeff_firstOrderOp_const_two_pi
      (Fin.cons (α := fun _ ↦ ℂ) (1 : ℂ) α) (-μ) u n
    have hconst : (fun j : Fin (N + 1) ↦
          SmoothTorusFun.const (d := Fin (N + 1)) (T := 2 * π)
            ((Fin.cons (α := fun _ ↦ ℂ) (1 : ℂ) α) j)) =
        Fin.cons (SmoothTorusFun.const (d := Fin (N + 1)) (T := 2 * π) 1)
          (fun j ↦ SmoothTorusFun.const (d := Fin (N + 1)) (T := 2 * π) (α j)) := by
      funext j
      refine Fin.cases ?_ ?_ j <;> simp
    rw [hconst] at hcoeff
    rw [hcoeff]
    congr 1
    simp only [σ, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one_mul, sub_eq_add_neg]
  rw [isGloballyHypoelliptic_iff_sumAbs_lower_bound _ σ hσ]
  constructor
  · rintro ⟨C, hC, M, R, hR, hM, hbd⟩
    refine ⟨C, hC, M, R, hR, hM, fun τ ξ hle ↦ ?_⟩
    have h := hbd (Fin.cons τ ξ) (by simpa [Fin.sum_univ_succ] using hle)
    simpa [σ, Fin.sum_univ_succ] using h
  · rintro ⟨C, hC, M, R, hR, hM, hbd⟩
    refine ⟨C, hC, M, R, hR, hM, fun n hle ↦ ?_⟩
    have hle' : R ≤ |(n 0 : ℝ)| + ∑ j : Fin N, |(n j.succ : ℝ)| := by
      simpa [Fin.sum_univ_succ] using hle
    simpa [σ, Fin.sum_univ_succ] using hbd (n 0) (fun j ↦ n j.succ) hle'

end ConstantCoefficientOperators

section TwoDimensionalVectorFields

local instance instFactTwoPiPosTwoDim : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

private lemma exists_pos_le_abs_intCast_add {α : ℝ} (hirr : Irrational α) :
    ∃ c > (0 : ℝ), ∀ a : ℤ, c ≤ |α + (a : ℝ)| := by
  let a₀ : ℤ := round (-α)
  have hne : -α ≠ (a₀ : ℝ) := fun h ↦ by
    have : α = ((-a₀ : ℤ) : ℝ) := by push_cast; linarith
    exact hirr.ne_int (-a₀) this
  have hhalf : |-α - (a₀ : ℝ)| ≤ 1 / 2 := abs_sub_round (-α)
  refine ⟨|-α - (a₀ : ℝ)|, abs_pos.2 (sub_ne_zero.2 hne), fun a ↦ ?_⟩
  by_cases ha : a = a₀
  · have ha_eq : (a : ℝ) = (a₀ : ℝ) := by exact_mod_cast ha
    have hsym : α + (a : ℝ) = -(-α - (a₀ : ℝ)) := by rw [ha_eq]; ring
    rw [hsym, abs_neg]
  · have hround_a : |-α - (a : ℝ)| ≥ 1 / 2 := by
      have hge1 : (1 : ℝ) ≤ |((a₀ : ℤ) : ℝ) - (a : ℝ)| := by
        have hne_z : a₀ ≠ a := fun h ↦ ha h.symm
        exact_mod_cast Int.one_le_abs (sub_ne_zero.2 hne_z)
      have htri : |((a₀ : ℤ) : ℝ) - (a : ℝ)| ≤ |-α - (a₀ : ℝ)| + |-α - (a : ℝ)| := by
        calc |((a₀ : ℤ) : ℝ) - (a : ℝ)|
            = |(-(-α - (a₀ : ℝ))) + (-α - (a : ℝ))| := by ring_nf
          _ ≤ |-(-α - (a₀ : ℝ))| + |-α - (a : ℝ)| := abs_add_le _ _
          _ = |-α - (a₀ : ℝ)| + |-α - (a : ℝ)| := by rw [abs_neg]
      linarith
    have hsym₁ : |-α - (a : ℝ)| = |α + (a : ℝ)| := by
      rw [← abs_neg]
      congr 1
      ring
    rw [hsym₁] at hround_a
    linarith

private lemma liouville_of_not_lower_bound {α : ℝ} (hirr : Irrational α)
    (hfail : ¬ ∃ C > (0 : ℝ), ∃ (M : ℕ) (R : ℝ),
      ∀ (τ ξ : ℤ), R ≤ |(τ : ℝ)| + |(ξ : ℝ)| →
        C * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(M : ℝ)) ≤ ‖(τ : ℂ) + (α : ℂ) * (ξ : ℂ)‖) :
    Liouville α := by
  push Not at hfail
  intro m
  let R : ℝ := 2 * (1 + |α|) + 2
  obtain ⟨τ, ξ, hR, hlt⟩ := hfail 1 zero_lt_one (m + 1) R
  have hnorm_sym : ‖(τ : ℂ) + (α : ℂ) * (ξ : ℂ)‖ = |(τ : ℝ) + α * (ξ : ℝ)| := by
    have h : ((τ : ℂ) + (α : ℂ) * (ξ : ℂ)) = (((τ : ℝ) + α * (ξ : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  rw [_root_.one_mul, hnorm_sym] at hlt
  have hpow_le_one : (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-((m + 1 : ℕ) : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [abs_nonneg (τ : ℝ), abs_nonneg (ξ : ℝ)])
      (neg_nonpos.2 (Nat.cast_nonneg _))
  have hlt_one : |(τ : ℝ) + α * (ξ : ℝ)| < 1 := lt_of_lt_of_le hlt hpow_le_one
  have hτ_le : |(τ : ℝ)| ≤ |α| * |(ξ : ℝ)| + |(τ : ℝ) + α * (ξ : ℝ)| := by
    calc |(τ : ℝ)| = |(τ : ℝ) + α * (ξ : ℝ) + -(α * (ξ : ℝ))| := by ring_nf
      _ ≤ |(τ : ℝ) + α * (ξ : ℝ)| + |-(α * (ξ : ℝ))| := abs_add_le _ _
      _ = |α| * |(ξ : ℝ)| + |(τ : ℝ) + α * (ξ : ℝ)| := by rw [abs_neg, abs_mul, add_comm]
  have hR_le : R ≤ (1 + |α|) * |(ξ : ℝ)| + 1 := by
    linarith [hlt_one]
  have hξ_gt_one : (1 : ℝ) < |(ξ : ℝ)| := by
    have h1 : 1 + |α| < (1 + |α|) * |(ξ : ℝ)| := by
      dsimp only [R] at hR_le
      linarith [abs_nonneg α]
    nlinarith [h1, abs_nonneg α]
  let b : ℤ := (ξ.natAbs : ℤ)
  have hb_real : (b : ℝ) = |(ξ : ℝ)| := by
    dsimp only [b]
    rcases le_or_gt 0 ξ with hξ0 | hξ0
    · rw [Int.natAbs_of_nonneg hξ0, abs_of_nonneg (by exact_mod_cast hξ0)]
    · rw [Int.ofNat_natAbs_of_nonpos hξ0.le, Int.cast_neg, abs_of_neg (by exact_mod_cast hξ0)]
  have hb_gt_one : 1 < b := by
    have : (1 : ℝ) < (b : ℝ) := hb_real.symm ▸ hξ_gt_one
    exact_mod_cast this
  have hb_pos : (0 : ℝ) < b := by positivity
  let a : ℤ := if 0 ≤ ξ then -τ else τ
  have hdiff_eq : |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) = |(τ : ℝ) + α * (ξ : ℝ)| := by
    by_cases hξ : 0 ≤ ξ
    · have hξ0 : (0 : ℝ) ≤ (ξ : ℝ) := by exact_mod_cast hξ
      have hb_eq : (b : ℝ) = (ξ : ℝ) := hb_real.trans (abs_of_nonneg hξ0)
      have ha_eq : (a : ℝ) = -(τ : ℝ) := by simp [a, hξ]
      have hξ_pos : (0 : ℝ) < (ξ : ℝ) := hb_eq ▸ hb_pos
      rw [hb_eq, ha_eq]
      have hsub : α - -(τ : ℝ) / (ξ : ℝ) = ((τ : ℝ) + α * (ξ : ℝ)) / (ξ : ℝ) := by
        field_simp [hξ_pos.ne']
        ring
      rw [hsub, abs_div, abs_of_pos hξ_pos, div_mul_cancel₀ _ hξ_pos.ne']
    · have hξ_lt : ξ < 0 := lt_of_not_ge hξ
      have hξ0 : (ξ : ℝ) < 0 := by exact_mod_cast hξ_lt
      have hb_eq : (b : ℝ) = -(ξ : ℝ) := hb_real.trans (abs_of_neg hξ0)
      have ha_eq : (a : ℝ) = (τ : ℝ) := by simp [a, hξ]
      have hneg_pos : 0 < -(ξ : ℝ) := neg_pos.2 hξ0
      have hξ_ne : (ξ : ℝ) ≠ 0 := hξ0.ne
      rw [hb_eq, ha_eq]
      have hsub : α - (τ : ℝ) / -(ξ : ℝ) = -((τ : ℝ) + α * (ξ : ℝ)) / -(ξ : ℝ) := by
        field_simp [hneg_pos.ne', hξ_ne]
        ring
      rw [hsub, abs_div, abs_neg, abs_of_pos hneg_pos, div_mul_cancel₀ _ hneg_pos.ne']
  have hle_sum : (b : ℝ) ≤ 1 + |(τ : ℝ)| + |(ξ : ℝ)| := by
    rw [hb_real]
    linarith [abs_nonneg (τ : ℝ)]
  have hpow_b : (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-((m + 1 : ℕ) : ℝ)) ≤
      (b : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hb_pos hle_sum (neg_nonpos.2 (Nat.cast_nonneg _))
  have hmul_lt : |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) < (b : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) :=
    hdiff_eq ▸ hlt.trans_le hpow_b
  have hdiv_lt : |α - (a : ℝ) / (b : ℝ)| < (b : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) / (b : ℝ) :=
    (lt_div_iff₀ hb_pos).2 hmul_lt
  have hpow_eq : (b : ℝ) ^ (-((m + 1 : ℕ) : ℝ)) / (b : ℝ) = 1 / (b : ℝ) ^ (m + 2) := by
    rw [rpow_neg_natCast_eq, div_eq_mul_inv, ← mul_inv, ← pow_succ]
    ring
  have hlt_m : 1 / (b : ℝ) ^ (m + 2) < 1 / (b : ℝ) ^ m := by
    have hpow_strict : (b : ℝ) ^ m < (b : ℝ) ^ (m + 2) :=
      pow_lt_pow_right₀ (by exact_mod_cast hb_gt_one) (by omega)
    exact one_div_lt_one_div_of_lt (pow_pos hb_pos m) hpow_strict
  refine ⟨a, b, hb_gt_one, ?_, hdiv_lt.trans (hpow_eq ▸ hlt_m)⟩
  intro heq
  exact hirr.ne_rat ((a : ℚ) / (b : ℚ)) (by simpa [Rat.cast_div] using heq)

private lemma lower_bound_of_irrational_not_liouville {α : ℝ} (hirr : Irrational α)
    (hnl : ¬ Liouville α) :
    ∃ C > (0 : ℝ), ∃ (M : ℕ) (R : ℝ),
      ∀ (τ ξ : ℤ), R ≤ |(τ : ℝ)| + |(ξ : ℝ)| →
        C * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(M : ℝ)) ≤ ‖(τ : ℂ) + (α : ℂ) * (ξ : ℂ)‖ := by
  simp only [Liouville, not_forall, not_exists, not_and, not_lt] at hnl
  obtain ⟨m, hm⟩ := hnl
  obtain ⟨c₁, hc₁, hc₁_bd⟩ := exists_pos_le_abs_intCast_add hirr
  refine ⟨min 1 c₁, lt_min zero_lt_one hc₁, m, 1, fun τ ξ hR ↦ ?_⟩
  have hnorm_sym : ‖(τ : ℂ) + (α : ℂ) * (ξ : ℂ)‖ = |(τ : ℝ) + α * (ξ : ℝ)| := by
    have h : ((τ : ℂ) + (α : ℂ) * (ξ : ℂ)) = (((τ : ℝ) + α * (ξ : ℝ) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [h, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm_sym]
  have h1_le : (1 : ℝ) ≤ 1 + |(τ : ℝ)| + |(ξ : ℝ)| := by
    linarith [abs_nonneg (τ : ℝ), abs_nonneg (ξ : ℝ)]
  have hpow_le_one : (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(m : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1_le (by simp)
  rcases le_or_gt (ξ.natAbs) 1 with hsmall | hlarge
  · have hcase : |(τ : ℝ) + α * (ξ : ℝ)| ≥ min 1 c₁ := by
      have : ξ = -1 ∨ ξ = 0 ∨ ξ = 1 := by omega
      rcases this with rfl | rfl | rfl
      · have heq : |(τ : ℝ) + α * ((-1 : ℤ) : ℝ)| = |α + ((-τ : ℤ) : ℝ)| := by
          rw [← abs_neg]
          push_cast
          ring_nf
        rw [heq]
        exact (min_le_right 1 c₁).trans (hc₁_bd (-τ))
      · simp only [Int.cast_zero, add_zero, abs_zero] at hR ⊢
        have hτ0 : τ ≠ 0 := fun h0 ↦ by subst h0; norm_num at hR
        have h1 : (1 : ℝ) ≤ |(τ : ℝ)| := by exact_mod_cast Int.one_le_abs hτ0
        simpa using (min_le_left 1 c₁).trans h1
      · have heq : |(τ : ℝ) + α * ((1 : ℤ) : ℝ)| = |α + (τ : ℝ)| := by
          push_cast; ring_nf
        rw [heq]
        exact (min_le_right 1 c₁).trans (hc₁_bd τ)
    calc min 1 c₁ * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(m : ℝ))
        ≤ min 1 c₁ * 1 := mul_le_mul_of_nonneg_left hpow_le_one (le_min zero_le_one hc₁.le)
      _ = min 1 c₁ := _root_.mul_one (min 1 c₁)
      _ ≤ |(τ : ℝ) + α * (ξ : ℝ)| := hcase
  · let b : ℤ := (ξ.natAbs : ℤ)
    have hb_gt : 1 < b := by
      dsimp only [b]
      omega
    have hb_pos : (0 : ℝ) < b := by positivity
    have hb_real : (b : ℝ) = |(ξ : ℝ)| := by
      dsimp only [b]
      rcases le_or_gt 0 ξ with hξ0 | hξ0
      · rw [Int.natAbs_of_nonneg hξ0, abs_of_nonneg (by exact_mod_cast hξ0)]
      · rw [Int.ofNat_natAbs_of_nonpos hξ0.le, Int.cast_neg, abs_of_neg (by exact_mod_cast hξ0)]
    let a : ℤ := if 0 ≤ ξ then -τ else τ
    have hne : α ≠ (a : ℝ) / (b : ℝ) := fun h ↦
      hirr.ne_rat ((a : ℚ) / (b : ℚ)) (by simpa [Rat.cast_div] using h)
    have hbd := hm a b hb_gt hne
    have hdiff_eq : |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) = |(τ : ℝ) + α * (ξ : ℝ)| := by
      by_cases hξ : 0 ≤ ξ
      · have hξ0 : (0 : ℝ) ≤ (ξ : ℝ) := by exact_mod_cast hξ
        have hb_eq : (b : ℝ) = (ξ : ℝ) := hb_real.trans (abs_of_nonneg hξ0)
        have ha_eq : (a : ℝ) = -(τ : ℝ) := by simp [a, hξ]
        have hξ_pos : (0 : ℝ) < (ξ : ℝ) := hb_eq ▸ hb_pos
        rw [hb_eq, ha_eq]
        have hsub : α - -(τ : ℝ) / (ξ : ℝ) = ((τ : ℝ) + α * (ξ : ℝ)) / (ξ : ℝ) := by
          field_simp [hξ_pos.ne']
          ring
        rw [hsub, abs_div, abs_of_pos hξ_pos, div_mul_cancel₀ _ hξ_pos.ne']
      · have hξ_lt : ξ < 0 := lt_of_not_ge hξ
        have hξ0 : (ξ : ℝ) < 0 := by exact_mod_cast hξ_lt
        have hb_eq : (b : ℝ) = -(ξ : ℝ) := hb_real.trans (abs_of_neg hξ0)
        have ha_eq : (a : ℝ) = (τ : ℝ) := by simp [a, hξ]
        have hneg_pos : 0 < -(ξ : ℝ) := neg_pos.2 hξ0
        have hξ_ne : (ξ : ℝ) ≠ 0 := hξ0.ne
        rw [hb_eq, ha_eq]
        have hsub : α - (τ : ℝ) / -(ξ : ℝ) = -((τ : ℝ) + α * (ξ : ℝ)) / -(ξ : ℝ) := by
          field_simp [hneg_pos.ne', hξ_ne]
          ring
        rw [hsub, abs_div, abs_neg, abs_of_pos hneg_pos, div_mul_cancel₀ _ hneg_pos.ne']
    have hpow_b : (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(m : ℝ)) ≤ (b : ℝ) ^ (-(m : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hb_pos (by rw [hb_real]; linarith [abs_nonneg (τ : ℝ)]) (by simp)
    have hb_ge1 : (1 : ℝ) ≤ b := by exact_mod_cast hb_gt.le
    have hmin : (b : ℝ) ^ (-(m : ℝ)) ≤ (1 / (b : ℝ) ^ m) * (b : ℝ) := by
      rw [rpow_neg_natCast_eq, one_div]
      exact le_mul_of_one_le_right (by positivity) hb_ge1
    calc min 1 c₁ * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(m : ℝ))
        ≤ 1 * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(m : ℝ)) :=
          mul_le_mul_of_nonneg_right (min_le_left 1 c₁) (by positivity)
      _ = (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(m : ℝ)) := _root_.one_mul _
      _ ≤ (b : ℝ) ^ (-(m : ℝ)) := hpow_b
      _ ≤ (1 / (b : ℝ) ^ m) * (b : ℝ) := hmin
      _ ≤ |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) := mul_le_mul_of_nonneg_right hbd hb_pos.le
      _ = |(τ : ℝ) + α * (ξ : ℝ)| := hdiff_eq

private lemma not_lower_bound_of_liouville {α : ℝ} (hL : Liouville α) :
    ¬ ∃ C > (0 : ℝ), ∃ (M : ℕ) (R : ℝ),
      ∀ (τ ξ : ℤ), R ≤ |(τ : ℝ)| + |(ξ : ℝ)| →
        C * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(M : ℝ)) ≤ ‖(τ : ℂ) + (α : ℂ) * (ξ : ℂ)‖ := by
  rintro ⟨C, hC, M, R, hbd⟩
  let B : ℤ := max (Int.ceil R) 2
  let S : Finset (ℤ × ℤ) :=
    (Finset.Icc (- (Nat.ceil ((|α| + 1) * (B : ℝ)) : ℤ))
      (Nat.ceil ((|α| + 1) * (B : ℝ)) : ℤ)).product (Finset.Icc (2 : ℤ) B)
  have hS_pos : ∀ p ∈ S, 0 < |α - (p.1 : ℝ) / (p.2 : ℝ)| := fun p _ ↦
    abs_pos.2 (sub_ne_zero.2 (hL.irrational.ne_rat ((p.1 : ℚ) / (p.2 : ℚ)) |> fun h ↦ by
      simpa [Rat.cast_div] using h))
  let δ : ℝ := if hne : S.Nonempty then S.inf' hne (fun p ↦ |α - (p.1 : ℝ) / (p.2 : ℝ)|) else 1
  have hδ : 0 < δ := by
    by_cases hne : S.Nonempty
    · dsimp only [δ]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact (Finset.lt_inf'_iff hne).2 fun p hp ↦ hS_pos p hp
    · simp [δ, hne]
  have hB_pos : (0 : ℝ) < (3 + |α|) ^ M := by positivity
  let ε : ℝ := min (C / (3 + |α|) ^ M) 1 * min δ 1
  have hε : 0 < ε := mul_pos (lt_min (div_pos hC hB_pos) zero_lt_one) (lt_min hδ zero_lt_one)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  let n : ℕ := M + 1 + (k + 1)
  obtain ⟨a, b, hb1, _, hab⟩ := hL n
  have hb2 : (2 : ℤ) ≤ b := by omega
  have hb_pos : (0 : ℝ) < b := by positivity
  have hb_ge_one : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb1.le
  have hab_lt_one : |α - (a : ℝ) / (b : ℝ)| < 1 := by
    refine hab.trans_le ?_
    rw [one_div_le (by positivity) zero_lt_one, one_div_one]
    exact one_le_pow₀ hb_ge_one
  have h2pow_inv : (1 / (b : ℝ) ^ (k + 1)) ≤ 1 / ((k : ℝ) + 1) := by
    have h2le : (2 : ℝ) ^ (k + 1) ≤ (b : ℝ) ^ (k + 1) :=
      pow_le_pow_left₀ zero_le_two (by exact_mod_cast hb2) (k + 1)
    have hk2 : ((k : ℝ) + 1) ≤ (2 : ℝ) ^ (k + 1) := by
      exact_mod_cast (Nat.lt_pow_self (a := 2) (n := k + 1) (by omega)).le
    exact one_div_le_one_div_of_le (by positivity) (hk2.trans h2le)
  have hB_lt_b : B < b := by
    by_contra hle
    have hb_le_B : b ≤ B := le_of_not_gt hle
    have ha_bd : |(a : ℝ)| ≤ (|α| + 1) * (B : ℝ) := by
      have ha1 : |(a : ℝ) / (b : ℝ)| ≤ |α| + 1 := by
        calc |(a : ℝ) / (b : ℝ)| = |α - (α - (a : ℝ) / (b : ℝ))| := by ring_nf
          _ ≤ |α| + |α - (a : ℝ) / (b : ℝ)| := abs_sub _ _
          _ ≤ |α| + 1 := add_le_add_right hab_lt_one.le |α|
      rw [abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos] at ha1
      exact ha1.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hb_le_B) (by positivity))
    have ha_mem : a ∈ Finset.Icc (- (Nat.ceil ((|α| + 1) * (B : ℝ)) : ℤ))
        (Nat.ceil ((|α| + 1) * (B : ℝ)) : ℤ) := by
      rw [Finset.mem_Icc, ← abs_le]
      have : |(a : ℝ)| ≤ (Nat.ceil ((|α| + 1) * (B : ℝ)) : ℝ) := ha_bd.trans (Nat.le_ceil _)
      exact_mod_cast this
    have hp_mem : (a, b) ∈ S := Finset.mem_product.2 ⟨ha_mem, Finset.mem_Icc.2 ⟨hb2, hb_le_B⟩⟩
    have hneS : S.Nonempty := ⟨(a, b), hp_mem⟩
    have hδ_le : δ ≤ |α - (a : ℝ) / (b : ℝ)| := by
      dsimp only [δ]
      rw [dite_eq_left_of_eq_true (eq_true hneS)]
      exact Finset.inf'_le _ hp_mem
    have hpow_n : (b : ℝ) ^ (k + 1) ≤ (b : ℝ) ^ n :=
      pow_le_pow_right₀ hb_ge_one (by omega)
    have hinv_n : (1 / (b : ℝ) ^ n) ≤ 1 / (b : ℝ) ^ (k + 1) :=
      one_div_le_one_div_of_le (by positivity) hpow_n
    have hε_le_δ : ε ≤ δ := by
      calc ε ≤ 1 * min δ 1 := mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
        _ = min δ 1 := _root_.one_mul (min δ 1)
        _ ≤ δ := min_le_left _ _
    linarith
  have hR_le : R ≤ |((-a : ℤ) : ℝ)| + |(b : ℝ)| := by
    have hRB : R ≤ (B : ℝ) := (Int.le_ceil R).trans (by exact_mod_cast le_max_left _ _)
    have hBb : (B : ℝ) ≤ (b : ℝ) := by exact_mod_cast hB_lt_b.le
    linarith [abs_nonneg ((-a : ℤ) : ℝ), abs_of_pos hb_pos]
  have hbd_ab := hbd (-a) b hR_le
  have hnorm_sym : ‖((-a : ℤ) : ℂ) + (α : ℂ) * (b : ℂ)‖ = |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) := by
    have h1 : (((-a : ℤ) : ℂ) + (α : ℂ) * (b : ℂ)) =
        ((((b : ℝ) * (α - (a : ℝ) / (b : ℝ)) : ℝ) : ℂ)) := by
      push_cast
      have hb_c : (b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hb_pos.ne'
      field_simp [hb_c]
      ring
    rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hb_pos, mul_comm]
  rw [hnorm_sym] at hbd_ab
  have ha_le_b : |((-a : ℤ) : ℝ)| ≤ (|α| + 1) * (b : ℝ) := by
    have ha1 : |(a : ℝ) / (b : ℝ)| ≤ |α| + 1 := by
      calc |(a : ℝ) / (b : ℝ)| = |α - (α - (a : ℝ) / (b : ℝ))| := by ring_nf
        _ ≤ |α| + |α - (a : ℝ) / (b : ℝ)| := abs_sub _ _
        _ ≤ |α| + 1 := add_le_add_right hab_lt_one.le |α|
    rw [abs_div, abs_of_pos hb_pos, div_le_iff₀ hb_pos] at ha1
    simpa [abs_neg] using ha1
  have hsum_le : 1 + |((-a : ℤ) : ℝ)| + |(b : ℝ)| ≤ (3 + |α|) * (b : ℝ) := by
    rw [abs_of_pos hb_pos]
    nlinarith [ha_le_b, hb_ge_one]
  have hpow_sum : ((3 + |α|) * (b : ℝ)) ^ (-(M : ℝ)) ≤
      (1 + |((-a : ℤ) : ℝ)| + |(b : ℝ)|) ^ (-(M : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos
      (by linarith [abs_nonneg ((-a : ℤ) : ℝ), abs_nonneg (b : ℝ)]) hsum_le (by simp)
  have hpow_mul : ((3 + |α|) * (b : ℝ)) ^ (-(M : ℝ)) =
      ((3 + |α|) ^ M)⁻¹ * ((b : ℝ) ^ M)⁻¹ := by
    rw [Real.mul_rpow (by positivity) hb_pos.le, rpow_neg_natCast_eq, rpow_neg_natCast_eq]
  have hC_lower : (C / (3 + |α|) ^ M) * ((b : ℝ) ^ M)⁻¹ ≤ |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) := by
    calc (C / (3 + |α|) ^ M) * ((b : ℝ) ^ M)⁻¹
        = C * ((3 + |α|) * (b : ℝ)) ^ (-(M : ℝ)) := by rw [hpow_mul, div_eq_mul_inv]; ring
      _ ≤ C * (1 + |((-a : ℤ) : ℝ)| + |(b : ℝ)|) ^ (-(M : ℝ)) :=
          mul_le_mul_of_nonneg_left hpow_sum hC.le
      _ ≤ |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) := hbd_ab
  have hmul_ab : |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) <
      (1 / (b : ℝ) ^ (k + 1)) * ((b : ℝ) ^ M)⁻¹ := by
    have hmul_b : |α - (a : ℝ) / (b : ℝ)| * (b : ℝ) < (1 / (b : ℝ) ^ n) * (b : ℝ) :=
      mul_lt_mul_of_pos_right hab hb_pos
    refine hmul_b.trans_eq ?_
    have hn_eq : (b : ℝ) ^ n = (b : ℝ) ^ M * (b : ℝ) * (b : ℝ) ^ (k + 1) := by
      simp only [n]
      ring
    rw [hn_eq]
    field_simp [hb_pos.ne']
  have hcomp_lt : C / (3 + |α|) ^ M < 1 / ((k : ℝ) + 1) := by
    have h1 : (C / (3 + |α|) ^ M) * ((b : ℝ) ^ M)⁻¹ <
        (1 / (b : ℝ) ^ (k + 1)) * ((b : ℝ) ^ M)⁻¹ := hC_lower.trans_lt hmul_ab
    have hposM : (0 : ℝ) < ((b : ℝ) ^ M)⁻¹ := by positivity
    exact (lt_of_mul_lt_mul_right h1 hposM.le).trans_le h2pow_inv
  have hε_le_C : ε ≤ C / (3 + |α|) ^ M := by
    calc ε ≤ min (C / (3 + |α|) ^ M) 1 * 1 :=
          mul_le_mul_of_nonneg_left (min_le_right δ 1) (by positivity)
      _ = min (C / (3 + |α|) ^ M) 1 := _root_.mul_one (min (C / (3 + |α|) ^ M) 1)
      _ ≤ C / (3 + |α|) ^ M := min_le_left (C / (3 + |α|) ^ M) 1
  linarith

/-- **Greenfield–Wallach theorem for two-dimensional real vector fields:**
the operator $D_t + \alpha D_x$ ($\alpha \in \mathbb{R}$) on $\mathbb{T}^2$ is globally
hypoelliptic if and only if $\alpha$ is an irrational non-Liouville number. -/
theorem isGloballyHypoelliptic_twoDim_real_iff (α : ℝ) :
    IsGloballyHypoelliptic
        (firstOrderOp (d := Fin 2) (T := 2 * π)
          ![SmoothTorusFun.const 1, SmoothTorusFun.const (α : ℂ)] 0) ↔
      Irrational α ∧ ¬ Liouville α := by
  let σ : (Fin 2 → ℤ) → ℂ := fun n ↦ (n 0 : ℂ) + (α : ℂ) * (n 1 : ℂ)
  have hσ : ∀ (u : TorusDistribution (Fin 2) (2 * π)) (n : Fin 2 → ℤ),
      (firstOrderOp (d := Fin 2) (T := 2 * π)
        ![SmoothTorusFun.const 1, SmoothTorusFun.const (α : ℂ)] 0 u).fourierCoeff n =
        σ n * u.fourierCoeff n := fun u n ↦ by
    have hcoeff := fourierCoeff_firstOrderOp_const_two_pi ![1, (α : ℂ)] 0 u n
    have hconst : (fun j : Fin 2 ↦
          SmoothTorusFun.const (d := Fin 2) (T := 2 * π) ((![1, (α : ℂ)] : Fin 2 → ℂ) j)) =
        ![SmoothTorusFun.const (d := Fin 2) (T := 2 * π) 1,
          SmoothTorusFun.const (d := Fin 2) (T := 2 * π) (α : ℂ)] := by
      funext j
      fin_cases j <;> simp
    rw [← hconst]
    rw [SmoothTorusFun.const_zero] at hcoeff
    rw [hcoeff]
    simp [σ, Fin.sum_univ_two]
  rw [isGloballyHypoelliptic_iff_lower_bound _ σ hσ]
  have hequiv :
      (∃ C > (0 : ℝ), ∃ (M : ℕ) (R : ℝ),
        ∀ n : Fin 2 → ℤ, R ≤ ‖n‖ → C * (1 + ‖n‖) ^ (-(M : ℝ)) ≤ ‖σ n‖) ↔
      (∃ C > (0 : ℝ), ∃ (M : ℕ) (R : ℝ),
        ∀ τ ξ : ℤ, R ≤ |(τ : ℝ)| + |(ξ : ℝ)| →
          C * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(M : ℝ)) ≤ ‖(τ : ℂ) + (α : ℂ) * (ξ : ℂ)‖) := by
    have hnorm_bound : ∀ (τ ξ : ℤ),
        ‖![τ, ξ]‖ ≤ |(τ : ℝ)| + |(ξ : ℝ)| ∧
          |(τ : ℝ)| + |(ξ : ℝ)| ≤ 2 * ‖![τ, ξ]‖ := fun τ ξ ↦ by
      have h1 : ‖![τ, ξ]‖ ≤ |(τ : ℝ)| + |(ξ : ℝ)| := by
        simpa [Fin.sum_univ_two] using norm_le_sumAbs ![τ, ξ]
      have h2 : |(τ : ℝ)| + |(ξ : ℝ)| ≤ 2 * ‖![τ, ξ]‖ := by
        have hs := sumAbs_le_card_mul_norm ![τ, ξ]
        simpa [Fin.sum_univ_two, Fintype.card_fin] using hs
      exact ⟨h1, h2⟩
    constructor
    · rintro ⟨C, hC, M, R, hbd⟩
      refine ⟨C * (2 : ℝ) ^ (-(M : ℝ)), by positivity, M, 2 * max R 0 + 1, fun τ ξ hR ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hnorm_bound τ ξ
      have hR_norm : R ≤ ‖![τ, ξ]‖ := by
        have := (le_max_left R 0)
        linarith
      have hrev : (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(M : ℝ)) ≤
          (1 + ‖![τ, ξ]‖) ^ (-(M : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by linarith [norm_nonneg ![τ, ξ]])
          (by linarith) (by simp)
      have h_scale : C * (2 : ℝ) ^ (-(M : ℝ)) * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(M : ℝ)) ≤
          C * (1 + ‖![τ, ξ]‖) ^ (-(M : ℝ)) := by
        calc C * (2 : ℝ) ^ (-(M : ℝ)) * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(M : ℝ))
            ≤ C * (2 : ℝ) ^ (-(M : ℝ)) * (1 + ‖![τ, ξ]‖) ^ (-(M : ℝ)) :=
              mul_le_mul_of_nonneg_left hrev (by positivity)
          _ ≤ C * (1 * (1 + ‖![τ, ξ]‖) ^ (-(M : ℝ))) := by
              have h2le : (2 : ℝ) ^ (-(M : ℝ)) ≤ 1 :=
                Real.rpow_le_one_of_one_le_of_nonpos one_le_two (by simp)
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right h2le (by positivity)) hC.le
          _ = C * (1 + ‖![τ, ξ]‖) ^ (-(M : ℝ)) := by rw [one_mul]
      simpa [σ] using h_scale.trans (hbd ![τ, ξ] hR_norm)
    · rintro ⟨C, hC, M, R, hbd⟩
      refine ⟨C * (2 : ℝ) ^ (-(M : ℝ)), by positivity, M, max R 0, fun n hn ↦ ?_⟩
      have hsum_ge : R ≤ |(n 0 : ℝ)| + |(n 1 : ℝ)| :=
        (le_max_left R 0).trans (hn.trans (by simpa [Fin.sum_univ_two] using norm_le_sumAbs n))
      have hle2 : 1 + |(n 0 : ℝ)| + |(n 1 : ℝ)| ≤ 2 * (1 + ‖n‖) := by
        have hs := sumAbs_le_card_mul_norm n
        simp only [Fin.sum_univ_two, Fintype.card_fin, Nat.cast_ofNat] at hs
        linarith
      have hpow : (2 * (1 + ‖n‖)) ^ (-(M : ℝ)) ≤
          (1 + |(n 0 : ℝ)| + |(n 1 : ℝ)|) ^ (-(M : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos
          (by linarith [abs_nonneg (n 0 : ℝ), abs_nonneg (n 1 : ℝ)]) hle2 (by simp)
      calc C * (2 : ℝ) ^ (-(M : ℝ)) * (1 + ‖n‖) ^ (-(M : ℝ))
          = C * (2 * (1 + ‖n‖)) ^ (-(M : ℝ)) := by
            rw [Real.mul_rpow zero_le_two (by linarith [norm_nonneg n])]
            ring
        _ ≤ C * (1 + |(n 0 : ℝ)| + |(n 1 : ℝ)|) ^ (-(M : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow hC.le
        _ ≤ ‖(n 0 : ℂ) + (α : ℂ) * (n 1 : ℂ)‖ := hbd (n 0) (n 1) hsum_ge
        _ = ‖σ n‖  := by rfl
  rw [hequiv]
  constructor
  · intro hbd
    have hirr : Irrational α := by
      rintro ⟨q, rfl⟩
      obtain ⟨C, hC, M, R, hbd'⟩ := hbd
      let k : ℤ := Int.ceil (max R 1)
      let τ : ℤ := -q.num * k
      let ξ : ℤ := (q.den : ℤ) * k
      have hk_pos : (0 : ℝ) < k := lt_of_lt_of_le zero_lt_one
        ((le_max_right R 1).trans (Int.le_ceil _))
      have hden_pos : (0 : ℝ) < q.den := by exact_mod_cast q.den_pos
      have hR : R ≤ |(τ : ℝ)| + |(ξ : ℝ)| := by
        have hkR : R ≤ (k : ℝ) := (le_max_left R 1).trans (Int.le_ceil _)
        have hξ_ge : (k : ℝ) ≤ |(ξ : ℝ)| := by
          have h1q : (1 : ℝ) ≤ q.den := by exact_mod_cast q.pos
          simp only [ξ, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_pos hden_pos,
            abs_of_pos hk_pos]
          exact le_mul_of_one_le_left hk_pos.le h1q
        linarith [abs_nonneg (τ : ℝ)]
      have hzero : ((τ : ℂ) + ((q : ℝ) : ℂ) * (ξ : ℂ)) = 0 := by
        have hq : ((q : ℝ) : ℂ) = (q.num : ℂ) / (q.den : ℂ) := by
          push_cast [Rat.cast_def]; rfl
        rw [hq]
        have hden0 : (q.den : ℂ) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
        simp only [τ, ξ, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
        field_simp [hden0]
        ring
      have hle := hbd' τ ξ hR
      rw [hzero, norm_zero] at hle
      have hpos_rhs : 0 < C * (1 + |(τ : ℝ)| + |(ξ : ℝ)|) ^ (-(M : ℝ)) := by
        have : 0 < 1 + |(τ : ℝ)| + |(ξ : ℝ)| := by
          linarith [abs_nonneg (τ : ℝ), abs_nonneg (ξ : ℝ)]
        positivity
      linarith
    exact ⟨hirr, fun hL ↦ not_lower_bound_of_liouville hL hbd⟩
  · rintro ⟨hirr, hnl⟩
    exact lower_bound_of_irrational_not_liouville hirr hnl

/-- Any non-real constant-coefficient elliptic two-dimensional vector field
$D_t + \alpha D_x - \lambda$ ($\alpha \in \mathbb{C} \setminus \mathbb{R}$,
$\lambda \in \mathbb{C}$) is globally hypoelliptic on $\mathbb{T}^2$. -/
theorem isGloballyHypoelliptic_twoDim_nonreal {α : ℂ} (hα : α.im ≠ 0) (μ : ℂ) :
    IsGloballyHypoelliptic
      (firstOrderOp (d := Fin 2) (T := 2 * π)
        ![SmoothTorusFun.const 1, SmoothTorusFun.const α] (SmoothTorusFun.const (-μ))) := by
  let σ : (Fin 2 → ℤ) → ℂ := fun n ↦ (n 0 : ℂ) + α * (n 1 : ℂ) - μ
  have hσ : ∀ (u : TorusDistribution (Fin 2) (2 * π)) (n : Fin 2 → ℤ),
      (firstOrderOp (d := Fin 2) (T := 2 * π)
        ![SmoothTorusFun.const 1, SmoothTorusFun.const α] (SmoothTorusFun.const (-μ))
          u).fourierCoeff n = σ n * u.fourierCoeff n := fun u n ↦ by
    have hcoeff := fourierCoeff_firstOrderOp_const_two_pi ![1, α] (-μ) u n
    have hconst : (fun j : Fin 2 ↦
          SmoothTorusFun.const (d := Fin 2) (T := 2 * π) ((![1, α] : Fin 2 → ℂ) j)) =
        ![SmoothTorusFun.const (d := Fin 2) (T := 2 * π) 1,
          SmoothTorusFun.const (d := Fin 2) (T := 2 * π) α] := by
      funext j
      fin_cases j <;> simp
    rw [← hconst, hcoeff]
    simp [σ, Fin.sum_univ_two, sub_eq_add_neg]
  rw [isGloballyHypoelliptic_iff_lower_bound _ σ hσ]
  let Bξ : ℝ := (2 * |μ.im| + 1) / |α.im|
  let R : ℝ := Bξ + ‖α‖ * Bξ + ‖μ‖ + 1
  have hBξ_pos : 0 < Bξ := div_pos (by positivity) (abs_pos.2 hα)
  have hC_eq : |α.im| * Bξ - |μ.im| = |μ.im| + 1 := by
    dsimp only [Bξ]
    have haim : |α.im| ≠ 0 := abs_ne_zero.2 hα
    field_simp [haim]
    ring
  have hC_pos : 0 < min 1 (|μ.im| + 1) := lt_min zero_lt_one (by positivity)
  refine ⟨min 1 (|μ.im| + 1), hC_pos, 0, R, fun n hn ↦ ?_⟩
  rw [Nat.cast_zero, neg_zero, Real.rpow_zero, _root_.mul_one]
  by_cases hξ : Bξ ≤ |(n 1 : ℝ)|
  · have him : |μ.im| + 1 ≤ |(σ n).im| := by
      have him_eq : (σ n).im = α.im * (n 1 : ℝ) - μ.im := by
        simp [σ, Complex.add_im, Complex.sub_im, Complex.mul_im]
      rw [him_eq]
      have htri : |α.im| * |(n 1 : ℝ)| - |μ.im| ≤ |α.im * (n 1 : ℝ) - μ.im| := by
        have := abs_sub_abs_le_abs_sub (α.im * (n 1 : ℝ)) μ.im
        simpa [abs_mul] using this
      have hmul : |α.im| * Bξ ≤ |α.im| * |(n 1 : ℝ)| :=
        mul_le_mul_of_nonneg_left hξ (abs_nonneg _)
      linarith [hC_eq]
    calc min 1 (|μ.im| + 1) ≤ |μ.im| + 1 := min_le_right 1 (|μ.im| + 1)
      _ ≤ |(σ n).im| := him
      _ ≤ ‖σ n‖ := Complex.abs_im_le_norm (σ n)
  · have hξ_lt : |(n 1 : ℝ)| < Bξ := lt_of_not_ge hξ
    have h0 : R ≤ |(n 0 : ℝ)| + Bξ := by
      have h0_le : ‖n‖ ≤ max |(n 0 : ℝ)| |(n 1 : ℝ)| := by
        refine (pi_norm_le_iff_of_nonneg (le_max_of_le_left (abs_nonneg _))).2 fun i ↦ ?_
        fin_cases i
        · exact (le_max_left _ _).trans' (by simp [Int.norm_eq_abs])
        · exact (le_max_right _ _).trans' (by simp [Int.norm_eq_abs])
      have hmax : max |(n 0 : ℝ)| |(n 1 : ℝ)| ≤ |(n 0 : ℝ)| + Bξ :=
        max_le (le_add_of_nonneg_right hBξ_pos.le) (by linarith [abs_nonneg (n 0 : ℝ)])
      linarith [hn, h0_le, hmax]
    have hτ : ‖α‖ * Bξ + ‖μ‖ + 1 ≤ |(n 0 : ℝ)| := by
      dsimp only [R] at h0
      linarith
    have hsub : ‖(n 0 : ℂ)‖ - (‖α‖ * ‖(n 1 : ℂ)‖ + ‖μ‖) ≤ ‖σ n‖ := by
      have htri1 : ‖(n 0 : ℂ)‖ - ‖α * (n 1 : ℂ) - μ‖ ≤ ‖σ n‖ := by
        have h1 : ‖(n 0 : ℂ)‖ ≤ ‖σ n‖ + ‖-(α * (n 1 : ℂ) - μ)‖ := by
          rw [show (n 0 : ℂ) = σ n + -(α * (n 1 : ℂ) - μ) by simp [σ]]
          exact norm_add_le _ _
        rw [norm_neg] at h1
        linarith
      have htri2 : ‖α * (n 1 : ℂ) - μ‖ ≤ ‖α‖ * ‖(n 1 : ℂ)‖ + ‖μ‖ := by
        calc ‖α * (n 1 : ℂ) - μ‖ ≤ ‖α * (n 1 : ℂ)‖ + ‖μ‖ := norm_sub_le _ _
          _ = ‖α‖ * ‖(n 1 : ℂ)‖ + ‖μ‖ := by rw [norm_mul]
      linarith
    have hnorm0 : ‖(n 0 : ℂ)‖ = |(n 0 : ℝ)| := by simp [Complex.norm_intCast]
    have hnorm1 : ‖(n 1 : ℂ)‖ = |(n 1 : ℝ)| := by simp [Complex.norm_intCast]
    rw [hnorm0, hnorm1] at hsub
    have hmul1 : ‖α‖ * |(n 1 : ℝ)| ≤ ‖α‖ * Bξ :=
      mul_le_mul_of_nonneg_left hξ_lt.le (norm_nonneg α)
    calc min 1 (|μ.im| + 1) ≤ 1 := min_le_left 1 (|μ.im| + 1)
      _ ≤ ‖σ n‖ := by linarith [hτ, hsub, hmul1]

end TwoDimensionalVectorFields

section Witnesses

local instance instFactTwoPiPosHypoWitness : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-- Concrete positive 2D real witness: `D_t + √2 D_x` is globally hypoelliptic on `𝕋²`. -/
theorem isGloballyHypoelliptic_twoDim_sqrt_two :
    IsGloballyHypoelliptic
      (firstOrderOp (d := Fin 2) (T := 2 * π)
        ![SmoothTorusFun.const 1, SmoothTorusFun.const (Real.sqrt 2 : ℂ)] 0) :=
  (isGloballyHypoelliptic_twoDim_real_iff (Real.sqrt 2)).2
    ⟨irrational_sqrt_two, TauCeti.badlyApproximable_sqrt_two.not_liouville⟩

/-- Concrete positive 2D complex elliptic witness: `D_t + i D_x` is globally hypoelliptic on
`𝕋²`. -/
theorem isGloballyHypoelliptic_twoDim_I :
    IsGloballyHypoelliptic
      (firstOrderOp (d := Fin 2) (T := 2 * π)
        ![SmoothTorusFun.const 1, SmoothTorusFun.const Complex.I] 0) := by
  have h := isGloballyHypoelliptic_twoDim_nonreal (α := Complex.I) (by simp) 0
  simpa only [neg_zero, SmoothTorusFun.const_zero] using h

/-- Concrete negative 2D rational witness: `D_t + D_x` is not globally hypoelliptic on `𝕋²`. -/
theorem not_isGloballyHypoelliptic_twoDim_one :
    ¬ IsGloballyHypoelliptic
        (firstOrderOp (d := Fin 2) (T := 2 * π)
          ![SmoothTorusFun.const 1, SmoothTorusFun.const ((1 : ℝ) : ℂ)] 0) := by
  rw [isGloballyHypoelliptic_twoDim_real_iff 1]
  rintro ⟨hirr, -⟩
  exact hirr ⟨1, by simp⟩

/-- Concrete negative 2D irrational Liouville witness: `D_t + (liouvilleNumber 2) D_x` is not
globally hypoelliptic on `𝕋²`. -/
theorem not_isGloballyHypoelliptic_twoDim_liouvilleNumber :
    ¬ IsGloballyHypoelliptic
        (firstOrderOp (d := Fin 2) (T := 2 * π)
          ![SmoothTorusFun.const 1, SmoothTorusFun.const (liouvilleNumber 2 : ℂ)] 0) := by
  rw [isGloballyHypoelliptic_twoDim_real_iff (liouvilleNumber 2)]
  rintro ⟨-, hnl⟩
  exact hnl (liouville_liouvilleNumber (by norm_num : (2 : ℕ) ≤ 2))

end Witnesses

end TorusDistribution

end PaperLib

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
public import Mathlib.NumberTheory.NumberField.InfinitePlace.Basic
public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.ApproximationDomain
public import TauCeti.NumberTheory.DiophantineApproximation.Subspace.Volume
public import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.SuccessiveMinima

import TauCeti.NumberTheory.Height.Subspace.Basic
import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous.Basic
import TauCeti.RingTheory.MvPolynomial.MultiHomogeneous.Ideal
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtDichotomy
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtEval
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtIndex
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtMinima
import PaperLib.NumberTheory.DiophantineApproximation.SchmidtPolynomial

/-!
# Hyperplane finiteness at zero weight for Schmidt's Subspace Theorem

This module proves **Theorem (P1)** (`exists_finset_hyperplanes_of_weight_zero`), combining
the auxiliary polynomial (`SchmidtPolynomial`), the evaluation step (`SchmidtEval`), the
height dichotomy (`SchmidtDichotomy`), Northcott finiteness, and the multihomogeneous Roth
lemma (`SchmidtIndex`).
-/

public section

open Finset Module MvPolynomial NumberField NumberField.mixedEmbedding
open TauCeti.NumberField NumberField.SchmidtMinima NumberField.SchmidtDichotomy
open NumberField.SchmidtPolynomial NumberField.SchmidtIndex NumberField.SchmidtEval
open scoped ENNReal Matrix Pointwise

namespace NumberField.SchmidtHyperplane

/-! ### Section 3: Theorem (P1) — Hyperplane finiteness at zero weight -/

section TheoremP1

/-- **Theorem (P1)** (Bombieri–Gubler §7.5, hyperplane finiteness at zero weight):
given `n ≥ 2`, a finite set of finite places `S₀`, linearly independent linear forms `L v`,
exponents `c` of total weight `0`, and `δ > 0`, there exist `Q₀ ≥ 1` and a finite set `T` of
proper subspaces of `K^n` such that whenever `Q ≥ Q₀` and `μ_{n-1}(Q) ≤ Q ^ (-δ)`, every realizing
basis `x` has its hyperplane `span {x 0, …, x (n - 2)}` in `T`. -/
theorem exists_finset_hyperplanes_of_weight_zero {K : Type*} [Field K] [NumberField K]
    {n : ℕ} (hn : 2 ≤ n)
    (S₀ : Finset (FinitePlace K))
    {L : AbsoluteValue K ℝ → Fin n → Dual K (Fin n → K)}
    (hLinf : ∀ v : InfinitePlace K, LinearIndependent K (L v.val))
    (hLfin : ∀ v ∈ S₀, LinearIndependent K (L v.val))
    {c : AbsoluteValue K ℝ → Fin n → ℝ} (hc0 : approxWeight S₀ c = 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ (Q₀ : ℝ) (T : Finset (Submodule K (Fin n → K))),
      1 ≤ Q₀ ∧
      (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ {Q : ℝ}, Q₀ ≤ Q →
        (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (n - 2) ≤ Q ^ (-δ) →
        ∀ {x : Fin n → Fin n → K},
          LinearIndependent K x →
          (∀ l, x l ∈ approxModule S₀ L c Q) →
          (∀ l : Fin n, (fun j ↦ mixedEmbedding K (x l j)) ∈
            (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q) →
          Submodule.span K (x '' {l : Fin n | l.val < n - 1}) ∈ T := by
  classical
  let D : ℕ := finrank ℚ K
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.mpr Module.finrank_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  -- Obtain the height dichotomy constants (`Q₀, T₁, c_lo, C_lo, C_hi, C₀`).
  obtain ⟨Q₀, T₁, c_lo, C_lo, C_hi, C₀, hQ₀1, hT₁_prop, hc_lo_pos, hC_hi_nn, hdich⟩ :=
    height_dichotomy hn S₀ hLinf hLfin hc0 hδ
  -- Obtain the auxiliary-polynomial constant `C_P ≥ 2` for `κ := InfinitePlace K ⊕ S₀`.
  let κ := InfinitePlace K ⊕ {v : FinitePlace K // v ∈ S₀}
  let A : AbsoluteValue K ℝ → Matrix (Fin n) (Fin n) K :=
    fun v ↦ Matrix.of fun a b ↦ L v a (Pi.single b 1)
  let Aκ : κ → Matrix (Fin n) (Fin n) K := fun u ↦
    match u with
    | .inl v => A v.val
    | .inr v => A v.val.val
  have hAκ : ∀ u : κ, IsUnit (Aκ u).det := fun u ↦ by
    cases u with
    | inl v => exact isUnit_det_formMatrix (hLinf v)
    | inr v => exact isUnit_det_formMatrix (hLfin v.val v.property)
  obtain ⟨C_P, hCP2, haux⟩ := exists_auxiliary_multihomogeneous_poly (by omega : 0 < n) Aκ hAκ
  -- Non-circular parameter selection.
  let W : ℝ := max 1 (approxAbsWeight S₀ c)
  have hW_pos : 0 < W := zero_lt_one.trans_le (le_max_left _ _)
  have habs_le_W : approxAbsWeight S₀ c ≤ W := le_max_right _ _
  let ε₀ : ℝ := min (1 / 8) ((D : ℝ) * δ / (32 * n * W))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_le : ε₀ ≤ 1 / 8 := min_le_left _ _
  let γ : ℝ := min (1 / 4) ((D : ℝ) * δ / (16 * W))
  have hγ_pos : 0 < γ := lt_min (by norm_num) (by positivity)
  have hγ_le : γ ≤ 1 / 4 := min_le_left _ _
  let η : ℝ := (D : ℝ) * δ / (16 * n * W)
  have hη_pos : 0 < η := by positivity
  have hsmall : (n * (η + 2 * ε₀) + γ) * approxAbsWeight S₀ c ≤
      (3 / 16 : ℝ) * (D : ℝ) * δ := by
    have h1 : (n : ℝ) * η * W = (1 / 16 : ℝ) * (D : ℝ) * δ := by
      dsimp only [η]; field_simp [hn_pos.ne', hW_pos.ne']
    have h2 : 2 * (n : ℝ) * ε₀ * W ≤ (1 / 16 : ℝ) * (D : ℝ) * δ := by
      have hε2 : ε₀ ≤ (D : ℝ) * δ / (32 * n * W) := min_le_right _ _
      calc 2 * (n : ℝ) * ε₀ * W
          ≤ 2 * (n : ℝ) * ((D : ℝ) * δ / (32 * n * W)) * W := by
            have := mul_le_mul_of_nonneg_left hε2 (by positivity : 0 ≤ 2 * (n : ℝ))
            exact mul_le_mul_of_nonneg_right this hW_pos.le
        _ = (1 / 16 : ℝ) * (D : ℝ) * δ := by field_simp [hn_pos.ne', hW_pos.ne']; ring
    have h3 : γ * W ≤ (1 / 16 : ℝ) * (D : ℝ) * δ := by
      have hγ2 : γ ≤ (D : ℝ) * δ / (16 * W) := min_le_right _ _
      calc γ * W ≤ ((D : ℝ) * δ / (16 * W)) * W := mul_le_mul_of_nonneg_right hγ2 hW_pos.le
        _ = (1 / 16 : ℝ) * (D : ℝ) * δ := by field_simp [hW_pos.ne']
    have habs_nn : 0 ≤ approxAbsWeight S₀ c := by
      rw [approxAbsWeight_def]
      exact add_nonneg
        (sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ ↦ abs_nonneg _))
        (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _)
    calc (n * (η + 2 * ε₀) + γ) * approxAbsWeight S₀ c
        ≤ (n * (η + 2 * ε₀) + γ) * W := mul_le_mul_of_nonneg_left habs_le_W (by positivity)
      _ = (n : ℝ) * η * W + 2 * (n : ℝ) * ε₀ * W + γ * W := by ring
      _ ≤ (3 / 16 : ℝ) * (D : ℝ) * δ := by linarith
  -- Choose `B ≥ 1` with `(n - 1) / (B + 1) ≤ ε₀ / 4`.
  obtain ⟨B₀, hB₀⟩ := exists_nat_gt (4 * ((n - 1 : ℕ) : ℝ) / ε₀)
  let B : ℕ := max 1 B₀
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB_bound : ((n - 1 : ℕ) : ℝ) / (B + 1 : ℝ) ≤ ε₀ / 4 := by
    have hB_gt : 4 * ((n - 1 : ℕ) : ℝ) / ε₀ < (B + 1 : ℝ) := by
      have h1 : (B₀ : ℝ) ≤ B := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have h2 : 4 * ((n - 1 : ℕ) : ℝ) < (B + 1 : ℝ) * ε₀ := (div_lt_iff₀ hε₀_pos).mp hB_gt
    linarith
  -- Choose `m ≥ 1` with `2 * D * card κ * n * exp (-2 * η^2 * m) ≤ 1 / 2`.
  let K_aux : ℝ := 2 * (D : ℝ) * (Fintype.card κ : ℝ) * n
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (Real.log (max 1 (2 * K_aux)) / (2 * η ^ 2))
  let m : ℕ := max 1 m₀
  have hm_pos : 0 < m := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hm_cond : 2 * (finrank ℚ K : ℝ) * Fintype.card κ * n *
      Real.exp (-(2 * η ^ 2 * m)) ≤ 1 / 2 := by
    have hm_gt : Real.log (max 1 (2 * K_aux)) / (2 * η ^ 2) < (m : ℝ) :=
      hm₀.trans_le (Nat.cast_le.mpr (le_max_right _ _))
    have hmul : Real.log (max 1 (2 * K_aux)) < 2 * η ^ 2 * (m : ℝ) :=
      ((div_lt_iff₀ (by positivity)).mp hm_gt).trans_eq (mul_comm _ _)
    have hexp_inv : Real.exp (-(2 * η ^ 2 * (m : ℝ))) ≤ (max 1 (2 * K_aux))⁻¹ := by
      rw [Real.exp_neg]
      refine inv_anti₀ (zero_lt_one.trans_le (le_max_left _ _)) ?_
      rw [← Real.exp_log (zero_lt_one.trans_le (le_max_left _ _))]
      exact Real.exp_le_exp.mpr hmul.le
    calc 2 * (finrank ℚ K : ℝ) * Fintype.card κ * n * Real.exp (-(2 * η ^ 2 * m))
        = K_aux * Real.exp (-(2 * η ^ 2 * (m : ℝ))) := rfl
      _ ≤ K_aux * (max 1 (2 * K_aux))⁻¹ := mul_le_mul_of_nonneg_left hexp_inv (by positivity)
      _ ≤ 1 / 2 := by
          by_cases hK0 : K_aux = 0
          · rw [hK0, zero_mul]; norm_num
          · have hK_pos : 0 < K_aux := lt_of_le_of_ne (by positivity) (Ne.symm hK0)
            have hle : 2 * K_aux ≤ max 1 (2 * K_aux) := le_max_right _ _
            have hmax_pos : 0 < max 1 (2 * K_aux) := zero_lt_one.trans_le (le_max_left _ _)
            rw [mul_inv_le_iff₀ hmax_pos]
            linarith
  -- Choose `σ ∈ (0, 1/2]` so `2 * σ^(1 / 2^(m-1)) ≤ ε₀ / 4`.
  let σ : ℝ := min (1 / 2) ((ε₀ / 8) ^ (2 ^ (m - 1)))
  have hσ_pos : 0 < σ := lt_min (by norm_num) (pow_pos (by positivity) _)
  have hσ_le : σ ≤ 1 / 2 := min_le_left _ _
  have hσ_roth : 2 * (m : ℝ) * σ ^ ((1 : ℝ) / (2 : ℝ) ^ (m - 1)) ≤ (m : ℝ) * ε₀ / 4 := by
    have hpow : σ ^ ((1 : ℝ) / (2 : ℝ) ^ (m - 1)) ≤ ε₀ / 8 := by
      have h1 : σ ≤ (ε₀ / 8) ^ (2 ^ (m - 1)) := min_le_right _ _
      have h2 := Real.rpow_le_rpow hσ_pos.le h1 (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m - 1))
      refine h2.trans_eq ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      have hcancel : ((2 ^ (m - 1) : ℕ) : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ (m - 1)) = 1 := by
        rw [Nat.cast_pow, Nat.cast_ofNat]
        field_simp [pow_ne_zero (m - 1) (two_ne_zero : (2 : ℝ) ≠ 0)]
      rw [hcancel, Real.rpow_one]
    calc 2 * (m : ℝ) * σ ^ ((1 : ℝ) / (2 : ℝ) ^ (m - 1))
        ≤ 2 * (m : ℝ) * (ε₀ / 8) := mul_le_mul_of_nonneg_left hpow (by positivity)
      _ = (m : ℝ) * ε₀ / 4 := by ring
  -- Choose `Q_min ≥ max Q₀ (exp 1)` large enough for evaluation step and Roth height threshold.
  let C_inf (v : InfinitePlace K) : ℝ :=
    (4 : ℝ) ^ n * C_P * max 1 (∑ j : Fin n, ∑ i : Fin n, v ((A v.val)⁻¹ j i)) * ((n : ℝ) ^ 2 / ε₀)
  let M_fin (v : FinitePlace K) : ℝ := max 1 (∑ j : Fin n, ∑ i : Fin n, v ((A v.val)⁻¹ j i))
  let C_eval : ℝ := (∏ v : InfinitePlace K, C_inf v ^ v.mult) * ∏ v ∈ S₀, M_fin v
  let K_Roth : ℝ :=
    σ⁻¹ * ((D : ℝ) * Real.log C_P * m +
      (D : ℝ) * (2 * n * Real.log (4 * (B + 1 : ℝ)) + 4 * m)) +
      (D : ℝ) * Real.log (2 * (B + 1 : ℝ))
  let M_Q : ℝ := max 1 (max (16 * |Real.log C_eval| / ((D : ℝ) * δ))
    (max (2 * |C_lo| / c_lo) (4 * ((n - 1 : ℕ) : ℝ) * |K_Roth| / ((1 - γ) * c_lo))))
  have hMQ1 : 1 ≤ M_Q := le_max_left _ _
  let Q_min : ℝ := max Q₀ (Real.exp M_Q)
  have hQmin_Q₀ : Q₀ ≤ Q_min := le_max_left _ _
  have hQmin_exp : Real.exp M_Q ≤ Q_min := le_max_right _ _
  have hQmin_gt1 : 1 < Q_min :=
    (Real.one_lt_exp_iff.mpr (zero_lt_one.trans_le hMQ1)).trans_le hQmin_exp
  have hQmin_pos : 0 < Q_min := zero_lt_one.trans hQmin_gt1
  have hlogQmin_ge : M_Q ≤ Real.log Q_min := (Real.le_log_iff_exp_le hQmin_pos).mpr hQmin_exp
  have hlogQmin_pos : 0 < Real.log Q_min := (zero_lt_one.trans_le hMQ1).trans_le hlogQmin_ge
  have hCeval_cond : Real.log C_eval / Real.log Q_min ≤ (1 / 16 : ℝ) * (D : ℝ) * δ := by
    have h1 : 16 * |Real.log C_eval| / ((D : ℝ) * δ) ≤ Real.log Q_min :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlogQmin_ge
    have h2 : 16 * |Real.log C_eval| ≤ Real.log Q_min * ((D : ℝ) * δ) :=
      (div_le_iff₀ (mul_pos hD_pos hδ)).mp h1
    rw [div_le_iff₀ hlogQmin_pos]
    have := le_abs_self (Real.log C_eval)
    linarith
  have hClo_cond : C_lo ≤ c_lo * Real.log Q_min / 2 := by
    have h1 : 2 * |C_lo| / c_lo ≤ Real.log Q_min :=
      (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hlogQmin_ge
    have h2 : 2 * |C_lo| ≤ Real.log Q_min * c_lo := (div_le_iff₀ hc_lo_pos).mp h1
    have := le_abs_self C_lo
    linarith
  have hKRoth_cond : K_Roth / Real.log Q_min ≤ (1 - γ) * c_lo / (4 * ((n - 1 : ℕ) : ℝ)) := by
    have hden_pos : 0 < (1 - γ) * c_lo := mul_pos (by linarith) hc_lo_pos
    have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have h1 : 4 * ((n - 1 : ℕ) : ℝ) * |K_Roth| / ((1 - γ) * c_lo) ≤ Real.log Q_min :=
      (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)).trans hlogQmin_ge
    have h2 : 4 * ((n - 1 : ℕ) : ℝ) * |K_Roth| ≤ Real.log Q_min * ((1 - γ) * c_lo) :=
      (div_le_iff₀ hden_pos).mp h1
    rw [div_le_div_iff₀ hlogQmin_pos (by positivity)]
    have h3 : K_Roth * (4 * ((n - 1 : ℕ) : ℝ)) ≤ 4 * ((n - 1 : ℕ) : ℝ) * |K_Roth| := by
      calc K_Roth * (4 * ((n - 1 : ℕ) : ℝ))
          = (4 * ((n - 1 : ℕ) : ℝ)) * K_Roth := mul_comm _ _
        _ ≤ (4 * ((n - 1 : ℕ) : ℝ)) * |K_Roth| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)
    linarith
  -- Define the set `S_bad` of exceptional hyperplanes outside `T₁`.
  let IsWitness (H : Submodule K (Fin n → K)) (Q : ℝ) (x : Fin n → Fin n → K) : Prop :=
    Q₀ ≤ Q ∧
    (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) (n - 2) ≤ Q ^ (-δ) ∧
    LinearIndependent K x ∧
    (∀ l, x l ∈ approxModule S₀ L c Q) ∧
    (∀ l : Fin n, (fun j ↦ mixedEmbedding K (x l j)) ∈
      (approxModule S₀ L c Q).successiveMinimum (approxBody L c Q) l • approxBody L c Q) ∧
    H = Submodule.span K (x '' {l : Fin n | l.val < n - 1})
  let S_bad : Set (Submodule K (Fin n → K)) :=
    {H | H ∉ T₁ ∧ ∃ Q x, IsWitness H Q x}
  -- Show `S_bad` is finite; otherwise construct `m` lacunary witnesses and get a contradiction.
  have hS_fin : S_bad.Finite := by
    by_contra hS_inf
    -- By Northcott + upper height bound, witnesses in `S_bad` have unbounded `Q`.
    have hunbdd (R : ℝ) : ∃ H ∈ S_bad, ∃ Q x, IsWitness H Q x ∧ R ≤ Q := by
      by_contra hbdd
      push Not at hbdd
      have hsub : S_bad ⊆ {H : Submodule K (Fin n → K) |
          H.relativeSubspaceLogHeight ≤ C_hi * Real.log (max 1 R) + C₀} := by
        intro H hH
        rcases hH with ⟨hHT, Q, x, hw⟩
        have hQR : Q < R := hbdd H ⟨hHT, Q, x, hw⟩ Q x hw
        have hQ_pos : 0 < Q := zero_lt_one.trans_le (hQ₀1.trans hw.1)
        have hd_res := hdich hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
        dsimp only at hd_res
        rw [← hw.2.2.2.2.2] at hd_res
        calc H.relativeSubspaceLogHeight
            = Height.logHeight (cofactorVec fun k : Fin (n - 1) ↦ x ⟨k.val, by omega⟩) := hd_res.1
          _ ≤ C_hi * Real.log Q + C₀ := hd_res.2.1
          _ ≤ C_hi * Real.log (max 1 R) + C₀ :=
              add_le_add (mul_le_mul_of_nonneg_left
                (Real.log_le_log hQ_pos (hQR.le.trans (le_max_right _ _))) hC_hi_nn) le_rfl
      exact hS_inf ((Northcott.finite_le (C_hi * Real.log (max 1 R) + C₀)).subset hsub)
    -- Build a lacunary sequence of witnesses `(H_seq k, Q_seq k, x_seq k)`.
    let step : ℝ → Submodule K (Fin n → K) × ℝ × (Fin n → Fin n → K) := fun R ↦
      let H := (hunbdd R).choose
      let Q := (hunbdd R).choose_spec.2.choose
      let x := (hunbdd R).choose_spec.2.choose_spec.choose
      (H, Q, x)
    have hstep (R : ℝ) : (step R).1 ∈ S_bad ∧ IsWitness (step R).1 (step R).2.1 (step R).2.2 ∧
        R ≤ (step R).2.1 := by
      dsimp only [step]
      have h1 := (hunbdd R).choose_spec.1
      have h2 := (hunbdd R).choose_spec.2.choose_spec.choose_spec
      exact ⟨h1, h2.1, h2.2⟩
    let seq : ℕ → Submodule K (Fin n → K) × ℝ × (Fin n → Fin n → K) :=
      Nat.rec (step Q_min) fun _ prev ↦
        step (max Q_min (Real.exp ((2 / σ) * Real.log prev.2.1)))
    have hseq_wit (k : ℕ) : (seq k).1 ∈ S_bad ∧ IsWitness (seq k).1 (seq k).2.1 (seq k).2.2 ∧
        Q_min ≤ (seq k).2.1 := by
      cases k with
      | zero => exact hstep Q_min
      | succ k =>
        have hs := hstep (max Q_min (Real.exp ((2 / σ) * Real.log (seq k).2.1)))
        exact ⟨hs.1, hs.2.1, (le_max_left _ _).trans hs.2.2⟩
    have hseq_lac (k : ℕ) :
        (2 / σ) * Real.log (seq k).2.1 ≤ Real.log (seq (k + 1)).2.1 := by
      have hs := hstep (max Q_min (Real.exp ((2 / σ) * Real.log (seq k).2.1)))
      have hexp : Real.exp ((2 / σ) * Real.log (seq k).2.1) ≤ (seq (k + 1)).2.1 :=
        (le_max_right _ _).trans hs.2.2
      have hpos : 0 < (seq (k + 1)).2.1 :=
        hQmin_pos.trans_le (hseq_wit (k + 1)).2.2
      exact (Real.le_log_iff_exp_le hpos).mpr hexp
    have hseq_mono : Monotone fun k ↦ (seq k).2.1 := monotone_nat_of_le_succ fun k ↦ by
      have hpos_k : 0 < (seq k).2.1 := hQmin_pos.trans_le (hseq_wit k).2.2
      have hpos_s : 0 < (seq (k + 1)).2.1 := hQmin_pos.trans_le (hseq_wit (k + 1)).2.2
      have hlog_k : 0 < Real.log (seq k).2.1 :=
        hlogQmin_pos.trans_le (Real.log_le_log hQmin_pos (hseq_wit k).2.2)
      have h2σ : (1 : ℝ) ≤ 2 / σ := by rw [one_le_div hσ_pos]; linarith
      have hle_log : Real.log (seq k).2.1 ≤ Real.log (seq (k + 1)).2.1 := by
        calc Real.log (seq k).2.1
            = 1 * Real.log (seq k).2.1 := (one_mul _).symm
          _ ≤ (2 / σ) * Real.log (seq k).2.1 := mul_le_mul_of_nonneg_right h2σ hlog_k.le
          _ ≤ Real.log (seq (k + 1)).2.1 := hseq_lac k
      exact (Real.log_le_log_iff hpos_k hpos_s).mp hle_log
    -- Restrict to `Fin m` and set degrees `d h := ⌊L₀ / log Q_h⌋₊`.
    let Qv : Fin m → ℝ := fun h ↦ (seq h.val).2.1
    let xv : Fin m → Fin n → Fin n → K := fun h ↦ (seq h.val).2.2
    let Hv : Fin m → Submodule K (Fin n → K) := fun h ↦ (seq h.val).1
    let hlast : Fin m := ⟨m - 1, by omega⟩
    let L₀ : ℝ := max 1 ((2 / γ) * Real.log (Qv hlast))
    have hL₀1 : 1 ≤ L₀ := le_max_left _ _
    have hL₀_pos : 0 < L₀ := zero_lt_one.trans_le hL₀1
    let d : Fin m → ℕ := fun h ↦ ⌊L₀ / Real.log (Qv h)⌋₊
    have hQv_ge (h : Fin m) : Q_min ≤ Qv h := (hseq_wit h.val).2.2
    have hQv_pos (h : Fin m) : 0 < Qv h := hQmin_pos.trans_le (hQv_ge h)
    have hlogQv_pos (h : Fin m) : 0 < Real.log (Qv h) :=
      hlogQmin_pos.trans_le (Real.log_le_log hQmin_pos (hQv_ge h))
    have hlogQv_le_last (h : Fin m) : Real.log (Qv h) ≤ Real.log (Qv hlast) :=
      Real.log_le_log (hQv_pos h) (hseq_mono (by omega : h.val ≤ m - 1))
    have hdiv_ge (h : Fin m) : 2 / γ ≤ L₀ / Real.log (Qv h) := by
      rw [le_div_iff₀ (hlogQv_pos h)]
      calc 2 / γ * Real.log (Qv h)
          ≤ 2 / γ * Real.log (Qv hlast) :=
            mul_le_mul_of_nonneg_left (hlogQv_le_last h) (by positivity)
        _ ≤ L₀ := le_max_right _ _
    have hd_pos (h : Fin m) : 0 < d h := by
      have hge8 : (8 : ℝ) ≤ L₀ / Real.log (Qv h) := by
        have : (8 : ℝ) ≤ 2 / γ := by rw [le_div_iff₀ hγ_pos]; linarith
        exact this.trans (hdiv_ge h)
      exact Nat.floor_pos.mpr (by linarith)
    have hdQ_hi (h : Fin m) : (d h : ℝ) * Real.log (Qv h) ≤ L₀ := by
      have hfl : (d h : ℝ) ≤ L₀ / Real.log (Qv h) :=
        Nat.floor_le (div_nonneg hL₀_pos.le (hlogQv_pos h).le)
      exact (le_div_iff₀ (hlogQv_pos h)).mp hfl
    have hdQ_lo (h : Fin m) : (1 - γ) * L₀ ≤ (d h : ℝ) * Real.log (Qv h) := by
      have hfl : L₀ / Real.log (Qv h) - 1 < (d h : ℝ) := Nat.sub_one_lt_floor _
      have h1 : L₀ - Real.log (Qv h) ≤ (d h : ℝ) * Real.log (Qv h) := by
        have := mul_le_mul_of_nonneg_right hfl.le (hlogQv_pos h).le
        rw [sub_mul, div_mul_cancel₀ _ (hlogQv_pos h).ne', one_mul] at this
        exact this
      have h2 : Real.log (Qv h) ≤ (γ / 2) * L₀ := by
        have h3 := (le_div_iff₀ (hlogQv_pos h)).mp (hdiv_ge h)
        have h4 : Real.log (Qv h) * 2 ≤ γ * L₀ := by
          have := mul_le_mul_of_nonneg_left h3 hγ_pos.le
          rw [← mul_assoc, mul_div_cancel₀ _ hγ_pos.ne'] at this
          linarith
        linarith
      have hγL : 0 ≤ γ * L₀ := mul_nonneg hγ_pos.le hL₀_pos.le
      linarith
    -- Construct the auxiliary polynomial `P` for multidegree `d`.
    obtain ⟨P, hP_ne, hP_mh, hP_coeff, hP_ht, hP_van⟩ := haux hm_pos hη_pos.le hm_cond hd_pos
    let P_K : MvPolynomial (Fin m × Fin n) K := P.map (Int.castRingHom K)
    let M : Fin m → Fin n → K := fun h ↦
      cofactorVec (fun a : Fin (n - 1) ↦ xv h ⟨a.val, by omega⟩)
    -- Lower bound on `formIndex d M P_K` from the evaluation step.
    have hidx_ge : ENNReal.ofReal ((m : ℝ) * ε₀) ≤ MvPolynomial.formIndex d M P_K :=
      formIndex_ge_of_eval_step hn hm_pos S₀ hLinf hLfin hc0 hδ hCP2 hε₀_pos hε₀_le hγ_pos hγ_le
        hη_pos.le hL₀1 hQmin_gt1 hsmall hCeval_cond hd_pos hP_mh hP_coeff
        (fun v N i hN ↦ hP_van (.inl v) N i hN)
        (fun v hv N i hN ↦ hP_van (.inr ⟨v, hv⟩) N i hN)
        hQv_ge hdQ_lo hdQ_hi
        (fun h ↦ (hseq_wit h.val).2.1.2.2.1)
        (fun h ↦ (hseq_wit h.val).2.1.2.2.2.1)
        (fun h ↦ (hseq_wit h.val).2.1.2.2.2.2.1)
        (fun h ↦ (hseq_wit h.val).2.1.2.1)
    -- Upper bound on `formIndex d M P_K` from multihomogeneous Roth's lemma (`SchmidtIndex`).
    have hPK_ne : P_K ≠ 0 := fun h0 ↦
      hP_ne (map_injective _ Int.cast_injective (by simpa [P_K] using h0))
    have hPK_deg (h : Fin m) (i : Fin n) : P_K.degreeOf (h, i) ≤ d h := by
      have hPK_mh : P_K.IsMultiHomogeneous d := by
        rw [isMultiHomogeneous_iff]
        intro μ hμ h'
        exact isMultiHomogeneous_iff.mp hP_mh μ (fun h0 ↦ hμ (by simp [P_K, coeff_map, h0])) h'
      exact hPK_mh.degreeOf_le h i
    have hratio (h₁ h₂ : Fin m) (heq : (h₂ : ℕ) = h₁ + 1) : (d h₂ : ℝ) ≤ σ * (d h₁ : ℝ) := by
      have hlac : (2 / σ) * Real.log (Qv h₁) ≤ Real.log (Qv h₂) := by
        have := hseq_lac h₁.val
        simpa only [Qv, heq] using this
      have h1 : (d h₂ : ℝ) ≤ (σ / 2) * (L₀ / Real.log (Qv h₁)) := by
        calc (d h₂ : ℝ)
            ≤ L₀ / Real.log (Qv h₂) := (le_div_iff₀ (hlogQv_pos h₂)).mpr (hdQ_hi h₂)
          _ ≤ L₀ / ((2 / σ) * Real.log (Qv h₁)) :=
              div_le_div_of_nonneg_left hL₀_pos.le
                (mul_pos (div_pos two_pos hσ_pos) (hlogQv_pos h₁)) hlac
          _ = (σ / 2) * (L₀ / Real.log (Qv h₁)) := by field_simp [hσ_pos.ne', (hlogQv_pos h₁).ne']
      have h2 : L₀ / Real.log (Qv h₁) ≤ 2 * (d h₁ : ℝ) := by
        rw [div_le_iff₀ (hlogQv_pos h₁)]
        have hhalf : (1 / 2 : ℝ) * L₀ ≤ (1 - γ) * L₀ :=
          mul_le_mul_of_nonneg_right (by linarith) hL₀_pos.le
        linarith [hdQ_lo h₁]
      exact h1.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
    have hM_ne (h : Fin m) : M h ≠ 0 :=
      cofactorVec_ne_zero (by omega) (hseq_wit h.val).2.1.2.2.1
    have hd_le_ratio (h : Fin m) : (d h : ℝ) ≤ L₀ / Real.log Q_min := by
      rw [le_div_iff₀ hlogQmin_pos]
      exact (mul_le_mul_of_nonneg_left (Real.log_le_log hQmin_pos (hQv_ge h))
        (Nat.cast_nonneg _)).trans (hdQ_hi h)
    have hH_roth (h : Fin m) :
        σ⁻¹ * (P_K.logHeight +
          (finrank ℚ K : ℝ) * (2 * n * d ⟨0, hm_pos⟩ * Real.log (4 * (B + 1)) +
            4 * m * d ⟨0, hm_pos⟩)) +
          (d h : ℝ) * (finrank ℚ K : ℝ) * Real.log (2 * (B + 1)) ≤
        (d h : ℝ) * Height.logHeight (M h) / (2 * (n - 1 : ℕ)) := by
      have hw := (hseq_wit h.val).2.1
      have hd_res := hdich hw.1 hw.2.1 hw.2.2.1 hw.2.2.2.1 hw.2.2.2.2.1
      dsimp only at hd_res
      have hH_notT₁ : Submodule.span K (xv h '' {l : Fin n | l.val < n - 1}) ∉ T₁ := by
        rw [← hw.2.2.2.2.2]; exact (hseq_wit h.val).1.1
      have hht_lo : c_lo * Real.log (Qv h) - C_lo ≤ Height.logHeight (M h) :=
        hd_res.2.2.resolve_left hH_notT₁
      have hht_half : (c_lo / 2) * Real.log (Qv h) ≤ Height.logHeight (M h) := by
        have hlog_ge : Real.log Q_min ≤ Real.log (Qv h) := Real.log_le_log hQmin_pos (hQv_ge h)
        have h1 : (c_lo / 2) * Real.log Q_min ≤ (c_lo / 2) * Real.log (Qv h) :=
          mul_le_mul_of_nonneg_left hlog_ge (by positivity)
        linarith [hClo_cond, hht_lo]
      have hrhs_ge : ((1 - γ) * c_lo / (4 * ((n - 1 : ℕ) : ℝ))) * L₀ ≤
          (d h : ℝ) * Height.logHeight (M h) / (2 * (n - 1 : ℕ)) := by
        have h1 : (1 - γ) * (c_lo / 2) * L₀ ≤ (d h : ℝ) * Height.logHeight (M h) := by
          calc (1 - γ) * (c_lo / 2) * L₀
              = (c_lo / 2) * ((1 - γ) * L₀) := by ring
            _ ≤ (c_lo / 2) * ((d h : ℝ) * Real.log (Qv h)) :=
                mul_le_mul_of_nonneg_left (hdQ_lo h) (by positivity)
            _ = (d h : ℝ) * ((c_lo / 2) * Real.log (Qv h)) := by ring
            _ ≤ (d h : ℝ) * Height.logHeight (M h) :=
                mul_le_mul_of_nonneg_left hht_half (Nat.cast_nonneg _)
        have hn1_pos : (0 : ℝ) < (2 * (n - 1 : ℕ) : ℝ) := by
          have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
          positivity
        calc ((1 - γ) * c_lo / (4 * ((n - 1 : ℕ) : ℝ))) * L₀
            = ((1 - γ) * (c_lo / 2) * L₀) / (2 * (n - 1 : ℕ)) := by ring
          _ ≤ (d h : ℝ) * Height.logHeight (M h) / (2 * (n - 1 : ℕ)) :=
              div_le_div_of_nonneg_right h1 hn1_pos.le
      have hlhs_le : σ⁻¹ * (P_K.logHeight +
            (finrank ℚ K : ℝ) * (2 * n * d ⟨0, hm_pos⟩ * Real.log (4 * (B + 1)) +
              4 * m * d ⟨0, hm_pos⟩)) +
            (d h : ℝ) * (finrank ℚ K : ℝ) * Real.log (2 * (B + 1)) ≤
          K_Roth * (L₀ / Real.log Q_min) := by
        have hsum_d : ∑ k : Fin m, (d k : ℝ) ≤ (m : ℝ) * (L₀ / Real.log Q_min) := by
          calc ∑ k : Fin m, (d k : ℝ)
              ≤ ∑ _ : Fin m, (L₀ / Real.log Q_min) := sum_le_sum fun k _ ↦ hd_le_ratio k
            _ = (m : ℝ) * (L₀ / Real.log Q_min) := by rw [sum_const, card_fin, nsmul_eq_mul]
        have hlogCP : 0 ≤ Real.log C_P := Real.log_nonneg (by linarith)
        have hlog4B : 0 ≤ Real.log (4 * ((B : ℝ) + 1)) := Real.log_nonneg (by linarith)
        have hlog2B : 0 ≤ Real.log (2 * ((B : ℝ) + 1)) := Real.log_nonneg (by linarith)
        have hP_ht' : P_K.logHeight ≤
            (D : ℝ) * Real.log C_P * m * (L₀ / Real.log Q_min) := by
          refine hP_ht.trans ?_
          calc (D : ℝ) * Real.log C_P * (∑ k : Fin m, (d k : ℝ))
              ≤ (D : ℝ) * Real.log C_P * ((m : ℝ) * (L₀ / Real.log Q_min)) :=
                mul_le_mul_of_nonneg_left hsum_d (by positivity)
            _ = _ := by ring
        have hd0 := hd_le_ratio ⟨0, hm_pos⟩
        have hdh := hd_le_ratio h
        have ht1 : (D : ℝ) * (2 * n * d ⟨0, hm_pos⟩ * Real.log (4 * (B + 1)) +
              4 * m * d ⟨0, hm_pos⟩) ≤
            (D : ℝ) * (2 * n * Real.log (4 * (B + 1 : ℝ)) + 4 * m) * (L₀ / Real.log Q_min) := by
          have : 2 * (n : ℝ) * Real.log (4 * ((B : ℝ) + 1)) + 4 * (m : ℝ) ≥ 0 := by positivity
          calc (D : ℝ) * (2 * n * d ⟨0, hm_pos⟩ * Real.log (4 * (B + 1)) +
                4 * m * d ⟨0, hm_pos⟩)
              = (D : ℝ) * (2 * n * Real.log (4 * (B + 1 : ℝ)) + 4 * m) * d ⟨0, hm_pos⟩ := by ring
            _ ≤ (D : ℝ) * (2 * n * Real.log (4 * (B + 1 : ℝ)) + 4 * m) * (L₀ / Real.log Q_min) :=
                mul_le_mul_of_nonneg_left hd0 (by positivity)
        have ht2 : (d h : ℝ) * (D : ℝ) * Real.log (2 * (B + 1)) ≤
            (D : ℝ) * Real.log (2 * (B + 1 : ℝ)) * (L₀ / Real.log Q_min) := by
          calc (d h : ℝ) * (D : ℝ) * Real.log (2 * (B + 1))
              = (D : ℝ) * Real.log (2 * (B + 1 : ℝ)) * d h := by ring
            _ ≤ (D : ℝ) * Real.log (2 * (B + 1 : ℝ)) * (L₀ / Real.log Q_min) :=
                mul_le_mul_of_nonneg_left hdh (by positivity)
        have hsum1 : σ⁻¹ * (P_K.logHeight +
              (D : ℝ) * (2 * n * d ⟨0, hm_pos⟩ * Real.log (4 * (B + 1)) +
                4 * m * d ⟨0, hm_pos⟩)) ≤
            σ⁻¹ * ((D : ℝ) * Real.log C_P * m +
              (D : ℝ) * (2 * n * Real.log (4 * (B + 1 : ℝ)) + 4 * m)) * (L₀ / Real.log Q_min) := by
          calc σ⁻¹ * (P_K.logHeight +
                (D : ℝ) * (2 * n * d ⟨0, hm_pos⟩ * Real.log (4 * (B + 1)) +
                  4 * m * d ⟨0, hm_pos⟩))
              ≤ σ⁻¹ * ((D : ℝ) * Real.log C_P * m * (L₀ / Real.log Q_min) +
                  (D : ℝ) * (2 * n * Real.log (4 * (B + 1 : ℝ)) + 4 * m) *
                    (L₀ / Real.log Q_min)) :=
                mul_le_mul_of_nonneg_left (add_le_add hP_ht' ht1) (inv_nonneg.mpr hσ_pos.le)
            _ = _ := by ring
        calc _ ≤ σ⁻¹ * ((D : ℝ) * Real.log C_P * m +
                  (D : ℝ) * (2 * n * Real.log (4 * (B + 1 : ℝ)) + 4 * m)) * (L₀ / Real.log Q_min) +
                (D : ℝ) * Real.log (2 * (B + 1 : ℝ)) * (L₀ / Real.log Q_min) :=
              add_le_add hsum1 ht2
          _ = K_Roth * (L₀ / Real.log Q_min) := by dsimp only [K_Roth]; ring
      calc _ ≤ K_Roth * (L₀ / Real.log Q_min) := hlhs_le
        _ = (K_Roth / Real.log Q_min) * L₀ := by ring
        _ ≤ ((1 - γ) * c_lo / (4 * ((n - 1 : ℕ) : ℝ))) * L₀ :=
            mul_le_mul_of_nonneg_right hKRoth_cond hL₀_pos.le
        _ ≤ (d h : ℝ) * Height.logHeight (M h) / (2 * (n - 1 : ℕ)) := hrhs_ge
    have hidx_le := @formIndex_le_of_logHeight_le K _ _ m n ⟨hm_pos.ne'⟩ hn P_K hPK_ne
      d hd_pos hPK_deg σ hσ_pos hσ_le hratio B hB1 M hM_ne (by
        intro h
        exact hH_roth h)
    have hroth_lt : 2 * (m : ℝ) * σ ^ ((1 : ℝ) / (2 : ℝ) ^ (m - 1)) +
        (m : ℝ) * ((n - 1 : ℕ) : ℝ) / (B + 1 : ℝ) < (m : ℝ) * ε₀ := by
      have hB' : (m : ℝ) * ((n - 1 : ℕ) : ℝ) / (B + 1 : ℝ) ≤ (m : ℝ) * ε₀ / 4 := by
        rw [mul_div_assoc]
        calc (m : ℝ) * (((n - 1 : ℕ) : ℝ) / (B + 1 : ℝ))
            ≤ (m : ℝ) * (ε₀ / 4) := mul_le_mul_of_nonneg_left hB_bound (Nat.cast_nonneg _)
          _ = (m : ℝ) * ε₀ / 4 := by ring
      have hmε_pos : 0 < (m : ℝ) * ε₀ := mul_pos (Nat.cast_pos.mpr hm_pos) hε₀_pos
      linarith [hσ_roth, hB']
    have hcontra : ENNReal.ofReal ((m : ℝ) * ε₀) ≤
        ENNReal.ofReal (2 * (m : ℝ) * σ ^ ((1 : ℝ) / (2 : ℝ) ^ (m - 1)) +
          (m : ℝ) * ((n - 1 : ℕ) : ℝ) / (B + 1 : ℝ)) :=
      hidx_ge.trans hidx_le
    have hlt_enn := (ENNReal.ofReal_lt_ofReal_iff (mul_pos (Nat.cast_pos.mpr hm_pos) hε₀_pos)).mpr
      hroth_lt
    exact (not_le_of_gt hlt_enn) hcontra
  -- Package `T := T₁ ∪ S_bad.toFinset`.
  refine ⟨Q₀, T₁ ∪ hS_fin.toFinset, hQ₀1, ?_, ?_⟩
  · intro W hW
    rcases mem_union.mp hW with hW₁ | hW₂
    · exact hT₁_prop W hW₁
    · obtain ⟨_, Q, x, hw⟩ := hS_fin.mem_toFinset.mp hW₂
      intro htop
      let Y : Fin (n - 1) → Fin n → K := fun k ↦ x ⟨k.val, by omega⟩
      have hdual := euclideanDual_span_init_eq hn hw.2.2.1
      rw [← hw.2.2.2.2.2, htop, Submodule.euclideanDual_top_eq_bot] at hdual
      have hmem : cofactorVec Y ∈ (⊥ : Submodule K (Fin n → K)) := by
        rw [hdual]; exact Submodule.mem_span_singleton_self _
      exact cofactorVec_ne_zero (by omega) hw.2.2.1 ((Submodule.mem_bot K).mp hmem)
  · intro Q hQ hμ x hx_li hx_mod hx_body
    let H := Submodule.span K (x '' {l : Fin n | l.val < n - 1})
    by_cases hH : H ∈ T₁
    · exact mem_union_left _ hH
    · exact mem_union_right _ (hS_fin.mem_toFinset.mpr
        ⟨hH, Q, x, hQ, hμ, hx_li, hx_mod, hx_body, rfl⟩)

end TheoremP1

end NumberField.SchmidtHyperplane

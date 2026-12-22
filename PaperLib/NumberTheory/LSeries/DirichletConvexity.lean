module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.LFunctions.DirichletBounds
import PaperLib.NumberTheory.LFunctions.QuadraticConvexity
import PaperLib.NumberTheory.LSeries.WeylSubconvexity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.NumberTheory.LSeries.Nonvanishing
import TauCeti.Analysis.Complex.PhragmenLindelof.VerticalStrip

/-!
# Critical-Line Euler Factors and Convexity Bounds for Dirichlet $L$-Functions

This module establishes, under standard Lean axioms:
1. The critical-line Euler factor `PaperLib.DirichletCharacter.eulerFactorHalf` and its positivity,
   submultiplicativity, and level-change comparison (`one_le_eulerFactorHalf`,
   `eulerFactorHalf_pos`, `eulerFactorHalf_mul_le`, `norm_LFunction_changeLevel_half_le`).
2. Full Phragmén–Lindelöf critical-line convexity bounds for all primitive nonprincipal Dirichlet
   characters (both even and odd) and for all Dirichlet characters of modulus `l`
   (`exists_norm_LFunction_half_add_mul_I_le`, `exists_norm_LFunction_half_add_mul_I_all_le`).

## References

* Carl Pomerance, *A note on Carmichael numbers in residue classes*, arXiv:2101.09906 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Complex Real Filter Topology Set DirichletCharacter

namespace PaperLib.DirichletCharacter

/-! ### Section 1: Critical-line Euler factor -/

private lemma one_le_prod_real {ι : Type*} (s : Finset ι) {f : ι → ℝ} (h : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact one_le_mul_of_one_le_of_one_le (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

private lemma prod_le_prod_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Critical-line Euler factor `∏_{p ∣ l} (1 + p^{-1/2})` controlling the norm ratio when
lifting a Dirichlet $L$-function to modulus `l` on `Re s = 1 / 2`. -/
noncomputable def eulerFactorHalf (l : ℕ) : ℝ :=
  ∏ p ∈ l.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))

/-- Definitional expansion of `PaperLib.DirichletCharacter.eulerFactorHalf`. -/
theorem eulerFactorHalf_def (l : ℕ) :
    eulerFactorHalf l = ∏ p ∈ l.primeFactors, (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) := by
  rw [eulerFactorHalf]

/-- Every critical-line Euler factor satisfies `1 ≤ eulerFactorHalf l`. -/
theorem one_le_eulerFactorHalf (l : ℕ) : 1 ≤ eulerFactorHalf l := by
  rw [eulerFactorHalf_def]
  exact one_le_prod_real _ fun p _ ↦ le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg p) _)

/-- Every critical-line Euler factor is strictly positive. -/
theorem eulerFactorHalf_pos (l : ℕ) : 0 < eulerFactorHalf l :=
  lt_of_lt_of_le zero_lt_one (one_le_eulerFactorHalf l)

/-- Submultiplicativity of `eulerFactorHalf` on nonzero natural numbers. -/
theorem eulerFactorHalf_mul_le {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    eulerFactorHalf (a * b) ≤ eulerFactorHalf a * eulerFactorHalf b := by
  classical
  simp only [eulerFactorHalf_def, Nat.primeFactors_mul ha hb]
  have hmul := Finset.prod_union_inter (s₁ := a.primeFactors) (s₂ := b.primeFactors)
    (f := fun p : ℕ ↦ 1 + (p : ℝ) ^ (-(1 / 2 : ℝ)))
  have hinter : 1 ≤ ∏ p ∈ a.primeFactors ∩ b.primeFactors,
      (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
    one_le_prod_real _ fun p _ ↦ le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg p) _)
  have hunion : 0 ≤ ∏ p ∈ a.primeFactors ∪ b.primeFactors,
      (1 + (p : ℝ) ^ (-(1 / 2 : ℝ))) :=
    Finset.prod_nonneg fun p _ ↦ by positivity
  rw [← hmul]
  exact le_mul_of_one_le_right hunion hinter

/-- Lifting a Dirichlet character from level `M` to a multiple `N` multiplies `‖χ.LFunction‖` on
the critical line `Re s = 1 / 2` by at most `eulerFactorHalf N`. -/
theorem norm_LFunction_changeLevel_half_le {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N)
    (χ : DirichletCharacter ℂ M) (t : ℝ) :
    ‖(changeLevel hMN χ).LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
      eulerFactorHalf N * ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := by
  set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
  have hs1 : s ≠ 1 := fun h ↦ by
    have := congrArg Complex.re h
    simp [s] at this
  rw [LFunction_changeLevel hMN χ (Or.inr hs1), norm_mul, mul_comm, norm_prod, eulerFactorHalf_def]
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  refine prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
  have hre : (-s).re = -(1 / 2 : ℝ) := by simp [s]
  calc ‖1 - χ p * (p : ℂ) ^ (-s)‖
      ≤ ‖(1 : ℂ)‖ + ‖χ p * (p : ℂ) ^ (-s)‖ := norm_sub_le _ _
    _ = 1 + ‖χ p‖ * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [norm_one, norm_mul, ← Complex.ofReal_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hp_pos, hre]
    _ ≤ 1 + 1 * (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
        gcongr; exact χ.norm_le_one _
    _ = 1 + (p : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [one_mul]

/-! ### Section 2: Full critical-line convexity bounds -/

private lemma norm_LFunction_le_one_add_inv {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) {s : ℂ} (hs : 1 < s.re) :
    ‖χ.LFunction s‖ ≤ 1 + 1 / (s.re - 1) := by
  have hsum : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s n) :=
    χ.LSeriesSummable_of_one_lt_re hs
  have hsum1 : Summable (fun n : ℕ ↦ LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsum
  have hzeta_sum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ (-s.re)) :=
    (Real.summable_nat_rpow_inv.mpr hs).comp_injective Nat.succ_injective |>.congr fun n ↦ by
      rw [Function.comp_apply, Nat.cast_succ, Real.rpow_neg (by positivity)]
  have hterm_le : ∀ n : ℕ, ‖LSeries.term (fun k : ℕ ↦ χ k) s (n + 1)‖ ≤
      ((n : ℝ) + 1) ^ (-s.re) := fun n ↦ by
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero n), norm_div,
      Complex.norm_natCast_cpow_of_pos (Nat.succ_pos n), Real.rpow_neg (by positivity), ← one_div]
    push_cast
    exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
  have hzeta_real : ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) ≤ 1 + 1 / (s.re - 1) := by
    have hz_eq : riemannZeta (s.re : ℂ) = ((∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) : ℝ) : ℂ) := by
      rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs), Complex.ofReal_tsum]
      refine tsum_congr fun n ↦ ?_
      have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      rw [show ((n : ℂ) + 1) = (((n : ℝ) + 1 : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_cpow hn.le, one_div, ← Complex.ofReal_inv, ← Real.rpow_neg hn.le,
        Complex.ofReal_cpow hn.le]
    have hnorm : ‖riemannZeta (s.re : ℂ)‖ = ∑' n : ℕ, ((n : ℝ) + 1) ^ (-s.re) := by
      rw [hz_eq, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (tsum_nonneg fun n ↦ Real.rpow_nonneg (by positivity) _)]
    rw [← hnorm]
    exact RiemannZeta.norm_riemannZeta_le_one_add_inv (by simpa using hs)
  rw [χ.LFunction_eq_LSeries hs, LSeries, hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add]
  exact (norm_tsum_le_tsum_norm hsum1.norm).trans
    ((hsum1.norm.tsum_le_tsum hterm_le hzeta_sum).trans hzeta_real)

private lemma exists_norm_chi_sin_factor_le {B : ℝ} (hB : (1 / 2 : ℝ) ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℂ, (1 / 2 : ℝ) ≤ s.re → s.re ≤ B →
      ‖Complex.Gammaℂ s * Complex.sin (π * s / 2)‖ ≤ C * (1 + |s.im|) ^ (s.re - 1 / 2) := by
  obtain ⟨_, c₂, _, hc₂, hst⟩ := RiemannZeta.exists_stirling_bounds_on_strip (B := B) (by linarith)
  refine ⟨2 * c₂, by positivity, fun s hs_lo hs_hi ↦ ?_⟩
  have hGamma := (hst s (by linarith) hs_hi).2
  have h2pi : ‖(2 * (π : ℂ)) ^ (-s)‖ ≤ 1 := by
    have h2pi_pos : (0 : ℝ) < 2 * π := by positivity
    rw [show (2 * (π : ℂ)) = ((2 * π : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_cpow_eq_rpow_re_of_pos h2pi_pos, neg_re]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Real.two_le_pi]) (by linarith)
  have hsin : ‖Complex.sin (π * s / 2)‖ ≤ Real.exp (π * |s.im| / 2) := by
    rw [Complex.sin]
    have him1 : (-(π * s / 2) * I).re = π * s.im / 2 := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    have him2 : (π * s / 2 * I).re = -(π * s.im / 2) := by
      simp [Complex.mul_re, Complex.div_ofNat_re]
    calc ‖(Complex.exp (-(π * s / 2) * I) - Complex.exp (π * s / 2 * I)) * I / 2‖
        = ‖Complex.exp (-(π * s / 2) * I) - Complex.exp (π * s / 2 * I)‖ / 2 := by
            rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat]
      _ ≤ (‖Complex.exp (-(π * s / 2) * I)‖ + ‖Complex.exp (π * s / 2 * I)‖) / 2 := by
            gcongr; exact norm_sub_le _ _
      _ = (Real.exp (π * s.im / 2) + Real.exp (-(π * s.im / 2))) / 2 := by
            rw [Complex.norm_exp, Complex.norm_exp, him1, him2]
      _ ≤ (Real.exp (π * |s.im| / 2) + Real.exp (π * |s.im| / 2)) / 2 := by
            gcongr
            · nlinarith [le_abs_self s.im, Real.pi_pos]
            · nlinarith [neg_le_abs s.im, Real.pi_pos]
      _ = Real.exp (π * |s.im| / 2) := by ring
  rw [Complex.Gammaℂ_def, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat]
  calc 2 * ‖(2 * (π : ℂ)) ^ (-s)‖ * ‖Complex.Gamma s‖ * ‖Complex.sin (π * s / 2)‖
      ≤ 2 * 1 * (c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) * Real.exp (-π * |s.im| / 2)) *
          Real.exp (π * |s.im| / 2) := by gcongr
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) *
          (Real.exp (-π * |s.im| / 2) * Real.exp (π * |s.im| / 2)) := by ring
    _ = 2 * c₂ * (1 + |s.im|) ^ (s.re - 1 / 2) := by
          rw [← Real.exp_add, show -π * |s.im| / 2 + π * |s.im| / 2 = 0 by ring, Real.exp_zero,
            mul_one]

private lemma one_add_abs_rpow_mul_exp_neg_sq_le {α : ℝ} (hα2 : α ≤ 2) (u : ℝ) :
    (1 + |u|) ^ α * Real.exp (-u ^ 2) ≤ 4 := by
  have h1 : (1 + |u|) ^ α ≤ (1 + |u|) ^ (2 : ℕ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg u]) hα2
  have h2 : (1 + |u|) ^ 2 ≤ 4 * (1 + u ^ 2) := by
    have : |u| ^ 2 = u ^ 2 := sq_abs u; nlinarith [sq_nonneg (|u| - 1)]
  have h3 : (1 + |u|) ^ 2 * Real.exp (-u ^ 2) ≤ 4 := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith [Real.add_one_le_exp (u ^ 2)]
  exact (mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3

private lemma phragmen_lindelof_strip_poly {σ₁ σ₂ M₁ M₂ α : ℝ}
    (hσ : σ₁ < σ₂) (hα : 0 ≤ α) (hα2 : α ≤ 2) (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) :
    ∃ C > 0, ∀ {L : ℂ → ℂ} {Q : ℝ}, 1 ≤ Q →
      DifferentiableOn ℂ L (Complex.re ⁻¹' Set.Icc σ₁ σ₂) →
      (∃ C₀ B₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ B₀ ∧
        ∀ w : ℂ, σ₁ < w.re → w.re < σ₂ → ‖L w‖ ≤ C₀ * (1 + |w.im|) ^ B₀) →
      (∀ t : ℝ, ‖L ((σ₁ : ℂ) + (t : ℂ) * I)‖ ≤ M₁ * (Q * (1 + |t|)) ^ α) →
      (∀ t : ℝ, ‖L ((σ₂ : ℂ) + (t : ℂ) * I)‖ ≤ M₂) →
      ∀ s : ℂ, s.re ∈ Set.Icc σ₁ σ₂ →
        ‖L s‖ ≤ C * (Q * (1 + |s.im|)) ^ (α * (σ₂ - s.re) / (σ₂ - σ₁)) := by
  let B : ℝ := max (σ₁ ^ 2) (σ₂ ^ 2)
  let Kα : ℝ := 4
  let C : ℝ := max (M₁ * Real.exp B * Kα) (M₂ * Real.exp B) + 1
  have hC : 0 < C := by
    have : 0 ≤ max (M₁ * Real.exp B * Kα) (M₂ * Real.exp B) := le_max_of_le_right (by positivity)
    dsimp [C]; linarith
  refine ⟨C, hC, fun {L Q} hQ1 hL hpoly h₁ h₂ s hs ↦ ?_⟩
  let t₀ : ℝ := s.im
  let R₁ : ℝ := 1 + |t₀|
  have hR₁1 : 1 ≤ R₁ := le_add_of_nonneg_right (abs_nonneg t₀)
  have hR₁0 : 0 < R₁ := by linarith
  have hQ0 : 0 < Q := by linarith
  let R : ℝ := Q * R₁
  have hR1 : 1 ≤ R := one_le_mul_of_one_le_of_one_le hQ1 hR₁1
  have hR0 : 0 < R := mul_pos hQ0 hR₁0
  let q_exp : ℂ → ℂ := fun w ↦ -(α : ℂ) * ((σ₂ : ℂ) - w) / ((σ₂ : ℂ) - (σ₁ : ℂ))
  let F : ℂ → ℂ := fun w ↦ L w * Complex.exp ((w - (t₀ : ℂ) * I) ^ 2) * (R : ℂ) ^ (q_exp w)
  have hF_diff : DifferentiableOn ℂ F (Complex.re ⁻¹' Set.Icc σ₁ σ₂) :=
    (hL.mul (((differentiable_id.sub_const _).pow 2).cexp).differentiableOn).mul
      (Differentiable.const_cpow (((differentiable_const (-(α : ℂ))).mul
        ((differentiable_const (σ₂ : ℂ)).sub differentiable_id)).div_const _)
        (Or.inl (ofReal_ne_zero.mpr hR0.ne'))).differentiableOn
  have hF_dc : DiffContOnCl ℂ F (Complex.re ⁻¹' Set.Ioo σ₁ σ₂) :=
    ⟨hF_diff.mono (Set.preimage_mono Set.Ioo_subset_Icc_self), hF_diff.continuousOn.mono
      (closure_minimal (Set.preimage_mono Set.Ioo_subset_Icc_self)
        (isClosed_Icc.preimage Complex.continuous_re))⟩
  have hnorm_Rpow : ∀ w : ℂ, ‖(R : ℂ) ^ (q_exp w)‖ = R ^ (-α * (σ₂ - w.re) / (σ₂ - σ₁)) :=
    fun w ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hR0]
      have hsub : ((σ₂ : ℂ) - (σ₁ : ℂ)) = ((σ₂ - σ₁ : ℝ) : ℂ) := by push_cast; rfl
      dsimp [q_exp]; rw [hsub, Complex.div_ofReal_re]
      simp only [neg_mul, neg_re, mul_re, ofReal_re, sub_re, ofReal_im, sub_im, zero_mul, sub_zero]
  have hnorm_exp : ∀ w : ℂ,
      ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ = Real.exp (w.re ^ 2 - (w.im - t₀) ^ 2) := fun w ↦ by
    rw [Complex.norm_exp]; congr 1
    simp only [sq, mul_re, sub_re, sub_im, ofReal_re, mul_im, ofReal_im, I_re, I_im]; ring
  have hF_ord : ∃ A B₀ : ℝ, F =O[Bornology.cobounded ℂ ⊓ 𝓟 (Complex.re ⁻¹' Set.Ioo σ₁ σ₂)]
      (fun w ↦ Real.exp (B₀ * ‖w‖ ^ A)) := by
    obtain ⟨C₀, B₀, hC₀, hB₀, hL_bd⟩ := hpoly
    refine ⟨1, B₀, Asymptotics.IsBigO.of_bound (Real.exp B * C₀ * 2 ^ B₀) ?_⟩
    rw [Filter.eventually_inf_principal]
    filter_upwards [tendsto_norm_cobounded_atTop.eventually_ge_atTop (1 : ℝ)]
      with w hw_norm hw_mem
    have hre_sq : w.re ^ 2 ≤ B := by
      rcases le_total w.re 0 with _ | _
      · exact (by nlinarith [hw_mem.1] : w.re ^ 2 ≤ σ₁ ^ 2).trans (le_max_left _ _)
      · exact (by nlinarith [hw_mem.2] : w.re ^ 2 ≤ σ₂ ^ 2).trans (le_max_right _ _)
    have hexp_bd : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤ Real.exp B := by
      rw [hnorm_exp]; exact Real.exp_le_exp.mpr (by linarith [sq_nonneg (w.im - t₀)])
    have hR_bd : ‖(R : ℂ) ^ (q_exp w)‖ ≤ 1 := by
      rw [hnorm_Rpow]; refine Real.rpow_le_one_of_one_le_of_nonpos hR1 ?_
      have : 0 ≤ α * (σ₂ - w.re) / (σ₂ - σ₁) :=
        div_nonneg (mul_nonneg hα (by linarith [hw_mem.2])) (sub_pos.mpr hσ).le
      linarith [show -α * (σ₂ - w.re) / (σ₂ - σ₁) = -(α * (σ₂ - w.re) / (σ₂ - σ₁)) by ring]
    have hpow_le_exp : (1 + |w.im|) ^ B₀ ≤ 2 ^ B₀ * Real.exp (B₀ * ‖w‖ ^ (1 : ℝ)) := by
      have h2 : ‖w‖ ^ B₀ ≤ Real.exp (B₀ * ‖w‖) := by
        rw [Real.rpow_def_of_pos (by linarith : 0 < ‖w‖)]
        refine Real.exp_le_exp.mpr ?_
        have := (Real.log_le_sub_one_of_pos (by linarith : 0 < ‖w‖)).trans
          (by linarith : ‖w‖ - 1 ≤ ‖w‖)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_left this hB₀
      calc (1 + |w.im|) ^ B₀ ≤ (2 * ‖w‖) ^ B₀ :=
            Real.rpow_le_rpow (by positivity) (by linarith [Complex.abs_im_le_norm w]) hB₀
        _ = 2 ^ B₀ * ‖w‖ ^ B₀ := Real.mul_rpow zero_le_two (by linarith)
        _ ≤ 2 ^ B₀ * Real.exp (B₀ * ‖w‖ ^ (1 : ℝ)) := by rw [Real.rpow_one]; gcongr
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; dsimp only [F]; rw [norm_mul, norm_mul]
    calc ‖L w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ * ‖(R : ℂ) ^ (q_exp w)‖
        ≤ (C₀ * (1 + |w.im|) ^ B₀) * Real.exp B * 1 :=
          mul_le_mul (mul_le_mul (hL_bd w hw_mem.1 hw_mem.2) hexp_bd (norm_nonneg _)
            (by positivity)) hR_bd (norm_nonneg _) (by positivity)
      _ ≤ (C₀ * (2 ^ B₀ * Real.exp (B₀ * ‖w‖ ^ (1 : ℝ)))) * Real.exp B * 1 := by gcongr
      _ = Real.exp B * C₀ * 2 ^ B₀ * Real.exp (B₀ * ‖w‖ ^ (1 : ℝ)) := by ring
  have hleft : ∀ w : ℂ, w.re = σ₁ → ‖F w‖ ≤ C := fun w hw ↦ by
    have hLw : ‖L w‖ ≤ M₁ * (Q * (1 + |w.im|)) ^ α := by
      simpa [show (σ₁ : ℂ) + (w.im : ℂ) * I = w by apply Complex.ext <;> simp [hw]] using h₁ w.im
    have hexp_w : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤
        Real.exp B * Real.exp (-(w.im - t₀) ^ 2) := by
      rw [hnorm_exp, hw, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [le_max_left (σ₁ ^ 2) (σ₂ ^ 2)])
    have hR_w : ‖(R : ℂ) ^ (q_exp w)‖ = Q ^ (-α) * R₁ ^ (-α) := by
      rw [hnorm_Rpow, hw, show -α * (σ₂ - σ₁) / (σ₂ - σ₁) = -α by
        have := (sub_pos.mpr hσ).ne'; field_simp]
      exact Real.mul_rpow hQ0.le hR₁0.le
    have hpow_ratio : (1 + |w.im|) ^ α * R₁ ^ (-α) ≤ (1 + |w.im - t₀|) ^ α := by
      rw [Real.rpow_neg hR₁0.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos hR₁0 α),
        ← Real.mul_rpow (by positivity) (by positivity), mul_comm (1 + |w.im - t₀|)]
      have h1 : |w.im| ≤ |t₀| + |w.im - t₀| := by
        simpa [sub_add_cancel] using abs_add_le t₀ (w.im - t₀)
      have htri : 1 + |w.im| ≤ R₁ * (1 + |w.im - t₀|) := by
        dsimp [R₁]; nlinarith [abs_nonneg t₀, abs_nonneg (w.im - t₀)]
      exact Real.rpow_le_rpow (by positivity) htri hα
    have hQ_mul : Q ^ α * Q ^ (-α) = 1 := by
      rw [← Real.rpow_add hQ0, add_neg_cancel, Real.rpow_zero]
    dsimp [F]; rw [norm_mul, norm_mul, hR_w]
    calc ‖L w‖ * ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ * (Q ^ (-α) * R₁ ^ (-α))
        ≤ (M₁ * (Q * (1 + |w.im|)) ^ α) * (Real.exp B * Real.exp (-(w.im - t₀) ^ 2)) *
            (Q ^ (-α) * R₁ ^ (-α)) := by gcongr
      _ = M₁ * Real.exp B * (Q ^ α * Q ^ (-α)) *
            (((1 + |w.im|) ^ α * R₁ ^ (-α)) * Real.exp (-(w.im - t₀) ^ 2)) := by
            rw [Real.mul_rpow hQ0.le (by positivity)]; ring
      _ ≤ M₁ * Real.exp B * ((1 + |w.im - t₀|) ^ α * Real.exp (-(w.im - t₀) ^ 2)) := by
            rw [hQ_mul, mul_one]; gcongr
      _ ≤ M₁ * Real.exp B * Kα := by
            gcongr; exact one_add_abs_rpow_mul_exp_neg_sq_le hα2 (w.im - t₀)
      _ ≤ C := by dsimp [C]; linarith [le_max_left (M₁ * Real.exp B * Kα) (M₂ * Real.exp B)]
  have hright : ∀ w : ℂ, w.re = σ₂ → ‖F w‖ ≤ C := fun w hw ↦ by
    have hLw : ‖L w‖ ≤ M₂ := by
      simpa [show (σ₂ : ℂ) + (w.im : ℂ) * I = w by apply Complex.ext <;> simp [hw]] using h₂ w.im
    have hexp_w : ‖Complex.exp ((w - (t₀ : ℂ) * I) ^ 2)‖ ≤ Real.exp B := by
      rw [hnorm_exp, hw]
      exact Real.exp_le_exp.mpr
        (by linarith [le_max_right (σ₁ ^ 2) (σ₂ ^ 2), sq_nonneg (w.im - t₀)])
    have hR_w : ‖(R : ℂ) ^ (q_exp w)‖ = 1 := by
      rw [hnorm_Rpow, hw, sub_self, mul_zero, zero_div, Real.rpow_zero]
    dsimp [F]; rw [norm_mul, norm_mul, hR_w, mul_one]
    exact (mul_le_mul hLw hexp_w (norm_nonneg _) hM₂).trans
      (by dsimp [C]; linarith [le_max_right (M₁ * Real.exp B * Kα) (M₂ * Real.exp B)])
  have hstrip := TauCeti.PhragmenLindelof.vertical_strip_of_isBigO_exp_rpow
    hσ hF_dc hF_ord hleft hright hs
  have hexp_s : 1 ≤ ‖Complex.exp ((s - (t₀ : ℂ) * I) ^ 2)‖ := by
    rw [hnorm_exp]; dsimp [t₀]
    rw [sub_self, zero_pow two_ne_zero, sub_zero, Real.one_le_exp_iff]; exact sq_nonneg s.re
  have hR_s : ‖(R : ℂ) ^ (q_exp s)‖ = R ^ (-(α * (σ₂ - s.re) / (σ₂ - σ₁))) := by
    rw [hnorm_Rpow]; congr 1; ring
  dsimp [F] at hstrip; rw [norm_mul, norm_mul, hR_s] at hstrip
  have hL_mul : ‖L s‖ * R ^ (-(α * (σ₂ - s.re) / (σ₂ - σ₁))) ≤ C :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (norm_nonneg _) hexp_s)
      (Real.rpow_nonneg hR0.le _)).trans hstrip
  rwa [Real.rpow_neg hR0.le, ← div_eq_mul_inv,
    div_le_iff₀ (Real.rpow_pos_of_pos hR0 _)] at hL_mul

private lemma exists_norm_LFunction_half_add_mul_I_le_of_odd {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → χ.Odd → ∀ t : ℝ,
        ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (q : ℝ) ^ (1 / 4 + η / 2) * (1 + |t|) ^ (1 / 4 + η / 2) := by
  obtain ⟨Cχ, hCχ, hχ_fac⟩ := exists_norm_chi_sin_factor_le (B := 2) (by norm_num)
  obtain ⟨Cs, As, Bs, hCs, _, hBs, hstrip⟩ := exists_norm_LFunction_le_on_strip (-1) 2
  let M₂ : ℝ := 1 + 1 / η
  let M₁ : ℝ := Cχ * M₂
  obtain ⟨C, hC, hPL⟩ := phragmen_lindelof_strip_poly
    (σ₁ := -η) (σ₂ := 1 + η) (M₁ := M₁) (M₂ := M₂) (α := 1 / 2 + η)
    (by linarith) (by linarith) (by linarith) (by positivity) (by positivity)
  refine ⟨C, hC, fun {q} _ χ hχ hne ho t ↦ ?_⟩
  have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos q)
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  have hpoly : ∃ C₀ B₀ : ℝ, 0 ≤ C₀ ∧ 0 ≤ B₀ ∧
      ∀ w : ℂ, -η < w.re → w.re < 1 + η → ‖χ.LFunction w‖ ≤ C₀ * (1 + |w.im|) ^ B₀ :=
    ⟨Cs * (q : ℝ) ^ As * 4 ^ Bs, Bs, by positivity, by linarith, fun w hw1 hw2 ↦ by
      calc ‖χ.LFunction w‖ ≤ Cs * (q : ℝ) ^ As * (|w.im| + 4) ^ Bs :=
            hstrip χ hχ hne w (by linarith) (by linarith)
        _ ≤ Cs * (q : ℝ) ^ As * (4 * (1 + |w.im|)) ^ Bs := by
            have : |w.im| + 4 ≤ 4 * (1 + |w.im|) := by linarith [abs_nonneg w.im]
            gcongr
        _ = (Cs * (q : ℝ) ^ As * 4 ^ Bs) * (1 + |w.im|) ^ Bs := by
            rw [Real.mul_rpow (by norm_num) (by positivity)]; ring⟩
  have h₁ : ∀ y : ℝ, ‖χ.LFunction ((-η : ℂ) + (y : ℂ) * I)‖ ≤
      M₁ * ((q : ℝ) * (1 + |y|)) ^ (1 / 2 + η) := fun y ↦ by
    set w : ℂ := (-η : ℂ) + (y : ℂ) * I
    set s : ℂ := 1 - w
    have hs_re : s.re = 1 + η := by simp [s, w]
    have hs_im : |s.im| = |y| := by simp [s, w]
    have hfe := LFunction_one_sub_eq_of_odd hχ hne ho (by linarith : 0 < s.re)
    rw [show 1 - s = w by simp [s]] at hfe
    rw [hfe, norm_mul, norm_mul, norm_mul, norm_mul, DirichletCharacter.norm_rootNumber hχ, one_mul]
    have hq_norm : ‖(q : ℂ) ^ (s - 1 / 2)‖ = (q : ℝ) ^ (1 / 2 + η) := by
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hq0, sub_re, hs_re,
        show (1 / 2 : ℂ).re = 1 / 2 by norm_num]; congr 1; ring
    have hfac_norm : ‖Complex.Gammaℂ s * Complex.sin (π * s / 2)‖ ≤
        Cχ * (1 + |y|) ^ (1 / 2 + η) := by
      have hbd := hχ_fac s (by linarith) (by linarith)
      rw [hs_re, hs_im] at hbd; simpa only [show 1 + η - 1 / 2 = 1 / 2 + η by ring] using hbd
    have hL_norm : ‖χ⁻¹.LFunction s‖ ≤ M₂ :=
      (norm_LFunction_le_one_add_inv χ⁻¹ (by linarith)).trans (by rw [hs_re, add_sub_cancel_left])
    calc ‖(q : ℂ) ^ (s - 1 / 2)‖ * ‖Complex.Gammaℂ s‖ * ‖Complex.sin (π * s / 2)‖ *
            ‖χ⁻¹.LFunction s‖
        = (q : ℝ) ^ (1 / 2 + η) * ‖Complex.Gammaℂ s * Complex.sin (π * s / 2)‖ *
            ‖χ⁻¹.LFunction s‖ := by rw [hq_norm, norm_mul]; ring
      _ ≤ (q : ℝ) ^ (1 / 2 + η) * (Cχ * (1 + |y|) ^ (1 / 2 + η)) * M₂ := by gcongr
      _ = M₁ * ((q : ℝ) * (1 + |y|)) ^ (1 / 2 + η) := by
            rw [Real.mul_rpow hq0.le (by positivity)]; dsimp [M₁]; ring
  have h₂ : ∀ y : ℝ, ‖χ.LFunction (((1 + η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ M₂ := fun y ↦ by
    have hre : (((1 + η : ℝ) : ℂ) + (y : ℂ) * I).re = 1 + η := by simp
    exact (norm_LFunction_le_one_add_inv χ (by linarith)).trans (by rw [hre, add_sub_cancel_left])
  have hmid := hPL hq1 (DirichletCharacter.differentiable_LFunction hne).differentiableOn hpoly
    (fun y ↦ by simpa using h₁ y) (fun y ↦ by simpa using h₂ y)
    ((1 / 2 : ℂ) + (t : ℂ) * I) ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hexp_eq : (1 / 2 + η) * (1 + η - 1 / 2) / (1 + η - -η) = 1 / 4 + η / 2 := by
    have hnum : (1 / 2 + η) * (1 + η - 1 / 2) = (1 / 4 + η / 2) * (1 + η - -η) := by ring
    rw [hnum, mul_div_cancel_right₀ _ (by linarith)]
  rw [show ((1 / 2 : ℂ) + (t : ℂ) * I).re = 1 / 2 by simp,
    show ((1 / 2 : ℂ) + (t : ℂ) * I).im = t by simp, hexp_eq,
    Real.mul_rpow hq0.le (by positivity)] at hmid
  simpa only [mul_assoc] using hmid

/-- **Critical-line convexity bound for all primitive nonprincipal Dirichlet $L$-functions**:
for every `η ∈ (0, 1]`, there exists a constant `C > 0` such that for every primitive
nonprincipal character `χ : DirichletCharacter ℂ q` (even or odd) and every `t : ℝ`,
`‖χ.LFunction (1 / 2 + t * I)‖ ≤ C * q ^ (1 / 4 + η / 2) * (1 + |t|) ^ (1 / 4 + η / 2)`. -/
theorem exists_norm_LFunction_half_add_mul_I_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C > 0, ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
      χ.IsPrimitive → χ ≠ 1 → ∀ t : ℝ,
        ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
          C * (q : ℝ) ^ (1 / 4 + η / 2) * (1 + |t|) ^ (1 / 4 + η / 2) := by
  obtain ⟨Ce, hCe, hev⟩ := exists_norm_LFunction_half_add_mul_I_le_of_even hη0 hη1
  obtain ⟨Co, hCo, hodd⟩ := exists_norm_LFunction_half_add_mul_I_le_of_odd hη0 hη1
  refine ⟨max Ce Co, lt_max_of_lt_left hCe, fun {q} _ χ hχ hne t ↦ ?_⟩
  rcases χ.even_or_odd with he | ho
  · exact (hev χ hχ hne he t).trans (by gcongr; exact le_max_left _ _)
  · exact (hodd χ hχ hne ho t).trans (by gcongr; exact le_max_right _ _)

private lemma exists_norm_riemannZeta_half_add_mul_I_le {η : ℝ} (hη0 : 0 < η) :
    ∃ C > 0, ∀ t : ℝ,
      ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤ C * (1 + |t|) ^ (1 / 4 + η / 2) := by
  obtain ⟨C, hC, hbd⟩ := RiemannZeta.exists_norm_riemannZeta_half_le
  refine ⟨24 * C, by positivity, fun t ↦ ?_⟩
  set x : ℝ := |t| + 2
  have hx_pos : 0 < x := by dsimp [x]; linarith [abs_nonneg t]
  have hlog : Real.log x ≤ 12 * x ^ (1 / 12 : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx_pos (1 / 12 : ℝ))
    rw [Real.log_rpow hx_pos] at h1; linarith
  have hpow : x ^ (1 / 6 : ℝ) * x ^ (1 / 12 : ℝ) = x ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_add hx_pos]; congr 1; norm_num
  have hx_le : x ^ (1 / 4 : ℝ) ≤ 2 * (1 + |t|) ^ (1 / 4 + η / 2) := by
    have h2 : x ≤ 2 * (1 + |t|) := by dsimp [x]; linarith [abs_nonneg t]
    have h2p : (2 : ℝ) ^ (1 / 4 : ℝ) ≤ 2 := by
      conv_rhs => rw [← Real.rpow_one (2 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    have h1p : (1 + |t|) ^ (1 / 4 : ℝ) ≤ (1 + |t|) ^ (1 / 4 + η / 2) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith [abs_nonneg t]) (by linarith)
    calc x ^ (1 / 4 : ℝ) ≤ (2 * (1 + |t|)) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow hx_pos.le h2 (by norm_num)
      _ = (2 : ℝ) ^ (1 / 4 : ℝ) * (1 + |t|) ^ (1 / 4 : ℝ) :=
          Real.mul_rpow zero_le_two (by positivity)
      _ ≤ 2 * (1 + |t|) ^ (1 / 4 + η / 2) := by gcongr
  calc ‖riemannZeta ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
      ≤ C * x ^ (1 / 6 : ℝ) * Real.log x := hbd t
    _ ≤ C * x ^ (1 / 6 : ℝ) * (12 * x ^ (1 / 12 : ℝ)) := by gcongr
    _ = 12 * C * (x ^ (1 / 6 : ℝ) * x ^ (1 / 12 : ℝ)) := by ring
    _ = 12 * C * x ^ (1 / 4 : ℝ) := by rw [hpow]
    _ ≤ 12 * C * (2 * (1 + |t|) ^ (1 / 4 + η / 2)) := by gcongr
    _ = 24 * C * (1 + |t|) ^ (1 / 4 + η / 2) := by ring

/-- **Critical-line convexity bound for all Dirichlet characters of modulus `l`**: for every
`η ∈ (0, 1]`, there exists a constant `C > 0` such that for every `l ≥ 1`, every character
`χ : DirichletCharacter ℂ l` (principal or nonprincipal, primitive or imprimitive), and every
`t : ℝ`,
`‖χ.LFunction (1 / 2 + t * I)‖ ≤
  C * eulerFactorHalf l * l ^ (1 / 4 + η / 2) * (1 + |t|) ^ (1 / 4 + η / 2)`. -/
theorem exists_norm_LFunction_half_add_mul_I_all_le {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ C > 0, ∀ {l : ℕ} [NeZero l] (χ : DirichletCharacter ℂ l) (t : ℝ),
      ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ ≤
        C * eulerFactorHalf l * (l : ℝ) ^ (1 / 4 + η / 2) * (1 + |t|) ^ (1 / 4 + η / 2) := by
  obtain ⟨Cp, hCp, hprim⟩ := exists_norm_LFunction_half_add_mul_I_le hη0 hη1
  obtain ⟨Cz, hCz, hzeta⟩ := exists_norm_riemannZeta_half_add_mul_I_le hη0
  refine ⟨max Cp Cz, lt_max_of_lt_left hCp, fun {l} _ χ t ↦ ?_⟩
  have hl1 : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast Nat.one_le_of_lt (NeZero.pos l)
  by_cases h1 : χ = 1
  · subst h1
    set s : ℂ := (1 / 2 : ℂ) + (t : ℂ) * Complex.I
    have hs1 : s ≠ 1 := fun h ↦ by
      have := congrArg Complex.re h; simp [s] at this
    have hL1 : (1 : DirichletCharacter ℂ l).LFunction s =
        (∏ p ∈ l.primeFactors, (1 - (p : ℂ) ^ (-s))) * riemannZeta s :=
      LFunctionTrivChar_eq_mul_riemannZeta hs1
    have hprod : ‖∏ p ∈ l.primeFactors, (1 - (p : ℂ) ^ (-s))‖ ≤ eulerFactorHalf l := by
      rw [norm_prod, eulerFactorHalf_def]
      refine prod_le_prod_nonneg _ (fun _ _ ↦ norm_nonneg _) fun p hp ↦ ?_
      have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Nat.prime_of_mem_primeFactors hp).pos
      calc ‖(1 : ℂ) - (p : ℂ) ^ (-s)‖
          ≤ ‖(1 : ℂ)‖ + ‖(p : ℂ) ^ (-s)‖ := norm_sub_le _ _
        _ = 1 + (p : ℝ) ^ (-(1 / 2 : ℝ)) := by
            rw [norm_one, ← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp_pos]
            simp [s]
    have hlpow : (1 : ℝ) ≤ (l : ℝ) ^ (1 / 4 + η / 2) :=
      Real.one_le_rpow hl1 (by linarith)
    rw [hL1, norm_mul]
    calc ‖∏ p ∈ l.primeFactors, (1 - (p : ℂ) ^ (-s))‖ * ‖riemannZeta s‖
        ≤ eulerFactorHalf l * (Cz * (1 + |t|) ^ (1 / 4 + η / 2)) :=
          mul_le_mul hprod (hzeta t) (norm_nonneg _) (eulerFactorHalf_pos l).le
      _ = Cz * eulerFactorHalf l * 1 * (1 + |t|) ^ (1 / 4 + η / 2) := by ring
      _ ≤ max Cp Cz * eulerFactorHalf l * (l : ℝ) ^ (1 / 4 + η / 2) *
            (1 + |t|) ^ (1 / 4 + η / 2) := by
          have := (eulerFactorHalf_pos l).le
          gcongr
          exact le_max_right _ _
  · let _ : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
    have hprim_ne : χ.primitiveCharacter ≠ 1 := fun h ↦
      h1 (by rw [← χ.changeLevel_primitiveCharacter, h, map_one])
    have hcond_le : (χ.conductor : ℝ) ≤ (l : ℝ) := by
      exact_mod_cast Nat.le_of_dvd (NeZero.pos l) χ.conductor_dvd_level
    have hcl := norm_LFunction_changeLevel_half_le χ.conductor_dvd_level χ.primitiveCharacter t
    rw [χ.changeLevel_primitiveCharacter] at hcl
    have hbd := hprim χ.primitiveCharacter χ.primitiveCharacter_isPrimitive hprim_ne t
    have hcond_pow : (χ.conductor : ℝ) ^ (1 / 4 + η / 2) ≤ (l : ℝ) ^ (1 / 4 + η / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) hcond_le (by linarith)
    have hef_nn : 0 ≤ eulerFactorHalf l := (eulerFactorHalf_pos l).le
    calc ‖χ.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖
        ≤ eulerFactorHalf l *
            ‖χ.primitiveCharacter.LFunction ((1 / 2 : ℂ) + (t : ℂ) * Complex.I)‖ := hcl
      _ ≤ eulerFactorHalf l *
            (Cp * (χ.conductor : ℝ) ^ (1 / 4 + η / 2) * (1 + |t|) ^ (1 / 4 + η / 2)) := by
          gcongr
      _ = Cp * eulerFactorHalf l * (χ.conductor : ℝ) ^ (1 / 4 + η / 2) *
            (1 + |t|) ^ (1 / 4 + η / 2) := by ring
      _ ≤ max Cp Cz * eulerFactorHalf l * (l : ℝ) ^ (1 / 4 + η / 2) *
            (1 + |t|) ^ (1 / 4 + η / 2) := by
          gcongr
          exact le_max_left _ _

end PaperLib.DirichletCharacter

module

public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.ContinuousMap.Weierstrass
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Spectrum

/-!
# Trigonometric Symbols, Positivity Criteria, and Szegő's First Limit Theorem

This module develops the Fourier-symbol theory for real symmetric `(2k + 1)`-banded Toeplitz
matrices `T_{(k)}^{(n)} = (n; k; σ, δ, σ)`:

- **Generating trigonometric symbol (`Matrix.bandedToeplitzSymbol`)**:
  `g(θ) = δ + 2 ∑_{j=1}^k σ_j cos(j θ)`, together with continuity, evenness `g(-θ) = g(θ)`,
  the uniform bound `|g(θ)| ≤ |δ| + 2 ∑_{j=1}^k |σ_j|`, and Laurent exponential expansion.
- **Symbol quadratic-form integral identity and definiteness criteria**:
  For every vector `x : Fin n → ℝ`,
  `xᵀ T_{(k)} x = (1 / (2 π)) ∫_{-π}^{π} g(θ) ‖∑_{r=0}^{n-1} x_r e^{i r θ}‖² dθ`.
  Consequently, `g ≥ 0` on `(-π, π)` implies `T_{(k)}.PosSemidef`, and `g ≥ 0` with only
  isolated zeros on `(-π, π)` implies `T_{(k)}.PosDef`.
- **Szegő's First Limit Theorem for banded symmetric Toeplitz matrices**:
  For every continuous `F : ℝ → ℝ`, both the empirical eigenvalue averages
  `(1 / n) ∑_{h=0}^{n-1} F(λ_h^{(n)})` and the symbol sample averages
  `(1 / n) ∑_{h=1}^n F(g(h π / (n + 2)))` converge to `(1 / π) ∫_0^π F(g(θ)) dθ`, and hence
  their difference tends to `0` as `n → ∞`.

## Main declarations

- `Matrix.bandedToeplitzSymbol`, `Matrix.bandedToeplitzSymbol_def`,
  `Matrix.continuous_bandedToeplitzSymbol`, `Matrix.bandedToeplitzSymbol_neg`,
  `Matrix.abs_bandedToeplitzSymbol_le`.
- `Matrix.dotProduct_bandedToeplitz_eq_integral_symbol`,
  `Matrix.posSemidef_bandedToeplitz_of_symbol_nonneg`,
  `Matrix.posDef_bandedToeplitz_of_symbol_nonneg_of_not_vanish_on_Ioo`,
  `Matrix.posDef_bandedToeplitz_of_symbol_nonneg_of_isolated_zeros`.
- `Matrix.isHermitian_bandedToeplitz_symm`, `Matrix.abs_eigenvalues_bandedToeplitz_le`,
  `Matrix.tendsto_mean_eval_eigenvalues₀_bandedToeplitz`,
  `Matrix.tendsto_mean_symbol_grid`,
  `Matrix.tendsto_mean_eval_eigenvalues₀_sub_symbol_grid`.

## References

* Silvia Noschese, Lothar Reichel, *On the banded Toeplitz structured distance to symmetric
  positive semidefiniteness*, arXiv:2204.05812 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

namespace Matrix

open Filter MeasureTheory
open scoped Topology

/-! ### 1. Generating Trigonometric Symbol and Fourier Orthogonality -/

section SymbolDef

/-- Generating trigonometric symbol `g(θ) = δ + 2 ∑_{j=1}^k σ_j cos(j θ)` associated with the
symmetric `(2k + 1)`-banded Toeplitz matrix `(n; k; σ, δ, σ)`. -/
def bandedToeplitzSymbol {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (θ : ℝ) : ℝ :=
  δ + 2 * ∑ j : Fin k, σ j * Real.cos (((j.val + 1 : ℕ) : ℝ) * θ)

theorem bandedToeplitzSymbol_def {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (θ : ℝ) :
    bandedToeplitzSymbol σ δ θ =
      δ + 2 * ∑ j : Fin k, σ j * Real.cos (((j.val + 1 : ℕ) : ℝ) * θ) := rfl

@[simp] theorem bandedToeplitzSymbol_neg {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (θ : ℝ) :
    bandedToeplitzSymbol σ δ (-θ) = bandedToeplitzSymbol σ δ θ := by
  simp [bandedToeplitzSymbol_def]

@[simp] theorem bandedToeplitzSymbol_zero_k (σ : Fin 0 → ℝ) (δ : ℝ) (θ : ℝ) :
    bandedToeplitzSymbol σ δ θ = δ := by
  simp [bandedToeplitzSymbol_def]

/-- Continuity of `bandedToeplitzSymbol σ δ`. -/
theorem continuous_bandedToeplitzSymbol {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) :
    Continuous (bandedToeplitzSymbol σ δ) := by
  change Continuous fun θ : ℝ ↦
    δ + 2 * ∑ j : Fin k, σ j * Real.cos (((j.val + 1 : ℕ) : ℝ) * θ)
  fun_prop

/-- Uniform bound `|g(θ)| ≤ |δ| + 2 ∑ |σ_j|` for `bandedToeplitzSymbol`. -/
theorem abs_bandedToeplitzSymbol_le {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (θ : ℝ) :
    |bandedToeplitzSymbol σ δ θ| ≤ |δ| + 2 * ∑ j : Fin k, |σ j| := by
  rw [bandedToeplitzSymbol_def]
  refine (abs_add_le _ _).trans ?_
  gcongr
  rw [abs_mul, abs_of_pos two_pos]
  gcongr
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)

private def symCoeff {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (d : ℤ) : ℝ :=
  if d = 0 then δ
  else if h : 1 ≤ d.natAbs ∧ d.natAbs ≤ k then σ ⟨d.natAbs - 1, by omega⟩
  else 0

private lemma symCoeff_neg {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (d : ℤ) :
    symCoeff σ δ (-d) = symCoeff σ δ d := by
  simp [symCoeff]

private lemma symCoeff_eq_zero_of_gt {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) {d : ℤ}
    (hd : k < d.natAbs) : symCoeff σ δ d = 0 := by
  dsimp only [symCoeff]
  split_ifs with h0 h1
  · subst h0; simp at hd
  · omega
  · rfl

private lemma symCoeff_zero {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) :
    symCoeff σ δ 0 = δ := by
  simp [symCoeff]

private lemma symCoeff_succ {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (j : Fin k) :
    symCoeff σ δ ((j.val : ℤ) + 1) = σ j := by
  dsimp only [symCoeff]
  split_ifs <;> try omega
  exact congrArg σ (Fin.ext (by dsimp; omega))

private lemma bandedToeplitz_eq_symCoeff {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (i j : Fin n) :
    bandedToeplitz n k σ δ σ i j = symCoeff σ δ ((i : ℤ) - j) := by
  by_cases h0 : i = j
  · subst h0; simp [symCoeff]
  · by_cases hup : i.val < j.val ∧ j.val - i.val ≤ k
    · rw [bandedToeplitz_apply_upper _ _ _ hup.1 hup.2]
      dsimp only [symCoeff]
      split_ifs <;> try omega
      exact congrArg σ (Fin.ext (by dsimp; omega))
    · by_cases hlo : j.val < i.val ∧ i.val - j.val ≤ k
      · rw [bandedToeplitz_apply_lower _ _ _ hlo.1 hlo.2]
        dsimp only [symCoeff]
        split_ifs <;> try omega
        exact congrArg σ (Fin.ext (by dsimp; omega))
      · have hgt : i.val + k < j.val ∨ j.val + k < i.val := by
          have hne : i.val ≠ j.val := Fin.val_ne_of_ne h0; omega
        rw [bandedToeplitz_apply_of_dist_gt _ _ _ hgt]
        dsimp only [symCoeff]
        split_ifs <;> try omega
        rfl

private lemma sum_Icc_sym_split {M : Type*} [AddCommMonoid M] (k : ℕ) (f : ℤ → M) :
    ∑ d ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), f d =
      f 0 + ∑ j : Fin k, (f ((j.val : ℤ) + 1) + f (-((j.val : ℤ) + 1))) := by
  have h0 : (0 : ℤ) ∈ Finset.Icc (-(k : ℤ)) (k : ℤ) := by
    simp only [Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase _ _ h0]
  congr 1
  have hsub : (Finset.Icc (-(k : ℤ)) (k : ℤ)).erase 0 =
      ((Finset.univ : Finset (Fin k)).image (fun j : Fin k ↦ ((j.val : ℤ) + 1))) ∪
      ((Finset.univ : Finset (Fin k)).image (fun j : Fin k ↦ -((j.val : ℤ) + 1))) := by
    ext d
    simp only [Finset.mem_erase, Finset.mem_Icc, Finset.mem_union, Finset.mem_image,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hd0, hlo, hhi⟩
      by_cases hpos : 0 < d
      · exact Or.inl ⟨⟨d.natAbs - 1, by omega⟩, by dsimp; omega⟩
      · exact Or.inr ⟨⟨d.natAbs - 1, by omega⟩, by dsimp; omega⟩
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩) <;> have hjlt := j.isLt <;> omega
  have hdisj : Disjoint
      ((Finset.univ : Finset (Fin k)).image (fun j : Fin k ↦ ((j.val : ℤ) + 1)))
      ((Finset.univ : Finset (Fin k)).image (fun j : Fin k ↦ -((j.val : ℤ) + 1))) := by
    rw [Finset.disjoint_left]
    intro d hd1 hd2
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hd1 hd2
    omega
  rw [hsub, Finset.sum_union hdisj,
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega)),
    Finset.sum_image (fun j₁ _ j₂ _ h ↦ Fin.ext (by omega)), ← Finset.sum_add_distrib]

private lemma bandedToeplitzSymbol_eq_sum_exp {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (θ : ℝ) :
    (bandedToeplitzSymbol σ δ θ : ℂ) =
      ∑ d ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        (symCoeff σ δ d : ℂ) * Complex.exp (Complex.I * (d : ℤ) * θ) := by
  rw [sum_Icc_sym_split k fun d ↦ (symCoeff σ δ d : ℂ) * Complex.exp (Complex.I * (d : ℤ) * θ),
    symCoeff_zero]
  simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    bandedToeplitzSymbol_def, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [symCoeff_neg, symCoeff_succ]
  have hcos : (2 : ℂ) * (Real.cos (((j.val + 1 : ℕ) : ℝ) * θ) : ℂ) =
      Complex.exp (Complex.I * (((j.val : ℤ) + 1 : ℤ) : ℂ) * θ) +
        Complex.exp (Complex.I * ((-((j.val : ℤ) + 1) : ℤ) : ℂ) * θ) := by
    have h1 : Complex.I * (((j.val : ℤ) + 1 : ℤ) : ℂ) * θ =
        ((((j.val + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    have h2 : Complex.I * ((-((j.val : ℤ) + 1) : ℤ) : ℂ) * θ =
        ((-((((j.val + 1 : ℕ) : ℝ) * θ) : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, Complex.ofReal_cos]
    ring
  calc (2 : ℂ) * ((σ j : ℂ) * (Real.cos (((j.val + 1 : ℕ) : ℝ) * θ) : ℂ))
      = (σ j : ℂ) * ((2 : ℂ) * (Real.cos (((j.val + 1 : ℕ) : ℝ) * θ) : ℂ)) := by ring
    _ = (σ j : ℂ) * (Complex.exp (Complex.I * (((j.val : ℤ) + 1 : ℤ) : ℂ) * θ) +
          Complex.exp (Complex.I * ((-((j.val : ℤ) + 1) : ℤ) : ℂ) * θ)) := by rw [hcos]
    _ = (σ j : ℂ) * Complex.exp (Complex.I * (((j.val : ℤ) + 1 : ℤ) : ℂ) * θ) +
          (σ j : ℂ) * Complex.exp (Complex.I * ((-((j.val : ℤ) + 1) : ℤ) : ℂ) * θ) := by ring

private lemma integral_exp_int_mul_I_eq (m : ℤ) :
    ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * (m : ℂ) * θ) =
      if m = 0 then ((2 * Real.pi : ℝ) : ℂ) else 0 := by
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, ↓reduceIte,
      intervalIntegral.integral_const, Complex.real_smul]
    push_cast; ring
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hm)]
    have hne : Complex.I * (m : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hm)
    have hint : ∫ θ in (-Real.pi)..Real.pi, Complex.exp ((Complex.I * (m : ℂ)) * θ) =
        (Complex.exp ((Complex.I * (m : ℂ)) * Real.pi) -
          Complex.exp ((Complex.I * (m : ℂ)) * (-Real.pi : ℝ))) / (Complex.I * (m : ℂ)) :=
      integral_exp_mul_complex hne
    simp_rw [mul_assoc] at hint ⊢
    rw [hint]
    have hexp_eq : Complex.exp (Complex.I * ((m : ℂ) * Real.pi)) =
        Complex.exp (Complex.I * ((m : ℂ) * (-Real.pi : ℝ))) := by
      have harg : Complex.I * ((m : ℂ) * (Real.pi : ℂ)) =
          Complex.I * ((m : ℂ) * (-Real.pi : ℝ)) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hexp_eq, sub_self, zero_div]

end SymbolDef

/-! ### 2. Symbol Integral Identity and Positivity Criteria -/

section SymbolPosDef

/-- **Symbol integral representation** of the quadratic form `xᵀ T_{(k)} x`:
`x ⬝ᵥ (T_{(k)} *ᵥ x) = (1 / (2 π)) ∫_{-π}^{π} g(θ) ‖∑_r x_r e^{i r θ}‖² dθ`. -/
theorem dotProduct_bandedToeplitz_eq_integral_symbol {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    (x : Fin n → ℝ) :
    dotProduct x (bandedToeplitz n k σ δ σ *ᵥ x) =
      (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi,
        bandedToeplitzSymbol σ δ θ *
          ‖∑ r : Fin n, (x r : ℂ) * Complex.exp (Complex.I * (r.val : ℝ) * θ)‖ ^ 2 := by
  let P : ℝ → ℂ := fun θ ↦ ∑ r : Fin n, (x r : ℂ) * Complex.exp (Complex.I * (r.val : ℝ) * θ)
  have hP_cont : Continuous P := by dsimp [P]; fun_prop
  have hPconj : ∀ θ : ℝ, star (P θ) =
      ∑ s : Fin n, (x s : ℂ) * Complex.exp (Complex.I * (-(s.val : ℤ) : ℂ) * θ) := fun θ ↦ by
    simp only [P, star_sum, Complex.star_def]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
      Complex.conj_I, Complex.conj_ofReal, Complex.conj_ofReal]
    congr 2; push_cast; ring
  have hprod : ∀ θ : ℝ, (bandedToeplitzSymbol σ δ θ : ℂ) * (P θ * star (P θ)) =
      ∑ r : Fin n, ∑ s : Fin n, ∑ d ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
        ((symCoeff σ δ d * x r * x s : ℝ) : ℂ) *
          Complex.exp (Complex.I * (((d + (r.val : ℤ) - (s.val : ℤ) : ℤ)) : ℂ) * θ) := by
    intro θ
    have hPQ : P θ * star (P θ) =
        ∑ r : Fin n, ∑ s : Fin n,
          (x r : ℂ) * (x s : ℂ) * Complex.exp (Complex.I * (((r.val : ℤ) -
              s.val : ℤ) : ℂ) * θ) := by
      rw [hPconj]
      dsimp only [P]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      have hex : Complex.exp (Complex.I * (r.val : ℝ) * θ) *
          Complex.exp (Complex.I * (-(s.val : ℤ) : ℂ) * θ) =
          Complex.exp (Complex.I * (((r.val : ℤ) - s.val : ℤ) : ℂ) * θ) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      calc (x r : ℂ) * Complex.exp (Complex.I * (r.val : ℝ) * θ) *
            ((x s : ℂ) * Complex.exp (Complex.I * (-(s.val : ℤ) : ℂ) * θ))
          = (x r : ℂ) * (x s : ℂ) *
              (Complex.exp (Complex.I * (r.val : ℝ) * θ) *
                Complex.exp (Complex.I * (-(s.val : ℤ) : ℂ) * θ)) := by ring
        _ = _ := by rw [hex]
    rw [bandedToeplitzSymbol_eq_sum_exp, hPQ, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
    have hex2 : Complex.exp (Complex.I * (d : ℂ) * θ) *
        Complex.exp (Complex.I * (((r.val : ℤ) - s.val : ℤ) : ℂ) * θ) =
        Complex.exp (Complex.I * (((d + (r.val : ℤ) - s.val : ℤ)) : ℂ) * θ) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    calc (symCoeff σ δ d : ℂ) * Complex.exp (Complex.I * (d : ℂ) * θ) *
          ((x r : ℂ) * (x s : ℂ) *
            Complex.exp (Complex.I * (((r.val : ℤ) - s.val : ℤ) : ℂ) * θ))
        = ((symCoeff σ δ d * x r * x s : ℝ) : ℂ) *
            (Complex.exp (Complex.I * (d : ℂ) * θ) *
              Complex.exp (Complex.I * (((r.val : ℤ) - s.val : ℤ) : ℂ) * θ)) := by
            push_cast; ring
      _ = _ := by rw [hex2]
  have hint_c :
      ∫ θ in (-Real.pi)..Real.pi, (bandedToeplitzSymbol σ δ θ : ℂ) * (P θ * star (P θ)) =
        (2 * Real.pi : ℂ) * ((dotProduct x (bandedToeplitz n k σ δ σ *ᵥ x) : ℝ) : ℂ) := by
    simp_rw [hprod]
    rw [intervalIntegral.integral_finsetSum]
    · have hinner : ∀ r : Fin n,
          (∫ θ in (-Real.pi)..Real.pi,
            ∑ s : Fin n, ∑ d ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
              ((symCoeff σ δ d * x r * x s : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((d + (r.val : ℤ) - (s.val : ℤ) : ℤ)) : ℂ) * θ)) =
          ∑ s : Fin n,
            (2 * Real.pi : ℂ) * ((x r * bandedToeplitz n k σ δ σ r s * x s : ℝ) : ℂ) := by
        intro r
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [intervalIntegral.integral_finsetSum]
          · have hterm_d : ∀ d ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
                ∫ θ in (-Real.pi)..Real.pi, ((symCoeff σ δ d * x r * x s : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (((d + (r.val : ℤ) - (s.val : ℤ) : ℤ)) : ℂ) * θ) =
                if d = (s.val : ℤ) - r.val then
                  (2 * Real.pi : ℂ) * ((symCoeff σ δ d * x r * x s : ℝ) : ℂ)
                else 0 := fun d _ ↦ by
              rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I_eq]
              split_ifs with h0 h1 h1
              · push_cast; ring
              · omega
              · omega
              · rw [mul_zero]
            rw [Finset.sum_congr rfl hterm_d, Finset.sum_ite_eq']
            split_ifs with hmem
            · rw [bandedToeplitz_eq_symCoeff]
              have hneg : -((s.val : ℤ) - r.val) = (r.val : ℤ) - s.val := by omega
              rw [← symCoeff_neg, hneg]
              push_cast; ring
            · have hgt : k < ((r.val : ℤ) - s.val).natAbs := by
                simp only [Finset.mem_Icc] at hmem; omega
              rw [bandedToeplitz_eq_symCoeff, symCoeff_eq_zero_of_gt σ δ hgt]
              simp
          · intro d _
            exact (by fun_prop : Continuous fun θ : ℝ ↦
              ((symCoeff σ δ d * x r * x s : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((d + (r.val : ℤ) - (s.val : ℤ) : ℤ)) : ℂ) * θ)
              ).intervalIntegrable _ _
        · intro s _
          exact (by fun_prop : Continuous fun θ : ℝ ↦
            ∑ d ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
              ((symCoeff σ δ d * x r * x s : ℝ) : ℂ) *
                Complex.exp (Complex.I * (((d + (r.val : ℤ) - (s.val : ℤ) : ℤ)) : ℂ) * θ)
            ).intervalIntegrable _ _
      simp_rw [hinner]
      have hquad : dotProduct x (bandedToeplitz n k σ δ σ *ᵥ x) =
          ∑ r : Fin n, ∑ s : Fin n, x r * bandedToeplitz n k σ δ σ r s * x s := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      rw [hquad]
      simp [Finset.mul_sum]
    · intro r _
      exact (by fun_prop : Continuous fun θ : ℝ ↦
        ∑ s : Fin n, ∑ d ∈ Finset.Icc (-(k : ℤ)) (k : ℤ),
          ((symCoeff σ δ d * x r * x s : ℝ) : ℂ) *
            Complex.exp (Complex.I * (((d + (r.val : ℤ) - (s.val : ℤ) : ℤ)) : ℂ) * θ)
        ).intervalIntegrable _ _
  have hreal_integrand : ∀ θ : ℝ,
      ((bandedToeplitzSymbol σ δ θ : ℂ) * (P θ * star (P θ))).re =
        bandedToeplitzSymbol σ δ θ * ‖P θ‖ ^ 2 := fun θ ↦ by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul, Complex.ofReal_re]
  have hre : (∫ θ in (-Real.pi)..Real.pi,
        (bandedToeplitzSymbol σ δ θ : ℂ) * (P θ * star (P θ))).re =
      ∫ θ in (-Real.pi)..Real.pi,
        bandedToeplitzSymbol σ δ θ * ‖P θ‖ ^ 2 := by
    change Complex.reCLM
        (∫ θ in (-Real.pi)..Real.pi, (bandedToeplitzSymbol σ δ θ : ℂ) * (P θ * star (P θ))) =
      ∫ θ in (-Real.pi)..Real.pi, bandedToeplitzSymbol σ δ θ * ‖P θ‖ ^ 2
    rw [← Complex.reCLM.intervalIntegral_comp_comm]
    · simp only [Complex.reCLM_apply]
      refine intervalIntegral.integral_congr fun θ _ ↦ hreal_integrand θ
    · have hcs := continuous_bandedToeplitzSymbol σ δ
      exact (by fun_prop : Continuous fun θ : ℝ ↦
        (bandedToeplitzSymbol σ δ θ : ℂ) * (P θ * star (P θ))).intervalIntegrable _ _
  have hre_rhs : ((2 * Real.pi : ℂ) *
      ((dotProduct x (bandedToeplitz n k σ δ σ *ᵥ x) : ℝ) : ℂ)).re =
      2 * Real.pi * dotProduct x (bandedToeplitz n k σ δ σ *ᵥ x) := by
    rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have heq_r : ∫ θ in (-Real.pi)..Real.pi, bandedToeplitzSymbol σ δ θ * ‖P θ‖ ^ 2 =
      2 * Real.pi * dotProduct x (bandedToeplitz n k σ δ σ *ᵥ x) := by
    rw [← hre, hint_c, hre_rhs]
  rw [heq_r]
  have hpi : (2 * Real.pi) ≠ 0 := by positivity
  field_simp

/-- If `bandedToeplitzSymbol σ δ θ ≥ 0` for all `θ ∈ (-π, π)`, then `(n; k; σ, δ, σ)` is
positive semidefinite. -/
theorem posSemidef_bandedToeplitz_of_symbol_nonneg {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    (hnonneg : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, 0 ≤ bandedToeplitzSymbol σ δ θ) :
    (bandedToeplitz n k σ δ σ).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, (isSymm_bandedToeplitz_of_eq σ δ).eq]
  · simp only [star_trivial]
    rw [dotProduct_bandedToeplitz_eq_integral_symbol]
    refine mul_nonneg (by positivity) ?_
    have hnonneg_Icc : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ bandedToeplitzSymbol σ δ θ := by
      have hclo : closure (Set.Ioo (-Real.pi) Real.pi) = Set.Icc (-Real.pi) Real.pi :=
        closure_Ioo (by linarith [Real.pi_pos])
      have hclosed : IsClosed {θ : ℝ | 0 ≤ bandedToeplitzSymbol σ δ θ} :=
        isClosed_le continuous_const (continuous_bandedToeplitzSymbol σ δ)
      intro θ hθ
      rw [← hclo] at hθ
      exact hclosed.closure_subset_iff.mpr hnonneg hθ
    refine intervalIntegral.integral_nonneg (by linarith [Real.pi_pos]) fun θ hθ ↦ ?_
    exact mul_nonneg (hnonneg_Icc θ hθ) (sq_nonneg _)

private lemma injOn_exp_I_mul_Ioo :
    Set.InjOn (fun θ : ℝ ↦ Complex.exp (Complex.I * θ)) (Set.Ioo (-Real.pi) Real.pi) := by
  intro θ₁ h₁ θ₂ h₂ hEq
  rw [Complex.exp_eq_exp_iff_exists_int] at hEq
  obtain ⟨m, hm⟩ := hEq
  have hdiff : (θ₁ - θ₂ : ℝ) = (m : ℝ) * (2 * Real.pi) := by
    have him := congrArg Complex.im hm
    have hlhs : (Complex.I * (θ₁ : ℂ)).im = θ₁ := by simp [Complex.mul_im]
    have hrhs : (Complex.I * (θ₂ : ℂ) + (m : ℂ) * (2 * Real.pi * Complex.I)).im =
        θ₂ + (m : ℝ) * (2 * Real.pi) := by
      simp [Complex.mul_im]
    rw [hlhs, hrhs] at him
    linarith
  have hm_lt : |(m : ℝ)| < 1 := by
    have hpi : 0 < Real.pi := Real.pi_pos
    have h1 : -(2 * Real.pi) < θ₁ - θ₂ := by linarith [h₁.1, h₂.2]
    have h2 : θ₁ - θ₂ < 2 * Real.pi := by linarith [h₁.2, h₂.1]
    rw [abs_lt]
    constructor <;> nlinarith
  have hm0 : m = 0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hne
    linarith
  rw [hm0, Int.cast_zero, zero_mul] at hdiff
  linarith

private lemma exists_Ioo_disjoint_of_finite (S : Finset ℝ) {a b : ℝ} (hab : a < b) :
    ∃ a' b' : ℝ, a ≤ a' ∧ a' < b' ∧ b' ≤ b ∧ ∀ x ∈ S, x ∉ Set.Ioo a' b' := by
  induction S using Finset.induction_on generalizing a b with
  | empty => exact ⟨a, b, le_rfl, hab, le_rfl, fun _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | @insert c S _ ih =>
    obtain ⟨a', b', ha, hab', hb, hS⟩ := ih hab
    by_cases hc : c ∈ Set.Ioo a' b'
    · by_cases hca : a' < c
      · refine ⟨a', c, ha, hca, le_trans hc.2.le hb, fun x hx ↦ ?_⟩
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · intro hx'; exact lt_irrefl _ hx'.2
        · intro hx'; exact hS x hxS ⟨hx'.1, hx'.2.trans hc.2⟩
      · exfalso; exact hca hc.1
    · refine ⟨a', b', ha, hab', hb, fun x hx ↦ ?_⟩
      rcases Finset.mem_insert.mp hx with rfl | hxS
      · exact hc
      · exact hS x hxS

private lemma intervalIntegral_pos_of_nonneg_of_pos_at {f : ℝ → ℝ} {a b θ₀ : ℝ}
    (hcont : Continuous f) (hnn : ∀ θ ∈ Set.Icc a b, 0 ≤ f θ)
    (hθ₀ : θ₀ ∈ Set.Ioo a b) (hpos : 0 < f θ₀) :
    0 < ∫ θ in a..b, f θ := by
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hcont.continuousAt (x := θ₀)) (f θ₀ / 2) (by linarith)
  let ε : ℝ := min (δ / 2) (min ((θ₀ - a) / 2) ((b - θ₀) / 2))
  have hε_pos : 0 < ε :=
    lt_min (half_pos hδ_pos)
      (lt_min (half_pos (sub_pos.mpr hθ₀.1)) (half_pos (sub_pos.mpr hθ₀.2)))
  let a' := θ₀ - ε
  let b' := θ₀ + ε
  have hε_d : ε ≤ δ / 2 := min_le_left _ _
  have hε_left : ε ≤ (θ₀ - a) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε_right : ε ≤ (b - θ₀) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have ha' : a ≤ a' := by dsimp [a']; linarith
  have hb' : b' ≤ b := by dsimp [b']; linarith
  have ha'b' : a' < b' := by dsimp [a', b']; linarith
  have hsub : ∀ θ ∈ Set.Icc a' b', f θ₀ / 2 ≤ f θ := fun θ hθ ↦ by
    have hdist : dist θ θ₀ < δ := by
      rw [Real.dist_eq, abs_lt]
      dsimp [a', b'] at hθ
      constructor <;> linarith [hθ.1, hθ.2]
    have hfd := hδ hdist
    rw [Real.dist_eq, abs_lt] at hfd
    linarith
  have hi1 : IntervalIntegrable f volume a a' := hcont.intervalIntegrable a a'
  have hi2 : IntervalIntegrable f volume a' b' := hcont.intervalIntegrable a' b'
  have hi3 : IntervalIntegrable f volume b' b := hcont.intervalIntegrable b' b
  have hi_ab' : IntervalIntegrable f volume a b' := hi1.trans hi2
  have hsplit : ∫ θ in a..b, f θ =
      (∫ θ in a..a', f θ) + (∫ θ in a'..b', f θ) + (∫ θ in b'..b, f θ) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
      intervalIntegral.integral_add_adjacent_intervals hi_ab' hi3]
  have hI1 : 0 ≤ ∫ θ in a..a', f θ :=
    intervalIntegral.integral_nonneg ha' fun θ hθ ↦ hnn θ ⟨hθ.1, hθ.2.trans (ha'b'.le.trans hb')⟩
  have hI3 : 0 ≤ ∫ θ in b'..b, f θ :=
    intervalIntegral.integral_nonneg hb' fun θ hθ ↦ hnn θ ⟨(ha'.trans ha'b'.le).trans hθ.1, hθ.2⟩
  have hI2 : (f θ₀ / 2) * (b' - a') ≤ ∫ θ in a'..b', f θ := by
    have hconst : (f θ₀ / 2) * (b' - a') = ∫ _ in a'..b', (f θ₀ / 2) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [hconst]
    exact intervalIntegral.integral_mono_on ha'b'.le intervalIntegrable_const hi2 hsub
  have hpos2 : 0 < (f θ₀ / 2) * (b' - a') := mul_pos (by linarith) (by linarith)
  linarith

/-- If `bandedToeplitzSymbol σ δ ≥ 0` on `(-π, π)` and does not vanish identically on any nonempty
open subinterval of `(-π, π)`, then `(n; k; σ, δ, σ)` is positive definite. -/
theorem posDef_bandedToeplitz_of_symbol_nonneg_of_not_vanish_on_Ioo {n k : ℕ} (σ : Fin k → ℝ)
    (δ : ℝ) (hnonneg : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, 0 ≤ bandedToeplitzSymbol σ δ θ)
    (hnontriv : ∀ a b : ℝ, -Real.pi ≤ a → a < b → b ≤ Real.pi →
      ∃ θ ∈ Set.Ioo a b, bandedToeplitzSymbol σ δ θ ≠ 0) :
    (bandedToeplitz n k σ δ σ).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, (isSymm_bandedToeplitz_of_eq σ δ).eq]
  · simp only [star_trivial]
    rw [dotProduct_bandedToeplitz_eq_integral_symbol]
    refine mul_pos (by positivity) ?_
    let Q : Polynomial ℂ := ∑ r : Fin n, Polynomial.C (x r : ℂ) * Polynomial.X ^ r.val
    have hQ_ne : Q ≠ 0 := by
      have hx' : ∃ r : Fin n, x r ≠ 0 := Function.ne_iff.mp hx
      obtain ⟨r₀, hr₀⟩ := hx'
      intro hQ0
      have hcoeff : Q.coeff r₀.val = (x r₀ : ℂ) := by
        simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
        rw [Finset.sum_eq_single r₀]
        · simp
        · intro r _ hne
          have hrne : r₀.val ≠ r.val := Fin.val_ne_of_ne (Ne.symm hne)
          simp [hrne]
        · intro hmem; exact absurd (Finset.mem_univ r₀) hmem
      rw [hQ0, Polynomial.coeff_zero] at hcoeff
      exact hr₀ (Complex.ofReal_eq_zero.mp hcoeff.symm)
    have hP_eval : ∀ θ : ℝ,
        ∑ r : Fin n, (x r : ℂ) * Complex.exp (Complex.I * (r.val : ℝ) * θ) =
          Q.eval (Complex.exp (Complex.I * θ)) := fun θ ↦ by
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, ← Complex.exp_natCast_mul]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      congr 2; push_cast; ring
    let fExp : Set.Ioo (-Real.pi) Real.pi → ℂ := fun θ ↦ Complex.exp (Complex.I * (θ.val : ℂ))
    have hfExp_inj : Set.InjOn fExp (fExp ⁻¹' ↑Q.roots.toFinset) :=
      fun a _ b _ h ↦ Subtype.ext (injOn_exp_I_mul_Ioo a.property b.property h)
    let S : Finset ℝ := (Q.roots.toFinset.preimage fExp hfExp_inj).image Subtype.val
    obtain ⟨a', b', ha', hab', hb', hdisj⟩ :=
      exists_Ioo_disjoint_of_finite S (by linarith [Real.pi_pos] : -Real.pi < Real.pi)
    obtain ⟨θ₀, hθ₀, hgnz⟩ := hnontriv a' b' ha' hab' hb'
    have hθ₀_pi : θ₀ ∈ Set.Ioo (-Real.pi) Real.pi := ⟨ha'.trans_lt hθ₀.1, hθ₀.2.trans_le hb'⟩
    have hg_pos : 0 < bandedToeplitzSymbol σ δ θ₀ :=
      lt_of_le_of_ne (hnonneg θ₀ hθ₀_pi) hgnz.symm
    have hP_nz : Q.eval (Complex.exp (Complex.I * θ₀)) ≠ 0 := by
      intro h0
      have hmem_roots : Complex.exp (Complex.I * θ₀) ∈ Q.roots :=
        (Polynomial.mem_roots hQ_ne).mpr h0
      have hmem_S : θ₀ ∈ S := by
        refine Finset.mem_image.mpr ⟨⟨θ₀, hθ₀_pi⟩, ?_, rfl⟩
        exact Finset.mem_preimage.mpr (Multiset.mem_toFinset.mpr hmem_roots)
      exact hdisj θ₀ hmem_S hθ₀
    have hP_norm_pos :
        0 < ‖∑ r : Fin n, (x r : ℂ) * Complex.exp (Complex.I * (r.val : ℝ) * θ₀)‖ ^ 2 := by
      rw [hP_eval]
      exact sq_pos_of_pos (norm_pos_iff.mpr hP_nz)
    have hnonneg_Icc : ∀ θ ∈ Set.Icc (-Real.pi) Real.pi, 0 ≤ bandedToeplitzSymbol σ δ θ := by
      have hclo : closure (Set.Ioo (-Real.pi) Real.pi) = Set.Icc (-Real.pi) Real.pi :=
        closure_Ioo (by linarith [Real.pi_pos])
      have hclosed : IsClosed {θ : ℝ | 0 ≤ bandedToeplitzSymbol σ δ θ} :=
        isClosed_le continuous_const (continuous_bandedToeplitzSymbol σ δ)
      intro θ hθ
      rw [← hclo] at hθ
      exact hclosed.closure_subset_iff.mpr hnonneg hθ
    have hf_cont : Continuous (fun θ : ℝ ↦ bandedToeplitzSymbol σ δ θ *
        ‖∑ r : Fin n, (x r : ℂ) * Complex.exp (Complex.I * (r.val : ℝ) * θ)‖ ^ 2) := by
      have hcs := continuous_bandedToeplitzSymbol σ δ
      fun_prop
    exact intervalIntegral_pos_of_nonneg_of_pos_at hf_cont
      (fun θ hθ ↦ mul_nonneg (hnonneg_Icc θ hθ) (sq_nonneg _)) hθ₀_pi
      (mul_pos hg_pos hP_norm_pos)

/-- If `bandedToeplitzSymbol σ δ ≥ 0` on `(-π, π)` and has only isolated zeros on `(-π, π)`,
then `(n; k; σ, δ, σ)` is positive definite. -/
theorem posDef_bandedToeplitz_of_symbol_nonneg_of_isolated_zeros {n k : ℕ} (σ : Fin k → ℝ)
    (δ : ℝ) (hnonneg : ∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, 0 ≤ bandedToeplitzSymbol σ δ θ)
    (hiso : ∀ θ₀ ∈ Set.Ioo (-Real.pi) Real.pi, bandedToeplitzSymbol σ δ θ₀ = 0 →
      ∃ r > 0, ∀ θ ∈ Set.Ioo (θ₀ - r) (θ₀ + r), θ ≠ θ₀ → bandedToeplitzSymbol σ δ θ ≠ 0) :
    (bandedToeplitz n k σ δ σ).PosDef := by
  refine posDef_bandedToeplitz_of_symbol_nonneg_of_not_vanish_on_Ioo σ δ hnonneg ?_
  intro a b ha hab hb
  let mid := (a + b) / 2
  have hmid_ab : mid ∈ Set.Ioo a b := ⟨by dsimp [mid]; linarith, by dsimp [mid]; linarith⟩
  have hmid_pi : mid ∈ Set.Ioo (-Real.pi) Real.pi := ⟨ha.trans_lt hmid_ab.1, hmid_ab.2.trans_le hb⟩
  by_cases h0 : bandedToeplitzSymbol σ δ mid = 0
  · obtain ⟨r, hr_pos, hr⟩ := hiso mid hmid_pi h0
    let ε := min (r / 2) ((b - a) / 4)
    have hε_pos : 0 < ε := lt_min (by linarith) (by linarith)
    refine ⟨mid + ε, ⟨by dsimp [mid, ε]; linarith, ?_⟩, ?_⟩
    · dsimp [mid, ε]; linarith [min_le_right (r / 2) ((b - a) / 4)]
    · refine hr (mid + ε) ⟨?_, ?_⟩ (by linarith)
      · dsimp [ε]; linarith [min_le_left (r / 2) ((b - a) / 4)]
      · dsimp [ε]; linarith [min_le_left (r / 2) ((b - a) / 4)]
  · exact ⟨mid, hmid_ab, h0⟩

end SymbolPosDef

/-! ### 3. Szegő's First Limit Theorem for Banded Symmetric Toeplitz Matrices -/

section SzegoLimit

/-- Real Hermitian certificate for `(n; k; σ, δ, σ)`. -/
theorem isHermitian_bandedToeplitz_symm {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) :
    (bandedToeplitz n k σ δ σ).IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, (isSymm_bandedToeplitz_of_eq σ δ).eq]

/-- Uniform eigenvalue bound `|λ_i(T_{(k)}^{(n)})| ≤ |δ| + 2 ∑ |σ_j|` independent of `n`. -/
theorem abs_eigenvalues_bandedToeplitz_le {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (i : Fin n) :
    |(isHermitian_bandedToeplitz_symm σ δ).eigenvalues i| ≤ |δ| + 2 * ∑ j : Fin k, |σ j| := by
  set T := bandedToeplitz n k σ δ σ
  set hT := isHermitian_bandedToeplitz_symm σ δ
  let v : Fin n → ℝ := ⇑(hT.eigenvectorBasis i)
  have hv_norm : dotProduct v v = 1 := by
    have ho := hT.eigenvectorBasis.orthonormal.1 i
    have hnorm1 : ‖hT.eigenvectorBasis i‖ ^ 2 = 1 := by rw [ho, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm1
    simpa [v, Real.norm_eq_abs, sq_abs, dotProduct, sq] using hnorm1
  have heig : hT.eigenvalues i = dotProduct v (T *ᵥ v) := by
    have hmul : T *ᵥ v = hT.eigenvalues i • v := hT.mulVec_eigenvectorBasis i
    rw [hmul, dotProduct_smul, smul_eq_mul, hv_norm, mul_one]
  let P : ℝ → ℂ := fun θ ↦ ∑ r : Fin n, (v r : ℂ) * Complex.exp (Complex.I * (r.val : ℝ) * θ)
  have hnorm_int : (1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, ‖P θ‖ ^ 2 = 1 := by
    have h1 := dotProduct_bandedToeplitz_eq_integral_symbol (σ := (0 : Fin 0 → ℝ)) (δ := 1) v
    simp only [bandedToeplitz_zero_k, one_smul, one_mulVec, hv_norm, bandedToeplitzSymbol_zero_k,
      one_mul] at h1
    exact h1.symm
  have hcontP : Continuous (fun θ : ℝ ↦ ‖P θ‖ ^ 2) := by
    dsimp [P]; fun_prop
  have hint_bound : |∫ θ in (-Real.pi)..Real.pi, bandedToeplitzSymbol σ δ θ * ‖P θ‖ ^ 2| ≤
      (|δ| + 2 * ∑ j : Fin k, |σ j|) * ∫ θ in (-Real.pi)..Real.pi, ‖P θ‖ ^ 2 := by
    calc |∫ θ in (-Real.pi)..Real.pi, bandedToeplitzSymbol σ δ θ * ‖P θ‖ ^ 2|
        ≤ ∫ θ in (-Real.pi)..Real.pi, |bandedToeplitzSymbol σ δ θ * ‖P θ‖ ^ 2| :=
          intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])
      _ ≤ ∫ θ in (-Real.pi)..Real.pi, (|δ| + 2 * ∑ j : Fin k, |σ j|) * ‖P θ‖ ^ 2 := by
          refine intervalIntegral.integral_mono (by linarith [Real.pi_pos]) ?_ ?_ fun θ ↦ ?_
          · exact ((continuous_bandedToeplitzSymbol σ δ).mul hcontP).abs.intervalIntegrable _ _
          · exact (continuous_const.mul hcontP).intervalIntegrable _ _
          · rw [abs_mul, abs_of_nonneg (sq_nonneg ‖P θ‖)]
            exact mul_le_mul_of_nonneg_right (abs_bandedToeplitzSymbol_le σ δ θ) (sq_nonneg _)
      _ = (|δ| + 2 * ∑ j : Fin k, |σ j|) * ∫ θ in (-Real.pi)..Real.pi, ‖P θ‖ ^ 2 :=
          intervalIntegral.integral_const_mul _ _
  rw [heig, dotProduct_bandedToeplitz_eq_integral_symbol, abs_mul,
    abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
  calc (1 / (2 * Real.pi)) *
        |∫ θ in (-Real.pi)..Real.pi, bandedToeplitzSymbol σ δ θ * ‖P θ‖ ^ 2|
      ≤ (1 / (2 * Real.pi)) *
          ((|δ| + 2 * ∑ j : Fin k, |σ j|) * ∫ θ in (-Real.pi)..Real.pi, ‖P θ‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_bound (by positivity)
    _ = (|δ| + 2 * ∑ j : Fin k, |σ j|) *
          ((1 / (2 * Real.pi)) * ∫ θ in (-Real.pi)..Real.pi, ‖P θ‖ ^ 2) := by ring
    _ = |δ| + 2 * ∑ j : Fin k, |σ j| := by rw [hnorm_int, mul_one]

private def laurentPow {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) : ℕ → ℤ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | m + 1, d => ∑ s ∈ Finset.Icc (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ),
      laurentPow σ δ m s * symCoeff σ δ (d - s)

private lemma laurentPow_band {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) :
    ∀ m : ℕ, ∀ d : ℤ, m * k < d.natAbs → laurentPow σ δ m d = 0 := by
  intro m
  induction m with
  | zero =>
    intro d hd
    simp only [zero_mul] at hd
    have hd0 : d ≠ 0 := by omega
    simp [laurentPow, hd0]
  | succ m _ =>
    intro d hd
    rw [laurentPow]
    refine Finset.sum_eq_zero fun s hs ↦ ?_
    simp only [Finset.mem_Icc] at hs
    have hmk : ((m + 1) * k : ℕ) = m * k + k := Nat.succ_mul m k
    have hgt : k < (d - s).natAbs := by omega
    rw [symCoeff_eq_zero_of_gt σ δ hgt, mul_zero]

private lemma bandedToeplitz_pow_interior {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) :
    ∀ m : ℕ, ∀ i j : Fin n, m * k ≤ i.val → i.val + m * k < n →
      (bandedToeplitz n k σ δ σ ^ m) i j = laurentPow σ δ m ((i : ℤ) - j) := by
  intro m
  induction m with
  | zero =>
    intro i j _ _
    simp only [pow_zero, laurentPow]
    by_cases hij : i = j
    · subst hij; simp
    · have hdz : (i : ℤ) - j ≠ 0 := fun h ↦ hij (Fin.ext (by omega))
      simp [Matrix.one_apply_ne hij, hdz]
  | succ m ih =>
    intro i j hi1 hi2
    rw [pow_succ, Matrix.mul_apply, laurentPow]
    have hmk : m * k ≤ (m + 1) * k := Nat.mul_le_mul_right k (Nat.le_succ m)
    have hi1' : m * k ≤ i.val := hmk.trans hi1
    have hi2' : i.val + m * k < n := lt_of_le_of_lt (Nat.add_le_add_left hmk _) hi2
    have hsum_eq : ∑ r : Fin n, (bandedToeplitz n k σ δ σ ^ m) i r *
          bandedToeplitz n k σ δ σ r j =
        ∑ r : Fin n, laurentPow σ δ m ((i : ℤ) - r) * symCoeff σ δ ((r : ℤ) - j) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [ih i r hi1' hi2', bandedToeplitz_eq_symCoeff]
    rw [hsum_eq]
    let Rint : Finset (Fin n) :=
      Finset.univ.filter (fun r : Fin n ↦ ((i : ℤ) - r).natAbs ≤ m * k)
    have hfilt :
        (∑ r : Fin n, laurentPow σ δ m ((i : ℤ) - r) * symCoeff σ δ ((r : ℤ) - j)) =
          ∑ r ∈ Rint, laurentPow σ δ m ((i : ℤ) - r) * symCoeff σ δ ((r : ℤ) - j) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
        (p := fun r : Fin n ↦ ((i : ℤ) - r).natAbs ≤ m * k)]
      have hzero :
          ∑ r ∈ Finset.univ.filter (fun r : Fin n ↦ ¬((i : ℤ) - r).natAbs ≤ m * k),
            laurentPow σ δ m ((i : ℤ) - r) * symCoeff σ δ ((r : ℤ) - j) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        have hgt : m * k < ((i : ℤ) - r).natAbs := by
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] using hr
        rw [laurentPow_band σ δ m ((i : ℤ) - r) hgt, zero_mul]
      rw [hzero, add_zero]
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun s hs ↦ ⟨((i : ℤ) - s).toNat, by
        simp only [Finset.mem_Icc] at hs; omega⟩) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      simp only [Rint, Finset.mem_filter, Finset.mem_univ, true_and]
      have hto : (((i : ℤ) - s).toNat : ℤ) = (i : ℤ) - s :=
        Int.toNat_of_nonneg (by omega)
      omega
    · intro s₁ hs₁ s₂ hs₂ hEq
      simp only [Finset.mem_Icc] at hs₁ hs₂
      have hval := congrArg Fin.val hEq
      dsimp at hval
      have h1 : (((i : ℤ) - s₁).toNat : ℤ) = (i : ℤ) - s₁ := Int.toNat_of_nonneg (by omega)
      have h2 : (((i : ℤ) - s₂).toNat : ℤ) = (i : ℤ) - s₂ := Int.toNat_of_nonneg (by omega)
      omega
    · intro r hr
      simp only [Rint, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨(i : ℤ) - r, Finset.mem_Icc.mpr (by omega), Fin.ext ?_⟩
      have htr : ((i : ℤ) - ((i : ℤ) - r)) = (r.val : ℤ) := by ring
      dsimp
      rw [htr, Int.toNat_natCast]
    · intro s hs
      simp only [Finset.mem_Icc] at hs
      have hto : (((i : ℤ) - s).toNat : ℤ) = (i : ℤ) - s := Int.toNat_of_nonneg (by omega)
      rw [hto]
      have h1 : (i : ℤ) - ((i : ℤ) - s) = s := by ring
      have h2 : (i : ℤ) - s - (j : ℤ) = (i : ℤ) - j - s := by ring
      rw [h1, h2]

private lemma bandedToeplitzSymbol_pow_eq_sum_exp {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (θ : ℝ) :
    ∀ m : ℕ, (bandedToeplitzSymbol σ δ θ : ℂ) ^ m =
      ∑ d ∈ Finset.Icc (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ),
        (laurentPow σ δ m d : ℂ) * Complex.exp (Complex.I * (d : ℂ) * θ) := by
  intro m
  induction m with
  | zero =>
    simp only [pow_zero, zero_mul, Nat.cast_zero, neg_zero, Finset.Icc_self, Finset.sum_singleton]
    simp [laurentPow]
  | succ m ih =>
    rw [pow_succ, ih, bandedToeplitzSymbol_eq_sum_exp, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    let S₁ : Finset ℤ := Finset.Icc (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ)
    let S₂ : Finset ℤ := Finset.Icc (-(k : ℤ)) (k : ℤ)
    let T : Finset ℤ := Finset.Icc (-(((m + 1) * k : ℕ) : ℤ)) (((m + 1) * k : ℕ) : ℤ)
    let g : ℤ × ℤ → ℂ := fun p ↦
      ((laurentPow σ δ m p.1 * symCoeff σ δ p.2 : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((p.1 + p.2 : ℤ) : ℂ) * θ)
    have hprod :
        (∑ s ∈ S₁, ∑ r ∈ S₂,
          (laurentPow σ δ m s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * θ) *
            ((symCoeff σ δ r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * θ))) =
          ∑ p ∈ S₁ ×ˢ S₂, g p := by
      rw [Finset.sum_product (f := g)]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp only [g]
      have hexp : Complex.exp (Complex.I * (s : ℂ) * θ) *
          Complex.exp (Complex.I * (r : ℂ) * θ) =
          Complex.exp (Complex.I * ((s + r : ℤ) : ℂ) * θ) := by
        rw [← Complex.exp_add]
        congr 1; push_cast; ring
      calc (laurentPow σ δ m s : ℂ) * Complex.exp (Complex.I * (s : ℂ) * θ) *
            ((symCoeff σ δ r : ℂ) * Complex.exp (Complex.I * (r : ℂ) * θ))
          = (laurentPow σ δ m s : ℂ) * (symCoeff σ δ r : ℂ) *
              (Complex.exp (Complex.I * (s : ℂ) * θ) *
                Complex.exp (Complex.I * (r : ℂ) * θ)) := by ring
        _ = _ := by rw [hexp]; push_cast; rfl
    rw [hprod, ← Finset.sum_fiberwise_of_maps_to (g := fun p : ℤ × ℤ ↦ p.1 + p.2) (t := T)]
    · refine Finset.sum_congr rfl fun d _ ↦ ?_
      have hfib :
          (∑ p ∈ (S₁ ×ˢ S₂).filter (fun p : ℤ × ℤ ↦ p.1 + p.2 = d), g p) =
          (∑ s ∈ S₁.filter (fun s : ℤ ↦ d - s ∈ S₂),
            ((laurentPow σ δ m s * symCoeff σ δ (d - s) : ℝ) : ℂ)) *
            Complex.exp (Complex.I * (d : ℂ) * θ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_bij (fun p _ ↦ p.1) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢
          exact ⟨hp.1.1, by rw [← hp.2]; simpa using hp.1.2⟩
        · intro p₁ hp₁ p₂ hp₂ hEq
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext hEq (by omega)
        · intro s hs
          simp only [Finset.mem_filter] at hs
          refine ⟨(s, d - s), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hs, by omega⟩, rfl⟩
        · intro p hp
          simp only [Finset.mem_filter] at hp
          dsimp only [g]
          rw [hp.2, show d - p.1 = p.2 by omega]
      rw [hfib, laurentPow]
      congr 1
      have hcompl :
          ∑ s ∈ S₁.filter (fun s : ℤ ↦ d - s ∈ S₂),
            ((laurentPow σ δ m s * symCoeff σ δ (d - s) : ℝ) : ℂ) =
          ∑ s ∈ S₁, ((laurentPow σ δ m s * symCoeff σ δ (d - s) : ℝ) : ℂ) := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := S₁) (p := fun s : ℤ ↦ d - s ∈ S₂)]
        have hzero : ∑ s ∈ S₁.filter (fun s : ℤ ↦ ¬(d - s ∈ S₂)),
            ((laurentPow σ δ m s * symCoeff σ δ (d - s) : ℝ) : ℂ) = 0 := by
          refine Finset.sum_eq_zero fun s hs ↦ ?_
          have hnot : d - s ∉ S₂ := (Finset.mem_filter.mp hs).2
          have hgt : k < (d - s).natAbs := by
            simp only [S₂, Finset.mem_Icc] at hnot
            omega
          rw [symCoeff_eq_zero_of_gt σ δ hgt, mul_zero, Complex.ofReal_zero]
        rw [hzero, add_zero]
      rw [hcompl, ← Complex.ofReal_sum]
    · intro p hp
      simp only [Finset.mem_product, S₁, S₂, Finset.mem_Icc] at hp
      simp only [T, Finset.mem_Icc]
      have : ((m + 1) * k : ℕ) = m * k + k := Nat.succ_mul m k
      omega

private lemma laurentPow_zero_eq_integral {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (m : ℕ) :
    laurentPow σ δ m 0 =
      (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m := by
  have hint_c :
      ∫ θ in (-Real.pi)..Real.pi, ((bandedToeplitzSymbol σ δ θ ^ m : ℝ) : ℂ) =
        ((laurentPow σ δ m 0 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
    have hpow : ∀ θ : ℝ, ((bandedToeplitzSymbol σ δ θ ^ m : ℝ) : ℂ) =
        ∑ d ∈ Finset.Icc (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ),
          (laurentPow σ δ m d : ℂ) * Complex.exp (Complex.I * (d : ℂ) * θ) := fun θ ↦ by
      rw [Complex.ofReal_pow, bandedToeplitzSymbol_pow_eq_sum_exp]
    simp_rw [hpow]
    rw [intervalIntegral.integral_finsetSum]
    · have h0 : (0 : ℤ) ∈ Finset.Icc (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ) := by
        simp only [Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ h0]
      have hterm0 :
          ∫ θ in (-Real.pi)..Real.pi,
            (laurentPow σ δ m 0 : ℂ) * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * θ) =
          ((laurentPow σ δ m 0 : ℝ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) := by
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I_eq]
        simp
      have hrest :
          ∑ d ∈ (Finset.Icc (-((m * k : ℕ) : ℤ)) ((m * k : ℕ) : ℤ)).erase 0,
            ∫ θ in (-Real.pi)..Real.pi,
              (laurentPow σ δ m d : ℂ) * Complex.exp (Complex.I * (d : ℂ) * θ) = 0 := by
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        have hd0 : d ≠ 0 := (Finset.mem_erase.mp hd).1
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I_eq,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hd0), mul_zero]
      rw [hterm0, hrest, add_zero]
    · intro d _
      exact (by fun_prop : Continuous fun θ : ℝ ↦
        (laurentPow σ δ m d : ℂ) * Complex.exp (Complex.I * (d : ℂ) * θ)).intervalIntegrable _ _
  have hre :
      ∫ θ in (-Real.pi)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m =
        laurentPow σ δ m 0 * (2 * Real.pi) := by
    have hc : (∫ θ in (-Real.pi)..Real.pi, ((bandedToeplitzSymbol σ δ θ ^ m : ℝ) : ℂ)).re =
        ∫ θ in (-Real.pi)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m := by
      change Complex.reCLM
          (∫ θ in (-Real.pi)..Real.pi, ((bandedToeplitzSymbol σ δ θ ^ m : ℝ) : ℂ)) =
        ∫ θ in (-Real.pi)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m
      rw [← Complex.reCLM.intervalIntegral_comp_comm]
      · simp only [Complex.reCLM_apply, Complex.ofReal_re]
      · have hcs := continuous_bandedToeplitzSymbol σ δ
        exact (by fun_prop : Continuous fun θ : ℝ ↦
          ((bandedToeplitzSymbol σ δ θ ^ m : ℝ) : ℂ)).intervalIntegrable _ _
    rw [← hc, hint_c, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hcont : Continuous (fun θ : ℝ ↦ bandedToeplitzSymbol σ δ θ ^ m) :=
    (continuous_bandedToeplitzSymbol σ δ).pow m
  have heven :
      ∫ θ in (-Real.pi)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m =
        2 * ∫ θ in (0 : ℝ)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m := by
    have hneg :
        ∫ θ in (-Real.pi)..(0 : ℝ), bandedToeplitzSymbol σ δ θ ^ m =
          ∫ θ in (0 : ℝ)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m := by
      calc ∫ θ in (-Real.pi)..(0 : ℝ), bandedToeplitzSymbol σ δ θ ^ m
          = ∫ θ in (-Real.pi)..(0 : ℝ), bandedToeplitzSymbol σ δ (-θ) ^ m := by
              simp_rw [bandedToeplitzSymbol_neg]
        _ = ∫ θ in (-0 : ℝ)..(-(-Real.pi)), bandedToeplitzSymbol σ δ θ ^ m :=
              intervalIntegral.integral_comp_neg (fun θ ↦ bandedToeplitzSymbol σ δ θ ^ m)
        _ = ∫ θ in (0 : ℝ)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m := by simp
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := (0 : ℝ))
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _), hneg, two_mul]
  rw [heven] at hre
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp at hre ⊢
  linarith

private lemma sum_abs_symCoeff_row_le {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (i : Fin n) :
    ∑ j : Fin n, |bandedToeplitz n k σ δ σ i j| ≤ |δ| + 2 * ∑ j : Fin k, |σ j| := by
  have hsum_Icc : ∑ d ∈ Finset.Icc (-(k : ℤ)) (k : ℤ), |symCoeff σ δ d| =
      |δ| + 2 * ∑ j : Fin k, |σ j| := by
    rw [sum_Icc_sym_split k (fun d ↦ |symCoeff σ δ d|), symCoeff_zero]
    simp_rw [symCoeff_neg, symCoeff_succ, ← two_mul, ← Finset.mul_sum]
  rw [← hsum_Icc]
  have hfilt : ∑ j : Fin n, |bandedToeplitz n k σ δ σ i j| =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦ (i : ℤ) - j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ)),
        |symCoeff σ δ ((i : ℤ) - j)| := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin n ↦ (i : ℤ) - j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ))]
    have hzero :
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin n ↦ ¬((i : ℤ) - j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ))),
          |bandedToeplitz n k σ δ σ i j| = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hnot : (i : ℤ) - j ∉ Finset.Icc (-(k : ℤ)) (k : ℤ) := (Finset.mem_filter.mp hj).2
      have hgt : k < ((i : ℤ) - j).natAbs := by
        simp only [Finset.mem_Icc] at hnot
        omega
      rw [bandedToeplitz_eq_symCoeff, symCoeff_eq_zero_of_gt σ δ hgt, abs_zero]
    rw [hzero, add_zero]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [bandedToeplitz_eq_symCoeff]
  rw [hfilt]
  let S := Finset.univ.filter (fun j : Fin n ↦ (i : ℤ) - j ∈ Finset.Icc (-(k : ℤ)) (k : ℤ))
  have himg : ∑ j ∈ S, |symCoeff σ δ ((i : ℤ) - j)| =
      ∑ d ∈ S.image (fun j : Fin n ↦ (i : ℤ) - j), |symCoeff σ δ d| := by
    symm
    refine Finset.sum_image fun j₁ _ j₂ _ hEq ↦ Fin.ext (by omega)
  rw [himg]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ abs_nonneg _)
  intro d hd
  rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
  exact (Finset.mem_filter.mp hj).2

private lemma abs_bandedToeplitz_pow_le {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) :
    ∀ m : ℕ, ∀ i : Fin n,
      ∑ j : Fin n, |(bandedToeplitz n k σ δ σ ^ m) i j| ≤
        (|δ| + 2 * ∑ j : Fin k, |σ j|) ^ m := by
  set M := |δ| + 2 * ∑ j : Fin k, |σ j|
  intro m
  induction m with
  | zero =>
    intro i
    simp only [pow_zero]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply_ne hji.symm]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  | succ m ih =>
    intro i
    calc ∑ j : Fin n, |(bandedToeplitz n k σ δ σ ^ (m + 1)) i j|
        = ∑ j : Fin n, |∑ r : Fin n,
            (bandedToeplitz n k σ δ σ ^ m) i r * bandedToeplitz n k σ δ σ r j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [pow_succ, Matrix.mul_apply]
      _ ≤ ∑ j : Fin n, ∑ r : Fin n,
            |(bandedToeplitz n k σ δ σ ^ m) i r| * |bandedToeplitz n k σ δ σ r j| := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          refine Finset.sum_le_sum fun r _ ↦ ?_
          rw [abs_mul]
      _ = ∑ r : Fin n, |(bandedToeplitz n k σ δ σ ^ m) i r| *
            ∑ j : Fin n, |bandedToeplitz n k σ δ σ r j| := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r _ ↦ by rw [Finset.mul_sum]
      _ ≤ ∑ r : Fin n, |(bandedToeplitz n k σ δ σ ^ m) i r| * M := by
          refine Finset.sum_le_sum fun r _ ↦
            mul_le_mul_of_nonneg_left (sum_abs_symCoeff_row_le σ δ r) (abs_nonneg _)
      _ = (∑ r : Fin n, |(bandedToeplitz n k σ δ σ ^ m) i r|) * M := by
          rw [Finset.sum_mul]
      _ ≤ M ^ m * M := mul_le_mul_of_nonneg_right (ih i) (by dsimp [M]; positivity)
      _ = M ^ (m + 1) := (pow_succ M m).symm

private lemma tendsto_mean_trace_bandedToeplitz_pow {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (m : ℕ) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * (bandedToeplitz n k σ δ σ ^ m).trace)
      atTop (𝓝 ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m)) := by
  rw [← laurentPow_zero_eq_integral σ δ m]
  set M := |δ| + 2 * ∑ j : Fin k, |σ j|
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  have hlaurent_le : |laurentPow σ δ m 0| ≤ M ^ m := by
    rw [laurentPow_zero_eq_integral σ δ m, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have hint_le : |∫ θ in (0 : ℝ)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m| ≤
        Real.pi * M ^ m := by
      calc |∫ θ in (0 : ℝ)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m|
          ≤ ∫ θ in (0 : ℝ)..Real.pi, |bandedToeplitzSymbol σ δ θ ^ m| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ _θ in (0 : ℝ)..Real.pi, M ^ m := by
            refine intervalIntegral.integral_mono Real.pi_pos.le ?_ intervalIntegrable_const
              fun θ ↦ ?_
            · exact ((continuous_bandedToeplitzSymbol σ δ).pow m).abs.intervalIntegrable _ _
            · rw [abs_pow]
              exact pow_le_pow_left₀ (abs_nonneg _) (abs_bandedToeplitzSymbol_le σ δ θ) m
        _ = Real.pi * M ^ m := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc (1 / Real.pi) * |∫ θ in (0 : ℝ)..Real.pi, bandedToeplitzSymbol σ δ θ ^ m|
        ≤ (1 / Real.pi) * (Real.pi * M ^ m) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = M ^ m := by field_simp [Real.pi_ne_zero]
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C : ℝ := ((2 * (m * k) : ℕ) : ℝ) * (2 * M ^ m)
  have hC_nn : 0 ≤ C := by dsimp [C]; positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (C / ε)
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  let Sint : Finset (Fin n) :=
    Finset.univ.filter (fun i : Fin n ↦ m * k ≤ i.val ∧ i.val + m * k < n)
  let Sbdy : Finset (Fin n) := Finset.univ \ Sint
  have hcard_bdy : Sbdy.card ≤ 2 * (m * k) := by
    let Sleft : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ i.val < m * k)
    let Sright : Finset (Fin n) := Finset.univ.filter (fun i : Fin n ↦ n ≤ i.val + m * k)
    have hsub : Sbdy ⊆ Sleft ∪ Sright := by
      intro i hi
      simp only [Sbdy, Sint, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
        not_and, not_lt] at hi
      simp only [Finset.mem_union, Sleft, Sright, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h1 : i.val < m * k
      · exact Or.inl h1
      · exact Or.inr (hi (Nat.le_of_not_lt h1))
    have hcard_l : Sleft.card ≤ m * k := by
      have himg : Sleft.card = (Sleft.image Fin.val).card :=
        (Finset.card_image_of_injective Sleft Fin.val_injective).symm
      rw [himg]
      refine (Finset.card_le_card (Finset.image_subset_iff.mpr fun i hi ↦ ?_)).trans
        (Finset.card_range (m * k)).le
      simpa [Sleft] using hi
    have hcard_r : Sright.card ≤ m * k := by
      have hinj : Function.Injective (fun i : Fin n ↦ n - 1 - i.val) := by
        intro i₁ i₂ hEq
        dsimp only at hEq
        have h1 : i₁.val < n := i₁.isLt
        have h2 : i₂.val < n := i₂.isLt
        exact Fin.ext (by omega)
      have himg : Sright.card = (Sright.image (fun i : Fin n ↦ n - 1 - i.val)).card :=
        (Finset.card_image_of_injective Sright hinj).symm
      rw [himg]
      refine (Finset.card_le_card (Finset.image_subset_iff.mpr fun i hi ↦ ?_)).trans
        (Finset.card_range (m * k)).le
      simp only [Sright, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      have hilt := i.isLt
      simp only [Finset.mem_range]
      omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  have hdiff_eq :
      (1 / (n : ℝ)) * (bandedToeplitz n k σ δ σ ^ m).trace - laurentPow σ δ m 0 =
        (1 / (n : ℝ)) *
          ∑ i ∈ Sbdy, ((bandedToeplitz n k σ δ σ ^ m) i i - laurentPow σ δ m 0) := by
    have hla : laurentPow σ δ m 0 = (1 / (n : ℝ)) * ∑ _i : Fin n, laurentPow σ δ m 0 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hn_pos.ne']
    conv_lhs => rw [hla]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_sdiff (s₁ := Sint) (s₂ := Finset.univ) (Finset.subset_univ _)]
    have hint0 : ∑ i ∈ Sint, ((bandedToeplitz n k σ δ σ ^ m) i i - laurentPow σ δ m 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      simp only [Sint, Finset.mem_filter, Finset.mem_univ, true_and] at hi
      rw [bandedToeplitz_pow_interior σ δ m i i hi.1 hi.2, sub_self, sub_self]
    rw [hint0, add_zero]
  have hterm_le : ∀ i : Fin n,
      |(bandedToeplitz n k σ δ σ ^ m) i i - laurentPow σ δ m 0| ≤ 2 * M ^ m := fun i ↦ by
    have hent : |(bandedToeplitz n k σ δ σ ^ m) i i| ≤ M ^ m :=
      (Finset.single_le_sum (f := fun j ↦ |(bandedToeplitz n k σ δ σ ^ m) i j|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ i)).trans
        (abs_bandedToeplitz_pow_le σ δ m i)
    exact (abs_sub _ _).trans (by linarith)
  rw [Real.dist_eq, hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
  have hsum_le : |∑ i ∈ Sbdy, ((bandedToeplitz n k σ δ σ ^ m) i i - laurentPow σ δ m 0)| ≤ C := by
    calc |∑ i ∈ Sbdy, ((bandedToeplitz n k σ δ σ ^ m) i i - laurentPow σ δ m 0)|
        ≤ ∑ i ∈ Sbdy, |(bandedToeplitz n k σ δ σ ^ m) i i - laurentPow σ δ m 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Sbdy, (2 * M ^ m) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = (Sbdy.card : ℝ) * (2 * M ^ m) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ C := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_bdy) (by positivity)
  calc (1 / (n : ℝ)) *
        |∑ i ∈ Sbdy, ((bandedToeplitz n k σ δ σ ^ m) i i - laurentPow σ δ m 0)|
      ≤ (1 / (n : ℝ)) * C := mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ < ε := by
        have hlt : C / ε < (n : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
        rw [div_lt_iff₀ hε] at hlt
        rw [one_div, inv_mul_lt_iff₀ hn_pos]
        linarith

private lemma mean_eval_eigenvalues₀_poly {n k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (p : Polynomial ℝ) :
    (1 / (n : ℝ)) * ∑ h : Fin (Fintype.card (Fin n)),
        p.eval ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h) =
      ∑ d ∈ p.support, p.coeff d * ((1 / (n : ℝ)) * (bandedToeplitz n k σ δ σ ^ d).trace) := by
  set hT := isHermitian_bandedToeplitz_symm (n := n) σ δ
  have hsum_d : ∀ d : ℕ,
      ∑ h : Fin (Fintype.card (Fin n)), hT.eigenvalues₀ h ^ d =
        (bandedToeplitz n k σ δ σ ^ d).trace := fun d ↦ by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    have hreidx :
        ∑ h : Fin (Fintype.card (Fin n)), hT.eigenvalues₀ h ^ d =
          ∑ j : Fin n, hT.eigenvalues j ^ d := by
      refine Fintype.sum_equiv e _ _ fun h ↦ ?_
      simp [e, hT.eigenvalues_apply_equivOfCardEq]
    rw [hreidx]
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      (hT.trace_pow_eq_sum_eigenvalues_pow d).symm
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hp : ∑ x : Fin (Fintype.card (Fin n)),
      (1 / (n : ℝ)) * (p.coeff d * hT.eigenvalues₀ x ^ d) =
      p.coeff d * ((1 / (n : ℝ)) * ∑ x : Fin (Fintype.card (Fin n)), hT.eigenvalues₀ x ^ d) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hp, hsum_d d]

private lemma mean_integral_symbol_poly {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ) (p : Polynomial ℝ) :
    (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, p.eval (bandedToeplitzSymbol σ δ θ) =
      ∑ d ∈ p.support, p.coeff d *
        ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, bandedToeplitzSymbol σ δ θ ^ d) := by
  simp_rw [Polynomial.eval_eq_sum, Polynomial.sum_def]
  rw [intervalIntegral.integral_finsetSum]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [intervalIntegral.integral_const_mul]
    ring
  · intro d _
    have hc := continuous_bandedToeplitzSymbol σ δ
    exact (by fun_prop : Continuous fun θ : ℝ ↦
      p.coeff d * bandedToeplitzSymbol σ δ θ ^ d).intervalIntegrable _ _

/-- **Szegő's first limit theorem for banded symmetric Toeplitz matrices (eigenvalue side)**:
for every continuous `F : ℝ → ℝ`, the empirical eigenvalue averages
`(1 / n) ∑ h, F(λ_h(T_{(k)}^{(n)}))` converge to `(1 / π) ∫_0^π F(g(θ)) dθ` as `n → ∞`. -/
theorem tendsto_mean_eval_eigenvalues₀_bandedToeplitz {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ h : Fin (Fintype.card (Fin n)),
        F ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h))
      atTop (𝓝 ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, F (bandedToeplitzSymbol σ δ θ))) := by
  set M := |δ| + 2 * ∑ j : Fin k, |σ j|
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-M) M F hF.continuousOn
    (ε / 3) (by positivity)
  have htend_p :
      Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ h : Fin (Fintype.card (Fin n)),
          p.eval ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h))
        atTop
        (𝓝 ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, p.eval (bandedToeplitzSymbol σ δ θ))) := by
    simp_rw [mean_eval_eigenvalues₀_poly, mean_integral_symbol_poly]
    exact tendsto_finsetSum _ fun d _ ↦
      tendsto_const_nhds.mul (tendsto_mean_trace_bandedToeplitz_pow σ δ d)
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend_p (ε / 3) (by positivity)
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 :
      |(1 / (n : ℝ)) * ∑ h : Fin (Fintype.card (Fin n)),
          F ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h) -
        (1 / (n : ℝ)) * ∑ h : Fin (Fintype.card (Fin n)),
          p.eval ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h)| ≤ ε / 3 := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (n : ℝ))]
    have hsum_bd :
        |∑ h : Fin (Fintype.card (Fin n)),
          (F ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h) -
            p.eval ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h))| ≤
          (n : ℝ) * (ε / 3) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ h : Fin (Fintype.card (Fin n)),
          |F ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h) -
            p.eval ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h)| ≤ ε / 3 := by
        intro h
        let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
        have hmem : (isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h ∈
            Set.Icc (-M) M := by
          rw [Set.mem_Icc, ← abs_le,
            ← (isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues_apply_equivOfCardEq h]
          exact abs_eigenvalues_bandedToeplitz_le σ δ (e h)
        rw [abs_sub_comm]
        exact (hp _ hmem).le
      calc ∑ h : Fin (Fintype.card (Fin n)),
            |F ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h) -
              p.eval ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h)|
          ≤ ∑ _h : Fin (Fintype.card (Fin n)), (ε / 3) :=
            Finset.sum_le_sum fun h _ ↦ hterm h
        _ = (n : ℝ) * (ε / 3) := by simp
    calc (1 / (n : ℝ)) * _ ≤ (1 / (n : ℝ)) * ((n : ℝ) * (ε / 3)) :=
          mul_le_mul_of_nonneg_left hsum_bd (by positivity)
      _ = ε / 3 := by field_simp [hn_pos.ne']
  have h2 :
      |(1 / (n : ℝ)) * ∑ h : Fin (Fintype.card (Fin n)),
          p.eval ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h) -
        (1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, p.eval (bandedToeplitzSymbol σ δ θ)| < ε / 3 := by
    simpa only [Real.dist_eq] using hN₀ n hnN
  have h3 :
      |(1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, p.eval (bandedToeplitzSymbol σ δ θ)) -
        (1 / Real.pi) * (∫ θ in (0 : ℝ)..Real.pi, F (bandedToeplitzSymbol σ δ θ))| ≤ ε / 3 := by
    have hcont1 : Continuous (fun θ : ℝ ↦ p.eval (bandedToeplitzSymbol σ δ θ)) := by
      have hc := continuous_bandedToeplitzSymbol σ δ
      fun_prop
    have hcont2 : Continuous (fun θ : ℝ ↦ F (bandedToeplitzSymbol σ δ θ)) :=
      hF.comp (continuous_bandedToeplitzSymbol σ δ)
    rw [← mul_sub, ← intervalIntegral.integral_sub (hcont1.intervalIntegrable _ _)
      (hcont2.intervalIntegrable _ _), abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have hint_bd :
        |∫ θ in (0 : ℝ)..Real.pi,
          (p.eval (bandedToeplitzSymbol σ δ θ) - F (bandedToeplitzSymbol σ δ θ))| ≤
          Real.pi * (ε / 3) := by
      calc |∫ θ in (0 : ℝ)..Real.pi,
              (p.eval (bandedToeplitzSymbol σ δ θ) - F (bandedToeplitzSymbol σ δ θ))|
          ≤ ∫ θ in (0 : ℝ)..Real.pi,
              |p.eval (bandedToeplitzSymbol σ δ θ) - F (bandedToeplitzSymbol σ δ θ)| :=
            intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
        _ ≤ ∫ _θ in (0 : ℝ)..Real.pi, (ε / 3) := by
            refine intervalIntegral.integral_mono Real.pi_pos.le
              ((hcont1.sub hcont2).abs.intervalIntegrable _ _) intervalIntegrable_const fun θ ↦ ?_
            exact (hp _ (abs_le.mp (abs_bandedToeplitzSymbol_le σ δ θ))).le
        _ = Real.pi * (ε / 3) := by
            rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    calc (1 / Real.pi) * _ ≤ (1 / Real.pi) * (Real.pi * (ε / 3)) :=
          mul_le_mul_of_nonneg_left hint_bd (by positivity)
      _ = ε / 3 := by field_simp [Real.pi_ne_zero]
  rw [Real.dist_eq]
  have htri : ∀ a b c d : ℝ, |a - b| ≤ ε / 3 → |b - c| < ε / 3 → |c - d| ≤ ε / 3 → |a - d| < ε :=
    fun a b c d hab hbc hcd ↦ by
      have : a - d = (a - b) + (b - c) + (c - d) := by ring
      rw [this]
      calc |(a - b) + (b - c) + (c - d)| ≤ |(a - b) + (b - c)| + |c - d| := abs_add_le _ _
        _ ≤ (|a - b| + |b - c|) + |c - d| := by gcongr; exact abs_add_le _ _
        _ < ε := by linarith
  exact htri _ _ _ _ h1 h2 h3

/-- **Szegő sample-grid convergence**: for every continuous `F : ℝ → ℝ`, the symbol sample averages
`(1 / n) ∑_{h=1}^n F(g(h π / (n + 2)))` converge to `(1 / π) ∫_0^π F(g(θ)) dθ` as `n → ∞`. -/
theorem tendsto_mean_symbol_grid {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦ (1 / (n : ℝ)) * ∑ h : Fin n,
        F (bandedToeplitzSymbol σ δ (((h.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 2))))
      atTop (𝓝 ((1 / Real.pi) * ∫ θ in (0 : ℝ)..Real.pi, F (bandedToeplitzSymbol σ δ θ))) := by
  let φ : ℝ → ℝ := fun θ ↦ F (bandedToeplitzSymbol σ δ θ)
  have hφ_cont : Continuous φ := hF.comp (continuous_bandedToeplitzSymbol σ δ)
  have hφ_uc : UniformContinuousOn φ (Set.Icc 0 Real.pi) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hφ_cont.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
    Metric.uniformContinuousOn_iff.mp hφ_uc (ε / 2) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / δ₀)
  refine ⟨max 1 N₀, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left 1 N₀) hn
  have hnN : N₀ ≤ n := le_trans (le_max_right 1 N₀) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have hstep_lt : 2 * Real.pi / (n : ℝ) < δ₀ := by
    have hgt : 2 * Real.pi / δ₀ < n := lt_of_lt_of_le hN₀ (by exact_mod_cast hnN)
    rw [div_lt_iff₀ hδ₀_pos] at hgt
    rw [div_lt_iff₀ hn_pos]
    linarith
  let a : ℕ → ℝ := fun j ↦ (j : ℝ) * Real.pi / (n : ℝ)
  let θ : Fin n → ℝ := fun h ↦ ((h.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 2)
  have hint_split :
      ∫ t in (0 : ℝ)..Real.pi, φ t = ∑ h : Fin n, ∫ t in (a h.val)..(a (h.val + 1)), φ t := by
    have ha0 : a 0 = 0 := by simp [a]
    have han : a n = Real.pi := by dsimp [a]; field_simp [hn_pos.ne']
    rw [← ha0, ← han, ← intervalIntegral.sum_integral_adjacent_intervals
      (fun j _ ↦ hφ_cont.intervalIntegrable _ _)]
    rw [← Fin.sum_univ_eq_sum_range (fun j ↦ ∫ t in (a j)..(a (j + 1)), φ t)]
  have hsum_pt :
      (1 / (n : ℝ)) * ∑ h : Fin n, φ (θ h) =
        (1 / Real.pi) * ∑ h : Fin n, ∫ t in (a h.val)..(a (h.val + 1)), φ (θ h) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [intervalIntegral.integral_const, smul_eq_mul]
    have hdiff : a (h.val + 1) - a h.val = Real.pi / (n : ℝ) := by
      dsimp [a]; push_cast; ring
    rw [hdiff]
    field_simp [Real.pi_ne_zero, hn_pos.ne']
  have hdiff_eq :
      (1 / (n : ℝ)) * ∑ h : Fin n, φ (θ h) - (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, φ t =
        (1 / Real.pi) * ∑ h : Fin n, ∫ t in (a h.val)..(a (h.val + 1)), (φ (θ h) - φ t) := by
    rw [hsum_pt, hint_split, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    exact (intervalIntegral.integral_sub intervalIntegrable_const
      (hφ_cont.intervalIntegrable _ _)).symm
  have hsub_bd : ∀ h : Fin n,
      |∫ t in (a h.val)..(a (h.val + 1)), (φ (θ h) - φ t)| ≤ (Real.pi / (n : ℝ)) * (ε / 2) := by
    intro h
    have hab : a h.val ≤ a (h.val + 1) := by
      dsimp [a]
      gcongr
      exact_mod_cast Nat.le_succ h.val
    have hθ_mem : θ h ∈ Set.Icc 0 Real.pi := by
      refine ⟨by dsimp [θ]; positivity, ?_⟩
      dsimp [θ]
      rw [div_le_iff₀ (by positivity)]
      have hle : ((h.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.isLt
      nlinarith [Real.pi_pos]
    have hdist_end : ∀ t ∈ Set.Icc (a h.val) (a (h.val + 1)),
        t ∈ Set.Icc 0 Real.pi ∧ dist (θ h) t < δ₀ := fun t ht ↦ by
      have ha0 : 0 ≤ a h.val := by dsimp [a]; positivity
      have hb_pi : a (h.val + 1) ≤ Real.pi := by
        dsimp [a]
        rw [div_le_iff₀ hn_pos]
        have hle : ((h.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.isLt
        nlinarith [Real.pi_pos]
      have ht_mem : t ∈ Set.Icc 0 Real.pi := ⟨ha0.trans ht.1, ht.2.trans hb_pi⟩
      have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h_a : |a h.val - θ h| ≤ 2 * Real.pi / (n : ℝ) := by
        have hnum : a h.val - θ h =
            Real.pi * (2 * (h.val : ℝ) - n) / ((n : ℝ) * ((n : ℝ) + 2)) := by
          dsimp [a, θ]; push_cast; field_simp; ring
        rw [hnum, abs_div, abs_of_pos (mul_pos hn_pos hn2_pos), abs_mul,
          abs_of_pos Real.pi_pos]
        have hbn : |2 * (h.val : ℝ) - n| ≤ (n : ℝ) := by
          rw [abs_le]
          have hle : (h.val : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.isLt.le
          constructor <;> linarith
        have hle1 : Real.pi * |2 * (h.val : ℝ) - n| ≤ Real.pi * n :=
          mul_le_mul_of_nonneg_left hbn Real.pi_pos.le
        have hle2 : Real.pi * n / ((n : ℝ) * ((n : ℝ) + 2)) ≤ 2 * Real.pi / (n : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hn_pos hn2_pos) hn_pos]
          have hnn : (n : ℝ) * (n : ℝ) ≤ 2 * ((n : ℝ) * ((n : ℝ) + 2)) := by
            nlinarith [hn_pos]
          calc Real.pi * (n : ℝ) * (n : ℝ) = Real.pi * ((n : ℝ) * (n : ℝ)) := by ring
            _ ≤ Real.pi * (2 * ((n : ℝ) * ((n : ℝ) + 2))) :=
                mul_le_mul_of_nonneg_left hnn Real.pi_pos.le
            _ = 2 * Real.pi * ((n : ℝ) * ((n : ℝ) + 2)) := by ring
        exact (div_le_div_of_nonneg_right hle1 (mul_pos hn_pos hn2_pos).le).trans hle2
      have h_b : |a (h.val + 1) - θ h| ≤ 2 * Real.pi / (n : ℝ) := by
        have hnum : a (h.val + 1) - θ h =
            2 * ((h.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) * ((n : ℝ) + 2)) := by
          dsimp [a, θ]; push_cast; field_simp; ring
        rw [hnum, abs_of_nonneg (by positivity)]
        have hle : ((h.val + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h.isLt
        have hle1 : 2 * ((h.val + 1 : ℕ) : ℝ) * Real.pi ≤ 2 * (n : ℝ) * Real.pi := by
          gcongr
        have hle2 : 2 * (n : ℝ) * Real.pi / ((n : ℝ) * ((n : ℝ) + 2)) ≤ 2 * Real.pi / (n : ℝ) := by
          rw [div_le_div_iff₀ (mul_pos hn_pos hn2_pos) hn_pos]
          nlinarith [Real.pi_pos]
        exact (div_le_div_of_nonneg_right hle1 (mul_pos hn_pos hn2_pos).le).trans hle2
      have ht_bd : |θ h - t| ≤ 2 * Real.pi / (n : ℝ) := by
        rw [abs_sub_comm, abs_le]
        rw [abs_le] at h_a h_b
        constructor <;> linarith [ht.1, ht.2]
      exact ⟨ht_mem, lt_of_le_of_lt (by simpa [Real.dist_eq] using ht_bd) hstep_lt⟩
    calc |∫ t in (a h.val)..(a (h.val + 1)), (φ (θ h) - φ t)|
        ≤ ∫ t in (a h.val)..(a (h.val + 1)), |φ (θ h) - φ t| :=
          intervalIntegral.abs_integral_le_integral_abs hab
      _ ≤ ∫ _t in (a h.val)..(a (h.val + 1)), (ε / 2) := by
          refine intervalIntegral.integral_mono_on hab ?_ intervalIntegrable_const fun t ht ↦ ?_
          · exact ((continuous_const.sub hφ_cont).abs).intervalIntegrable _ _
          · have hdt := hdist_end t ht
            have hlt := hδ₀ (θ h) hθ_mem t hdt.1 hdt.2
            rw [Real.dist_eq] at hlt
            exact hlt.le
      _ = (Real.pi / (n : ℝ)) * (ε / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          have hdiff : a (h.val + 1) - a h.val = Real.pi / (n : ℝ) := by
            dsimp [a]; push_cast; ring
          rw [hdiff]
  rw [Real.dist_eq]
  change |(1 / (n : ℝ)) * ∑ h : Fin n, φ (θ h) -
    (1 / Real.pi) * ∫ t in (0 : ℝ)..Real.pi, φ t| < ε
  rw [hdiff_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
  calc (1 / Real.pi) * |∑ h : Fin n, ∫ t in (a h.val)..(a (h.val + 1)), (φ (θ h) - φ t)|
      ≤ (1 / Real.pi) * ∑ h : Fin n, |∫ t in (a h.val)..(a (h.val + 1)), (φ (θ h) - φ t)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (1 / Real.pi) * ∑ _h : Fin n, ((Real.pi / (n : ℝ)) * (ε / 2)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun h _ ↦ hsub_bd h) (by positivity)
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [Real.pi_ne_zero, hn_pos.ne']
    _ < ε := by linarith

/-- **Szegő's equidistribution corollary**: for every continuous `F : ℝ → ℝ`, the difference between
the empirical eigenvalue average of `T_{(k)}^{(n)}` and the symbol grid average converges to `0`
as `n → ∞`. -/
theorem tendsto_mean_eval_eigenvalues₀_sub_symbol_grid {k : ℕ} (σ : Fin k → ℝ) (δ : ℝ)
    {F : ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun n : ℕ ↦
        (1 / (n : ℝ)) * ∑ h : Fin (Fintype.card (Fin n)),
            F ((isHermitian_bandedToeplitz_symm (n := n) σ δ).eigenvalues₀ h) -
          (1 / (n : ℝ)) * ∑ h : Fin n,
            F (bandedToeplitzSymbol σ δ (((h.val + 1 : ℕ) : ℝ) * Real.pi / ((n : ℝ) + 2))))
      atTop (𝓝 0) := by
  simpa only [sub_self] using
    (tendsto_mean_eval_eigenvalues₀_bandedToeplitz σ δ hF).sub
      (tendsto_mean_symbol_grid σ δ hF)

end SzegoLimit

end Matrix

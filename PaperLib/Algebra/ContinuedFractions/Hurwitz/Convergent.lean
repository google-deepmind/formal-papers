module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Basic

import Mathlib.Algebra.ContinuedFractions.Translations

/-!
# Convergents, Denominator Growth, and Convergence of Hurwitz Continued Fractions

Convergent matrices, Euler–Cassini identities, Hurwitz's (1887) strict denominator growth,
complete-quotient Möbius reconstruction, direct continued-fraction evaluation, quadratic error
estimates, convergence, and remainder product identities for Hurwitz continued fractions
(`HurwitzContFract`), built on `GenContFract.continuantMatrix` and
`HurwitzContFract.{round,rem,digit}`.

## Main declarations
1. **Prefix continuants**: `prefixMatrix`, `prefix{Num,PrevNum,Den,PrevDen}`, recurrences,
   `prefixDen_mul_prefixPrevNum_sub`, `isCoprime_prefixNum_prefixDen`.
2. **Convergent sequences**: `convMatrix`, `conv{Num,PrevNum,Den,PrevDen}`, `convergent`,
   `prefixMatrix` bridge on `square`, `ℤ[i]`-shifts, `convDen_mul_convPrevNum_sub`.
3. **Hurwitz (1887) growth**: `convDen_ne_zero`, `norm_convPrevDen_lt_norm_convDen`,
   `norm_convDen_lt_succ`, `norm_convDen_sq_lt_succ`, `natCast_succ_le_norm_convDen`,
   `strictMono_norm_convDen_of_not_isGaussianRational`,
   `tendsto_norm_convDen_atTop_of_not_isGaussianRational`.
4. **Möbius reconstruction**: `mul_convDen_add_convPrevDen_mul_rem`,
   `eq_convNum_mul_inv_rem_add_div`, `eq_convergent_of_rem_eq_zero`, `sub_convergent_eq`.
5. **Direct evaluation**: `cfEvalTail`, `cfEval`, `convergent_eq_cfEval`,
   `convergent_eq_ofSimpList_convs`.
6. **Lemma 2.3 & products**: `kappa1Prime`, `kappa2Prime`, `completeQuotientConst`,
   `sInf_dist_inv_closure_square_closedBall`,
   `completeQuotientConst_mul_le_norm_inv_rem_add_denRatio`, `norm_sub_convergent_le`,
   `tendsto_convergent_of_not_isGaussianRational`, `prod_rem_eq_inv`,
   `sum_neg_log_norm_rem_sub_log_norm_convDen`.
7. **Nontrivial witnesses**: `convergent_{zero,one_third,two_fifths,sqrt_two_sub_one}_witness`.

## References

* Gerardo González Robert, *A Complex Borel-Bernstein Theorem*, arXiv:2104.05129 (2021) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace HurwitzContFract

open Complex Filter GenContFract Matrix

private lemma one_lt_sqrt_two : (1 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma two_le_norm_of_four_le_norm {a : GaussianInt} (h : 4 ≤ a.norm) :
    (2 : ℝ) ≤ ‖(a : ℂ)‖ := by
  have : (4 : ℝ) ≤ ‖(a : ℂ)‖ ^ 2 := by rw [norm_toComplex_sq_eq_norm]; exact_mod_cast h
  nlinarith [norm_nonneg (a : ℂ)]

private lemma mul_simpStepMatrix_entries (M : Matrix (Fin 2) (Fin 2) GaussianInt)
    (b : GaussianInt) :
    (M * simpStepMatrix b) 0 0 = b * M 0 0 + M 0 1 ∧ (M * simpStepMatrix b) 0 1 = M 0 0 ∧
      (M * simpStepMatrix b) 1 0 = b * M 1 0 + M 1 1 ∧ (M * simpStepMatrix b) 1 1 = M 1 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

private lemma mulVec_pair (M : Matrix (Fin 2) (Fin 2) GaussianInt) (b : GaussianInt) :
    M *ᵥ ![b, 1] = ![b * M 0 0 + M 0 1, b * M 1 0 + M 1 1] := funext fun i ↦ by
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_comm]

private lemma cassini_of_det {M : Matrix (Fin 2) (Fin 2) GaussianInt} {n : ℕ}
    (hdet : M.det = (-1 : GaussianInt) ^ (n + 1)) :
    M 1 0 * M 0 1 - M 1 1 * M 0 0 = (-1 : GaussianInt) ^ n := by
  rw [Matrix.det_fin_two, pow_succ] at hdet; linear_combination -hdet

private lemma isCoprime_of_cassini {p p' q q' : GaussianInt} {n : ℕ}
    (hcas : q * p' - q' * p = (-1 : GaussianInt) ^ n) : IsCoprime p q :=
  ⟨-((-1 : GaussianInt) ^ n * q'), (-1 : GaussianInt) ^ n * p', by
    have hunit : ((-1 : GaussianInt) ^ n) * ((-1 : GaussianInt) ^ n) = 1 := by rw [← mul_pow]; simp
    linear_combination (-1 : GaussianInt) ^ n * hcas + hunit⟩

private lemma list_ofFn_snoc {α : Type*} {n : ℕ} (a : Fin n → α) (b : α) :
    List.ofFn (Fin.snoc a b) = List.ofFn a ++ [b] := by
  refine List.ext_getElem (by simp) fun i h₁ _ ↦ ?_
  have hi_lt : i < n + 1 := by simpa using h₁
  rw [List.getElem_ofFn]
  by_cases hi : i < n
  · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn,
      show (⟨i, hi_lt⟩ : Fin (n + 1)) = Fin.castSucc ⟨i, hi⟩ from rfl, Fin.snoc_castSucc]
  · obtain rfl : i = n := by omega
    rw [List.getElem_append_right (by simp)]
    simp [show (⟨i, hi_lt⟩ : Fin (i + 1)) = Fin.last i from rfl]

/-! ### Prefix continuant matrices and finite-prefix convergents -/

/-- Transfer matrix $M([0, a_0, \dots, a_{n-1}]) \in M_2(\mathbb{Z}[i])$ for a finite prefix of
positive-index Hurwitz digits `a : Fin n → GaussianInt`. -/
def prefixMatrix (n : ℕ) (a : Fin n → GaussianInt) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  continuantMatrix (0 :: List.ofFn a)

/-- Numerator $p_n(a)$ of `prefixMatrix n a`. -/
def prefixNum (n : ℕ) (a : Fin n → GaussianInt) : GaussianInt := prefixMatrix n a 0 0

/-- Previous numerator $p_{n-1}(a)$ of `prefixMatrix n a`. -/
def prefixPrevNum (n : ℕ) (a : Fin n → GaussianInt) : GaussianInt := prefixMatrix n a 0 1

/-- Denominator $q_n(a)$ of `prefixMatrix n a`. -/
def prefixDen (n : ℕ) (a : Fin n → GaussianInt) : GaussianInt := prefixMatrix n a 1 0

/-- Previous denominator $q_{n-1}(a)$ of `prefixMatrix n a`. -/
def prefixPrevDen (n : ℕ) (a : Fin n → GaussianInt) : GaussianInt := prefixMatrix n a 1 1

theorem prefixMatrix_def (n : ℕ) (a : Fin n → GaussianInt) :
    prefixMatrix n a = continuantMatrix (0 :: List.ofFn a) := rfl

theorem prefixNum_def (n : ℕ) (a : Fin n → GaussianInt) :
    prefixNum n a = prefixMatrix n a 0 0 := rfl

theorem prefixPrevNum_def (n : ℕ) (a : Fin n → GaussianInt) :
    prefixPrevNum n a = prefixMatrix n a 0 1 := rfl

theorem prefixDen_def (n : ℕ) (a : Fin n → GaussianInt) :
    prefixDen n a = prefixMatrix n a 1 0 := rfl

theorem prefixPrevDen_def (n : ℕ) (a : Fin n → GaussianInt) :
    prefixPrevDen n a = prefixMatrix n a 1 1 := rfl

theorem prefixMatrix_zero (a : Fin 0 → GaussianInt) : prefixMatrix 0 a = simpStepMatrix 0 := by
  simp [prefixMatrix_def]

@[simp, grind =] theorem prefixNum_zero (a : Fin 0 → GaussianInt) : prefixNum 0 a = 0 := by
  rw [prefixNum_def, prefixMatrix_zero, simpStepMatrix_zero_zero]

@[simp, grind =] theorem prefixPrevNum_zero (a : Fin 0 → GaussianInt) : prefixPrevNum 0 a = 1 := by
  rw [prefixPrevNum_def, prefixMatrix_zero, simpStepMatrix_zero_one]

@[simp, grind =] theorem prefixDen_zero (a : Fin 0 → GaussianInt) : prefixDen 0 a = 1 := by
  rw [prefixDen_def, prefixMatrix_zero, simpStepMatrix_one_zero]

@[simp, grind =] theorem prefixPrevDen_zero (a : Fin 0 → GaussianInt) : prefixPrevDen 0 a = 0 := by
  rw [prefixPrevDen_def, prefixMatrix_zero, simpStepMatrix_one_one]

theorem prefixMatrix_one (a : Fin 1 → GaussianInt) :
    prefixMatrix 1 a = simpStepMatrix 0 * simpStepMatrix (a 0) := by simp [prefixMatrix_def]

@[simp, grind =] theorem prefixNum_one (a : Fin 1 → GaussianInt) : prefixNum 1 a = 1 := by
  rw [prefixNum_def, prefixMatrix_one, (mul_simpStepMatrix_entries _ _).1]; simp

@[simp, grind =] theorem prefixPrevNum_one (a : Fin 1 → GaussianInt) : prefixPrevNum 1 a = 0 := by
  rw [prefixPrevNum_def, prefixMatrix_one, (mul_simpStepMatrix_entries _ _).2.1]; simp

@[simp, grind =] theorem prefixDen_one (a : Fin 1 → GaussianInt) : prefixDen 1 a = a 0 := by
  rw [prefixDen_def, prefixMatrix_one, (mul_simpStepMatrix_entries _ _).2.2.1]; simp

@[simp, grind =] theorem prefixPrevDen_one (a : Fin 1 → GaussianInt) : prefixPrevDen 1 a = 1 := by
  rw [prefixPrevDen_def, prefixMatrix_one, (mul_simpStepMatrix_entries _ _).2.2.2]; simp

/-- Right-append recurrence `prefixMatrix (n + 1) (Fin.snoc a b) = prefixMatrix n a * S(b)`. -/
theorem prefixMatrix_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixMatrix (n + 1) (Fin.snoc a b) = prefixMatrix n a * simpStepMatrix b := by
  rw [prefixMatrix_def, prefixMatrix_def, list_ofFn_snoc, ← List.cons_append,
    continuantMatrix_append, continuantMatrix_singleton]

theorem prefixNum_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixNum (n + 1) (Fin.snoc a b) = b * prefixNum n a + prefixPrevNum n a := by
  rw [prefixNum_def, prefixMatrix_snoc]; exact (mul_simpStepMatrix_entries _ _).1

@[simp, grind =] theorem prefixPrevNum_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixPrevNum (n + 1) (Fin.snoc a b) = prefixNum n a := by
  rw [prefixPrevNum_def, prefixMatrix_snoc]; exact (mul_simpStepMatrix_entries _ _).2.1

theorem prefixDen_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixDen (n + 1) (Fin.snoc a b) = b * prefixDen n a + prefixPrevDen n a := by
  rw [prefixDen_def, prefixMatrix_snoc]; exact (mul_simpStepMatrix_entries _ _).2.2.1

@[simp, grind =] theorem prefixPrevDen_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixPrevDen (n + 1) (Fin.snoc a b) = prefixDen n a := by
  rw [prefixPrevDen_def, prefixMatrix_snoc]; exact (mul_simpStepMatrix_entries _ _).2.2.2

/-- Matrix-vector recurrence for `prefixMatrix`. -/
theorem prefixMatrix_mulVec {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixMatrix n a *ᵥ ![b, 1] =
      ![prefixNum (n + 1) (Fin.snoc a b), prefixDen (n + 1) (Fin.snoc a b)] := by
  rw [mulVec_pair, prefixNum_snoc, prefixDen_snoc]; rfl

/-- Determinant formula: `det (prefixMatrix n a) = (-1) ^ (n + 1)`. -/
@[simp] theorem det_prefixMatrix (n : ℕ) (a : Fin n → GaussianInt) :
    (prefixMatrix n a).det = (-1 : GaussianInt) ^ (n + 1) := by
  rw [prefixMatrix_def, det_continuantMatrix, List.length_cons, List.length_ofFn]

/-- **Cassini determinant identity for finite prefixes**: `qₙ pₙ₋₁ - qₙ₋₁ pₙ = (-1)ⁿ`. -/
theorem prefixDen_mul_prefixPrevNum_sub (n : ℕ) (a : Fin n → GaussianInt) :
    prefixDen n a * prefixPrevNum n a - prefixPrevDen n a * prefixNum n a =
      (-1 : GaussianInt) ^ n := cassini_of_det (det_prefixMatrix n a)

/-- Finite-prefix numerator and denominator are Bézout-coprime in `ℤ[i]`. -/
theorem isCoprime_prefixNum_prefixDen (n : ℕ) (a : Fin n → GaussianInt) :
    IsCoprime (prefixNum n a) (prefixDen n a) :=
  isCoprime_of_cassini (prefixDen_mul_prefixPrevNum_sub n a)

/-! ### Convergent matrices and sequences for `z : ℂ` -/

/-- Transfer matrix $M([a_0(z), \dots, a_n(z)]) \in M_2(\mathbb{Z}[i])$ of the first `n + 1`
Hurwitz digits of `z : ℂ`. -/
noncomputable def convMatrix (z : ℂ) (n : ℕ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  continuantMatrix (List.ofFn fun i : Fin (n + 1) ↦ digit z i.val)

/-- The `n`-th convergent numerator $p_n(z) \in \mathbb{Z}[i]$. -/
noncomputable def convNum (z : ℂ) (n : ℕ) : GaussianInt := convMatrix z n 0 0

/-- Previous convergent numerator $p_{n-1}(z) \in \mathbb{Z}[i]$ ($p_{-1}(z) = 1$). -/
noncomputable def convPrevNum (z : ℂ) (n : ℕ) : GaussianInt := convMatrix z n 0 1

/-- The `n`-th convergent denominator $q_n(z) \in \mathbb{Z}[i]$. -/
noncomputable def convDen (z : ℂ) (n : ℕ) : GaussianInt := convMatrix z n 1 0

/-- Previous convergent denominator $q_{n-1}(z) \in \mathbb{Z}[i]$ ($q_{-1}(z) = 0$). -/
noncomputable def convPrevDen (z : ℂ) (n : ℕ) : GaussianInt := convMatrix z n 1 1

/-- The `n`-th Hurwitz convergent $p_n(z) / q_n(z) \in \mathbb{C}$. -/
noncomputable def convergent (z : ℂ) (n : ℕ) : ℂ := (convNum z n : ℂ) / (convDen z n : ℂ)

theorem convMatrix_def (z : ℂ) (n : ℕ) :
    convMatrix z n = continuantMatrix (List.ofFn fun i : Fin (n + 1) ↦ digit z i.val) := rfl

theorem convNum_def (z : ℂ) (n : ℕ) : convNum z n = convMatrix z n 0 0 := rfl

theorem convPrevNum_def (z : ℂ) (n : ℕ) : convPrevNum z n = convMatrix z n 0 1 := rfl

theorem convDen_def (z : ℂ) (n : ℕ) : convDen z n = convMatrix z n 1 0 := rfl

theorem convPrevDen_def (z : ℂ) (n : ℕ) : convPrevDen z n = convMatrix z n 1 1 := rfl

theorem convergent_def (z : ℂ) (n : ℕ) :
    convergent z n = (convNum z n : ℂ) / (convDen z n : ℂ) := rfl

theorem convMatrix_zero (z : ℂ) : convMatrix z 0 = simpStepMatrix (digit z 0) := by
  simp [convMatrix_def]

theorem convNum_zero (z : ℂ) : convNum z 0 = digit z 0 := by
  rw [convNum_def, convMatrix_zero, simpStepMatrix_zero_zero]

@[simp, grind =] theorem convPrevNum_zero (z : ℂ) : convPrevNum z 0 = 1 := by
  rw [convPrevNum_def, convMatrix_zero, simpStepMatrix_zero_one]

@[simp, grind =] theorem convDen_zero (z : ℂ) : convDen z 0 = 1 := by
  rw [convDen_def, convMatrix_zero, simpStepMatrix_one_zero]

@[simp, grind =] theorem convPrevDen_zero (z : ℂ) : convPrevDen z 0 = 0 := by
  rw [convPrevDen_def, convMatrix_zero, simpStepMatrix_one_one]

theorem convergent_zero (z : ℂ) : convergent z 0 = (digit z 0 : ℂ) := by
  rw [convergent_def, convNum_zero, convDen_zero, GaussianInt.toComplex_one, div_one]

/-- Multiplicative step recurrence `convMatrix z (n + 1) = convMatrix z n * S(aₙ₊₁)`. -/
theorem convMatrix_succ (z : ℂ) (n : ℕ) :
    convMatrix z (n + 1) = convMatrix z n * simpStepMatrix (digit z (n + 1)) := by
  have hsnoc : (fun i : Fin (n + 2) ↦ digit z i.val) =
      Fin.snoc (fun i : Fin (n + 1) ↦ digit z i.val) (digit z (n + 1)) :=
    funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc]) i
  rw [convMatrix_def, convMatrix_def, hsnoc, list_ofFn_snoc, continuantMatrix_append,
    continuantMatrix_singleton]

theorem convNum_succ (z : ℂ) (n : ℕ) :
    convNum z (n + 1) = digit z (n + 1) * convNum z n + convPrevNum z n := by
  rw [convNum_def, convMatrix_succ]; exact (mul_simpStepMatrix_entries _ _).1

@[simp, grind =] theorem convPrevNum_succ (z : ℂ) (n : ℕ) :
    convPrevNum z (n + 1) = convNum z n := by
  rw [convPrevNum_def, convMatrix_succ]; exact (mul_simpStepMatrix_entries _ _).2.1

theorem convDen_succ (z : ℂ) (n : ℕ) :
    convDen z (n + 1) = digit z (n + 1) * convDen z n + convPrevDen z n := by
  rw [convDen_def, convMatrix_succ]; exact (mul_simpStepMatrix_entries _ _).2.2.1

@[simp, grind =] theorem convPrevDen_succ (z : ℂ) (n : ℕ) :
    convPrevDen z (n + 1) = convDen z n := by
  rw [convPrevDen_def, convMatrix_succ]; exact (mul_simpStepMatrix_entries _ _).2.2.2

/-- Matrix-vector recurrence `convMatrix z n *ᵥ ![aₙ₊₁, 1] = ![pₙ₊₁, qₙ₊₁]`. -/
theorem convMatrix_mulVec (z : ℂ) (n : ℕ) :
    convMatrix z n *ᵥ ![digit z (n + 1), 1] = ![convNum z (n + 1), convDen z (n + 1)] := by
  rw [mulVec_pair, convNum_succ, convDen_succ]; rfl

/-- On `square`, `convMatrix z n` agrees with `prefixMatrix n` of the positive-index digits. -/
theorem convMatrix_eq_prefixMatrix {z : ℂ} (hz : z ∈ square) (n : ℕ) :
    convMatrix z n = prefixMatrix n (fun i : Fin n ↦ digit z (i.val + 1)) := by
  rw [convMatrix_def, prefixMatrix_def, List.ofFn_succ]
  simp only [Fin.val_zero, Fin.val_succ, mem_square_iff_round_eq_zero.mp hz, digit_zero]

theorem convNum_eq_prefixNum {z : ℂ} (hz : z ∈ square) (n : ℕ) :
    convNum z n = prefixNum n (fun i : Fin n ↦ digit z (i.val + 1)) := by
  rw [convNum_def, convMatrix_eq_prefixMatrix hz, ← prefixNum_def]

theorem convPrevNum_eq_prefixPrevNum {z : ℂ} (hz : z ∈ square) (n : ℕ) :
    convPrevNum z n = prefixPrevNum n (fun i : Fin n ↦ digit z (i.val + 1)) := by
  rw [convPrevNum_def, convMatrix_eq_prefixMatrix hz, ← prefixPrevNum_def]

theorem convDen_eq_prefixDen {z : ℂ} (hz : z ∈ square) (n : ℕ) :
    convDen z n = prefixDen n (fun i : Fin n ↦ digit z (i.val + 1)) := by
  rw [convDen_def, convMatrix_eq_prefixMatrix hz, ← prefixDen_def]

theorem convPrevDen_eq_prefixPrevDen {z : ℂ} (hz : z ∈ square) (n : ℕ) :
    convPrevDen z n = prefixPrevDen n (fun i : Fin n ↦ digit z (i.val + 1)) := by
  rw [convPrevDen_def, convMatrix_eq_prefixMatrix hz, ← prefixPrevDen_def]

private def shiftMatrix (a : GaussianInt) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => a | 1, 0 => 0 | 1, 1 => 1

private lemma shiftMatrix_mul_entries (a : GaussianInt) (M : Matrix (Fin 2) (Fin 2) GaussianInt) :
    (shiftMatrix a * M) 0 0 = M 0 0 + a * M 1 0 ∧ (shiftMatrix a * M) 0 1 = M 0 1 + a * M 1 1 ∧
      (shiftMatrix a * M) 1 0 = M 1 0 ∧ (shiftMatrix a * M) 1 1 = M 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shiftMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma convMatrix_add_gaussianInt (z : ℂ) (a : GaussianInt) :
    ∀ n : ℕ, convMatrix (z + (a : ℂ)) n = shiftMatrix a * convMatrix z n
  | 0 => by
    rw [convMatrix_zero, convMatrix_zero, digit_add_gaussianInt_zero]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [shiftMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  | n + 1 => by
    rw [convMatrix_succ, convMatrix_succ, digit_add_gaussianInt_succ,
      convMatrix_add_gaussianInt z a n, Matrix.mul_assoc]

/-- Translating `z` by a Gaussian integer preserves convergent denominators. -/
@[simp, grind =] theorem convDen_add_gaussianInt (z : ℂ) (a : GaussianInt) (n : ℕ) :
    convDen (z + (a : ℂ)) n = convDen z n := by
  rw [convDen_def, convMatrix_add_gaussianInt]; exact (shiftMatrix_mul_entries a _).2.2.1

/-- Translating `z` by a Gaussian integer preserves previous convergent denominators. -/
@[simp, grind =] theorem convPrevDen_add_gaussianInt (z : ℂ) (a : GaussianInt) (n : ℕ) :
    convPrevDen (z + (a : ℂ)) n = convPrevDen z n := by
  rw [convPrevDen_def, convMatrix_add_gaussianInt]; exact (shiftMatrix_mul_entries a _).2.2.2

/-- Translating `z` by `a : GaussianInt` shifts `convNum z n` by `a * convDen z n`. -/
theorem convNum_add_gaussianInt (z : ℂ) (a : GaussianInt) (n : ℕ) :
    convNum (z + (a : ℂ)) n = convNum z n + a * convDen z n := by
  rw [convNum_def, convMatrix_add_gaussianInt]; exact (shiftMatrix_mul_entries a _).1

/-- Translating `z` by `a : GaussianInt` shifts `convPrevNum z n` by `a * convPrevDen z n`. -/
theorem convPrevNum_add_gaussianInt (z : ℂ) (a : GaussianInt) (n : ℕ) :
    convPrevNum (z + (a : ℂ)) n = convPrevNum z n + a * convPrevDen z n := by
  rw [convPrevNum_def, convMatrix_add_gaussianInt]; exact (shiftMatrix_mul_entries a _).2.1

/-- Translating `z` by `a : GaussianInt` shifts `convergent z n` by `a` when `convDen z n ≠ 0`. -/
theorem convergent_add_gaussianInt {z : ℂ} {n : ℕ} (hq : convDen z n ≠ 0) (a : GaussianInt) :
    convergent (z + (a : ℂ)) n = convergent z n + (a : ℂ) := by
  have hqC : (convDen z n : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hq
  rw [convergent_def, convergent_def, convNum_add_gaussianInt, convDen_add_gaussianInt,
    GaussianInt.toComplex_add, GaussianInt.toComplex_mul, add_div, mul_div_cancel_right₀ _ hqC]

/-- Determinant formula: `det (convMatrix z n) = (-1) ^ (n + 1)`. -/
@[simp] theorem det_convMatrix (z : ℂ) (n : ℕ) :
    (convMatrix z n).det = (-1 : GaussianInt) ^ (n + 1) := by
  rw [convMatrix_def, det_continuantMatrix, List.length_ofFn]

/-- **Cassini determinant identity**: `qₙ pₙ₋₁ - qₙ₋₁ pₙ = (-1)ⁿ`. -/
theorem convDen_mul_convPrevNum_sub (z : ℂ) (n : ℕ) :
    convDen z n * convPrevNum z n - convPrevDen z n * convNum z n = (-1 : GaussianInt) ^ n :=
  cassini_of_det (det_convMatrix z n)

/-- Every convergent pair `(pₙ(z), qₙ(z))` is Bézout-coprime in `ℤ[i]`. -/
theorem isCoprime_convNum_convDen (z : ℂ) (n : ℕ) : IsCoprime (convNum z n) (convDen z n) :=
  isCoprime_of_cassini (convDen_mul_convPrevNum_sub z n)

/-! ### Hurwitz (1887) strict denominator growth -/

/-- Nonvanishing of `rem z n` propagates backward to all earlier indices `k ≤ n`. -/
theorem rem_ne_zero_of_le {z : ℂ} {k n : ℕ} (hkn : k ≤ n) (hn : rem z n ≠ 0) : rem z k ≠ 0 :=
  fun hk ↦ hn (rem_eq_zero_of_le hkn hk)

private lemma norm_ne_three (a : GaussianInt) : a.norm ≠ 3 := by
  rw [GaussianInt.norm_eq_sq_add_sq]; intro h
  have : -1 ≤ a.re := by nlinarith
  have : a.re ≤ 1 := by nlinarith
  have : -1 ≤ a.im := by nlinarith
  have : a.im ≤ 1 := by nlinarith
  interval_cases a.re <;> interval_cases a.im <;> norm_num at h

private lemma norm_inv_add_mul_sq {s c : ℂ} (hs : s ≠ 0) (hc : ‖c‖ ^ 2 = 2) :
    (‖s⁻¹ + c‖ ^ 2 - 1) * ‖s‖ ^ 2 = ‖s + star c‖ ^ 2 - 1 := by
  rw [show s⁻¹ + c = (1 + c * s) / s by field_simp [hs], norm_div, div_pow, sub_mul,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hs)), one_mul]
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im] at hc ⊢
  linear_combination (s.re ^ 2 + s.im ^ 2 - 1) * hc

private lemma norm_inv_add_le_one_iff {s c : ℂ} (hs : s ≠ 0) (hc : ‖c‖ ^ 2 = 2) :
    ‖s⁻¹ + c‖ ≤ 1 ↔ ‖s + star c‖ ≤ 1 := by
  have h := norm_inv_add_mul_sq hs hc; have hsp : 0 < ‖s‖ ^ 2 := pow_pos (norm_pos_iff.mpr hs) 2
  have hsq : ∀ x : ℂ, ‖x‖ ≤ 1 ↔ ‖x‖ ^ 2 ≤ 1 := fun x ↦
    ⟨fun hx ↦ by nlinarith [norm_nonneg x], fun hx ↦ by nlinarith [norm_nonneg x]⟩
  rw [hsq, hsq]; constructor <;> intro hx <;> nlinarith

private lemma one_le_norm_inv_sub_iff {w c : ℂ} (hw : w ≠ 0) (hc : ‖c‖ ^ 2 = 2) :
    1 ≤ ‖w⁻¹ - c‖ ↔ 1 ≤ ‖w - star c‖ := by
  have h := norm_inv_add_mul_sq hw (by simpa using hc : ‖-c‖ ^ 2 = 2)
  rw [← sub_eq_add_neg, star_neg, ← sub_eq_add_neg] at h
  have hwp : 0 < ‖w‖ ^ 2 := pow_pos (norm_pos_iff.mpr hw) 2
  have hsq : ∀ x : ℂ, 1 ≤ ‖x‖ ↔ 1 ≤ ‖x‖ ^ 2 := fun x ↦
    ⟨fun hx ↦ by nlinarith [norm_nonneg x], fun hx ↦ by nlinarith [norm_nonneg x]⟩
  rw [hsq, hsq]; constructor <;> intro hx <;> nlinarith

private lemma hurwitz_growth_invariant (z : ℂ) :
    ∀ n : ℕ, (∀ k < n, rem z k ≠ 0) →
      convDen z n ≠ 0 ∧ ‖(convPrevDen z n : ℂ)‖ < ‖(convDen z n : ℂ)‖ ∧
      (rem z n ≠ 0 → ∀ c : GaussianInt, c.norm = 2 →
        ‖(convPrevDen z n : ℂ) / (convDen z n : ℂ) + (c : ℂ)‖ ≤ 1 →
          1 ≤ ‖(rem z n)⁻¹ - (c : ℂ)‖)
  | 0, _ => by
    refine ⟨by simp, by simp [GaussianInt.toComplex_zero, GaussianInt.toComplex_one],
      fun _ c hc hle ↦ ?_⟩
    rw [convPrevDen_zero, convDen_zero, GaussianInt.toComplex_zero, GaussianInt.toComplex_one,
      zero_div, zero_add] at hle
    have : ‖(c : ℂ)‖ ^ 2 = 2 := by rw [norm_toComplex_sq_eq_norm, hc]; norm_num
    nlinarith [norm_nonneg (c : ℂ)]
  | n + 1, hprev => by
    have hn : rem z n ≠ 0 := hprev n (Nat.lt_succ_self n)
    obtain ⟨hq_ne, hq_lt, hcircle⟩ :=
      hurwitz_growth_invariant z n fun k hk ↦ hprev k (Nat.lt_trans hk (Nat.lt_succ_self n))
    have hqC_ne : (convDen z n : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hq_ne
    have hqC_pos : 0 < ‖(convDen z n : ℂ)‖ := norm_pos_iff.mpr hqC_ne
    set a : GaussianInt := digit z (n + 1); set ρ : ℂ := (convPrevDen z n : ℂ) / (convDen z n : ℂ)
    have hρ_lt : ‖ρ‖ < 1 := by dsimp only [ρ]; rwa [norm_div, div_lt_one hqC_pos]
    have hstep := inv_rem_eq_digit_add_rem hn; have ha_ge : 2 ≤ a.norm := two_le_norm_digit_succ hn
    have hs_gt : 1 < ‖(a : ℂ) + ρ‖ := by
      by_cases ha4 : 4 ≤ a.norm
      · have htri := norm_sub_le ((a : ℂ) + ρ) ρ; rw [add_sub_cancel_right] at htri
        linarith [two_le_norm_of_four_le_norm ha4]
      · have ha2 : a.norm = 2 := by have := norm_ne_three a; omega
        by_contra hle; push Not at hle; rw [add_comm] at hle
        have hlt : ‖(rem z n)⁻¹ - (a : ℂ)‖ < 1 := by
          rw [hstep, add_sub_cancel_left]
          exact norm_lt_one_of_mem_square (rem_mem_square z (n + 1))
        exact absurd (hcircle hn a ha2 hle) hlt.not_ge
    have hq1_eq : (convDen z (n + 1) : ℂ) = (convDen z n : ℂ) * ((a : ℂ) + ρ) := by
      rw [convDen_succ, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
      dsimp only [ρ]; field_simp [hqC_ne]; ring
    have hq1_lt : ‖(convPrevDen z (n + 1) : ℂ)‖ < ‖(convDen z (n + 1) : ℂ)‖ := by
      rw [convPrevDen_succ, hq1_eq, norm_mul]; exact lt_mul_of_one_lt_right hqC_pos hs_gt
    have hq1_ne : convDen z (n + 1) ≠ 0 := fun h0 ↦ by
      rw [h0, GaussianInt.toComplex_zero, norm_zero] at hq1_lt
      linarith [norm_nonneg (convPrevDen z (n + 1) : ℂ)]
    refine ⟨hq1_ne, hq1_lt, fun hn1 c hc hρ1 ↦ ?_⟩
    set s : ℂ := (a : ℂ) + ρ
    have hs_ne : s ≠ 0 := fun hs0 ↦ by rw [hs0, norm_zero] at hs_gt; linarith
    have hc_sq : ‖(c : ℂ)‖ ^ 2 = 2 := by rw [norm_toComplex_sq_eq_norm, hc]; norm_num
    rw [show (convPrevDen z (n + 1) : ℂ) / (convDen z (n + 1) : ℂ) = s⁻¹ by
      rw [convPrevDen_succ, hq1_eq]; field_simp [hqC_ne, hs_ne],
      norm_inv_add_le_one_iff hs_ne hc_sq] at hρ1
    set u : GaussianInt := a + star c
    have hu_eq : (u : ℂ) = (a : ℂ) + star (c : ℂ) := by
      rw [show u = a + star c from rfl, GaussianInt.toComplex_add, GaussianInt.toComplex_star]; rfl
    have hρu : ‖ρ + (u : ℂ)‖ ≤ 1 := by
      rwa [show ρ + (u : ℂ) = s + star (c : ℂ) by dsimp only [s]; rw [hu_eq]; ring]
    have hu_lt2 : ‖(u : ℂ)‖ < 2 := by
      have htri := norm_sub_le (ρ + (u : ℂ)) ρ; rw [add_sub_cancel_left] at htri; linarith
    have hun_lt4 : u.norm < 4 := by
      exact_mod_cast (show (u.norm : ℝ) < 4 by
        rw [← norm_toComplex_sq_eq_norm]; nlinarith [norm_nonneg (u : ℂ)])
    have hun_nn := GaussianInt.norm_nonneg u; have hun_ne3 := norm_ne_three u
    rw [one_le_norm_inv_sub_iff hn1 hc_sq,
      show rem z (n + 1) - star (c : ℂ) = (rem z n)⁻¹ - (u : ℂ) by rw [hstep, hu_eq]; ring]
    rcases (by omega : u.norm = 0 ∨ u.norm = 1 ∨ u.norm = 2) with h0 | h1 | h2
    · rw [GaussianInt.norm_eq_zero.mp h0, GaussianInt.toComplex_zero, sub_zero]
      exact one_lt_sqrt_two.le.trans
        (sqrt_two_le_norm_inv_of_mem_puncturedSquare ⟨rem_mem_square z n, hn⟩)
    · exact one_le_norm_inv_sub_unit_of_mem_puncturedSquare ⟨rem_mem_square z n, hn⟩
        ((Zsqrtd.norm_eq_one_iff' (d := -1) (by decide) u).mp h1)
    · exact hcircle hn u h2 hρu

/-- Before termination (`∀ k < n, rem z k ≠ 0`), `convDen z n ≠ 0`. -/
theorem convDen_ne_zero {z : ℂ} {n : ℕ} (h : ∀ k < n, rem z k ≠ 0) : convDen z n ≠ 0 :=
  (hurwitz_growth_invariant z n h).1

/-- Before termination (`∀ k < n, rem z k ≠ 0`), `‖qₙ₋₁‖ < ‖qₙ‖`. -/
theorem norm_convPrevDen_lt_norm_convDen {z : ℂ} {n : ℕ} (h : ∀ k < n, rem z k ≠ 0) :
    ‖(convPrevDen z n : ℂ)‖ < ‖(convDen z n : ℂ)‖ := (hurwitz_growth_invariant z n h).2.1

private lemma convDen_toComplex_ne_zero {z : ℂ} {n : ℕ} (h : ∀ k < n, rem z k ≠ 0) :
    (convDen z n : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr (convDen_ne_zero h)

private lemma norm_denRatio_lt_one {z : ℂ} {n : ℕ} (h : ∀ k < n, rem z k ≠ 0) :
    ‖(convPrevDen z n : ℂ) / (convDen z n : ℂ)‖ < 1 := by
  rw [norm_div, div_lt_one (norm_pos_iff.mpr (convDen_toComplex_ne_zero h))]
  exact norm_convPrevDen_lt_norm_convDen h

/-- **Hurwitz (1887) strict denominator growth**: whenever `rem z n ≠ 0`, `‖qₙ‖ < ‖qₙ₊₁‖`. -/
theorem norm_convDen_lt_succ {z : ℂ} {n : ℕ} (h : rem z n ≠ 0) :
    ‖(convDen z n : ℂ)‖ < ‖(convDen z (n + 1) : ℂ)‖ := by
  simpa [convPrevDen_succ] using norm_convPrevDen_lt_norm_convDen (z := z) (n := n + 1)
    fun k hk ↦ rem_ne_zero_of_le (Nat.le_of_lt_succ hk) h

/-- Strict algebraic-norm growth: whenever `rem z n ≠ 0`, `Nm(qₙ) < Nm(qₙ₊₁)`. -/
theorem norm_convDen_sq_lt_succ {z : ℂ} {n : ℕ} (h : rem z n ≠ 0) :
    (convDen z n).norm < (convDen z (n + 1)).norm := by
  have hlt := norm_convDen_lt_succ h
  exact_mod_cast (show ((convDen z n).norm : ℝ) < ((convDen z (n + 1)).norm : ℝ) by
    rw [← norm_toComplex_sq_eq_norm, ← norm_toComplex_sq_eq_norm]
    nlinarith [norm_nonneg (convDen z n : ℂ)])

/-- Linear lower bound `n + 1 ≤ Nm(qₙ)` whenever `∀ k < n, rem z k ≠ 0`. -/
theorem natCast_succ_le_norm_convDen {z : ℂ} :
    ∀ {n : ℕ}, (∀ k < n, rem z k ≠ 0) → (n + 1 : ℤ) ≤ (convDen z n).norm
  | 0, _ => by simp [Zsqrtd.norm_one]
  | n + 1, h => by
    have := natCast_succ_le_norm_convDen (z := z) fun k hk ↦
      h k (Nat.lt_trans hk (Nat.lt_succ_self n))
    have := norm_convDen_sq_lt_succ (h n (Nat.lt_succ_self n)); push_cast; omega

/-- Lower bound `1 ≤ ‖qₙ‖` whenever `∀ k < n, rem z k ≠ 0`. -/
theorem one_le_norm_convDen {z : ℂ} {n : ℕ} (h : ∀ k < n, rem z k ≠ 0) :
    1 ≤ ‖(convDen z n : ℂ)‖ := by
  have : (1 : ℝ) ≤ ‖(convDen z n : ℂ)‖ ^ 2 := by
    rw [norm_toComplex_sq_eq_norm]; have := natCast_succ_le_norm_convDen h
    exact_mod_cast (show (1 : ℤ) ≤ (convDen z n).norm by omega)
  nlinarith [norm_nonneg (convDen z n : ℂ)]

/-- Strict denominator growth for non-Gaussian-rational `z : ℂ`. -/
theorem norm_convDen_lt_succ_of_not_isGaussianRational {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) (n : ℕ) :
    ‖(convDen z n : ℂ)‖ < ‖(convDen z (n + 1) : ℂ)‖ :=
  norm_convDen_lt_succ (rem_ne_zero_of_not_isGaussianRational hz n)

/-- Strict monotonicity of `n ↦ ‖qₙ(z)‖` for non-Gaussian-rational `z : ℂ`. -/
theorem strictMono_norm_convDen_of_not_isGaussianRational {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) : StrictMono (fun n : ℕ ↦ ‖(convDen z n : ℂ)‖) :=
  strictMono_nat_of_lt_succ (norm_convDen_lt_succ_of_not_isGaussianRational hz)

/-- Divergence `‖qₙ(z)‖ → ∞` for every non-Gaussian-rational `z : ℂ`. -/
theorem tendsto_norm_convDen_atTop_of_not_isGaussianRational {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) :
    Tendsto (fun n : ℕ ↦ ‖(convDen z n : ℂ)‖) atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (max b 0 ^ 2), fun n hn ↦ by
    have hle : (n : ℝ) + 1 ≤ ((convDen z n).norm : ℝ) := by
      exact_mod_cast natCast_succ_le_norm_convDen (z := z) (n := n) fun k _ ↦
        rem_ne_zero_of_not_isGaussianRational hz k
    have hnb : max b 0 ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
    rw [norm_toComplex_eq_sqrt_norm]
    exact (le_max_left b 0).trans (by
      rw [← Real.sqrt_sq (le_max_right b 0)]; exact Real.sqrt_le_sqrt (by linarith))⟩

/-- If `a : Fin n → GaussianInt` is realized by `z ∈ square` without early termination, then
`prefixDen n a ≠ 0`. -/
theorem prefixDen_ne_zero_of_exists {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ} (hz : z ∈ square)
    (ha : ∀ i : Fin n, rem z i.val ≠ 0 ∧ digit z (i.val + 1) = a i) : prefixDen n a ≠ 0 := by
  rw [← (funext fun i ↦ (ha i).2 : (fun i : Fin n ↦ digit z (i.val + 1)) = a),
    ← convDen_eq_prefixDen hz]
  exact convDen_ne_zero fun k hk ↦ (ha ⟨k, hk⟩).1

/-- Strict denominator inequality for admissible finite prefixes `a : Fin n → GaussianInt`. -/
theorem norm_prefixPrevDen_lt_norm_prefixDen_of_exists {n : ℕ} {a : Fin n → GaussianInt} {z : ℂ}
    (hz : z ∈ square) (ha : ∀ i : Fin n, rem z i.val ≠ 0 ∧ digit z (i.val + 1) = a i) :
    ‖(prefixPrevDen n a : ℂ)‖ < ‖(prefixDen n a : ℂ)‖ := by
  rw [← (funext fun i ↦ (ha i).2 : (fun i : Fin n ↦ digit z (i.val + 1)) = a),
    ← convPrevDen_eq_prefixPrevDen hz, ← convDen_eq_prefixDen hz]
  exact norm_convPrevDen_lt_norm_convDen fun k hk ↦ (ha ⟨k, hk⟩).1

/-! ### Complete-quotient Möbius reconstruction and finite-HCF equality -/

/-- Whenever `rem z m ≠ 0`, `√2 - 1 < ‖rₘ⁻¹ + qₘ₋₁ / qₘ‖`. -/
theorem sqrt_two_sub_one_lt_norm_inv_rem_add_denRatio {z : ℂ} {m : ℕ} (hm : rem z m ≠ 0) :
    Real.sqrt 2 - 1 < ‖(rem z m)⁻¹ + (convPrevDen z m : ℂ) / (convDen z m : ℂ)‖ := by
  have hρ := norm_denRatio_lt_one (z := z) (n := m) fun k hk ↦ rem_ne_zero_of_le hk.le hm
  have hinv := sqrt_two_le_norm_inv_of_mem_puncturedSquare ⟨rem_mem_square z m, hm⟩
  have htri := norm_sub_le ((rem z m)⁻¹ + (convPrevDen z m : ℂ) / (convDen z m : ℂ))
    ((convPrevDen z m : ℂ) / (convDen z m : ℂ))
  rw [add_sub_cancel_right] at htri; linarith

/-- Whenever `rem z m ≠ 0`, `(rem z m)⁻¹ + qₘ₋₁ / qₘ ≠ 0`. -/
theorem inv_rem_add_denRatio_ne_zero {z : ℂ} {m : ℕ} (hm : rem z m ≠ 0) :
    (rem z m)⁻¹ + (convPrevDen z m : ℂ) / (convDen z m : ℂ) ≠ 0 :=
  norm_pos_iff.mp ((sub_pos.mpr one_lt_sqrt_two).trans
    (sqrt_two_sub_one_lt_norm_inv_rem_add_denRatio hm))

/-- Whenever `rem z m ≠ 0`, the Möbius denominator `qₘ rₘ⁻¹ + qₘ₋₁` is nonzero. -/
theorem convDen_mul_inv_rem_add_ne_zero {z : ℂ} {m : ℕ} (hm : rem z m ≠ 0) :
    (convDen z m : ℂ) * (rem z m)⁻¹ + (convPrevDen z m : ℂ) ≠ 0 := by
  have hqC := convDen_toComplex_ne_zero (z := z) (n := m) fun k hk ↦ rem_ne_zero_of_le hk.le hm
  rw [show (convDen z m : ℂ) * (rem z m)⁻¹ + (convPrevDen z m : ℂ) =
    (convDen z m : ℂ) * ((rem z m)⁻¹ + (convPrevDen z m : ℂ) / (convDen z m : ℂ)) by
      field_simp [hqC]]
  exact mul_ne_zero hqC (inv_rem_add_denRatio_ne_zero hm)

/-- Whenever `∀ k < m, rem z k ≠ 0`, the affine denominator `qₘ + qₘ₋₁ rₘ` is nonzero. -/
theorem convDen_add_convPrevDen_mul_rem_ne_zero {z : ℂ} {m : ℕ} (h : ∀ k < m, rem z k ≠ 0) :
    (convDen z m : ℂ) + (convPrevDen z m : ℂ) * rem z m ≠ 0 := by
  have hlt : ‖(convPrevDen z m : ℂ) * rem z m‖ < ‖(convDen z m : ℂ)‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_lt_one_of_mem_square (rem_mem_square z m)).le
      (norm_nonneg _)).trans_lt (by rw [mul_one]; exact norm_convPrevDen_lt_norm_convDen h)
  intro h0; rw [eq_neg_of_add_eq_zero_right h0, norm_neg] at hlt; exact lt_irrefl _ hlt

/-- **Linear complete-quotient identity**: whenever `∀ k < m, rem z k ≠ 0`,
`z * (qₘ + qₘ₋₁ rₘ) = pₘ + pₘ₋₁ rₘ` (holding even when `rem z m = 0`). -/
theorem mul_convDen_add_convPrevDen_mul_rem {z : ℂ} :
    ∀ {m : ℕ}, (∀ k < m, rem z k ≠ 0) →
      z * ((convDen z m : ℂ) + (convPrevDen z m : ℂ) * rem z m) =
        (convNum z m : ℂ) + (convPrevNum z m : ℂ) * rem z m
  | 0, _ => by
    rw [convDen_zero, convPrevDen_zero, convNum_zero, convPrevNum_zero,
      GaussianInt.toComplex_one, GaussianInt.toComplex_zero, digit_zero, rem_zero]; ring
  | m + 1, h => by
    have hm : rem z m ≠ 0 := h m (Nat.lt_succ_self m)
    have ih := congrArg (· * (rem z m)⁻¹) (mul_convDen_add_convPrevDen_mul_rem (z := z)
      fun k hk ↦ h k (Nat.lt_trans hk (Nat.lt_succ_self m)))
    rw [convDen_succ, convPrevDen_succ, convNum_succ, convPrevNum_succ,
      GaussianInt.toComplex_add, GaussianInt.toComplex_mul,
      GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
    have hinv : ∀ u v : ℂ, (u + v * rem z m) * (rem z m)⁻¹ =
        (digit z (m + 1) : ℂ) * u + v + u * rem z (m + 1) := fun u v ↦ by
      rw [add_mul, mul_assoc, mul_inv_cancel₀ hm, mul_one, inv_rem_eq_digit_add_rem hm]; ring
    rwa [mul_assoc, hinv, hinv] at ih

/-- Exact affine Möbius reconstruction: `z = (pₘ + pₘ₋₁ rₘ) / (qₘ + qₘ₋₁ rₘ)`. -/
theorem eq_convNum_add_convPrevNum_mul_rem_div {z : ℂ} {m : ℕ} (h : ∀ k < m, rem z k ≠ 0) :
    z = ((convNum z m : ℂ) + (convPrevNum z m : ℂ) * rem z m) /
      ((convDen z m : ℂ) + (convPrevDen z m : ℂ) * rem z m) :=
  (eq_div_iff (convDen_add_convPrevDen_mul_rem_ne_zero h)).mpr
    (mul_convDen_add_convPrevDen_mul_rem h)

/-- **Complete-quotient Möbius reconstruction**: whenever `rem z m ≠ 0`,
`z = (pₘ rₘ⁻¹ + pₘ₋₁) / (qₘ rₘ⁻¹ + qₘ₋₁)`. -/
theorem eq_convNum_mul_inv_rem_add_div {z : ℂ} {m : ℕ} (hm : rem z m ≠ 0) :
    z = ((convNum z m : ℂ) * (rem z m)⁻¹ + (convPrevNum z m : ℂ)) /
      ((convDen z m : ℂ) * (rem z m)⁻¹ + (convPrevDen z m : ℂ)) :=
  (eq_div_iff (convDen_mul_inv_rem_add_ne_zero hm)).mpr <| by
    simpa [add_mul, mul_assoc, mul_inv_cancel₀ hm] using congrArg (· * (rem z m)⁻¹)
      (mul_convDen_add_convPrevDen_mul_rem (z := z) fun k hk ↦ rem_ne_zero_of_le hk.le hm)

/-- **Finite Hurwitz continued fraction equality**: when `rem z m = 0` and `∀ k < m, rem z k ≠ 0`,
`z` equals its `m`-th convergent `pₘ / qₘ`. -/
theorem eq_convergent_of_rem_eq_zero {z : ℂ} {m : ℕ} (h : ∀ k < m, rem z k ≠ 0)
    (hm : rem z m = 0) : z = convergent z m := by
  have hlin := mul_convDen_add_convPrevDen_mul_rem h
  rw [hm, mul_zero, add_zero, mul_zero, add_zero] at hlin
  exact (eq_div_iff (convDen_toComplex_ne_zero h)).mpr hlin

/-- Exact complex approximation error: whenever `rem z m ≠ 0`,
`z - pₘ / qₘ = (-1)ᵐ / (qₘ² (rₘ⁻¹ + qₘ₋₁ / qₘ))`. -/
theorem sub_convergent_eq {z : ℂ} {m : ℕ} (hm : rem z m ≠ 0) :
    z - convergent z m =
      (-1 : ℂ) ^ m /
        ((convDen z m : ℂ) ^ 2 *
          ((rem z m)⁻¹ + (convPrevDen z m : ℂ) / (convDen z m : ℂ))) := by
  have hqC := convDen_toComplex_ne_zero (z := z) (n := m) fun k hk ↦ rem_ne_zero_of_le hk.le hm
  have hcas : (convDen z m : ℂ) * (convPrevNum z m : ℂ) -
      (convPrevDen z m : ℂ) * (convNum z m : ℂ) = (-1 : ℂ) ^ m := by
    simpa [map_sub, map_mul, map_pow, map_neg, map_one] using
      congrArg GaussianInt.toComplex (convDen_mul_convPrevNum_sub z m)
  rw [convergent_def]
  conv_lhs => arg 1; rw [eq_convNum_mul_inv_rem_add_div hm]
  rw [div_sub_div _ _ (convDen_mul_inv_rem_add_ne_zero hm) hqC,
    show ((convNum z m : ℂ) * (rem z m)⁻¹ + (convPrevNum z m : ℂ)) * (convDen z m : ℂ) -
      ((convDen z m : ℂ) * (rem z m)⁻¹ + (convPrevDen z m : ℂ)) * (convNum z m : ℂ) =
      (-1 : ℂ) ^ m by linear_combination hcas,
    show ((convDen z m : ℂ) * (rem z m)⁻¹ + (convPrevDen z m : ℂ)) * (convDen z m : ℂ) =
      (convDen z m : ℂ) ^ 2 * ((rem z m)⁻¹ + (convPrevDen z m : ℂ) / (convDen z m : ℂ)) by
        field_simp [hqC]]

/-- Exact norm of the approximation error: whenever `rem z m ≠ 0`,
`‖z - pₘ / qₘ‖ = 1 / (‖qₘ‖² ‖rₘ⁻¹ + qₘ₋₁ / qₘ‖)`. -/
theorem norm_sub_convergent_eq {z : ℂ} {m : ℕ} (hm : rem z m ≠ 0) :
    ‖z - convergent z m‖ =
      1 / (‖(convDen z m : ℂ)‖ ^ 2 *
        ‖(rem z m)⁻¹ + (convPrevDen z m : ℂ) / (convDen z m : ℂ)‖) := by
  rw [sub_convergent_eq hm, norm_div, norm_pow, norm_neg, norm_one, one_pow, norm_mul, norm_pow]

/-! ### Direct continued-fraction evaluation and `GenContFract.ofSimpList` bridge -/

/-- Recursive tail evaluation `[aₖ; aₖ₊₁, …, aₖ₊ₘ]` of a finite simple continued fraction. -/
def cfEvalTail {K : Type*} [Add K] [Inv K] (a : ℕ → K) (k : ℕ) : ℕ → K
  | 0 => a k
  | m + 1 => a k + (cfEvalTail a (k + 1) m)⁻¹

/-- Direct finite continued-fraction evaluation `[a₀; a₁, …, aₙ]`. -/
def cfEval {K : Type*} [Add K] [Inv K] (a : ℕ → K) (n : ℕ) : K := cfEvalTail a 0 n

theorem cfEvalTail_def {K : Type*} [Add K] [Inv K] (a : ℕ → K) (k m : ℕ) :
    cfEvalTail a k m = match m with
      | 0 => a k | r + 1 => a k + (cfEvalTail a (k + 1) r)⁻¹ := by cases m <;> rfl

theorem cfEval_def {K : Type*} [Add K] [Inv K] (a : ℕ → K) (n : ℕ) :
    cfEval a n = cfEvalTail a 0 n := rfl

@[simp, grind =] theorem cfEvalTail_zero {K : Type*} [Add K] [Inv K] (a : ℕ → K) (k : ℕ) :
    cfEvalTail a k 0 = a k := rfl

@[simp, grind =] theorem cfEvalTail_succ {K : Type*} [Add K] [Inv K] (a : ℕ → K) (k m : ℕ) :
    cfEvalTail a k (m + 1) = a k + (cfEvalTail a (k + 1) m)⁻¹ := rfl

@[simp, grind =] theorem cfEval_zero {K : Type*} [Add K] [Inv K] (a : ℕ → K) : cfEval a 0 = a 0 :=
  rfl

private lemma cfEvalTail_shift {K : Type*} [Add K] [Inv K] (a : ℕ → K) :
    ∀ (m k : ℕ), cfEvalTail a (k + 1) m = cfEvalTail (fun i ↦ a (i + 1)) k m
  | 0, _ => rfl
  | m + 1, k => by rw [cfEvalTail_succ, cfEvalTail_succ, cfEvalTail_shift a m (k + 1)]

theorem cfEval_succ {K : Type*} [Add K] [Inv K] (a : ℕ → K) (n : ℕ) :
    cfEval a (n + 1) = a 0 + (cfEval (fun k ↦ a (k + 1)) n)⁻¹ := by
  rw [cfEval_def, cfEvalTail_succ, cfEvalTail_shift, ← cfEval_def]

private lemma rem_inv_rem_zero {z : ℂ} (h0 : rem z 0 ≠ 0) :
    ∀ j : ℕ, rem (rem z 0)⁻¹ j = rem z (j + 1)
  | 0 => by rw [rem_zero, rem_succ, gaussMap_of_ne_zero h0]
  | j + 1 => by rw [rem_succ, rem_inv_rem_zero h0 j, ← rem_succ]

private lemma digit_inv_rem_zero {z : ℂ} (h0 : rem z 0 ≠ 0) :
    ∀ j : ℕ, digit (rem z 0)⁻¹ j = digit z (j + 1)
  | 0 => by rw [digit_zero, digit_succ_of_ne_zero h0]
  | j + 1 => by rw [digit_succ, digit_succ, rem_inv_rem_zero h0 j]

/-- **Direct continued-fraction evaluation**: before termination (`∀ k < n, rem z k ≠ 0`),
`convergent z n = [a₀; a₁, …, aₙ]`. -/
theorem convergent_eq_cfEval :
    ∀ {n : ℕ} {z : ℂ}, (∀ k < n, rem z k ≠ 0) →
      convergent z n = cfEval (fun k ↦ (digit z k : ℂ)) n
  | 0, z, _ => by rw [convergent_zero, cfEval_zero]
  | n + 1, z, h => by
    have h0 : rem z 0 ≠ 0 := h 0 (Nat.zero_lt_succ n); set w : ℂ := (rem z 0)⁻¹
    have hw : ∀ k < n, rem w k ≠ 0 := fun k hk ↦ by
      rw [show w = (rem z 0)⁻¹ from rfl, rem_inv_rem_zero h0 k]
      exact h (k + 1) (Nat.succ_lt_succ hk)
    have hmat : convMatrix z (n + 1) = simpStepMatrix (digit z 0) * convMatrix w n := by
      rw [convMatrix_def, convMatrix_def, List.ofFn_succ, continuantMatrix_cons]
      congr 2; refine List.ext_getElem (by simp) fun i _ _ ↦ ?_
      rw [List.getElem_ofFn, List.getElem_ofFn]; exact (digit_inv_rem_zero h0 i).symm
    have hp : convNum z (n + 1) = digit z 0 * convNum w n + convDen w n := by
      rw [convNum_def, hmat, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, simpStepMatrix_zero_zero, simpStepMatrix_zero_one, one_mul]; rfl
    have hq : convDen z (n + 1) = convNum w n := by
      rw [convDen_def, hmat, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, simpStepMatrix_one_zero, simpStepMatrix_one_one, one_mul, zero_mul,
        add_zero]; rfl
    have hq1_ne : (convNum w n : ℂ) ≠ 0 := by rw [← hq]; exact convDen_toComplex_ne_zero h
    have hqw_ne := convDen_toComplex_ne_zero hw
    have hshift : (fun k ↦ (digit w k : ℂ)) = (fun k ↦ (digit z (k + 1) : ℂ)) :=
      funext fun k ↦ congrArg (GaussianInt.toComplex ·) (digit_inv_rem_zero h0 k)
    rw [convergent_def, hp, hq, GaussianInt.toComplex_add, GaussianInt.toComplex_mul,
      cfEval_succ, ← hshift, ← convergent_eq_cfEval (n := n) (z := w) hw, convergent_def]
    field_simp [hq1_ne, hqw_ne]

/-- Universal bridge between `convergent z n` and `GenContFract.ofSimpList` over `ℂ`. -/
theorem convergent_eq_ofSimpList_convs (z : ℂ) (n : ℕ) :
    convergent z n =
      (ofSimpList (digit z 0 : ℂ)
        (List.ofFn fun i : Fin n ↦ (digit z (i.val + 1) : ℂ))).convs n := by
  let l : List GaussianInt := List.ofFn fun i : Fin n ↦ digit z (i.val + 1)
  have hl_map : l.map GaussianInt.toComplex =
      List.ofFn fun i : Fin n ↦ (digit z (i.val + 1) : ℂ) := by rw [List.map_ofFn]; rfl
  have hlist : List.ofFn (fun i : Fin (n + 1) ↦ digit z i.val) = digit z 0 :: l := by
    rw [List.ofFn_succ]; rfl
  have hnum : (convNum z n : ℂ) = continuant ((digit z 0 : ℂ) :: l.map GaussianInt.toComplex) := by
    rw [convNum_def, convMatrix_def, hlist, continuantMatrix_zero_zero]
    exact map_continuant GaussianInt.toComplex (digit z 0 :: l)
  have hden : (convDen z n : ℂ) = continuant (l.map GaussianInt.toComplex) := by
    rw [convDen_def, convMatrix_def, hlist, continuantMatrix_one_zero]
    exact map_continuant GaussianInt.toComplex l
  have hlen : (l.map GaussianInt.toComplex).length = n := by simp [l]
  rw [convergent_def, hnum, hden]
  conv_rhs => rw [← hl_map, ← hlen, conv_eq_num_div_den, nums_ofSimpList_length,
    dens_ofSimpList_length]

/-! ### Complete-quotient lower bound, convergence, and remainder product identities -/

/-- Constant $\kappa_1' = 1 - \frac{1}{2}(1 + 1 / \sqrt{2}) > 0$ for digits with
$\|a_{n+1}\| \ge 2$. -/
noncomputable def kappa1Prime : ℝ := 1 - (1 / 2) * (1 + 1 / Real.sqrt 2)

/-- Constant $\kappa_2' = \sqrt{2} - 1 > 0$, the distance between
$\iota(\overline{\mathfrak{F}} \setminus \{0\})$ and $\overline{D}(0, 1)$. -/
noncomputable def kappa2Prime : ℝ := Real.sqrt 2 - 1

/-- Uniform constant $\kappa_1 = \min(\kappa_1', \kappa_2' / \sqrt{2}) > 0$. -/
noncomputable def completeQuotientConst : ℝ := min kappa1Prime (kappa2Prime / Real.sqrt 2)

theorem kappa1Prime_def : kappa1Prime = 1 - (1 / 2) * (1 + 1 / Real.sqrt 2) := rfl

theorem kappa2Prime_def : kappa2Prime = Real.sqrt 2 - 1 := rfl

theorem completeQuotientConst_def :
    completeQuotientConst = min kappa1Prime (kappa2Prime / Real.sqrt 2) := rfl

theorem kappa1Prime_pos : 0 < kappa1Prime := by
  rw [kappa1Prime_def]
  linarith [(div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mpr one_lt_sqrt_two]

theorem kappa2Prime_pos : 0 < kappa2Prime := by rw [kappa2Prime_def]; linarith [one_lt_sqrt_two]

theorem completeQuotientConst_eq_kappa1Prime : completeQuotientConst = kappa1Prime := by
  rw [completeQuotientConst_def, min_eq_left_iff, kappa1Prime_def, kappa2Prime_def]
  have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  rw [le_div_iff₀ hs]
  have : (1 - 1 / 2 * (1 + 1 / Real.sqrt 2)) * Real.sqrt 2 = (Real.sqrt 2 - 1) / 2 := by
    field_simp [hs.ne']; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  linarith [one_lt_sqrt_two]

theorem completeQuotientConst_pos : 0 < completeQuotientConst := by
  rw [completeQuotientConst_eq_kappa1Prime]; exact kappa1Prime_pos

/-- Exact Euclidean distance between `(·)⁻¹ '' (closure square \ {0})` and
`Metric.closedBall 0 1` equals `kappa2Prime = √2 - 1` (attained at `z = (1 + i) / 2`). -/
theorem sInf_dist_inv_closure_square_closedBall :
    sInf {d : ℝ | ∃ w ∈ (fun z : ℂ ↦ z⁻¹) '' (closure square \ {0}),
      ∃ w' ∈ Metric.closedBall (0 : ℂ) 1, d = ‖w - w'‖} = kappa2Prime := by
  set S : Set ℝ := {d : ℝ | ∃ w ∈ (fun z : ℂ ↦ z⁻¹) '' (closure square \ {0}),
    ∃ w' ∈ Metric.closedBall (0 : ℂ) 1, d = ‖w - w'‖}
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_1mI : ‖(1 - Complex.I : ℂ)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    norm_num
  have hmem : kappa2Prime ∈ S := by
    refine ⟨1 - Complex.I, ⟨(1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I, ⟨?_, fun h0 ↦ ?_⟩,
        (eq_inv_of_mul_eq_one_right (by apply Complex.ext <;> norm_num)).symm⟩,
      ((Real.sqrt 2)⁻¹ : ℝ) • (1 - Complex.I), ?_, ?_⟩
    · rw [closure_square, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc]; norm_num
    · have := congrArg Complex.re h0; norm_num at this
    · rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
        hnorm_1mI, inv_mul_cancel₀ hs_pos.ne']
    · have hnn : 0 ≤ 1 - (Real.sqrt 2)⁻¹ := by linarith [inv_le_one_of_one_le₀ one_lt_sqrt_two.le]
      rw [show (1 - Complex.I : ℂ) - ((Real.sqrt 2)⁻¹ : ℝ) • (1 - Complex.I : ℂ) =
        (1 - (Real.sqrt 2)⁻¹ : ℝ) • (1 - Complex.I : ℂ) by rw [sub_smul, one_smul], norm_smul,
        Real.norm_of_nonneg hnn, hnorm_1mI, sub_mul, one_mul, inv_mul_cancel₀ hs_pos.ne',
        kappa2Prime_def]
  have hlb : ∀ d ∈ S, kappa2Prime ≤ d := by
    rintro d ⟨w, ⟨z, ⟨hzcl, hz0⟩, rfl⟩, w', hw', rfl⟩
    rw [closure_square, Complex.mem_reProdIm, Set.mem_Icc, Set.mem_Icc] at hzcl
    have hz_sq : ‖z‖ ^ 2 ≤ 1 / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      nlinarith [hzcl.1.1, hzcl.1.2, hzcl.2.1, hzcl.2.2]
    have hz_le : ‖z‖ ≤ (Real.sqrt 2)⁻¹ := by
      have : ‖z‖ ^ 2 ≤ ((Real.sqrt 2)⁻¹) ^ 2 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; linarith
      nlinarith [norm_nonneg z, inv_nonneg.mpr hs_pos.le]
    have hinv_ge : Real.sqrt 2 ≤ ‖z⁻¹‖ := by
      rw [norm_inv, ← inv_inv (Real.sqrt 2)]; exact inv_anti₀ (norm_pos_iff.mpr hz0) hz_le
    have hw'_le : ‖w'‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hw'
    have htri := norm_sub_le (z⁻¹ - w') (-w')
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri; rw [kappa2Prime_def]; linarith
  exact le_antisymm (csInf_le ⟨kappa2Prime, hlb⟩ hmem) (le_csInf ⟨kappa2Prime, hmem⟩ hlb)

/-- Uniform complete-quotient lower bound: for any `z : ℂ` and `n : ℕ` with `rem z n ≠ 0`,
`completeQuotientConst * ‖aₙ₊₁‖ ≤ ‖rₙ⁻¹ + qₙ₋₁ / qₙ‖`. -/
theorem completeQuotientConst_mul_le_norm_inv_rem_add_denRatio {z : ℂ} {n : ℕ}
    (h : rem z n ≠ 0) :
    completeQuotientConst * ‖(digit z (n + 1) : ℂ)‖ ≤
      ‖(rem z n)⁻¹ + (convPrevDen z n : ℂ) / (convDen z n : ℂ)‖ := by
  set a : GaussianInt := digit z (n + 1); set ρ : ℂ := (convPrevDen z n : ℂ) / (convDen z n : ℂ)
  have hρ_lt : ‖ρ‖ < 1 := norm_denRatio_lt_one fun k hk ↦ rem_ne_zero_of_le hk.le h
  have ha_ge : 2 ≤ a.norm := two_le_norm_digit_succ h
  by_cases ha4 : 4 ≤ a.norm
  · have hrem : ‖rem z (n + 1)‖ ≤ 1 / Real.sqrt 2 := by
      simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square (rem_mem_square z (n + 1))
    have hstep : (rem z n)⁻¹ + ρ = (a : ℂ) + (rem z (n + 1) + ρ) := by
      rw [inv_rem_eq_digit_add_rem h]; ring
    have htri := norm_sub_le ((a : ℂ) + (rem z (n + 1) + ρ)) (rem z (n + 1) + ρ)
    rw [add_sub_cancel_right] at htri
    have hsum : ‖rem z (n + 1) + ρ‖ ≤ 1 + 1 / Real.sqrt 2 := by
      linarith [norm_add_le (rem z (n + 1)) ρ]
    have h1 : completeQuotientConst * ‖(a : ℂ)‖ ≤ kappa1Prime * ‖(a : ℂ)‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (norm_nonneg _)
    rw [kappa1Prime_def] at h1; rw [hstep]
    nlinarith [two_le_norm_of_four_le_norm ha4, div_nonneg zero_le_one (Real.sqrt_nonneg 2)]
  · have ha2 : a.norm = 2 := by have := norm_ne_three a; omega
    have hs : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have h1 : completeQuotientConst * ‖(a : ℂ)‖ ≤ (kappa2Prime / Real.sqrt 2) * Real.sqrt 2 := by
      rw [show ‖(a : ℂ)‖ = Real.sqrt 2 by rw [norm_toComplex_eq_sqrt_norm, ha2]; norm_num]
      exact mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le
    rw [div_mul_cancel₀ _ hs.ne'] at h1
    exact h1.trans (sqrt_two_sub_one_lt_norm_inv_rem_add_denRatio h).le

/-- **Quadratic approximation bound**: for any `z : ℂ` and `n : ℕ` with `rem z n ≠ 0`,
`‖z - pₙ / qₙ‖ ≤ completeQuotientConst⁻¹ / (‖aₙ₊₁‖ * ‖qₙ‖²)`. -/
theorem norm_sub_convergent_le {z : ℂ} {n : ℕ} (h : rem z n ≠ 0) :
    ‖z - convergent z n‖ ≤
      completeQuotientConst⁻¹ / (‖(digit z (n + 1) : ℂ)‖ * ‖(convDen z n : ℂ)‖ ^ 2) := by
  have hq_pos : 0 < ‖(convDen z n : ℂ)‖ :=
    norm_pos_iff.mpr (convDen_toComplex_ne_zero fun k hk ↦ rem_ne_zero_of_le hk.le h)
  have ha_pos : 0 < ‖(digit z (n + 1) : ℂ)‖ :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (by norm_num)) (sqrt_two_le_norm_digit_succ h)
  have hc_pos := completeQuotientConst_pos
  rw [norm_sub_convergent_eq h]
  refine (one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left
    (completeQuotientConst_mul_le_norm_inv_rem_add_denRatio h) (sq_nonneg _))).trans_eq ?_
  field_simp [hc_pos.ne', ha_pos.ne', hq_pos.ne']

/-- Coarse quadratic approximation bound using `√2 ≤ ‖aₙ₊₁‖`:
`‖z - pₙ / qₙ‖ ≤ (completeQuotientConst * √2)⁻¹ / ‖qₙ‖²`. -/
theorem norm_sub_convergent_le_div_norm_sq {z : ℂ} {n : ℕ} (h : rem z n ≠ 0) :
    ‖z - convergent z n‖ ≤
      (completeQuotientConst * Real.sqrt 2)⁻¹ / ‖(convDen z n : ℂ)‖ ^ 2 := by
  have hq_pos : 0 < ‖(convDen z n : ℂ)‖ :=
    norm_pos_iff.mpr (convDen_toComplex_ne_zero fun k hk ↦ rem_ne_zero_of_le hk.le h)
  have hs_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hc_pos := completeQuotientConst_pos
  refine ((norm_sub_convergent_le h).trans (div_le_div_of_nonneg_left (inv_nonneg.mpr hc_pos.le)
    (by positivity) (mul_le_mul_of_nonneg_right (sqrt_two_le_norm_digit_succ h)
      (sq_nonneg _)))).trans_eq ?_
  field_simp [hc_pos.ne', hs_pos.ne', hq_pos.ne']

/-- **Convergence of Hurwitz continued fractions**: for every non-Gaussian-rational `z : ℂ`,
`convergent z n → z` as `n → ∞`. -/
theorem tendsto_convergent_of_not_isGaussianRational {z : ℂ}
    (hz : ¬ GaussianInt.IsGaussianRational z) : Tendsto (convergent z) atTop (nhds z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  set C : ℝ := (completeQuotientConst * Real.sqrt 2)⁻¹
  have hC_nn : 0 ≤ C :=
    inv_nonneg.mpr (mul_nonneg completeQuotientConst_pos.le (Real.sqrt_nonneg 2))
  refine squeeze_zero (g := fun n : ℕ ↦ C / ((n : ℝ) + 1)) (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := C)).mul (tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))))
  rw [norm_sub_rev]
  have hq_sq : (n : ℝ) + 1 ≤ ‖(convDen z n : ℂ)‖ ^ 2 := by
    rw [norm_toComplex_sq_eq_norm]
    exact_mod_cast natCast_succ_le_norm_convDen (z := z) (n := n) fun k _ ↦
      rem_ne_zero_of_not_isGaussianRational hz k
  exact (norm_sub_convergent_le_div_norm_sq (rem_ne_zero_of_not_isGaussianRational hz n)).trans
    (div_le_div_of_nonneg_left hC_nn (by positivity) hq_sq)

/-- **Remainder product identity**: for any `z : ℂ` and `n : ℕ` with `∀ k < n, rem z k ≠ 0`,
`∏ k < n, rem z k = (qₙ + qₙ₋₁ rₙ)⁻¹`. -/
theorem prod_rem_eq_inv {z : ℂ} :
    ∀ {n : ℕ}, (∀ k < n, rem z k ≠ 0) →
      ∏ k ∈ Finset.range n, rem z k =
        ((convDen z n : ℂ) + (convPrevDen z n : ℂ) * rem z n)⁻¹
  | 0, _ => by simp [GaussianInt.toComplex_zero, GaussianInt.toComplex_one]
  | n + 1, h => by
    have hn : rem z n ≠ 0 := h n (Nat.lt_succ_self n)
    rw [Finset.prod_range_succ,
      prod_rem_eq_inv fun k hk ↦ h k (Nat.lt_trans hk (Nat.lt_succ_self n))]
    have heq : (convDen z n : ℂ) + (convPrevDen z n : ℂ) * rem z n =
        rem z n * ((convDen z (n + 1) : ℂ) + (convPrevDen z (n + 1) : ℂ) * rem z (n + 1)) := by
      rw [convDen_succ, convPrevDen_succ, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
      have hmul : rem z n * ((digit z (n + 1) : ℂ) + rem z (n + 1)) = 1 := by
        rw [← inv_rem_eq_digit_add_rem hn, mul_inv_cancel₀ hn]
      linear_combination -(convDen z n : ℂ) * hmul
    rw [heq, mul_inv, mul_comm (rem z n)⁻¹, mul_assoc, inv_mul_cancel₀ hn, mul_one]

/-- Norm product identity: `∏ k < n, ‖rem z k‖ = ‖qₙ + qₙ₋₁ rₙ‖⁻¹`. -/
theorem norm_prod_rem_eq {z : ℂ} {n : ℕ} (h : ∀ k < n, rem z k ≠ 0) :
    ∏ k ∈ Finset.range n, ‖rem z k‖ =
      ‖(convDen z n : ℂ) + (convPrevDen z n : ℂ) * rem z n‖⁻¹ := by
  rw [← norm_prod, prod_rem_eq_inv h, norm_inv]

/-- Bounded logarithmic error: whenever `∀ k < n, rem z k ≠ 0`,
`|∑_{k<n} (-log ‖rem z k‖) - log ‖qₙ‖| ≤ log(1 / (1 - 1 / √2))`. -/
theorem sum_neg_log_norm_rem_sub_log_norm_convDen {z : ℂ} {n : ℕ}
    (h : ∀ k < n, rem z k ≠ 0) :
    |∑ k ∈ Finset.range n, (-Real.log ‖rem z k‖) - Real.log ‖(convDen z n : ℂ)‖| ≤
      Real.log (1 / (1 - 1 / Real.sqrt 2)) := by
  have hq_ne := convDen_toComplex_ne_zero h
  have hq_pos : 0 < ‖(convDen z n : ℂ)‖ := norm_pos_iff.mpr hq_ne
  set w : ℂ := ((convPrevDen z n : ℂ) / (convDen z n : ℂ)) * rem z n
  have hfac : (convDen z n : ℂ) + (convPrevDen z n : ℂ) * rem z n =
      (convDen z n : ℂ) * (1 + w) := by dsimp only [w]; field_simp [hq_ne]
  have h1r_pos : 0 < 1 - 1 / Real.sqrt 2 := by
    linarith [(div_lt_one (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))).mpr one_lt_sqrt_two]
  have hw_le : ‖w‖ ≤ 1 / Real.sqrt 2 := by
    have hr : ‖rem z n‖ ≤ 1 / Real.sqrt 2 := by
      simpa [one_div] using norm_le_inv_sqrt_two_of_mem_square (rem_mem_square z n)
    dsimp only [w]; rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right (norm_denRatio_lt_one h).le (norm_nonneg _)).trans
      (by rwa [one_mul])
  have h1w_lo : 1 - 1 / Real.sqrt 2 ≤ ‖1 + w‖ := by
    have htri := norm_sub_le (1 + w) w; rw [add_sub_cancel_right, norm_one] at htri; linarith
  have h1w_hi : ‖1 + w‖ ≤ 1 + 1 / Real.sqrt 2 := by
    have htri := norm_add_le (1 : ℂ) w; rw [norm_one] at htri; linarith
  have h1w_pos : 0 < ‖1 + w‖ := lt_of_lt_of_le h1r_pos h1w_lo
  have hne : ∀ k ∈ Finset.range n, ‖rem z k‖ ≠ 0 := fun k hk ↦
    (norm_pos_iff.mpr (h k (Finset.mem_range.mp hk))).ne'
  rw [Finset.sum_neg_distrib, ← Real.log_prod hne, norm_prod_rem_eq h, Real.log_inv, neg_neg,
    hfac, norm_mul, Real.log_mul hq_pos.ne' h1w_pos.ne', add_sub_cancel_left]
  refine abs_le.mpr ⟨?_, (Real.log_le_log h1w_pos h1w_hi).trans
    (Real.log_le_log (by positivity) ?_)⟩
  · rw [one_div, Real.log_inv, neg_neg]; exact Real.log_le_log h1r_pos h1w_lo
  · rw [le_div_iff₀ h1r_pos, mul_comm]
    have : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    nlinarith

/-! ### Nontrivial witnesses -/

/-- Witness at `z = 0`: immediate termination at `n = 0` with `p₀ = 0`, `q₀ = 1`. -/
theorem convergent_zero_witness :
    rem (0 : ℂ) 0 = 0 ∧ convNum (0 : ℂ) 0 = 0 ∧ convDen (0 : ℂ) 0 = 1 ∧
      convergent (0 : ℂ) 0 = 0 :=
  ⟨by simp [GaussianInt.toComplex_zero], by rw [convNum_zero, digit_zero, round_zero],
    convDen_zero 0, by rw [convergent_zero, digit_zero, round_zero, GaussianInt.toComplex_zero]⟩

/-- Finite-HCF witness at `z = 1 / 3`: one-step termination with `a₀ = 0`, `a₁ = 3`,
`r₁ = 0`, `p₁ = 1`, `q₁ = 3`, `convergent (1 / 3) 1 = 1 / 3`, and matching `cfEval`. -/
theorem convergent_one_third_witness :
    let z : ℂ := (1 : ℂ) / 3
    z ∈ square ∧ rem z 0 ≠ 0 ∧ rem z 1 = 0 ∧ digit z 0 = 0 ∧ digit z 1 = 3 ∧
      convNum z 1 = 1 ∧ convDen z 1 = 3 ∧ convergent z 1 = z ∧
      cfEval (fun k ↦ (digit z k : ℂ)) 1 = z := by
  intro z
  have hz_sq : z ∈ square := by rw [mem_square_iff]; norm_num [z]
  have ha0 : digit z 0 = 0 := mem_square_iff_round_eq_zero.mp hz_sq
  have hr0 : rem z 0 = z := by rw [rem_zero, ← digit_zero, ha0]; simp [GaussianInt.toComplex_zero]
  have hr0_ne : rem z 0 ≠ 0 := by rw [hr0]; norm_num [z]
  have hinv : (rem z 0)⁻¹ = ((3 : GaussianInt) : ℂ) := by
    rw [hr0]; norm_num [z, GaussianInt.toComplex_def]
  have ha1 : digit z 1 = 3 := by rw [digit_succ_of_ne_zero hr0_ne, hinv, round_gaussianInt]
  have hr1 : rem z 1 = 0 := by
    rw [rem_succ, gaussMap_of_ne_zero hr0_ne, hinv, round_gaussianInt, sub_self]
  have hprev : ∀ k < 1, rem z k ≠ 0 := fun k hk ↦ by rw [Nat.lt_one_iff.mp hk]; exact hr0_ne
  have hconv : convergent z 1 = z := (eq_convergent_of_rem_eq_zero hprev hr1).symm
  exact ⟨hz_sq, hr0_ne, hr1, ha0, ha1,
    by rw [convNum_succ, convNum_zero, convPrevNum_zero, ha0]; ring,
    by rw [convDen_succ, convDen_zero, convPrevDen_zero, ha1]; ring,
    hconv, (convergent_eq_cfEval hprev).symm.trans hconv⟩

/-- Two-step finite-HCF witness at `z = 2 / 5` with a negative digit (`a₁ = 3`, `a₂ = -2`). -/
theorem convergent_two_fifths_witness :
    let z : ℂ := (2 : ℂ) / 5
    rem z 0 ≠ 0 ∧ rem z 1 ≠ 0 ∧ rem z 2 = 0 ∧ digit z 1 = 3 ∧ digit z 2 = -2 ∧
      convNum z 2 = -2 ∧ convDen z 2 = -5 ∧
      ‖(convDen z 0 : ℂ)‖ < ‖(convDen z 1 : ℂ)‖ ∧
      ‖(convDen z 1 : ℂ)‖ < ‖(convDen z 2 : ℂ)‖ ∧ convergent z 2 = z := by
  intro z
  have hz_sq : z ∈ square := by rw [mem_square_iff]; norm_num [z]
  have ha0 : digit z 0 = 0 := mem_square_iff_round_eq_zero.mp hz_sq
  have hr0 : rem z 0 = z := by rw [rem_zero, ← digit_zero, ha0]; simp [GaussianInt.toComplex_zero]
  have hr0_ne : rem z 0 ≠ 0 := by rw [hr0]; norm_num [z]
  have h3 : ((3 : GaussianInt) : ℂ) = (3 : ℂ) := by norm_num [GaussianInt.toComplex_def]
  have hround1 : round (rem z 0)⁻¹ = 3 := by rw [hr0, round_eq_iff, h3]; norm_num [z]
  have ha1 : digit z 1 = 3 := by rw [digit_succ_of_ne_zero hr0_ne, hround1]
  have hr1 : rem z 1 = -1 / 2 := by
    rw [rem_succ, gaussMap_of_ne_zero hr0_ne, hround1, hr0, h3]; norm_num [z]
  have hr1_ne : rem z 1 ≠ 0 := by rw [hr1]; norm_num
  have hinv1 : (rem z 1)⁻¹ = ((-2 : GaussianInt) : ℂ) := by
    rw [hr1]; norm_num [GaussianInt.toComplex_def]
  have ha2 : digit z 2 = -2 := by rw [digit_succ_of_ne_zero hr1_ne, hinv1, round_gaussianInt]
  have hr2 : rem z 2 = 0 := by
    rw [rem_succ, gaussMap_of_ne_zero hr1_ne, hinv1, round_gaussianInt, sub_self]
  have hprev : ∀ k < 2, rem z k ≠ 0 := fun k hk ↦ by interval_cases k <;> assumption
  have hp1 : convNum z 1 = 1 := by rw [convNum_succ, convNum_zero, convPrevNum_zero, ha0]; ring
  have hq1 : convDen z 1 = 3 := by rw [convDen_succ, convDen_zero, convPrevDen_zero, ha1]; ring
  exact ⟨hr0_ne, hr1_ne, hr2, ha1, ha2,
    by rw [convNum_succ, convPrevNum_succ, convNum_zero, ha0, ha2, hp1]; ring,
    by rw [convDen_succ, convPrevDen_succ, convDen_zero, ha2, hq1]; ring,
    norm_convDen_lt_succ hr0_ne, norm_convDen_lt_succ hr1_ne,
    (eq_convergent_of_rem_eq_zero hprev hr2).symm⟩

/-- Irrational fixed-point witness at `z = √2 - 1`: strict denominator growth, convergence
`convergent z → z`, and explicit second convergent `p₂ / q₂ = 2 / 5`. -/
theorem convergent_sqrt_two_sub_one_witness :
    let z : ℂ := ((Real.sqrt 2 - 1 : ℝ) : ℂ)
    StrictMono (fun n : ℕ ↦ ‖(convDen z n : ℂ)‖) ∧ Tendsto (convergent z) atTop (nhds z) ∧
      convNum z 2 = 2 ∧ convDen z 2 = 5 ∧ convergent z 2 = (2 : ℂ) / 5 := by
  intro z
  have hz : ¬ GaussianInt.IsGaussianRational z := sqrt_two_sub_one_mem_irrationalSquare.2
  have ⟨ha0, han⟩ := digit_sqrt_two_sub_one
  have hp1 : convNum z 1 = 1 := by rw [convNum_succ, convNum_zero, convPrevNum_zero, ha0]; ring
  have hq1 : convDen z 1 = 2 := by rw [convDen_succ, convDen_zero, convPrevDen_zero, han 0]; ring
  have hp2 : convNum z 2 = 2 := by
    rw [convNum_succ, convPrevNum_succ, convNum_zero, ha0, han 1, hp1]; ring
  have hq2 : convDen z 2 = 5 := by
    rw [convDen_succ, convPrevDen_succ, convDen_zero, han 1, hq1]; ring
  exact ⟨strictMono_norm_convDen_of_not_isGaussianRational hz,
    tendsto_convergent_of_not_isGaussianRational hz, hp2, hq2,
    by rw [convergent_def, hp2, hq2]; norm_num [GaussianInt.toComplex_def]⟩

end HurwitzContFract

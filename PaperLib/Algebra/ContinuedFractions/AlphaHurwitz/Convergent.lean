module

public import PaperLib.Algebra.ContinuedFractions.AlphaHurwitz.Basic
public import PaperLib.Algebra.ContinuedFractions.Hurwitz.Convergent

import Mathlib.Algebra.ContinuedFractions.Translations

/-!
# Continuants, Complete-Quotient Rigidity, and Two-Step Convergence of $\alpha$-Hurwitz CF

Euclidean termination on $\mathcal{D}$, prefix and convergent continuants, Euler–Cassini and
$\mathbb{Z}[i]$-coprimality, unconditional affine complete-quotient identities, zero-denominator
rigidity, `cfEval`/`ofSimpList` bridges, sharp corner exclusion at
`excludedCorner = (1 - √3/2, 1/2)`, two-step compactness contraction, convergence on
$\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$, and concrete boundary/exterior witnesses
for $\alpha$-Hurwitz continued fractions (`AlphaHurwitzContFract`).

## Main declarations
1. **Termination**: `isGaussianRational_iff_exists_rem_eq_zero`.
2. **Continuants**:
   `prefixMatrix`, `prefix{Num,PrevNum,Den,PrevDen}`, `prefixMatrix_eq_hurwitz`,
   `convMatrix`, `conv{Num,PrevNum,Den,PrevDen}`, `convergent`, `det_convMatrix`,
   `convDen_mul_convPrevNum_sub`, `isCoprime_convNum_convDen`, `(1/2, 1/2)` bridges.
3. **Affine complete-quotient & zero-den rigidity (
 )**: `mul_prod_rem_convDen_add_convPrevDen_mul_rem`,
   `mul_convDen_add_convPrevDen_mul_rem`, `convDen_add_convPrevDen_mul_rem_ne_zero`,
   `eq_convNum_add_convPrevNum_mul_rem_div`, `convDen_mul_sub_convNum_eq_pow_mul_prod_rem`,
   `norm_sub_convergent_{eq,le}`, `zero_den_step_rigidity`, `convDen_ne_zero_of_prod_rem_lt_one`,
   `eq_convergent_of_rem_eq_zero`.
4. **Evaluation bridges**: `convergent_eq_ofSimpList_convs`, `convergent_eq_cfEval`.
5. **Corner exclusion & convergence (
 )**: `excludedCorner`,
   `eq_excludedCorner_of_mem_closure_square_inter_sphere`,
   `exists_norm_mul_gaussMap_le_lt_one_of_{ne_excludedCorner,mem_strictAdmissibleSet,rat_fst}`,
   `*_of_contraction`, `*_of_mem_admissibleSet`, `eq_convergent_of_mem_admissibleSet`.
6. **Witnesses**:
   `corner_growth_failure_two_fifths_one_fifth`, `excludedCorner_divergent_witness`,
   `three_fifths_four_fifths_contraction_witness`.

## References

* Charlene Kalle, Fanni M. Sélley, Jörg M. Thuswaldner, *A finiteness condition for complex
  continued fraction algorithms*, arXiv:2406.18689 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace AlphaHurwitzContFract

open Complex Filter GenContFract Matrix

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

private lemma list_ofFn_snoc {β : Type*} {n : ℕ} (a : Fin n → β) (b : β) :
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

private lemma one_le_norm_of_ne_zero {a : GaussianInt} (ha : a ≠ 0) : 1 ≤ ‖(a : ℂ)‖ := by
  have hsq : (1 : ℝ) ≤ ‖(a : ℂ)‖ ^ 2 := by
    rw [HurwitzContFract.norm_toComplex_sq_eq_norm]; exact_mod_cast GaussianInt.norm_pos.mpr ha
  nlinarith [norm_nonneg (a : ℂ)]

private lemma norm_mul_inv_sub_eq {b : GaussianInt} {w : ℂ} (hw : w ≠ 0) :
    ‖w‖ * ‖w⁻¹ - (b : ℂ)‖ = ‖1 - (b : ℂ) * w‖ := by
  rw [← norm_mul, show w * (w⁻¹ - (b : ℂ)) = 1 - (b : ℂ) * w by
    rw [mul_sub, mul_inv_cancel₀ hw, mul_comm]]

/-! ### Euclidean termination on `admissibleSet` -/

private lemma norm_le_of_div_mem_square {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    {a b : GaussianInt} (hb : b ≠ 0) (hab : (a : ℂ) / (b : ℂ) ∈ square α) :
    a.norm ≤ b.norm := by
  have hbC : (b : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hb
  have hle : ‖(a : ℂ)‖ ≤ ‖(b : ℂ)‖ := by
    have h1 := norm_le_one_of_mem_square_of_mem_admissibleSet hα hab
    rwa [norm_div, div_le_one (norm_pos_iff.mpr hbC)] at h1
  have hsq : (a.norm : ℝ) ≤ (b.norm : ℝ) := by
    rw [← HurwitzContFract.norm_toComplex_sq_eq_norm,
      ← HurwitzContFract.norm_toComplex_sq_eq_norm]
    nlinarith [norm_nonneg (a : ℂ), norm_nonneg (b : ℂ)]
  exact_mod_cast hsq

private lemma norm_div_eq_one_of_norm_eq {a b : GaussianInt} (hb : b ≠ 0) (heq : a.norm = b.norm) :
    ‖(a : ℂ) / (b : ℂ)‖ = 1 := by
  rw [norm_div, HurwitzContFract.norm_toComplex_eq_sqrt_norm,
    HurwitzContFract.norm_toComplex_eq_sqrt_norm, heq]
  exact div_self (Real.sqrt_pos.mpr (by exact_mod_cast GaussianInt.norm_pos.mpr hb)).ne'

private lemma re_div_gaussianInt_eq (a b : GaussianInt) (hb : b ≠ 0) :
    ((a : ℂ) / (b : ℂ)).re = ((a * star b).re : ℝ) / (b.norm : ℝ) := by
  have hbC : (b : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hb
  have hbn : ((b.norm : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by exact_mod_cast (GaussianInt.norm_pos.mpr hb).ne')
  have hmul : (b : ℂ) * (star b : GaussianInt) = ((b.norm : ℝ) : ℂ) := by
    rw [← GaussianInt.toComplex_mul, ← Zsqrtd.norm_eq_mul_conj, map_intCast]; simp
  have hdiv : (a : ℂ) / (b : ℂ) = ((a * star b : GaussianInt) : ℂ) / ((b.norm : ℝ) : ℂ) := by
    rw [div_eq_div_iff hbC hbn, ← hmul, GaussianInt.toComplex_mul]; ring
  rw [hdiv, Complex.div_ofReal_re, ← GaussianInt.intCast_re]

private lemma exists_iterate_gaussMap_eq_zero_of_div {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (m : ℕ) : ∀ a b : GaussianInt, (a.norm + b.norm).toNat = m → b ≠ 0 →
      (a : ℂ) / (b : ℂ) ∈ square α →
      ∃ k : ℕ, (gaussMap α)^[k] ((a : ℂ) / (b : ℂ)) = 0 := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro a b hm hb hmem
    by_cases ha : a = 0
    · exact ⟨0, by simp [ha, GaussianInt.toComplex_zero]⟩
    · have haC : (a : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr ha
      have hbC : (b : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hb
      set d : GaussianInt := round α ((b : ℂ) / (a : ℂ))
      set c : GaussianInt := b - d * a
      have hsub : ((a : ℂ) / (b : ℂ))⁻¹ - (d : ℂ) = (c : ℂ) / (a : ℂ) := by
        rw [inv_div]; simp only [c, GaussianInt.toComplex_sub, GaussianInt.toComplex_mul]
        field_simp [haC]
      have hT : gaussMap α ((a : ℂ) / (b : ℂ)) = (c : ℂ) / (a : ℂ) := by
        rw [gaussMap_of_ne_zero α (div_ne_zero haC hbC), ← hsub, inv_div]
      have hTmem : (c : ℂ) / (a : ℂ) ∈ square α :=
        hT ▸ gaussMap_mem_square_of_ne_zero (div_ne_zero haC hbC)
      by_cases hc : c = 0
      · exact ⟨1, by rw [Function.iterate_one, hT, hc, GaussianInt.toComplex_zero, zero_div]⟩
      · have hab_norm := norm_le_of_div_mem_square hα hb hmem
        have hca_norm := norm_le_of_div_mem_square hα ha hTmem
        have hcb_lt : c.norm < b.norm := by
          refine lt_of_le_of_ne (hca_norm.trans hab_norm) fun heq ↦ ?_
          have hre_sq : ((a : ℂ) / (b : ℂ)).re ^ 2 = 3 / 4 :=
            (corner_inv_sub_eq_of_mem_closure_square_inter_sphere hα (subset_closure hmem)
              (norm_div_eq_one_of_norm_eq hb (by omega)) (hsub ▸ subset_closure hTmem)
              (hsub ▸ norm_div_eq_one_of_norm_eq ha (by omega))).2.1
          set r : ℚ := (2 * (a * star b).re : ℚ) / (b.norm : ℚ)
          have hr : (r : ℝ) = 2 * ((a : ℂ) / (b : ℂ)).re := by
            rw [re_div_gaussianInt_eq a b hb]
            simp only [r, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_intCast]; ring
          have hrsq : (r : ℝ) ^ 2 = ((3 : ℕ) : ℝ) := by
            rw [hr]; norm_num; linear_combination 4 * hre_sq
          exact (Nat.prime_three.irrational_sqrt).ne_rat |r|
            (by rw [← hrsq, Real.sqrt_sq_eq_abs, Rat.cast_abs])
        have hlt : (c.norm + a.norm).toNat < m := by
          have := GaussianInt.norm_nonneg a; have := GaussianInt.norm_nonneg b
          have := GaussianInt.norm_nonneg c; omega
        obtain ⟨k, hk⟩ := ih (c.norm + a.norm).toNat hlt c a rfl ha hTmem
        exact ⟨k + 1, by rw [Function.iterate_succ_apply, hT, hk]⟩

/-- **Euclidean termination on $\mathcal{D}$**: for every $\alpha \in \mathcal{D}$,
$z \in \mathbb{C}$ is a Gaussian rational iff some remainder $r_{\alpha, n}(z)$ vanishes. -/
theorem isGaussianRational_iff_exists_rem_eq_zero {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    {z : ℂ} : GaussianInt.IsGaussianRational z ↔ ∃ n : ℕ, rem α z n = 0 := by
  refine ⟨fun hz ↦ ?_, fun ⟨n, hn⟩ ↦
    (isGaussianRational_rem_iff α z n).mp (hn ▸ GaussianInt.isGaussianRational_zero)⟩
  obtain ⟨a, b, hb, rfl⟩ := (GaussianInt.isGaussianRational_iff z).mp hz
  have hbC : (b : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hb
  set r₀ : GaussianInt := a - b * round α ((a : ℂ) / (b : ℂ))
  have hsub : (a : ℂ) / (b : ℂ) - (round α ((a : ℂ) / (b : ℂ)) : ℂ) = (r₀ : ℂ) / (b : ℂ) := by
    simp only [r₀, GaussianInt.toComplex_sub, GaussianInt.toComplex_mul]; field_simp [hbC]
  obtain ⟨n, hn⟩ := exists_iterate_gaussMap_eq_zero_of_div hα (r₀.norm + b.norm).toNat
    r₀ b rfl hb (hsub ▸ sub_round_mem_square α _)
  exact ⟨n, by rw [rem_def, hsub, hn]⟩

/-! ### Prefix continuants and convergent sequences -/

/-- Transfer matrix $M([0, a_1, \dots, a_n]) \in M_2(\mathbb{Z}[i])$ for a finite prefix. -/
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

/-- `AlphaHurwitzContFract.prefixMatrix` coincides with `HurwitzContFract.prefixMatrix`. -/
theorem prefixMatrix_eq_hurwitz (n : ℕ) (a : Fin n → GaussianInt) :
    prefixMatrix n a = HurwitzContFract.prefixMatrix n a := by
  rw [prefixMatrix_def, HurwitzContFract.prefixMatrix_def]

private lemma prefixNum_eq_hurwitz (n : ℕ) (a : Fin n → GaussianInt) :
    prefixNum n a = HurwitzContFract.prefixNum n a := by
  rw [prefixNum_def, HurwitzContFract.prefixNum_def, prefixMatrix_eq_hurwitz]

private lemma prefixPrevNum_eq_hurwitz (n : ℕ) (a : Fin n → GaussianInt) :
    prefixPrevNum n a = HurwitzContFract.prefixPrevNum n a := by
  rw [prefixPrevNum_def, HurwitzContFract.prefixPrevNum_def, prefixMatrix_eq_hurwitz]

private lemma prefixDen_eq_hurwitz (n : ℕ) (a : Fin n → GaussianInt) :
    prefixDen n a = HurwitzContFract.prefixDen n a := by
  rw [prefixDen_def, HurwitzContFract.prefixDen_def, prefixMatrix_eq_hurwitz]

private lemma prefixPrevDen_eq_hurwitz (n : ℕ) (a : Fin n → GaussianInt) :
    prefixPrevDen n a = HurwitzContFract.prefixPrevDen n a := by
  rw [prefixPrevDen_def, HurwitzContFract.prefixPrevDen_def, prefixMatrix_eq_hurwitz]

theorem prefixMatrix_zero (a : Fin 0 → GaussianInt) : prefixMatrix 0 a = simpStepMatrix 0 := by
  rw [prefixMatrix_eq_hurwitz, HurwitzContFract.prefixMatrix_zero]

@[simp, grind =] theorem prefixNum_zero (a : Fin 0 → GaussianInt) : prefixNum 0 a = 0 := by
  rw [prefixNum_eq_hurwitz, HurwitzContFract.prefixNum_zero]

@[simp, grind =] theorem prefixPrevNum_zero (a : Fin 0 → GaussianInt) : prefixPrevNum 0 a = 1 := by
  rw [prefixPrevNum_eq_hurwitz, HurwitzContFract.prefixPrevNum_zero]

@[simp, grind =] theorem prefixDen_zero (a : Fin 0 → GaussianInt) : prefixDen 0 a = 1 := by
  rw [prefixDen_eq_hurwitz, HurwitzContFract.prefixDen_zero]

@[simp, grind =] theorem prefixPrevDen_zero (a : Fin 0 → GaussianInt) : prefixPrevDen 0 a = 0 := by
  rw [prefixPrevDen_eq_hurwitz, HurwitzContFract.prefixPrevDen_zero]

theorem prefixMatrix_one (a : Fin 1 → GaussianInt) :
    prefixMatrix 1 a = simpStepMatrix 0 * simpStepMatrix (a 0) := by
  rw [prefixMatrix_eq_hurwitz, HurwitzContFract.prefixMatrix_one]

@[simp, grind =] theorem prefixNum_one (a : Fin 1 → GaussianInt) : prefixNum 1 a = 1 := by
  rw [prefixNum_eq_hurwitz, HurwitzContFract.prefixNum_one]

@[simp, grind =] theorem prefixPrevNum_one (a : Fin 1 → GaussianInt) : prefixPrevNum 1 a = 0 := by
  rw [prefixPrevNum_eq_hurwitz, HurwitzContFract.prefixPrevNum_one]

@[simp, grind =] theorem prefixDen_one (a : Fin 1 → GaussianInt) : prefixDen 1 a = a 0 := by
  rw [prefixDen_eq_hurwitz, HurwitzContFract.prefixDen_one]

@[simp, grind =] theorem prefixPrevDen_one (a : Fin 1 → GaussianInt) : prefixPrevDen 1 a = 1 := by
  rw [prefixPrevDen_eq_hurwitz, HurwitzContFract.prefixPrevDen_one]

theorem prefixMatrix_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixMatrix (n + 1) (Fin.snoc a b) = prefixMatrix n a * simpStepMatrix b := by
  rw [prefixMatrix_eq_hurwitz, prefixMatrix_eq_hurwitz, HurwitzContFract.prefixMatrix_snoc]

theorem prefixNum_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixNum (n + 1) (Fin.snoc a b) = b * prefixNum n a + prefixPrevNum n a := by
  rw [prefixNum_eq_hurwitz, prefixNum_eq_hurwitz, prefixPrevNum_eq_hurwitz,
    HurwitzContFract.prefixNum_snoc]

@[simp, grind =] theorem prefixPrevNum_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixPrevNum (n + 1) (Fin.snoc a b) = prefixNum n a := by
  rw [prefixPrevNum_eq_hurwitz, prefixNum_eq_hurwitz, HurwitzContFract.prefixPrevNum_snoc]

theorem prefixDen_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixDen (n + 1) (Fin.snoc a b) = b * prefixDen n a + prefixPrevDen n a := by
  rw [prefixDen_eq_hurwitz, prefixDen_eq_hurwitz, prefixPrevDen_eq_hurwitz,
    HurwitzContFract.prefixDen_snoc]

@[simp, grind =] theorem prefixPrevDen_snoc {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixPrevDen (n + 1) (Fin.snoc a b) = prefixDen n a := by
  rw [prefixPrevDen_eq_hurwitz, prefixDen_eq_hurwitz, HurwitzContFract.prefixPrevDen_snoc]

theorem prefixMatrix_mulVec {n : ℕ} (a : Fin n → GaussianInt) (b : GaussianInt) :
    prefixMatrix n a *ᵥ ![b, 1] =
      ![prefixNum (n + 1) (Fin.snoc a b), prefixDen (n + 1) (Fin.snoc a b)] := by
  rw [prefixMatrix_eq_hurwitz, prefixNum_eq_hurwitz, prefixDen_eq_hurwitz,
    HurwitzContFract.prefixMatrix_mulVec]

@[simp] theorem det_prefixMatrix (n : ℕ) (a : Fin n → GaussianInt) :
    (prefixMatrix n a).det = (-1 : GaussianInt) ^ (n + 1) := by
  rw [prefixMatrix_eq_hurwitz, HurwitzContFract.det_prefixMatrix]

/-- **Cassini determinant identity for finite prefixes**: `qₙ pₙ₋₁ - qₙ₋₁ pₙ = (-1)ⁿ`. -/
theorem prefixDen_mul_prefixPrevNum_sub (n : ℕ) (a : Fin n → GaussianInt) :
    prefixDen n a * prefixPrevNum n a - prefixPrevDen n a * prefixNum n a =
      (-1 : GaussianInt) ^ n := cassini_of_det (det_prefixMatrix n a)

/-- Finite-prefix numerator and denominator are Bézout-coprime in `ℤ[i]`. -/
theorem isCoprime_prefixNum_prefixDen (n : ℕ) (a : Fin n → GaussianInt) :
    IsCoprime (prefixNum n a) (prefixDen n a) :=
  isCoprime_of_cassini (prefixDen_mul_prefixPrevNum_sub n a)

/-- Transfer matrix $M([a_{\alpha, 0}(z), \dots, a_{\alpha, n}(z)]) \in M_2(\mathbb{Z}[i])$. -/
noncomputable def convMatrix (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  continuantMatrix (List.ofFn fun i : Fin (n + 1) ↦ digit α z i.val)

/-- The `n`-th $\alpha$-Hurwitz convergent numerator $p_{\alpha, n}(z) \in \mathbb{Z}[i]$. -/
noncomputable def convNum (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : GaussianInt := convMatrix α z n 0 0

/-- Previous convergent numerator $p_{\alpha, n-1}(z) \in \mathbb{Z}[i]$ ($p_{-1} = 1$). -/
noncomputable def convPrevNum (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : GaussianInt := convMatrix α z n 0 1

/-- The `n`-th $\alpha$-Hurwitz convergent denominator $q_{\alpha, n}(z) \in \mathbb{Z}[i]$. -/
noncomputable def convDen (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : GaussianInt := convMatrix α z n 1 0

/-- Previous convergent denominator $q_{\alpha, n-1}(z) \in \mathbb{Z}[i]$ ($q_{-1} = 0$). -/
noncomputable def convPrevDen (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : GaussianInt := convMatrix α z n 1 1

/-- The `n`-th $\alpha$-Hurwitz convergent $p_{\alpha, n}(z) / q_{\alpha, n}(z) \in \mathbb{C}$. -/
noncomputable def convergent (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : ℂ :=
  (convNum α z n : ℂ) / (convDen α z n : ℂ)

theorem convMatrix_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convMatrix α z n = continuantMatrix (List.ofFn fun i : Fin (n + 1) ↦ digit α z i.val) := rfl

theorem convNum_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : convNum α z n = convMatrix α z n 0 0 := rfl

theorem convPrevNum_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convPrevNum α z n = convMatrix α z n 0 1 := rfl

theorem convDen_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) : convDen α z n = convMatrix α z n 1 0 := rfl

theorem convPrevDen_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convPrevDen α z n = convMatrix α z n 1 1 := rfl

theorem convergent_def (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convergent α z n = (convNum α z n : ℂ) / (convDen α z n : ℂ) := rfl

theorem convMatrix_zero (α : ℝ × ℝ) (z : ℂ) :
    convMatrix α z 0 = simpStepMatrix (digit α z 0) := by simp [convMatrix_def]

theorem convNum_zero (α : ℝ × ℝ) (z : ℂ) : convNum α z 0 = digit α z 0 := by
  rw [convNum_def, convMatrix_zero, simpStepMatrix_zero_zero]

@[simp, grind =] theorem convPrevNum_zero (α : ℝ × ℝ) (z : ℂ) : convPrevNum α z 0 = 1 := by
  rw [convPrevNum_def, convMatrix_zero, simpStepMatrix_zero_one]

@[simp, grind =] theorem convDen_zero (α : ℝ × ℝ) (z : ℂ) : convDen α z 0 = 1 := by
  rw [convDen_def, convMatrix_zero, simpStepMatrix_one_zero]

@[simp, grind =] theorem convPrevDen_zero (α : ℝ × ℝ) (z : ℂ) : convPrevDen α z 0 = 0 := by
  rw [convPrevDen_def, convMatrix_zero, simpStepMatrix_one_one]

theorem convergent_zero (α : ℝ × ℝ) (z : ℂ) : convergent α z 0 = (digit α z 0 : ℂ) := by
  rw [convergent_def, convNum_zero, convDen_zero, GaussianInt.toComplex_one, div_one]

/-- Multiplicative step recurrence `convMatrix α z (n + 1) = convMatrix α z n * S(aₙ₊₁)`. -/
theorem convMatrix_succ (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convMatrix α z (n + 1) = convMatrix α z n * simpStepMatrix (digit α z (n + 1)) := by
  have hsnoc : (fun i : Fin (n + 2) ↦ digit α z i.val) =
      Fin.snoc (fun i : Fin (n + 1) ↦ digit α z i.val) (digit α z (n + 1)) :=
    funext fun i ↦ Fin.lastCases (by simp) (fun j ↦ by simp [Fin.snoc_castSucc]) i
  rw [convMatrix_def, convMatrix_def, hsnoc, list_ofFn_snoc, continuantMatrix_append,
    continuantMatrix_singleton]

theorem convNum_succ (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convNum α z (n + 1) = digit α z (n + 1) * convNum α z n + convPrevNum α z n := by
  rw [convNum_def, convMatrix_succ]; exact (mul_simpStepMatrix_entries _ _).1

@[simp, grind =] theorem convPrevNum_succ (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convPrevNum α z (n + 1) = convNum α z n := by
  rw [convPrevNum_def, convMatrix_succ]; exact (mul_simpStepMatrix_entries _ _).2.1

theorem convDen_succ (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convDen α z (n + 1) = digit α z (n + 1) * convDen α z n + convPrevDen α z n := by
  rw [convDen_def, convMatrix_succ]; exact (mul_simpStepMatrix_entries _ _).2.2.1

@[simp, grind =] theorem convPrevDen_succ (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convPrevDen α z (n + 1) = convDen α z n := by
  rw [convPrevDen_def, convMatrix_succ]; exact (mul_simpStepMatrix_entries _ _).2.2.2

theorem convMatrix_mulVec (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convMatrix α z n *ᵥ ![digit α z (n + 1), 1] =
      ![convNum α z (n + 1), convDen α z (n + 1)] := by
  rw [mulVec_pair, convNum_succ, convDen_succ]; rfl

/-- On `square α`, `convMatrix α z n` agrees with `prefixMatrix n` of positive-index digits. -/
theorem convMatrix_eq_prefixMatrix {α : ℝ × ℝ} {z : ℂ} (hz : z ∈ square α) (n : ℕ) :
    convMatrix α z n = prefixMatrix n (fun i : Fin n ↦ digit α z (i.val + 1)) := by
  rw [convMatrix_def, prefixMatrix_def, List.ofFn_succ]
  simp only [Fin.val_zero, Fin.val_succ, mem_square_iff_round_eq_zero.mp hz, digit_zero]

theorem convNum_eq_prefixNum {α : ℝ × ℝ} {z : ℂ} (hz : z ∈ square α) (n : ℕ) :
    convNum α z n = prefixNum n (fun i : Fin n ↦ digit α z (i.val + 1)) := by
  rw [convNum_def, convMatrix_eq_prefixMatrix hz, ← prefixNum_def]

theorem convPrevNum_eq_prefixPrevNum {α : ℝ × ℝ} {z : ℂ} (hz : z ∈ square α) (n : ℕ) :
    convPrevNum α z n = prefixPrevNum n (fun i : Fin n ↦ digit α z (i.val + 1)) := by
  rw [convPrevNum_def, convMatrix_eq_prefixMatrix hz, ← prefixPrevNum_def]

theorem convDen_eq_prefixDen {α : ℝ × ℝ} {z : ℂ} (hz : z ∈ square α) (n : ℕ) :
    convDen α z n = prefixDen n (fun i : Fin n ↦ digit α z (i.val + 1)) := by
  rw [convDen_def, convMatrix_eq_prefixMatrix hz, ← prefixDen_def]

theorem convPrevDen_eq_prefixPrevDen {α : ℝ × ℝ} {z : ℂ} (hz : z ∈ square α) (n : ℕ) :
    convPrevDen α z n = prefixPrevDen n (fun i : Fin n ↦ digit α z (i.val + 1)) := by
  rw [convPrevDen_def, convMatrix_eq_prefixMatrix hz, ← prefixPrevDen_def]

private def shiftMatrix (a : GaussianInt) : Matrix (Fin 2) (Fin 2) GaussianInt :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => 1 | 0, 1 => a | 1, 0 => 0 | 1, 1 => 1

private lemma shiftMatrix_mul_entries (a : GaussianInt) (M : Matrix (Fin 2) (Fin 2) GaussianInt) :
    (shiftMatrix a * M) 0 0 = M 0 0 + a * M 1 0 ∧ (shiftMatrix a * M) 0 1 = M 0 1 + a * M 1 1 ∧
      (shiftMatrix a * M) 1 0 = M 1 0 ∧ (shiftMatrix a * M) 1 1 = M 1 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [shiftMatrix, Matrix.mul_apply, Fin.sum_univ_two]

private lemma convMatrix_add_gaussianInt (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt) :
    ∀ n : ℕ, convMatrix α (z + (a : ℂ)) n = shiftMatrix a * convMatrix α z n
  | 0 => by
    rw [convMatrix_zero, convMatrix_zero, digit_add_gaussianInt_zero]
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j <;> simp [shiftMatrix, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  | n + 1 => by
    rw [convMatrix_succ, convMatrix_succ, digit_add_gaussianInt_succ,
      convMatrix_add_gaussianInt α z a n, Matrix.mul_assoc]

@[simp, grind =] theorem convDen_add_gaussianInt (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt) (n : ℕ) :
    convDen α (z + (a : ℂ)) n = convDen α z n := by
  rw [convDen_def, convMatrix_add_gaussianInt]; exact (shiftMatrix_mul_entries a _).2.2.1

@[simp, grind =] theorem convPrevDen_add_gaussianInt (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt)
    (n : ℕ) : convPrevDen α (z + (a : ℂ)) n = convPrevDen α z n := by
  rw [convPrevDen_def, convMatrix_add_gaussianInt]; exact (shiftMatrix_mul_entries a _).2.2.2

theorem convNum_add_gaussianInt (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt) (n : ℕ) :
    convNum α (z + (a : ℂ)) n = convNum α z n + a * convDen α z n := by
  rw [convNum_def, convMatrix_add_gaussianInt]; exact (shiftMatrix_mul_entries a _).1

theorem convPrevNum_add_gaussianInt (α : ℝ × ℝ) (z : ℂ) (a : GaussianInt) (n : ℕ) :
    convPrevNum α (z + (a : ℂ)) n = convPrevNum α z n + a * convPrevDen α z n := by
  rw [convPrevNum_def, convMatrix_add_gaussianInt]; exact (shiftMatrix_mul_entries a _).2.1

theorem convergent_add_gaussianInt {α : ℝ × ℝ} {z : ℂ} {n : ℕ} (hq : convDen α z n ≠ 0)
    (a : GaussianInt) : convergent α (z + (a : ℂ)) n = convergent α z n + (a : ℂ) := by
  have hqC : (convDen α z n : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hq
  rw [convergent_def, convergent_def, convNum_add_gaussianInt, convDen_add_gaussianInt,
    GaussianInt.toComplex_add, GaussianInt.toComplex_mul, add_div, mul_div_cancel_right₀ _ hqC]

@[simp] theorem det_convMatrix (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    (convMatrix α z n).det = (-1 : GaussianInt) ^ (n + 1) := by
  rw [convMatrix_def, det_continuantMatrix, List.length_ofFn]

/-- **Euler–Cassini determinant identity**: `qₙ pₙ₋₁ - qₙ₋₁ pₙ = (-1)ⁿ`. -/
theorem convDen_mul_convPrevNum_sub (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convDen α z n * convPrevNum α z n - convPrevDen α z n * convNum α z n =
      (-1 : GaussianInt) ^ n := cassini_of_det (det_convMatrix α z n)

/-- Every convergent pair `(pₙ(z), qₙ(z))` is Bézout-coprime in `ℤ[i]`. -/
theorem isCoprime_convNum_convDen (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    IsCoprime (convNum α z n) (convDen α z n) :=
  isCoprime_of_cassini (convDen_mul_convPrevNum_sub α z n)

@[simp↓, grind =] theorem convMatrix_half_half (z : ℂ) (n : ℕ) :
    convMatrix (1 / 2, 1 / 2) z n = HurwitzContFract.convMatrix z n := by
  rw [convMatrix_def, HurwitzContFract.convMatrix_def]; simp only [digit_half_half]

@[simp↓, grind =] theorem convNum_half_half (z : ℂ) (n : ℕ) :
    convNum (1 / 2, 1 / 2) z n = HurwitzContFract.convNum z n := by
  rw [convNum_def, HurwitzContFract.convNum_def, convMatrix_half_half]

@[simp↓, grind =] theorem convPrevNum_half_half (z : ℂ) (n : ℕ) :
    convPrevNum (1 / 2, 1 / 2) z n = HurwitzContFract.convPrevNum z n := by
  rw [convPrevNum_def, HurwitzContFract.convPrevNum_def, convMatrix_half_half]

@[simp↓, grind =] theorem convDen_half_half (z : ℂ) (n : ℕ) :
    convDen (1 / 2, 1 / 2) z n = HurwitzContFract.convDen z n := by
  rw [convDen_def, HurwitzContFract.convDen_def, convMatrix_half_half]

@[simp↓, grind =] theorem convPrevDen_half_half (z : ℂ) (n : ℕ) :
    convPrevDen (1 / 2, 1 / 2) z n = HurwitzContFract.convPrevDen z n := by
  rw [convPrevDen_def, HurwitzContFract.convPrevDen_def, convMatrix_half_half]

@[simp↓, grind =] theorem convergent_half_half (z : ℂ) (n : ℕ) :
    convergent (1 / 2, 1 / 2) z n = HurwitzContFract.convergent z n := by
  rw [convergent_def, HurwitzContFract.convergent_def, convNum_half_half, convDen_half_half]

/-! ### Unconditional affine complete-quotient identity and zero-denominator rigidity -/

/-- **Unconditional affine remainder-product identity**: whenever `∀ k < n, rem α z k ≠ 0`,
`(qₙ + qₙ₋₁ rₙ) ∏_{k < n} rₖ = 1` (without assuming `qₙ ≠ 0`). -/
theorem mul_prod_rem_convDen_add_convPrevDen_mul_rem {α : ℝ × ℝ} {z : ℂ} :
    ∀ {n : ℕ}, (∀ k < n, rem α z k ≠ 0) →
      ((convDen α z n : ℂ) + (convPrevDen α z n : ℂ) * rem α z n) *
        ∏ k ∈ Finset.range n, rem α z k = 1
  | 0, _ => by simp [GaussianInt.toComplex_zero, GaussianInt.toComplex_one]
  | n + 1, h => by
    have hn : rem α z n ≠ 0 := h n (Nat.lt_succ_self n)
    have ih := mul_prod_rem_convDen_add_convPrevDen_mul_rem (α := α) (z := z)
      fun k hk ↦ h k (Nat.lt_trans hk (Nat.lt_succ_self n))
    have hstep : ((convDen α z (n + 1) : ℂ) + (convPrevDen α z (n + 1) : ℂ) * rem α z (n + 1)) *
        rem α z n = (convDen α z n : ℂ) + (convPrevDen α z n : ℂ) * rem α z n := by
      rw [convDen_succ, convPrevDen_succ, GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
      have hinv : rem α z n * ((digit α z (n + 1) : ℂ) + rem α z (n + 1)) = 1 := by
        rw [← inv_rem_eq_digit_add_rem hn, mul_inv_cancel₀ hn]
      linear_combination (convDen α z n : ℂ) * hinv
    rw [Finset.prod_range_succ, mul_comm (∏ k ∈ Finset.range n, rem α z k) (rem α z n),
      ← mul_assoc, hstep, ih]

/-- Whenever `∀ k < n, rem α z k ≠ 0`, the affine denominator `qₙ + qₙ₋₁ rₙ` is nonzero. -/
theorem convDen_add_convPrevDen_mul_rem_ne_zero {α : ℝ × ℝ} {z : ℂ} {n : ℕ}
    (h : ∀ k < n, rem α z k ≠ 0) :
    (convDen α z n : ℂ) + (convPrevDen α z n : ℂ) * rem α z n ≠ 0 := fun h0 ↦ by
  have h1 := mul_prod_rem_convDen_add_convPrevDen_mul_rem h
  rw [h0, zero_mul] at h1; exact zero_ne_one h1

/-- **Unconditional linear complete-quotient identity**: whenever `∀ k < n, rem α z k ≠ 0`,
`z * (qₙ + qₙ₋₁ rₙ) = pₙ + pₙ₋₁ rₙ`. -/
theorem mul_convDen_add_convPrevDen_mul_rem {α : ℝ × ℝ} {z : ℂ} :
    ∀ {n : ℕ}, (∀ k < n, rem α z k ≠ 0) →
      z * ((convDen α z n : ℂ) + (convPrevDen α z n : ℂ) * rem α z n) =
        (convNum α z n : ℂ) + (convPrevNum α z n : ℂ) * rem α z n
  | 0, _ => by
    rw [convDen_zero, convPrevDen_zero, convNum_zero, convPrevNum_zero,
      GaussianInt.toComplex_one, GaussianInt.toComplex_zero, digit_zero, rem_zero]; ring
  | n + 1, h => by
    have hn : rem α z n ≠ 0 := h n (Nat.lt_succ_self n)
    have ih := congrArg (· * (rem α z n)⁻¹) (mul_convDen_add_convPrevDen_mul_rem (α := α) (z := z)
      fun k hk ↦ h k (Nat.lt_trans hk (Nat.lt_succ_self n)))
    rw [convDen_succ, convPrevDen_succ, convNum_succ, convPrevNum_succ,
      GaussianInt.toComplex_add, GaussianInt.toComplex_mul,
      GaussianInt.toComplex_add, GaussianInt.toComplex_mul]
    have hinv : ∀ u v : ℂ, (u + v * rem α z n) * (rem α z n)⁻¹ =
        (digit α z (n + 1) : ℂ) * u + v + u * rem α z (n + 1) := fun u v ↦ by
      rw [add_mul, mul_assoc, mul_inv_cancel₀ hn, mul_one, inv_rem_eq_digit_add_rem hn]; ring
    rwa [mul_assoc, hinv, hinv] at ih

/-- Exact affine Möbius reconstruction: `z = (pₙ + pₙ₋₁ rₙ) / (qₙ + qₙ₋₁ rₙ)`. -/
theorem eq_convNum_add_convPrevNum_mul_rem_div {α : ℝ × ℝ} {z : ℂ} {n : ℕ}
    (h : ∀ k < n, rem α z k ≠ 0) :
    z = ((convNum α z n : ℂ) + (convPrevNum α z n : ℂ) * rem α z n) /
      ((convDen α z n : ℂ) + (convPrevDen α z n : ℂ) * rem α z n) :=
  (eq_div_iff (convDen_add_convPrevDen_mul_rem_ne_zero h)).mpr
    (mul_convDen_add_convPrevDen_mul_rem h)

/-- **Unconditional affine error formula**: whenever `∀ k < n, rem α z k ≠ 0`,
`qₙ z - pₙ = (-1)ⁿ ∏_{k ≤ n} rₖ` (holding even when `qₙ = 0`). -/
theorem convDen_mul_sub_convNum_eq_pow_mul_prod_rem {α : ℝ × ℝ} {z : ℂ} {n : ℕ}
    (h : ∀ k < n, rem α z k ≠ 0) :
    (convDen α z n : ℂ) * z - (convNum α z n : ℂ) =
      (-1 : ℂ) ^ n * ∏ k ∈ Finset.range (n + 1), rem α z k := by
  have hcas : (convDen α z n : ℂ) * (convPrevNum α z n : ℂ) -
      (convPrevDen α z n : ℂ) * (convNum α z n : ℂ) = (-1 : ℂ) ^ n := by
    simpa [map_sub, map_mul, map_pow, map_neg, map_one] using
      congrArg GaussianInt.toComplex (convDen_mul_convPrevNum_sub α z n)
  have hmulD : ((convDen α z n : ℂ) * z - (convNum α z n : ℂ)) *
      ((convDen α z n : ℂ) + (convPrevDen α z n : ℂ) * rem α z n) =
      (-1 : ℂ) ^ n * rem α z n := by
    linear_combination (convDen α z n : ℂ) * mul_convDen_add_convPrevDen_mul_rem h +
      (rem α z n) * hcas
  have hprod := mul_prod_rem_convDen_add_convPrevDen_mul_rem h
  conv_lhs => rw [← mul_one ((convDen α z n : ℂ) * z - _), ← hprod, ← mul_assoc, hmulD]
  rw [Finset.prod_range_succ]; ring

/-- Exact norm of the convergent approximation error when `∀ k < n, rem α z k ≠ 0` and
`convDen α z n ≠ 0`. -/
theorem norm_sub_convergent_eq {α : ℝ × ℝ} {z : ℂ} {n : ℕ}
    (hrem : ∀ k < n, rem α z k ≠ 0) (hq : convDen α z n ≠ 0) :
    ‖z - convergent α z n‖ =
      (∏ k ∈ Finset.range (n + 1), ‖rem α z k‖) / ‖(convDen α z n : ℂ)‖ := by
  have hqC : (convDen α z n : ℂ) ≠ 0 := GaussianInt.toComplex_eq_zero.not.mpr hq
  have hsub : z - convergent α z n =
      ((-1 : ℂ) ^ n * ∏ k ∈ Finset.range (n + 1), rem α z k) / (convDen α z n : ℂ) := by
    rw [convergent_def, ← convDen_mul_sub_convNum_eq_pow_mul_prod_rem hrem]; field_simp [hqC]
  rw [hsub, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod]

/-- Upper bound `‖z - pₙ / qₙ‖ ≤ ∏_{k ≤ n} ‖rₖ‖` when `∀ k < n, rem α z k ≠ 0` and
`convDen α z n ≠ 0`. -/
theorem norm_sub_convergent_le {α : ℝ × ℝ} {z : ℂ} {n : ℕ}
    (hrem : ∀ k < n, rem α z k ≠ 0) (hq : convDen α z n ≠ 0) :
    ‖z - convergent α z n‖ ≤ ∏ k ∈ Finset.range (n + 1), ‖rem α z k‖ := by
  rw [norm_sub_convergent_eq hrem hq]
  exact div_le_self (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (one_le_norm_of_ne_zero hq)

/-- **Zero-denominator rigidity**: if `n ≥ 1`, `∀ k < n, rem α z k ≠ 0`, and `qₙ = 0`, then
`‖qₙ₋₁‖ = 1`, `‖pₙ‖ = 1`, and `∏_{k ≤ n} ‖rₖ‖ = 1`. -/
theorem zero_den_step_rigidity {α : ℝ × ℝ} {z : ℂ} {n : ℕ} (hn : 1 ≤ n)
    (hrem : ∀ k < n, rem α z k ≠ 0) (hq : convDen α z n = 0) :
    ‖(convPrevDen α z n : ℂ)‖ = 1 ∧ ‖(convNum α z n : ℂ)‖ = 1 ∧
      ∏ k ∈ Finset.range (n + 1), ‖rem α z k‖ = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hcas := convDen_mul_convPrevNum_sub α z (m + 1); rw [hq, zero_mul, zero_sub] at hcas
  have hmul : convPrevDen α z (m + 1) * convNum α z (m + 1) = (-1 : GaussianInt) ^ (m + 2) := by
    rw [pow_succ']; linear_combination -hcas
  have hmulC : (convPrevDen α z (m + 1) : ℂ) * (convNum α z (m + 1) : ℂ) =
      (-1 : ℂ) ^ (m + 2) := by
    simpa [map_mul, map_pow, map_neg, map_one] using congrArg GaussianInt.toComplex hmul
  have hnp : ‖(convPrevDen α z (m + 1) : ℂ)‖ * ‖(convNum α z (m + 1) : ℂ)‖ = 1 := by
    rw [← norm_mul, hmulC, norm_pow, norm_neg, norm_one, one_pow]
  have hqprev_ne : convPrevDen α z (m + 1) ≠ 0 := fun h0 ↦ by
    rw [h0, GaussianInt.toComplex_zero, norm_zero, zero_mul] at hnp; exact zero_ne_one hnp
  have hp_ne : convNum α z (m + 1) ≠ 0 := fun h0 ↦ by
    rw [h0, GaussianInt.toComplex_zero, norm_zero, mul_zero] at hnp; exact zero_ne_one hnp
  have := one_le_norm_of_ne_zero hqprev_ne; have := one_le_norm_of_ne_zero hp_ne
  have hqprev_eq : ‖(convPrevDen α z (m + 1) : ℂ)‖ = 1 := by nlinarith
  have hp_eq : ‖(convNum α z (m + 1) : ℂ)‖ = 1 := by nlinarith
  have herr := convDen_mul_sub_convNum_eq_pow_mul_prod_rem hrem
  rw [hq, GaussianInt.toComplex_zero, zero_mul, zero_sub] at herr
  have herr_norm := congrArg norm herr
  rw [norm_neg, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, norm_prod] at herr_norm
  exact ⟨hqprev_eq, hp_eq, herr_norm.symm.trans hp_eq⟩

/-- Whenever `∀ k < n, rem α z k ≠ 0` and `∏_{k ≤ n} ‖rₖ‖ < 1`, one has `convDen α z n ≠ 0`. -/
theorem convDen_ne_zero_of_prod_rem_lt_one {α : ℝ × ℝ} {z : ℂ} {n : ℕ}
    (hrem : ∀ k < n, rem α z k ≠ 0)
    (hlt : ∏ k ∈ Finset.range (n + 1), ‖rem α z k‖ < 1) : convDen α z n ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    intro h0; have hrig := (zero_den_step_rigidity (Nat.succ_pos m) hrem h0).2.2; linarith

/-- **Finite $\alpha$-Hurwitz continued fraction equality**: whenever `∀ k < n, rem α z k ≠ 0`
and `rem α z n = 0`, one has `convDen α z n ≠ 0` and `z = convergent α z n`. -/
theorem eq_convergent_of_rem_eq_zero {α : ℝ × ℝ} {z : ℂ} {n : ℕ}
    (hrem : ∀ k < n, rem α z k ≠ 0) (hn : rem α z n = 0) :
    convDen α z n ≠ 0 ∧ z = convergent α z n := by
  have hprod : ∏ k ∈ Finset.range (n + 1), ‖rem α z k‖ = 0 := by
    rw [Finset.prod_range_succ, hn, norm_zero, mul_zero]
  have hq : convDen α z n ≠ 0 := convDen_ne_zero_of_prod_rem_lt_one hrem (by linarith)
  have herr := norm_sub_convergent_eq hrem hq
  rw [hprod, zero_div, norm_eq_zero, sub_eq_zero] at herr; exact ⟨hq, herr⟩

/-! ### Direct `cfEval` and `GenContFract.ofSimpList` bridges -/

/-- Universal bridge between `convergent α z n` and `GenContFract.ofSimpList` over `ℂ`. -/
theorem convergent_eq_ofSimpList_convs (α : ℝ × ℝ) (z : ℂ) (n : ℕ) :
    convergent α z n =
      (ofSimpList (digit α z 0 : ℂ)
        (List.ofFn fun i : Fin n ↦ (digit α z (i.val + 1) : ℂ))).convs n := by
  let l : List GaussianInt := List.ofFn fun i : Fin n ↦ digit α z (i.val + 1)
  have hl_map : l.map GaussianInt.toComplex =
      List.ofFn fun i : Fin n ↦ (digit α z (i.val + 1) : ℂ) := by rw [List.map_ofFn]; rfl
  have hlist : List.ofFn (fun i : Fin (n + 1) ↦ digit α z i.val) = digit α z 0 :: l := by
    rw [List.ofFn_succ]; rfl
  have hnum : (convNum α z n : ℂ) =
      continuant ((digit α z 0 : ℂ) :: l.map GaussianInt.toComplex) := by
    rw [convNum_def, convMatrix_def, hlist, continuantMatrix_zero_zero]
    exact map_continuant GaussianInt.toComplex (digit α z 0 :: l)
  have hden : (convDen α z n : ℂ) = continuant (l.map GaussianInt.toComplex) := by
    rw [convDen_def, convMatrix_def, hlist, continuantMatrix_one_zero]
    exact map_continuant GaussianInt.toComplex l
  have hlen : (l.map GaussianInt.toComplex).length = n := by simp [l]
  rw [convergent_def, hnum, hden]
  conv_rhs => rw [← hl_map, ← hlen, conv_eq_num_div_den, nums_ofSimpList_length,
    dens_ofSimpList_length]

private lemma rem_inv_rem_zero {α : ℝ × ℝ} {z : ℂ} (h0 : rem α z 0 ≠ 0) :
    ∀ j : ℕ, rem α (rem α z 0)⁻¹ j = rem α z (j + 1)
  | 0 => by rw [rem_zero, rem_succ, gaussMap_of_ne_zero α h0]
  | j + 1 => by rw [rem_succ, rem_inv_rem_zero h0 j, ← rem_succ]

private lemma digit_inv_rem_zero {α : ℝ × ℝ} {z : ℂ} (h0 : rem α z 0 ≠ 0) :
    ∀ j : ℕ, digit α (rem α z 0)⁻¹ j = digit α z (j + 1)
  | 0 => by rw [digit_zero, digit_succ_of_ne_zero h0]
  | j + 1 => by rw [digit_succ, digit_succ, rem_inv_rem_zero h0 j]

private lemma list_ofFn_eq {β : Type*} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    {f : Fin m₁ → β} {g : Fin m₂ → β}
    (hfg : ∀ (i : ℕ) (h1 : i < m₁) (h2 : i < m₂), f ⟨i, h1⟩ = g ⟨i, h2⟩) :
    List.ofFn f = List.ofFn g := by
  subst hm; refine List.ext_getElem (by simp) fun i h1 _ ↦ ?_
  have hi : i < m₁ := by simpa using h1
  rw [List.getElem_ofFn, List.getElem_ofFn]; exact hfg i hi hi

/-- **Direct continued-fraction evaluation**: assuming non-termination before step `n` and
nonvanishing of all tail continuants `K(aₖ, …, aₙ)` (`1 ≤ k ≤ n`),
`convergent α z n = [a₀; a₁, …, aₙ]`. -/
theorem convergent_eq_cfEval :
    ∀ {α : ℝ × ℝ} {n : ℕ} {z : ℂ}, (∀ k < n, rem α z k ≠ 0) →
      (∀ k : ℕ, 1 ≤ k → k ≤ n →
        GenContFract.continuant
          (List.ofFn fun i : Fin (n + 1 - k) ↦ (digit α z (k + i.val) : ℂ)) ≠ 0) →
      convergent α z n = HurwitzContFract.cfEval (fun k ↦ (digit α z k : ℂ)) n
  | _, 0, z, _, _ => by rw [convergent_zero, HurwitzContFract.cfEval_zero]
  | α, n + 1, z, hrem, hcont => by
    have h0 : rem α z 0 ≠ 0 := hrem 0 (Nat.zero_lt_succ n)
    set w : ℂ := (rem α z 0)⁻¹
    have hdig : ∀ j : ℕ, digit α w j = digit α z (j + 1) := digit_inv_rem_zero h0
    have hw_rem : ∀ k < n, rem α w k ≠ 0 := fun k hk ↦ by
      rw [show w = (rem α z 0)⁻¹ from rfl, rem_inv_rem_zero h0 k]
      exact hrem (k + 1) (Nat.succ_lt_succ hk)
    have hw_cont : ∀ k : ℕ, 1 ≤ k → k ≤ n →
        GenContFract.continuant
          (List.ofFn fun i : Fin (n + 1 - k) ↦ (digit α w (k + i.val) : ℂ)) ≠ 0 :=
            fun k hk1 hkn ↦ by
      have hl := list_ofFn_eq (show n + 1 - k = (n + 1) + 1 - (k + 1) by omega)
        (f := fun i : Fin (n + 1 - k) ↦ (digit α w (k + i.val) : ℂ))
        (g := fun i : Fin ((n + 1) + 1 - (k + 1)) ↦ (digit α z ((k + 1) + i.val) : ℂ))
        fun i _ _ ↦ by dsimp; rw [hdig, show k + i + 1 = k + 1 + i by omega]
      rw [hl]; exact hcont (k + 1) (by omega) (by omega)
    have hmat : convMatrix α z (n + 1) = simpStepMatrix (digit α z 0) * convMatrix α w n := by
      rw [convMatrix_def, convMatrix_def, List.ofFn_succ, continuantMatrix_cons]
      congr 2; exact list_ofFn_eq rfl fun i _ _ ↦ (hdig i).symm
    have hp : convNum α z (n + 1) = digit α z 0 * convNum α w n + convDen α w n := by
      rw [convNum_def, hmat, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, simpStepMatrix_zero_zero, simpStepMatrix_zero_one, one_mul]; rfl
    have hq : convDen α z (n + 1) = convNum α w n := by
      rw [convDen_def, hmat, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [Fin.isValue, simpStepMatrix_one_zero, simpStepMatrix_one_one, one_mul, zero_mul,
        add_zero]; rfl
    have hq1_ne : (convNum α w n : ℂ) ≠ 0 := by
      rw [convNum_def, convMatrix_def, continuantMatrix_zero_zero,
        map_continuant GaussianInt.toComplex, List.map_ofFn]
      have hl := list_ofFn_eq (show n + 1 = (n + 1) + 1 - 1 by omega)
        (f := GaussianInt.toComplex ∘ fun i : Fin (n + 1) ↦ digit α w i.val)
        (g := fun i : Fin ((n + 1) + 1 - 1) ↦ (digit α z (1 + i.val) : ℂ))
        fun i _ _ ↦ by dsimp; rw [hdig, add_comm 1 i]
      rw [hl]; exact hcont 1 le_rfl (Nat.le_add_left 1 n)
    have hqw_ne : (convDen α w n : ℂ) ≠ 0 := by
      cases n with
      | zero => simp [GaussianInt.toComplex_one]
      | succ m =>
        rw [convDen_def, convMatrix_def, List.ofFn_succ, continuantMatrix_one_zero,
          map_continuant GaussianInt.toComplex, List.map_ofFn]
        have hl := list_ofFn_eq (show m + 1 = (m + 1 + 1) + 1 - 2 by omega)
          (f := GaussianInt.toComplex ∘ fun i : Fin (m + 1) ↦ digit α w i.succ.val)
          (g := fun i : Fin ((m + 1 + 1) + 1 - 2) ↦ (digit α z (2 + i.val) : ℂ))
          fun i _ _ ↦ by dsimp; rw [hdig, show i + 1 + 1 = 2 + i by omega]
        rw [hl]; exact hcont 2 (by omega) (by omega)
    have hshift : (fun k ↦ (digit α w k : ℂ)) = (fun k ↦ (digit α z (k + 1) : ℂ)) :=
      funext fun k ↦ congrArg (GaussianInt.toComplex ·) (hdig k)
    rw [convergent_def, hp, hq, GaussianInt.toComplex_add, GaussianInt.toComplex_mul,
      HurwitzContFract.cfEval_succ, ← hshift, ← convergent_eq_cfEval hw_rem hw_cont, convergent_def]
    field_simp [hq1_ne, hqw_ne]

/-! ### Sharp corner exclusion, two-step contraction, and convergence -/

/-- The unique irrational corner `(1 - √3 / 2, 1 / 2) ∈ D \ D°` where two-step contraction
fails and convergent denominators vanish periodically. -/
noncomputable def excludedCorner : ℝ × ℝ := (1 - Real.sqrt 3 / 2, 1 / 2)

theorem excludedCorner_def : excludedCorner = (1 - Real.sqrt 3 / 2, 1 / 2) := rfl

private lemma sqrt_three_bounds : (1 : ℝ) < Real.sqrt 3 ∧ Real.sqrt 3 < 2 :=
  ⟨by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num),
   by rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)⟩

theorem excludedCorner_mem_admissibleSet : excludedCorner ∈ admissibleSet := by
  rw [excludedCorner_def, mem_admissibleSet_iff]
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have ⟨h1, _⟩ := sqrt_three_bounds
  refine ⟨?_, ?_, ?_, ?_⟩ <;> dsimp only <;> nlinarith

theorem excludedCorner_fst_not_rat : ¬ ∃ q : ℚ, (q : ℝ) = excludedCorner.1 := by
  rintro ⟨q, hq⟩; rw [excludedCorner_def] at hq
  set r : ℚ := 2 * (1 - q)
  have hr : (r : ℝ) = Real.sqrt ((3 : ℕ) : ℝ) := by
    simp only [r, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_sub, Rat.cast_one, hq]; norm_num; ring
  exact (Nat.prime_three.irrational_sqrt).ne_rat r hr.symm

/-- **Sharp Corner-Exclusion Theorem**: if $\alpha \in \mathcal{D}$, $v \in \overline{U_\alpha}
\cap S^1$, and $v^{-1} - b \in \overline{U_\alpha} \cap S^1$, then $\alpha = (1 - \sqrt{3}/2, 1/2)$
and $\mathrm{Re}(v) = -\sqrt{3}/2$. -/
theorem eq_excludedCorner_of_mem_closure_square_inter_sphere {α : ℝ × ℝ}
    (hα : α ∈ admissibleSet) {v : ℂ} (hv : v ∈ closure (square α)) (hvnorm : ‖v‖ = 1)
    {b : GaussianInt} (hw : v⁻¹ - (b : ℂ) ∈ closure (square α))
    (hwnorm : ‖v⁻¹ - (b : ℂ)‖ = 1) :
    α = excludedCorner ∧ v.re = -Real.sqrt 3 / 2 := by
  have ⟨hα2, hvre_sq, _⟩ :=
    corner_inv_sub_eq_of_mem_closure_square_inter_sphere hα hv hvnorm hw hwnorm
  have hv_c := eq_corner_of_mem_closure_square_inter_sphere hα hv hvnorm
  have hre_cases : v.re = α.1 - 1 ∨ v.re = α.1 := by
    rcases hv_c with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inl h
  have hα00 : α.1 ^ 2 + α.2 ^ 2 < 1 := (mem_admissibleSet_iff.mp hα).1
  have hvre_eq : v.re = α.1 - 1 := by
    rcases hre_cases with h | h
    · exact h
    · exfalso; rw [← h, hα2] at hα00; norm_num at hα00; linarith
  have hvre_neg : v.re < 0 := by linarith [fst_lt_one_of_mem_admissibleSet hα]
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hvre : v.re = -Real.sqrt 3 / 2 := by
    have hprod : (v.re - -Real.sqrt 3 / 2) * (v.re + -Real.sqrt 3 / 2) = 0 := by nlinarith
    rcases mul_eq_zero.mp hprod with h | h
    · linarith
    · exfalso; have ⟨h1, _⟩ := sqrt_three_bounds; linarith
  refine ⟨Prod.ext ?_ hα2, hvre⟩; rw [excludedCorner_def]; linarith

/-- **Sharp Two-Step Compactness Contraction**: for every $\alpha \in \mathcal{D} \setminus
\{(1 - \sqrt{3}/2, 1/2)\}$, there exists $c \in (0, 1)$ with $\|w\|\,\|T_\alpha(w)\| \le c$ on
$U_\alpha^*$. -/
theorem exists_norm_mul_gaussMap_le_lt_one_of_ne_excludedCorner {α : ℝ × ℝ}
    (hα : α ∈ admissibleSet) (hne : α ≠ excludedCorner) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ c := by
  classical
  have hcl_le : ∀ u ∈ closure (square α), ‖u‖ ≤ 1 := fun _ hu ↦
    norm_le_one_of_mem_closure_square_of_mem_admissibleSet hα hu
  let A : Set ℂ := closure (square α) ∩ {w : ℂ | 1 / 2 ≤ ‖w‖}
  have hA_cpt : IsCompact A :=
    (isCompact_closure_square α).inter_right (isClosed_le continuous_const continuous_norm)
  let K : GaussianInt → Set ℂ := fun b ↦ A ∩ (fun w : ℂ ↦ w⁻¹ - (b : ℂ)) ⁻¹' closure (square α)
  have hK_cpt : ∀ b : GaussianInt, IsCompact (K b) := fun b ↦ by
    have hcont : ContinuousOn (fun w : ℂ ↦ w⁻¹ - (b : ℂ)) A :=
      (continuousOn_inv₀.mono fun w hw h0 ↦ by
        have hge : 1 / 2 ≤ ‖w‖ := hw.2; rw [h0, norm_zero] at hge; norm_num at hge).sub
        continuousOn_const
    exact hA_cpt.of_isClosed_subset
      (hcont.preimage_isClosed_of_isClosed hA_cpt.isClosed isClosed_closure) Set.inter_subset_left
  let f : GaussianInt → ℂ → ℝ := fun b w ↦ ‖1 - (b : ℂ) * w‖
  have hf_cont : ∀ b : GaussianInt, Continuous (f b) := fun b ↦
    (continuous_const.sub (continuous_const.mul continuous_id)).norm
  let M : GaussianInt → ℝ := fun b ↦
    if h : (K b).Nonempty then
      f b ((hK_cpt b).exists_isMaxOn h (hf_cont b).continuousOn).choose
    else 1 / 2
  have hM_lt : ∀ b : GaussianInt, M b < 1 := fun b ↦ by
    dsimp only [M]; split_ifs with hneK
    · set v : ℂ := ((hK_cpt b).exists_isMaxOn hneK (hf_cont b).continuousOn).choose
      have hv_mem := ((hK_cpt b).exists_isMaxOn hneK (hf_cont b).continuousOn).choose_spec.1
      have hv_ne : v ≠ 0 := fun h0 ↦ by
        have hge : 1 / 2 ≤ ‖v‖ := hv_mem.1.2; rw [h0, norm_zero] at hge; norm_num at hge
      have hv_le := hcl_le v hv_mem.1.1; have hw_le := hcl_le _ hv_mem.2
      have hfb_le : f b v ≤ 1 := by
        rw [show f b v = ‖v‖ * ‖v⁻¹ - (b : ℂ)‖ from (norm_mul_inv_sub_eq hv_ne).symm]
        nlinarith [norm_nonneg v, norm_nonneg (v⁻¹ - (b : ℂ))]
      refine lt_of_le_of_ne hfb_le fun h1 ↦ hne ?_
      rw [show f b v = ‖v‖ * ‖v⁻¹ - (b : ℂ)‖ from (norm_mul_inv_sub_eq hv_ne).symm] at h1
      have hv1 : ‖v‖ = 1 := by nlinarith [norm_nonneg v, norm_nonneg (v⁻¹ - (b : ℂ))]
      have hw1 : ‖v⁻¹ - (b : ℂ)‖ = 1 := by nlinarith [norm_nonneg v, norm_nonneg (v⁻¹ - (b : ℂ))]
      exact (eq_excludedCorner_of_mem_closure_square_inter_sphere hα hv_mem.1.1 hv1 hv_mem.2 hw1).1
    · norm_num
  let B : Finset GaussianInt :=
    ((Finset.Icc (-3 : ℤ) 3) ×ˢ (Finset.Icc (-3 : ℤ) 3)).image fun p ↦ (⟨p.1, p.2⟩ : GaussianInt)
  have hB0 : (0 : GaussianInt) ∈ B :=
    Finset.mem_image.mpr ⟨(0, 0), Finset.mem_product.mpr ⟨by simp, by simp⟩, rfl⟩
  let c : ℝ := max (1 / 2) ((B.image M).max' (Finset.Nonempty.image ⟨0, hB0⟩ M))
  have hc01 : c ∈ Set.Ioo (0 : ℝ) 1 := by
    refine ⟨lt_of_lt_of_le (by norm_num) (le_max_left _ _), max_lt (by norm_num) ?_⟩
    rw [Finset.max'_lt_iff]; rintro y hy
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hy; exact hM_lt b
  refine ⟨c, hc01, fun w hw ↦ ?_⟩
  by_cases hw_half : ‖w‖ < 1 / 2
  · have hTw :=
      norm_le_one_of_mem_square_of_mem_admissibleSet hα (gaussMap_mem_square_of_ne_zero hw.2)
    exact (show ‖w‖ * ‖gaussMap α w‖ ≤ 1 / 2 by nlinarith [norm_nonneg (gaussMap α w)]).trans
      (le_max_left _ _)
  · have hw_ge : 1 / 2 ≤ ‖w‖ := not_lt.mp hw_half
    set b : GaussianInt := round α w⁻¹
    have hTw_eq : gaussMap α w = w⁻¹ - (b : ℂ) := gaussMap_of_ne_zero α hw.2
    have hTw_cl : w⁻¹ - (b : ℂ) ∈ closure (square α) :=
      subset_closure (hTw_eq ▸ gaussMap_mem_square_of_ne_zero hw.2)
    have hwK : w ∈ K b := ⟨⟨subset_closure hw.1, hw_ge⟩, hTw_cl⟩
    have hb_norm_le : ‖(b : ℂ)‖ ≤ 3 := by
      have htri := norm_sub_le w⁻¹ (w⁻¹ - (b : ℂ)); rw [sub_sub_cancel] at htri
      have hwinv : ‖w⁻¹‖ ≤ 2 := by
        rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr hw.2) (by norm_num)]; linarith
      linarith [hcl_le _ hTw_cl]
    have hb_sq : b.norm ≤ 9 := by
      exact_mod_cast (show (b.norm : ℝ) ≤ 9 by
        rw [← HurwitzContFract.norm_toComplex_sq_eq_norm]; nlinarith [norm_nonneg (b : ℂ)])
    have hb_mem : ∀ x y : ℤ, x ^ 2 + y ^ 2 ≤ 9 → x ∈ Finset.Icc (-3 : ℤ) 3 := fun x y hxy ↦ by
      rw [Finset.mem_Icc]; have := sq_nonneg y; constructor <;> nlinarith
    have hbB : b ∈ B := Finset.mem_image.mpr ⟨(b.re, b.im), Finset.mem_product.mpr
      ⟨hb_mem b.re b.im (by rwa [← GaussianInt.norm_eq_sq_add_sq]),
       hb_mem b.im b.re (by rw [add_comm, ← GaussianInt.norm_eq_sq_add_sq]; exact hb_sq)⟩,
      Zsqrtd.ext rfl rfl⟩
    have hneK : (K b).Nonempty := ⟨w, hwK⟩
    have hf_le_M : f b w ≤ M b := by
      dsimp only [M]; split_ifs
      exact ((hK_cpt b).exists_isMaxOn hneK (hf_cont b).continuousOn).choose_spec.2 hwK
    rw [hTw_eq, norm_mul_inv_sub_eq hw.2]
    exact hf_le_M.trans
      ((Finset.le_max' (B.image M) (M b) (Finset.mem_image_of_mem M hbB)).trans (le_max_right _ _))

/-- Immediate corollary of two-step contraction for $\alpha \in \mathcal{D}^\circ$. -/
theorem exists_norm_mul_gaussMap_le_lt_one_of_mem_strictAdmissibleSet {α : ℝ × ℝ}
    (hα : α ∈ strictAdmissibleSet) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ c := by
  refine exists_norm_mul_gaussMap_le_lt_one_of_ne_excludedCorner
    (strictAdmissibleSet_subset_admissibleSet hα) fun heq ↦ ?_
  subst heq; have h10 := (mem_strictAdmissibleSet_iff.mp hα).2.1
  rw [excludedCorner_def] at h10; have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Immediate corollary of two-step contraction for $\alpha \in \mathcal{D}$ with
$\alpha_1 \in \mathbb{Q}$. -/
theorem exists_norm_mul_gaussMap_le_lt_one_of_rat_fst {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (hq : ∃ q : ℚ, (q : ℝ) = α.1) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ c :=
  exists_norm_mul_gaussMap_le_lt_one_of_ne_excludedCorner hα fun heq ↦
    excludedCorner_fst_not_rat (heq ▸ hq)

section Contraction

/-- Exponential remainder-product decay under unit-disk containment and two-step contraction. -/
theorem prod_rem_le_of_contraction {α : ℝ × ℝ} (hu : ∀ u ∈ square α, ‖u‖ ≤ 1)
    {c : ℝ} (hc01 : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ c) :
    ∀ {z : ℂ} {n : ℕ}, (∀ k < n, rem α z k ≠ 0) →
      ∏ k ∈ Finset.range (n + 1), ‖rem α z k‖ ≤ c ^ ((n + 1) / 2)
  | z, 0, _ => by simpa using hu (rem α z 0) (rem_mem_square α z 0)
  | z, 1, hrem => by
    rw [Finset.prod_range_succ, Finset.prod_range_one, rem_succ,
      show (1 + 1) / 2 = 1 by rfl, pow_one]
    exact hc (rem α z 0) ⟨rem_mem_square α z 0, hrem 0 Nat.zero_lt_one⟩
  | z, n + 2, hrem => by
    have ih := prod_rem_le_of_contraction hu hc01 hc (z := z) (n := n) fun k hk ↦ hrem k (by omega)
    have hstep : ‖rem α z (n + 1)‖ * ‖rem α z (n + 2)‖ ≤ c := by
      rw [rem_succ α z (n + 1)]
      exact hc (rem α z (n + 1)) ⟨rem_mem_square α z (n + 1), hrem (n + 1) (Nat.lt_succ_self _)⟩
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc,
      show (n + 2 + 1) / 2 = (n + 1) / 2 + 1 by omega, pow_succ]
    exact mul_le_mul ih hstep (by positivity) (pow_nonneg hc01.1.le _)

/-- Nonvanishing of convergent denominators under unit-disk containment and two-step contraction.
-/
theorem convDen_ne_zero_of_contraction {α : ℝ × ℝ} (hu : ∀ u ∈ square α, ‖u‖ ≤ 1)
    {c : ℝ} (hc01 : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ c)
    {z : ℂ} {n : ℕ} (hrem : ∀ k < n, rem α z k ≠ 0) : convDen α z n ≠ 0 := by
  cases n with
  | zero => simp
  | succ m =>
    exact convDen_ne_zero_of_prod_rem_lt_one hrem
      ((prod_rem_le_of_contraction hu hc01 hc hrem).trans_lt
        (pow_lt_one₀ hc01.1.le hc01.2 (by omega)))

/-- Exponential convergent error bound under unit-disk containment and two-step contraction. -/
theorem norm_sub_convergent_le_of_contraction {α : ℝ × ℝ} (hu : ∀ u ∈ square α, ‖u‖ ≤ 1)
    {c : ℝ} (hc01 : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ c)
    {z : ℂ} {n : ℕ} (hrem : ∀ k < n, rem α z k ≠ 0) :
    ‖z - convergent α z n‖ ≤ c ^ ((n + 1) / 2) :=
  (norm_sub_convergent_le hrem (convDen_ne_zero_of_contraction hu hc01 hc hrem)).trans
    (prod_rem_le_of_contraction hu hc01 hc hrem)

/-- Convergence of `convergent α z n → z` under unit-disk containment and two-step contraction. -/
theorem tendsto_convergent_of_contraction {α : ℝ × ℝ} (hu : ∀ u ∈ square α, ‖u‖ ≤ 1)
    {c : ℝ} (hc01 : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ c)
    {z : ℂ} (hrem : ∀ k : ℕ, rem α z k ≠ 0) : Tendsto (convergent α z) atTop (nhds z) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hhalf : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨2 * b, fun n hn ↦ by omega⟩
  refine squeeze_zero (g := fun n : ℕ ↦ c ^ ((n + 1) / 2)) (fun _ ↦ norm_nonneg _)
    (fun _ ↦ ?_) ((tendsto_pow_atTop_nhds_zero_of_lt_one hc01.1.le hc01.2).comp hhalf)
  rw [norm_sub_rev]
  exact norm_sub_convergent_le_of_contraction hu hc01 hc fun k _ ↦ hrem k

/-- Agreement `convergent α z n = cfEval ... n` under unit-disk containment and two-step
contraction. -/
theorem convergent_eq_cfEval_of_contraction {α : ℝ × ℝ} (hu : ∀ u ∈ square α, ‖u‖ ≤ 1)
    {c : ℝ} (hc01 : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ c)
    {z : ℂ} {n : ℕ} (hrem : ∀ k < n, rem α z k ≠ 0) :
    convergent α z n = HurwitzContFract.cfEval (fun k ↦ (digit α z k : ℂ)) n := by
  refine convergent_eq_cfEval hrem fun k hk1 hkn ↦ ?_
  set u : ℂ := rem α z (k - 1); set m : ℕ := n + 1 - k
  have hu_sq : u ∈ square α := rem_mem_square α z (k - 1)
  have hu_rem : ∀ j < m, rem α u j ≠ 0 := fun j hj ↦ by
    rw [show u = rem α z (k - 1) from rfl, rem_rem]; exact hrem (k - 1 + j) (by omega)
  have hden_ne : (convDen α u m : ℂ) ≠ 0 :=
    GaussianInt.toComplex_eq_zero.not.mpr (convDen_ne_zero_of_contraction hu hc01 hc hu_rem)
  have hden_eq : (convDen α u m : ℂ) =
      GenContFract.continuant (List.ofFn fun i : Fin m ↦ (digit α z (k + i.val) : ℂ)) := by
    rw [convDen_eq_prefixDen hu_sq, prefixDen_def, prefixMatrix_def, continuantMatrix_one_zero,
      map_continuant GaussianInt.toComplex, List.map_ofFn]
    congr 1
    exact list_ofFn_eq rfl fun i _ _ ↦ by
      dsimp; rw [show u = rem α z (k - 1) from rfl, ← digit_add_succ_eq_digit_rem,
        show k - 1 + i + 1 = k + i by omega]
  rwa [← hden_eq]

/-- Convergence `cfEval ... n → z` under unit-disk containment and two-step contraction. -/
theorem tendsto_cfEval_of_contraction {α : ℝ × ℝ} (hu : ∀ u ∈ square α, ‖u‖ ≤ 1)
    {c : ℝ} (hc01 : c ∈ Set.Ioo (0 : ℝ) 1)
    (hc : ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ c)
    {z : ℂ} (hrem : ∀ k : ℕ, rem α z k ≠ 0) :
    Tendsto (fun n ↦ HurwitzContFract.cfEval (fun k ↦ (digit α z k : ℂ)) n) atTop (nhds z) :=
  (tendsto_convergent_of_contraction hu hc01 hc hrem).congr fun _ ↦
    convergent_eq_cfEval_of_contraction hu hc01 hc fun k _ ↦ hrem k

end Contraction

section AdmissibleConvergence

/-- Remainder-product exponential decay on $\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$. -/
theorem prod_rem_le_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (hne : α ≠ excludedCorner) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ (z : ℂ) (n : ℕ), (∀ k < n, rem α z k ≠ 0) →
      ∏ k ∈ Finset.range (n + 1), ‖rem α z k‖ ≤ c ^ ((n + 1) / 2) := by
  obtain ⟨c, hc01, hc⟩ := exists_norm_mul_gaussMap_le_lt_one_of_ne_excludedCorner hα hne
  exact ⟨c, hc01, fun _ _ hrem ↦ prod_rem_le_of_contraction
    (fun _ hu ↦ norm_le_one_of_mem_square_of_mem_admissibleSet hα hu) hc01 hc hrem⟩

/-- Nonvanishing of convergent denominators on $\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$.
-/
theorem convDen_ne_zero_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (hne : α ≠ excludedCorner) {z : ℂ} {n : ℕ} (hrem : ∀ k < n, rem α z k ≠ 0) :
    convDen α z n ≠ 0 := by
  obtain ⟨c, hc01, hc⟩ := exists_norm_mul_gaussMap_le_lt_one_of_ne_excludedCorner hα hne
  exact convDen_ne_zero_of_contraction
    (fun _ hu ↦ norm_le_one_of_mem_square_of_mem_admissibleSet hα hu) hc01 hc hrem

/-- Exponential error bound for convergents on $\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$.
-/
theorem norm_sub_convergent_le_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (hne : α ≠ excludedCorner) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ (z : ℂ) (n : ℕ), (∀ k < n, rem α z k ≠ 0) →
      ‖z - convergent α z n‖ ≤ c ^ ((n + 1) / 2) := by
  obtain ⟨c, hc01, hc⟩ := exists_norm_mul_gaussMap_le_lt_one_of_ne_excludedCorner hα hne
  exact ⟨c, hc01, fun _ _ hrem ↦ norm_sub_convergent_le_of_contraction
    (fun _ hu ↦ norm_le_one_of_mem_square_of_mem_admissibleSet hα hu) hc01 hc hrem⟩

/-- **Convergence of $\alpha$-Hurwitz continued fractions**: for every
$\alpha \in \mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$ and Gaussian irrational $z$,
`convergent α z n → z`. -/
theorem tendsto_convergent_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (hne : α ≠ excludedCorner) {z : ℂ} (hz : ¬ GaussianInt.IsGaussianRational z) :
    Tendsto (convergent α z) atTop (nhds z) := by
  obtain ⟨c, hc01, hc⟩ := exists_norm_mul_gaussMap_le_lt_one_of_ne_excludedCorner hα hne
  exact tendsto_convergent_of_contraction
    (fun _ hu ↦ norm_le_one_of_mem_square_of_mem_admissibleSet hα hu) hc01 hc
    (rem_ne_zero_of_not_isGaussianRational α hz)

/-- Agreement between `convergent` and `cfEval` on $\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$
before termination. -/
theorem convergent_eq_cfEval_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (hne : α ≠ excludedCorner) {z : ℂ} {n : ℕ} (hrem : ∀ k < n, rem α z k ≠ 0) :
    convergent α z n = HurwitzContFract.cfEval (fun k ↦ (digit α z k : ℂ)) n := by
  obtain ⟨c, hc01, hc⟩ := exists_norm_mul_gaussMap_le_lt_one_of_ne_excludedCorner hα hne
  exact convergent_eq_cfEval_of_contraction
    (fun _ hu ↦ norm_le_one_of_mem_square_of_mem_admissibleSet hα hu) hc01 hc hrem

/-- Convergence `cfEval ... n → z` on $\mathcal{D} \setminus \{(1 - \sqrt{3}/2, 1/2)\}$ for every
Gaussian irrational. -/
theorem tendsto_cfEval_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    (hne : α ≠ excludedCorner) {z : ℂ} (hz : ¬ GaussianInt.IsGaussianRational z) :
    Tendsto (fun n ↦ HurwitzContFract.cfEval (fun k ↦ (digit α z k : ℂ)) n) atTop (nhds z) := by
  obtain ⟨c, hc01, hc⟩ := exists_norm_mul_gaussMap_le_lt_one_of_ne_excludedCorner hα hne
  exact tendsto_cfEval_of_contraction
    (fun _ hu ↦ norm_le_one_of_mem_square_of_mem_admissibleSet hα hu) hc01 hc
    (rem_ne_zero_of_not_isGaussianRational α hz)

/-- Finite exact evaluation on all of $\mathcal{D}$ (including `excludedCorner`): every Gaussian
rational terminates at a minimal index $n_0$ with `convDen α z n₀ ≠ 0` and
`z = convergent α z n₀`. -/
theorem eq_convergent_of_mem_admissibleSet {α : ℝ × ℝ} (hα : α ∈ admissibleSet)
    {z : ℂ} (hz : GaussianInt.IsGaussianRational z) :
    ∃ n₀ : ℕ, (∀ k < n₀, rem α z k ≠ 0) ∧ rem α z n₀ = 0 ∧
      convDen α z n₀ ≠ 0 ∧ z = convergent α z n₀ := by
  classical
  have hex : ∃ n : ℕ, rem α z n = 0 := (isGaussianRational_iff_exists_rem_eq_zero hα).mp hz
  let n₀ : ℕ := Nat.find hex
  have hn₀ : rem α z n₀ = 0 := Nat.find_spec hex
  have hmin : ∀ k < n₀, rem α z k ≠ 0 := fun k hk ↦ Nat.find_min hex hk
  obtain ⟨hq, hz_eq⟩ := eq_convergent_of_rem_eq_zero hmin hn₀
  exact ⟨n₀, hmin, hn₀, hq, hz_eq⟩

end AdmissibleConvergence

/-! ### Witnesses and sharpness examples -/

/-- Rational boundary corner witness at $\alpha = (2/5, 1/5) \in \mathcal{D} \cap \mathbb{Q}^2$
and $v = -3/5 - 4i/5$: `‖q₀‖ = ‖q₁‖ = ‖q₂‖ = 1`, `rem α v 3 = 0`, and `convergent α v 3 = v`. -/
theorem corner_growth_failure_two_fifths_one_fifth :
    let α : ℝ × ℝ := (2 / 5, 1 / 5)
    let v : ℂ := ⟨-3 / 5, -4 / 5⟩
    ‖(convDen α v 0 : ℂ)‖ = 1 ∧ ‖(convDen α v 1 : ℂ)‖ = 1 ∧
      ‖(convDen α v 2 : ℂ)‖ = 1 ∧ rem α v 3 = 0 ∧ convergent α v 3 = v := by
  intro α v
  have ha0 : digit α v 0 = 0 :=
    mem_square_iff_round_eq_zero.mp corner_mem_square_two_fifths_one_fifth.1
  have hr0 : rem α v 0 = v := by
    rw [rem_zero, ← digit_zero, ha0, GaussianInt.toComplex_zero, sub_zero]
  have hr0_ne : rem α v 0 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [hr0] at hre; norm_num [v] at hre
  have hv_inv : v⁻¹ = ⟨-3 / 5, 4 / 5⟩ :=
    (eq_inv_of_mul_eq_one_right (by apply Complex.ext <;> norm_num [v])).symm
  have hround1 : round α v⁻¹ = ⟨0, 1⟩ := by
    rw [hv_inv, round_eq_iff]; norm_num [α, GaussianInt.toComplex_def]
  have ha1 : digit α v 1 = ⟨0, 1⟩ := by rw [digit_succ_of_ne_zero hr0_ne, hr0, hround1]
  have hr1 : rem α v 1 = ⟨-3 / 5, -1 / 5⟩ := by
    rw [rem_succ, hr0, gaussMap_of_ne_zero α (hr0 ▸ hr0_ne), hround1, hv_inv]
    apply Complex.ext <;> norm_num [GaussianInt.toComplex_def]
  have hr1_ne : rem α v 1 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [hr1] at hre; norm_num at hre
  have hr1_inv : (rem α v 1)⁻¹ = ⟨-3 / 2, 1 / 2⟩ :=
    (eq_inv_of_mul_eq_one_right (by apply Complex.ext <;> rw [hr1] <;> norm_num)).symm
  have hround2 : round α (rem α v 1)⁻¹ = ⟨-1, 1⟩ := by
    rw [hr1_inv, round_eq_iff]; norm_num [α, GaussianInt.toComplex_def]
  have ha2 : digit α v 2 = ⟨-1, 1⟩ := by rw [digit_succ_of_ne_zero hr1_ne, hround2]
  have hr2 : rem α v 2 = ⟨-1 / 2, -1 / 2⟩ := by
    rw [rem_succ, gaussMap_of_ne_zero α hr1_ne, hround2, hr1_inv]
    apply Complex.ext <;> norm_num [GaussianInt.toComplex_def]
  have hr2_ne : rem α v 2 ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; rw [hr2] at hre; norm_num at hre
  have hr2_inv : (rem α v 2)⁻¹ = ((⟨-1, 1⟩ : GaussianInt) : ℂ) :=
    (eq_inv_of_mul_eq_one_right (by
      apply Complex.ext <;> rw [hr2] <;> norm_num [GaussianInt.toComplex_def])).symm
  have hround3 : round α (rem α v 2)⁻¹ = ⟨-1, 1⟩ := by
    rw [hr2_inv, round_eq_iff, sub_self]; norm_num [α]
  have hr3 : rem α v 3 = 0 := by
    rw [rem_succ, gaussMap_of_ne_zero α hr2_ne, hround3, hr2_inv, sub_self]
  have hq0 : convDen α v 0 = 1 := convDen_zero α v
  have hq1 : convDen α v 1 = ⟨0, 1⟩ := by rw [convDen_succ, hq0, convPrevDen_zero, ha1]; ring
  have hq2 : convDen α v 2 = ⟨0, -1⟩ := by
    rw [convDen_succ, convPrevDen_succ, hq1, hq0, ha2]; decide
  have hprev : ∀ k < 3, rem α v k ≠ 0 := fun k hk ↦ by interval_cases k <;> assumption
  exact ⟨by rw [hq0, GaussianInt.toComplex_one, norm_one],
    by rw [hq1]; simp [GaussianInt.toComplex_def],
    by rw [hq2]; simp [GaussianInt.toComplex_def], hr3,
    (eq_convergent_of_rem_eq_zero hprev hr3).2.symm⟩

private lemma gaussianInt_I_sq : (⟨0, 1⟩ : GaussianInt) * ⟨0, 1⟩ = -1 := by decide

private lemma simpStepMatrix_I_cube :
    simpStepMatrix (⟨0, 1⟩ : GaussianInt) *
      (simpStepMatrix (⟨0, 1⟩ : GaussianInt) * simpStepMatrix (⟨0, 1⟩ : GaussianInt)) =
      (⟨0, 1⟩ : GaussianInt) • (1 : Matrix (Fin 2) (Fin 2) GaussianInt) := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, gaussianInt_I_sq]

private lemma simpStepMatrix_zero_I_I_one_zero :
    (simpStepMatrix (0 : GaussianInt) * simpStepMatrix (⟨0, 1⟩ : GaussianInt) *
      simpStepMatrix (⟨0, 1⟩ : GaussianInt)) 1 0 = 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_two, gaussianInt_I_sq]

private lemma excludedCorner_z0_mem :
    (⟨-Real.sqrt 3 / 2, -1 / 2⟩ : ℂ) ∈ irrationalSquare excludedCorner := by
  have ⟨h1, h2⟩ := sqrt_three_bounds
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, fun hrat ↦ ?_⟩
  · rw [mem_square_iff, excludedCorner_def]; dsimp only
    exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  · have hsum := hrat.add hrat.conj
    have heq : (⟨-Real.sqrt 3 / 2, -1 / 2⟩ : ℂ) +
        starRingEnd ℂ ⟨-Real.sqrt 3 / 2, -1 / 2⟩ = ((-Real.sqrt 3 : ℝ) : ℂ) := by
      apply Complex.ext <;> simp
    rw [heq] at hsum
    exact (GaussianInt.isGaussianRational_realCast_iff.mp hsum)
      (Nat.prime_three.irrational_sqrt).neg

private lemma excludedCorner_z0_fixed :
    gaussMap excludedCorner ⟨-Real.sqrt 3 / 2, -1 / 2⟩ = ⟨-Real.sqrt 3 / 2, -1 / 2⟩ ∧
      round excludedCorner (⟨-Real.sqrt 3 / 2, -1 / 2⟩ : ℂ)⁻¹ = ⟨0, 1⟩ := by
  have ⟨h1, h2⟩ := sqrt_three_bounds
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : (⟨-Real.sqrt 3 / 2, -1 / 2⟩ : ℂ) ≠ 0 :=
    ne_zero_of_mem_irrationalSquare excludedCorner_z0_mem
  have hinv : (⟨-Real.sqrt 3 / 2, -1 / 2⟩ : ℂ)⁻¹ = ⟨-Real.sqrt 3 / 2, 1 / 2⟩ :=
    (eq_inv_of_mul_eq_one_right (by apply Complex.ext <;> simp <;> linarith)).symm
  have hround : round excludedCorner (⟨-Real.sqrt 3 / 2, -1 / 2⟩ : ℂ)⁻¹ = ⟨0, 1⟩ := by
    rw [hinv, round_eq_iff, excludedCorner_def]
    simp only [GaussianInt.toComplex_def, Complex.sub_re, Complex.sub_im, Int.cast_zero,
      Int.cast_one, zero_add, one_mul, Complex.I_re, Complex.I_im, Set.mem_Ico]
    exact ⟨⟨by linarith, by linarith⟩, ⟨by norm_num, by norm_num⟩⟩
  refine ⟨?_, hround⟩
  rw [gaussMap_of_ne_zero _ hne, hround, hinv]
  apply Complex.ext <;> simp [GaussianInt.toComplex_def]; norm_num

/-- **Sharpness at `excludedCorner`**: at $\alpha = (1 - \sqrt{3}/2, 1/2)$,
$z_0 = -\sqrt{3}/2 - i/2 \in U_\alpha'$ is fixed under $T_\alpha$, has constant positive digits
$i$, vanishes at every denominator $q_{3k+2}(z_0) = 0$, and neither `convergent α z₀` nor
`cfEval` converges to `z₀`. -/
theorem excludedCorner_divergent_witness :
    let α : ℝ × ℝ := excludedCorner
    let z₀ : ℂ := ⟨-Real.sqrt 3 / 2, -1 / 2⟩
    z₀ ∈ irrationalSquare α ∧ (∀ n : ℕ, rem α z₀ n = z₀) ∧ digit α z₀ 0 = 0 ∧
      (∀ n : ℕ, digit α z₀ (n + 1) = ⟨0, 1⟩) ∧ (∀ k : ℕ, convDen α z₀ (3 * k + 2) = 0) ∧
      ¬ Tendsto (convergent α z₀) atTop (nhds z₀) ∧
      ¬ Tendsto (fun n ↦ HurwitzContFract.cfEval (fun k ↦ (digit α z₀ k : ℂ)) n)
        atTop (nhds z₀) := by
  intro α z₀
  have hz₀_mem := excludedCorner_z0_mem
  have hz₀_ne : z₀ ≠ 0 := ne_zero_of_mem_irrationalSquare hz₀_mem
  have ⟨hT, hround_inv⟩ := excludedCorner_z0_fixed
  have hrem : ∀ n : ℕ, rem α z₀ n = z₀ := fun n ↦ by
    rw [rem_of_mem_square hz₀_mem.1, Function.iterate_fixed hT]
  have ha0 : digit α z₀ 0 = 0 := mem_square_iff_round_eq_zero.mp hz₀_mem.1
  have ha_succ : ∀ n : ℕ, digit α z₀ (n + 1) = ⟨0, 1⟩ := fun n ↦ by
    rw [digit_succ_of_ne_zero (by rw [hrem n]; exact hz₀_ne), hrem n, hround_inv]
  have hstep3 : ∀ n : ℕ, convMatrix α z₀ (n + 3) = (⟨0, 1⟩ : GaussianInt) • convMatrix α z₀ n :=
    fun n ↦ by
      rw [convMatrix_succ, convMatrix_succ, convMatrix_succ, ha_succ n, ha_succ (n + 1),
        ha_succ (n + 2), Matrix.mul_assoc, Matrix.mul_assoc, simpStepMatrix_I_cube,
        Matrix.mul_smul, Matrix.mul_one]
  have hq3 : ∀ k : ℕ, convDen α z₀ (3 * k + 2) = 0 := fun k ↦ by
    induction k with
    | zero =>
      rw [convDen_def, mul_zero, zero_add, convMatrix_succ, convMatrix_succ, convMatrix_zero,
        ha0, ha_succ 0, ha_succ 1]
      exact simpStepMatrix_zero_I_I_one_zero
    | succ k ih =>
      rw [convDen_def, show 3 * (k + 1) + 2 = (3 * k + 2) + 3 by omega, hstep3,
        Matrix.smul_apply, smul_eq_mul, ← convDen_def, ih, mul_zero]
  have hnot_conv : ¬ Tendsto (convergent α z₀) atTop (nhds z₀) := fun hlim ↦ by
    have hsub : Tendsto (fun k : ℕ ↦ convergent α z₀ (3 * k + 2)) atTop (nhds z₀) :=
      hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
    have h0 : (fun k : ℕ ↦ convergent α z₀ (3 * k + 2)) = fun _ ↦ 0 := funext fun k ↦ by
      rw [convergent_def, hq3 k, GaussianInt.toComplex_zero, div_zero]
    rw [h0, tendsto_const_nhds_iff] at hsub; exact hz₀_ne hsub.symm
  have hI : ∀ k : ℕ, 1 ≤ k → (digit α z₀ k : ℂ) = Complex.I := fun k hk ↦ by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk; rw [ha_succ j]; simp [GaussianInt.toComplex_def]
  have htail : ∀ m k : ℕ, 1 ≤ k →
      HurwitzContFract.cfEvalTail (fun j ↦ (digit α z₀ j : ℂ)) k (2 * m) = Complex.I ∧
        HurwitzContFract.cfEvalTail (fun j ↦ (digit α z₀ j : ℂ)) k (2 * m + 1) = 0 := fun m ↦ by
    induction m with
    | zero =>
      intro k hk
      refine ⟨by rw [mul_zero, HurwitzContFract.cfEvalTail_zero, hI k hk], by
        rw [mul_zero, zero_add, HurwitzContFract.cfEvalTail_succ, HurwitzContFract.cfEvalTail_zero,
          hI k hk, hI (k + 1) (by omega), inv_I, add_neg_cancel]⟩
    | succ m ih =>
      intro k hk
      have h2m : ∀ r, 1 ≤ r →
          HurwitzContFract.cfEvalTail (fun i ↦ (digit α z₀ i : ℂ)) r (2 * (m + 1)) =
            Complex.I := fun r hr ↦ by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, HurwitzContFract.cfEvalTail_succ,
          (ih (r + 1) (by omega)).2, _root_.inv_zero, add_zero, hI r hr]
      exact ⟨h2m k hk, by
        rw [HurwitzContFract.cfEvalTail_succ, h2m (k + 1) (by omega), hI k hk, inv_I,
          add_neg_cancel]⟩
  have hcf_even : ∀ k : ℕ,
      HurwitzContFract.cfEval (fun j ↦ (digit α z₀ j : ℂ)) (2 * k) = 0 := fun k ↦ by
    cases k with
    | zero => rw [mul_zero, HurwitzContFract.cfEval_zero, ha0, GaussianInt.toComplex_zero]
    | succ k =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, HurwitzContFract.cfEval_def,
        HurwitzContFract.cfEvalTail_succ, ha0, GaussianInt.toComplex_zero, zero_add, zero_add,
        (htail k 1 le_rfl).2, _root_.inv_zero]
  have hnot_cf : ¬ Tendsto (fun n ↦ HurwitzContFract.cfEval (fun k ↦ (digit α z₀ k : ℂ)) n)
      atTop (nhds z₀) := fun hlim ↦ by
    have hsub : Tendsto (fun k : ℕ ↦ HurwitzContFract.cfEval (fun j ↦ (digit α z₀ j : ℂ)) (2 * k))
        atTop (nhds z₀) := hlim.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩)
    simp_rw [hcf_even, tendsto_const_nhds_iff] at hsub; exact hz₀_ne hsub.symm
  exact ⟨hz₀_mem, hrem, ha0, ha_succ, hq3, hnot_conv, hnot_cf⟩

/-- **Exterior sharpness witness**: at $\alpha = (3/5, 4/5) \notin \mathcal{D}$, every point in
`square α` has norm `< 1`, `‖w‖ * ‖gaussMap α w‖ ≤ 11 / 12` holds on `puncturedSquare α`, and both
`convergent α z` and `cfEval` converge to `z` whenever `∀ k, rem α z k ≠ 0`. -/
theorem three_fifths_four_fifths_contraction_witness :
    let α : ℝ × ℝ := (3 / 5, 4 / 5)
    α ∉ admissibleSet ∧ (∀ u ∈ square α, ‖u‖ < 1) ∧
      (∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ 11 / 12) ∧
      (∀ z : ℂ, (∀ k : ℕ, rem α z k ≠ 0) →
        Tendsto (convergent α z) atTop (nhds z) ∧
          Tendsto (fun n ↦ HurwitzContFract.cfEval (fun k ↦ (digit α z k : ℂ)) n)
            atTop (nhds z)) := by
  intro α
  have hlt1 : ∀ u ∈ square α, ‖u‖ < 1 := fun u hu ↦ by
    rw [mem_square_iff, Set.mem_Ico, Set.mem_Ico] at hu; dsimp only [α] at hu
    have hre : u.re ^ 2 < 9 / 25 := by
      rcases le_or_gt 0 u.re with h | h <;> nlinarith [hu.1.1, hu.1.2]
    have him : u.im ^ 2 < 16 / 25 := by
      rcases le_or_gt 0 u.im with h | h <;> nlinarith [hu.2.1, hu.2.2]
    have hsq : ‖u‖ ^ 2 < 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; linarith
    nlinarith [norm_nonneg u]
  have hcon : ∀ w ∈ puncturedSquare α, ‖w‖ * ‖gaussMap α w‖ ≤ 11 / 12 := fun w hw ↦ by
    by_cases hw_le : ‖w‖ ≤ 11 / 12
    · have hTw := hlt1 _ (gaussMap_mem_square_of_ne_zero hw.2)
      nlinarith [norm_nonneg w, norm_nonneg (gaussMap α w)]
    · have hw_gt : 11 / 12 < ‖w‖ := lt_of_not_ge hw_le
      have hsq_lo : 121 / 144 < ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
      have hsq_hi : ‖w‖ ^ 2 < 1 := by nlinarith [hlt1 w hw.1, norm_nonneg w]
      have hmem := mem_square_iff.mp hw.1
      rw [Set.mem_Ico, Set.mem_Ico] at hmem; dsimp only [α] at hmem
      set x : ℝ := w.re; set y : ℝ := w.im
      have hxy : ‖w‖ ^ 2 = x ^ 2 + y ^ 2 := by rw [Complex.sq_norm, Complex.normSq_apply]; ring
      have hx_pos : 0 < x := by
        by_contra hle; push Not at hle; nlinarith [hmem.1.1, hmem.2.1, hmem.2.2]
      have hy_pos : 0 < y := by
        by_contra hle; push Not at hle; nlinarith [hmem.1.1, hmem.1.2, hmem.2.1]
      have hx_lo : 13 / 30 < x := by nlinarith [hmem.2.2]
      have hy_lo : 41 / 60 < y := by nlinarith [hmem.1.2]
      have hd_pos : 0 < x ^ 2 + y ^ 2 := by positivity
      have hinv_re : (w⁻¹).re = x / (x ^ 2 + y ^ 2) := by
        rw [Complex.inv_re, Complex.normSq_apply]; ring
      have hinv_im : (w⁻¹).im = -y / (x ^ 2 + y ^ 2) := by
        rw [Complex.inv_im, Complex.normSq_apply]; ring
      have him_b1 : -2 < (w⁻¹).im - α.2 := by
        rw [hinv_im, lt_sub_iff_add_lt, lt_div_iff₀ hd_pos]; dsimp only [α]; nlinarith [hmem.2.2]
      have him_b2 : (w⁻¹).im - α.2 < -1 := by
        rw [hinv_im, sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; dsimp only [α]; nlinarith
      have hre_b1 : -1 < (w⁻¹).re - α.1 := by
        rw [hinv_re, lt_sub_iff_add_lt, lt_div_iff₀ hd_pos]; dsimp only [α]; nlinarith
      have hre_b2 : (w⁻¹).re - α.1 < 1 := by
        rw [hinv_re, sub_lt_iff_lt_add, div_lt_iff₀ hd_pos]; dsimp only [α]; nlinarith [hmem.1.2]
      set b : GaussianInt := round α w⁻¹
      have hb_im : b.im = -1 := by
        have hfl : ⌊(w⁻¹).im - α.2⌋ = -2 := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
        rw [show b = round α w⁻¹ from rfl, round_im, hfl]; norm_num
      have hb_re : b.re = 0 ∨ b.re = 1 := by
        have hlo : -1 ≤ ⌊(w⁻¹).re - α.1⌋ := Int.le_floor.mpr (by exact_mod_cast hre_b1.le)
        have hhi : ⌊(w⁻¹).re - α.1⌋ < 1 := Int.floor_lt.mpr (by exact_mod_cast hre_b2)
        rw [show b = round α w⁻¹ from rfl, round_re]; omega
      have hTw_eq : gaussMap α w = w⁻¹ - (b : ℂ) := gaussMap_of_ne_zero α hw.2
      have hsq_bound : ‖1 - (b : ℂ) * w‖ ^ 2 ≤ (11 / 12 : ℝ) ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        rcases hb_re with hr0 | hr1
        · have hbeq : b = ⟨0, -1⟩ := Zsqrtd.ext hr0 hb_im
          rw [hbeq]; simp [GaussianInt.toComplex_def, Complex.mul_re, Complex.mul_im]
          nlinarith [hmem.1.2, hmem.2.2]
        · have hbeq : b = ⟨1, -1⟩ := Zsqrtd.ext hr1 hb_im
          rw [hbeq]; simp [GaussianInt.toComplex_def, Complex.mul_re, Complex.mul_im]
          nlinarith [hmem.1.2, hmem.2.2]
      rw [hTw_eq, norm_mul_inv_sub_eq hw.2]; nlinarith [norm_nonneg (1 - (b : ℂ) * w)]
  have hc01 : (11 / 12 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hu : ∀ u ∈ square α, ‖u‖ ≤ 1 := fun u hu ↦ (hlt1 u hu).le
  exact ⟨three_fifths_four_fifths_notMem_admissibleSet, hlt1, hcon, fun z hrem ↦
    ⟨tendsto_convergent_of_contraction hu hc01 hcon hrem,
      tendsto_cfEval_of_contraction hu hc01 hcon hrem⟩⟩

end AlphaHurwitzContFract

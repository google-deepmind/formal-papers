module

public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexGammaPair
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.GammaPairBounds
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Algebraic and Trigonometric Reduction for the Complex de Branges--Wilson Residue Sum

This module develops the pure algebraic, combinatorial, and trigonometric identities underlying
the residue evaluation of the complex de Branges--Wilson integral, under standard Lean axioms.

## Main declarations

* `Complex.sum_sin_deBrangesWilson_four`, `Complex.sum_sin_deBrangesWilson_eq`:
  the four-term trigonometric sine identity
  $$\sum_{k \in \mathrm{Fin}\,4}
    \frac{\sin(2\alpha_k) \prod_{p_1 < p_2,\, p_1, p_2 \neq k} \sin(\alpha_{p_1} + \alpha_{p_2})}
         {\prod_{j \neq k} \sin(\alpha_j - \alpha_k)}
    = -2 \sin\!\Bigl(\sum_{i \in \mathrm{Fin}\,4} \alpha_i\Bigr).$$
* `Complex.wilsonPoleM`, `Complex.wilsonPoleMt`, `Complex.wilsonPoleEquiv`:
  the pole-index bijection `ℤ × ℕ ≃ ℕ × ℕ` decoupling the discrete residue sum into independent
  nonnegative indices `(m, mt)`.
* `Complex.wilsonPoleTerm`, `Complex.wilsonAlpha`, `Complex.wilsonAlphaTilde`,
  `Complex.wilsonPolePrefactor`, `Complex.wilsonPoleTerm_eq_mul_regularizedDougall`:
  exact factorization of each residue pole term into a prefactor times the product of two
  regularized Dougall ${}_5F_4(1)$ summands.
* `Complex.wilsonClosedTerm`, `Complex.sum_wilsonClosedTerm_eq_rhsPos`:
  exact algebraic collapse of the four closed-form Dougall evaluation products to the
  six-over-one product of `Complex.complexPairGammaPos` factors.
* `Complex.exists_wilsonAlgebra_params`, `Complex.exists_sum_sin_deBrangesWilson_witness`:
  concrete non-vacuity witnesses for the parameter and sine-identity hypotheses.

## References

* Erdal Catak, Mustafa Mullahasanoglu, *More solutions to the decoration transformation*,
  arXiv:2509.11842 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace Complex

open scoped BigOperators

/-! ### Section 1: Four-Term Sine Identity -/

section SineIdentity

private lemma sin_eq_exp_sub_inv (w : ℂ) :
    sin w = (exp (I * w) - (exp (I * w))⁻¹) / (2 * I) := by
  rw [sin, show -w * I = -(I * w) by ring, show w * I = I * w by ring, exp_neg]
  field_simp [I_ne_zero]; rw [I_sq]; ring

private lemma sin_eq_sq_sub_one_div (w : ℂ) :
    sin w = (exp (2 * I * w) - 1) / (2 * I * exp (I * w)) := by
  have h2 : exp (2 * I * w) = exp (I * w) * exp (I * w) := by rw [← exp_add]; congr 1; ring
  rw [sin_eq_exp_sub_inv, h2]; field_simp [exp_ne_zero _, I_ne_zero]

private lemma sin_sub_eq_exp_two_div (a b : ℂ) :
    sin (a - b) =
      (exp (2 * I * a) - exp (2 * I * b)) / (2 * I * exp (I * a) * exp (I * b)) := by
  have h2a : exp (2 * I * a) = exp (I * a) * exp (I * a) := by rw [← exp_add]; congr 1; ring
  have h2b : exp (2 * I * b) = exp (I * b) * exp (I * b) := by rw [← exp_add]; congr 1; ring
  have hd : exp (I * (a - b)) = exp (I * a) / exp (I * b) := by rw [← exp_sub]; congr 1; ring
  rw [sin_eq_exp_sub_inv, hd, h2a, h2b]; field_simp [exp_ne_zero _, I_ne_zero]

private lemma sin_add_eq_exp_two_div (a b : ℂ) :
    sin (a + b) =
      (exp (2 * I * a) * exp (2 * I * b) - 1) / (2 * I * exp (I * a) * exp (I * b)) := by
  rw [sin_eq_sq_sub_one_div,
    show exp (2 * I * (a + b)) = exp (2 * I * a) * exp (2 * I * b) by rw [← exp_add]; congr 1; ring,
    show exp (I * (a + b)) = exp (I * a) * exp (I * b) by rw [← exp_add]; congr 1; ring]
  ring

private lemma sin_two_mul_eq_exp_two_div (a : ℂ) :
    sin (2 * a) = (exp (2 * I * a) ^ 2 - 1) / (2 * I * exp (2 * I * a)) := by
  rw [sin_eq_sq_sub_one_div,
    show exp (2 * I * (2 * a)) = exp (2 * I * a) ^ 2 by rw [sq, ← exp_add]; congr 1; ring,
    show I * (2 * a) = 2 * I * a by ring]

private lemma sin_four_sum_eq_exp_two_div (a b c d : ℂ) :
    sin (a + b + c + d) =
      (exp (2 * I * a) * exp (2 * I * b) * exp (2 * I * c) * exp (2 * I * d) - 1) /
        (2 * I * exp (I * a) * exp (I * b) * exp (I * c) * exp (I * d)) := by
  rw [sin_eq_sq_sub_one_div,
    show exp (2 * I * (a + b + c + d)) =
      exp (2 * I * a) * exp (2 * I * b) * exp (2 * I * c) * exp (2 * I * d) by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring,
    show exp (I * (a + b + c + d)) = exp (I * a) * exp (I * b) * exp (I * c) * exp (I * d) by
      rw [← exp_add, ← exp_add, ← exp_add]; congr 1; ring]
  ring

private lemma rational_four_term_identity {x₀ x₁ x₂ x₃ : ℂ}
    (h01 : x₁ - x₀ ≠ 0) (h02 : x₂ - x₀ ≠ 0) (h03 : x₃ - x₀ ≠ 0)
    (h12 : x₂ - x₁ ≠ 0) (h13 : x₃ - x₁ ≠ 0) (h23 : x₃ - x₂ ≠ 0) :
    x₀ * (x₀ ^ 2 - 1) * (x₁ * x₂ - 1) * (x₁ * x₃ - 1) * (x₂ * x₃ - 1) /
        ((x₁ - x₀) * (x₂ - x₀) * (x₃ - x₀)) +
    x₁ * (x₁ ^ 2 - 1) * (x₀ * x₂ - 1) * (x₀ * x₃ - 1) * (x₂ * x₃ - 1) /
        ((x₀ - x₁) * (x₂ - x₁) * (x₃ - x₁)) +
    x₂ * (x₂ ^ 2 - 1) * (x₀ * x₁ - 1) * (x₀ * x₃ - 1) * (x₁ * x₃ - 1) /
        ((x₀ - x₂) * (x₁ - x₂) * (x₃ - x₂)) +
    x₃ * (x₃ ^ 2 - 1) * (x₀ * x₁ - 1) * (x₀ * x₂ - 1) * (x₁ * x₂ - 1) /
        ((x₀ - x₃) * (x₁ - x₃) * (x₂ - x₃)) =
    -2 * (x₀ * x₁ * x₂ * x₃ - 1) := by
  rw [show x₀ - x₁ = -(x₁ - x₀) by ring, show x₀ - x₂ = -(x₂ - x₀) by ring,
    show x₁ - x₂ = -(x₂ - x₁) by ring, show x₀ - x₃ = -(x₃ - x₀) by ring,
    show x₁ - x₃ = -(x₃ - x₁) by ring, show x₂ - x₃ = -(x₃ - x₂) by ring]
  field_simp [h01, h02, h03, h12, h13, h23]; ring

private lemma sin_term_eq_rational {a b c d : ℂ}
    (hb : exp (2 * I * b) - exp (2 * I * a) ≠ 0)
    (hc : exp (2 * I * c) - exp (2 * I * a) ≠ 0)
    (hd : exp (2 * I * d) - exp (2 * I * a) ≠ 0) :
    (sin (2 * a) * (sin (b + c) * sin (b + d) * sin (c + d))) /
        (sin (b - a) * sin (c - a) * sin (d - a)) =
      (exp (2 * I * a) * (exp (2 * I * a) ^ 2 - 1) *
          (exp (2 * I * b) * exp (2 * I * c) - 1) *
          (exp (2 * I * b) * exp (2 * I * d) - 1) *
          (exp (2 * I * c) * exp (2 * I * d) - 1) /
        ((exp (2 * I * b) - exp (2 * I * a)) * (exp (2 * I * c) - exp (2 * I * a)) *
          (exp (2 * I * d) - exp (2 * I * a)))) /
      (2 * I * exp (I * a) * exp (I * b) * exp (I * c) * exp (I * d)) := by
  rw [sin_two_mul_eq_exp_two_div, sin_add_eq_exp_two_div, sin_add_eq_exp_two_div,
    sin_add_eq_exp_two_div, sin_sub_eq_exp_two_div, sin_sub_eq_exp_two_div,
    sin_sub_eq_exp_two_div]
  have h2a : exp (2 * I * a) = exp (I * a) ^ 2 := by rw [sq, ← exp_add]; congr 1; ring
  field_simp [hb, hc, hd, exp_ne_zero _, I_ne_zero]; rw [h2a]; ring

private lemma exp_two_sub_ne_zero_of_sin_sub_ne_zero {a b : ℂ} (h : sin (a - b) ≠ 0) :
    exp (2 * I * a) - exp (2 * I * b) ≠ 0 :=
  fun h0 ↦ h (by rw [sin_sub_eq_exp_two_div, h0, zero_div])

/-- Explicit four-variable trigonometric sine identity for the complex de Branges--Wilson
residue sum. -/
theorem sum_sin_deBrangesWilson_four (α₀ α₁ α₂ α₃ : ℂ)
    (h01 : sin (α₁ - α₀) ≠ 0) (h02 : sin (α₂ - α₀) ≠ 0) (h03 : sin (α₃ - α₀) ≠ 0)
    (h12 : sin (α₂ - α₁) ≠ 0) (h13 : sin (α₃ - α₁) ≠ 0) (h23 : sin (α₃ - α₂) ≠ 0) :
    (sin (2 * α₀) * (sin (α₁ + α₂) * sin (α₁ + α₃) * sin (α₂ + α₃))) /
        (sin (α₁ - α₀) * sin (α₂ - α₀) * sin (α₃ - α₀)) +
    (sin (2 * α₁) * (sin (α₀ + α₂) * sin (α₀ + α₃) * sin (α₂ + α₃))) /
        (sin (α₀ - α₁) * sin (α₂ - α₁) * sin (α₃ - α₁)) +
    (sin (2 * α₂) * (sin (α₀ + α₁) * sin (α₀ + α₃) * sin (α₁ + α₃))) /
        (sin (α₀ - α₂) * sin (α₁ - α₂) * sin (α₃ - α₂)) +
    (sin (2 * α₃) * (sin (α₀ + α₁) * sin (α₀ + α₂) * sin (α₁ + α₂))) /
        (sin (α₀ - α₃) * sin (α₁ - α₃) * sin (α₂ - α₃)) =
    -2 * sin (α₀ + α₁ + α₂ + α₃) := by
  have e01 := exp_two_sub_ne_zero_of_sin_sub_ne_zero h01
  have e02 := exp_two_sub_ne_zero_of_sin_sub_ne_zero h02
  have e03 := exp_two_sub_ne_zero_of_sin_sub_ne_zero h03
  have e12 := exp_two_sub_ne_zero_of_sin_sub_ne_zero h12
  have e13 := exp_two_sub_ne_zero_of_sin_sub_ne_zero h13
  have e23 := exp_two_sub_ne_zero_of_sin_sub_ne_zero h23
  have flip : ∀ {u v : ℂ}, u - v ≠ 0 → v - u ≠ 0 := fun h h0 ↦ h (by linear_combination -h0)
  rw [sin_term_eq_rational e01 e02 e03, sin_term_eq_rational (flip e01) e12 e13,
    sin_term_eq_rational (flip e02) (flip e12) e23,
    sin_term_eq_rational (flip e03) (flip e13) (flip e23), sin_four_sum_eq_exp_two_div,
    show 2 * I * exp (I * α₁) * exp (I * α₀) * exp (I * α₂) * exp (I * α₃) =
      2 * I * exp (I * α₀) * exp (I * α₁) * exp (I * α₂) * exp (I * α₃) by ring,
    show 2 * I * exp (I * α₂) * exp (I * α₀) * exp (I * α₁) * exp (I * α₃) =
      2 * I * exp (I * α₀) * exp (I * α₁) * exp (I * α₂) * exp (I * α₃) by ring,
    show 2 * I * exp (I * α₃) * exp (I * α₀) * exp (I * α₁) * exp (I * α₂) =
      2 * I * exp (I * α₀) * exp (I * α₁) * exp (I * α₂) * exp (I * α₃) by ring,
    ← add_div, ← add_div, ← add_div, rational_four_term_identity e01 e02 e03 e12 e13 e23]
  ring

private lemma prod_triple {α : Type*} [DecidableEq α] {a b c : α} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) (f : α → ℂ) : (∏ x ∈ ({a, b, c} : Finset α), f x) = f a * f b * f c := by
  rw [Finset.prod_insert (by simp [hab, hac]), Finset.prod_insert (by simp [hbc]),
    Finset.prod_singleton, mul_assoc]

private lemma fin4_erase_0 : Finset.univ.erase (0 : Fin 4) = {1, 2, 3} := by decide

private lemma fin4_erase_1 : Finset.univ.erase (1 : Fin 4) = {0, 2, 3} := by decide

private lemma fin4_erase_2 : Finset.univ.erase (2 : Fin 4) = {0, 1, 3} := by decide

private lemma fin4_erase_3 : Finset.univ.erase (3 : Fin 4) = {0, 1, 2} := by decide

private lemma fin4_pairs_0 : ((Finset.univ.erase (0 : Fin 4)).offDiag.filter
    (fun p ↦ p.1 < p.2)) = {(1, 2), (1, 3), (2, 3)} := by decide

private lemma fin4_pairs_1 : ((Finset.univ.erase (1 : Fin 4)).offDiag.filter
    (fun p ↦ p.1 < p.2)) = {(0, 2), (0, 3), (2, 3)} := by decide

private lemma fin4_pairs_2 : ((Finset.univ.erase (2 : Fin 4)).offDiag.filter
    (fun p ↦ p.1 < p.2)) = {(0, 1), (0, 3), (1, 3)} := by decide

private lemma fin4_pairs_3 : ((Finset.univ.erase (3 : Fin 4)).offDiag.filter
    (fun p ↦ p.1 < p.2)) = {(0, 1), (0, 2), (1, 2)} := by decide

/-- Four-term trigonometric sine identity indexed by `Fin 4`. -/
theorem sum_sin_deBrangesWilson_eq (α : Fin 4 → ℂ)
    (hdiff : ∀ i j : Fin 4, i ≠ j → sin (α j - α i) ≠ 0) :
    (∑ k : Fin 4,
      (sin (2 * α k) *
        ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2),
          sin (α p.1 + α p.2)) /
      ∏ j ∈ Finset.univ.erase k, sin (α j - α k)) =
    -2 * sin (∑ i : Fin 4, α i) := by
  rw [Fin.sum_univ_four, Fin.sum_univ_four, fin4_pairs_0, fin4_pairs_1, fin4_pairs_2,
    fin4_pairs_3, fin4_erase_0, fin4_erase_1, fin4_erase_2, fin4_erase_3]
  repeat rw [prod_triple (by decide) (by decide) (by decide)]
  exact sum_sin_deBrangesWilson_four (α 0) (α 1) (α 2) (α 3)
    (hdiff 0 1 (by decide)) (hdiff 0 2 (by decide)) (hdiff 0 3 (by decide))
    (hdiff 1 2 (by decide)) (hdiff 1 3 (by decide)) (hdiff 2 3 (by decide))

end SineIdentity

/-! ### Section 2: Pole-Index Bijection and Explicit Pole Term -/

section PoleBijection

/-- First decoupled nonnegative pole index `m(d, r) = r + max(d, 0)`. -/
def wilsonPoleM (d : ℤ) (r : ℕ) : ℕ := if 0 ≤ d then r + d.toNat else r

/-- Unapplied definitional equation for `wilsonPoleM`. -/
theorem wilsonPoleM_def :
    wilsonPoleM = fun (d : ℤ) (r : ℕ) ↦ if 0 ≤ d then r + d.toNat else r := by rfl

/-- Pointwise definitional equation for `wilsonPoleM`. -/
@[simp, grind =]
theorem wilsonPoleM_apply (d : ℤ) (r : ℕ) :
    wilsonPoleM d r = if 0 ≤ d then r + d.toNat else r := by rfl

/-- Second decoupled nonnegative pole index `mt(d, r) = r + max(-d, 0)`. -/
def wilsonPoleMt (d : ℤ) (r : ℕ) : ℕ := if 0 ≤ d then r else r + (-d).toNat

/-- Unapplied definitional equation for `wilsonPoleMt`. -/
theorem wilsonPoleMt_def :
    wilsonPoleMt = fun (d : ℤ) (r : ℕ) ↦ if 0 ≤ d then r else r + (-d).toNat := by rfl

/-- Pointwise definitional equation for `wilsonPoleMt`. -/
@[simp, grind =]
theorem wilsonPoleMt_apply (d : ℤ) (r : ℕ) :
    wilsonPoleMt d r = if 0 ≤ d then r else r + (-d).toNat := by rfl

/-- Difference identity `(wilsonPoleM d r : ℤ) - (wilsonPoleMt d r : ℤ) = d`. -/
theorem wilsonPoleM_sub_wilsonPoleMt (d : ℤ) (r : ℕ) :
    (wilsonPoleM d r : ℤ) - (wilsonPoleMt d r : ℤ) = d := by
  simp only [wilsonPoleM_apply, wilsonPoleMt_apply]; split_ifs <;> omega

/-- Sum identity `wilsonPoleM d r + wilsonPoleMt d r = d.natAbs + 2 * r`. -/
theorem wilsonPoleM_add_wilsonPoleMt (d : ℤ) (r : ℕ) :
    wilsonPoleM d r + wilsonPoleMt d r = d.natAbs + 2 * r := by
  simp only [wilsonPoleM_apply, wilsonPoleMt_apply]; split_ifs <;> omega

/-- Minimum identity `min (wilsonPoleM d r) (wilsonPoleMt d r) = r`. -/
theorem min_wilsonPoleM_wilsonPoleMt (d : ℤ) (r : ℕ) :
    min (wilsonPoleM d r) (wilsonPoleMt d r) = r := by
  simp only [wilsonPoleM_apply, wilsonPoleMt_apply]; split_ifs <;> omega

/-- Bijection `ℤ × ℕ ≃ ℕ × ℕ` reindexing residue lattice points `(y, r)` by decoupled
nonnegative indices `(m, mt)` with `u k - y = m - mt` and `r = min m mt`. -/
def wilsonPoleEquiv (uk : ℤ) : ℤ × ℕ ≃ ℕ × ℕ where
  toFun p := (wilsonPoleM (uk - p.1) p.2, wilsonPoleMt (uk - p.1) p.2)
  invFun q := (uk - ((q.1 : ℤ) - (q.2 : ℤ)), min q.1 q.2)
  left_inv := by
    rintro ⟨y, r⟩; ext
    · dsimp only; rw [wilsonPoleM_sub_wilsonPoleMt]; ring
    · exact min_wilsonPoleM_wilsonPoleMt (uk - y) r
  right_inv := by
    rintro ⟨m, mt⟩
    ext <;> simp only [wilsonPoleM_apply, wilsonPoleMt_apply] <;> split_ifs <;> omega

/-- Forward evaluation of `wilsonPoleEquiv`. -/
@[simp, grind =]
theorem wilsonPoleEquiv_apply (uk : ℤ) (p : ℤ × ℕ) :
    wilsonPoleEquiv uk p = (wilsonPoleM (uk - p.1) p.2, wilsonPoleMt (uk - p.1) p.2) := by rfl

/-- Inverse evaluation of `wilsonPoleEquiv`. -/
@[simp, grind =]
theorem wilsonPoleEquiv_symm_apply (uk : ℤ) (q : ℕ × ℕ) :
    (wilsonPoleEquiv uk).symm q = (uk - ((q.1 : ℤ) - (q.2 : ℤ)), min q.1 q.2) := by rfl

/-- Explicit residue summand at the `(k, m, mt)` pole of the complex de Branges--Wilson
integrand, written in terms of `Complex.complexPairGammaPos`. -/
noncomputable def wilsonPoleTerm (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) (m mt : ℕ) : ℂ :=
  let y : ℤ := u k - ((m : ℤ) - (mt : ℤ))
  let z₀ : ℂ := a k - (((m : ℂ) + (mt : ℂ)) * I)
  ((z₀ ^ 2 + (y : ℂ) ^ 2) * (-1 : ℂ) ^ mt / (2 * (m.factorial : ℂ) * (mt.factorial : ℂ))) *
    complexPairGammaPos (a k + z₀) (u k + y) *
    ∏ j ∈ Finset.univ.erase k,
      (complexPairGammaPos (a j + z₀) (u j + y) * complexPairGammaPos (a j - z₀) (u j - y))

/-- Unapplied definitional equation for `wilsonPoleTerm`. -/
theorem wilsonPoleTerm_def :
    wilsonPoleTerm = fun (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) (m mt : ℕ) ↦
      let y : ℤ := u k - ((m : ℤ) - (mt : ℤ))
      let z₀ : ℂ := a k - (((m : ℂ) + (mt : ℂ)) * I)
      ((z₀ ^ 2 + (y : ℂ) ^ 2) * (-1 : ℂ) ^ mt / (2 * (m.factorial : ℂ) * (mt.factorial : ℂ))) *
        complexPairGammaPos (a k + z₀) (u k + y) *
        ∏ j ∈ Finset.univ.erase k,
          (complexPairGammaPos (a j + z₀) (u j + y) *
            complexPairGammaPos (a j - z₀) (u j - y)) := by rfl

/-- Pointwise evaluation of `wilsonPoleTerm`. -/
@[simp, grind =]
theorem wilsonPoleTerm_apply (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) (m mt : ℕ) :
    wilsonPoleTerm a u k m mt =
      let y : ℤ := u k - ((m : ℤ) - (mt : ℤ))
      let z₀ : ℂ := a k - (((m : ℂ) + (mt : ℂ)) * I)
      ((z₀ ^ 2 + (y : ℂ) ^ 2) * (-1 : ℂ) ^ mt / (2 * (m.factorial : ℂ) * (mt.factorial : ℂ))) *
        complexPairGammaPos (a k + z₀) (u k + y) *
        ∏ j ∈ Finset.univ.erase k,
          (complexPairGammaPos (a j + z₀) (u j + y) *
            complexPairGammaPos (a j - z₀) (u j - y)) := by rfl

end PoleBijection

/-! ### Section 3: Spectral Parameters and Regularized Dougall `₅F₄(1)` Factorization -/

section DougallFactorization

/-- Holomorphic spectral parameter `α_j = (u_j + i a_j) / 2`. -/
noncomputable def wilsonAlpha (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (j : Fin 4) : ℂ :=
  ((u j : ℂ) + I * a j) / 2

/-- Unapplied definitional equation for `wilsonAlpha`. -/
theorem wilsonAlpha_def :
    wilsonAlpha = fun (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (j : Fin 4) ↦
      ((u j : ℂ) + I * a j) / 2 := by rfl

/-- Pointwise evaluation of `wilsonAlpha`. -/
@[simp, grind =]
theorem wilsonAlpha_apply (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (j : Fin 4) :
    wilsonAlpha a u j = ((u j : ℂ) + I * a j) / 2 := by rfl

/-- Anti-holomorphic spectral parameter `α̃_j = (-u_j + i a_j) / 2`. -/
noncomputable def wilsonAlphaTilde (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (j : Fin 4) : ℂ :=
  (-(u j : ℂ) + I * a j) / 2

/-- Unapplied definitional equation for `wilsonAlphaTilde`. -/
theorem wilsonAlphaTilde_def :
    wilsonAlphaTilde = fun (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (j : Fin 4) ↦
      (-(u j : ℂ) + I * a j) / 2 := by rfl

/-- Pointwise evaluation of `wilsonAlphaTilde`. -/
@[simp, grind =]
theorem wilsonAlphaTilde_apply (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (j : Fin 4) :
    wilsonAlphaTilde a u j = (-(u j : ℂ) + I * a j) / 2 := by rfl

/-- Difference of the two spectral parameters: `α_j - α̃_j = u_j`. -/
theorem wilsonAlpha_sub_wilsonAlphaTilde (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (j : Fin 4) :
    wilsonAlpha a u j - wilsonAlphaTilde a u j = (u j : ℂ) := by
  simp only [wilsonAlpha_apply, wilsonAlphaTilde_apply]; ring

/-- Imaginary part of `wilsonAlpha a u j`: `(wilsonAlpha a u j).im = (a j).re / 2`. -/
theorem wilsonAlpha_im (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (j : Fin 4) :
    (wilsonAlpha a u j).im = (a j).re / 2 := by simp [wilsonAlpha_apply]

/-- Imaginary part of `wilsonAlphaTilde a u j`: `(wilsonAlphaTilde a u j).im = (a j).re / 2`. -/
theorem wilsonAlphaTilde_im (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (j : Fin 4) :
    (wilsonAlphaTilde a u j).im = (a j).re / 2 := by simp [wilsonAlphaTilde_apply]

/-- Balance parameter identity for the holomorphic Dougall `₅F₄(1)` series at pole family `k`. -/
theorem one_add_two_mul_wilsonAlpha_sub_sum (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) :
    1 + 2 * wilsonAlpha a u k -
        ∑ j ∈ Finset.univ.erase k, (wilsonAlpha a u j + wilsonAlpha a u k) =
      1 - ∑ i : Fin 4, wilsonAlpha a u i := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin]
  have h := Finset.sum_erase_add Finset.univ (wilsonAlpha a u) (Finset.mem_univ k)
  push_cast; linear_combination -h

/-- Balance parameter identity for the anti-holomorphic Dougall `₅F₄(1)` series at pole family
`k`. -/
theorem one_add_two_mul_wilsonAlphaTilde_sub_sum (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) :
    1 + 2 * wilsonAlphaTilde a u k -
        ∑ j ∈ Finset.univ.erase k, (wilsonAlphaTilde a u j + wilsonAlphaTilde a u k) =
      1 - ∑ i : Fin 4, wilsonAlphaTilde a u i := by
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
    Finset.card_univ, Fintype.card_fin]
  have h := Finset.sum_erase_add Finset.univ (wilsonAlphaTilde a u) (Finset.mem_univ k)
  push_cast; linear_combination -h

/-- Constant `(m, mt)`-independent prefactor in the regularized Dougall `₅F₄(1)` factorization
of `wilsonPoleTerm a u k m mt`. -/
noncomputable def wilsonPolePrefactor (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) : ℂ :=
  (-1 / 2 : ℂ) *
    (Gamma (2 * wilsonAlpha a u k) * ∏ j ∈ Finset.univ.erase k,
      Gamma (wilsonAlpha a u j + wilsonAlpha a u k) *
        ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * (wilsonAlpha a u j - wilsonAlpha a u k)))) *
    ((sin ((Real.pi : ℂ) * (2 * wilsonAlphaTilde a u k)) / (Real.pi : ℂ)) *
      Gamma (2 * wilsonAlphaTilde a u k) * ∏ j ∈ Finset.univ.erase k,
        (sin ((Real.pi : ℂ) * (wilsonAlphaTilde a u j + wilsonAlphaTilde a u k)) /
          (Real.pi : ℂ)) * Gamma (wilsonAlphaTilde a u j + wilsonAlphaTilde a u k))

/-- Unapplied definitional equation for `wilsonPolePrefactor`. -/
theorem wilsonPolePrefactor_def :
    wilsonPolePrefactor = fun (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) ↦
      (-1 / 2 : ℂ) *
        (Gamma (2 * wilsonAlpha a u k) * ∏ j ∈ Finset.univ.erase k,
          Gamma (wilsonAlpha a u j + wilsonAlpha a u k) *
            ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * (wilsonAlpha a u j - wilsonAlpha a u k)))) *
        ((sin ((Real.pi : ℂ) * (2 * wilsonAlphaTilde a u k)) / (Real.pi : ℂ)) *
          Gamma (2 * wilsonAlphaTilde a u k) * ∏ j ∈ Finset.univ.erase k,
            (sin ((Real.pi : ℂ) * (wilsonAlphaTilde a u j + wilsonAlphaTilde a u k)) /
              (Real.pi : ℂ)) * Gamma (wilsonAlphaTilde a u j + wilsonAlphaTilde a u k)) := by rfl

/-- Pointwise evaluation of `wilsonPolePrefactor`. -/
@[simp, grind =]
theorem wilsonPolePrefactor_apply (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) :
    wilsonPolePrefactor a u k =
      (-1 / 2 : ℂ) *
        (Gamma (2 * wilsonAlpha a u k) * ∏ j ∈ Finset.univ.erase k,
          Gamma (wilsonAlpha a u j + wilsonAlpha a u k) *
            ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * (wilsonAlpha a u j - wilsonAlpha a u k)))) *
        ((sin ((Real.pi : ℂ) * (2 * wilsonAlphaTilde a u k)) / (Real.pi : ℂ)) *
          Gamma (2 * wilsonAlphaTilde a u k) * ∏ j ∈ Finset.univ.erase k,
            (sin ((Real.pi : ℂ) * (wilsonAlphaTilde a u j + wilsonAlphaTilde a u k)) /
              (Real.pi : ℂ)) * Gamma (wilsonAlphaTilde a u j + wilsonAlphaTilde a u k)) := by rfl

private lemma Gamma_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) : Gamma w ≠ 0 :=
  Gamma_ne_zero fun _ hn ↦ hw (by simpa using congrArg Complex.im hn)

private lemma sin_pi_mul_ne_zero_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) :
    sin ((Real.pi : ℂ) * w) ≠ 0 := by
  intro h
  obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h
  have hw_eq : w = (n : ℂ) :=
    mul_left_cancel₀ (ofReal_ne_zero.mpr Real.pi_ne_zero) (by rw [hn, mul_comm])
  exact hw (by simpa using congrArg Complex.im hw_eq)

private lemma cos_nat_mul_pi_complex (n : ℕ) : cos ((n : ℂ) * Real.pi) = (-1 : ℂ) ^ n := by
  have hC := congrArg (fun r : ℝ ↦ (r : ℂ)) (Real.cos_nat_mul_pi n)
  simpa [Complex.ofReal_cos] using hC

private lemma Gamma_add_nat_eq_mul_ascPochhammer {w : ℂ} (hw : w.im ≠ 0) (n : ℕ) :
    Gamma (w + (n : ℂ)) = Gamma w * (ascPochhammer ℂ n).eval w := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : w + (n : ℂ) ≠ 0 := fun h0 ↦ hw (by simpa using congrArg Complex.im h0)
    rw [show w + ((n + 1 : ℕ) : ℂ) = (w + (n : ℂ)) + 1 by push_cast; ring,
      Gamma_add_one _ hne, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast]
    ring

private lemma Gamma_sub_nat_eq_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) (n : ℕ) :
    Gamma (w - (n : ℂ)) =
      (-1 : ℂ) ^ n * ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * w)) *
        (Gamma (1 - w + (n : ℂ)))⁻¹ := by
  have hG_ne : Gamma (1 - w + (n : ℂ)) ≠ 0 := Gamma_ne_zero_of_im_ne_zero (by simpa using hw)
  have hsin_ne : sin ((Real.pi : ℂ) * w) ≠ 0 := sin_pi_mul_ne_zero_of_im_ne_zero hw
  have hpow : ((-1 : ℂ) ^ n) * ((-1 : ℂ) ^ n) = 1 := by rw [← mul_pow]; norm_num
  have hrefl : Gamma (w - (n : ℂ)) * Gamma (1 - w + (n : ℂ)) =
      (Real.pi : ℂ) / ((-1 : ℂ) ^ n * sin ((Real.pi : ℂ) * w)) := by
    rw [show 1 - w + (n : ℂ) = 1 - (w - (n : ℂ)) by ring, Gamma_mul_Gamma_one_sub,
      show (Real.pi : ℂ) * (w - (n : ℂ)) = (Real.pi : ℂ) * w - (n : ℂ) * Real.pi by ring,
      sin_sub, sin_nat_mul_pi, cos_nat_mul_pi_complex]
    congr 1; ring
  apply mul_right_cancel₀ hG_ne
  rw [hrefl, mul_assoc, inv_mul_cancel₀ hG_ne, mul_one]
  field_simp [pow_ne_zero n (by norm_num : (-1 : ℂ) ≠ 0), hsin_ne]
  rw [sq, hpow]

private lemma inv_Gamma_one_sub_sub_nat_eq_of_im_ne_zero {w : ℂ} (hw : w.im ≠ 0) (n : ℕ) :
    (Gamma (1 - w - (n : ℂ)))⁻¹ =
      (-1 : ℂ) ^ n * (sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)) *
        Gamma w * (ascPochhammer ℂ n).eval w := by
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have hG2 : Gamma (1 - w - (n : ℂ)) ≠ 0 := Gamma_ne_zero_of_im_ne_zero (by simpa using hw)
  have hsin_ne : sin ((Real.pi : ℂ) * w) ≠ 0 := sin_pi_mul_ne_zero_of_im_ne_zero hw
  have hpow_ne : (-1 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hrefl : Gamma (1 - w - (n : ℂ)) * Gamma (w + (n : ℂ)) =
      (Real.pi : ℂ) / ((-1 : ℂ) ^ n * sin ((Real.pi : ℂ) * w)) := by
    rw [mul_comm, show 1 - w - (n : ℂ) = 1 - (w + (n : ℂ)) by ring, Gamma_mul_Gamma_one_sub,
      show (Real.pi : ℂ) * (w + (n : ℂ)) = (Real.pi : ℂ) * w + (n : ℂ) * Real.pi by ring,
      sin_add, sin_nat_mul_pi, cos_nat_mul_pi_complex]
    congr 1; ring
  have hinv : (Gamma (1 - w - (n : ℂ)))⁻¹ =
      (-1 : ℂ) ^ n * (sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)) * Gamma (w + (n : ℂ)) := by
    apply mul_left_cancel₀ hG2
    rw [mul_inv_cancel₀ hG2]
    calc (1 : ℂ)
        = (-1 : ℂ) ^ n * (sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)) *
            ((Real.pi : ℂ) / ((-1 : ℂ) ^ n * sin ((Real.pi : ℂ) * w))) := by
              field_simp [hpi, hsin_ne, hpow_ne]
      _ = Gamma (1 - w - (n : ℂ)) *
            ((-1 : ℂ) ^ n * (sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)) *
              Gamma (w + (n : ℂ))) := by rw [← hrefl]; ring
  rw [hinv, Gamma_add_nat_eq_mul_ascPochhammer hw]; ring

private lemma prod_const_fin4_erase (k : Fin 4) (c : ℂ) :
    (∏ _j ∈ Finset.univ.erase k, c) = c ^ 3 := by
  rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ,
    Fintype.card_fin]

private lemma neg_one_pow_mul_cube (n : ℕ) : (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n) ^ 3 = 1 := by
  rw [← pow_succ', ← pow_mul, mul_comm, pow_mul]; norm_num

private lemma im_two_mul_wilsonAlpha_ne_zero {a : Fin 4 → ℂ} {u : Fin 4 → ℤ} {k : Fin 4}
    (hre : (a k + a k).re ≠ 0) : (2 * wilsonAlpha a u k).im ≠ 0 := by
  rw [show (2 * wilsonAlpha a u k).im = (a k).re by simp [wilsonAlpha_apply]; ring]
  exact fun h0 ↦ hre (by simp [h0])

private lemma im_two_mul_wilsonAlphaTilde_ne_zero {a : Fin 4 → ℂ} {u : Fin 4 → ℤ} {k : Fin 4}
    (hre : (a k + a k).re ≠ 0) : (2 * wilsonAlphaTilde a u k).im ≠ 0 := by
  rw [show (2 * wilsonAlphaTilde a u k).im = (a k).re by simp [wilsonAlphaTilde_apply]; ring]
  exact fun h0 ↦ hre (by simp [h0])

private lemma im_wilsonAlpha_add_ne_zero {a : Fin 4 → ℂ} {u : Fin 4 → ℤ} {i j : Fin 4}
    (hre : (a i + a j).re ≠ 0) : (wilsonAlpha a u i + wilsonAlpha a u j).im ≠ 0 := by
  rw [show (wilsonAlpha a u i + wilsonAlpha a u j).im = (a i + a j).re / 2 by
    simp [wilsonAlpha_apply]; ring]; exact div_ne_zero hre two_ne_zero

private lemma im_wilsonAlphaTilde_add_ne_zero {a : Fin 4 → ℂ} {u : Fin 4 → ℤ} {i j : Fin 4}
    (hre : (a i + a j).re ≠ 0) : (wilsonAlphaTilde a u i + wilsonAlphaTilde a u j).im ≠ 0 := by
  rw [show (wilsonAlphaTilde a u i + wilsonAlphaTilde a u j).im = (a i + a j).re / 2 by
    simp [wilsonAlphaTilde_apply]; ring]; exact div_ne_zero hre two_ne_zero

private lemma im_wilsonAlpha_sub_ne_zero {a : Fin 4 → ℂ} {u : Fin 4 → ℤ} {i j : Fin 4}
    (hre : (a i - a j).re ≠ 0) : (wilsonAlpha a u i - wilsonAlpha a u j).im ≠ 0 := by
  rw [show (wilsonAlpha a u i - wilsonAlpha a u j).im = (a i - a j).re / 2 by
    simp [wilsonAlpha_apply]; ring]; exact div_ne_zero hre two_ne_zero

/-- Exact factorization of `wilsonPoleTerm a u k m mt` into the constant prefactor
`wilsonPolePrefactor a u k` multiplied by the product of two regularized Dougall `${}_5F_4(1)`
summands in `mt` (holomorphic parameters `wilsonAlpha`) and `m` (anti-holomorphic parameters
`wilsonAlphaTilde`). -/
theorem wilsonPoleTerm_eq_mul_regularizedDougall (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (hre_add : ∀ i j : Fin 4, (a i + a j).re ≠ 0)
    (hre_sub : ∀ i j : Fin 4, i ≠ j → (a i - a j).re ≠ 0)
    (k : Fin 4) (m mt : ℕ) :
    wilsonPoleTerm a u k m mt =
      wilsonPolePrefactor a u k *
        (((2 * wilsonAlpha a u k + 2 * (mt : ℂ)) *
            (ascPochhammer ℂ mt).eval (2 * wilsonAlpha a u k) *
            ∏ j ∈ Finset.univ.erase k,
              (ascPochhammer ℂ mt).eval (wilsonAlpha a u j + wilsonAlpha a u k)) *
          ((mt.factorial : ℂ)⁻¹ *
            ∏ j ∈ Finset.univ.erase k,
              (Gamma (1 + wilsonAlpha a u k - wilsonAlpha a u j + (mt : ℂ)))⁻¹)) *
        (((2 * wilsonAlphaTilde a u k + 2 * (m : ℂ)) *
            (ascPochhammer ℂ m).eval (2 * wilsonAlphaTilde a u k) *
            ∏ j ∈ Finset.univ.erase k,
              (ascPochhammer ℂ m).eval (wilsonAlphaTilde a u j + wilsonAlphaTilde a u k)) *
          ((m.factorial : ℂ)⁻¹ *
            ∏ j ∈ Finset.univ.erase k,
              (Gamma (1 + wilsonAlphaTilde a u k - wilsonAlphaTilde a u j + (m : ℂ)))⁻¹)) := by
  set y : ℤ := u k - ((m : ℤ) - (mt : ℤ))
  set z₀ : ℂ := a k - (((m : ℂ) + (mt : ℂ)) * I)
  let α := wilsonAlpha a u; let αt := wilsonAlphaTilde a u; let E := Finset.univ.erase k
  have hre_jk : ∀ j : Fin 4, (a j + z₀).re ≠ 0 := fun j ↦ by simpa [z₀] using hre_add j k
  have hre_sub_jk : ∀ j ∈ E, (a j - z₀).re ≠ 0 := fun j hj ↦ by
    simpa [z₀] using hre_sub j k (Finset.ne_of_mem_erase hj)
  have hz2y2 : z₀ ^ 2 + (y : ℂ) ^ 2 = -(2 * α k + 2 * (mt : ℂ)) * (2 * αt k + 2 * (m : ℂ)) := by
    have hp : (y : ℂ) + I * z₀ = 2 * α k + 2 * (mt : ℂ) := by
      simp only [y, z₀, α, wilsonAlpha_apply]; push_cast
      linear_combination -((m : ℂ) + (mt : ℂ)) * I_sq
    have hm : (y : ℂ) - I * z₀ = -(2 * αt k + 2 * (m : ℂ)) := by
      simp only [y, z₀, αt, wilsonAlphaTilde_apply]; push_cast
      linear_combination ((m : ℂ) + (mt : ℂ)) * I_sq
    calc z₀ ^ 2 + (y : ℂ) ^ 2 = ((y : ℂ) + I * z₀) * ((y : ℂ) - I * z₀) := by
          linear_combination z₀ ^ 2 * I_sq
      _ = -(2 * α k + 2 * (mt : ℂ)) * (2 * αt k + 2 * (m : ℂ)) := by rw [hp, hm]; ring
  have hcpg_kk : complexPairGammaPos (a k + z₀) (u k + y) =
      (Gamma (2 * α k) * (ascPochhammer ℂ mt).eval (2 * α k)) *
      ((-1 : ℂ) ^ m * (sin ((Real.pi : ℂ) * (2 * αt k)) / (Real.pi : ℂ)) *
        Gamma (2 * αt k) * (ascPochhammer ℂ m).eval (2 * αt k)) := by
    rw [complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero (hre_jk k), complexPairGamma_apply,
      show (((u k + y : ℤ) : ℂ) + I * (a k + z₀)) / 2 = 2 * α k + (mt : ℂ) by
        simp only [y, z₀, α, wilsonAlpha_apply]; push_cast
        linear_combination -(((m : ℂ) + (mt : ℂ)) / 2) * I_sq,
      show 1 + (((u k + y : ℤ) : ℂ) - I * (a k + z₀)) / 2 = 1 - 2 * αt k - (m : ℂ) by
        simp only [y, z₀, αt, wilsonAlphaTilde_apply]; push_cast
        linear_combination (((m : ℂ) + (mt : ℂ)) / 2) * I_sq,
      div_eq_mul_inv,
      Gamma_add_nat_eq_mul_ascPochhammer (im_two_mul_wilsonAlpha_ne_zero (hre_add k k)),
      inv_Gamma_one_sub_sub_nat_eq_of_im_ne_zero
        (im_two_mul_wilsonAlphaTilde_ne_zero (hre_add k k))]
  have hcpg_pair : ∀ j ∈ E,
      complexPairGammaPos (a j + z₀) (u j + y) * complexPairGammaPos (a j - z₀) (u j - y) =
        ((-1 : ℂ) ^ mt * (-1 : ℂ) ^ m) *
          (Gamma (α j + α k) * ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * (α j - α k)))) *
          ((sin ((Real.pi : ℂ) * (αt j + αt k)) / (Real.pi : ℂ)) * Gamma (αt j + αt k)) *
          ((ascPochhammer ℂ mt).eval (α j + α k) * (Gamma (1 + α k - α j + (mt : ℂ)))⁻¹) *
          ((ascPochhammer ℂ m).eval (αt j + αt k) * (Gamma (1 + αt k - αt j + (m : ℂ)))⁻¹) := by
    intro j hj
    rw [complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero (hre_jk j),
      complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero (hre_sub_jk j hj),
      complexPairGamma_apply, complexPairGamma_apply,
      show (((u j + y : ℤ) : ℂ) + I * (a j + z₀)) / 2 = α j + α k + (mt : ℂ) by
        simp only [y, z₀, α, wilsonAlpha_apply]; push_cast
        linear_combination -(((m : ℂ) + (mt : ℂ)) / 2) * I_sq,
      show 1 + (((u j + y : ℤ) : ℂ) - I * (a j + z₀)) / 2 = 1 - (αt j + αt k) - (m : ℂ) by
        simp only [y, z₀, αt, wilsonAlphaTilde_apply]; push_cast
        linear_combination (((m : ℂ) + (mt : ℂ)) / 2) * I_sq,
      show (((u j - y : ℤ) : ℂ) + I * (a j - z₀)) / 2 = α j - α k - (mt : ℂ) by
        simp only [y, z₀, α, wilsonAlpha_apply]; push_cast
        linear_combination (((m : ℂ) + (mt : ℂ)) / 2) * I_sq,
      show 1 + (((u j - y : ℤ) : ℂ) - I * (a j - z₀)) / 2 = 1 + αt k - αt j + (m : ℂ) by
        simp only [y, z₀, αt, wilsonAlphaTilde_apply]; push_cast
        linear_combination -(((m : ℂ) + (mt : ℂ)) / 2) * I_sq,
      div_eq_mul_inv, div_eq_mul_inv,
      Gamma_add_nat_eq_mul_ascPochhammer (im_wilsonAlpha_add_ne_zero (hre_add j k)),
      inv_Gamma_one_sub_sub_nat_eq_of_im_ne_zero (im_wilsonAlphaTilde_add_ne_zero (hre_add j k)),
      Gamma_sub_nat_eq_of_im_ne_zero
        (im_wilsonAlpha_sub_ne_zero (hre_sub j k (Finset.ne_of_mem_erase hj))),
      show 1 - (α j - α k) + (mt : ℂ) = 1 + α k - α j + (mt : ℂ) by ring]
    ring
  rw [wilsonPoleTerm_apply]
  change ((z₀ ^ 2 + (y : ℂ) ^ 2) * (-1 : ℂ) ^ mt /
      (2 * (m.factorial : ℂ) * (mt.factorial : ℂ))) * complexPairGammaPos (a k + z₀) (u k + y) *
      ∏ j ∈ E, (complexPairGammaPos (a j + z₀) (u j + y) *
        complexPairGammaPos (a j - z₀) (u j - y)) = _
  rw [hz2y2, hcpg_kk, Finset.prod_congr rfl hcpg_pair]
  simp only [Finset.prod_mul_distrib, E, prod_const_fin4_erase, wilsonPolePrefactor_apply]
  rw [show (-(2 * α k + 2 * (mt : ℂ)) * (2 * αt k + 2 * (m : ℂ)) * (-1 : ℂ) ^ mt) /
      (2 * (m.factorial : ℂ) * (mt.factorial : ℂ)) =
      (-1 / 2 : ℂ) * (2 * α k + 2 * (mt : ℂ)) * (2 * αt k + 2 * (m : ℂ)) * (-1 : ℂ) ^ mt *
        (m.factorial : ℂ)⁻¹ * (mt.factorial : ℂ)⁻¹ by rw [div_eq_mul_inv, mul_inv, mul_inv]; ring]
  have h1 : ∀ x : ℂ, x = ((-1 : ℂ) ^ mt * ((-1 : ℂ) ^ mt) ^ 3) *
      ((-1 : ℂ) ^ m * ((-1 : ℂ) ^ m) ^ 3) * x := fun x ↦ by
    rw [neg_one_pow_mul_cube, neg_one_pow_mul_cube, one_mul, one_mul]
  refine Eq.trans ?_ (h1 _).symm
  ring

end DougallFactorization

/-! ### Section 4: Algebraic Collapse of Closed-Form Dougall Products -/

section ClosedSum

/-- Closed-form value of the `k`-th pole family after evaluating both regularized Dougall
`${}_5F_4(1)` sums. -/
noncomputable def wilsonClosedTerm (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) : ℂ :=
  wilsonPolePrefactor a u k *
    (Gamma (1 - ∑ i : Fin 4, wilsonAlpha a u i) * (Gamma (2 * wilsonAlpha a u k))⁻¹ *
      ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2),
        (Gamma (1 - wilsonAlpha a u p.1 - wilsonAlpha a u p.2))⁻¹) *
    (Gamma (1 - ∑ i : Fin 4, wilsonAlphaTilde a u i) * (Gamma (2 * wilsonAlphaTilde a u k))⁻¹ *
      ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2),
        (Gamma (1 - wilsonAlphaTilde a u p.1 - wilsonAlphaTilde a u p.2))⁻¹)

/-- Unapplied definitional equation for `wilsonClosedTerm`. -/
theorem wilsonClosedTerm_def :
    wilsonClosedTerm = fun (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) ↦
      wilsonPolePrefactor a u k *
        (Gamma (1 - ∑ i : Fin 4, wilsonAlpha a u i) * (Gamma (2 * wilsonAlpha a u k))⁻¹ *
          ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2),
            (Gamma (1 - wilsonAlpha a u p.1 - wilsonAlpha a u p.2))⁻¹) *
        (Gamma (1 - ∑ i : Fin 4, wilsonAlphaTilde a u i) * (Gamma (2 * wilsonAlphaTilde a u k))⁻¹ *
          ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2),
            (Gamma (1 - wilsonAlphaTilde a u p.1 - wilsonAlphaTilde a u p.2))⁻¹) := by rfl

/-- Pointwise evaluation of `wilsonClosedTerm`. -/
@[simp, grind =]
theorem wilsonClosedTerm_apply (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) :
    wilsonClosedTerm a u k =
      wilsonPolePrefactor a u k *
        (Gamma (1 - ∑ i : Fin 4, wilsonAlpha a u i) * (Gamma (2 * wilsonAlpha a u k))⁻¹ *
          ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2),
            (Gamma (1 - wilsonAlpha a u p.1 - wilsonAlpha a u p.2))⁻¹) *
        (Gamma (1 - ∑ i : Fin 4, wilsonAlphaTilde a u i) * (Gamma (2 * wilsonAlphaTilde a u k))⁻¹ *
          ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2),
            (Gamma (1 - wilsonAlphaTilde a u p.1 - wilsonAlphaTilde a u p.2))⁻¹) := by rfl

private lemma sin_two_pi_mul_wilsonAlphaTilde (a : Fin 4 → ℂ) (u : Fin 4 → ℤ) (k : Fin 4) :
    sin ((Real.pi : ℂ) * (2 * wilsonAlphaTilde a u k)) =
      sin ((Real.pi : ℂ) * (2 * wilsonAlpha a u k)) := by
  rw [show (Real.pi : ℂ) * (2 * wilsonAlphaTilde a u k) =
      (Real.pi : ℂ) * (2 * wilsonAlpha a u k) - ((u k : ℂ) * (2 * Real.pi)) by
      simp only [wilsonAlpha_apply, wilsonAlphaTilde_apply]; ring]
  simpa [mul_assoc, mul_left_comm, mul_comm] using
    sin_sub_int_mul_two_pi ((Real.pi : ℂ) * (2 * wilsonAlpha a u k)) (u k)

private lemma inv_Gamma_one_sub_eq_sin_div_pi_mul_Gamma {w : ℂ} (hw : w.im ≠ 0) :
    (Gamma (1 - w))⁻¹ = (sin ((Real.pi : ℂ) * w) / (Real.pi : ℂ)) * Gamma w := by
  simpa using inv_Gamma_one_sub_sub_nat_eq_of_im_ne_zero hw 0

private lemma Gamma_one_sub_eq_pi_div_sin_mul_inv_Gamma {w : ℂ} (hw : w.im ≠ 0) :
    Gamma (1 - w) = ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * w)) * (Gamma w)⁻¹ := by
  have hG : Gamma w ≠ 0 := Gamma_ne_zero_of_im_ne_zero hw
  apply mul_left_cancel₀ hG
  rw [Gamma_mul_Gamma_one_sub w]
  calc (Real.pi : ℂ) / sin ((Real.pi : ℂ) * w)
      = ((Real.pi : ℂ) / sin ((Real.pi : ℂ) * w)) * (Gamma w * (Gamma w)⁻¹) := by
          rw [mul_inv_cancel₀ hG, mul_one]
    _ = Gamma w * (((Real.pi : ℂ) / sin ((Real.pi : ℂ) * w)) * (Gamma w)⁻¹) := by ring

private lemma prod_const_fin4_pairs (k : Fin 4) (c : ℂ) :
    (∏ _p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2), c) = c ^ 3 := by
  rw [Finset.prod_const, show ((Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2)).card = 3 by
    revert k; decide]

private lemma prod_erase_mul_prod_pairs_eq_prod_Ioi (f : Fin 4 → Fin 4 → ℂ)
    (hsym : ∀ i j : Fin 4, f i j = f j i) (k : Fin 4) :
    (∏ j ∈ Finset.univ.erase k, f j k) *
      (∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2), f p.1 p.2) =
      ∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, f i j := by
  rw [Fin.prod_univ_four,
    show Finset.Ioi (0 : Fin 4) = {1, 2, 3} by decide,
    show Finset.Ioi (1 : Fin 4) = {2, 3} by decide,
    show Finset.Ioi (2 : Fin 4) = {3} by decide,
    show Finset.Ioi (3 : Fin 4) = ∅ by decide,
    prod_triple (by decide) (by decide) (by decide), Finset.prod_pair (by decide),
    Finset.prod_singleton, Finset.prod_empty, mul_one]
  match k with
  | 0 =>
    rw [fin4_pairs_0, fin4_erase_0]; repeat rw [prod_triple (by decide) (by decide) (by decide)]
    rw [hsym 1 0, hsym 2 0, hsym 3 0]; ring
  | 1 =>
    rw [fin4_pairs_1, fin4_erase_1]; repeat rw [prod_triple (by decide) (by decide) (by decide)]
    rw [hsym 2 1, hsym 3 1]; ring
  | 2 =>
    rw [fin4_pairs_2, fin4_erase_2]; repeat rw [prod_triple (by decide) (by decide) (by decide)]
    rw [hsym 3 2]; ring
  | 3 =>
    rw [fin4_pairs_3, fin4_erase_3]; repeat rw [prod_triple (by decide) (by decide) (by decide)]
    ring

private lemma complexPairGammaPos_add_eq_Gamma_div (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    {i j : Fin 4} (hre : (a i + a j).re ≠ 0) :
    complexPairGammaPos (a i + a j) (u i + u j) =
      Gamma (wilsonAlpha a u i + wilsonAlpha a u j) *
        (Gamma (1 - wilsonAlphaTilde a u i - wilsonAlphaTilde a u j))⁻¹ := by
  rw [complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero hre, complexPairGamma_apply,
    div_eq_mul_inv,
    show (((u i + u j : ℤ) : ℂ) + I * (a i + a j)) / 2 = wilsonAlpha a u i + wilsonAlpha a u j by
      simp only [wilsonAlpha_apply]; push_cast; ring,
    show 1 + (((u i + u j : ℤ) : ℂ) - I * (a i + a j)) / 2 =
      1 - wilsonAlphaTilde a u i - wilsonAlphaTilde a u j by
      simp only [wilsonAlphaTilde_apply]; push_cast; ring]

private lemma inv_complexPairGammaPos_sum_eq (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (hre_sum : (∑ i : Fin 4, a i).re ≠ 0) :
    (complexPairGammaPos (∑ i : Fin 4, a i) (∑ i : Fin 4, u i))⁻¹ =
      (Gamma (∑ i : Fin 4, wilsonAlpha a u i))⁻¹ *
        Gamma (1 - ∑ i : Fin 4, wilsonAlphaTilde a u i) := by
  rw [complexPairGammaPos_eq_complexPairGamma_of_re_ne_zero hre_sum, complexPairGamma_apply,
    inv_div, div_eq_mul_inv, mul_comm,
    show (((∑ i : Fin 4, u i : ℤ) : ℂ) + I * ∑ i : Fin 4, a i) / 2 =
      ∑ i : Fin 4, wilsonAlpha a u i by
      simp only [wilsonAlpha_apply, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum,
        Int.cast_sum],
    show 1 + (((∑ i : Fin 4, u i : ℤ) : ℂ) - I * ∑ i : Fin 4, a i) / 2 =
      1 - ∑ i : Fin 4, wilsonAlphaTilde a u i by
      simp only [wilsonAlphaTilde_apply, ← Finset.sum_div, Finset.sum_add_distrib,
        Finset.sum_neg_distrib, ← Finset.mul_sum, Int.cast_sum]; ring]

private lemma wilsonClosedTerm_algebra
    {p g2a g2at ssum gsum gsumt s2a psinA psinSub pGa pGat pPa pPat : ℂ}
    (hp : p ≠ 0) (hg2a : g2a ≠ 0) (hg2at : g2at ≠ 0) (hssum : ssum ≠ 0) (hpsinSub : psinSub ≠ 0) :
    (-1 / 2) * (g2a * (pGa * (p ^ 3 / psinSub))) * ((s2a / p) * g2at * pGat) *
      ((p / ssum) * gsum⁻¹ * g2a⁻¹ * ((psinA / p ^ 3) * pPa)) * (gsumt * g2at⁻¹ * pPat) =
    ((-1 / 2) / ssum * ((pGa * pGat * (pPa * pPat)) * (gsum⁻¹ * gsumt))) *
      (s2a * psinA / psinSub) := by
  field_simp [hp, hg2a, hg2at, hssum, hpsinSub]

private lemma wilsonClosedTerm_eq_trig_mul_rhs (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (hre_add : ∀ i j : Fin 4, (a i + a j).re ≠ 0)
    (hre_sub : ∀ i j : Fin 4, i ≠ j → (a i - a j).re ≠ 0)
    (hre_sum : (∑ i : Fin 4, a i).re ≠ 0) (k : Fin 4) :
    wilsonClosedTerm a u k =
      (((-1 / 2 : ℂ) / sin ((Real.pi : ℂ) * ∑ i : Fin 4, wilsonAlpha a u i)) *
        ((∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGammaPos (a i + a j) (u i + u j)) /
          complexPairGammaPos (∑ i : Fin 4, a i) (∑ i : Fin 4, u i))) *
      ((sin (2 * ((Real.pi : ℂ) * wilsonAlpha a u k)) *
          ∏ p ∈ (Finset.univ.erase k).offDiag.filter (fun p ↦ p.1 < p.2),
            sin ((Real.pi : ℂ) * wilsonAlpha a u p.1 + (Real.pi : ℂ) * wilsonAlpha a u p.2)) /
        ∏ j ∈ Finset.univ.erase k,
          sin ((Real.pi : ℂ) * wilsonAlpha a u j - (Real.pi : ℂ) * wilsonAlpha a u k)) := by
  let α := wilsonAlpha a u; let αt := wilsonAlphaTilde a u
  let E := Finset.univ.erase k; let P := E.offDiag.filter (fun p ↦ p.1 < p.2)
  have hpi : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  have him_sum : (∑ i : Fin 4, α i).im ≠ 0 := by
    rw [show (∑ i : Fin 4, α i).im = (∑ i : Fin 4, a i).re / 2 by
      simp [α, wilsonAlpha_apply, Finset.sum_div]]
    exact div_ne_zero hre_sum two_ne_zero
  have hG2ak := Gamma_ne_zero_of_im_ne_zero (im_two_mul_wilsonAlpha_ne_zero (u := u) (hre_add k k))
  have hG2atk :=
    Gamma_ne_zero_of_im_ne_zero (im_two_mul_wilsonAlphaTilde_ne_zero (u := u) (hre_add k k))
  have hsin_sum := sin_pi_mul_ne_zero_of_im_ne_zero him_sum
  have hprod_sin_sub_ne : (∏ j ∈ E, sin ((Real.pi : ℂ) * (α j - α k))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j hj ↦ sin_pi_mul_ne_zero_of_im_ne_zero
      (im_wilsonAlpha_sub_ne_zero (hre_sub j k (Finset.ne_of_mem_erase hj)))
  have hjk_refl : ∀ j ∈ E,
      (sin ((Real.pi : ℂ) * (αt j + αt k)) / (Real.pi : ℂ)) * Gamma (αt j + αt k) =
        (Gamma (1 - αt j - αt k))⁻¹ := fun j _ ↦ by
    have him := im_wilsonAlphaTilde_add_ne_zero (u := u) (hre_add j k)
    simpa only [sub_add_eq_sub_sub] using (inv_Gamma_one_sub_eq_sin_div_pi_mul_Gamma him).symm
  have hpair_refl : ∀ p ∈ P, (Gamma (1 - α p.1 - α p.2))⁻¹ =
      (sin ((Real.pi : ℂ) * (α p.1 + α p.2)) / (Real.pi : ℂ)) * Gamma (α p.1 + α p.2) :=
    fun p _ ↦ by simpa only [sub_add_eq_sub_sub] using
      inv_Gamma_one_sub_eq_sin_div_pi_mul_Gamma (im_wilsonAlpha_add_ne_zero (hre_add p.1 p.2))
  have hprod_jk : (∏ j ∈ E, Gamma (α j + α k)) * (∏ j ∈ E, (Gamma (1 - αt j - αt k))⁻¹) =
      ∏ j ∈ E, complexPairGammaPos (a j + a k) (u j + u k) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦
      (complexPairGammaPos_add_eq_Gamma_div a u (hre_add j k)).symm
  have hprod_pairs : (∏ p ∈ P, Gamma (α p.1 + α p.2)) * (∏ p ∈ P, (Gamma (1 - αt p.1 - αt p.2))⁻¹) =
      ∏ p ∈ P, complexPairGammaPos (a p.1 + a p.2) (u p.1 + u p.2) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ ↦
      (complexPairGammaPos_add_eq_Gamma_div a u (hre_add p.1 p.2)).symm
  have hprod_six := prod_erase_mul_prod_pairs_eq_prod_Ioi
    (fun i j ↦ complexPairGammaPos (a i + a j) (u i + u j))
    (fun i j ↦ by rw [add_comm (a i) (a j), add_comm (u i) (u j)]) k
  have hsin_add : (∏ p ∈ P, sin ((Real.pi : ℂ) * (α p.1 + α p.2))) =
      ∏ p ∈ P, sin ((Real.pi : ℂ) * α p.1 + (Real.pi : ℂ) * α p.2) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [mul_add]
  have hsin_sub : (∏ j ∈ E, sin ((Real.pi : ℂ) * (α j - α k))) =
      ∏ j ∈ E, sin ((Real.pi : ℂ) * α j - (Real.pi : ℂ) * α k) :=
    Finset.prod_congr rfl fun _ _ ↦ by rw [mul_sub]
  have hrhs_div :
      (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGammaPos (a i + a j) (u i + u j)) /
        complexPairGammaPos (∑ i : Fin 4, a i) (∑ i : Fin 4, u i) =
      (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGammaPos (a i + a j) (u i + u j)) *
        ((Gamma (∑ i : Fin 4, α i))⁻¹ * Gamma (1 - ∑ i : Fin 4, αt i)) := by
    rw [div_eq_mul_inv, inv_complexPairGammaPos_sum_eq a u hre_sum]
  rw [wilsonClosedTerm_apply, wilsonPolePrefactor_apply, sin_two_pi_mul_wilsonAlphaTilde,
    Gamma_one_sub_eq_pi_div_sin_mul_inv_Gamma him_sum,
    Finset.prod_congr rfl hjk_refl, Finset.prod_congr rfl hpair_refl]
  simp only [Finset.prod_mul_distrib, Finset.prod_div_distrib, E, P, prod_const_fin4_erase,
    prod_const_fin4_pairs]
  rw [show (Real.pi : ℂ) * (2 * α k) = 2 * ((Real.pi : ℂ) * α k) by ring,
    hsin_add, hsin_sub, hrhs_div, ← hprod_six, ← hprod_jk, ← hprod_pairs]
  have hprod_sin_sub_ne' :
      (∏ j ∈ E, sin ((Real.pi : ℂ) * α j - (Real.pi : ℂ) * α k)) ≠ 0 := by rwa [← hsin_sub]
  exact wilsonClosedTerm_algebra hpi hG2ak hG2atk hsin_sum hprod_sin_sub_ne'

/-- **Algebraic collapse of the four closed-form Dougall evaluation products**:
the sum of `wilsonClosedTerm a u k` over `k : Fin 4` equals the six-over-one product of
`Complex.complexPairGammaPos` factors representing the de Branges--Wilson integral evaluation. -/
theorem sum_wilsonClosedTerm_eq_rhsPos (a : Fin 4 → ℂ) (u : Fin 4 → ℤ)
    (hre_add : ∀ i j : Fin 4, (a i + a j).re ≠ 0)
    (hre_sub : ∀ i j : Fin 4, i ≠ j → (a i - a j).re ≠ 0)
    (hre_sum : (∑ i : Fin 4, a i).re ≠ 0) :
    (∑ k : Fin 4, wilsonClosedTerm a u k) =
      (∏ i : Fin 4, ∏ j ∈ Finset.Ioi i, complexPairGammaPos (a i + a j) (u i + u j)) /
        complexPairGammaPos (∑ i : Fin 4, a i) (∑ i : Fin 4, u i) := by
  rw [Finset.sum_congr rfl fun k _ ↦
      wilsonClosedTerm_eq_trig_mul_rhs a u hre_add hre_sub hre_sum k, ← Finset.mul_sum]
  have hdiff : ∀ i j : Fin 4, i ≠ j →
      sin ((Real.pi : ℂ) * wilsonAlpha a u j - (Real.pi : ℂ) * wilsonAlpha a u i) ≠ 0 :=
    fun i j hij ↦ by
      rw [← mul_sub]
      exact sin_pi_mul_ne_zero_of_im_ne_zero (im_wilsonAlpha_sub_ne_zero (hre_sub j i hij.symm))
  rw [sum_sin_deBrangesWilson_eq (fun i ↦ (Real.pi : ℂ) * wilsonAlpha a u i) hdiff,
    ← Finset.mul_sum]
  have him_sum : (∑ i : Fin 4, wilsonAlpha a u i).im ≠ 0 := by
    rw [show (∑ i : Fin 4, wilsonAlpha a u i).im = (∑ i : Fin 4, a i).re / 2 by
      simp [wilsonAlpha_apply, Finset.sum_div]]; exact div_ne_zero hre_sum two_ne_zero
  have hsin_sum : sin ((Real.pi : ℂ) * ∑ i : Fin 4, wilsonAlpha a u i) ≠ 0 :=
    sin_pi_mul_ne_zero_of_im_ne_zero him_sum
  field_simp [hsin_sum]

end ClosedSum

/-! ### Section 5: Non-Vacuity Witnesses -/

section Witnesses

/-- Concrete parameter witness showing that the real-part separation hypotheses of
`wilsonPoleTerm_eq_mul_regularizedDougall` and `sum_wilsonClosedTerm_eq_rhsPos` are jointly
satisfiable with `∑ i, u i = 0`. -/
theorem exists_wilsonAlgebra_params :
    ∃ (a : Fin 4 → ℂ) (u : Fin 4 → ℤ),
      (∀ i j : Fin 4, (a i + a j).re ≠ 0) ∧
      (∀ i j : Fin 4, i ≠ j → (a i - a j).re ≠ 0) ∧
      (∑ i : Fin 4, a i).re ≠ 0 ∧ ∑ i : Fin 4, u i = 0 := by
  refine ⟨fun k ↦ ((2 * (k : ℕ) + 1 : ℕ) : ℂ) - I / 8, fun _ ↦ 0, ?_, ?_, ?_, by simp⟩
  · intro i j; simp only [add_re, sub_re, natCast_re, div_ofNat_re, I_re, zero_div, sub_zero]
    positivity
  · intro i j hij h
    simp only [sub_re, natCast_re, div_ofNat_re, I_re, zero_div, sub_zero] at h
    push_cast at h
    exact hij (Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ))))
  · simp [Fin.sum_univ_four]; norm_num

/-- Non-vacuity witness for `sum_sin_deBrangesWilson_eq` with nonzero denominators and nonzero
right-hand side. -/
theorem exists_sum_sin_deBrangesWilson_witness :
    ∃ α : Fin 4 → ℂ, (∀ i j : Fin 4, i ≠ j → sin (α j - α i) ≠ 0) ∧
      -2 * sin (∑ i : Fin 4, α i) ≠ 0 := by
  refine ⟨fun k ↦ (Real.pi : ℂ) * (((k : ℕ) + 1 : ℂ) * I), ?_, ?_⟩
  · intro i j hij; rw [← mul_sub]; apply sin_pi_mul_ne_zero_of_im_ne_zero
    simp only [sub_im, mul_im, add_re, natCast_re, one_re, I_im, mul_one, add_im, natCast_im,
      one_im, add_zero, I_re, mul_zero]
    exact fun h ↦ hij (Fin.ext (by exact_mod_cast (by linarith : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ))))
  · rw [← Finset.mul_sum]
    refine mul_ne_zero (by norm_num) (sin_pi_mul_ne_zero_of_im_ne_zero ?_)
    simp [Fin.sum_univ_four]; norm_num

end Witnesses

end Complex

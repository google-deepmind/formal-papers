module

public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
public import Mathlib.NumberTheory.ModularForms.Discriminant

import Mathlib.Analysis.SpecialFunctions.Complex.Log
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.Analysis.Complex.UpperHalfPlane.Cpow
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic

/-!
# The Petersson–Knopp Multiplier System for the Dedekind Eta Function

This module establishes the exact transformation law for Mathlib's Dedekind eta function
`ModularForm.eta` under every matrix $\gamma = \begin{pmatrix} a & b \\ c & d \end{pmatrix} \in
\mathrm{SL}_2(\mathbb{Z})$, proved unconditionally under standard Lean axioms by Euclidean
descent on $c$ using the generators $S, T \in \mathrm{SL}_2(\mathbb{Z})$ and quadratic reciprocity
for the Jacobi symbol (`jacobiSym.quadratic_reciprocity`).

For $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with $c > 0$, we define the Petersson–Knopp multiplier
in both the odd-$c$ and odd-$d$ forms:

* `ModularForm.etaMultOddC a b c d`:
  $\left(\frac{d}{c}\right) \exp\!\left(\frac{\pi i}{12}\bigl((a + d) c - b d (c^2 - 1)
  - 3 c\bigr)\right)$,
* `ModularForm.etaMultOddD a b c d`:
  $\left(\frac{c}{|d|}\right) \exp\!\left(\frac{\pi i}{12}\bigl((a + d) c + b d (1 - c^2)
  + 3 d - 3 - 3 c d\bigr)\right)$,

together with the unified multiplier `ModularForm.etaMult a b c d`, which selects `etaMultOddC`
when `c` is odd and `etaMultOddD` when `c` is even (in which case `d` is odd since
$a d - b c = 1$). We prove that the two formulas agree whenever $c > 0$ and both $c$ and $d$ are
odd (for $d$ of either sign), that `etaMult` satisfies the left-translation law under
$T^k \gamma$, the conjugation symmetry under $(a, b, c, d) \mapsto (-a, b, c, -d)$, and the
inversion law under $S \gamma$ for $a, c > 0$. Combining these with the principal square-root
cocycle $\sqrt{\gamma \cdot \tau}\,\sqrt{c\tau + d} = \sqrt{a\tau + b}$ on $\mathbb{H}$ gives
the exact transformation law
$$\eta(\gamma \cdot \tau) = \varepsilon(\gamma)\,\sqrt{c\tau + d}\,\eta(\tau)$$
for every $\gamma \in \mathrm{SL}_2(\mathbb{Z})$ with $c > 0$, as well as the translation law for
$c = 0$ and the exact norm identity $\|\eta(\gamma \cdot \tau)\| = \|c\tau + d\|^{1/2}
\|\eta(\tau)\|$ for all $\gamma \in \mathrm{SL}_2(\mathbb{Z})$.

## Main declarations

* `ModularForm.etaMultOddC`, `ModularForm.etaMultOddD`, `ModularForm.etaMult`: the odd-$c$,
  odd-$d$, and unified Petersson–Knopp multipliers.
* `ModularForm.etaMultOddC_eq_etaMultOddD`: agreement of the odd-$c$ and odd-$d$ multipliers when
  $c > 0$ and both $c$ and $d$ are odd.
* `ModularForm.etaMult_conj_symm`, `ModularForm.etaMult_left_shift`, `ModularForm.etaMult_S_mul`:
  conjugation symmetry, left-translation law, and $S$-inversion law for `etaMult`.
* `ModularForm.norm_etaMult`, `ModularForm.etaMult_pow_twentyFour`, `ModularForm.etaMult_ne_zero`:
  unit-circle, $24$-th root of unity, and nonvanishing properties.
* `ModularForm.eta_add_int`, `ModularForm.eta_add_half`, `ModularForm.eta_sub_half`,
  `ModularForm.eta_neg_one_div`: exact $T^n$-, half-shift ($\tau \pm 1/2$), and $S$-transformations
  of `ModularForm.eta`.
* `ModularForm.eta_SL_smul`, `ModularForm.eta_SL_smul_of_odd_c`,
  `ModularForm.eta_SL_smul_of_odd_d`, `ModularForm.eta_SL_smul_of_c_eq_zero`: exact transformation
  laws of `ModularForm.eta` under $\mathrm{SL}_2(\mathbb{Z})$.
* `ModularForm.norm_eta_SL_smul`: norm transformation law for all
  $\gamma \in \mathrm{SL}_2(\mathbb{Z})$.

## Source correspondence

Reusable number-theory infrastructure for the Dedekind eta multiplier system (Petersson 1954;
Knopp, *Modular Functions in Analytic Number Theory*, Ch. 4; Apostol, *Modular Functions and
Dirichlet Series in Number Theory*, Ch. 3).

## References

* Frits Beukers, Wei-Lun Tsai, Dongxi Ye, *Lucas congruences using modular forms*,
  arXiv:2408.16616 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Matrix Matrix.SpecialLinearGroup
open UpperHalfPlane hiding I
open scoped Real MatrixGroups ModularForm

namespace ModularForm

/-! ### 1. Definitions of the Petersson–Knopp Multipliers -/

/-- The Petersson–Knopp multiplier for `ModularForm.eta` in odd-`c` form:
`(d / c) * exp (π i / 12 * ((a + d) * c - b * d * (c ^ 2 - 1) - 3 * c))`. -/
noncomputable def etaMultOddC (a b c d : ℤ) : ℂ :=
  (jacobiSym d c.natAbs : ℂ) *
    cexp (π * I / 12 * (((a + d) * c - b * d * (c ^ 2 - 1) - 3 * c : ℤ) : ℂ))

/-- Defining formula for `ModularForm.etaMultOddC`. -/
theorem etaMultOddC_def (a b c d : ℤ) :
    etaMultOddC a b c d = (jacobiSym d c.natAbs : ℂ) *
      cexp (π * I / 12 * (((a + d) * c - b * d * (c ^ 2 - 1) - 3 * c : ℤ) : ℂ)) := by
  rw [etaMultOddC]

/-- The Petersson–Knopp multiplier for `ModularForm.eta` in odd-`d` form:
`(c / |d|) * exp (π i / 12 * ((a + d) * c + b * d * (1 - c ^ 2) + 3 * d - 3 - 3 * c * d))`. -/
noncomputable def etaMultOddD (a b c d : ℤ) : ℂ :=
  (jacobiSym c d.natAbs : ℂ) *
    cexp (π * I / 12 * (((a + d) * c + b * d * (1 - c ^ 2) + 3 * d - 3 - 3 * c * d : ℤ) : ℂ))

/-- Defining formula for `ModularForm.etaMultOddD`. -/
theorem etaMultOddD_def (a b c d : ℤ) :
    etaMultOddD a b c d = (jacobiSym c d.natAbs : ℂ) *
      cexp (π * I / 12 *
        (((a + d) * c + b * d * (1 - c ^ 2) + 3 * d - 3 - 3 * c * d : ℤ) : ℂ)) := by
  rw [etaMultOddD]

/-- The unified Petersson–Knopp multiplier for `ModularForm.eta` on `SL(2, ℤ)` matrices with
`c > 0`: uses `etaMultOddC` when `c` is odd and `etaMultOddD` when `c` is even (so `d` is odd
when `a * d - b * c = 1`). -/
noncomputable def etaMult (a b c d : ℤ) : ℂ :=
  if c % 2 = 1 then etaMultOddC a b c d else etaMultOddD a b c d

/-- Defining formula for `ModularForm.etaMult`. -/
theorem etaMult_def (a b c d : ℤ) :
    etaMult a b c d = if c % 2 = 1 then etaMultOddC a b c d else etaMultOddD a b c d := by
  rw [etaMult]

/-- When `c` is odd, `etaMult` equals `etaMultOddC`. -/
theorem etaMult_of_odd_c {a b c d : ℤ} (hc : Odd c) :
    etaMult a b c d = etaMultOddC a b c d := by
  rw [etaMult_def, ite_eq_left (Int.odd_iff.mp hc)]

/-- When `c` is even, `etaMult` equals `etaMultOddD`. -/
theorem etaMult_of_even_c {a b c d : ℤ} (hc : Even c) :
    etaMult a b c d = etaMultOddD a b c d := by
  rw [etaMult_def, ite_eq_right (by have := Int.even_iff.mp hc; omega)]

@[simp, grind =]
theorem etaMultOddC_one_c (a b d : ℤ) :
    etaMultOddC a b 1 d = cexp (π * I / 12 * ((a : ℂ) + d - 3)) := by
  rw [etaMultOddC_def]
  simp only [Int.natAbs_one, jacobiSym.one_right, Int.cast_one, one_mul, one_pow, sub_self,
    mul_zero, sub_zero, mul_one]
  push_cast
  rfl

@[simp, grind =]
theorem etaMultOddD_one_c (a b d : ℤ) :
    etaMultOddD a b 1 d = cexp (π * I / 12 * ((a : ℂ) + d - 3)) := by
  rw [etaMultOddD_def]
  simp only [jacobiSym.one_left, Int.cast_one, one_mul]
  congr 2
  push_cast
  ring

@[simp, grind =]
theorem etaMult_one_c (a b d : ℤ) :
    etaMult a b 1 d = cexp (π * I / 12 * ((a : ℂ) + d - 3)) := by
  rw [etaMult_of_odd_c odd_one, etaMultOddC_one_c]

@[simp, grind =]
theorem etaMultOddD_zero_c_one_d (a b : ℤ) :
    etaMultOddD a b 0 1 = cexp (π * I / 12 * (b : ℂ)) := by
  rw [etaMultOddD_def]
  simp

@[simp, grind =]
theorem etaMult_zero_c_one_d (a b : ℤ) :
    etaMult a b 0 1 = cexp (π * I / 12 * (b : ℂ)) := by
  rw [etaMult_def, ite_eq_right (by decide), etaMultOddD_zero_c_one_d]

/-! ### 2. 24-th Root-of-Unity and Elementary Arithmetic Helpers -/

private lemma cexp_twelfth_add (m n : ℤ) :
    cexp (π * I / 12 * ((m + n : ℤ) : ℂ)) =
      cexp (π * I / 12 * (m : ℂ)) * cexp (π * I / 12 * (n : ℂ)) := by
  rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma cexp_twelfth_twentyFour_mul (k : ℤ) :
    cexp (π * I / 12 * ((24 * k : ℤ) : ℂ)) = 1 := by
  rw [show π * I / 12 * ((24 * k : ℤ) : ℂ) = (k : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private lemma cexp_twelfth_eq_of_dvd (m n : ℤ) (h : (24 : ℤ) ∣ m - n) :
    cexp (π * I / 12 * (m : ℂ)) = cexp (π * I / 12 * (n : ℂ)) := by
  obtain ⟨k, hk⟩ := h
  rw [show m = n + 24 * k by omega, cexp_twelfth_add, cexp_twelfth_twentyFour_mul, mul_one]

private lemma cexp_twelfth_twelve_mul (k : ℤ) :
    cexp (π * I / 12 * ((12 * k : ℤ) : ℂ)) = (-1 : ℂ) ^ k := by
  rw [show π * I / 12 * ((12 * k : ℤ) : ℂ) = (k : ℂ) * (π * I) by push_cast; ring,
    exp_intCast_mul, Complex.exp_pi_mul_I]

private lemma cexp_twelfth_twelve_mul_nat (k : ℕ) :
    cexp (π * I / 12 * ((12 * (k : ℤ) : ℤ) : ℂ)) = (-1 : ℂ) ^ k := by
  rw [cexp_twelfth_twelve_mul, zpow_natCast]

private lemma cexp_twelfth_neg_six :
    cexp (π * I / 12 * ((-6 : ℤ) : ℂ)) = -I := by
  rw [show π * I / 12 * ((-6 : ℤ) : ℂ) = -(π / 2 * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]

private lemma cexp_twelfth_three :
    cexp (π * I / 12 * ((3 : ℤ) : ℂ)) = cexp (π * I / 4) := by
  congr 1; push_cast; ring

private lemma star_cexp_twelfth (m : ℤ) :
    star (cexp (π * I / 12 * (m : ℂ))) = cexp (π * I / 12 * ((-m : ℤ) : ℂ)) := by
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_div₀, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_intCast,
    Int.cast_neg]
  ring

private lemma norm_cexp_twelfth (m : ℤ) : ‖cexp (π * I / 12 * (m : ℂ))‖ = 1 := by
  rw [show π * I / 12 * (m : ℂ) = ((π * (m : ℝ) / 12 : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma cexp_twelfth_pow_twentyFour (m : ℤ) :
    cexp (π * I / 12 * (m : ℂ)) ^ 24 = 1 := by
  rw [← exp_natCast_mul,
    show (24 : ℕ) * (π * I / 12 * (m : ℂ)) = (m : ℂ) * (2 * π * I) by push_cast; ring,
    Complex.exp_int_mul_two_pi_mul_I]

private lemma twentyFour_dvd_of_eight_of_three {x : ℤ} (h8 : (8 : ℤ) ∣ x) (h3 : (3 : ℤ) ∣ x) :
    (24 : ℤ) ∣ x := by
  obtain ⟨u, hu⟩ := h8
  obtain ⟨v, hv⟩ := h3
  exact ⟨3 * u - v, by linarith⟩

private lemma eight_dvd_sq_sub_one_of_odd {x : ℤ} (hx : Odd x) : (8 : ℤ) ∣ x ^ 2 - 1 := by
  obtain ⟨m, rfl⟩ := hx
  rcases Int.even_or_odd m with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact ⟨2 * t ^ 2 + t, by ring⟩
  · exact ⟨2 * t ^ 2 + 3 * t + 1, by ring⟩

private lemma eq_of_mul_eq_one_trichotomy {x y : ℤ} (hxy : x * y = 1)
    (hx : x = 0 ∨ x = 1 ∨ x = -1) (hy : y = 0 ∨ y = 1 ∨ y = -1) : x = y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | (norm_num at hxy)

private lemma odd_of_det_even_left {a b c d : ℤ} (hdet : a * d - b * c = 1) (ha : Even a) :
    Odd b ∧ Odd c := by
  constructor
  · by_contra hb
    have h := (ha.mul_right d).sub ((Int.not_odd_iff_even.mp hb).mul_right c)
    rw [hdet] at h
    exact Int.not_even_one h
  · by_contra hc
    have h := (ha.mul_right d).sub ((Int.not_odd_iff_even.mp hc).mul_left b)
    rw [hdet] at h
    exact Int.not_even_one h

private lemma jacobiSym_eq_of_mul_mod {x y : ℤ} {n : ℕ} (hn : (n : ℤ) ∣ x * y - 1) :
    jacobiSym x n = jacobiSym y n := by
  have hmul : jacobiSym x n * jacobiSym y n = 1 := by
    rw [← jacobiSym.mul_left]
    have hmod : (x * y) % (n : ℤ) = 1 % (n : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hn)
    rw [jacobiSym.mod_left' hmod, jacobiSym.one_left]
  exact eq_of_mul_eq_one_trichotomy hmul (jacobiSym.trichotomy x n) (jacobiSym.trichotomy y n)

private lemma jacobiSym_ne_zero_of_coprime {x : ℤ} {n : ℕ} (hcop : Int.gcd x n = 1) :
    jacobiSym x n ≠ 0 := by
  intro h0
  exact (jacobiSym.eq_zero_iff.mp h0).2 hcop

/-! ### 3. Pure Arithmetic Identities for the Multiplier -/

/-- **Compatibility of `etaMultOddC` and `etaMultOddD`.** Whenever `c > 0` is odd and `d` is odd
(of either sign), the odd-`c` and odd-`d` formulas agree by quadratic reciprocity. -/
theorem etaMultOddC_eq_etaMultOddD (a b : ℤ) {c d : ℤ} (hc_pos : 0 < c) (hc : Odd c)
    (hd : Odd d) : etaMultOddC a b c d = etaMultOddD a b c d := by
  have hc_nat : Odd c.natAbs := Int.natAbs_odd.mpr hc
  have hd_nat : Odd d.natAbs := Int.natAbs_odd.mpr hd
  have hc_eq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc_pos.le
  have hc_mod : c.natAbs % 2 = 1 := Nat.odd_iff.mp hc_nat
  have hd_mod : d.natAbs % 2 = 1 := Nat.odd_iff.mp hd_nat
  rw [etaMultOddC_def, etaMultOddD_def]
  set E₁ : ℤ := (a + d) * c - b * d * (c ^ 2 - 1) - 3 * c
  set E₂ : ℤ := (a + d) * c + b * d * (1 - c ^ 2) + 3 * d - 3 - 3 * c * d
  have hdiff : E₂ = E₁ + (-3 * (c - 1) * (d - 1)) := by dsimp only [E₁, E₂]; ring
  have hqr0 := jacobiSym.quadratic_reciprocity hd_nat hc_nat
  rcases le_or_gt 0 d with hd_nn | hd_neg
  · have hd_eq : (d.natAbs : ℤ) = d := Int.natAbs_of_nonneg hd_nn
    have hqr : jacobiSym d c.natAbs =
        (-1 : ℤ) ^ (c.natAbs / 2 * (d.natAbs / 2)) * jacobiSym c d.natAbs := by
      rw [mul_comm (c.natAbs / 2)]
      simpa only [hc_eq, hd_eq] using hqr0
    have h24 : (24 : ℤ) ∣ (-3 * (c - 1) * (d - 1)) -
        12 * ((c.natAbs / 2 * (d.natAbs / 2) : ℕ) : ℤ) := by
      have hc2 : c - 1 = 2 * (c.natAbs / 2 : ℕ) := by omega
      have hd2 : d - 1 = 2 * (d.natAbs / 2 : ℕ) := by omega
      refine ⟨-((c.natAbs / 2 * (d.natAbs / 2) : ℕ) : ℤ), ?_⟩
      rw [hc2, hd2]; push_cast; ring
    rw [hdiff, cexp_twelfth_add, cexp_twelfth_eq_of_dvd _ _ h24,
      cexp_twelfth_twelve_mul_nat, hqr]
    push_cast; ring
  · have hd_eq : d = -(d.natAbs : ℤ) := by omega
    have hqr : jacobiSym d c.natAbs =
        (-1 : ℤ) ^ (c.natAbs / 2 * (d.natAbs / 2 + 1)) * jacobiSym c d.natAbs := by
      nth_rw 1 [hd_eq]
      rw [jacobiSym.neg _ hc_nat, ZMod.χ₄_eq_neg_one_pow hc_mod,
        hqr0, hc_eq, mul_comm (d.natAbs / 2), ← mul_assoc, ← pow_add,
        add_comm (c.natAbs / 2), ← Nat.mul_add_one]
    have h24 : (24 : ℤ) ∣ (-3 * (c - 1) * (d - 1)) -
        12 * ((c.natAbs / 2 * (d.natAbs / 2 + 1) : ℕ) : ℤ) := by
      have hc2 : c - 1 = 2 * (c.natAbs / 2 : ℕ) := by omega
      have hd2 : d - 1 = -2 * ((d.natAbs / 2 + 1 : ℕ) : ℤ) := by omega
      refine ⟨0, ?_⟩
      rw [hc2, hd2]; push_cast; ring
    rw [hdiff, cexp_twelfth_add, cexp_twelfth_eq_of_dvd _ _ h24,
      cexp_twelfth_twelve_mul_nat, hqr]
    push_cast; ring

/-- When `c > 0` and `d` is odd, `etaMult` equals `etaMultOddD`. -/
theorem etaMult_of_odd_d {a b c d : ℤ} (hc_pos : 0 < c) (hd : Odd d) :
    etaMult a b c d = etaMultOddD a b c d := by
  rcases Int.even_or_odd c with hc | hc
  · exact etaMult_of_even_c hc
  · rw [etaMult_of_odd_c hc]; exact etaMultOddC_eq_etaMultOddD a b hc_pos hc hd

/-- Conjugation symmetry of `etaMult`: negating `a` and `d` (which corresponds to conjugation
by `diag(-1, 1)` on `SL(2, ℤ)`) sends `etaMult` to `-I * star (etaMult a b c d)`. -/
theorem etaMult_conj_symm {a b c d : ℤ} (hc_pos : 0 < c) :
    etaMult (-a) b c (-d) = -I * star (etaMult a b c d) := by
  rcases Int.even_or_odd c with hc | hc
  · rw [etaMult_of_even_c hc, etaMult_of_even_c hc, etaMultOddD_def, etaMultOddD_def,
      Int.natAbs_neg, star_mul', star_intCast, star_cexp_twelfth]
    set E : ℤ := (a + d) * c + b * d * (1 - c ^ 2) + 3 * d - 3 - 3 * c * d
    have hE : ((-a + -d) * c + b * -d * (1 - c ^ 2) + 3 * -d - 3 - 3 * c * -d : ℤ) =
        -6 + (-E) := by dsimp only [E]; ring
    rw [hE, cexp_twelfth_add, cexp_twelfth_neg_six]; ring
  · have hc_nat : Odd c.natAbs := Int.natAbs_odd.mpr hc
    have hc_mod : c.natAbs % 2 = 1 := Nat.odd_iff.mp hc_nat
    rw [etaMult_of_odd_c hc, etaMult_of_odd_c hc, etaMultOddC_def, etaMultOddC_def,
      jacobiSym.neg _ hc_nat, ZMod.χ₄_eq_neg_one_pow hc_mod,
      star_mul', star_intCast, star_cexp_twelfth]
    set E : ℤ := (a + d) * c - b * d * (c ^ 2 - 1) - 3 * c
    have hE : ((-a + -d) * c - b * -d * (c ^ 2 - 1) - 3 * c : ℤ) =
        (-6 + (-12) * ((c.natAbs / 2 : ℕ) : ℤ)) + (-E) := by
      have hc2 : c = 2 * (c.natAbs / 2 : ℕ) + 1 := by omega
      dsimp only [E]; linear_combination -6 * hc2
    rw [hE, cexp_twelfth_add, cexp_twelfth_add, cexp_twelfth_neg_six,
      show (-12 : ℤ) * ((c.natAbs / 2 : ℕ) : ℤ) = 12 * (-((c.natAbs / 2 : ℕ) : ℤ)) by ring,
      cexp_twelfth_twelve_mul, _root_.zpow_neg, zpow_natCast, ← inv_pow, inv_neg_one]
    push_cast
    have hsq : ((-1 : ℂ) ^ (c.natAbs / 2)) * ((-1 : ℂ) ^ (c.natAbs / 2)) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (-I * (jacobiSym d c.natAbs : ℂ) *
      cexp (π * I / 12 * -(E : ℂ))) * hsq

/-- **Left-translation law for `etaMult`.** Left-multiplying `!![a, b; c, d]` by `T^k` multiplies
`etaMult` by `exp (π i k / 12)`. -/
theorem etaMult_left_shift {a b c d : ℤ} (hdet : a * d - b * c = 1) (k : ℤ) :
    etaMult (a + k * c) (b + k * d) c d = cexp (π * I * k / 12) * etaMult a b c d := by
  have h8 : (8 : ℤ) ∣ (1 - d ^ 2) * (c ^ 2 - 1) := by
    rcases Int.even_or_odd c with hc | hc
    · have hd : Odd d := by
        by_contra h
        have he := ((Int.not_odd_iff_even.mp h).mul_left a).sub (hc.mul_left b)
        rw [hdet] at he; exact Int.not_even_one he
      have := (eight_dvd_sq_sub_one_of_odd hd).neg_right
      rw [show -(d ^ 2 - 1) = 1 - d ^ 2 by ring] at this
      exact dvd_mul_of_dvd_left this _
    · exact dvd_mul_of_dvd_right (eight_dvd_sq_sub_one_of_odd hc) _
  have h3 : (3 : ℤ) ∣ (1 - d ^ 2) * (c ^ 2 - 1) := by
    by_cases hc3 : (3 : ℤ) ∣ c
    · have hd3 : ¬ (3 : ℤ) ∣ d := fun hd3 ↦ by
        have h1 : (3 : ℤ) ∣ 1 := by
          rw [← hdet]; exact dvd_sub (dvd_mul_of_dvd_right hd3 a) (dvd_mul_of_dvd_right hc3 b)
        omega
      have hd : (3 : ℤ) ∣ 1 - d ^ 2 := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, sq, Int.mul_emod]
        have : d % 3 = 1 ∨ d % 3 = 2 := by omega
        rcases this with h | h <;> rw [h] <;> norm_num
      exact dvd_mul_of_dvd_left hd _
    · have hc : (3 : ℤ) ∣ c ^ 2 - 1 := by
        apply Int.dvd_of_emod_eq_zero
        rw [Int.sub_emod, sq, Int.mul_emod]
        have : c % 3 = 1 ∨ c % 3 = 2 := by omega
        rcases this with h | h <;> rw [h] <;> norm_num
      exact dvd_mul_of_dvd_right hc _
  have h24 : (24 : ℤ) ∣ k * ((1 - d ^ 2) * (c ^ 2 - 1)) :=
    dvd_mul_of_dvd_right (twentyFour_dvd_of_eight_of_three h8 h3) k
  have hcexp_k : cexp (π * I * k / 12) = cexp (π * I / 12 * (k : ℂ)) := by congr 1; ring
  rcases Int.even_or_odd c with hc | hc
  · rw [etaMult_of_even_c hc, etaMult_of_even_c hc, etaMultOddD_def, etaMultOddD_def, hcexp_k]
    set E : ℤ := (a + d) * c + b * d * (1 - c ^ 2) + 3 * d - 3 - 3 * c * d
    set E' : ℤ := (a + k * c + d) * c + (b + k * d) * d * (1 - c ^ 2) + 3 * d - 3 - 3 * c * d
    have hdiff : E' - (k + E) = k * ((1 - d ^ 2) * (c ^ 2 - 1)) := by dsimp only [E, E']; ring
    rw [cexp_twelfth_eq_of_dvd E' (k + E) (hdiff.symm ▸ h24), cexp_twelfth_add]; ring
  · rw [etaMult_of_odd_c hc, etaMult_of_odd_c hc, etaMultOddC_def, etaMultOddC_def, hcexp_k]
    set E : ℤ := (a + d) * c - b * d * (c ^ 2 - 1) - 3 * c
    set E' : ℤ := (a + k * c + d) * c - (b + k * d) * d * (c ^ 2 - 1) - 3 * c
    have hdiff : E' - (k + E) = k * ((1 - d ^ 2) * (c ^ 2 - 1)) := by dsimp only [E, E']; ring
    rw [cexp_twelfth_eq_of_dvd E' (k + E) (hdiff.symm ▸ h24), cexp_twelfth_add]; ring

/-! #### Pure arithmetic lemmas for the `S`-inversion law -/

private lemma three_dvd_S_poly {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    (3 : ℤ) ∣ -a * c + c * d - a * b - b * d * (c ^ 2 + a ^ 2 - 2) := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have h : (a : ZMod 3) * (d : ZMod 3) - (b : ZMod 3) * (c : ZMod 3) = 1 := by
    simpa using congrArg (Int.cast : ℤ → ZMod 3) hdet
  push_cast
  generalize (a : ZMod 3) = ra, (b : ZMod 3) = rb, (c : ZMod 3) = rc, (d : ZMod 3) = rd at h ⊢
  fin_cases ra <;> fin_cases rb <;> fin_cases rc <;> fin_cases rd <;>
    (first | exact absurd h (by decide) | decide)

private lemma isCoprime_eight_of_odd {x : ℤ} (hx : Odd x) : IsCoprime (8 : ℤ) x := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  have h2 : ¬ 2 ∣ x.natAbs := Nat.two_dvd_ne_zero.mpr (Nat.odd_iff.mp (Int.natAbs_odd.mpr hx))
  have hcop : Nat.Coprime (2 ^ 3) x.natAbs := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).pow_left 3
  simpa [Int.gcd] using hcop

/-- Case A of `etaMult_S_mul`: both `a > 0` and `c > 0` are odd. -/
private lemma etaMult_S_mul_odd_odd {a b c d : ℤ} (ha_pos : 0 < a) (hc_pos : 0 < c)
    (hdet : a * d - b * c = 1) (ha : Odd a) (hc : Odd c) :
    etaMult a b c d = cexp (π * I / 4) * etaMult (-c) (-d) a b := by
  have ha_nat : Odd a.natAbs := Int.natAbs_odd.mpr ha
  have hc_nat : Odd c.natAbs := Int.natAbs_odd.mpr hc
  have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha_pos.le
  have hc_eq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc_pos.le
  have ha_mod : a.natAbs % 2 = 1 := Nat.odd_iff.mp ha_nat
  have hc_mod : c.natAbs % 2 = 1 := Nat.odd_iff.mp hc_nat
  rw [etaMult_of_odd_c hc, etaMult_of_odd_c ha, etaMultOddC_def, etaMultOddC_def,
    ← cexp_twelfth_three]
  -- 1. Jacobi symbol ratio
  have hjac_dc : jacobiSym d c.natAbs = jacobiSym a c.natAbs :=
    (jacobiSym_eq_of_mul_mod ⟨b, by rw [hc_eq]; linear_combination hdet⟩).symm
  have hjac_ba : jacobiSym b a.natAbs = ZMod.χ₄ a.natAbs * jacobiSym c a.natAbs := by
    have h1 := jacobiSym_eq_of_mul_mod (x := -c) (y := b) (n := a.natAbs)
      ⟨-d, by rw [ha_eq]; linear_combination hdet⟩
    rw [← h1, jacobiSym.neg _ ha_nat]
  have hqr0 : jacobiSym a c.natAbs =
      (-1 : ℤ) ^ (a.natAbs / 2 * (c.natAbs / 2)) * jacobiSym c a.natAbs := by
    simpa only [ha_eq, hc_eq] using jacobiSym.quadratic_reciprocity ha_nat hc_nat
  have hjac : jacobiSym d c.natAbs =
      (-1 : ℤ) ^ (a.natAbs / 2 * (c.natAbs / 2 + 1)) * jacobiSym b a.natAbs := by
    rw [hjac_dc, hjac_ba, hqr0, ZMod.χ₄_eq_neg_one_pow ha_mod, Nat.mul_add_one, pow_add]
    have hsq : ((-1 : ℤ) ^ (a.natAbs / 2)) * ((-1 : ℤ) ^ (a.natAbs / 2)) = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination ((-1 : ℤ) ^ (a.natAbs / 2 * (c.natAbs / 2)) *
      jacobiSym c a.natAbs) * (-hsq)
  -- 2. Exponent congruence mod 24
  set E_L : ℤ := (a + d) * c - b * d * (c ^ 2 - 1) - 3 * c
  set E_R : ℤ := (-c + b) * a - (-d) * b * (a ^ 2 - 1) - 3 * a
  set K : ℕ := a.natAbs / 2 * (c.natAbs / 2 + 1)
  have hD : E_L - (12 * (K : ℤ) + (3 + E_R)) =
      -a * c + c * d - a * b - b * d * (c ^ 2 + a ^ 2 - 2) := by
    have ha2 : a - 1 = 2 * (a.natAbs / 2 : ℕ) := by omega
    have hc2 : c + 1 = 2 * ((c.natAbs / 2 + 1 : ℕ) : ℤ) := by omega
    have h12K : 12 * (K : ℤ) = 3 * (a - 1) * (c + 1) := by
      dsimp only [K]; rw [ha2, hc2]; push_cast; ring
    rw [h12K]; dsimp only [E_L, E_R]; ring
  have h8 : (8 : ℤ) ∣ -a * c + c * d - a * b - b * d * (c ^ 2 + a ^ 2 - 2) := by
    have ha8 := eight_dvd_sq_sub_one_of_odd ha
    have hc8 := eight_dvd_sq_sub_one_of_odd hc
    have hbd8 : (8 : ℤ) ∣ b * d * (c ^ 2 + a ^ 2 - 2) := by
      rw [show c ^ 2 + a ^ 2 - 2 = (c ^ 2 - 1) + (a ^ 2 - 1) by ring]
      exact dvd_mul_of_dvd_right (dvd_add hc8 ha8) _
    have hprod8 : (8 : ℤ) ∣ (a * c) * (-a * c + c * d - a * b) := by
      have hid : (a * c) * (-a * c + c * d - a * b) =
          -(a ^ 2 - 1) * (c ^ 2 - 1) - (a ^ 2 - 1) - (c ^ 2 - 1) +
            (c ^ 2 - 1) * (a * d) - (a ^ 2 - 1) * (b * c) + (a * d - b * c - 1) := by ring
      rw [hid, hdet, sub_self, add_zero]
      exact dvd_sub (dvd_add (dvd_sub (dvd_sub (dvd_mul_of_dvd_right hc8 _) ha8) hc8)
        (dvd_mul_of_dvd_left hc8 _)) (dvd_mul_of_dvd_left ha8 _)
    exact dvd_sub ((isCoprime_eight_of_odd (ha.mul hc)).dvd_of_dvd_mul_left hprod8) hbd8
  have h24 : (24 : ℤ) ∣ E_L - (12 * (K : ℤ) + (3 + E_R)) := by
    rw [hD]; exact twentyFour_dvd_of_eight_of_three h8 (three_dvd_S_poly hdet)
  rw [cexp_twelfth_eq_of_dvd E_L _ h24, cexp_twelfth_add, cexp_twelfth_add,
    cexp_twelfth_twelve_mul_nat, hjac]
  push_cast
  have hsq : ((-1 : ℂ) ^ K) * ((-1 : ℂ) ^ K) = 1 := by rw [← mul_pow]; norm_num
  linear_combination ((jacobiSym b a.natAbs : ℂ) *
    cexp (π * I / 12 * ((3 : ℤ) : ℂ)) * cexp (π * I / 12 * (E_R : ℂ))) * hsq

/-- Helper: `χ₈ (2 * a₁ * d - 1)` for odd `a₁ : ℕ` and arbitrary `d : ℤ`. -/
private lemma chi8_two_mul_odd_mul_sub_one {a₁ : ℕ} (ha₁ : Odd a₁) (d : ℤ) :
    (ZMod.χ₈ ((2 * (a₁ : ℤ) * d - 1 : ℤ) : ZMod 8) : ℤ) =
      if Even d then (if d % 4 = 0 then 1 else -1)
      else (ZMod.χ₄ a₁ : ℤ) * (if d % 4 = 1 then 1 else -1) := by
  have ha₁_mod : a₁ % 4 = 1 ∨ a₁ % 4 = 3 := by have := Nat.odd_iff.mp ha₁; omega
  have hχ4 : (ZMod.χ₄ a₁ : ℤ) = if a₁ % 4 = 1 then 1 else -1 := by
    rw [ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ha₁)]
    rcases ha₁_mod with h | h
    · simp [h, show Even (a₁ / 2) from ⟨a₁ / 4, by omega⟩]
    · simp [h, show Odd (a₁ / 2) from ⟨a₁ / 4, by omega⟩]
  rw [ZMod.χ₈_int_eq_if_mod_eight, hχ4]
  have h2 : (2 * (a₁ : ℤ) * d - 1) % 2 ≠ 0 := by
    rw [Int.sub_emod, show 2 * (a₁ : ℤ) * d = 2 * ((a₁ : ℤ) * d) by ring, Int.mul_emod_right]
    norm_num
  have h8 : (2 * (a₁ : ℤ) * d - 1) % 8 = (2 * ((a₁ % 4 : ℕ) : ℤ) * (d % 4) - 1) % 8 := by
    set qa : ℤ := ((a₁ / 4 : ℕ) : ℤ)
    set ra : ℤ := ((a₁ % 4 : ℕ) : ℤ)
    set qd : ℤ := d / 4
    set rd : ℤ := d % 4
    have ha' : (a₁ : ℤ) = 4 * qa + ra := by
      dsimp only [qa, ra]; exact_mod_cast (Nat.div_add_mod a₁ 4).symm
    have hd' : d = 4 * qd + rd := (Int.mul_ediv_add_emod d 4).symm
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    apply Int.emod_eq_zero_of_dvd
    refine ⟨qa * d + ra * qd, ?_⟩
    linear_combination 2 * d * ha' + 2 * ra * hd'
  rw [ite_eq_right h2, h8]
  have hd_mod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
  rcases ha₁_mod with ha | ha <;> rcases hd_mod with hd | hd | hd | hd
  · simp [ha, hd, Int.even_iff.mpr (by omega : d % 2 = 0)]
  · simp [ha, hd, Int.not_even_iff_odd.mpr (Int.odd_iff.mpr (by omega : d % 2 = 1))]
  · simp [ha, hd, Int.even_iff.mpr (by omega : d % 2 = 0)]
  · simp [ha, hd, Int.not_even_iff_odd.mpr (Int.odd_iff.mpr (by omega : d % 2 = 1))]
  · simp [ha, hd, Int.even_iff.mpr (by omega : d % 2 = 0)]
  · simp [ha, hd, Int.not_even_iff_odd.mpr (Int.odd_iff.mpr (by omega : d % 2 = 1))]
  · simp [ha, hd, Int.even_iff.mpr (by omega : d % 2 = 0)]
  · simp [ha, hd, Int.not_even_iff_odd.mpr (Int.odd_iff.mpr (by omega : d % 2 = 1))]

/-- Helper for Case B: Jacobi symbol product `J(d | c) * J(a | |b|)` when `a > 0` is even,
`c > 0` is odd, and `a * d - b * c = 1`. -/
private lemma jacobiSym_S_mul_even_odd {a b c d : ℤ} (ha_pos : 0 < a) (hc_pos : 0 < c)
    (hdet : a * d - b * c = 1) (ha : Even a) (hc : Odd c) :
    jacobiSym d c.natAbs * jacobiSym a b.natAbs =
      if (4 : ℤ) ∣ a ∨ d % 4 = 0 ∨ d % 4 = 1 then 1 else -1 := by
  have hb : Odd b := (odd_of_det_even_left hdet ha).1
  have hc_nat : Odd c.natAbs := Int.natAbs_odd.mpr hc
  have hb_nat : Odd b.natAbs := Int.natAbs_odd.mpr hb
  have ha_eq : (a.natAbs : ℤ) = a := Int.natAbs_of_nonneg ha_pos.le
  have hc_eq : (c.natAbs : ℤ) = c := Int.natAbs_of_nonneg hc_pos.le
  have hjac_dc : jacobiSym d c.natAbs = jacobiSym a c.natAbs :=
    (jacobiSym_eq_of_mul_mod ⟨b, by rw [hc_eq]; linear_combination hdet⟩).symm
  rw [hjac_dc, ← jacobiSym.mul_right' a hc_nat.pos.ne' hb_nat.pos.ne']
  obtain ⟨e, a₁, ha₁_ndvd, ha_fac⟩ := Nat.exists_eq_pow_mul_and_not_dvd
    (Int.natAbs_ne_zero.mpr ha_pos.ne') 2 (by decide)
  have ha₁_odd : Odd a₁ := Nat.odd_iff.mpr (Nat.two_dvd_ne_zero.mp ha₁_ndvd)
  set m : ℕ := c.natAbs * b.natAbs
  have hm_odd : Odd m := hc_nat.mul hb_nat
  have hja : jacobiSym a m = (ZMod.χ₈ (m : ZMod 8) : ℤ) ^ e *
      ((-1 : ℤ) ^ (a₁ / 2 * (m / 2)) * jacobiSym (m : ℤ) a₁) := by
    rw [← ha_eq, ha_fac, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, jacobiSym.mul_left,
      jacobiSym.pow_left, jacobiSym.at_two hm_odd, jacobiSym.quadratic_reciprocity ha₁_odd hm_odd]
  rw [hja]
  have hm_val : (m : ℤ) = a * d - 1 ∨ (m : ℤ) = 1 - a * d := by
    have hmul_abs : (m : ℤ) = (c * b).natAbs := by
      dsimp only [m]; rw [Int.natAbs_mul]
    rcases Int.natAbs_eq (c * b) with h | h
    · left; linear_combination -hdet - h + hmul_abs
    · right; linear_combination hdet + h + hmul_abs
  have hodd_part :
      (-1 : ℤ) ^ (a₁ / 2 * (m / 2)) * jacobiSym (m : ℤ) a₁ =
        if (4 : ℤ) ∣ a ∨ Even d then 1 else (ZMod.χ₄ a₁ : ℤ) := by
    have ha_a1 : (a₁ : ℤ) ∣ a := by
      rw [← ha_eq, ha_fac]; exact_mod_cast dvd_mul_left a₁ (2 ^ e)
    obtain ⟨t, ht⟩ := ha_a1
    rcases hm_val with hm_eq | hm_eq
    · have hmod : (m : ℤ) % (a₁ : ℤ) = (-1 : ℤ) % (a₁ : ℤ) := by
        rw [hm_eq]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
          (Int.emod_eq_zero_of_dvd ⟨t * d, by rw [ht]; ring⟩)
      rw [jacobiSym.mod_left' hmod, jacobiSym.at_neg_one ha₁_odd,
        ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ha₁_odd), ← pow_add, ← Nat.mul_add_one]
      by_cases h4a : (4 : ℤ) ∣ a
      · obtain ⟨u, hu⟩ := h4a
        have h4m : (4 : ℤ) ∣ (m : ℤ) + 1 := ⟨u * d, by rw [hm_eq, hu]; ring⟩
        have hm4 : m % 4 = 3 := by omega
        simp [show (4 : ℤ) ∣ a from ⟨u, hu⟩,
          (show Even (m / 2 + 1) from ⟨m / 4 + 1, by omega⟩).mul_left (a₁ / 2) |>.neg_one_pow]
      · obtain ⟨u, hu⟩ := ha
        rcases Int.even_or_odd d with ⟨v, hv⟩ | hd
        · have h4m : (4 : ℤ) ∣ (m : ℤ) + 1 := ⟨u * v, by rw [hm_eq, hu, hv]; ring⟩
          have hm4 : m % 4 = 3 := by omega
          simp [h4a, show Even d from ⟨v, hv⟩,
            (show Even (m / 2 + 1) from ⟨m / 4 + 1, by omega⟩).mul_left (a₁ / 2) |>.neg_one_pow]
        · obtain ⟨u', hu'⟩ : Odd u := by
            rcases Int.even_or_odd u with ⟨r, rfl⟩ | h
            · exact absurd ⟨r, by omega⟩ h4a
            · exact h
          obtain ⟨v, hv⟩ := hd
          have h4m : (4 : ℤ) ∣ (m : ℤ) - 1 :=
            ⟨2 * u' * v + u' + v, by rw [hm_eq, hu, hu', hv]; ring⟩
          have hm4 : m % 4 = 1 := by omega
          have hne : ¬ Even d := Int.not_even_iff_odd.mpr ⟨v, hv⟩
          simp only [h4a, hne, or_self, ↓reduceIte]
          rw [Nat.mul_add_one, pow_add,
            ((show Even (m / 2) from ⟨m / 4, by omega⟩).mul_left (a₁ / 2)).neg_one_pow, one_mul]
    · have hmod : (m : ℤ) % (a₁ : ℤ) = (1 : ℤ) % (a₁ : ℤ) := by
        rw [hm_eq]; exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
          (Int.emod_eq_zero_of_dvd ⟨-(t * d), by rw [ht]; ring⟩)
      rw [jacobiSym.mod_left' hmod, jacobiSym.one_left, mul_one]
      by_cases h4a : (4 : ℤ) ∣ a
      · obtain ⟨u, hu⟩ := h4a
        have h4m : (4 : ℤ) ∣ (m : ℤ) - 1 := ⟨-(u * d), by rw [hm_eq, hu]; ring⟩
        have hm4 : m % 4 = 1 := by omega
        simp [show (4 : ℤ) ∣ a from ⟨u, hu⟩,
          (show Even (m / 2) from ⟨m / 4, by omega⟩).mul_left (a₁ / 2) |>.neg_one_pow]
      · obtain ⟨u, hu⟩ := ha
        rcases Int.even_or_odd d with ⟨v, hv⟩ | hd
        · have h4m : (4 : ℤ) ∣ (m : ℤ) - 1 := ⟨-(u * v), by rw [hm_eq, hu, hv]; ring⟩
          have hm4 : m % 4 = 1 := by omega
          simp [h4a, show Even d from ⟨v, hv⟩,
            (show Even (m / 2) from ⟨m / 4, by omega⟩).mul_left (a₁ / 2) |>.neg_one_pow]
        · obtain ⟨u', hu'⟩ : Odd u := by
            rcases Int.even_or_odd u with ⟨r, rfl⟩ | h
            · exact absurd ⟨r, by omega⟩ h4a
            · exact h
          obtain ⟨v, hv⟩ := hd
          have h4m : (4 : ℤ) ∣ (m : ℤ) + 1 :=
            ⟨-(2 * u' * v + u' + v), by rw [hm_eq, hu, hu', hv]; ring⟩
          have hm4 : m % 4 = 3 := by omega
          have hne : ¬ Even d := Int.not_even_iff_odd.mpr ⟨v, hv⟩
          simp only [h4a, hne, or_self, ↓reduceIte,
            ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ha₁_odd)]
          rw [mul_comm (a₁ / 2), pow_mul,
            (show Odd (m / 2) from ⟨m / 4, by omega⟩).neg_one_pow]
  have hχ8_neg : ∀ x : ZMod 8, ZMod.χ₈ (-x) = ZMod.χ₈ x := by
    intro x; fin_cases x <;> decide
  have hχ8_eq : (ZMod.χ₈ (m : ZMod 8) : ℤ) = (ZMod.χ₈ ((a * d - 1 : ℤ) : ZMod 8) : ℤ) := by
    rcases hm_val with hm_eq | hm_eq
    · rw [← Int.cast_natCast, hm_eq]
    · have hneg : ((m : ℤ) : ZMod 8) = -((a * d - 1 : ℤ) : ZMod 8) := by
        rw [hm_eq]; push_cast; ring
      rw [← Int.cast_natCast, hneg, hχ8_neg]
  have he_pos : 1 ≤ e := by
    by_contra he0
    have hez : e = 0 := by omega
    rw [hez, pow_zero, one_mul] at ha_fac
    have ha_even_nat : Even a.natAbs := Int.natAbs_even.mpr ha
    rw [ha_fac] at ha_even_nat
    exact (Nat.not_odd_iff_even.mpr ha_even_nat) ha₁_odd
  rw [hodd_part]
  by_cases h4a : (4 : ℤ) ∣ a
  · simp only [h4a, true_or, ↓reduceIte, mul_one]
    have he2 : 2 ≤ e := by
      have h4nat : 4 ∣ a.natAbs := by exact_mod_cast Int.natAbs_dvd_natAbs.mpr h4a
      rw [ha_fac] at h4nat
      by_contra hlt
      have he1 : e = 1 := by omega
      rw [he1, pow_one] at h4nat
      exact ha₁_ndvd (by obtain ⟨k, hk⟩ := h4nat; exact ⟨k, by omega⟩)
    rcases lt_or_eq_of_le he2 with he3 | rfl
    · have h8a : (8 : ℤ) ∣ a := by
        rw [← ha_eq, ha_fac]
        obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le he3
        exact_mod_cast dvd_mul_of_dvd_left ⟨2 ^ r, by rw [pow_add]; ring⟩ a₁
      rw [hχ8_eq, ZMod.χ₈_int_eq_if_mod_eight]
      obtain ⟨t, ht⟩ := h8a
      have h8m : (8 : ℤ) ∣ (a * d - 1) + 1 := ⟨t * d, by rw [ht]; ring⟩
      have h2 : (a * d - 1) % 2 ≠ 0 := by omega
      have h8 : (a * d - 1) % 8 = 7 := by omega
      simp [h2, h8]
    · rw [ZMod.χ₈_nat_eq_if_mod_eight]
      have h2 : m % 2 ≠ 0 := Nat.odd_iff.mp hm_odd ▸ by decide
      have h8 : m % 8 = 1 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 7 := by
        have := Nat.odd_iff.mp hm_odd; omega
      rcases h8 with h | h | h | h <;> simp [h2, h]
  · have he1 : e = 1 := by
      by_contra hne
      have he2 : 2 ≤ e := by omega
      apply h4a; rw [← ha_eq, ha_fac]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le he2
      exact_mod_cast dvd_mul_of_dvd_left ⟨2 ^ r, by rw [pow_add]; ring⟩ a₁
    have ha2 : a = 2 * (a₁ : ℤ) := by rw [← ha_eq, ha_fac, he1]; push_cast; ring
    rw [he1, pow_one, hχ8_eq]
    have hχ8_val : (ZMod.χ₈ ((a * d - 1 : ℤ) : ZMod 8) : ℤ) =
        if Even d then (if d % 4 = 0 then 1 else -1)
        else (ZMod.χ₄ a₁ : ℤ) * (if d % 4 = 1 then 1 else -1) := by
      rw [ha2, chi8_two_mul_odd_mul_sub_one ha₁_odd d]
    rw [hχ8_val]
    have hχ4_sq : (ZMod.χ₄ a₁ : ℤ) * (ZMod.χ₄ a₁ : ℤ) = 1 := by
      rw [ZMod.χ₄_eq_neg_one_pow (Nat.odd_iff.mp ha₁_odd), ← mul_pow]; norm_num
    rcases Int.even_or_odd d with hd | hd
    · have hmod : d % 4 = 0 ∨ d % 4 = 2 := by obtain ⟨t, rfl⟩ := hd; omega
      rcases hmod with h | h <;> simp [h4a, hd, h]
    · have hne : ¬ Even d := Int.not_even_iff_odd.mpr hd
      have hmod : d % 4 = 1 ∨ d % 4 = 3 := by obtain ⟨t, rfl⟩ := hd; omega
      rcases hmod with h | h
      · simp only [h4a, hne, h, false_or, or_true, ↓reduceIte, mul_one]; exact hχ4_sq
      · simp only [h4a, hne, h, show (3 : ℤ) ≠ 0 by norm_num,
          show (3 : ℤ) ≠ 1 by norm_num, or_self, ↓reduceIte, mul_neg, mul_one]
        rw [neg_mul, hχ4_sq]

/-- Case B of `etaMult_S_mul`: `a > 0` is even and `c > 0` is odd. -/
private lemma etaMult_S_mul_even_odd {a b c d : ℤ} (ha_pos : 0 < a) (hc_pos : 0 < c)
    (hdet : a * d - b * c = 1) (ha : Even a) (hc : Odd c) :
    etaMult a b c d = cexp (π * I / 4) * etaMult (-c) (-d) a b := by
  rw [etaMult_of_odd_c hc, etaMult_of_even_c ha, etaMultOddC_def, etaMultOddD_def,
    ← cexp_twelfth_three]
  set E_L : ℤ := (a + d) * c - b * d * (c ^ 2 - 1) - 3 * c
  set E_R : ℤ := (-c + b) * a + (-d) * b * (1 - a ^ 2) + 3 * b - 3 - 3 * a * b
  set eps : ℤ := if (4 : ℤ) ∣ a ∨ d % 4 = 0 ∨ d % 4 = 1 then 1 else -1
  have hjac : jacobiSym d c.natAbs = eps * jacobiSym a b.natAbs := by
    have hprod : jacobiSym d c.natAbs * jacobiSym a b.natAbs = eps :=
      jacobiSym_S_mul_even_odd ha_pos hc_pos hdet ha hc
    have heps : eps = 1 ∨ eps = -1 := by dsimp only [eps]; split_ifs <;> simp
    rcases heps with he | he <;>
      rcases jacobiSym.trichotomy d c.natAbs with h | h | h <;>
      rcases jacobiSym.trichotomy a b.natAbs with h' | h' | h' <;>
      (rw [he, h, h'] at hprod ⊢; first | decide | (exfalso; revert hprod; decide))
  set shift : ℤ := if (4 : ℤ) ∣ a ∨ d % 4 = 0 ∨ d % 4 = 1 then 0 else 12
  have h3 : (3 : ℤ) ∣ E_L - (shift + (3 + E_R)) := by
    have hrel : E_L - (3 + E_R) =
        (-a * c + c * d - a * b - b * d * (c ^ 2 + a ^ 2 - 2)) +
          3 * (a * c + a * b - c - b) := by dsimp only [E_L, E_R]; ring
    have h3s : (3 : ℤ) ∣ shift := by dsimp only [shift]; split_ifs <;> norm_num
    rw [show E_L - (shift + (3 + E_R)) = (E_L - (3 + E_R)) - shift by ring, hrel]
    exact dvd_sub (dvd_add (three_dvd_S_poly hdet) (dvd_mul_right 3 _)) h3s
  have h8 : (8 : ℤ) ∣ E_L - (shift + (3 + E_R)) := by
    have hc8 := eight_dvd_sq_sub_one_of_odd hc
    refine (isCoprime_eight_of_odd hc).dvd_of_dvd_mul_left ?_
    have hmul : c * (E_L - (3 + E_R)) =
        (3 * a ^ 2 * d + a * d * (d - 3) - a ^ 3 * d ^ 2) +
        (c ^ 2 - 1) * (2 * a + d - 3 - b * d * c) -
        (a * d - b * c - 1) * (2 * a + d - 3 - d * a ^ 2) := by
      dsimp only [E_L, E_R]; ring
    have hdd_even : (2 : ℤ) ∣ d * (d - 3) := by
      rcases Int.even_or_odd d with ⟨r, rfl⟩ | ⟨r, rfl⟩
      · exact ⟨r * (r + r - 3), by ring⟩
      · exact ⟨(2 * r + 1) * (r - 1), by ring⟩
    have hcore : (8 : ℤ) ∣ (3 * a ^ 2 * d + a * d * (d - 3) - a ^ 3 * d ^ 2) - c * shift := by
      by_cases h4a : (4 : ℤ) ∣ a
      · have hs : shift = 0 := by dsimp only [shift]; simp [h4a]
        rw [hs, mul_zero, sub_zero]
        obtain ⟨t, rfl⟩ := h4a
        obtain ⟨u, hu⟩ := hdd_even
        refine ⟨6 * t ^ 2 * d + t * u - 8 * t ^ 3 * d ^ 2, ?_⟩
        linear_combination 4 * t * hu
      · obtain ⟨a₁, ha₁_eq⟩ := ha
        have ha₁_odd : Odd a₁ := by
          rcases Int.even_or_odd a₁ with ⟨t, rfl⟩ | h
          · exact absurd ⟨t, by omega⟩ h4a
          · exact h
        have ha_eq2 : a = 2 * a₁ := by omega
        rw [ha_eq2]
        have hdiff1 : (8 : ℤ) ∣ (3 * (2 * a₁) ^ 2 * d + 2 * a₁ * d * (d - 3) -
            (2 * a₁) ^ 3 * d ^ 2) - 2 * d * (d - 1) := by
          obtain ⟨w, hw⟩ := eight_dvd_sq_sub_one_of_odd ha₁_odd
          obtain ⟨u, hu⟩ := ha₁_odd
          obtain ⟨v, hv⟩ := hdd_even
          refine ⟨12 * d * w + u * v - a₁ ^ 3 * d ^ 2 + d, ?_⟩
          linear_combination 12 * d * hw + 2 * (a₁ - 1) * hv + 4 * v * hu
        have hdiff2 : (8 : ℤ) ∣ 2 * d * (d - 1) - c * shift := by
          have hd_mod : d % 4 = 0 ∨ d % 4 = 1 ∨ d % 4 = 2 ∨ d % 4 = 3 := by omega
          have h2d : 2 * d * (d - 1) % 8 = if d % 4 = 0 ∨ d % 4 = 1 then 0 else 4 := by
            set qd : ℤ := d / 4
            set rd : ℤ := d % 4
            have hd4 : d = 4 * qd + rd := (Int.mul_ediv_add_emod d 4).symm
            have h8' : (8 : ℤ) ∣ 2 * d * (d - 1) - 2 * rd * (rd - 1) :=
              ⟨4 * qd ^ 2 + 2 * qd * rd - qd, by rw [hd4]; ring⟩
            rw [Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd h8')]
            rcases hd_mod with h | h | h | h <;> simp [rd, h]
          obtain ⟨k, rfl⟩ := hc
          rcases hd_mod with h | h | h | h
          · have hs : shift = 0 := by dsimp only [shift]; simp [h4a, h]
            rw [hs, mul_zero, sub_zero]; exact Int.dvd_of_emod_eq_zero (by simp [h2d, h])
          · have hs : shift = 0 := by dsimp only [shift]; simp [h4a, h]
            rw [hs, mul_zero, sub_zero]; exact Int.dvd_of_emod_eq_zero (by simp [h2d, h])
          · have hs : shift = 12 := by dsimp only [shift]; simp [h4a, h]
            rw [hs]; apply Int.dvd_of_emod_eq_zero; rw [Int.sub_emod, h2d]
            simp only [h, show (2 : ℤ) ≠ 0 by norm_num, show (2 : ℤ) ≠ 1 by norm_num,
              or_self, ↓reduceIte]
            omega
          · have hs : shift = 12 := by dsimp only [shift]; simp [h4a, h]
            rw [hs]; apply Int.dvd_of_emod_eq_zero; rw [Int.sub_emod, h2d]
            simp only [h, show (3 : ℤ) ≠ 0 by norm_num, show (3 : ℤ) ≠ 1 by norm_num,
              or_self, ↓reduceIte]
            omega
        simpa [sub_add_sub_cancel] using dvd_add hdiff1 hdiff2
    have hcomb : c * (E_L - (shift + (3 + E_R))) =
        ((3 * a ^ 2 * d + a * d * (d - 3) - a ^ 3 * d ^ 2) - c * shift) +
        (c ^ 2 - 1) * (2 * a + d - 3 - b * d * c) := by
      have : c * (E_L - (shift + (3 + E_R))) = c * (E_L - (3 + E_R)) - c * shift := by ring
      rw [this, hmul, hdet, sub_self, zero_mul, sub_zero]; ring
    rw [hcomb]; exact dvd_add hcore (dvd_mul_of_dvd_left hc8 _)
  have h24 := twentyFour_dvd_of_eight_of_three h8 h3
  rw [cexp_twelfth_eq_of_dvd E_L _ h24, cexp_twelfth_add, cexp_twelfth_add, hjac]
  have hshift_eps : (eps : ℂ) * cexp (π * I / 12 * (shift : ℂ)) = 1 := by
    dsimp only [eps, shift]
    split_ifs
    · simp
    · rw [show (12 : ℤ) = 12 * 1 by norm_num, cexp_twelfth_twelve_mul]; norm_num
  push_cast
  linear_combination ((jacobiSym a b.natAbs : ℂ) *
    cexp (π * I / 12 * ((3 : ℤ) : ℂ)) * cexp (π * I / 12 * (E_R : ℂ))) * hshift_eps

/-- **`S`-inversion law for `etaMult`.** For all `a, b, c, d : ℤ` with `0 < a`, `0 < c`, and
`a * d - b * c = 1`, we have `etaMult a b c d = cexp (π * I / 4) * etaMult (-c) (-d) a b`. -/
theorem etaMult_S_mul {a b c d : ℤ} (ha_pos : 0 < a) (hc_pos : 0 < c)
    (hdet : a * d - b * c = 1) :
    etaMult a b c d = cexp (π * I / 4) * etaMult (-c) (-d) a b := by
  rcases Int.even_or_odd a with ha | ha <;> rcases Int.even_or_odd c with hc | hc
  · exact absurd (odd_of_det_even_left hdet ha).2 (Int.not_odd_iff_even.mpr hc)
  · exact etaMult_S_mul_even_odd ha_pos hc_pos hdet ha hc
  · -- Case C (`Odd a`, `Even c`): deduced from Case B on `(c, -d, a, -b)` via conjugation symmetry.
    have hB := etaMult_S_mul_even_odd (a := c) (b := -d) (c := a) (d := -b)
      hc_pos ha_pos (by linear_combination hdet) hc ha
    have hconj1 : etaMult (-c) (-d) a b = -I * star (etaMult c (-d) a (-b)) := by
      simpa using etaMult_conj_symm (a := c) (b := -d) (c := a) (d := -b) ha_pos
    have hconj2 : etaMult (-a) b c (-d) = -I * star (etaMult a b c d) :=
      etaMult_conj_symm hc_pos
    have hstar : star (cexp (π * I / 4)) = cexp (-(π * I / 4)) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat]
      ring
    have hexp : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [hconj1, hB, neg_neg, hconj2, star_mul', star_mul', hstar, star_neg, star_star,
      Complex.star_def, Complex.conj_I]
    calc
      etaMult a b c d
          = (cexp (π * I / 4) * cexp (-(π * I / 4))) * etaMult a b c d := by rw [hexp, one_mul]
      _ = cexp (π * I / 4) *
            (-I * (cexp (-(π * I / 4)) * (- -I * etaMult a b c d))) := by
          linear_combination (cexp (π * I / 4) * cexp (-(π * I / 4)) * etaMult a b c d) *
            Complex.I_sq
  · exact etaMult_S_mul_odd_odd ha_pos hc_pos hdet ha hc

/-! ### 4. Modulus and 24-th Root of Unity Properties -/

private lemma etaMult_jacobi_pm_one {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    (jacobiSym c d.natAbs = 1 ∨ jacobiSym c d.natAbs = -1) ∧
    (jacobiSym d c.natAbs = 1 ∨ jacobiSym d c.natAbs = -1) := by
  have hcop_cd : Int.gcd c d.natAbs = 1 := by
    have h1 : Int.gcd c d = 1 := Int.isCoprime_iff_gcd_eq_one.mp ⟨-b, a, by linear_combination hdet⟩
    rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Int.gcd_eq_natAbs_gcd_natAbs]
  have hcop_dc : Int.gcd d c.natAbs = 1 := by
    have h1 : Int.gcd d c = 1 := Int.isCoprime_iff_gcd_eq_one.mp ⟨a, -b, by linear_combination hdet⟩
    rwa [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast, ← Int.gcd_eq_natAbs_gcd_natAbs]
  exact ⟨(jacobiSym.trichotomy c d.natAbs).resolve_left (jacobiSym_ne_zero_of_coprime hcop_cd),
    (jacobiSym.trichotomy d c.natAbs).resolve_left (jacobiSym_ne_zero_of_coprime hcop_dc)⟩

/-- For `a * d - b * c = 1`, the multiplier `etaMult a b c d` lies on the unit circle. -/
@[simp, grind =]
theorem norm_etaMult {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    ‖etaMult a b c d‖ = 1 := by
  obtain ⟨hjD, hjC⟩ := etaMult_jacobi_pm_one hdet
  rcases Int.even_or_odd c with hc | hc
  · rw [etaMult_of_even_c hc, etaMultOddD_def, norm_mul, norm_cexp_twelfth, mul_one]
    rcases hjD with h | h <;> simp [h]
  · rw [etaMult_of_odd_c hc, etaMultOddC_def, norm_mul, norm_cexp_twelfth, mul_one]
    rcases hjC with h | h <;> simp [h]

/-- For `a * d - b * c = 1`, `etaMult a b c d` is nonzero. -/
@[simp]
theorem etaMult_ne_zero {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    etaMult a b c d ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_etaMult hdet]; exact one_pos)

/-- For `a * d - b * c = 1`, `etaMult a b c d` is a 24-th root of unity. -/
@[simp, grind =]
theorem etaMult_pow_twentyFour {a b c d : ℤ} (hdet : a * d - b * c = 1) :
    etaMult a b c d ^ 24 = 1 := by
  obtain ⟨hjD, hjC⟩ := etaMult_jacobi_pm_one hdet
  rcases Int.even_or_odd c with hc | hc
  · rw [etaMult_of_even_c hc, etaMultOddD_def, mul_pow, cexp_twelfth_pow_twentyFour, mul_one]
    rcases hjD with h | h <;> (rw [h]; norm_num)
  · rw [etaMult_of_odd_c hc, etaMultOddC_def, mul_pow, cexp_twelfth_pow_twentyFour, mul_one]
    rcases hjC with h | h <;> (rw [h]; norm_num)

/-! ### 5. Base Transformations (`T^n` and `S`) and Principal Square-Root Cocycle -/

/-- Exact integer translation law for `ModularForm.eta`:
`η (τ + n) = exp (π i n / 12) * η τ` for every `n : ℤ` and `τ : ℂ`. -/
theorem eta_add_int (n : ℤ) (τ : ℂ) :
    η (τ + n) = cexp (π * I * n / 12) * η τ := by
  rw [TauCeti.ModularForm.eta_eq_exp_mul_tprod, TauCeti.ModularForm.eta_eq_exp_mul_tprod]
  have hq : cexp (2 * π * I * (τ + n)) = cexp (2 * π * I * τ) := by
    rw [show 2 * π * I * (τ + n) = 2 * π * I * τ + (n : ℂ) * (2 * π * I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have he : cexp (2 * π * I * (τ + n) / 24) =
      cexp (π * I * n / 12) * cexp (2 * π * I * τ / 24) := by
    rw [← Complex.exp_add]; congr 1; ring
  rw [hq, he, mul_assoc]

/-- Half-shift identity for `ModularForm.eta`:
`η (τ + 1 / 2) = exp (π i / 24) * η (2 * τ) ^ 3 / (η τ * η (4 * τ))` for `0 < τ.im`. -/
theorem eta_add_half {τ : ℂ} (hτ : 0 < τ.im) :
    η (τ + 1 / 2) = cexp (π * I / 24) * η (2 * τ) ^ 3 / (η τ * η (4 * τ)) := by
  have h2τ : 0 < (2 * τ).im := by simpa [Complex.mul_im] using hτ
  have h4τ : 0 < (4 * τ).im := by
    have h4 : (0 : ℝ) < 4 := by norm_num
    simpa [Complex.mul_im] using mul_pos h4 hτ
  set q : ℂ := cexp (2 * π * I * τ)
  have hq : ‖q‖ < 1 := UpperHalfPlane.norm_exp_two_pi_I_lt_one ⟨τ, hτ⟩
  have hq2 : ‖q ^ 2‖ < 1 := TauCeti.norm_pow_lt_one hq two_ne_zero
  have hq_2τ : cexp (2 * π * I * (2 * τ)) = q ^ 2 := by
    dsimp only [q]
    rw [← exp_natCast_mul]
    congr 1
    push_cast
    ring
  have h_half : η (τ + 1 / 2) =
      cexp (π * I / 24) * cexp (-(π * I * τ / 12)) * η (2 * τ) *
        ∏' n : ℕ, (1 + q ^ (2 * n + 1)) := by
    rw [show τ + 1 / 2 = (2 * τ + 1) / 2 by ring, TauCeti.ModularForm.eta_add_one_div_two h2τ,
      show -(π * I * (2 * τ) / 24) = -(π * I * τ / 12) by ring,
      show π * I * (2 * τ) = 2 * π * I * τ by ring]
  have h_two : η (2 * τ) = cexp (π * I * τ / 12) * η τ * ∏' n : ℕ, (1 + q ^ (n + 1)) :=
    TauCeti.ModularForm.eta_two_mul hτ
  have h_four : η (4 * τ) =
      cexp (π * I * τ / 6) * η (2 * τ) * ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1)) := by
    rw [show (4 : ℂ) * τ = 2 * (2 * τ) by ring, TauCeti.ModularForm.eta_two_mul h2τ, hq_2τ,
      show π * I * (2 * τ) / 12 = π * I * τ / 6 by ring]
  set A₁ : ℂ := ∏' n : ℕ, (1 + q ^ (n + 1))
  set A₂ : ℂ := ∏' n : ℕ, (1 + (q ^ 2) ^ (n + 1))
  set B_sub : ℂ := ∏' n : ℕ, (1 - q ^ (2 * n + 1))
  set B_add : ℂ := ∏' n : ℕ, (1 + q ^ (2 * n + 1))
  set B_sub₂ : ℂ := ∏' n : ℕ, (1 - (q ^ 2) ^ (2 * n + 1))
  have heul1 : A₁ * B_sub = 1 := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq
  have heul2 : A₂ * B_sub₂ = 1 := TauCeti.tprod_one_add_pow_mul_tprod_one_sub_pow_odd hq2
  have hodd : B_sub * B_add = B_sub₂ := TauCeti.tprod_one_sub_pow_odd_mul_tprod_one_add_pow_odd hq
  have hprod : B_add * A₂ = A₁ := by
    linear_combination -B_add * A₂ * heul1 + A₁ * A₂ * hodd + A₁ * heul2
  have hexp : cexp (-(π * I * τ / 12)) * cexp (π * I * τ / 6) = cexp (π * I * τ / 12) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hden_ne : η τ * η (4 * τ) ≠ 0 :=
    mul_ne_zero (ModularForm.eta_ne_zero hτ) (ModularForm.eta_ne_zero h4τ)
  rw [eq_div_iff hden_ne, h_half, h_four]
  calc
    cexp (π * I / 24) * cexp (-(π * I * τ / 12)) * η (2 * τ) * B_add *
        (η τ * (cexp (π * I * τ / 6) * η (2 * τ) * A₂))
        = cexp (π * I / 24) * η (2 * τ) ^ 2 *
            ((cexp (-(π * I * τ / 12)) * cexp (π * I * τ / 6)) * η τ * (B_add * A₂)) := by ring
    _ = cexp (π * I / 24) * η (2 * τ) ^ 2 * (cexp (π * I * τ / 12) * η τ * A₁) := by
        rw [hexp, hprod]
    _ = cexp (π * I / 24) * η (2 * τ) ^ 2 * η (2 * τ) := by rw [← h_two]
    _ = cexp (π * I / 24) * η (2 * τ) ^ 3 := by ring

/-- Negative half-shift identity for `ModularForm.eta`:
`η (τ - 1 / 2) = exp (-π i / 24) * η (2 * τ) ^ 3 / (η τ * η (4 * τ))` for `0 < τ.im`. -/
theorem eta_sub_half {τ : ℂ} (hτ : 0 < τ.im) :
    η (τ - 1 / 2) = cexp (-(π * I / 24)) * η (2 * τ) ^ 3 / (η τ * η (4 * τ)) := by
  rw [show τ - 1 / 2 = (τ + 1 / 2) + ((-1 : ℤ) : ℂ) by push_cast; ring,
    eta_add_int (-1) (τ + 1 / 2), eta_add_half hτ, ← mul_div_assoc, ← mul_assoc,
    ← Complex.exp_add]
  congr 3
  push_cast
  ring

private lemma csqrt_I_inv_eq_cexp : (Complex.sqrt I)⁻¹ = cexp (-(π * I / 4)) := by
  have hlog : Complex.log I = π * I / 2 := by rw [Complex.log_I]; ring
  rw [Complex.sqrt, Complex.cpow_def_of_ne_zero Complex.I_ne_zero, hlog, ← Complex.exp_neg]
  congr 1; ring

/-- Exact `S`-transformation law for `ModularForm.eta`:
`η (-1 / τ) = exp (-π i / 4) * Complex.sqrt τ * η τ` for every `τ : ℍ`. -/
theorem eta_neg_one_div (τ : ℍ) :
    η (-1 / (τ : ℂ)) = cexp (-(π * I / 4)) * Complex.sqrt τ * η τ := by
  have h := ModularForm.eta_comp_eq_csqrt_I_inv τ.im_pos
  simp only [Function.comp_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul] at h
  rw [h, csqrt_I_inv_eq_cexp, mul_assoc]

private lemma coe_SL_smul_eq_div (γ : SL(2, ℤ)) (τ : ℍ) :
    ((γ • τ : ℍ) : ℂ) = num γ τ / denom γ τ := by
  have hdet_pos : 0 < ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ).det := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply]
    simp
  rw [show γ • τ = (γ : GL (Fin 2) ℝ) • τ from rfl, UpperHalfPlane.coe_smul_of_det_pos hdet_pos]

/-- Principal square-root cocycle on the upper half-plane: for `γ ∈ SL(2, ℤ)` with `0 < γ 0 0`
and `0 < γ 1 0`, we have
`Complex.sqrt (γ • τ) * Complex.sqrt (denom γ τ) = Complex.sqrt (num γ τ)`. -/
private lemma csqrt_SL_smul_mul_denom {γ : SL(2, ℤ)} (ha : 0 < γ 0 0) (hc : 0 < γ 1 0) (τ : ℍ) :
    Complex.sqrt ((γ • τ : ℍ) : ℂ) * Complex.sqrt (denom γ τ) = Complex.sqrt (num γ τ) := by
  have hnum_im : 0 < (num γ τ).im := by
    have haR : (0 : ℝ) < (γ 0 0 : ℝ) := Int.cast_pos.mpr ha
    simpa [num, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Complex.add_im, Complex.mul_im]
      using mul_pos haR τ.im_pos
  have hden_im : 0 < (denom γ τ).im := by
    have hcR : (0 : ℝ) < (γ 1 0 : ℝ) := Int.cast_pos.mpr hc
    simpa [denom, Matrix.SpecialLinearGroup.mapGL_coe_matrix, Complex.add_im, Complex.mul_im]
      using mul_pos hcR τ.im_pos
  have hden_sqrt_ne : Complex.sqrt (denom γ τ) ≠ 0 := by
    intro h0
    have hsq := Complex.sq_sqrt (denom γ τ)
    rw [h0, zero_pow two_ne_zero] at hsq
    exact UpperHalfPlane.denom_ne_zero γ τ hsq.symm
  rw [coe_SL_smul_eq_div, Complex.sqrt, TauCeti.div_cpow_of_im_pos hnum_im hden_im]
  change (Complex.sqrt (num γ τ) / Complex.sqrt (denom γ τ)) * Complex.sqrt (denom γ τ) = _
  exact div_mul_cancel₀ _ hden_sqrt_ne

/-! ### 6. Main Exact Transformation Theorems for `ModularForm.eta` -/

/-- **Exact Petersson–Knopp transformation law for `ModularForm.eta`** under every
`γ ∈ SL(2, ℤ)` with positive lower-left entry `0 < γ 1 0`:
`η (γ • τ) = etaMult (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) * Complex.sqrt (denom γ τ) * η τ`. -/
theorem eta_SL_smul {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) (τ : ℍ) :
    η ((γ • τ : ℍ) : ℂ) =
      etaMult (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) * Complex.sqrt (denom γ τ) * η τ := by
  induction hn : (γ 1 0).natAbs using Nat.strong_induction_on generalizing γ with
  | _ n ih =>
    -- Step 1: Left-shift by `T^(-q)` with `q = γ 0 0 / γ 1 0` to make `0 ≤ γ' 0 0 < γ 1 0`.
    set q : ℤ := γ 0 0 / γ 1 0
    set γ' : SL(2, ℤ) := ModularGroup.T ^ (-q) * γ
    have hγ'_entries :
        γ' 0 0 = γ 0 0 - q * γ 1 0 ∧ γ' 0 1 = γ 0 1 - q * γ 1 1 ∧
        γ' 1 0 = γ 1 0 ∧ γ' 1 1 = γ 1 1 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [γ', Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow] <;> ring
    have hγ_eq : γ = ModularGroup.T ^ q * γ' := by
      simp [γ', ← mul_assoc]
    have hγ_smul : ((γ • τ : ℍ) : ℂ) = ((γ' • τ : ℍ) : ℂ) + (q : ℂ) := by
      rw [hγ_eq, mul_smul, ModularGroup.coe_T_zpow_smul_eq, add_comm]
    have hden_eq : denom γ τ = denom γ' τ := by
      simp [denom, hγ'_entries.2.2.1, hγ'_entries.2.2.2]
    have hdet' : γ' 0 0 * γ' 1 1 - γ' 0 1 * γ' 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ'.det_coe
    have hmult_shift :
        etaMult (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) =
          cexp (π * I * q / 12) * etaMult (γ' 0 0) (γ' 0 1) (γ' 1 0) (γ' 1 1) := by
      have hshift := etaMult_left_shift hdet' q
      rw [show γ' 0 0 + q * γ' 1 0 = γ 0 0 by rw [hγ'_entries.1, hγ'_entries.2.2.1]; ring,
        show γ' 0 1 + q * γ' 1 1 = γ 0 1 by rw [hγ'_entries.2.1, hγ'_entries.2.2.2]; ring] at hshift
      nth_rw 1 [hγ'_entries.2.2.1, hγ'_entries.2.2.2] at hshift
      exact hshift
    rw [hγ_smul, eta_add_int, hden_eq, hmult_shift,
      show cexp (π * I * q / 12) * etaMult (γ' 0 0) (γ' 0 1) (γ' 1 0) (γ' 1 1) *
          Complex.sqrt (denom γ' τ) * η τ =
          cexp (π * I * q / 12) *
            (etaMult (γ' 0 0) (γ' 0 1) (γ' 1 0) (γ' 1 1) * Complex.sqrt (denom γ' τ) * η τ) by
        ring]
    congr 1
    have ha'_nn : 0 ≤ γ' 0 0 := by
      rw [hγ'_entries.1]
      have := Int.mul_ediv_add_emod (γ 0 0) (γ 1 0)
      have hmod := Int.emod_nonneg (γ 0 0) hc.ne'
      linarith
    have ha'_lt : γ' 0 0 < γ' 1 0 := by
      rw [hγ'_entries.1, hγ'_entries.2.2.1]
      have := Int.mul_ediv_add_emod (γ 0 0) (γ 1 0)
      have hmod := Int.emod_lt_of_pos (γ 0 0) hc
      linarith
    have hc' : 0 < γ' 1 0 := hγ'_entries.2.2.1 ▸ hc
    rcases ha'_nn.eq_or_lt with ha'0 | ha'_pos
    · -- Base case: `γ' 0 0 = 0`, hence `γ' 1 0 = 1`, `γ' 0 1 = -1`, so `γ' • τ = -1 / (τ + d)`.
      have ha'0' : γ' 0 0 = 0 := ha'0.symm
      have hbc : -(γ' 0 1 * γ' 1 0) = 1 := by linear_combination hdet' - γ' 1 1 * ha'0'
      have hc'1 : γ' 1 0 = 1 := by
        have hu : IsUnit (γ' 1 0) := isUnit_of_dvd_one ⟨-γ' 0 1, by linear_combination -hbc⟩
        rcases Int.isUnit_iff.mp hu with h | h <;> omega
      have hb'1 : γ' 0 1 = -1 := by rw [hc'1] at hbc; omega
      have hsmul' : ((γ' • τ : ℍ) : ℂ) = -1 / ((τ : ℂ) + (γ' 1 1 : ℂ)) := by
        rw [coe_SL_smul_eq_div]
        simp [num, denom, ha'0', hb'1, hc'1]
      have hden' : denom γ' τ = (τ : ℂ) + (γ' 1 1 : ℂ) := by simp [denom, hc'1]
      set τd : ℍ := ⟨(τ : ℂ) + (γ' 1 1 : ℂ), by simpa using τ.im_pos⟩
      have hτd_coe : (τd : ℂ) = (τ : ℂ) + (γ' 1 1 : ℂ) := rfl
      rw [hsmul', ← hτd_coe, eta_neg_one_div τd, hτd_coe, eta_add_int, ← hden',
        ha'0', hb'1, hc'1, etaMult_of_odd_c odd_one, etaMultOddC_def]
      simp only [Int.natAbs_one, jacobiSym.one_right, Int.cast_one, one_mul]
      rw [show cexp (-(π * I / 4)) * Complex.sqrt (denom γ' τ) *
          (cexp (π * I * (γ' 1 1 : ℂ) / 12) * η τ) =
          (cexp (-(π * I / 4)) * cexp (π * I * (γ' 1 1 : ℂ) / 12)) *
            Complex.sqrt (denom γ' τ) * η τ by ring,
        ← Complex.exp_add]
      congr 3; push_cast; ring
    · -- Inductive step: `0 < γ' 0 0 < γ' 1 0`; apply IH to `S * γ'`.
      set γ'' : SL(2, ℤ) := ModularGroup.S * γ'
      have hγ''_entries :
          γ'' 0 0 = -γ' 1 0 ∧ γ'' 0 1 = -γ' 1 1 ∧
          γ'' 1 0 = γ' 0 0 ∧ γ'' 1 1 = γ' 0 1 := by
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [γ'', Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_S]
      have hlt_nat : (γ'' 1 0).natAbs < n := by
        rw [← hn, ← hγ'_entries.2.2.1, hγ''_entries.2.2.1]; omega
      have hih := ih (γ'' 1 0).natAbs hlt_nat (hγ''_entries.2.2.1 ▸ ha'_pos) rfl
      have hS_smul : ((γ'' • τ : ℍ) : ℂ) = -1 / ((γ' • τ : ℍ) : ℂ) := by
        rw [show γ'' • τ = ModularGroup.S • (γ' • τ) from mul_smul _ _ _,
          ModularGroup.coe_S_smul]
      rw [hS_smul, eta_neg_one_div (γ' • τ), hγ''_entries.1, hγ''_entries.2.1,
        hγ''_entries.2.2.1, hγ''_entries.2.2.2] at hih
      have hden'' : denom γ'' τ = num γ' τ := by
        simp [denom, num, hγ''_entries.2.2.1, hγ''_entries.2.2.2]
      rw [hden'', ← csqrt_SL_smul_mul_denom ha'_pos hc' τ] at hih
      have hsqrt_ne : Complex.sqrt ((γ' • τ : ℍ) : ℂ) ≠ 0 := by
        intro h0
        have hsq := Complex.sq_sqrt ((γ' • τ : ℍ) : ℂ)
        rw [h0, zero_pow two_ne_zero] at hsq
        exact UpperHalfPlane.ne_zero (γ' • τ) hsq.symm
      have hcancel : cexp (-(π * I / 4)) * η ((γ' • τ : ℍ) : ℂ) =
          etaMult (-γ' 1 0) (-γ' 1 1) (γ' 0 0) (γ' 0 1) * Complex.sqrt (denom γ' τ) * η τ := by
        refine mul_left_cancel₀ hsqrt_ne ?_
        calc
          Complex.sqrt ((γ' • τ : ℍ) : ℂ) * (cexp (-(π * I / 4)) * η ((γ' • τ : ℍ) : ℂ))
              = cexp (-(π * I / 4)) * Complex.sqrt ((γ' • τ : ℍ) : ℂ) *
                  η ((γ' • τ : ℍ) : ℂ) := by ring
          _ = etaMult (-γ' 1 0) (-γ' 1 1) (γ' 0 0) (γ' 0 1) *
                (Complex.sqrt ((γ' • τ : ℍ) : ℂ) * Complex.sqrt (denom γ' τ)) * η τ := hih
          _ = Complex.sqrt ((γ' • τ : ℍ) : ℂ) *
                (etaMult (-γ' 1 0) (-γ' 1 1) (γ' 0 0) (γ' 0 1) *
                  Complex.sqrt (denom γ' τ) * η τ) := by ring
      have hinv : cexp (π * I / 4) * cexp (-(π * I / 4)) = 1 := by
        rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
      rw [etaMult_S_mul ha'_pos hc' hdet']
      calc
        η ((γ' • τ : ℍ) : ℂ)
            = cexp (π * I / 4) * (cexp (-(π * I / 4)) * η ((γ' • τ : ℍ) : ℂ)) := by
              rw [← mul_assoc, hinv, one_mul]
        _ = cexp (π * I / 4) *
              (etaMult (-γ' 1 0) (-γ' 1 1) (γ' 0 0) (γ' 0 1) *
                Complex.sqrt (denom γ' τ) * η τ) := by rw [hcancel]
        _ = cexp (π * I / 4) * etaMult (-γ' 1 0) (-γ' 1 1) (γ' 0 0) (γ' 0 1) *
              Complex.sqrt (denom γ' τ) * η τ := by ring

/-- **Odd-`c` Petersson–Knopp transformation law for `ModularForm.eta`**: for `γ ∈ SL(2, ℤ)`
with `0 < γ 1 0` odd,
`η (γ • τ) = etaMultOddC (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) * Complex.sqrt (denom γ τ) * η τ`. -/
theorem eta_SL_smul_of_odd_c {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) (hodd : Odd (γ 1 0)) (τ : ℍ) :
    η ((γ • τ : ℍ) : ℂ) =
      etaMultOddC (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) * Complex.sqrt (denom γ τ) * η τ := by
  rw [eta_SL_smul hc τ, etaMult_of_odd_c hodd]

/-- **Odd-`d` Petersson–Knopp transformation law for `ModularForm.eta`**: for `γ ∈ SL(2, ℤ)`
with `0 < γ 1 0` and `Odd (γ 1 1)` (of either sign),
`η (γ • τ) = etaMultOddD (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) * Complex.sqrt (denom γ τ) * η τ`. -/
theorem eta_SL_smul_of_odd_d {γ : SL(2, ℤ)} (hc : 0 < γ 1 0) (hodd : Odd (γ 1 1)) (τ : ℍ) :
    η ((γ • τ : ℍ) : ℂ) =
      etaMultOddD (γ 0 0) (γ 0 1) (γ 1 0) (γ 1 1) * Complex.sqrt (denom γ τ) * η τ := by
  rw [eta_SL_smul hc τ, etaMult_of_odd_d hc hodd]

/-- **Translation transformation law for `ModularForm.eta`** when `γ ∈ SL(2, ℤ)` has `γ 1 0 = 0`:
`η (γ • τ) = exp (π i (γ 0 0 * γ 0 1) / 12) * η τ`. -/
theorem eta_SL_smul_of_c_eq_zero {γ : SL(2, ℤ)} (hc : γ 1 0 = 0) (τ : ℍ) :
    η ((γ • τ : ℍ) : ℂ) = cexp (π * I * ((γ 0 0 * γ 0 1 : ℤ) : ℂ) / 12) * η τ := by
  rcases TauCeti.ModularGroup.eq_T_zpow_or_eq_neg_T_zpow_of_c_eq_zero hc with h | h
  · have h00 : γ 0 0 = 1 := by rw [h]; simp [ModularGroup.coe_T_zpow]
    have hsmul : ((γ • τ : ℍ) : ℂ) = (τ : ℂ) + (γ 0 1 : ℂ) := by
      nth_rw 1 [h]; rw [ModularGroup.coe_T_zpow_smul_eq, add_comm]
    rw [hsmul, eta_add_int, h00, one_mul]
  · have h00 : γ 0 0 = -1 := by rw [h]; simp [ModularGroup.coe_T_zpow]
    have hact : γ • τ = (ModularGroup.T ^ (-γ 0 1)) • τ := by
      nth_rw 1 [h]; exact ModularGroup.smul_eq_smul_of_eq_or_eq_neg (Or.inr rfl)
    have hsmul : ((γ • τ : ℍ) : ℂ) = (τ : ℂ) + (-(γ 0 1) : ℤ) := by
      rw [hact, ModularGroup.coe_T_zpow_smul_eq, add_comm]
    rw [hsmul, eta_add_int, h00, neg_one_mul]

/-- **Norm transformation law for `ModularForm.eta`** under ALL `γ ∈ SL(2, ℤ)` (regardless of
the sign of `γ 1 0`): `‖η (γ • τ)‖ = ‖denom γ τ‖ ^ (1 / 2 : ℝ) * ‖η τ‖`. -/
theorem norm_eta_SL_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    ‖η ((γ • τ : ℍ) : ℂ)‖ = ‖denom γ τ‖ ^ (1 / 2 : ℝ) * ‖η τ‖ := by
  have hnorm_sqrt : ∀ z : ℂ, ‖Complex.sqrt z‖ = ‖z‖ ^ (1 / 2 : ℝ) := fun z ↦ by
    have hsq : ‖Complex.sqrt z‖ ^ 2 = ‖z‖ := by rw [← norm_pow, Complex.sq_sqrt]
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (norm_nonneg _), hsq]
  rcases lt_trichotomy (γ 1 0) 0 with hc | hc | hc
  · have hc_neg : 0 < (-γ) 1 0 := by simpa using neg_pos.mpr hc
    have hact : (-γ) • τ = γ • τ := ModularGroup.smul_eq_smul_of_eq_or_eq_neg (Or.inr rfl)
    have hdet_neg : (-γ) 0 0 * (-γ) 1 1 - (-γ) 0 1 * (-γ) 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using (-γ).det_coe
    have hden_neg : ‖denom ((-γ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ‖ = ‖denom γ τ‖ := by
      have h : denom ((-γ : SL(2, ℤ)) : GL (Fin 2) ℝ) τ = -denom γ τ := by
        simp [denom]; ring
      rw [h, norm_neg]
    rw [← hact, eta_SL_smul hc_neg τ, norm_mul, norm_mul, norm_etaMult hdet_neg, one_mul,
      hnorm_sqrt, hden_neg]
  · have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.det_coe
    have h11 : γ 1 1 = 1 ∨ γ 1 1 = -1 := by
      rw [hc, mul_zero, sub_zero] at hdet
      exact Int.isUnit_iff.mp (isUnit_of_dvd_one ⟨γ 0 0, by linarith⟩)
    have hden_norm : ‖denom γ τ‖ = 1 := by rcases h11 with h | h <;> simp [denom, hc, h]
    rw [eta_SL_smul_of_c_eq_zero hc τ, norm_mul, hden_norm, Real.one_rpow, one_mul,
      show π * I * ((γ 0 0 * γ 0 1 : ℤ) : ℂ) / 12 =
        π * I / 12 * ((γ 0 0 * γ 0 1 : ℤ) : ℂ) by ring,
      norm_cexp_twelfth, one_mul]
  · have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
      simpa only [Matrix.det_fin_two] using γ.det_coe
    rw [eta_SL_smul hc τ, norm_mul, norm_mul, norm_etaMult hdet, one_mul, hnorm_sqrt]

end ModularForm

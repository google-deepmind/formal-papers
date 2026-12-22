module

public import PaperLib.NumberTheory.LehmerSequence.Defs

import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Prod
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Int.GCD
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Quadratic Algebra Hensel Descent and Lehmer Sequence Bounds for Goormaghtigh ($m = 3$)

This module proves the algebraic-number-theoretic reduction of Yuan (2005) from the $m = 3$
Goormaghtigh Pell congruence $2 y^3 \mid X' - (2 y + 1)$ to the unit Lehmer-number condition
$|U_{2m+1}(y - 1, y)| = 1$, together with the explicit polynomial bounds eliminating
$m \in \{3, 4, 5\}$.

Working in the quadratic order $R_y := \mathbb{Z}[\omega]$ with $\omega^2 = (y + 1)\omega - y^2$
(`QuadraticAlgebra ℤ (-(y ^ 2)) (y + 1)`), the equation
$(y - 1) (X')^2 + (3y + 1) = 4 y^{2m+1}$ with $2 y^3 \mid X' - (2y + 1)$ factors via
$u_n \overline{u_1} = (y - 1) y w_0$ with $\mathrm{N}(w_0) = y^{2m}$. Iterated Newton lifting
modulo powers of every prime $p \mid y$ shows that $y^{2m}$ divides $w_0 \overline{\omega}^m$ in
$R_y$, forcing $w_0 = \pm \omega^m$, $u_n = \pm u_1 \omega^m$, and hence
$|U_{2m+1}(y - 1, y)| = 1$.

For $y ≥ 3$, a separate elementary lifting argument below rules out every such unit term
with $m ≥ 2$ without appealing to a general primitive-divisor theorem.

## Main declarations

- `PaperLib.Nat.goormaghtighLehmerZeta`, `PaperLib.Nat.goormaghtighLehmerZeta_def`,
  `PaperLib.Nat.goormaghtighLehmerEta`, `PaperLib.Nat.goormaghtighLehmerEta_def`: canonical
  characteristic roots `((√(y - 1) ± i √(3y + 1)) / 2 : ℂ)` for the Lehmer parameters
  `(c₁, c₂) = (y - 1, y)`.
- `PaperLib.Nat.isLehmerPair_goormaghtighLehmer`: verification that
  `(PaperLib.Nat.goormaghtighLehmerZeta y, PaperLib.Nat.goormaghtighLehmerEta y)` is a Lehmer
  pair for all `2 ≤ y`.
- `PaperLib.Nat.lehmerSeqInt_natAbs_eq_one_of_goormaghtigh_three`: Hensel descent from
  `((y : ℤ) - 1) * X' ^ 2 + (3 * (y : ℤ) + 1) = 4 * (y : ℤ) ^ (2 * m + 1)` and
  `2 * (y : ℤ) ^ 3 ∣ X' - (2 * (y : ℤ) + 1)` to
  `(lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) (2 * m + 1)).natAbs = 1`.
- `PaperLib.Nat.lehmerSeqInt_goormaghtigh_five`, `PaperLib.Nat.lehmerSeqInt_goormaghtigh_seven`,
  `PaperLib.Nat.lehmerSeqInt_goormaghtigh_nine`, `PaperLib.Nat.lehmerSeqInt_goormaghtigh_eleven`,
  `PaperLib.Nat.lehmerSeqInt_goormaghtigh_five_natAbs_ne_one`,
  `PaperLib.Nat.lehmerSeqInt_goormaghtigh_seven_natAbs_ne_one`,
  `PaperLib.Nat.lehmerSeqInt_goormaghtigh_nine_natAbs_ne_one`,
  `PaperLib.Nat.lehmerSeqInt_goormaghtigh_eleven_natAbs_ne_one`,
  `PaperLib.Nat.lehmerSeqInt_natAbs_ne_one_of_le_five`,
  `PaperLib.Nat.lehmerSeqInt_goormaghtigh_two_five`,
  `PaperLib.Nat.lehmerSeqInt_goormaghtigh_two_thirteen`: explicit polynomial evaluations and
  `|U_k| ≠ 1` eliminations for `k ∈ {5, 7, 9, 11}`, together with sporadic `y = 2` boundary
  witnesses.
- `PaperLib.Nat.lehmerSeqInt_goormaghtigh_natAbs_ne_one`: uniform exclusion for all `y ≥ 3`
  and `m ≥ 2` by lifting a fourth power of the companion endomorphism.

## References

* Satvik Beri, Joshua Zelinsky, *On near superperfect numbers, the Goormaghtigh conjecture, and
  Mertens' theorem*, arXiv:2505.08160 (2025) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.Nat

open _root_.Nat

/-! ### 1. The Goormaghtigh Lehmer Pair and Root-of-Unity Obstruction -/

/-- The upper-half-plane characteristic root `(√(y - 1) + i √(3y + 1)) / 2` for the Goormaghtigh
Lehmer parameters `(c₁, c₂) = (y - 1, y)`. -/
@[expose] noncomputable def goormaghtighLehmerZeta (y : ℕ) : ℂ :=
  ((Real.sqrt ((y : ℝ) - 1) : ℂ) + Complex.I * (Real.sqrt (3 * (y : ℝ) + 1) : ℂ)) / 2

/-- Definitional equality for `PaperLib.Nat.goormaghtighLehmerZeta`. -/
theorem goormaghtighLehmerZeta_def (y : ℕ) :
    goormaghtighLehmerZeta y =
      ((Real.sqrt ((y : ℝ) - 1) : ℂ) + Complex.I * (Real.sqrt (3 * (y : ℝ) + 1) : ℂ)) / 2 :=
  rfl

/-- The conjugate characteristic root `(√(y - 1) - i √(3y + 1)) / 2` for the Goormaghtigh
Lehmer parameters `(c₁, c₂) = (y - 1, y)`. -/
@[expose] noncomputable def goormaghtighLehmerEta (y : ℕ) : ℂ :=
  ((Real.sqrt ((y : ℝ) - 1) : ℂ) - Complex.I * (Real.sqrt (3 * (y : ℝ) + 1) : ℂ)) / 2

/-- Definitional equality for `PaperLib.Nat.goormaghtighLehmerEta`. -/
theorem goormaghtighLehmerEta_def (y : ℕ) :
    goormaghtighLehmerEta y =
      ((Real.sqrt ((y : ℝ) - 1) : ℂ) - Complex.I * (Real.sqrt (3 * (y : ℝ) + 1) : ℂ)) / 2 :=
  rfl

private lemma goormaghtighLehmer_sum (y : ℕ) :
    goormaghtighLehmerZeta y + goormaghtighLehmerEta y = (Real.sqrt ((y : ℝ) - 1) : ℂ) := by
  simp only [goormaghtighLehmerZeta, goormaghtighLehmerEta]
  ring

private lemma goormaghtighLehmer_add_sq {y : ℕ} (hy : 2 ≤ y) :
    (goormaghtighLehmerZeta y + goormaghtighLehmerEta y) ^ 2 = (((y : ℤ) - 1 : ℤ) : ℂ) := by
  rw [goormaghtighLehmer_sum]
  have hnonneg : (0 : ℝ) ≤ (y : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    linarith
  have hsq : (Real.sqrt ((y : ℝ) - 1)) ^ 2 = (y : ℝ) - 1 := Real.sq_sqrt hnonneg
  calc ((Real.sqrt ((y : ℝ) - 1) : ℂ)) ^ 2
      = ((Real.sqrt ((y : ℝ) - 1) ^ 2 : ℝ) : ℂ) := by push_cast; ring
    _ = (((y : ℝ) - 1 : ℝ) : ℂ) := by rw [hsq]
    _ = (((y : ℤ) - 1 : ℤ) : ℂ) := by push_cast; ring

private lemma goormaghtighLehmer_mul {y : ℕ} (hy : 2 ≤ y) :
    goormaghtighLehmerZeta y * goormaghtighLehmerEta y = ((y : ℤ) : ℂ) := by
  simp only [goormaghtighLehmerZeta, goormaghtighLehmerEta]
  have h1 : (0 : ℝ) ≤ (y : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy
    linarith
  have h2 : (0 : ℝ) ≤ 3 * (y : ℝ) + 1 := by positivity
  have hs1 : (Real.sqrt ((y : ℝ) - 1)) ^ 2 = (y : ℝ) - 1 := Real.sq_sqrt h1
  have hs2 : (Real.sqrt (3 * (y : ℝ) + 1)) ^ 2 = 3 * (y : ℝ) + 1 := Real.sq_sqrt h2
  calc
    (((Real.sqrt ((y : ℝ) - 1) : ℂ) + Complex.I * (Real.sqrt (3 * (y : ℝ) + 1) : ℂ)) / 2) *
        (((Real.sqrt ((y : ℝ) - 1) : ℂ) - Complex.I * (Real.sqrt (3 * (y : ℝ) + 1) : ℂ)) / 2)
        = (((Real.sqrt ((y : ℝ) - 1) ^ 2 + Real.sqrt (3 * (y : ℝ) + 1) ^ 2 : ℝ) : ℂ)) / 4 := by
          push_cast
          linear_combination -(((Real.sqrt (3 * (y : ℝ) + 1) : ℂ)) ^ 2 / 4) * Complex.I_sq
    _ = (((((y : ℝ) - 1) + (3 * (y : ℝ) + 1) : ℝ) : ℂ)) / 4 := by rw [hs1, hs2]
    _ = ((y : ℤ) : ℂ) := by push_cast; ring

private lemma goormaghtighLehmer_star (y : ℕ) :
    starRingEnd ℂ (goormaghtighLehmerZeta y) = goormaghtighLehmerEta y := by
  simp only [goormaghtighLehmerZeta, goormaghtighLehmerEta, map_div₀, map_add, map_mul,
    map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma goormaghtighLehmer_zeta_ne_zero {y : ℕ} (hy : 2 ≤ y) :
    goormaghtighLehmerZeta y ≠ 0 := by
  intro h0
  have hm := goormaghtighLehmer_mul hy
  rw [h0, zero_mul] at hm
  have hy0 : ((y : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact hy0 hm.symm

private lemma goormaghtighLehmer_eta_ne_zero {y : ℕ} (hy : 2 ≤ y) :
    goormaghtighLehmerEta y ≠ 0 := by
  intro h0
  have hm := goormaghtighLehmer_mul hy
  rw [h0, mul_zero] at hm
  have hy0 : ((y : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
  exact hy0 hm.symm

private lemma goormaghtighLehmer_div_pow_ne_one {y : ℕ} (hy : 2 ≤ y) {m : ℕ} (hm : 1 ≤ m) :
    (goormaghtighLehmerZeta y / goormaghtighLehmerEta y) ^ m ≠ 1 := by
  set ζ := goormaghtighLehmerZeta y
  set η := goormaghtighLehmerEta y
  set ρ : ℂ := ζ / η
  have hζ : ζ ≠ 0 := goormaghtighLehmer_zeta_ne_zero hy
  have hη : η ≠ 0 := goormaghtighLehmer_eta_ne_zero hy
  have hyC : (y : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_sq : (ζ + η) ^ 2 = (y : ℂ) - 1 := by
    simpa using goormaghtighLehmer_add_sq hy
  have hmul : ζ * η = (y : ℂ) := by
    simpa using goormaghtighLehmer_mul hy
  have hsq_sum : ζ ^ 2 + η ^ 2 = -((y : ℂ) + 1) := by
    linear_combination hsum_sq - 2 * hmul
  have hρ_sum : ρ + ρ⁻¹ = ((-(((y : ℚ) + 1) / (y : ℚ)) : ℚ) : ℂ) := by
    have hq : ((-(((y : ℚ) + 1) / (y : ℚ)) : ℚ) : ℂ) = -(((y : ℂ) + 1) / (y : ℂ)) := by
      push_cast; rfl
    rw [hq]
    dsimp [ρ]
    field_simp [hζ, hη, hyC]
    linear_combination (y : ℂ) * hsq_sum + ((y : ℂ) + 1) * hmul
  intro hm_eq
  have hm_inv : (ρ⁻¹) ^ m = 1 := by
    rw [inv_pow, hm_eq, inv_one]
  have hint_ρ : IsIntegral ℤ ρ := IsIntegral.of_pow (by omega : 0 < m) (by
    rw [hm_eq]; exact isIntegral_one)
  have hint_inv : IsIntegral ℤ (ρ⁻¹) := IsIntegral.of_pow (by omega : 0 < m) (by
    rw [hm_inv]; exact isIntegral_one)
  have hint_sum : IsIntegral ℤ (ρ + ρ⁻¹) := hint_ρ.add hint_inv
  have h_mem_rat : ρ + ρ⁻¹ ∈ Set.range (Rat.cast : ℚ → ℂ) :=
    ⟨-(((y : ℚ) + 1) / (y : ℚ)), hρ_sum.symm⟩
  obtain ⟨z, hz⟩ := (IsIntegral.mem_range_ratCast_iff hint_sum).mp h_mem_rat
  have hzy : ((z * (y : ℤ) : ℤ) : ℂ) = ((-((y : ℤ) + 1) : ℤ) : ℂ) := by
    have h1 : (z : ℂ) = -(((y : ℂ) + 1) / (y : ℂ)) := by
      rw [hz, hρ_sum]
      push_cast
      rfl
    have hmul_y := congrArg (fun t : ℂ ↦ t * (y : ℂ)) h1
    field_simp [hyC] at hmul_y
    push_cast
    linear_combination hmul_y
  have hZ : z * (y : ℤ) = -((y : ℤ) + 1) := Int.cast_injective hzy
  have hydvd : (y : ℤ) ∣ 1 := ⟨-1 - z, by linarith⟩
  have := Int.le_of_dvd (by decide) hydvd
  omega

/-- For every `y ≥ 2`,
`(PaperLib.Nat.goormaghtighLehmerZeta y, PaperLib.Nat.goormaghtighLehmerEta y)` is a Lehmer pair
with parameters `c₁ = (y : ℤ) - 1` and `c₂ = (y : ℤ)`. -/
theorem isLehmerPair_goormaghtighLehmer {y : ℕ} (hy : 2 ≤ y) :
    IsLehmerPair (goormaghtighLehmerZeta y) (goormaghtighLehmerEta y) ((y : ℤ) - 1) (y : ℤ) where
  add_sq_eq := goormaghtighLehmer_add_sq hy
  mul_eq := goormaghtighLehmer_mul hy
  c1_ne_zero := by omega
  c2_ne_zero := by omega
  coprime_c1_c2 := by
    rw [show ((y : ℤ) - 1).natAbs = y - 1 by omega, Int.natAbs_natCast]
    refine Nat.coprime_of_dvd fun p hp hp1 hp2 ↦ ?_
    have hdvd1 : p ∣ y - (y - 1) := Nat.dvd_sub hp2 hp1
    rw [Nat.sub_sub_self (by omega : 1 ≤ y)] at hdvd1
    exact hp.ne_one (Nat.dvd_one.mp hdvd1)
  norm_eta_le_norm_zeta := by
    rw [← goormaghtighLehmer_star y, Complex.norm_conj]
  div_pow_ne_one := fun hm ↦ goormaghtighLehmer_div_pow_ne_one hy hm

/-- Active non-vacuity witness for `PaperLib.Nat.isLehmerPair_goormaghtighLehmer` at `y = 3`
(`c₁ = 2`, `c₂ = 3`). -/
private theorem isLehmerPair_goormaghtighLehmer_witness :
    IsLehmerPair (goormaghtighLehmerZeta 3) (goormaghtighLehmerEta 3) 2 3 :=
  isLehmerPair_goormaghtighLehmer (by decide)

/-! ### 2. Quadratic Algebra Hensel Descent to `|lehmerSeqInt (y - 1) y (2 * m + 1)| = 1` -/

private lemma int_dvd_add {d a b : ℤ} (h1 : d ∣ a) (h2 : d ∣ b) : d ∣ a + b := by
  obtain ⟨k₁, rfl⟩ := h1
  obtain ⟨k₂, rfl⟩ := h2
  exact ⟨k₁ + k₂, by ring⟩

private lemma int_dvd_sub {d a b : ℤ} (h1 : d ∣ a) (h2 : d ∣ b) : d ∣ a - b := by
  obtain ⟨k₁, rfl⟩ := h1
  obtain ⟨k₂, rfl⟩ := h2
  exact ⟨k₁ - k₂, by ring⟩

private def newtonLift (y : ℤ) : ℕ → ℤ
  | 0 => 1
  | n + 1 =>
    let t := newtonLift y n
    t - (t ^ 2 - (y + 1) * t + y ^ 2)

private lemma newtonLift_spec {p : ℕ} (hp : p.Prime) {y : ℤ} (hpy : (p : ℤ) ∣ y) :
    ∀ n : ℕ, (p : ℤ) ∣ newtonLift y n - 1 ∧
      (p : ℤ) ^ (n + 1) ∣ newtonLift y n ^ 2 - (y + 1) * newtonLift y n + y ^ 2
  | 0 => by
    refine ⟨⟨0, by simp [newtonLift]⟩, ?_⟩
    obtain ⟨q, rfl⟩ := hpy
    refine ⟨q * ((p : ℤ) * q - 1), ?_⟩
    simp only [newtonLift, zero_add, pow_one]
    ring
  | n + 1 => by
    obtain ⟨ih_t, ih_P⟩ := newtonLift_spec hp hpy n
    set t := newtonLift y n
    set P := t ^ 2 - (y + 1) * t + y ^ 2
    have ht' : newtonLift y (n + 1) - 1 = (t - 1) - P := by
      simp only [newtonLift]
      ring
    have hP1 : (p : ℤ) ∣ P :=
      dvd_trans (dvd_pow_self (p : ℤ) (Nat.succ_ne_zero n)) ih_P
    have h_step1 : (p : ℤ) ∣ newtonLift y (n + 1) - 1 := by
      rw [ht']
      exact int_dvd_sub ih_t hP1
    have hP_id : newtonLift y (n + 1) ^ 2 - (y + 1) * newtonLift y (n + 1) + y ^ 2 =
        P * (P + y - 2 * (t - 1)) := by
      simp only [newtonLift]
      ring
    have hfac : (p : ℤ) ∣ P + y - 2 * (t - 1) :=
      int_dvd_sub (int_dvd_add hP1 hpy) (dvd_mul_of_dvd_right ih_t 2)
    have h_step2 : (p : ℤ) ^ (n + 1 + 1) ∣
        newtonLift y (n + 1) ^ 2 - (y + 1) * newtonLift y (n + 1) + y ^ 2 := by
      rw [hP_id, pow_succ]
      exact mul_dvd_mul ih_P hfac
    exact ⟨h_step1, h_step2⟩

private lemma isCoprime_pow_of_dvd_sub_one {p : ℕ} (hp : p.Prime) (k : ℕ) {a : ℤ}
    (ha : (p : ℤ) ∣ a - 1) : IsCoprime a ((p ^ k : ℕ) : ℤ) := by
  refine Int.isCoprime_iff_gcd_eq_one.mpr ?_
  refine Nat.coprime_of_dvd fun q hq hqa hqp ↦ ?_
  have hq_eq : q = p := (Nat.dvd_prime hp).mp (hq.dvd_of_dvd_pow hqp) |>.resolve_left hq.ne_one
  rcases hq_eq with rfl
  have hpa : (q : ℤ) ∣ a := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hqa)
  have hp1 : (q : ℤ) ∣ 1 := by
    obtain ⟨c₁, hc₁⟩ := hpa
    obtain ⟨c₂, hc₂⟩ := ha
    exact ⟨c₁ - c₂, by linarith⟩
  have := Int.le_of_dvd (by decide) hp1
  have := hq.two_le
  omega

private lemma quadraticAlgebra_eval_star {R : Type*} [CommRing R] {a b : R}
    (z : QuadraticAlgebra R a b) (A : Type*) [CommRing A] [Algebra R A]
    (t : { u : A // u * u = a • 1 + b • u }) (t' : { u : A // u * u = a • 1 + b • u })
    (ht : t.val + t'.val = algebraMap R A b) :
    QuadraticAlgebra.lift t (star z) = QuadraticAlgebra.lift t' z := by
  have hsub : t'.val = algebraMap R A b - t.val := eq_sub_of_add_eq' ht
  simp only [QuadraticAlgebra.lift_apply_apply, QuadraticAlgebra.re_star,
    QuadraticAlgebra.im_star, Algebra.smul_def, map_add, map_mul, map_neg]
  rw [hsub]
  ring

private lemma pow_dvd_mul_star_omega_pow {y m : ℕ}
    (w₀ : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1))
    (hw_re : (y : ℤ) ∣ w₀.re) (hw_im : (y : ℤ) ∣ w₀.im - 1)
    (hnorm : w₀.norm = (y : ℤ) ^ (2 * m)) :
    ∀ p : ℕ, p.Prime →
      ((p ^ ((y ^ (2 * m)).factorization p) : ℕ) : ℤ) ∣
          (w₀ * (star QuadraticAlgebra.omega) ^ m).re ∧
        ((p ^ ((y ^ (2 * m)).factorization p) : ℕ) : ℤ) ∣
          (w₀ * (star QuadraticAlgebra.omega) ^ m).im := by
  intro p hp
  set k := (y ^ (2 * m)).factorization p
  set Z := w₀ * (star (QuadraticAlgebra.omega :
    QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1))) ^ m
  by_cases hk : k = 0
  · rw [hk, pow_zero, Nat.cast_one]
    exact ⟨one_dvd _, one_dvd _⟩
  · have hpk_dvd_pow : p ^ k ∣ y ^ (2 * m) := Nat.ordProj_dvd (y ^ (2 * m)) p
    have hpy_pow : p ∣ y ^ (2 * m) :=
      dvd_trans (dvd_pow_self p hk) hpk_dvd_pow
    have hpy : p ∣ y := hp.dvd_of_dvd_pow hpy_pow
    have hpy_int : (p : ℤ) ∣ (y : ℤ) := Int.natCast_dvd_natCast.mpr hpy
    have hpk_dvd_int : ((p ^ k : ℕ) : ℤ) ∣ (y : ℤ) ^ (2 * m) := by
      exact_mod_cast hpk_dvd_pow
    set t := newtonLift (y : ℤ) k
    set t' := (y : ℤ) + 1 - t
    obtain ⟨ht_sub1, ht_P⟩ := newtonLift_spec hp hpy_int k
    have ht_P_k : (p : ℤ) ^ k ∣ t ^ 2 - ((y : ℤ) + 1) * t + (y : ℤ) ^ 2 :=
      dvd_trans (pow_dvd_pow (p : ℤ) (Nat.le_succ k)) ht_P
    have ht'_P_k : (p : ℤ) ^ k ∣ t' ^ 2 - ((y : ℤ) + 1) * t' + (y : ℤ) ^ 2 := by
      have hid : t' ^ 2 - ((y : ℤ) + 1) * t' + (y : ℤ) ^ 2 =
          t ^ 2 - ((y : ℤ) + 1) * t + (y : ℤ) ^ 2 := by
        dsimp [t']
        ring
      rw [hid]
      exact ht_P_k
    have h_lift_t : ((t : ℤ) : ZMod (p ^ k)) * ((t : ℤ) : ZMod (p ^ k)) =
        (-((y : ℤ) ^ 2)) • (1 : ZMod (p ^ k)) + ((y : ℤ) + 1) • ((t : ℤ) : ZMod (p ^ k)) := by
      have hcast : ((t ^ 2 - ((y : ℤ) + 1) * t + (y : ℤ) ^ 2 : ℤ) : ZMod (p ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast ht_P_k)
      push_cast at hcast
      rw [← sub_eq_zero, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      linear_combination hcast
    have h_lift_t' : ((t' : ℤ) : ZMod (p ^ k)) * ((t' : ℤ) : ZMod (p ^ k)) =
        (-((y : ℤ) ^ 2)) • (1 : ZMod (p ^ k)) + ((y : ℤ) + 1) • ((t' : ℤ) : ZMod (p ^ k)) := by
      have hcast : ((t' ^ 2 - ((y : ℤ) + 1) * t' + (y : ℤ) ^ 2 : ℤ) : ZMod (p ^ k)) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by exact_mod_cast ht'_P_k)
      push_cast at hcast
      rw [← sub_eq_zero, zsmul_eq_mul, zsmul_eq_mul]
      push_cast
      linear_combination hcast
    let u_t : { u : ZMod (p ^ k) //
        u * u = (-((y : ℤ) ^ 2)) • 1 + ((y : ℤ) + 1) • u } := ⟨(t : ZMod (p ^ k)), h_lift_t⟩
    let u_t' : { u : ZMod (p ^ k) //
        u * u = (-((y : ℤ) ^ 2)) • 1 + ((y : ℤ) + 1) • u } := ⟨(t' : ZMod (p ^ k)), h_lift_t'⟩
    let φ := QuadraticAlgebra.lift (R := ℤ) (a := -((y : ℤ) ^ 2)) (b := (y : ℤ) + 1) u_t
    let ψ := QuadraticAlgebra.lift (R := ℤ) (a := -((y : ℤ) ^ 2)) (b := (y : ℤ) + 1) u_t'
    have hsum_tt' : u_t.val + u_t'.val = algebraMap ℤ (ZMod (p ^ k)) ((y : ℤ) + 1) := by
      change ((t : ℤ) : ZMod (p ^ k)) + ((t' : ℤ) : ZMod (p ^ k)) =
        (((y : ℤ) + 1 : ℤ) : ZMod (p ^ k))
      rw [← Int.cast_add]
      congr 1
      dsimp [t']
      ring
    have hφ_apply (z : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1)) :
        φ z = ((z.re + z.im * t : ℤ) : ZMod (p ^ k)) := by
      simp [φ, u_t, QuadraticAlgebra.lift_apply_apply, zsmul_eq_mul]
    have hψ_apply (z : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1)) :
        ψ z = ((z.re + z.im * t' : ℤ) : ZMod (p ^ k)) := by
      simp [ψ, u_t', QuadraticAlgebra.lift_apply_apply, zsmul_eq_mul]
    have h_norm_zero : φ (w₀ * star w₀) = 0 := by
      rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hnorm, φ.commutes, eq_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpk_dvd_int
    have h_prod_dvd : ((p ^ k : ℕ) : ℤ) ∣ (w₀.re + w₀.im * t) * (w₀.re + w₀.im * t') := by
      rw [map_mul, quadraticAlgebra_eval_star w₀ (ZMod (p ^ k)) u_t u_t' hsum_tt',
        hφ_apply, hψ_apply, ← Int.cast_mul] at h_norm_zero
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h_norm_zero
    have hp_w0_sub1 : (p : ℤ) ∣ (w₀.re + w₀.im * t) - 1 := by
      have hid : (w₀.re + w₀.im * t) - 1 = w₀.re + (w₀.im - 1) * t + (t - 1) := by ring
      rw [hid]
      exact int_dvd_add (int_dvd_add (dvd_trans hpy_int hw_re)
        (dvd_mul_of_dvd_left (dvd_trans hpy_int hw_im) t)) ht_sub1
    have hpk_w0_t' : ((p ^ k : ℕ) : ℤ) ∣ w₀.re + w₀.im * t' :=
      (isCoprime_pow_of_dvd_sub_one hp k hp_w0_sub1).symm.dvd_of_dvd_mul_left h_prod_dvd
    have hψ_w0 : ψ w₀ = 0 := by
      rw [hψ_apply]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpk_w0_t'
    have hψ_Z : ψ Z = 0 := by
      dsimp [Z]
      rw [map_mul, hψ_w0, zero_mul]
    have h_omega_prod :
        φ ((QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1)) ^ m *
          (star QuadraticAlgebra.omega) ^ m) = 0 := by
      rw [← mul_pow, ← QuadraticAlgebra.algebraMap_norm_eq_mul_star,
        QuadraticAlgebra.norm_def, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
      have hnorm_om : ((0 : ℤ) * 0 + ((y : ℤ) + 1) * 0 * 1 - -((y : ℤ) ^ 2) * 1 * 1) =
          (y : ℤ) ^ 2 := by ring
      rw [hnorm_om, map_pow, φ.commutes, eq_intCast, ← Int.cast_pow, ← pow_mul]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpk_dvd_int
    have hφ_om_val :
        φ ((QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1)) ^ m) =
          ((t ^ m : ℤ) : ZMod (p ^ k)) := by
      rw [map_pow, hφ_apply, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega,
        zero_add, one_mul, Int.cast_pow]
    have hφ_star_om_val :
        φ ((star (QuadraticAlgebra.omega :
          QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1))) ^ m) =
          ((t' ^ m : ℤ) : ZMod (p ^ k)) := by
      rw [map_pow, quadraticAlgebra_eval_star _ _ u_t u_t' hsum_tt', hψ_apply,
        QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, zero_add, one_mul, Int.cast_pow]
    have hpk_om_prod : ((p ^ k : ℕ) : ℤ) ∣ t ^ m * t' ^ m := by
      rw [map_mul, hφ_om_val, hφ_star_om_val, ← Int.cast_mul] at h_omega_prod
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h_omega_prod
    have hpk_t'_pow : ((p ^ k : ℕ) : ℤ) ∣ t' ^ m :=
      ((isCoprime_pow_of_dvd_sub_one hp k ht_sub1).pow_left).symm.dvd_of_dvd_mul_left hpk_om_prod
    have hφ_star_om_zero :
        φ ((star (QuadraticAlgebra.omega :
          QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1))) ^ m) = 0 := by
      rw [hφ_star_om_val]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hpk_t'_pow
    have hφ_Z : φ Z = 0 := by
      dsimp [Z]
      rw [map_mul, hφ_star_om_zero, mul_zero]
    have hpk_Z_t : ((p ^ k : ℕ) : ℤ) ∣ Z.re + Z.im * t := by
      rw [hφ_apply] at hφ_Z
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hφ_Z
    have hpk_Z_t' : ((p ^ k : ℕ) : ℤ) ∣ Z.re + Z.im * t' := by
      rw [hψ_apply] at hψ_Z
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hψ_Z
    have hpk_Zim_mul : ((p ^ k : ℕ) : ℤ) ∣ Z.im * (t - t') := by
      have hid : Z.im * (t - t') = (Z.re + Z.im * t) - (Z.re + Z.im * t') := by ring
      rw [hid]
      exact int_dvd_sub hpk_Z_t hpk_Z_t'
    have hp_t_sub_t' : (p : ℤ) ∣ (t - t') - 1 := by
      have hid : (t - t') - 1 = 2 * (t - 1) - (y : ℤ) := by
        dsimp [t']
        ring
      rw [hid]
      exact int_dvd_sub (dvd_mul_of_dvd_right ht_sub1 2) hpy_int
    have hpk_Zim : ((p ^ k : ℕ) : ℤ) ∣ Z.im :=
      (isCoprime_pow_of_dvd_sub_one hp k hp_t_sub_t').symm.dvd_of_dvd_mul_right hpk_Zim_mul
    have hpk_Zre : ((p ^ k : ℕ) : ℤ) ∣ Z.re := by
      have hid : Z.re = (Z.re + Z.im * t) - Z.im * t := by ring
      rw [hid]
      exact int_dvd_sub hpk_Z_t (dvd_mul_of_dvd_left hpk_Zim t)
    exact ⟨hpk_Zre, hpk_Zim⟩

private lemma int_dvd_of_prime_pow_factorization_dvd {N : ℕ} (hN : N ≠ 0) {a : ℤ}
    (h : ∀ p : ℕ, p.Prime → ((p ^ (N.factorization p) : ℕ) : ℤ) ∣ a) :
    (N : ℤ) ∣ a := by
  rw [Int.natCast_dvd]
  by_cases ha : a.natAbs = 0
  · rw [ha]
    exact dvd_zero N
  · rw [← Nat.factorization_le_iff_dvd hN ha]
    intro p
    by_cases hp : p.Prime
    · exact (hp.pow_dvd_iff_le_factorization ha).mp (Int.natCast_dvd.mp (h p hp))
    · simp [Nat.factorization_eq_zero_of_not_prime N hp]

private lemma exists_sign_eq_omega_pow {y m : ℕ} (hy : 2 ≤ y)
    (w₀ : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1))
    (hw_re : (y : ℤ) ∣ w₀.re) (hw_im : (y : ℤ) ∣ w₀.im - 1)
    (hnorm : w₀.norm = (y : ℤ) ^ (2 * m)) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      w₀ = ε •
        (QuadraticAlgebra.omega : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1)) ^ m := by
  set ω : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1) := QuadraticAlgebra.omega
  set Z := w₀ * (star ω) ^ m
  have hN : y ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) (by omega)
  have hprime := pow_dvd_mul_star_omega_pow w₀ hw_re hw_im hnorm
  have hZ_re : (y : ℤ) ^ (2 * m) ∣ Z.re := by
    simpa using int_dvd_of_prime_pow_factorization_dvd hN (a := Z.re) fun p hp ↦ (hprime p hp).1
  have hZ_im : (y : ℤ) ^ (2 * m) ∣ Z.im := by
    simpa using int_dvd_of_prime_pow_factorization_dvd hN (a := Z.im) fun p hp ↦ (hprime p hp).2
  obtain ⟨r, hr⟩ := hZ_re
  obtain ⟨s, hs⟩ := hZ_im
  let u : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1) := ⟨r, s⟩
  have hZ_eq : Z = ((y : ℤ) ^ (2 * m)) • u := by
    ext <;> simp [u, hr, hs]
  have hy_pow_ne : (y : ℤ) ^ (2 * m) ≠ 0 := pow_ne_zero (2 * m) (by omega)
  have h_w0_eq : w₀ = u * ω ^ m := by
    have hmul : ((y : ℤ) ^ (2 * m)) • w₀ = ((y : ℤ) ^ (2 * m)) • (u * ω ^ m) := by
      have hω_norm : ω * star ω = algebraMap ℤ _ ((y : ℤ) ^ 2) := by
        rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, QuadraticAlgebra.norm_def,
          QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
        congr 1
        ring
      have hpow_om : algebraMap ℤ (QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1))
          ((y : ℤ) ^ (2 * m)) = (ω * star ω) ^ m := by
        rw [hω_norm, ← map_pow, pow_mul]
      calc ((y : ℤ) ^ (2 * m)) • w₀
          = algebraMap ℤ _ ((y : ℤ) ^ (2 * m)) * w₀ := by rw [Algebra.smul_def]
        _ = (ω * star ω) ^ m * w₀ := by rw [hpow_om]
        _ = (w₀ * (star ω) ^ m) * ω ^ m := by rw [mul_pow]; ring
        _ = (((y : ℤ) ^ (2 * m)) • u) * ω ^ m := by rw [← hZ_eq]
        _ = ((y : ℤ) ^ (2 * m)) • (u * ω ^ m) := by rw [smul_mul_assoc]
    have hre := congrArg QuadraticAlgebra.re hmul
    have him := congrArg QuadraticAlgebra.im hmul
    simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul] at hre him
    ext
    · exact mul_left_cancel₀ hy_pow_ne hre
    · exact mul_left_cancel₀ hy_pow_ne him
  have hω_norm : ω.norm = (y : ℤ) ^ 2 := by
    rw [QuadraticAlgebra.norm_def, QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega]
    ring
  have hu_norm : u.norm = 1 := by
    apply mul_left_cancel₀ hy_pow_ne
    calc (y : ℤ) ^ (2 * m) * u.norm
        = u.norm * (ω.norm) ^ m := by rw [hω_norm, ← pow_mul, mul_comm]
      _ = (u * ω ^ m).norm := by rw [map_mul, map_pow]
      _ = w₀.norm := by rw [← h_w0_eq]
      _ = (y : ℤ) ^ (2 * m) * 1 := by rw [hnorm, mul_one]
  have h4 : (2 * u.re + ((y : ℤ) + 1) * u.im) ^ 2 +
      (3 * (y : ℤ) + 1) * ((y : ℤ) - 1) * u.im ^ 2 = 4 := by
    have hnd := QuadraticAlgebra.norm_def u
    rw [hu_norm] at hnd
    linear_combination 4 * hnd.symm
  have hs0 : u.im = 0 := by
    by_contra hs_ne
    have hs2 : 1 ≤ u.im ^ 2 := by
      rcases Int.lt_or_gt_of_ne hs_ne with h | h <;> nlinarith
    have hy_int : (2 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
    have hpos_sq : 0 ≤ (2 * u.re + ((y : ℤ) + 1) * u.im) ^ 2 := sq_nonneg _
    have hfac : 7 ≤ (3 * (y : ℤ) + 1) * ((y : ℤ) - 1) := by nlinarith
    nlinarith
  have hr2 : u.re ^ 2 = 1 := by
    rw [hs0] at h4
    nlinarith
  have hr_cases : u.re = 1 ∨ u.re = -1 := by
    have hfac : (u.re - 1) * (u.re + 1) = 0 := by linarith
    have hor : u.re - 1 = 0 ∨ u.re + 1 = 0 := Int.mul_eq_zero.mp hfac
    rcases hor with h1 | h1
    · exact Or.inl (by linarith)
    · exact Or.inr (by linarith)
  refine ⟨u.re, hr_cases, ?_⟩
  rw [h_w0_eq]
  rcases hr_cases with h1 | h1
  · have hu1 : u = 1 := by
      apply QuadraticAlgebra.ext
      · rw [h1, QuadraticAlgebra.re_one]
      · rw [hs0, QuadraticAlgebra.im_one]
    rw [h1, hu1, one_smul, one_mul]
  · have hu1 : u = -1 := by
      apply QuadraticAlgebra.ext
      · rw [h1, QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one]
      · rw [hs0, QuadraticAlgebra.im_neg, QuadraticAlgebra.im_one, neg_zero]
    rw [h1, hu1, neg_one_smul, neg_one_mul]

/-! ### 3. Connection to `lehmerSeqInt (y - 1) y (2 * m + 1)` -/

private lemma quadraticAlgebra_u1_mul_omega_pow_im {y : ℕ} (hy : 2 ≤ y) (m : ℕ) :
    -((⟨(y : ℤ), -1⟩ : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1)) *
      QuadraticAlgebra.omega ^ m).im =
        (-1 : ℤ) ^ m * lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) (2 * m + 1) := by
  set ω : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1) := QuadraticAlgebra.omega
  set u₁ : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1) := ⟨(y : ℤ), -1⟩
  induction m using Nat.twoStepInduction with
  | zero =>
    simp [u₁, lehmerSeqInt_one]
  | one =>
    have hm1 : u₁ * ω ^ 1 = ⟨(y : ℤ) ^ 2, -1⟩ := by
      ext
      · simp [u₁, ω, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_omega]
      · simp [u₁, ω, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_omega,
          QuadraticAlgebra.im_omega]
    rw [hm1]
    simp [lehmerSeqInt_three]
  | more k ih0 ih1 =>
    have hω_sq : ω ^ 2 = ((y : ℤ) + 1) • ω + (-((y : ℤ) ^ 2)) • (1 : QuadraticAlgebra ℤ _ _) := by
      rw [sq ω, QuadraticAlgebra.omega_mul_omega_eq_add]
      exact add_comm _ _
    have hz : u₁ * ω ^ (k + 2) =
        ((y : ℤ) + 1) • (u₁ * ω ^ (k + 1)) - ((y : ℤ) ^ 2) • (u₁ * ω ^ k) := by
      have h1 : u₁ * ω ^ k * (((y : ℤ) + 1) • ω) = ((y : ℤ) + 1) • (u₁ * ω ^ (k + 1)) := by
        rw [mul_smul_comm, mul_assoc, ← pow_succ]
      have h2 : u₁ * ω ^ k * ((-((y : ℤ) ^ 2)) • (1 : QuadraticAlgebra ℤ _ _)) =
          -(((y : ℤ) ^ 2) • (u₁ * ω ^ k)) := by
        rw [mul_smul_comm, mul_one, neg_smul]
      calc u₁ * ω ^ (k + 2)
          = u₁ * ω ^ k * ω ^ 2 := by rw [pow_add]; ring
        _ = u₁ * ω ^ k * (((y : ℤ) + 1) • ω + (-((y : ℤ) ^ 2)) • 1) := by rw [hω_sq]
        _ = u₁ * ω ^ k * (((y : ℤ) + 1) • ω) + u₁ * ω ^ k * ((-((y : ℤ) ^ 2)) • 1) := by
            rw [mul_add]
        _ = ((y : ℤ) + 1) • (u₁ * ω ^ (k + 1)) - ((y : ℤ) ^ 2) • (u₁ * ω ^ k) := by
            rw [h1, h2, sub_eq_add_neg]
    have him : -(u₁ * ω ^ (k + 2)).im =
        ((y : ℤ) + 1) * (-(u₁ * ω ^ (k + 1)).im) - (y : ℤ) ^ 2 * (-(u₁ * ω ^ k).im) := by
      have him_eq := congrArg QuadraticAlgebra.im hz
      simp only [QuadraticAlgebra.im_sub, QuadraticAlgebra.im_smul, smul_eq_mul] at him_eq
      linarith
    have hleh := @IsLehmerPair.lehmerSeqInt_add_four (goormaghtighLehmerZeta y)
      (goormaghtighLehmerEta y) ((y : ℤ) - 1) (y : ℤ) (isLehmerPair_goormaghtighLehmer hy)
      (2 * k + 1)
    rw [show 2 * k + 1 + 4 = 2 * (k + 2) + 1 by omega,
      show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega,
      show (y : ℤ) - 1 - 2 * (y : ℤ) = -((y : ℤ) + 1) by ring] at hleh
    rw [him, ih0, ih1, hleh]
    rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]
    ring

/-- **Yuan's Hensel descent lemma**: for `y ≥ 2`, `m : ℕ`, and an odd integer `X'` solving
`((y : ℤ) - 1) * X' ^ 2 + (3 * (y : ℤ) + 1) = 4 * (y : ℤ) ^ (2 * m + 1)` with
`2 * (y : ℤ) ^ 3 ∣ X' - (2 * (y : ℤ) + 1)`, the `(2 * m + 1)`-th Lehmer number
`lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) (2 * m + 1)` satisfies `natAbs = 1`. -/
theorem lehmerSeqInt_natAbs_eq_one_of_goormaghtigh_three {y m : ℕ} {X' : ℤ}
    (hy : 2 ≤ y) (hX' : Odd X')
    (heq : ((y : ℤ) - 1) * X' ^ 2 + (3 * (y : ℤ) + 1) = 4 * (y : ℤ) ^ (2 * m + 1))
    (hdvd : 2 * (y : ℤ) ^ 3 ∣ X' - (2 * (y : ℤ) + 1)) :
    (lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) (2 * m + 1)).natAbs = 1 := by
  obtain ⟨k, hk⟩ := hX'
  obtain ⟨q, hq⟩ := hdvd
  let r₀ : ℤ := (2 * (y : ℤ) + 1 - X') / 2
  have hr₀_eq : r₀ = -((y : ℤ) ^ 3 * q) := by
    dsimp [r₀]
    rw [show 2 * (y : ℤ) + 1 - X' = 2 * (-((y : ℤ) ^ 3 * q)) by linarith]
    exact Int.mul_ediv_cancel_left _ (by decide)
  have h2_dvd_num : (2 : ℤ) ∣ ((y : ℤ) - 1) * X' + ((y : ℤ) + 1) :=
    ⟨((y : ℤ) - 1) * k + (y : ℤ), by rw [hk]; ring⟩
  let A : ℤ := (((y : ℤ) - 1) * X' + ((y : ℤ) + 1)) / 2
  have h2A : 2 * A = ((y : ℤ) - 1) * X' + ((y : ℤ) + 1) := Int.mul_ediv_cancel' h2_dvd_num
  set ω : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1) := QuadraticAlgebra.omega
  let u₁ : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1) := ⟨(y : ℤ), -1⟩
  let u_n : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1) := ⟨A, -1⟩
  let w₀ : QuadraticAlgebra ℤ (-((y : ℤ) ^ 2)) ((y : ℤ) + 1) :=
    ⟨-((y : ℤ) ^ 2 * q), 1 + (y : ℤ) ^ 2 * q⟩
  have hu₁_norm : u₁.norm = (y : ℤ) * ((y : ℤ) - 1) := by
    rw [QuadraticAlgebra.norm_def]
    simp only [u₁]
    ring
  have hun_norm : u_n.norm = ((y : ℤ) - 1) * (y : ℤ) ^ (2 * m + 1) := by
    apply mul_left_cancel₀ (by decide : (4 : ℤ) ≠ 0)
    have hnd : 4 * u_n.norm = 4 * A ^ 2 - 4 * ((y : ℤ) + 1) * A + 4 * (y : ℤ) ^ 2 := by
      rw [QuadraticAlgebra.norm_def]
      simp only [u_n]
      ring
    calc 4 * u_n.norm
        = (2 * A) ^ 2 - 2 * ((y : ℤ) + 1) * (2 * A) + 4 * (y : ℤ) ^ 2 := by linarith
      _ = ((y : ℤ) - 1) * (((y : ℤ) - 1) * X' ^ 2 + (3 * (y : ℤ) + 1)) := by rw [h2A]; ring
      _ = 4 * (((y : ℤ) - 1) * (y : ℤ) ^ (2 * m + 1)) := by rw [heq]; ring
  have hw_re : (y : ℤ) ∣ w₀.re := ⟨-((y : ℤ) * q), by simp [w₀]; ring⟩
  have hw_im : (y : ℤ) ∣ w₀.im - 1 := ⟨(y : ℤ) * q, by simp [w₀]; ring⟩
  have hprod : u_n * star u₁ = ((y : ℤ) - 1) • ((y : ℤ) • w₀) := by
    have hX'_sub : X' = 2 * (y : ℤ) + 1 + 2 * (y : ℤ) ^ 3 * q := by linarith
    have hA_val : A = (y : ℤ) ^ 2 + ((y : ℤ) - 1) * (y : ℤ) ^ 3 * q := by
      apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      rw [h2A, hX'_sub]
      ring
    ext
    · simp only [u_n, u₁, QuadraticAlgebra.re_mul, QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star, QuadraticAlgebra.re_smul, smul_eq_mul, w₀]
      rw [hA_val]
      ring
    · simp only [u_n, u₁, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_star,
        QuadraticAlgebra.im_star, QuadraticAlgebra.im_smul, smul_eq_mul, w₀]
      rw [hA_val]
      ring
  have hw_norm : w₀.norm = (y : ℤ) ^ (2 * m) := by
    have hy_int : (2 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
    have hnonzero : (y : ℤ) ^ 2 * ((y : ℤ) - 1) ^ 2 ≠ 0 := by nlinarith
    apply mul_left_cancel₀ hnonzero
    have hnorm_prod := congrArg QuadraticAlgebra.norm hprod
    rw [map_mul, QuadraticAlgebra.norm_star, hun_norm, hu₁_norm, QuadraticAlgebra.norm_smul,
      QuadraticAlgebra.norm_smul, smul_eq_mul, smul_eq_mul] at hnorm_prod
    have hlhs : ((y : ℤ) - 1) * (y : ℤ) ^ (2 * m + 1) * ((y : ℤ) * ((y : ℤ) - 1)) =
        (y : ℤ) ^ 2 * ((y : ℤ) - 1) ^ 2 * (y : ℤ) ^ (2 * m) := by
      rw [pow_add, pow_one]
      ring
    have hrhs : ((y : ℤ) - 1) ^ 2 * ((y : ℤ) ^ 2 * w₀.norm) =
        (y : ℤ) ^ 2 * ((y : ℤ) - 1) ^ 2 * w₀.norm := by ring
    linarith
  obtain ⟨ε, hε, hw_eq⟩ := exists_sign_eq_omega_pow hy w₀ hw_re hw_im hw_norm
  have h_eq_u1 : u_n = ε • (u₁ * ω ^ m) := by
    have h1 : u_n * star u₁ = (ε • (u₁ * ω ^ m)) * star u₁ := by
      calc u_n * star u₁
          = ((y : ℤ) - 1) • ((y : ℤ) • w₀) := hprod
        _ = ((y : ℤ) - 1) • ((y : ℤ) • (ε • ω ^ m)) := by rw [hw_eq]
        _ = ε • (algebraMap ℤ _ ((y : ℤ) * ((y : ℤ) - 1)) * ω ^ m) := by
            simp only [Algebra.smul_def, map_mul]
            ring
        _ = ε • ((u₁ * star u₁) * ω ^ m) := by
            rw [← hu₁_norm, QuadraticAlgebra.algebraMap_norm_eq_mul_star]
        _ = (ε • (u₁ * ω ^ m)) * star u₁ := by rw [smul_mul_assoc]; ring
    have h2 : u_n * (u₁ * star u₁) = (ε • (u₁ * ω ^ m)) * (u₁ * star u₁) := by
      calc u_n * (u₁ * star u₁)
          = (u_n * star u₁) * u₁ := by ring
        _ = ((ε • (u₁ * ω ^ m)) * star u₁) * u₁ := by rw [h1]
        _ = (ε • (u₁ * ω ^ m)) * (u₁ * star u₁) := by ring
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hu₁_norm] at h2
    have h3 : ((y : ℤ) * ((y : ℤ) - 1)) • u_n =
        ((y : ℤ) * ((y : ℤ) - 1)) • (ε • (u₁ * ω ^ m)) := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_comm _ u_n,
        mul_comm _ (ε • (u₁ * ω ^ m))]
      exact h2
    have hnonzero : (y : ℤ) * ((y : ℤ) - 1) ≠ 0 := by
      have : (2 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
      nlinarith
    have hre := congrArg QuadraticAlgebra.re h3
    have him := congrArg QuadraticAlgebra.im h3
    simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, smul_eq_mul] at hre him
    ext
    · exact mul_left_cancel₀ hnonzero hre
    · exact mul_left_cancel₀ hnonzero him
  have him_eq := congrArg QuadraticAlgebra.im h_eq_u1
  simp only [u_n, QuadraticAlgebra.im_smul, smul_eq_mul] at him_eq
  have h_abs : |(-(u₁ * ω ^ m).im)| = 1 := by
    rcases hε with rfl | rfl
    · simp only [one_mul] at him_eq
      rw [← him_eq]
      norm_num
    · simp only [neg_one_mul] at him_eq
      have : -(u₁ * ω ^ m).im = -1 := by linarith
      rw [this]
      norm_num
  rw [quadraticAlgebra_u1_mul_omega_pow_im hy m] at h_abs
  have h_mul : |lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) (2 * m + 1)| = 1 := by
    simpa [abs_mul, abs_pow] using h_abs
  rcases abs_eq (by decide : (0 : ℤ) ≤ 1) |>.mp h_mul with h1 | h1 <;> simp [h1]

/-- Active non-vacuity witness for `PaperLib.Nat.lehmerSeqInt_natAbs_eq_one_of_goormaghtigh_three`
at the sporadic solution `(x, y, m, n) = (5, 2, 3, 5)` (`X' = -11`, `m = 2`). -/
private theorem lehmerSeqInt_natAbs_eq_one_of_goormaghtigh_three_witness :
    Odd (-11 : ℤ) ∧
      ((2 : ℤ) - 1) * (-11 : ℤ) ^ 2 + (3 * (2 : ℤ) + 1) = 4 * (2 : ℤ) ^ (2 * 2 + 1) ∧
      2 * (2 : ℤ) ^ 3 ∣ (-11 : ℤ) - (2 * (2 : ℤ) + 1) ∧
      (lehmerSeqInt ((2 : ℤ) - 1) (2 : ℤ) (2 * 2 + 1)).natAbs = 1 := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact lehmerSeqInt_natAbs_eq_one_of_goormaghtigh_three (X' := -11) (by decide) (by decide)
    (by decide) (by decide)

/-! ### 4. Polynomial Evaluations and Eliminations for `m ∈ {3, 4, 5}` -/

/-- Closed-form polynomial evaluation `lehmerSeqInt (y - 1) y 5 = -(y ^ 2) + y + 1`. -/
theorem lehmerSeqInt_goormaghtigh_five (y : ℤ) :
    lehmerSeqInt (y - 1) y 5 = -(y ^ 2) + y + 1 := by
  rw [show (5 : ℕ) = 3 + 2 by rfl, lehmerSeqInt_add_two_of_odd _ _ (by decide : Odd 3),
    lehmerSeqInt_four, lehmerSeqInt_three]
  ring

/-- Closed-form polynomial evaluation `lehmerSeqInt (y - 1) y 7 = y ^ 3 + y ^ 2 - 2 * y - 1`. -/
theorem lehmerSeqInt_goormaghtigh_seven (y : ℤ) :
    lehmerSeqInt (y - 1) y 7 = y ^ 3 + y ^ 2 - 2 * y - 1 := by
  have h6 : lehmerSeqInt (y - 1) y 6 = 2 * y + 1 := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, lehmerSeqInt_add_two_of_even _ _ (by decide : Even 4),
      lehmerSeqInt_goormaghtigh_five, lehmerSeqInt_four]
    ring
  rw [show (7 : ℕ) = 5 + 2 by rfl, lehmerSeqInt_add_two_of_odd _ _ (by decide : Odd 5), h6,
    lehmerSeqInt_goormaghtigh_five]
  ring

/-- Closed-form polynomial evaluation `lehmerSeqInt (y - 1) y 9 = -(3 * y ^ 3) + 3 * y + 1`. -/
theorem lehmerSeqInt_goormaghtigh_nine (y : ℤ) :
    lehmerSeqInt (y - 1) y 9 = -(3 * y ^ 3) + 3 * y + 1 := by
  have h6 : lehmerSeqInt (y - 1) y 6 = 2 * y + 1 := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, lehmerSeqInt_add_two_of_even _ _ (by decide : Even 4),
      lehmerSeqInt_goormaghtigh_five, lehmerSeqInt_four]
    ring
  have h8 : lehmerSeqInt (y - 1) y 8 = y ^ 3 - y ^ 2 - 3 * y - 1 := by
    rw [show (8 : ℕ) = 6 + 2 by rfl, lehmerSeqInt_add_two_of_even _ _ (by decide : Even 6),
      lehmerSeqInt_goormaghtigh_seven, h6]
    ring
  rw [show (9 : ℕ) = 7 + 2 by rfl, lehmerSeqInt_add_two_of_odd _ _ (by decide : Odd 7), h8,
    lehmerSeqInt_goormaghtigh_seven]
  ring

/-- Closed-form polynomial evaluation
`lehmerSeqInt (y - 1) y 11 = -(y ^ 5) + 2 * y ^ 4 + 5 * y ^ 3 - 2 * y ^ 2 - 4 * y - 1`. -/
theorem lehmerSeqInt_goormaghtigh_eleven (y : ℤ) :
    lehmerSeqInt (y - 1) y 11 =
      -(y ^ 5) + 2 * y ^ 4 + 5 * y ^ 3 - 2 * y ^ 2 - 4 * y - 1 := by
  have h6 : lehmerSeqInt (y - 1) y 6 = 2 * y + 1 := by
    rw [show (6 : ℕ) = 4 + 2 by rfl, lehmerSeqInt_add_two_of_even _ _ (by decide : Even 4),
      lehmerSeqInt_goormaghtigh_five, lehmerSeqInt_four]
    ring
  have h8 : lehmerSeqInt (y - 1) y 8 = y ^ 3 - y ^ 2 - 3 * y - 1 := by
    rw [show (8 : ℕ) = 6 + 2 by rfl, lehmerSeqInt_add_two_of_even _ _ (by decide : Even 6),
      lehmerSeqInt_goormaghtigh_seven, h6]
    ring
  have h10 : lehmerSeqInt (y - 1) y 10 = -(y ^ 4) - 2 * y ^ 3 + 3 * y ^ 2 + 4 * y + 1 := by
    rw [show (10 : ℕ) = 8 + 2 by rfl, lehmerSeqInt_add_two_of_even _ _ (by decide : Even 8),
      lehmerSeqInt_goormaghtigh_nine, h8]
    ring
  rw [show (11 : ℕ) = 9 + 2 by rfl, lehmerSeqInt_add_two_of_odd _ _ (by decide : Odd 9), h10,
    lehmerSeqInt_goormaghtigh_nine]
  ring

/-- For every `y ≥ 3`, `|(lehmerSeqInt (y - 1) y 5)| ≠ 1`. -/
theorem lehmerSeqInt_goormaghtigh_five_natAbs_ne_one {y : ℕ} (hy : 3 ≤ y) :
    (lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) 5).natAbs ≠ 1 := by
  rw [lehmerSeqInt_goormaghtigh_five]
  have hy_int : (3 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
  have hlt : -((y : ℤ) ^ 2) + (y : ℤ) + 1 < -1 := by nlinarith
  omega

/-- For every `y ≥ 2`, `|(lehmerSeqInt (y - 1) y 7)| ≠ 1`. -/
theorem lehmerSeqInt_goormaghtigh_seven_natAbs_ne_one {y : ℕ} (hy : 2 ≤ y) :
    (lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) 7).natAbs ≠ 1 := by
  rw [lehmerSeqInt_goormaghtigh_seven]
  have hy_int : (2 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
  have hgt : 1 < (y : ℤ) ^ 3 + (y : ℤ) ^ 2 - 2 * (y : ℤ) - 1 := by nlinarith
  omega

/-- For every `y ≥ 2`, `|(lehmerSeqInt (y - 1) y 9)| ≠ 1`. -/
theorem lehmerSeqInt_goormaghtigh_nine_natAbs_ne_one {y : ℕ} (hy : 2 ≤ y) :
    (lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) 9).natAbs ≠ 1 := by
  rw [lehmerSeqInt_goormaghtigh_nine]
  have hy_int : (2 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy
  have hy2 : (4 : ℤ) ≤ (y : ℤ) ^ 2 := by nlinarith
  have hlt : -(3 * (y : ℤ) ^ 3) + 3 * (y : ℤ) + 1 < -1 := by nlinarith
  omega

/-- For every `y ≥ 2`, `|(lehmerSeqInt (y - 1) y 11)| ≠ 1`. -/
theorem lehmerSeqInt_goormaghtigh_eleven_natAbs_ne_one {y : ℕ} (hy : 2 ≤ y) :
    (lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) 11).natAbs ≠ 1 := by
  rw [lehmerSeqInt_goormaghtigh_eleven]
  rcases eq_or_lt_of_le hy with rfl | hy3
  · norm_num
  · have hy3' : 3 ≤ y := hy3
    rcases eq_or_lt_of_le hy3' with rfl | hy4
    · norm_num
    · have hy4_int : (4 : ℤ) ≤ (y : ℤ) := by exact_mod_cast hy4
      have hquad : 3 ≤ (y : ℤ) ^ 2 - 2 * (y : ℤ) - 5 := by nlinarith
      have hcub : 64 ≤ (y : ℤ) ^ 3 := by nlinarith
      have hprod : 192 ≤ (y : ℤ) ^ 3 * ((y : ℤ) ^ 2 - 2 * (y : ℤ) - 5) := by nlinarith
      have hlow : 0 ≤ 2 * (y : ℤ) ^ 2 + 4 * (y : ℤ) := by nlinarith
      have hid : -((y : ℤ) ^ 5) + 2 * (y : ℤ) ^ 4 + 5 * (y : ℤ) ^ 3 -
          2 * (y : ℤ) ^ 2 - 4 * (y : ℤ) - 1 =
          -((y : ℤ) ^ 3 * ((y : ℤ) ^ 2 - 2 * (y : ℤ) - 5) +
            (2 * (y : ℤ) ^ 2 + 4 * (y : ℤ) + 1)) := by ring
      rw [hid]
      omega

/-- Unified exclusion for `m ∈ {3, 4, 5}`: whenever `2 ≤ y` and `3 ≤ m ≤ 5`,
`(lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) (2 * m + 1)).natAbs ≠ 1`. -/
theorem lehmerSeqInt_natAbs_ne_one_of_le_five {y m : ℕ} (hy : 2 ≤ y)
    (hm3 : 3 ≤ m) (hm5 : m ≤ 5) :
    (lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) (2 * m + 1)).natAbs ≠ 1 := by
  interval_cases m
  · exact lehmerSeqInt_goormaghtigh_seven_natAbs_ne_one hy
  · exact lehmerSeqInt_goormaghtigh_nine_natAbs_ne_one hy
  · exact lehmerSeqInt_goormaghtigh_eleven_natAbs_ne_one hy

/-- Sporadic `y = 2` boundary witness at `m = 2`: `|(lehmerSeqInt (2 - 1) 2 5)| = 1`. -/
theorem lehmerSeqInt_goormaghtigh_two_five :
    (lehmerSeqInt ((2 : ℤ) - 1) (2 : ℤ) 5).natAbs = 1 := by
  rw [lehmerSeqInt_goormaghtigh_five]
  decide

/-- Sporadic `y = 2` boundary witness at `m = 6`: `|(lehmerSeqInt (2 - 1) 2 13)| = 1`. -/
theorem lehmerSeqInt_goormaghtigh_two_thirteen :
    (lehmerSeqInt ((2 : ℤ) - 1) (2 : ℤ) 13).natAbs = 1 := by
  decide

/-! ### 5. Uniform exclusion of unit terms for `y ≥ 3` -/

namespace GoormaghtighLift

open Finset

variable {R : Type*} [Ring R]

/- First, a lifting argument in an arbitrary ring.
Write Sₙ(A) = 1 + A + ⋯ + A^(n-1). For A = 1 + thD, expansion through first order
shows S_d(A) = d(1 + tW) whenever d divides t and d divides h * choose(d, 2).
Taking d = gcd(t, n) then reduces a vanishing linear observation of Sₙ(A) to
one of S_(n/d)(A^d), with the same observation modulo t. -/
private lemma block_sum (A : R) (d n : ℕ) :
    ∑ i ∈ range (d * n), A ^ i =
      (∑ i ∈ range n, (A ^ d) ^ i) * ∑ i ∈ range d, A ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ, add_mul, ← pow_mul]
    simp only [pow_add, mul_sum]

private lemma expand_sum (A D : R) (s : ℕ) (h : A = 1 + s • D) (n : ℕ) :
    ∃ W : R, ∑ i ∈ range n, A ^ i =
      n • (1 : R) + s • ((n.choose 2) • D + s • W) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨W, hW⟩ := ih
    refine ⟨W + D * ((n.choose 2) • D + s • W), ?_⟩
    rw [geom_sum_succ, hW, h, add_mul, one_mul, smul_mul_assoc, mul_add D, mul_smul_comm,
      mul_one, Nat.choose_succ_succ' n 1, Nat.choose_one_right]
    simp only [Nat.reduceAdd, add_smul, smul_add, one_smul, mul_smul_comm, mul_add]
    abel

private lemma block_near (A D : R) (t h d : ℕ) (ha : A = 1 + (t * h) • D)
    (hd : d ∣ t) (hc : d ∣ h * d.choose 2) :
    ∃ W : R, (∑ i ∈ range d, A ^ i) = d • ((1 : R) + t • W) := by
  obtain ⟨V, hV⟩ := expand_sum A D (t * h) ha d
  obtain ⟨c, hc⟩ := hc
  obtain ⟨b, hb⟩ := hd
  refine ⟨c • D + h • ((b * h) • V), ?_⟩
  rw [hV, mul_smul t h, smul_add h, ← mul_smul h (d.choose 2), hc, mul_smul d c, hb]
  rw [Nat.mul_assoc d b h, mul_smul d (b * h), smul_comm h d, ← smul_add d,
    smul_comm (d * b) d, smul_add d (1 : R)]

private lemma divide_block (A D : R) (t h : ℕ) (ha : A = 1 + (t * h) • D)
    (hc : ∀ d : ℕ, d ∣ t → d ∣ h * d.choose 2)
    (n : ℕ) (hn : 0 < n) (φ : R →+ ℤ)
    (hz : φ (∑ i ∈ range n, A ^ i) = 0) : (t : ℤ) ∣ φ 1 := by
  induction n using Nat.strong_induction_on generalizing A D φ
  · rename_i n ih
    by_cases hcop : t.Coprime n
    · obtain ⟨W, hW⟩ := expand_sum A D (t * h) ha n
      rw [hW, mul_smul t h, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul] at hz
      have hdiv : (t : ℤ) ∣ (n : ℤ) * φ 1 := by
        rw [eq_neg_of_add_eq_zero_left hz]
        exact dvd_neg.mpr (dvd_mul_right _ _)
      apply Int.natCast_dvd.mpr
      exact hcop.dvd_of_dvd_mul_left (by simpa [Int.natAbs_mul] using Int.natCast_dvd.mp hdiv)
    let d := Nat.gcd t n
    have hdt := Nat.gcd_dvd_left t n
    have hdn := Nat.gcd_dvd_right t n
    have hd : 1 < d := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(Nat.gcd_pos_of_pos_right t hn).ne', fun he ↦ hcop (Nat.coprime_iff_gcd_eq_one.mpr he)⟩
    obtain ⟨m, he⟩ : ∃ m, n = d * m := hdn
    have hm : 0 < m := Nat.pos_of_ne_zero (fun h0 ↦ by simp [h0] at he; omega)
    have hmn : m < n := by
      rw [he]
      exact (one_mul m).symm.trans_lt (Nat.mul_lt_mul_of_pos_right hd hm)
    obtain ⟨W, hW⟩ := block_near A D t h d ha hdt (hc d hdt)
    let ψ : R →+ ℤ :=
      { toFun := fun z ↦ φ (z * (1 + t • W))
        map_zero' := by simp
        map_add' := by intros; simp [add_mul] }
    have hzero : ψ (∑ i ∈ range m, (A ^ d) ^ i) = 0 := by
      rw [he, block_sum, hW, mul_smul_comm, map_nsmul, nsmul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (by exact_mod_cast (show d ≠ 0 by omega))
    have hp : A ^ d = 1 + (t * h) • ((∑ i ∈ range d, A ^ i) * D) := by
      rw [← mul_smul_comm, show (t * h) • D = A - 1 by rw [ha]; abel, geom_sum_mul]
      abel
    have hrec := ih m hmn _ _ hp hm ψ hzero
    change (t : ℤ) ∣ φ (1 * (1 + t • W)) at hrec
    rw [one_mul, map_add, map_nsmul, nsmul_eq_mul] at hrec
    exact (dvd_add_left (dvd_mul_right (t : ℤ) (φ W))).mp hrec

/- Negating alternate terms of the odd subsequence gives the companion recurrence
v₀ = v₁ = 1, v_(m+2) = (y+1)v_(m+1) - y²v_m. Modulo y, a unit must be +1,
and modulo y + 1 it must have index 0 or 1 modulo 4. -/
private def v (y : ℤ) (m : ℕ) : ℤ := (-1) ^ m * lehmerSeqInt (y - 1) y (2 * m + 1)

private lemma v_zero (y : ℤ) : v y 0 = 1 := by simp [v]

private lemma v_one (y : ℤ) : v y 1 = 1 := by
  norm_num [v]

private lemma v_add_two {y : ℕ} (hy : 3 ≤ y) (m : ℕ) :
    v y (m + 2) = ((y : ℤ) + 1) * v y (m + 1) - (y : ℤ) ^ 2 * v y m := by
  have h := @IsLehmerPair.lehmerSeqInt_add_four (goormaghtighLehmerZeta y)
    (goormaghtighLehmerEta y) ((y : ℤ) - 1) (y : ℤ)
    (isLehmerPair_goormaghtighLehmer (by omega : 2 ≤ y)) (2 * m + 1)
  unfold v
  rw [show 2 * (m + 2) + 1 = 2 * m + 1 + 4 by omega,
    show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by omega, h,
    pow_succ (-1 : ℤ) (m + 1), pow_succ (-1 : ℤ) m]
  ring

private lemma v_one_mod {y : ℕ} (hy : 3 ≤ y) (m : ℕ) : v y m ≡ 1 [ZMOD y] := by
  induction m using Nat.twoStepInduction with
  | zero => rw [v_zero]
  | one => rw [v_one]
  | more m _ ih =>
    have hz : (y : ℤ) ≡ 0 [ZMOD y] := Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
    rw [v_add_two hy]
    simpa using (((hz.add (Int.ModEq.refl 1)).mul ih).sub
      ((hz.pow 2).mul (Int.ModEq.refl (v y m))))

private lemma v_neg_mod {y : ℕ} (hy : 3 ≤ y) (m : ℕ) :
    v y (m + 2) ≡ -v y m [ZMOD (y : ℤ) + 1] := by
  have hz : (y : ℤ) + 1 ≡ 0 [ZMOD (y : ℤ) + 1] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hs : (y : ℤ) ≡ -1 [ZMOD (y : ℤ) + 1] := Int.modEq_iff_dvd.mpr ⟨-1, by ring⟩
  rw [v_add_two hy]
  simpa using ((hz.mul (Int.ModEq.refl (v y (m + 1)))).sub
    ((hs.pow 2).mul (Int.ModEq.refl (v y m))))

private lemma v_four_mod {y : ℕ} (hy : 3 ≤ y) (k r : ℕ) :
    v y (4 * k + r) ≡ v y r [ZMOD (y : ℤ) + 1] := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 4 * (k + 1) + r = 4 * k + r + 2 + 2 by omega]
    have h := (v_neg_mod hy (4 * k + r + 2)).trans (v_neg_mod hy (4 * k + r)).neg
    rw [neg_neg] at h
    exact h.trans ih

/- If P ≡ -1 modulo t then P² ≡ 1 modulo t. When t is even the factor P - 1
also contributes a factor of 2, exactly what the binomial coefficient needs. -/
private lemma square_near (P E : R) (t : ℕ) (hp : P + 1 = t • E) :
    ∃ (h : ℕ) (D : R), P ^ 2 = 1 + (t * h) • D ∧ (∀ d : ℕ, d ∣ t → d ∣ h * d.choose 2) := by
  have hs : P ^ 2 = 1 + t • (E * (P - 1)) := by
    rw [← smul_mul_assoc, ← hp, add_mul, mul_sub, one_mul, mul_one, pow_two]
    abel
  rcases Nat.even_or_odd t with ht | ht
  · obtain ⟨b, hb⟩ := ht
    have h₂ : P - 1 = 2 • (b • E - 1) := by
      rw [two_smul, sub_add_sub_comm, ← add_smul, ← hb, ← hp]
      abel
    refine ⟨2, E * (b • E - 1), ?_, ?_⟩
    · rw [hs, h₂, mul_smul_comm, mul_smul]
    · intro d _
      have hC := Nat.choose_succ_right_eq d 1
      rw [Nat.choose_one_right] at hC
      exact ⟨d - 1, by rw [Nat.mul_comm]; exact hC⟩
  · refine ⟨1, E * (P - 1), by simpa using hs, ?_⟩
    rintro d ⟨b, hb⟩
    rw [hb] at ht
    obtain ⟨k, hk⟩ := Nat.Odd.of_mul_left ht
    refine ⟨k, ?_⟩
    have hC := Nat.choose_succ_right_eq d 1
    rw [Nat.choose_one_right, show d - 1 = 2 * k by omega, ← Nat.mul_assoc, Nat.mul_comm d 2,
      Nat.mul_assoc] at hC
    rw [one_mul, ← Nat.mul_left_cancel_iff (by decide : 0 < 2), Nat.mul_comm 2 (d.choose 2)]
    exact hC

private abbrev PairEnd := Module.End ℤ (ℤ × ℤ)

private def mat (a b c d : ℤ) : PairEnd where
  toFun x := (a * x.1 + b * x.2, c * x.1 + d * x.2)
  map_add' := by intros; ext <;> simp <;> ring
  map_smul' := by intros; ext <;> simp <;> ring

private def companion (y : ℤ) : PairEnd := mat (y + 1) (-(y ^ 2)) 1 0

private lemma companion_apply {y : ℕ} (hy : 3 ≤ y) (m : ℕ) :
    (companion y ^ m) (1, 1) = (v y (m + 1), v y m) := by
  induction m with
  | zero => simp [v_zero, v_one]
  | succ m ih =>
    rw [_root_.pow_succ']
    change companion y ((companion y ^ m) (1, 1)) = _
    rw [ih, v_add_two hy]
    simp [companion, mat, sub_eq_add_neg]

private lemma companion_near (y : ℕ) :
    ∃ (h : ℕ) (D : PairEnd), companion y ^ 4 = 1 + ((y + 1) * h) • D ∧
      (∀ d : ℕ, d ∣ y + 1 → d ∣ h * d.choose 2) := by
  rw [show 4 = 2 * 2 by rfl, pow_mul]
  apply square_near _ (mat 2 (-((y : ℤ) ^ 2)) 1 (1 - (y : ℤ)))
  apply LinearMap.ext
  intro x
  apply Prod.ext <;> simp [pow_two, companion, mat, nsmul_eq_mul] <;> ring

private def residual (y : ℤ) : ℤ × ℤ := (y ^ 2 - 2 * y - 4, -3)

private lemma companion_residual (y : ℤ) :
    (companion y ^ 4 - 1 : PairEnd) (1, 1) = (y * (y - 1) * (y + 1)) • residual y := by
  rw [show 4 = 2 * 2 by rfl, pow_mul, pow_two, pow_two]
  ext <;> simp [companion, mat, residual] <;> ring

/- For the companion matrix A, put B = A⁴. The difference after 4k steps is
Sₖ(B)(B - 1)(1, 1). Remove the nonzero common scalar y(y-1)(y+1); if a coordinate
vanishes, the lifting argument forces that coordinate of the residual vector
to vanish modulo y + 1. But its coordinates are congruent to -1 and -3. -/
private lemma residual_dvd {y k : ℕ} (hy : 3 ≤ y) (hk : 0 < k) (π : ℤ × ℤ →+ ℤ)
    (he : π (v y (4 * k + 1), v y (4 * k)) = π (1, 1)) :
    (y : ℤ) + 1 ∣ π (residual y) := by
  obtain ⟨h, D, hD, hc⟩ := companion_near y
  let φ : PairEnd →+ ℤ :=
    { toFun := fun M ↦ π (M (residual y))
      map_zero' := by simp
      map_add' := by intros; simp }
  have hz : φ (∑ i ∈ range k, (companion y ^ 4) ^ i) = 0 := by
    let M : PairEnd := ∑ i ∈ range k, (companion y ^ 4) ^ i
    have hzero : π ((M * (companion y ^ 4 - 1) : PairEnd) (1, 1)) = 0 := by
      unfold M
      rw [geom_sum_mul, ← pow_mul, LinearMap.sub_apply, companion_apply hy, map_sub, he]
      exact sub_self _
    change π (M ((companion y ^ 4 - 1 : PairEnd) (1, 1))) = 0 at hzero
    rw [companion_residual, map_smul, map_zsmul, zsmul_eq_mul, Int.cast_id] at hzero
    have hne : (y : ℤ) * (y - 1) * (y + 1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by omega) (by omega)) (by omega)
    exact (mul_eq_zero.mp hzero).resolve_left hne
  simpa [φ] using divide_block _ _ _ _ hD hc k hk φ hz

private lemma v_ne_one {y m : ℕ} (hy : 3 ≤ y) (hm : 2 ≤ m) : v y m ≠ 1 := by
  intro h
  let k := m / 4
  have hn : ¬ (1 : ℤ) ≡ -1 [ZMOD (y : ℤ) + 1] := by
    intro he
    have ht : (y : ℤ) + 1 ∣ 2 := by
      simpa using Int.modEq_iff_dvd.mp he.symm
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) ht
    omega
  rcases (show m = 4 * k ∨ m = 4 * k + 1 ∨ m = 4 * k + 2 ∨ m = 4 * k + 3 by
    dsimp [k]; omega) with h0 | h1 | h2 | h3
  · have ht : (y : ℤ) + 1 ∣ -3 :=
      residual_dvd hy (show 0 < k by omega) (AddMonoidHom.snd ℤ ℤ) (by simpa [h0] using h)
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 3) (dvd_neg.mp ht)
    omega
  · have ht : (y : ℤ) + 1 ∣ (y : ℤ) ^ 2 - 2 * y - 4 :=
      residual_dvd hy (show 0 < k by omega) (AddMonoidHom.fst ℤ ℤ) (by simpa [h1] using h)
    have ht' : (y : ℤ) + 1 ∣ 1 := by
      have hd := dvd_sub (dvd_mul_right ((y : ℤ) + 1) (y - 3)) ht
      rwa [show ((y : ℤ) + 1) * (y - 3) - (y ^ 2 - 2 * y - 4) = 1 by ring] at hd
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) ht'
    omega
  · have hh := (v_four_mod hy k 2).trans (v_neg_mod hy 0)
    rw [← h2, h, v_zero] at hh
    exact hn hh
  · have hh := (v_four_mod hy k 3).trans (v_neg_mod hy 1)
    rw [← h3, h, v_one] at hh
    exact hn hh

end GoormaghtighLift

/-- For the Goormaghtigh parameters with `y ≥ 3`, no odd-index Lehmer number starting
at index five is a unit. The exceptional base `y = 2` has units at indices five and thirteen. -/
theorem lehmerSeqInt_goormaghtigh_natAbs_ne_one {y m : ℕ} (hy : 3 ≤ y) (hm : 2 ≤ m) :
    (lehmerSeqInt ((y : ℤ) - 1) (y : ℤ) (2 * m + 1)).natAbs ≠ 1 := by
  intro hu
  have ha : (GoormaghtighLift.v y m).natAbs = 1 := by
    simp [GoormaghtighLift.v, Int.natAbs_mul, Int.natAbs_pow, hu]
  rcases Int.natAbs_eq_iff.mp ha with h | h
  · exact GoormaghtighLift.v_ne_one hy hm h
  · have hh := Int.modEq_iff_dvd.mp (GoormaghtighLift.v_one_mod hy m)
    rw [h] at hh
    have ht : (y : ℤ) ∣ 2 := by simpa using hh
    have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) ht
    omega

end PaperLib.Nat

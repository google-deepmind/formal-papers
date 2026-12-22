module

public import PaperLib.NumberTheory.QuadraticForm.PartialDualLattice
public import TauCeti.LinearAlgebra.IntegralLattice.PosDef.RepresentationNumber
public import TauCeti.NumberTheory.IntegralLattice.Genus

import TauCeti.LinearAlgebra.BilinearForm.Diagonalization
import TauCeti.LinearAlgebra.IntegralLattice.PosDef.Classes
import TauCeti.LinearAlgebra.IntegralLattice.StandardCoordinates
import TauCeti.LinearAlgebra.QuadraticForm.Real
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic
import TauCeti.NumberTheory.LocalField.QuadraticForm.PadicTwo

/-!
# Integral Ternary Quadratic Forms

Classical integral ternary quadratic forms
`f(x, y, z) = a x^2 + b y^2 + c z^2 + r y z + s x z + t x y` bridged to
`TauCeti.IntegralLattice (Fin 3 → ℚ)`: evaluations over `ℤ`, `ℚ`, `ℝ`, `ℚ_[p]`,
Gram matrix `gramMatrix f`, primitivity, discriminant, cofactors, divisor, level, Layer 2 bridge
(`toIntegralLattice`), Sylvester's criterion (`IsPosDef`), representation counts (`reprCount`),
`GL_3(ℤ)`-equivalence (`Equiv`), automorphs (`Aut`), genus (`SameGenus`), local isotropy
(`IsIsotropicAt`), finiteness of `GenusClassSet N d S`, and `sum_three_squares_witness`.

## Main declarations

* `TernaryIntegral.TernaryForm`, `TernaryIntegral.TernaryForm.eval`,
  `TernaryIntegral.TernaryForm.evalRat`, `TernaryIntegral.TernaryForm.evalReal`,
  `TernaryIntegral.TernaryForm.evalPadic`, `TernaryIntegral.TernaryForm.gramMatrix`,
  `TernaryIntegral.TernaryForm.IsPrimitive`, `TernaryIntegral.TernaryForm.discriminant`,
  `TernaryIntegral.TernaryForm.divisor`, `TernaryIntegral.TernaryForm.level`.
* `TernaryIntegral.TernaryForm.toIntegralLattice`,
  `TernaryIntegral.TernaryForm.isEven_toIntegralLattice`,
  `TernaryIntegral.TernaryForm.toIntegralLattice_norm_carrier`,
  `TernaryIntegral.TernaryForm.toIntegralLattice_level`.
* `TernaryIntegral.TernaryForm.IsPosDef`, `TernaryIntegral.TernaryForm.isPosDef_iff_sylvester`,
  `TernaryIntegral.TernaryForm.isPosDef_iff_toIntegralLattice`,
  `TernaryIntegral.TernaryForm.reprCount`, `TernaryIntegral.TernaryForm.IsPosDef.finite_reprSet`.
* `TernaryIntegral.TernaryForm.Equiv`, `TernaryIntegral.TernaryForm.equiv_iff_nonempty_isometry`,
  `TernaryIntegral.TernaryForm.Aut`, `TernaryIntegral.TernaryForm.IsPosDef.finite_aut`.
* `TernaryIntegral.TernaryForm.SameGenus`,
  `TernaryIntegral.TernaryForm.sameGenus_iff_toIntegralLattice`,
  `TernaryIntegral.TernaryForm.IsIsotropicAt`,
  `TernaryIntegral.TernaryForm.SameGenus.isIsotropicAt_iff`,
  `TernaryIntegral.GenusClassSet`, `TernaryIntegral.finite_genusClassSet`.
* `TernaryIntegral.sumThreeSquaresForm`, `TernaryIntegral.sum_three_squares_witness`.

## References

* Yichuan Cao, Dakai Guo, Ruichen Qiu, Ruyong Feng, Xiao-Shan Gao, *Every Nonnegative Integer Is
  a Sum of a Triangular, a Pentagonal, and a Heptagonal Number*, arXiv:2606.26035 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Matrix Module TensorProduct
open scoped Matrix

namespace TernaryIntegral

/-- An integral ternary quadratic form
`f(x, y, z) = a x^2 + b y^2 + c z^2 + r y z + s x z + t x y`. -/
@[ext]
structure TernaryForm where
  /-- Coefficient of `x^2`. -/ a : ℤ
  /-- Coefficient of `y^2`. -/ b : ℤ
  /-- Coefficient of `z^2`. -/ c : ℤ
  /-- Coefficient of `y z`. -/ r : ℤ
  /-- Coefficient of `x z`. -/ s : ℤ
  /-- Coefficient of `x y`. -/ t : ℤ
  deriving DecidableEq

namespace TernaryForm

/-! ### 1. Evaluation, Gram matrix, primitivity, discriminant, divisor, and level -/

/-- Evaluation of a ternary quadratic form over any commutative ring `R`. -/
def evalOver {R : Type*} [CommRing R] (f : TernaryForm) (v : Fin 3 → R) : R :=
  f.a * v 0 ^ 2 + f.b * v 1 ^ 2 + f.c * v 2 ^ 2 +
    f.r * v 1 * v 2 + f.s * v 0 * v 2 + f.t * v 0 * v 1

/-- Evaluation of a ternary quadratic form over `ℤ`. -/
def eval (f : TernaryForm) (v : Fin 3 → ℤ) : ℤ := f.evalOver v

@[simp, grind =] theorem eval_apply (f : TernaryForm) (v : Fin 3 → ℤ) : f.eval v =
    f.a * v 0 ^ 2 + f.b * v 1 ^ 2 + f.c * v 2 ^ 2 +
      f.r * v 1 * v 2 + f.s * v 0 * v 2 + f.t * v 0 * v 1 := rfl

/-- Evaluation of a ternary quadratic form over `ℚ`. -/
def evalRat (f : TernaryForm) (v : Fin 3 → ℚ) : ℚ := f.evalOver v

@[simp, grind =] theorem evalRat_apply (f : TernaryForm) (v : Fin 3 → ℚ) : f.evalRat v =
    f.a * v 0 ^ 2 + f.b * v 1 ^ 2 + f.c * v 2 ^ 2 +
      f.r * v 1 * v 2 + f.s * v 0 * v 2 + f.t * v 0 * v 1 := rfl

/-- Evaluation of a ternary quadratic form over `ℝ`. -/
def evalReal (f : TernaryForm) (v : Fin 3 → ℝ) : ℝ := f.evalOver v

@[simp, grind =] theorem evalReal_apply (f : TernaryForm) (v : Fin 3 → ℝ) : f.evalReal v =
    f.a * v 0 ^ 2 + f.b * v 1 ^ 2 + f.c * v 2 ^ 2 +
      f.r * v 1 * v 2 + f.s * v 0 * v 2 + f.t * v 0 * v 1 := rfl

/-- Evaluation of a ternary quadratic form over `ℚ_[p]`. -/
noncomputable def evalPadic (f : TernaryForm) (p : ℕ) [Fact p.Prime] (v : Fin 3 → ℚ_[p]) :
    ℚ_[p] := f.evalOver v

@[simp, grind =] theorem evalPadic_apply (f : TernaryForm) (p : ℕ) [Fact p.Prime]
    (v : Fin 3 → ℚ_[p]) : f.evalPadic p v = f.a * v 0 ^ 2 + f.b * v 1 ^ 2 + f.c * v 2 ^ 2 +
      f.r * v 1 * v 2 + f.s * v 0 * v 2 + f.t * v 0 * v 1 := rfl

/-- Ring homomorphisms commute with `TernaryForm.evalOver`. -/
theorem evalOver_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (f : TernaryForm) (v : Fin 3 → R) : f.evalOver (φ ∘ v) = φ (f.evalOver v) := by
  simp only [evalOver, Function.comp_apply, map_add, map_mul, map_pow, map_intCast]

/-- Scaling a vector scales `evalOver` quadratically. -/
theorem evalOver_smul {R : Type*} [CommRing R] (f : TernaryForm) (k : R) (v : Fin 3 → R) :
    f.evalOver (k • v) = k ^ 2 * f.evalOver v := by
  simp only [evalOver, Pi.smul_apply, smul_eq_mul]; ring

/-- The symmetric integral Gram matrix `M_f` of `f` satisfying `2 f(v) = v ⬝ᵥ M_f *ᵥ v`. -/
def gramMatrix (f : TernaryForm) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 2 * f.a | 0, 1 => f.t | 0, 2 => f.s
    | 1, 0 => f.t | 1, 1 => 2 * f.b | 1, 2 => f.r
    | 2, 0 => f.s | 2, 1 => f.r | 2, 2 => 2 * f.c

@[simp, grind =] theorem gramMatrix_apply (f : TernaryForm) (i j : Fin 3) :
    f.gramMatrix i j = match i, j with
      | 0, 0 => 2 * f.a | 0, 1 => f.t | 0, 2 => f.s
      | 1, 0 => f.t | 1, 1 => 2 * f.b | 1, 2 => f.r
      | 2, 0 => f.s | 2, 1 => f.r | 2, 2 => 2 * f.c := rfl

/-- The Gram matrix `f.gramMatrix` is symmetric. -/
theorem gramMatrix_isSymm (f : TernaryForm) : f.gramMatrix.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Diagonal entries of `f.gramMatrix` are even. -/
theorem even_gramMatrix_diag (f : TernaryForm) (i : Fin 3) : Even (f.gramMatrix i i) := by
  fin_cases i <;> simp [gramMatrix_apply]

/-- Over a ring `R`, `2 * f.evalOver v = v ⬝ᵥ (f.gramMatrix.map Int.cast) *ᵥ v`. -/
theorem two_mul_evalOver {R : Type*} [CommRing R] (f : TernaryForm) (v : Fin 3 → R) :
    2 * f.evalOver v = v ⬝ᵥ (f.gramMatrix.map (Int.cast : ℤ → R)) *ᵥ v := by
  simp only [evalOver, dotProduct, mulVec, Fin.sum_univ_three, Matrix.map_apply, gramMatrix_apply]
  push_cast; ring

/-- Over `ℤ`, `2 * f.eval v = v ⬝ᵥ f.gramMatrix *ᵥ v`. -/
theorem two_mul_eval (f : TernaryForm) (v : Fin 3 → ℤ) :
    2 * f.eval v = v ⬝ᵥ f.gramMatrix *ᵥ v := by
  simpa only [eval, show f.gramMatrix.map (Int.cast : ℤ → ℤ) = f.gramMatrix by ext; simp]
    using f.two_mul_evalOver v

/-- Over `ℚ`, `2 * f.evalRat v = v ⬝ᵥ (f.gramMatrix.map Int.cast) *ᵥ v`. -/
theorem two_mul_evalRat (f : TernaryForm) (v : Fin 3 → ℚ) :
    2 * f.evalRat v = v ⬝ᵥ (f.gramMatrix.map (Int.cast : ℤ → ℚ)) *ᵥ v := f.two_mul_evalOver v

/-- Over `ℝ`, `2 * f.evalReal v = v ⬝ᵥ (f.gramMatrix.map Int.cast) *ᵥ v`. -/
theorem two_mul_evalReal (f : TernaryForm) (v : Fin 3 → ℝ) :
    2 * f.evalReal v = v ⬝ᵥ (f.gramMatrix.map (Int.cast : ℤ → ℝ)) *ᵥ v := f.two_mul_evalOver v

/-- Over `ℚ_[p]`, `2 * f.evalPadic p v = v ⬝ᵥ (f.gramMatrix.map Int.cast) *ᵥ v`. -/
theorem two_mul_evalPadic (f : TernaryForm) (p : ℕ) [Fact p.Prime] (v : Fin 3 → ℚ_[p]) :
    2 * f.evalPadic p v = v ⬝ᵥ (f.gramMatrix.map (Int.cast : ℤ → ℚ_[p])) *ᵥ v :=
  f.two_mul_evalOver v

/-- A ternary form is primitive if the gcd of its six coefficients is `1`. -/
def IsPrimitive (f : TernaryForm) : Prop :=
  Int.gcd f.a (Int.gcd f.b (Int.gcd f.c (Int.gcd f.r (Int.gcd f.s f.t)))) = 1

@[simp, grind =] theorem isPrimitive_iff {f : TernaryForm} : f.IsPrimitive ↔
    Int.gcd f.a (Int.gcd f.b (Int.gcd f.c (Int.gcd f.r (Int.gcd f.s f.t)))) = 1 := Iff.rfl

private theorem dvd_six_gcd_iff {a b c r s t : ℤ} {k : ℕ} :
    k ∣ Int.gcd a (Int.gcd b (Int.gcd c (Int.gcd r (Int.gcd s t)))) ↔
      (k : ℤ) ∣ a ∧ (k : ℤ) ∣ b ∧ (k : ℤ) ∣ c ∧ (k : ℤ) ∣ r ∧ (k : ℤ) ∣ s ∧ (k : ℤ) ∣ t := by
  have hg (x : ℤ) (y : ℕ) : Int.gcd x (y : ℤ) = x.natAbs.gcd y := by
    simp [Int.gcd, Int.natAbs_natCast]
  rw [hg, hg, hg, hg, Int.gcd]; simp only [Nat.dvd_gcd_iff, Int.natCast_dvd]

/-- Primitivity in terms of common integer divisors of the coefficients. -/
theorem isPrimitive_iff_forall_dvd_coeffs {f : TernaryForm} :
    f.IsPrimitive ↔ ∀ d : ℤ, d ∣ f.a → d ∣ f.b → d ∣ f.c →
      d ∣ f.r → d ∣ f.s → d ∣ f.t → IsUnit d := by
  rw [isPrimitive_iff]; refine ⟨fun h d ha hb hc hr hs ht ↦ ?_, fun h ↦ ?_⟩
  · have hn {x : ℤ} (hx : d ∣ x) : (d.natAbs : ℤ) ∣ x :=
      Int.natCast_dvd.mpr (Int.natAbs_dvd_natAbs.mpr hx)
    have hdvd := dvd_six_gcd_iff.mpr ⟨hn ha, hn hb, hn hc, hn hr, hn hs, hn ht⟩
    rw [h] at hdvd; exact Int.isUnit_iff_natAbs_eq.mpr (Nat.dvd_one.mp hdvd)
  · set g := Int.gcd f.a (Int.gcd f.b (Int.gcd f.c (Int.gcd f.r (Int.gcd f.s f.t))))
    obtain ⟨ha, hb, hc, hr, hs, ht⟩ := dvd_six_gcd_iff.mp (dvd_refl g)
    rcases Int.isUnit_iff.mp (h (g : ℤ) ha hb hc hr hs ht) with hg | hg <;> omega

/-- An integer `d` divides all six coefficients of `f` iff `d ∣ f.eval v` for all `v`. -/
theorem forall_eval_dvd_iff {f : TernaryForm} {d : ℤ} :
    (∀ v : Fin 3 → ℤ, d ∣ f.eval v) ↔
      d ∣ f.a ∧ d ∣ f.b ∧ d ∣ f.c ∧ d ∣ f.r ∧ d ∣ f.s ∧ d ∣ f.t := by
  refine ⟨fun hv ↦ ?_, fun ⟨ha, hb, hc, hr, hs, ht⟩ v ↦ ?_⟩
  · have ha : d ∣ f.a := by simpa [eval_apply] using hv ![1, 0, 0]
    have hb : d ∣ f.b := by simpa [eval_apply] using hv ![0, 1, 0]
    have hc : d ∣ f.c := by simpa [eval_apply] using hv ![0, 0, 1]
    exact ⟨ha, hb, hc,
      by convert dvd_sub (dvd_sub (hv ![0, 1, 1]) hb) hc using 1; simp [eval_apply]; ring,
      by convert dvd_sub (dvd_sub (hv ![1, 0, 1]) ha) hc using 1; simp [eval_apply]; ring,
      by convert dvd_sub (dvd_sub (hv ![1, 1, 0]) ha) hb using 1; simp [eval_apply]; ring⟩
  · rw [eval_apply]; have dm {x y : ℤ} (hx : d ∣ x) : d ∣ x * y := dvd_mul_of_dvd_left hx y
    exact dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dm ha) (dm hb)) (dm hc))
      (dm (dm hr))) (dm (dm hs))) (dm (dm ht))

/-- Primitivity characterized via divisibility of all values `f.eval v`. -/
theorem isPrimitive_iff_forall_eval_dvd {f : TernaryForm} :
    f.IsPrimitive ↔ ∀ d : ℤ, (∀ v : Fin 3 → ℤ, d ∣ f.eval v) → IsUnit d :=
  isPrimitive_iff_forall_dvd_coeffs.trans ⟨fun h d hd ↦
    let ⟨ha, hb, hc, hr, hs, ht⟩ := forall_eval_dvd_iff.mp hd; h d ha hb hc hr hs ht,
    fun h d ha hb hc hr hs ht ↦ h d (forall_eval_dvd_iff.mpr ⟨ha, hb, hc, hr, hs, ht⟩)⟩

/-- The discriminant `d_f = 4abc + rst - ar^2 - bs^2 - ct^2` of a ternary form `f`. -/
def discriminant (f : TernaryForm) : ℤ :=
  4 * f.a * f.b * f.c + f.r * f.s * f.t - f.a * f.r ^ 2 - f.b * f.s ^ 2 - f.c * f.t ^ 2

/-- The determinant of `f.gramMatrix` equals `2 * f.discriminant`. -/
theorem det_gramMatrix (f : TernaryForm) : f.gramMatrix.det = 2 * f.discriminant := by
  rw [Matrix.det_fin_three, discriminant]; simp only [gramMatrix_apply]; ring

/-- Cofactor `M₁₁`. -/ def cofactor11 (f : TernaryForm) : ℤ := 4 * f.b * f.c - f.r ^ 2

/-- Cofactor `M₂₂`. -/ def cofactor22 (f : TernaryForm) : ℤ := 4 * f.a * f.c - f.s ^ 2

/-- Cofactor `M₃₃`. -/ def cofactor33 (f : TernaryForm) : ℤ := 4 * f.a * f.b - f.t ^ 2

/-- Cofactor `M₂₃`. -/ def cofactor23 (f : TernaryForm) : ℤ := f.s * f.t - 2 * f.a * f.r

/-- Cofactor `M₁₃`. -/ def cofactor13 (f : TernaryForm) : ℤ := f.r * f.t - 2 * f.b * f.s

/-- Cofactor `M₁₂`. -/ def cofactor12 (f : TernaryForm) : ℤ := f.r * f.s - 2 * f.c * f.t

/-- The symmetric cofactor (adjugate) matrix of `f.gramMatrix`. -/
def cofactorMatrix (f : TernaryForm) : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of fun i j ↦
  match i, j with
  | 0, 0 => f.cofactor11 | 0, 1 => f.cofactor12 | 0, 2 => f.cofactor13
  | 1, 0 => f.cofactor12 | 1, 1 => f.cofactor22 | 1, 2 => f.cofactor23
  | 2, 0 => f.cofactor13 | 2, 1 => f.cofactor23 | 2, 2 => f.cofactor33

@[simp, grind =] theorem cofactorMatrix_apply (f : TernaryForm) (i j : Fin 3) :
    f.cofactorMatrix i j = match i, j with
      | 0, 0 => f.cofactor11 | 0, 1 => f.cofactor12 | 0, 2 => f.cofactor13
      | 1, 0 => f.cofactor12 | 1, 1 => f.cofactor22 | 1, 2 => f.cofactor23
      | 2, 0 => f.cofactor13 | 2, 1 => f.cofactor23 | 2, 2 => f.cofactor33 := rfl

/-- The adjugate of `f.gramMatrix` equals `f.cofactorMatrix`. -/
theorem adjugate_gramMatrix (f : TernaryForm) : f.gramMatrix.adjugate = f.cofactorMatrix := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_apply, Matrix.det_fin_three,
    cofactorMatrix_apply, cofactor11, cofactor22, cofactor33, cofactor23, cofactor13,
    cofactor12, Matrix.updateRow_apply, gramMatrix_apply, Fin.ext_iff] <;> ring

/-- The divisor `m_f = gcd(M₁₁, M₂₂, M₃₃, 2 M₂₃, 2 M₁₃, 2 M₁₂)` of `f`. -/
def divisor (f : TernaryForm) : ℕ := Int.gcd f.cofactor11 (Int.gcd f.cofactor22
  (Int.gcd f.cofactor33 (Int.gcd (2 * f.cofactor23)
    (Int.gcd (2 * f.cofactor13) (2 * f.cofactor12)))))

private theorem dvd_divisor_iff {f : TernaryForm} {k : ℕ} : k ∣ f.divisor ↔
    (k : ℤ) ∣ f.cofactor11 ∧ (k : ℤ) ∣ f.cofactor22 ∧ (k : ℤ) ∣ f.cofactor33 ∧
    (k : ℤ) ∣ 2 * f.cofactor23 ∧ (k : ℤ) ∣ 2 * f.cofactor13 ∧
    (k : ℤ) ∣ 2 * f.cofactor12 := dvd_six_gcd_iff

/-- `f.divisor` divides `4 * f.discriminant`. -/
theorem divisor_dvd_four_mul_discriminant (f : TernaryForm) :
    (f.divisor : ℤ) ∣ 4 * f.discriminant := by
  have hd := dvd_divisor_iff.mp (dvd_refl f.divisor)
  rw [show 4 * f.discriminant = 4 * f.a * f.cofactor11 + f.t * (2 * f.cofactor12) +
      f.s * (2 * f.cofactor13) by simp [discriminant, cofactor11, cofactor12, cofactor13]; ring]
  exact dvd_add (dvd_add (dvd_mul_of_dvd_right hd.1 _)
    (dvd_mul_of_dvd_right hd.2.2.2.2.2 _)) (dvd_mul_of_dvd_right hd.2.2.2.2.1 _)

/-- When `f.discriminant ≠ 0`, `f.divisor` is strictly positive. -/
theorem divisor_pos_of_discriminant_ne_zero {f : TernaryForm} (hd : f.discriminant ≠ 0) :
    0 < f.divisor := Nat.pos_of_ne_zero fun h ↦ by
  have hdvd := f.divisor_dvd_four_mul_discriminant; rw [h, Nat.cast_zero, zero_dvd_iff] at hdvd
  omega

/-- Level-multiple characterization of `f.gramMatrix` via `f.divisor` and `f.discriminant`. -/
theorem isLevelMultiple_gramMatrix_iff (f : TernaryForm) (N : ℕ) :
    f.gramMatrix.IsLevelMultiple N ↔ 4 * f.discriminant ∣ (N : ℤ) * (f.divisor : ℤ) := by
  rw [Matrix.isLevelMultiple_iff, f.det_gramMatrix, f.adjugate_gramMatrix]
  have hg {a b : ℤ} (ha : 4 * f.discriminant ∣ (N : ℤ) * a)
      (hb : 4 * f.discriminant ∣ (N : ℤ) * b) :
      4 * f.discriminant ∣ (N : ℤ) * Int.gcd a b := by
    rw [show (N : ℤ) * Int.gcd a b = ((N : ℤ) * a) * a.gcdA b + ((N : ℤ) * b) * a.gcdB b by
      linear_combination (N : ℤ) * Int.gcd_eq_gcd_ab a b]
    exact dvd_add (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)
  have hm2 {x : ℤ} (hx : 2 * f.discriminant ∣ (N : ℤ) * x) :
      4 * f.discriminant ∣ (N : ℤ) * (2 * x) :=
    let ⟨k, hk⟩ := hx; ⟨k, by linear_combination 2 * hk⟩
  have h4 : 2 * (2 * f.discriminant) = 4 * f.discriminant := by ring
  refine ⟨fun ⟨h1, h2⟩ ↦ hg (by simpa [h4] using h2 0) (hg (by simpa [h4] using h2 1)
    (hg (by simpa [h4] using h2 2) (hg (hm2 (h1 1 2)) (hg (hm2 (h1 0 2)) (hm2 (h1 0 1)))))),
    fun h ↦ ?_⟩
  obtain ⟨h11, h22, h33, h23, h13, h12⟩ := dvd_divisor_iff.mp (dvd_refl f.divisor)
  have htr {x : ℤ} (hx : (f.divisor : ℤ) ∣ x) := dvd_trans h (mul_dvd_mul_left _ hx)
  have hd {x : ℤ} (hx : (f.divisor : ℤ) ∣ x) : 2 * f.discriminant ∣ (N : ℤ) * x :=
    dvd_trans ⟨2, by ring⟩ (htr hx)
  have ho {x : ℤ} (hx : (f.divisor : ℤ) ∣ 2 * x) : 2 * f.discriminant ∣ (N : ℤ) * x :=
    let ⟨k, hk⟩ := htr hx; ⟨k, by linarith⟩
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp only [cofactorMatrix_apply] <;>
      [exact hd h11; exact ho h12; exact ho h13; exact ho h12; exact hd h22; exact ho h23;
        exact ho h13; exact ho h23; exact hd h33]
  · fin_cases i <;> simp only [cofactorMatrix_apply, h4] <;>
      [exact htr h11; exact htr h22; exact htr h33]

/-- The level `N_f = |4 d_f| / m_f` of a ternary form `f` (`0` if `m_f = 0`). -/
def level (f : TernaryForm) : ℕ :=
  if f.divisor = 0 then 0 else (4 * f.discriminant).natAbs / f.divisor

/-- For nondegenerate `f`, `f.level * f.divisor = (4 * f.discriminant).natAbs`. -/
theorem level_mul_divisor_eq {f : TernaryForm} (hd : f.discriminant ≠ 0) :
    f.level * f.divisor = (4 * f.discriminant).natAbs := by
  rw [level, ite_eq_right_iff.mpr fun h ↦ absurd h (divisor_pos_of_discriminant_ne_zero hd).ne']
  exact Nat.div_mul_cancel (Int.natCast_dvd.mp f.divisor_dvd_four_mul_discriminant)

/-- For nondegenerate `f`, `N` is a level multiple of `f.gramMatrix` iff `f.level ∣ N`. -/
theorem isLevelMultiple_gramMatrix_iff_level_dvd {f : TernaryForm} (hd : f.discriminant ≠ 0)
    (N : ℕ) : f.gramMatrix.IsLevelMultiple N ↔ f.level ∣ N := by
  rw [f.isLevelMultiple_gramMatrix_iff N, ← Int.natAbs_dvd_natAbs, Int.natAbs_mul (N : ℤ),
    Int.natAbs_natCast, Int.natAbs_natCast, ← f.level_mul_divisor_eq hd]
  exact Nat.mul_dvd_mul_iff_right (divisor_pos_of_discriminant_ne_zero hd)

/-! ### 2. Canonical Layer 2 bridge to `TauCeti.IntegralLattice` -/

/-- The integral symmetric lattice on `Fin 3 → ℚ` associated to `f`. -/
noncomputable def toIntegralLattice (f : TernaryForm) : TauCeti.IntegralLattice (Fin 3 → ℚ) :=
  TauCeti.IntegralLattice.ofGramMatrix (Pi.basisFun ℚ (Fin 3)) f.gramMatrix f.gramMatrix_isSymm

/-- The canonical `ℤ`-basis of `f.toIntegralLattice`. -/
noncomputable def toIntegralLatticeBasis (f : TernaryForm) :
    Module.Basis (Fin 3) ℤ f.toIntegralLattice :=
  TauCeti.IntegralLattice.ofGramMatrix.basis (Pi.basisFun ℚ (Fin 3)) f.gramMatrix
    f.gramMatrix_isSymm

@[simp] theorem gramMatrix_toIntegralLatticeBasis (f : TernaryForm) :
    f.toIntegralLattice.gramMatrix f.toIntegralLatticeBasis = f.gramMatrix :=
  TauCeti.IntegralLattice.gramMatrix_ofGramMatrix _ _ _

/-- The `ℤ`-linear equivalence identifying `Fin 3 → ℤ` with `f.toIntegralLattice`. -/
noncomputable def carrierEquiv (f : TernaryForm) : (Fin 3 → ℤ) ≃ₗ[ℤ] f.toIntegralLattice :=
  f.toIntegralLatticeBasis.equivFun.symm

@[simp, grind =] theorem coe_carrierEquiv_apply (f : TernaryForm) (v : Fin 3 → ℤ) (i : Fin 3) :
    ((f.carrierEquiv v : Fin 3 → ℚ) i) = (v i : ℚ) := by
  have hbas (j : Fin 3) : (f.toIntegralLatticeBasis j : Fin 3 → ℚ) = Pi.basisFun ℚ (Fin 3) j :=
    TauCeti.IntegralLattice.ofGramMatrix.coe_basis _ _ _ j
  rw [carrierEquiv, Module.Basis.equivFun_symm_apply]
  simp [SetLike.val_smul, zsmul_eq_mul, Finset.sum_apply, hbas, Pi.basisFun_apply, Pi.single_apply]

/-- The integral lattice `f.toIntegralLattice` is even. -/
theorem isEven_toIntegralLattice (f : TernaryForm) : f.toIntegralLattice.IsEven :=
  (TauCeti.IntegralLattice.isEven_ofGramMatrix_iff _ _ _).mpr f.even_gramMatrix_diag

/-- The signed determinant of `f.toIntegralLattice` equals `2 * f.discriminant`. -/
theorem toIntegralLattice_determinant (f : TernaryForm) :
    f.toIntegralLattice.determinant = 2 * f.discriminant := by
  rw [toIntegralLattice, TauCeti.IntegralLattice.determinant_ofGramMatrix, f.det_gramMatrix]

/-- When `f.discriminant ≠ 0`, `f.toIntegralLattice` is nondegenerate. -/
theorem isNondegenerate_toIntegralLattice {f : TernaryForm} (hd : f.discriminant ≠ 0) :
    f.toIntegralLattice.IsNondegenerate :=
  ⟨(TauCeti.IntegralLattice.determinant_ne_zero_iff f.toIntegralLattice).mp
    (by rw [f.toIntegralLattice_determinant]; omega)⟩

/-- On `Fin 3 → ℚ`, the lattice norm equals `2 * f.evalRat v`. -/
theorem toIntegralLattice_norm_rat (f : TernaryForm) (v : Fin 3 → ℚ) :
    f.toIntegralLattice.norm v = 2 * f.evalRat v := by
  rw [TauCeti.IntegralLattice.norm_apply, toIntegralLattice,
    TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_apply, evalRat, evalOver]
  simp only [Fin.sum_univ_three, gramMatrix_apply]; push_cast; ring

/-- On carrier vectors, the lattice norm equals `2 * f.eval v`. -/
theorem toIntegralLattice_norm_carrier (f : TernaryForm) (v : Fin 3 → ℤ) :
    f.toIntegralLattice.norm (f.carrierEquiv v : Fin 3 → ℚ) = 2 * (f.eval v : ℚ) := by
  rw [f.toIntegralLattice_norm_rat, evalRat,
    show (f.carrierEquiv v : Fin 3 → ℚ) = (Int.castRingHom ℚ) ∘ v by ext i; simp,
    f.evalOver_map, eq_intCast, eval]

/-- On carrier vectors, the integral lattice norm equals `2 * f.eval v`. -/
theorem toIntegralLattice_integralNorm (f : TernaryForm) (v : Fin 3 → ℤ) :
    f.toIntegralLattice.integralNorm (f.carrierEquiv v) = 2 * f.eval v := by
  apply Int.cast_injective (α := ℚ)
  rw [TauCeti.IntegralLattice.integralNorm_cast, f.toIntegralLattice_norm_carrier]; push_cast; rfl

/-- For nondegenerate `f`, the level of `f.toIntegralLattice` equals `f.level`. -/
theorem toIntegralLattice_level {f : TernaryForm} (hd : f.discriminant ≠ 0) :
    f.toIntegralLattice.level = f.level := by
  have := f.isNondegenerate_toIntegralLattice hd
  have hleast := TauCeti.IntegralLattice.isLeast_isLevelMultiple_gramMatrix
    f.toIntegralLattice f.toIntegralLatticeBasis
  rw [f.gramMatrix_toIntegralLatticeBasis] at hleast
  have hpos : 0 < f.level := Nat.pos_of_ne_zero fun h0 ↦ by
    have hmul := f.level_mul_divisor_eq hd; rw [h0, zero_mul] at hmul; omega
  exact hleast.unique ⟨⟨hpos, (f.isLevelMultiple_gramMatrix_iff_level_dvd hd _).mpr dvd_rfl⟩,
    fun N ⟨hNp, hN⟩ ↦
      Nat.le_of_dvd hNp ((f.isLevelMultiple_gramMatrix_iff_level_dvd hd N).mp hN)⟩

/-! ### 3. Positive definiteness and representation counts -/

/-- A ternary form `f` is positive definite if `f(v) > 0` for all nonzero `v : Fin 3 → ℝ`. -/
def IsPosDef (f : TernaryForm) : Prop := ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < f.evalReal v

@[simp, grind =] theorem isPosDef_iff {f : TernaryForm} :
    f.IsPosDef ↔ ∀ v : Fin 3 → ℝ, v ≠ 0 → 0 < f.evalReal v := Iff.rfl

private theorem completing_square_identity {R : Type*} [CommRing R] (f : TernaryForm)
    (v : Fin 3 → R) :
    4 * (f.a : R) * (4 * (f.a : R) * f.b - (f.t : R) ^ 2) * f.evalOver v =
      (4 * f.a * f.b - f.t ^ 2) * (2 * f.a * v 0 + f.t * v 1 + f.s * v 2) ^ 2 +
        ((4 * f.a * f.b - f.t ^ 2) * v 1 + (2 * f.a * f.r - f.s * f.t) * v 2) ^ 2 +
        4 * f.a * f.discriminant * v 2 ^ 2 := by
  simp only [evalOver, discriminant]; push_cast; ring

private theorem evalRat_pos_of_isPosDef {f : TernaryForm} (hf : f.IsPosDef)
    {v : Fin 3 → ℚ} (hv : v ≠ 0) : 0 < f.evalRat v := by
  have hpos := hf (fun i ↦ (v i : ℝ)) fun h ↦
    hv (funext fun i ↦ by have hi : (v i : ℝ) = 0 := congrFun h i; exact_mod_cast hi)
  rw [evalReal, show (fun i ↦ (v i : ℝ)) = (Rat.castHom ℝ) ∘ v from rfl,
    f.evalOver_map (Rat.castHom ℝ) v, eq_ratCast] at hpos
  exact_mod_cast hpos

private theorem sylvester_of_evalRat_pos {f : TernaryForm}
    (hposQ : ∀ v : Fin 3 → ℚ, v ≠ 0 → 0 < f.evalRat v) :
    0 < f.a ∧ 0 < 4 * f.a * f.b - f.t ^ 2 ∧ 0 < f.discriminant := by
  have haQ : (0 : ℚ) < f.a := by
    simpa [evalRat_apply] using hposQ ![1, 0, 0] fun h ↦ one_ne_zero (congrFun h 0)
  have ha : 0 < f.a := by exact_mod_cast haQ
  have hD2Q : (0 : ℚ) < 4 * f.a * f.b - f.t ^ 2 := by
    have hp := mul_pos (by positivity : (0 : ℚ) < 4 * f.a) (hposQ ![-(f.t : ℚ), 2 * f.a, 0]
      fun h ↦ by have h1 := congrFun h 1; simp at h1; omega)
    rw [show 4 * (f.a : ℚ) * f.evalRat ![-(f.t : ℚ), 2 * f.a, 0] =
      4 * f.a ^ 2 * (4 * f.a * f.b - f.t ^ 2) by simp [evalRat_apply]; ring] at hp
    exact pos_of_mul_pos_right hp (by positivity)
  let v₃ : Fin 3 → ℚ :=
    ![(f.cofactor13 : ℚ), (f.cofactor23 : ℚ), ((4 * f.a * f.b - f.t ^ 2 : ℤ) : ℚ)]
  have hid := completing_square_identity f v₃
  rw [show 2 * (f.a : ℚ) * v₃ 0 + f.t * v₃ 1 + f.s * v₃ 2 = 0 by
      simp [v₃, cofactor13, cofactor23]; ring,
    show (4 * (f.a : ℚ) * f.b - f.t ^ 2) * v₃ 1 + (2 * f.a * f.r - f.s * f.t) * v₃ 2 = 0 by
      simp [v₃, cofactor23]; ring] at hid
  have hv3ne : v₃ ≠ 0 := fun h ↦ by have h2 := congrFun h 2; simp [v₃] at h2; linarith
  have hpos_lhs : (0 : ℚ) < 4 * f.a * (4 * f.a * f.b - f.t ^ 2) * f.evalOver v₃ :=
    mul_pos (mul_pos (by positivity) hD2Q) (by simpa [evalRat] using hposQ v₃ hv3ne)
  rw [hid] at hpos_lhs
  have hsq : (0 : ℚ) < (v₃ 2) ^ 2 := sq_pos_of_pos (by simpa [v₃] using hD2Q)
  have h4ad : (0 : ℚ) < 4 * f.a * f.discriminant := by nlinarith
  exact ⟨ha, by exact_mod_cast hD2Q,
    by exact_mod_cast pos_of_mul_pos_right h4ad (by positivity)⟩

/-- **Sylvester's criterion** for positive definiteness of a ternary quadratic form. -/
theorem isPosDef_iff_sylvester (f : TernaryForm) :
    f.IsPosDef ↔ 0 < f.a ∧ 0 < 4 * f.a * f.b - f.t ^ 2 ∧ 0 < f.discriminant := by
  refine ⟨fun hf ↦ sylvester_of_evalRat_pos fun _ hv ↦ evalRat_pos_of_isPosDef hf hv, ?_⟩
  rintro ⟨ha, hD2, hd⟩ v hv
  have haR : (0 : ℝ) < f.a := by exact_mod_cast ha
  let D : ℝ := 4 * f.a * f.b - f.t ^ 2
  have hDR : 0 < D := by dsimp only [D]; exact_mod_cast hD2
  have hdR : (0 : ℝ) < f.discriminant := by exact_mod_cast hd
  have hid := completing_square_identity f v
  have hnn1 := mul_nonneg hDR.le (sq_nonneg (2 * (f.a : ℝ) * v 0 + f.t * v 1 + f.s * v 2))
  have hnn2 := sq_nonneg (D * v 1 + (2 * f.a * f.r - f.s * f.t) * v 2)
  have hnn3 := mul_nonneg (mul_pos (by positivity : (0 : ℝ) < 4 * f.a) hdR).le (sq_nonneg (v 2))
  have hle : 0 ≤ 4 * (f.a : ℝ) * D * f.evalReal v := by
    dsimp only [D]; rw [evalReal, hid]; linarith
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact pos_of_mul_pos_right hlt (mul_pos (by positivity) hDR).le
  · exfalso; dsimp only [D] at heq; rw [evalReal, hid] at heq
    have hv2 : v 2 = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp
      (by linarith : 4 * (f.a : ℝ) * f.discriminant * v 2 ^ 2 = 0)).resolve_left
        (mul_pos (by positivity) hdR).ne')
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp (by
      have h20 : (D * v 1 + (2 * f.a * f.r - f.s * f.t) * v 2) ^ 2 = 0 := by
        dsimp only [D]; linarith
      rwa [hv2, mul_zero, add_zero] at h20))).resolve_left hDR.ne'
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp (by
      have h10 : D * (2 * f.a * v 0 + f.t * v 1 + f.s * v 2) ^ 2 = 0 := by
        dsimp only [D]; linarith
      rwa [hv1, hv2, mul_zero, add_zero, mul_zero, add_zero] at h10)).resolve_left
        hDR.ne'))).resolve_left (by positivity)
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)

/-- `f.IsPosDef` is equivalent to `f.toIntegralLattice.IsPosDef`. -/
theorem isPosDef_iff_toIntegralLattice (f : TernaryForm) :
    f.IsPosDef ↔ f.toIntegralLattice.IsPosDef := by
  rw [TauCeti.IntegralLattice.isPosDef_iff]; constructor
  · intro hf v hv; rw [← TauCeti.IntegralLattice.norm_apply, f.toIntegralLattice_norm_rat]
    exact mul_pos two_pos (evalRat_pos_of_isPosDef hf hv)
  · intro hL; refine f.isPosDef_iff_sylvester.mpr (sylvester_of_evalRat_pos fun v hv ↦ ?_)
    have h1 := hL v hv
    rw [← TauCeti.IntegralLattice.norm_apply, f.toIntegralLattice_norm_rat] at h1; linarith

/-- Positive definite ternary forms have positive discriminant. -/
theorem IsPosDef.discriminant_pos {f : TernaryForm} (hf : f.IsPosDef) : 0 < f.discriminant :=
  (f.isPosDef_iff_sylvester.mp hf).2.2

/-- Positive definite ternary forms have nonzero discriminant. -/
theorem IsPosDef.discriminant_ne_zero {f : TernaryForm} (hf : f.IsPosDef) : f.discriminant ≠ 0 :=
  hf.discriminant_pos.ne'

/-- Positive definite ternary forms have positive divisor. -/
theorem IsPosDef.divisor_pos {f : TernaryForm} (hf : f.IsPosDef) : 0 < f.divisor :=
  divisor_pos_of_discriminant_ne_zero hf.discriminant_ne_zero

/-- Positive definite ternary forms have positive level. -/
theorem IsPosDef.level_pos {f : TernaryForm} (hf : f.IsPosDef) : 0 < f.level :=
  Nat.pos_of_mul_pos_right (by
    rw [f.level_mul_divisor_eq hf.discriminant_ne_zero]; have := hf.discriminant_pos; omega)

/-- Representation count `R_f(n) = #{v ∈ ℤ^3 | f(v) = n}`. -/
noncomputable def reprCount (f : TernaryForm) (n : ℕ) : ℕ :=
  Nat.card {v : Fin 3 → ℤ // f.eval v = (n : ℤ)}

private theorem mem_vectorsOfNorm_carrierEquiv {f : TernaryForm} {v : Fin 3 → ℤ} {n : ℕ}
    (hv : f.eval v = (n : ℤ)) :
    f.carrierEquiv v ∈ f.toIntegralLattice.vectorsOfNorm (2 * n) := by
  rw [TauCeti.IntegralLattice.mem_vectorsOfNorm, f.toIntegralLattice_norm_carrier, hv]; push_cast
  ring

/-- Bridge between `f.reprCount n` and `f.toIntegralLattice.representationNumber (2 * n)`. -/
theorem reprCount_eq_representationNumber (f : TernaryForm) (n : ℕ) :
    f.reprCount n = f.toIntegralLattice.representationNumber (2 * n) := by
  rw [reprCount, TauCeti.IntegralLattice.representationNumber_def]
  have himg : f.carrierEquiv '' {v : Fin 3 → ℤ | f.eval v = (n : ℤ)} =
      f.toIntegralLattice.vectorsOfNorm (2 * n) := by
    ext x; constructor
    · rintro ⟨v, hv, rfl⟩; exact mem_vectorsOfNorm_carrierEquiv hv
    · intro hx; rw [TauCeti.IntegralLattice.mem_vectorsOfNorm] at hx
      refine ⟨f.carrierEquiv.symm x, ?_, f.carrierEquiv.apply_symm_apply x⟩
      have hn : f.toIntegralLattice.norm (f.carrierEquiv (f.carrierEquiv.symm x) : Fin 3 → ℚ) =
          (2 * n : ℚ) := by rwa [f.carrierEquiv.apply_symm_apply]
      rw [f.toIntegralLattice_norm_carrier] at hn
      have h2 : (f.eval (f.carrierEquiv.symm x) : ℚ) = (n : ℚ) :=
        mul_left_cancel₀ (two_ne_zero (α := ℚ)) (by simpa using hn)
      rw [Set.mem_ofPred_eq]; exact_mod_cast h2
  rw [← himg, Set.ncard_image_of_injective _ f.carrierEquiv.injective, Set.ncard_def]; rfl

/-- For positive definite `f`, the set `{v : Fin 3 → ℤ | f.eval v = n}` is finite. -/
theorem IsPosDef.finite_reprSet {f : TernaryForm} (hf : f.IsPosDef) (n : ℕ) :
    Set.Finite {v : Fin 3 → ℤ | f.eval v = (n : ℤ)} :=
  ((f.isPosDef_iff_toIntegralLattice.mp hf).finite_vectorsOfNorm (2 * n)).preimage
    f.carrierEquiv.injective.injOn |>.subset fun _ hv ↦ mem_vectorsOfNorm_carrierEquiv hv

/-! ### 4. Equivalence, classes, and automorphs -/

/-- Two ternary forms `f` and `g` are `GL_3(ℤ)`-equivalent if `Uᵀ M_f U = M_g` for some
unimodular `U : Matrix (Fin 3) (Fin 3) ℤ`. -/
def Equiv (f g : TernaryForm) : Prop :=
  ∃ U : Matrix (Fin 3) (Fin 3) ℤ, IsUnit U.det ∧ Uᵀ * f.gramMatrix * U = g.gramMatrix

@[simp, grind =] theorem equiv_iff {f g : TernaryForm} : Equiv f g ↔
    ∃ U : Matrix (Fin 3) (Fin 3) ℤ, IsUnit U.det ∧ Uᵀ * f.gramMatrix * U = g.gramMatrix :=
  Iff.rfl

private theorem matrix_equiv_basis_apply {f g : TernaryForm} (U : Matrix (Fin 3) (Fin 3) ℤ)
    (hU : IsUnit U.det) (j : Fin 3) :
    ((g.toIntegralLatticeBasis.equivFun.trans
      (Matrix.toLinearEquiv (Pi.basisFun ℤ (Fin 3)) U hU)).trans
        f.toIntegralLatticeBasis.equivFun.symm) (g.toIntegralLatticeBasis j) =
      ∑ i : Fin 3, U i j • f.toIntegralLatticeBasis i := by
  have h1 : g.toIntegralLatticeBasis.equivFun (g.toIntegralLatticeBasis j) =
      Pi.basisFun ℤ (Fin 3) j := by ext k; simp [Pi.basisFun_apply, Pi.single_apply, eq_comm]
  simp only [LinearEquiv.trans_apply, h1, Matrix.toLinearEquiv_apply, Matrix.toLin_self,
    Module.Basis.equivFun_symm_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by
    congr 1; simp [Pi.basisFun_apply, Finset.sum_apply, Pi.single_apply]

/-- Construct an isometry `g.toIntegralLattice → f.toIntegralLattice` from `Uᵀ M_f U = M_g`. -/
noncomputable def isometryOfMatrix {f g : TernaryForm} (U : Matrix (Fin 3) (Fin 3) ℤ)
    (hU : IsUnit U.det) (hM : Uᵀ * f.gramMatrix * U = g.gramMatrix) :
    TauCeti.IntegralLattice.Isometry g.toIntegralLattice f.toIntegralLattice :=
  let φ : g.toIntegralLattice ≃ₗ[ℤ] f.toIntegralLattice :=
    (g.toIntegralLatticeBasis.equivFun.trans
      (Matrix.toLinearEquiv (Pi.basisFun ℤ (Fin 3)) U hU)).trans
      f.toIntegralLatticeBasis.equivFun.symm
  TauCeti.IntegralLattice.Isometry.ofCarrierEquiv φ (fun x y ↦ by
    have hmat : LinearMap.toMatrix g.toIntegralLatticeBasis f.toIntegralLatticeBasis
        (φ : g.toIntegralLattice →ₗ[ℤ] f.toIntegralLattice) = U := by
      ext i j; rw [LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap, matrix_equiv_basis_apply,
        map_sum]; simp [Finsupp.single_apply]
    have hforms : g.toIntegralLattice.integralForm = f.toIntegralLattice.integralForm.comp
        (φ : g.toIntegralLattice →ₗ[ℤ] f.toIntegralLattice)
        (φ : g.toIntegralLattice →ₗ[ℤ] f.toIntegralLattice) := by
      apply LinearMap.BilinForm.ext_basis g.toIntegralLatticeBasis; intro i j
      have h1 := congrFun (congrFun (by
        rw [hmat, f.gramMatrix_toIntegralLatticeBasis, g.gramMatrix_toIntegralLatticeBasis, hM] :
        g.toIntegralLattice.gramMatrix g.toIntegralLatticeBasis =
          (LinearMap.toMatrix g.toIntegralLatticeBasis f.toIntegralLatticeBasis φ)ᵀ *
            f.toIntegralLattice.gramMatrix f.toIntegralLatticeBasis *
            LinearMap.toMatrix g.toIntegralLatticeBasis f.toIntegralLatticeBasis φ) i) j
      rw [TauCeti.IntegralLattice.gramMatrix_eq_toMatrix,
        TauCeti.IntegralLattice.gramMatrix_eq_toMatrix,
        ← LinearMap.BilinForm.toMatrix_comp f.toIntegralLatticeBasis g.toIntegralLatticeBasis] at h1
      simpa [LinearMap.BilinForm.toMatrix_apply] using h1
    exact (LinearMap.congr_fun₂ hforms x y).symm)

/-- Action of `isometryOfMatrix U hU hM` on basis vectors. -/
theorem carrierEquiv_isometryOfMatrix {f g : TernaryForm} (U : Matrix (Fin 3) (Fin 3) ℤ)
    (hU : IsUnit U.det) (hM : Uᵀ * f.gramMatrix * U = g.gramMatrix) (j : Fin 3) :
    (isometryOfMatrix U hU hM).carrierEquiv (g.toIntegralLatticeBasis j) =
      ∑ i : Fin 3, U i j • f.toIntegralLatticeBasis i := by
  rw [isometryOfMatrix, TauCeti.IntegralLattice.Isometry.carrierEquiv_ofCarrierEquiv]
  exact matrix_equiv_basis_apply U hU j

/-- Extract the unimodular transition matrix `U` (`Uᵀ M_f U = M_g`) from a lattice isometry. -/
noncomputable def matrixOfIsometry {f g : TernaryForm}
    (e : TauCeti.IntegralLattice.Isometry f.toIntegralLattice g.toIntegralLattice) :
    {U : Matrix (Fin 3) (Fin 3) ℤ // IsUnit U.det ∧ Uᵀ * f.gramMatrix * U = g.gramMatrix} :=
  let U := LinearMap.toMatrix g.toIntegralLatticeBasis f.toIntegralLatticeBasis
    e.symm.carrierEquiv.toLinearMap
  let V := LinearMap.toMatrix f.toIntegralLatticeBasis g.toIntegralLatticeBasis
    e.carrierEquiv.toLinearMap
  ⟨U, isUnit_iff_exists_inv.mpr ⟨V.det, by
      have hUV : V * U = 1 := by
        rw [← LinearMap.toMatrix_comp, ← LinearEquiv.coe_trans, show (e.symm.carrierEquiv.trans
            e.carrierEquiv : g.toIntegralLattice →ₗ[ℤ] g.toIntegralLattice) = LinearMap.id by
          ext; simp, LinearMap.toMatrix_id]
      rw [mul_comm, ← Matrix.det_mul, hUV, Matrix.det_one]⟩, by
    have hg := g.toIntegralLattice.gramMatrix_eq_transpose_mul_gramMatrix_mul
      e.symm.carrierEquiv.toLinearMap (fun x y ↦ (e.symm.carrierEquiv_map_integralForm x y).symm)
      g.toIntegralLatticeBasis f.toIntegralLatticeBasis
    rw [g.gramMatrix_toIntegralLatticeBasis, f.gramMatrix_toIntegralLatticeBasis] at hg
    exact hg.symm⟩

theorem matrixOfIsometry_apply {f g : TernaryForm}
    (e : TauCeti.IntegralLattice.Isometry f.toIntegralLattice g.toIntegralLattice) :
    (matrixOfIsometry e).val = LinearMap.toMatrix g.toIntegralLatticeBasis f.toIntegralLatticeBasis
      e.symm.carrierEquiv.toLinearMap := rfl

/-- `Equiv f g` is equivalent to `Nonempty (f.toIntegralLattice.Isometry g.toIntegralLattice)`. -/
theorem equiv_iff_nonempty_isometry (f g : TernaryForm) :
    Equiv f g ↔ Nonempty (f.toIntegralLattice.Isometry g.toIntegralLattice) :=
  ⟨fun ⟨U, hU, hM⟩ ↦ ⟨(isometryOfMatrix U hU hM).symm⟩,
   fun ⟨e⟩ ↦ let ⟨U, hU, hM⟩ := matrixOfIsometry e; ⟨U, hU, hM⟩⟩

@[refl] theorem Equiv.refl (f : TernaryForm) : Equiv f f :=
  (equiv_iff_nonempty_isometry f f).mpr ⟨TauCeti.IntegralLattice.Isometry.refl _⟩

@[symm] theorem Equiv.symm {f g : TernaryForm} (h : Equiv f g) : Equiv g f :=
  let ⟨e⟩ := (equiv_iff_nonempty_isometry f g).mp h; (equiv_iff_nonempty_isometry g f).mpr ⟨e.symm⟩

@[trans] theorem Equiv.trans {f g h : TernaryForm} (h1 : Equiv f g) (h2 : Equiv g h) :
    Equiv f h :=
  let ⟨e1⟩ := (equiv_iff_nonempty_isometry f g).mp h1
  let ⟨e2⟩ := (equiv_iff_nonempty_isometry g h).mp h2
  (equiv_iff_nonempty_isometry f h).mpr ⟨e1.trans e2⟩

/-- The equivalence relation `Equiv` on `TernaryForm`. -/
def setoid : Setoid TernaryForm where r := Equiv; iseqv := ⟨Equiv.refl, Equiv.symm, Equiv.trans⟩

/-- Isometry classes of integral ternary quadratic forms. -/
abbrev FormClass : Type := Quotient setoid

/-- The equivalence class `[f]` of a ternary form `f`. -/
def toClass (f : TernaryForm) : FormClass := Quotient.mk setoid f

@[simp] theorem toClass_eq_toClass_iff {f g : TernaryForm} : toClass f = toClass g ↔ Equiv f g :=
  Quotient.eq

/-- Equivalent forms have the same discriminant. -/
theorem Equiv.discriminant_eq {f g : TernaryForm} (h : Equiv f g) :
    f.discriminant = g.discriminant := by
  obtain ⟨e⟩ := (equiv_iff_nonempty_isometry f g).mp h
  have hdet := e.determinant_eq; rw [toIntegralLattice_determinant,
    toIntegralLattice_determinant] at hdet; omega

private theorem divisor_dvd_of_equiv {f g : TernaryForm} (h : Equiv f g) :
    f.divisor ∣ g.divisor := by
  obtain ⟨U, _, hM⟩ := h; let V := U.adjugate
  have hV : g.cofactorMatrix = V * f.cofactorMatrix * Vᵀ := by
    rw [← f.adjugate_gramMatrix, ← g.adjugate_gramMatrix, ← hM, Matrix.adjugate_mul_distrib,
      Matrix.adjugate_mul_distrib, ← Matrix.adjugate_transpose, Matrix.mul_assoc]
  rw [dvd_divisor_iff]
  obtain ⟨h11, h22, h33, h23, h13, h12⟩ := dvd_divisor_iff.mp (dvd_refl f.divisor)
  have dm {x y : ℤ} (hxy : (f.divisor : ℤ) ∣ y) := dvd_mul_of_dvd_right hxy x
  have hcomb {c1 c2 c3 c12 c13 c23 : ℤ} : (f.divisor : ℤ) ∣ c1 * f.cofactor11 +
      c2 * f.cofactor22 + c3 * f.cofactor33 + c12 * (2 * f.cofactor12) +
      c13 * (2 * f.cofactor13) + c23 * (2 * f.cofactor23) :=
    dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (dm h11) (dm h22)) (dm h33)) (dm h12))
      (dm h13)) (dm h23)
  have hdiag (i : Fin 3) : (f.divisor : ℤ) ∣ g.cofactorMatrix i i := by
    rw [hV]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      cofactorMatrix_apply]
    convert hcomb (c1 := V i 0 ^ 2) (c2 := V i 1 ^ 2) (c3 := V i 2 ^ 2)
      (c12 := V i 0 * V i 1) (c13 := V i 0 * V i 2) (c23 := V i 1 * V i 2) using 1; ring
  have hoff (i j : Fin 3) : (f.divisor : ℤ) ∣ 2 * g.cofactorMatrix i j := by
    rw [hV]; simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three,
      cofactorMatrix_apply]
    convert hcomb (c1 := 2 * V i 0 * V j 0) (c2 := 2 * V i 1 * V j 1) (c3 := 2 * V i 2 * V j 2)
      (c12 := V i 0 * V j 1 + V i 1 * V j 0) (c13 := V i 0 * V j 2 + V i 2 * V j 0)
      (c23 := V i 1 * V j 2 + V i 2 * V j 1) using 1; ring
  exact ⟨hdiag 0, hdiag 1, hdiag 2, hoff 1 2, hoff 0 2, hoff 0 1⟩

/-- Equivalent forms have the same divisor. -/
theorem Equiv.divisor_eq {f g : TernaryForm} (h : Equiv f g) : f.divisor = g.divisor :=
  Nat.dvd_antisymm (divisor_dvd_of_equiv h) (divisor_dvd_of_equiv h.symm)

/-- Equivalent forms have the same level. -/
theorem Equiv.level_eq {f g : TernaryForm} (h : Equiv f g) : f.level = g.level := by
  simp only [level, h.discriminant_eq, h.divisor_eq]

/-- Equivalent forms are primitive together. -/
theorem Equiv.isPrimitive_iff {f g : TernaryForm} (h : Equiv f g) :
    f.IsPrimitive ↔ g.IsPrimitive := by
  have h1 {x y : TernaryForm} (hxy : Equiv x y) : x.IsPrimitive → y.IsPrimitive := by
    intro hx; rw [isPrimitive_iff_forall_eval_dvd] at hx ⊢
    obtain ⟨U, ⟨u, hu⟩, hM⟩ := hxy; intro d hd; refine hx d fun v ↦ ?_
    let Uinv : Matrix (Fin 3) (Fin 3) ℤ := (u⁻¹ : ℤˣ).val • U.adjugate
    have hUv : U *ᵥ (Uinv *ᵥ v) = v := by
      rw [Matrix.mulVec_mulVec, Matrix.mul_smul, Matrix.mul_adjugate, ← hu, smul_smul,
        Units.inv_mul, one_smul, Matrix.one_mulVec]
    have hv : y.eval (Uinv *ᵥ v) = x.eval v := mul_left_cancel₀ (two_ne_zero (α := ℤ)) (by
      rw [y.two_mul_eval, x.two_mul_eval, ← hM,
        show (Uᵀ * x.gramMatrix * U) *ᵥ (Uinv *ᵥ v) = Uᵀ *ᵥ (x.gramMatrix *ᵥ v) by
          rw [← Matrix.mulVec_mulVec, hUv, ← Matrix.mulVec_mulVec],
        Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hUv])
    exact hv ▸ hd (Uinv *ᵥ v)
  exact ⟨h1 h, h1 h.symm⟩

/-- Equivalent forms are positive definite together. -/
theorem Equiv.isPosDef_iff {f g : TernaryForm} (h : Equiv f g) : f.IsPosDef ↔ g.IsPosDef := by
  obtain ⟨e⟩ := (equiv_iff_nonempty_isometry f g).mp h
  rw [isPosDef_iff_toIntegralLattice, isPosDef_iff_toIntegralLattice]; exact e.isPosDef_iff

/-- Equivalent forms have equal representation counts. -/
theorem Equiv.reprCount_eq {f g : TernaryForm} (h : Equiv f g) (n : ℕ) :
    f.reprCount n = g.reprCount n := by
  obtain ⟨e⟩ := (equiv_iff_nonempty_isometry f g).mp h
  rw [reprCount_eq_representationNumber, reprCount_eq_representationNumber]
  exact e.representationNumber_eq (2 * n)

/-- The integral automorph group `Aut f` of `f`. -/
abbrev Aut (f : TernaryForm) : Type :=
  TauCeti.IntegralLattice.Isometry f.toIntegralLattice f.toIntegralLattice

/-- Identification of `Aut f` with unimodular matrices `U` satisfying `Uᵀ M_f U = M_f`. -/
noncomputable def autEquivMatrix (f : TernaryForm) : Aut f ≃
    {U : Matrix (Fin 3) (Fin 3) ℤ // IsUnit U.det ∧ Uᵀ * f.gramMatrix * U = f.gramMatrix} where
  toFun := matrixOfIsometry
  invFun U := (isometryOfMatrix U.val U.property.1 U.property.2).symm
  left_inv e := by
    apply TauCeti.IntegralLattice.Isometry.carrierEquiv_injective
    apply LinearEquiv.symm_bijective.injective; apply LinearEquiv.toLinearMap_injective
    apply f.toIntegralLatticeBasis.ext; intro i; dsimp only
    rw [← TauCeti.IntegralLattice.Isometry.carrierEquiv_symm,
      ← TauCeti.IntegralLattice.Isometry.carrierEquiv_symm,
      TauCeti.IntegralLattice.Isometry.symm_symm]
    simp only [LinearEquiv.coe_toLinearMap, carrierEquiv_isometryOfMatrix, matrixOfIsometry_apply,
      LinearMap.toMatrix_apply]
    exact f.toIntegralLatticeBasis.sum_repr (e.symm.carrierEquiv (f.toIntegralLatticeBasis i))
  right_inv U := by
    ext i j; dsimp only
    rw [matrixOfIsometry_apply, LinearMap.toMatrix_apply, LinearEquiv.coe_toLinearMap,
      TauCeti.IntegralLattice.Isometry.symm_symm, carrierEquiv_isometryOfMatrix, map_sum]
    simp [Finsupp.single_apply]

/-- For positive definite `f`, `Aut f` is finite. -/
theorem IsPosDef.finite_aut {f : TernaryForm} (hf : f.IsPosDef) : Finite (Aut f) :=
  (f.isPosDef_iff_toIntegralLattice.mp hf).finite_isometry

/-- Equivalent ternary forms have isomorphic automorph groups. -/
theorem Equiv.nonempty_aut_mulEquiv {f g : TernaryForm} (h : Equiv f g) :
    Nonempty (Aut f ≃* Aut g) :=
  let ⟨e⟩ := (equiv_iff_nonempty_isometry f g).mp h; ⟨e.conjMulEquiv⟩

/-- Equivalent ternary forms have automorph groups of equal cardinality. -/
theorem Equiv.natCard_aut_eq {f g : TernaryForm} (h : Equiv f g) :
    Nat.card (Aut f) = Nat.card (Aut g) :=
  let ⟨φ⟩ := h.nonempty_aut_mulEquiv; Nat.card_congr φ.toEquiv

/-! ### 5. Genus, local isotropy, and `G_{N, d, S}` -/

/-- Two ternary forms lie in the same genus if they are equivalent over `ℝ` and over `ℤ_[p]` for
every prime `p`. -/
def SameGenus (f g : TernaryForm) : Prop :=
  (∃ U : Matrix (Fin 3) (Fin 3) ℝ, IsUnit U.det ∧
    Uᵀ * f.gramMatrix.map (Int.cast : ℤ → ℝ) * U =
      g.gramMatrix.map (Int.cast : ℤ → ℝ)) ∧
  ∀ (p : ℕ) [Fact p.Prime], ∃ U : Matrix (Fin 3) (Fin 3) ℤ_[p], IsUnit U.det ∧
    Uᵀ * f.gramMatrix.map (Int.cast : ℤ → ℤ_[p]) * U =
      g.gramMatrix.map (Int.cast : ℤ → ℤ_[p])

@[simp, grind =] theorem sameGenus_iff {f g : TernaryForm} : f.SameGenus g ↔
    (∃ U : Matrix (Fin 3) (Fin 3) ℝ, IsUnit U.det ∧
      Uᵀ * f.gramMatrix.map (Int.cast : ℤ → ℝ) * U =
        g.gramMatrix.map (Int.cast : ℤ → ℝ)) ∧
    ∀ (p : ℕ) [Fact p.Prime], ∃ U : Matrix (Fin 3) (Fin 3) ℤ_[p], IsUnit U.det ∧
      Uᵀ * f.gramMatrix.map (Int.cast : ℤ → ℤ_[p]) * U =
        g.gramMatrix.map (Int.cast : ℤ → ℤ_[p]) := Iff.rfl

private theorem bilinForm_equivalent_iff_matrix_congr {R : Type*} [CommRing R] {n : ℕ}
    (M₁ M₂ : Matrix (Fin n) (Fin n) R) :
    (Matrix.toBilin' M₁).Equivalent (Matrix.toBilin' M₂) ↔
      ∃ U : Matrix (Fin n) (Fin n) R, IsUnit U.det ∧ Uᵀ * M₁ * U = M₂ := by
  constructor
  · rintro ⟨e⟩
    let U := LinearMap.toMatrix' (e.symm : (Fin n → R) →ₗ[R] Fin n → R)
    let V := LinearMap.toMatrix' (e : (Fin n → R) →ₗ[R] Fin n → R)
    have hUV : V * U = 1 := by
      rw [← LinearMap.toMatrix'_comp, ← LinearEquiv.coe_trans, show (e.symm.toLinearEquiv.trans
          e.toLinearEquiv : (Fin n → R) →ₗ[R] Fin n → R) = LinearMap.id by ext x; simp,
        LinearMap.toMatrix'_id]
    have hcomp : (Matrix.toBilin' M₁).comp (e.symm : (Fin n → R) →ₗ[R] Fin n → R)
        (e.symm : (Fin n → R) →ₗ[R] Fin n → R) = Matrix.toBilin' M₂ := by ext x y; simp
    exact ⟨U, isUnit_iff_exists_inv.mpr ⟨V.det, by
      rw [mul_comm, ← Matrix.det_mul, hUV, Matrix.det_one]⟩,
      by simpa [U] using congrArg LinearMap.BilinForm.toMatrix' hcomp⟩
  · rintro ⟨U, hU, hM⟩
    let e := Matrix.toLinearEquiv (Pi.basisFun R (Fin n)) U hU
    have hmat : LinearMap.toMatrix' (e : (Fin n → R) →ₗ[R] Fin n → R) = U := by
      ext i j; rw [LinearMap.toMatrix'_apply, LinearEquiv.coe_toLinearMap,
          Matrix.toLinearEquiv_apply]
      change (Matrix.toLin (Pi.basisFun R (Fin n)) (Pi.basisFun R (Fin n)) U
        (Pi.single j 1)) i = U i j
      rw [← Pi.basisFun_apply R (Fin n) j, Matrix.toLin_self]
      simp [Pi.basisFun_apply, Pi.single_apply]
    have hcomp : (Matrix.toBilin' M₁).comp (e : (Fin n → R) →ₗ[R] Fin n → R)
        (e : (Fin n → R) →ₗ[R] Fin n → R) = Matrix.toBilin' M₂ := by
      apply LinearMap.BilinForm.toMatrix'.injective
      rw [LinearMap.BilinForm.toMatrix'_comp, LinearMap.BilinForm.toMatrix'_toBilin',
        LinearMap.BilinForm.toMatrix'_toBilin', hmat, hM]
    exact ⟨⟨e.symm, fun x y ↦ by
      simpa using (LinearMap.congr_fun₂ hcomp (e.symm x) (e.symm y)).symm⟩⟩

private noncomputable def isometryEquivToBilin {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [Fintype ι] [DecidableEq ι] (B : LinearMap.BilinForm R M)
    (b : Module.Basis ι R M) {G : Matrix ι ι R} (hG : B.toMatrix b = G) :
    B.IsometryEquiv (Matrix.toBilin' G) where
  toLinearEquiv := b.equivFun
  map_app' x y := by
    rw [Matrix.toBilin'_apply', ← hG, B.apply_eq_dotProduct_toMatrix_mulVec b x y]; rfl

private theorem toQuadraticMap_baseChange_equiv (f : TernaryForm) (K : Type*) [Field K]
    [Algebra ℚ K] :
    (f.toIntegralLattice.form.baseChange K).toQuadraticMap.Equivalent
      ((Matrix.toBilin' (f.gramMatrix.map (Int.cast : ℤ → K))).toQuadraticMap) := by
  have hG : (f.toIntegralLattice.form.baseChange K).toMatrix
      ((Pi.basisFun ℚ (Fin 3)).baseChange K) = f.gramMatrix.map (Int.cast : ℤ → K) := by
    rw [LinearMap.BilinForm.toMatrix_baseChange]; ext i j
    simp only [Matrix.map_apply, LinearMap.BilinForm.toMatrix_apply, toIntegralLattice,
      TauCeti.IntegralLattice.form_ofGramMatrix_basisFun_basisFun, map_intCast]
  exact LinearMap.BilinForm.Equivalent.toQuadraticMap
    ⟨isometryEquivToBilin _ ((Pi.basisFun ℚ (Fin 3)).baseChange K) hG⟩

private theorem signature_real_toQuadraticForm'_eq (f : TernaryForm) :
    _root_.sigPos (Matrix.toBilin' (f.gramMatrix.map (Int.cast : ℤ → ℝ))).toQuadraticMap =
      f.toIntegralLattice.sigPos ∧
    _root_.sigNeg (Matrix.toBilin' (f.gramMatrix.map (Int.cast : ℤ → ℝ))).toQuadraticMap =
      f.toIntegralLattice.sigNeg := by
  let L := f.toIntegralLattice
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis
    (LinearMap.BilinForm.isSymm_iff.mp L.isSymm)
  let d : Fin (Module.finrank ℚ (Fin 3 → ℚ)) → ℚ := fun i ↦ L.form (v i) (v i)
  have hL_equiv : L.form.toQuadraticMap.Equivalent (QuadraticMap.weightedSumSquares ℚ d) :=
    ⟨QuadraticForm.isometryEquivWeightedSumSquares _ v
      (by rwa [QuadraticMap.associated_left_inverse ℚ fun x y ↦ L.isSymm.eq x y])⟩
  let Bℝ : LinearMap.BilinForm ℝ (ℝ ⊗[ℚ] (Fin 3 → ℚ)) := L.form.baseChange ℝ
  have hBℝ_symm : Bℝ.IsSymm := LinearMap.BilinForm.isSymm_iff.mpr
    (LinearMap.BilinForm.IsSymm.baseChange ℝ (LinearMap.BilinForm.isSymm_iff.mp L.isSymm))
  have hdim : Module.finrank ℚ (Fin 3 → ℚ) =
      Module.finrank ℝ (ℝ ⊗[ℚ] (Fin 3 → ℚ)) := by
    rw [Module.finrank_eq_card_basis (v.baseChange ℝ), Fintype.card_fin]
  let vℝ := (v.baseChange ℝ).reindex (finCongr hdim)
  have hQℝ : (QuadraticMap.associated (R := ℝ) Bℝ.toQuadraticMap).IsOrthoᵢ vℝ := by
    rw [QuadraticMap.associated_left_inverse ℝ fun x y ↦ hBℝ_symm.eq x y]
    intro i j hij; simp only [vℝ, Bℝ]; dsimp only [Function.onFun]
    rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply, Module.Basis.baseChange_apply,
      Module.Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul,
      hv (fun h ↦ hij ((finCongr hdim).symm.injective h)), zero_smul]
  have hBℝ_diag (i) : Bℝ.toQuadraticMap (vℝ i) = (d ((finCongr hdim).symm i) : ℝ) := by
    simp [vℝ, Bℝ, d, Module.Basis.baseChange_apply, LinearMap.BilinForm.baseChange_tmul]
  have hM_equiv :
      (Matrix.toBilin' (f.gramMatrix.map (Int.cast : ℤ → ℝ))).toQuadraticMap.Equivalent
      (QuadraticMap.weightedSumSquares ℝ (fun i ↦ (d ((finCongr hdim).symm i) : ℝ))) :=
    (f.toQuadraticMap_baseChange_equiv ℝ).symm.trans (by
      rw [← funext hBℝ_diag]
      exact ⟨QuadraticForm.isometryEquivWeightedSumSquares _ vℝ hQℝ⟩)
  have hpos : {i | 0 < (d ((finCongr hdim).symm i) : ℝ)}.ncard = {i | 0 < d i}.ncard := by
    simp_rw [Set.ncard_def]
    exact Nat.card_congr (Equiv.subtypeEquiv (finCongr hdim).symm (by simp))
  have hneg : {i | (d ((finCongr hdim).symm i) : ℝ) < 0}.ncard = {i | d i < 0}.ncard := by
    simp_rw [Set.ncard_def]
    exact Nat.card_congr (Equiv.subtypeEquiv (finCongr hdim).symm (by simp))
  exact ⟨by rw [hM_equiv.sigPos_eq, QuadraticForm.sigPos_weightedSumSquares, hpos,
      ← QuadraticForm.sigPos_weightedSumSquares, ← hL_equiv.sigPos_eq],
    by rw [hM_equiv.sigNeg_eq, QuadraticForm.sigNeg_weightedSumSquares, hneg,
      ← QuadraticForm.sigNeg_weightedSumSquares, ← hL_equiv.sigNeg_eq]⟩

/-- Bridge between `TernaryForm.SameGenus` and `TauCeti.IntegralLattice.SameGenus`. -/
theorem sameGenus_iff_toIntegralLattice (f g : TernaryForm) :
    f.SameGenus g ↔ f.toIntegralLattice.SameGenus g.toIntegralLattice := by
  rw [sameGenus_iff, TauCeti.IntegralLattice.sameGenus_iff]
  have hreal :
      (∃ U : Matrix (Fin 3) (Fin 3) ℝ, IsUnit U.det ∧
        Uᵀ * f.gramMatrix.map (Int.cast : ℤ → ℝ) * U =
          g.gramMatrix.map (Int.cast : ℤ → ℝ)) ↔
      f.toIntegralLattice.signature = g.toIntegralLattice.signature := by
    let M (h : TernaryForm) := h.gramMatrix.map (Int.cast : ℤ → ℝ)
    change (∃ U : Matrix (Fin 3) (Fin 3) ℝ, IsUnit U.det ∧ Uᵀ * M f * U = M g) ↔ _
    rw [← bilinForm_equivalent_iff_matrix_congr]
    have hfS := Matrix.isSymm_toBilin'_iff_isSymm.mpr
      (f.gramMatrix_isSymm.map (Int.cast : ℤ → ℝ))
    have hgS := Matrix.isSymm_toBilin'_iff_isSymm.mpr
      (g.gramMatrix_isSymm.map (Int.cast : ℤ → ℝ))
    rw [hfS.equivalent_iff_toQuadraticMap_equivalent hgS
        (mem_nonZeroDivisors_of_ne_zero two_ne_zero),
      QuadraticForm.equivalent_iff_finrank_eq_and_sigPos_eq_and_sigNeg_eq,
      (signature_real_toQuadraticForm'_eq f).1, (signature_real_toQuadraticForm'_eq f).2,
      (signature_real_toQuadraticForm'_eq g).1, (signature_real_toQuadraticForm'_eq g).2]
    have hsf := f.toIntegralLattice.signature_sum_eq_finrank
    have hsg := g.toIntegralLattice.signature_sum_eq_finrank
    rw [Module.finrank_fin_fun] at hsf hsg
    exact ⟨fun ⟨_, hp, hn⟩ ↦ Prod.ext hp
      (Prod.ext (by omega : f.toIntegralLattice.sigNull = g.toIntegralLattice.sigNull) hn),
      fun hsig ↦ by simp only [Prod.mk.injEq] at hsig; exact ⟨rfl, hsig.1, hsig.2.2⟩⟩
  have hpadic (p : ℕ) [Fact p.Prime] :
      (∃ U : Matrix (Fin 3) (Fin 3) ℤ_[p], IsUnit U.det ∧
        Uᵀ * f.gramMatrix.map (Int.cast : ℤ → ℤ_[p]) * U =
          g.gramMatrix.map (Int.cast : ℤ → ℤ_[p])) ↔
      (f.toIntegralLattice.localIntegralForm p).Equivalent
        (g.toIntegralLattice.localIntegralForm p) := by
    rw [← bilinForm_equivalent_iff_matrix_congr]
    have hiso (h : TernaryForm) : (h.toIntegralLattice.localIntegralForm p).IsometryEquiv
        (Matrix.toBilin' (h.gramMatrix.map (Int.cast : ℤ → ℤ_[p]))) :=
      isometryEquivToBilin _ (h.toIntegralLatticeBasis.baseChange ℤ_[p]) (by
        rw [TauCeti.IntegralLattice.toMatrix_localIntegralForm,
          h.gramMatrix_toIntegralLatticeBasis])
    exact ⟨fun ⟨e⟩ ↦ ⟨((hiso f).trans e).trans (hiso g).symm⟩,
      fun ⟨e⟩ ↦ ⟨((hiso f).symm.trans e).trans (hiso g)⟩⟩
  exact and_congr hreal (forall_congr' fun p ↦
    ⟨fun h _ ↦ (hpadic p).mp h, fun h ↦ (hpadic p).mpr h⟩)

@[refl] theorem SameGenus.refl (f : TernaryForm) : f.SameGenus f :=
  (sameGenus_iff_toIntegralLattice f f).mpr (TauCeti.IntegralLattice.SameGenus.refl _)

@[symm] theorem SameGenus.symm {f g : TernaryForm} (h : f.SameGenus g) : g.SameGenus f :=
  (sameGenus_iff_toIntegralLattice g f).mpr ((sameGenus_iff_toIntegralLattice f g).mp h).symm

@[trans] theorem SameGenus.trans {f g h : TernaryForm} (h1 : f.SameGenus g)
    (h2 : g.SameGenus h) : f.SameGenus h :=
  (sameGenus_iff_toIntegralLattice f h).mpr
    (((sameGenus_iff_toIntegralLattice f g).mp h1).trans
      ((sameGenus_iff_toIntegralLattice g h).mp h2))

/-- Equivalent ternary forms lie in the same genus. -/
theorem Equiv.sameGenus {f g : TernaryForm} (h : Equiv f g) : f.SameGenus g :=
  let ⟨e⟩ := (equiv_iff_nonempty_isometry f g).mp h
  (sameGenus_iff_toIntegralLattice f g).mpr e.sameGenus

/-- Forms in the same genus have equal discriminants. -/
theorem SameGenus.discriminant_eq {f g : TernaryForm} (h : f.SameGenus g) :
    f.discriminant = g.discriminant := by
  have hdet := ((sameGenus_iff_toIntegralLattice f g).mp h).determinant_eq
  rw [toIntegralLattice_determinant, toIntegralLattice_determinant] at hdet; omega

/-- Forms in the same genus are positive definite together. -/
theorem SameGenus.isPosDef_iff {f g : TernaryForm} (h : f.SameGenus g) :
    f.IsPosDef ↔ g.IsPosDef := by
  rw [isPosDef_iff_toIntegralLattice, isPosDef_iff_toIntegralLattice]
  exact ((sameGenus_iff_toIntegralLattice f g).mp h).isPosDef_iff

/-- `f` is isotropic at `p` if `f(v) = 0` for some nonzero `v : Fin 3 → ℚ_[p]`. -/
def IsIsotropicAt (f : TernaryForm) (p : ℕ) [Fact p.Prime] : Prop :=
  ∃ v : Fin 3 → ℚ_[p], v ≠ 0 ∧ f.evalPadic p v = 0

@[simp, grind =] theorem isIsotropicAt_iff {f : TernaryForm} (p : ℕ) [Fact p.Prime] :
    f.IsIsotropicAt p ↔ ∃ v : Fin 3 → ℚ_[p], v ≠ 0 ∧ f.evalPadic p v = 0 := Iff.rfl

/-- `f.IsIsotropicAt p` holds iff the completed rational form of `f.toIntegralLattice` at `p`
is isotropic. -/
theorem isIsotropicAt_iff_not_anisotropic_completedRationalForm (f : TernaryForm)
    (p : ℕ) [Fact p.Prime] : f.IsIsotropicAt p ↔
      ¬ (f.toIntegralLattice.completedRationalForm p).toQuadraticMap.Anisotropic := by
  let Qp : QuadraticForm ℚ_[p] (Fin 3 → ℚ_[p]) :=
    (Matrix.toBilin' (f.gramMatrix.map (Int.cast : ℤ → ℚ_[p]))).toQuadraticMap
  have heq : (f.toIntegralLattice.completedRationalForm p).toQuadraticMap.Equivalent Qp := by
    rw [TauCeti.IntegralLattice.completedRationalForm_def]
    exact f.toQuadraticMap_baseChange_equiv ℚ_[p]
  rw [heq.anisotropic_iff, QuadraticMap.not_anisotropic_iff_exists]
  refine exists_congr fun v ↦ and_congr Iff.rfl ?_
  have hval : Qp v = 2 * f.evalPadic p v := by
    rw [evalPadic, f.two_mul_evalOver v]
    simp only [Qp, LinearMap.BilinMap.toQuadraticMap_apply, Matrix.toBilin'_apply']
  exact ⟨fun h ↦ by rw [hval, h, mul_zero],
    fun h ↦ (mul_eq_zero.mp (hval ▸ h)).resolve_left two_ne_zero⟩

/-- Local isotropy at `p` is invariant under `SameGenus`. -/
theorem SameGenus.isIsotropicAt_iff {f g : TernaryForm} (h : f.SameGenus g)
    (p : ℕ) [Fact p.Prime] : f.IsIsotropicAt p ↔ g.IsIsotropicAt p := by
  rw [isIsotropicAt_iff_not_anisotropic_completedRationalForm,
    isIsotropicAt_iff_not_anisotropic_completedRationalForm]
  exact not_congr ((sameGenus_iff_toIntegralLattice f g).mp h |>.completedRationalForm_equivalent
    p).toQuadraticMap.anisotropic_iff

/-- Local isotropy at `p` is invariant under `Equiv`. -/
theorem Equiv.isIsotropicAt_iff {f g : TernaryForm} (h : Equiv f g) (p : ℕ) [Fact p.Prime] :
    f.IsIsotropicAt p ↔ g.IsIsotropicAt p := h.sameGenus.isIsotropicAt_iff p

/-- Local isotropy at `p`, well-defined on equivalence classes `FormClass`. -/
def IsIsotropicAtClass (c : FormClass) (p : ℕ) [Fact p.Prime] : Prop :=
  Quotient.liftOn c (fun f ↦ f.IsIsotropicAt p) (fun _ _ h ↦ propext (h.isIsotropicAt_iff p))

@[simp, grind =] theorem isIsotropicAtClass_toClass (f : TernaryForm) (p : ℕ) [Fact p.Prime] :
    IsIsotropicAtClass (toClass f) p ↔ f.IsIsotropicAt p := Iff.rfl

/-- The set `G_{N, d, S}` of equivalence classes of primitive positive definite ternary forms of
level `N`, discriminant `d`, anisotropic precisely at primes `p ∈ S`. -/
def GenusClassSet (N d : ℕ) (S : Finset ℕ) : Set FormClass :=
  {c : FormClass | ∃ f : TernaryForm, c = toClass f ∧ f.IsPrimitive ∧ f.IsPosDef ∧
    f.level = N ∧ f.discriminant = (d : ℤ) ∧
    ∀ (p : ℕ) [Fact p.Prime], ¬ f.IsIsotropicAt p ↔ p ∈ S}

@[simp, grind =] theorem mem_genusClassSet_iff {N d : ℕ} {S : Finset ℕ} {c : FormClass} :
    c ∈ GenusClassSet N d S ↔
      ∃ f : TernaryForm, c = toClass f ∧ f.IsPrimitive ∧ f.IsPosDef ∧
        f.level = N ∧ f.discriminant = (d : ℤ) ∧
        ∀ (p : ℕ) [Fact p.Prime], ¬ f.IsIsotropicAt p ↔ p ∈ S := Iff.rfl

/-- Every genus class set `G_{N, d, S}` of positive definite forms is finite. -/
theorem finite_genusClassSet (N d : ℕ) (S : Finset ℕ) : (GenusClassSet N d S).Finite := by
  have hrep : ∀ c : GenusClassSet N d S, ∃ f : TernaryForm,
      c.val = toClass f ∧ f.IsPosDef ∧ f.discriminant = (d : ℤ) :=
    fun ⟨_, f, rfl, _, hpos, _, hd, _⟩ ↦ ⟨f, rfl, hpos, hd⟩
  choose rep hrep_eq hrep_pos hrep_det using hrep
  refine Set.finite_coe_iff.mp (TauCeti.IntegralLattice.finite_of_pairwise_isEmpty_isometry
    (fun c ↦ (rep c).toIntegralLattice)
    (fun c ↦ isPosDef_iff_toIntegralLattice (rep c) |>.mp (hrep_pos c))
    (fun c ↦ by rw [(rep c).toIntegralLattice.finrank_carrier, Module.finrank_fin_fun])
    (fun c ↦ by rw [toIntegralLattice_determinant, hrep_det c])
    (fun c₁ c₂ hne ↦ ⟨fun e ↦ hne (Subtype.ext (by
      rw [hrep_eq c₁, hrep_eq c₂, toClass_eq_toClass_iff, equiv_iff_nonempty_isometry]
      exact ⟨e⟩))⟩))

/-! ### 6. Witness: the sum of three squares `(1, 1, 1, 0, 0, 0)` -/

/-- The sum-of-three-squares ternary form `x^2 + y^2 + z^2 = (1, 1, 1, 0, 0, 0)`. -/
def sumThreeSquaresForm : TernaryForm := ⟨1, 1, 1, 0, 0, 0⟩

private theorem sumThreeSquares_evalPadic (p : ℕ) [Fact p.Prime] (v : Fin 3 → ℚ_[p]) :
    sumThreeSquaresForm.evalPadic p v = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  simp [sumThreeSquaresForm, evalPadic_apply]

private theorem not_sumThreeSquares_isIsotropicAt_two :
    ¬ sumThreeSquaresForm.IsIsotropicAt 2 := by
  rintro ⟨v, hv, hev⟩; rw [sumThreeSquares_evalPadic] at hev
  have hne : TauCeti.hilbertSymbol (-1 : ℚ_[2]ˣ) (-1) ≠ 1 := by
    rw [TauCeti.hilbertSymbol_neg_one_neg_one_padicTwo]; decide
  rw [ne_eq, TauCeti.hilbertSymbol_eq_one_iff] at hne
  apply hne; simp only [Units.val_neg, Units.val_one]
  by_cases hv2 : v 2 = 0
  · simp only [hv2, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hev
    by_cases hv1 : v 1 = 0
    · have hv0 : v 0 = 0 := sq_eq_zero_iff.mp (by simpa [hv1] using hev)
      exact False.elim (hv (funext fun i ↦ by fin_cases i <;> assumption))
    · refine ⟨v 0 / v 1, 0, ?_⟩; field_simp [hv1]; linear_combination -hev
  · refine ⟨v 0 / v 2, v 1 / v 2, ?_⟩; field_simp [hv2]; linear_combination -hev

private theorem sumThreeSquares_isIsotropicAt_of_ne_two (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    sumThreeSquaresForm.IsIsotropicAt p := by
  have hpnd : ¬ (p : ℤ) ∣ (-1 : ℤ) := fun hdvd ↦ by
    have hp2 := (Fact.out : p.Prime).two_le
    have h1 := Int.le_of_dvd (by decide : (0 : ℤ) < 1) (dvd_neg.mp hdvd); omega
  have h1 : TauCeti.hilbertSymbol (-1 : ℚ_[p]ˣ) (-1) = 1 := by
    simpa using TauCeti.Padic.hilbertSymbol_intCast_intCast_eq_one (p := p) hp hpnd hpnd
  obtain ⟨x, y, hxy⟩ := (TauCeti.hilbertSymbol_eq_one_iff (-1 : ℚ_[p]ˣ) (-1)).mp h1
  refine ⟨![x, y, 1], fun h ↦ one_ne_zero (congrFun h 2), ?_⟩
  rw [sumThreeSquares_evalPadic]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_pow]
  have hxy' : (-1 : ℚ_[p]) = x ^ 2 - (-1 : ℚ_[p]) * y ^ 2 := by simpa using hxy
  linear_combination -hxy'

private theorem natCard_aut_sumThreeSquaresForm : Nat.card (Aut sumThreeSquaresForm) = 48 := by
  have hgm : sumThreeSquaresForm.gramMatrix = (2 : ℤ) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sumThreeSquaresForm, gramMatrix_apply]
  have horth (U : Matrix (Fin 3) (Fin 3) ℤ) : Uᵀ * sumThreeSquaresForm.gramMatrix * U =
      sumThreeSquaresForm.gramMatrix ↔ Uᵀ * U = 1 := by
    rw [hgm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    exact ⟨fun h ↦ Matrix.ext fun i j ↦ mul_left_cancel₀ (two_ne_zero (α := ℤ))
      (by simpa using congrFun (congrFun h i) j), fun h ↦ by rw [h]⟩
  have hsq1 {a b c : ℤ} (h : a ^ 2 + b ^ 2 + c ^ 2 = 1) :
      (a ^ 2 = 1 ∧ b = 0 ∧ c = 0) ∨ (a = 0 ∧ b ^ 2 = 1 ∧ c = 0) ∨
        (a = 0 ∧ b = 0 ∧ c ^ 2 = 1) := by
    have hbd : -1 ≤ a ∧ a ≤ 1 ∧ -1 ≤ b ∧ b ≤ 1 ∧ -1 ≤ c ∧ c ≤ 1 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    rcases hbd with ⟨_, _, _, _, _, _⟩
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all
  let colIdx (U : Matrix (Fin 3) (Fin 3) ℤ) (j : Fin 3) : Fin 3 :=
    if U 0 j ≠ 0 then 0 else if U 1 j ≠ 0 then 1 else 2
  have hcol (U : Matrix (Fin 3) (Fin 3) ℤ) (hU : Uᵀ * U = 1) (j : Fin 3) :
      U (colIdx U j) j ^ 2 = 1 ∧ ∀ i : Fin 3, i ≠ colIdx U j → U i j = 0 := by
    have hjj : U 0 j ^ 2 + U 1 j ^ 2 + U 2 j ^ 2 = 1 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using congrFun (congrFun hU j) j
    rcases hsq1 hjj with ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩ | ⟨h0, h1, h2⟩
    · have h0ne : U 0 j ≠ 0 := fun hz ↦ by simp [hz] at h0
      rw [show colIdx U j = 0 by simp [colIdx, h0ne]]
      exact ⟨h0, fun i hi ↦ by fin_cases i <;> simp_all⟩
    · have h1ne : U 1 j ≠ 0 := fun hz ↦ by simp [hz] at h1
      rw [show colIdx U j = 1 by simp [colIdx, h0, h1ne]]
      exact ⟨h1, fun i hi ↦ by fin_cases i <;> simp_all⟩
    · rw [show colIdx U j = 2 by simp [colIdx, h0, h1]]
      exact ⟨h2, fun i hi ↦ by fin_cases i <;> simp_all⟩
  have hinj (U : Matrix (Fin 3) (Fin 3) ℤ) (hU : Uᵀ * U = 1) :
      Function.Injective (colIdx U) := by
    intro j k hjk; by_contra hne
    have hsum : ∑ i : Fin 3, U i j * U i k = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_three, hne] using congrFun (congrFun hU j) k
    have hj := hcol U hU j; have hk := hcol U hU k
    rw [Finset.sum_eq_single (colIdx U j) (fun i _ hi ↦ by rw [hj.2 i hi, zero_mul]) (by simp)]
      at hsum
    rw [← hjk] at hk
    have hsq := congrArg (· ^ 2) hsum; rw [mul_pow, hj.1, hk.1] at hsq; simp at hsq
  let signMat (p : Equiv.Perm (Fin 3) × (Fin 3 → Bool)) : Matrix (Fin 3) (Fin 3) ℤ :=
    Matrix.of fun i j ↦ if i = p.1 j then (if p.2 j then 1 else -1) else 0
  let S := {U : Matrix (Fin 3) (Fin 3) ℤ //
    IsUnit U.det ∧ Uᵀ * sumThreeSquaresForm.gramMatrix * U = sumThreeSquaresForm.gramMatrix}
  have hS : S ≃ (Equiv.Perm (Fin 3) × (Fin 3 → Bool)) :=
    { toFun := fun U ↦ (Equiv.ofBijective (colIdx U.val)
        (Finite.injective_iff_bijective.mp (hinj U.val ((horth U.val).mp U.property.2))),
        fun j ↦ decide (U.val (colIdx U.val j) j = 1))
      invFun := fun p ↦ ⟨signMat p, by
        have hUU : (signMat p)ᵀ * signMat p = 1 := by
          ext j k; by_cases hjk : j = k
          · subst hjk; simp only [signMat, Matrix.mul_apply, Matrix.transpose_apply,
              Matrix.of_apply, Matrix.one_apply_eq]; cases p.2 j <;> simp
          · have hpjk : p.1 j ≠ p.1 k := fun h ↦ hjk (p.1.injective h)
            simp only [signMat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply,
              Matrix.one_apply_ne hjk]
            exact Finset.sum_eq_zero fun i _ ↦ by by_cases hij : i = p.1 j <;> simp [hij, hpjk]
        refine ⟨isUnit_iff_exists_inv.mpr ⟨_, by
          simpa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] using
            congrArg Matrix.det hUU⟩, (horth _).mpr hUU⟩⟩
      left_inv := fun U ↦ by
        have hU := (horth U.val).mp U.property.2; ext i j
        simp only [signMat, Matrix.of_apply, Equiv.ofBijective_apply]
        by_cases hij : i = colIdx U.val j
        · subst hij; rcases sq_eq_one_iff.mp (hcol U.val hU j).1 with h1 | h1 <;> simp [h1]
        · simp [hij, (hcol U.val hU j).2 i hij]
      right_inv := fun p ↦ by
        have hcj (j : Fin 3) : colIdx (signMat p) j = p.1 j := by
          generalize hpj : p.1 j = k
          fin_cases k <;> cases hpb : p.2 j <;> simp [signMat, colIdx, hpj, hpb]
        ext j
        · simp [hcj]
        · simp only [hcj, signMat, Matrix.of_apply, ite_true]; cases p.2 j <;> simp }
  rw [Nat.card_congr (autEquivMatrix sumThreeSquaresForm), Nat.card_congr hS,
    Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_perm, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_fin]
  decide

/-- Witness verifying all invariants of `x^2 + y^2 + z^2`: discriminant `4`, divisor `4`, level `4`,
primitive, positive definite, anisotropic at `2`, isotropic at odd primes, and `48` automorphs. -/
theorem sum_three_squares_witness :
    sumThreeSquaresForm.discriminant = 4 ∧
    sumThreeSquaresForm.divisor = 4 ∧
    sumThreeSquaresForm.level = 4 ∧
    sumThreeSquaresForm.IsPosDef ∧
    sumThreeSquaresForm.IsPrimitive ∧
    ¬ sumThreeSquaresForm.IsIsotropicAt 2 ∧
    (∀ (p : ℕ) [Fact p.Prime], p ≠ 2 → sumThreeSquaresForm.IsIsotropicAt p) ∧
    Nat.card (Aut sumThreeSquaresForm) = 48 :=
  ⟨by decide, by decide, by decide, (isPosDef_iff_sylvester _).mpr (by decide),
    by simp [sumThreeSquaresForm], not_sumThreeSquares_isIsotropicAt_two,
    sumThreeSquares_isIsotropicAt_of_ne_two, natCard_aut_sumThreeSquaresForm⟩

end TernaryForm

end TernaryIntegral

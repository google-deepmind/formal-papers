module

public import PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic Riemann Theta Functions with Characteristics and Analytic Weil Sets

This module develops the complex-analytic theory of Riemann theta functions on the Siegel upper
half-space `Matrix.SiegelUpperHalfSpace (Fin g)` (from
`PaperLib.AlgebraicGeometry.HodgeStructure.SiegelSpace.Basic`):

1. **Analytic Symplectic and Asymmetric Pairings**:
   For period matrix $\Omega \in \mathfrak{H}_g$ and $N \in \mathbb{N}$, we define the analytic
   asymmetric pairing $d_N(\Omega x_1 + y_1, \Omega x_2 + y_2) = \exp(-2\pi i N ({}^t x_1 y_2))$
   and analytic Weil pairing
   $\langle \Omega x_1 + y_1, \Omega x_2 + y_2 \rangle = \exp(-2\pi i N ({}^t x_1 y_2 -
   {}^t x_2 y_1))$, proving skew-symmetry, alternation, bi-multiplicativity, splitting
   $d_N(u, v)/d_N(v, u) = \langle u, v \rangle$, and $N$-th root of unity values on
   $\frac{1}{N}\Lambda_\Omega$.
2. **Quasi-Periodic Fundamental Theta Functions and Characteristics**:
   We define `IsFundamentalTheta` capturing the lattice quasi-periodicity law
   $\theta(z + \Omega m + n) = \exp(-\pi i\, {}^t m \Omega m - 2\pi i\, {}^t m z)\, \theta(z)$
   for all $m, n \in \mathbb{Z}^g$, construct `thetaChar`
   $\theta\begin{bsmallmatrix}a\\b\end{bsmallmatrix}(z, \Omega) =
   \exp(\pi i\, {}^t a \Omega a + 2\pi i\, {}^t a(z + b))\, \theta(z + \Omega a + b)$, and prove
   its lattice quasi-periodicity, integer characteristic shift law
   $\theta\begin{bsmallmatrix}a+m\\b+n\end{bsmallmatrix} = \exp(2\pi i\, {}^t a n)\,
   \theta\begin{bsmallmatrix}a\\b\end{bsmallmatrix}$, and half-integer reflection laws.
3. **Analytic Level-$N$ Weil Functions**:
   We define $f_{(a, b)}(z) = (\theta\begin{bsmallmatrix}a\\b\end{bsmallmatrix}(z, \Omega) /
   \theta\begin{bsmallmatrix}0\\0\end{bsmallmatrix}(z, \Omega))^N$, proving $\Lambda_\Omega$-
   periodicity, invariance under integer characteristic shifts $(a, b) \mapsto (a + m, b + n)$,
   and the exact normal Weil set cocycle relation $f_{(a_1, b_1)}(z)
   f_{(a_2, b_2)}(z + \Omega a_1 + b_1) = d_N(\Omega a_1 + b_1, \Omega a_2 + b_2)
   f_{(a_1 + a_2, b_1 + b_2)}(z)$.
4. **Convergent Classical Riemann Theta Series & Siegel Model Witness**:
   We construct the explicit convergent Gaussian-lattice series `oneDimTheta` and genus-$g$
   diagonal Siegel theta function `siegelModelTheta`, proving `IsFundamentalTheta` and
   non-vanishing at $z = 0$ as domain-authentic `[Nontrivial]` witnesses.

## Main declarations

- `AlgebraicGeometry.complexDot`, `AlgebraicGeometry.quadOmega`, `AlgebraicGeometry.bilinOmega`,
  `AlgebraicGeometry.latticePoint`.
- `AlgebraicGeometry.analyticAsymmetricPairing`, `AlgebraicGeometry.analyticWeilPairing`,
  `AlgebraicGeometry.analyticAsymmetricPairing_div_swap`,
  `AlgebraicGeometry.analyticWeilPairing_pow_N_eq_one`.
- `AlgebraicGeometry.IsFundamentalTheta`, `AlgebraicGeometry.thetaChar`,
  `AlgebraicGeometry.thetaChar_add_latticePoint`, `AlgebraicGeometry.thetaChar_add_int_char`.
- `AlgebraicGeometry.analyticWeilFunc`, `AlgebraicGeometry.analyticWeilFunc_add_latticePoint`,
  `AlgebraicGeometry.analyticWeilFunc_add_int_char`, `AlgebraicGeometry.analyticWeilFunc_cocycle`.
- `AlgebraicGeometry.siegelModelTheta`, `AlgebraicGeometry.isFundamentalTheta_siegelModelTheta`.
-/

public section

namespace AlgebraicGeometry

open scoped BigOperators Matrix

/-! ### Complex Bilinear Forms and Analytic Weil Pairings -/

section AnalyticPairings

/-- Standard dot product `∑ i, u i * v i` on `Fin g → R`. -/
def complexDot {R : Type*} [CommRing R] (g : ℕ) (u v : Fin g → R) : R :=
  ∑ i : Fin g, u i * v i

/-- Unfolding identity for `complexDot`. -/
theorem complexDot_def {R : Type*} [CommRing R] (g : ℕ) (u v : Fin g → R) :
    complexDot g u v = ∑ i : Fin g, u i * v i := (rfl)

@[simp, grind =]
lemma complexDot_apply {R : Type*} [CommRing R] (g : ℕ) (u v : Fin g → R) :
    complexDot g u v = ∑ i : Fin g, u i * v i := (rfl)

theorem complexDot_comm {R : Type*} [CommRing R] (g : ℕ) (u v : Fin g → R) :
    complexDot g u v = complexDot g v u := by
  simp only [complexDot_apply]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

@[grind =]
lemma complexDot_zero_left {R : Type*} [CommRing R] (g : ℕ) (v : Fin g → R) :
    complexDot g 0 v = 0 := by
  simp [complexDot_apply]

@[grind =]
lemma complexDot_zero_right {R : Type*} [CommRing R] (g : ℕ) (u : Fin g → R) :
    complexDot g u 0 = 0 := by
  simp [complexDot_apply]

theorem complexDot_add_left {R : Type*} [CommRing R] (g : ℕ) (u₁ u₂ v : Fin g → R) :
    complexDot g (u₁ + u₂) v = complexDot g u₁ v + complexDot g u₂ v := by
  simp only [complexDot_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem complexDot_add_right {R : Type*} [CommRing R] (g : ℕ) (u v₁ v₂ : Fin g → R) :
    complexDot g u (v₁ + v₂) = complexDot g u v₁ + complexDot g u v₂ := by
  simp only [complexDot_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The bilinear form `${}^t u \Omega v$` associated to a matrix `Ω : Matrix (Fin g) (Fin g) ℂ`. -/
def bilinOmega (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ) : ℂ :=
  complexDot g u (Ω.mulVec v)

/-- Unfolding identity for `bilinOmega`. -/
theorem bilinOmega_def (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ) :
    bilinOmega g Ω u v = complexDot g u (Ω.mulVec v) := (rfl)

@[simp, grind =]
lemma bilinOmega_apply (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (u v : Fin g → ℂ) :
    bilinOmega g Ω u v = complexDot g u (Ω.mulVec v) := (rfl)

theorem bilinOmega_symm (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm)
    (u v : Fin g → ℂ) :
    bilinOmega g Ω u v = bilinOmega g Ω v u := by
  simp only [bilinOmega_apply, complexDot_apply, Matrix.mulVec, dotProduct, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : Ω j i = Ω i j := by
    have h := congrFun (congrFun hΩ i) j
    simpa [Matrix.transpose_apply] using h
  rw [hij]
  ring

/-- The quadratic form `${}^t u \Omega u$` associated to `Ω : Matrix (Fin g) (Fin g) ℂ`. -/
def quadOmega (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℂ) : ℂ :=
  bilinOmega g Ω u u

/-- Unfolding identity for `quadOmega`. -/
theorem quadOmega_def (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℂ) :
    quadOmega g Ω u = bilinOmega g Ω u u := (rfl)

@[simp, grind =]
lemma quadOmega_apply (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (u : Fin g → ℂ) :
    quadOmega g Ω u = bilinOmega g Ω u u := (rfl)

theorem quadOmega_add (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm)
    (u v : Fin g → ℂ) :
    quadOmega g Ω (u + v) = quadOmega g Ω u + 2 * bilinOmega g Ω u v + quadOmega g Ω v := by
  simp only [quadOmega_apply, bilinOmega_apply, Matrix.mulVec_add, complexDot_add_left,
    complexDot_add_right]
  have hsym : complexDot g v (Ω.mulVec u) = complexDot g u (Ω.mulVec v) :=
    bilinOmega_symm g hΩ v u
  rw [hsym]
  ring

/-- Lattice translation vector `Ω m + n ∈ ℂ^g` associated to `(m, n) ∈ (ℂ^g)^2`. -/
def latticePoint (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (m n : Fin g → ℂ) : Fin g → ℂ :=
  Ω.mulVec m + n

/-- Unfolding identity for `latticePoint`. -/
theorem latticePoint_def (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (m n : Fin g → ℂ) :
    latticePoint g Ω m n = Ω.mulVec m + n := (rfl)

@[simp, grind =]
lemma latticePoint_apply (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (m n : Fin g → ℂ) :
    latticePoint g Ω m n = Ω.mulVec m + n := (rfl)

@[grind =]
lemma latticePoint_zero (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) :
    latticePoint g Ω 0 0 = 0 := by
  simp [latticePoint_apply]

theorem latticePoint_add (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (m₁ n₁ m₂ n₂ : Fin g → ℂ) :
    latticePoint g Ω (m₁ + m₂) (n₁ + n₂) =
      latticePoint g Ω m₁ n₁ + latticePoint g Ω m₂ n₂ := by
  simp only [latticePoint_apply, Matrix.mulVec_add]
  ext i
  simp only [Pi.add_apply]
  ring

/-- The analytic asymmetric bilinear pairing
`d_N(Ω x₁ + y₁, Ω x₂ + y₂) = exp(-2π i N ({}^t x₁ y₂))`. -/
noncomputable def analyticAsymmetricPairing (g N : ℕ)
    (u v : (Fin g → ℂ) × (Fin g → ℂ)) : ℂ :=
  Complex.exp (-2 * ↑Real.pi * Complex.I * ↑N * complexDot g u.1 v.2)

/-- Unfolding identity for `analyticAsymmetricPairing`. -/
theorem analyticAsymmetricPairing_def (g N : ℕ) (u v : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticAsymmetricPairing g N u v =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑N * complexDot g u.1 v.2) := (rfl)

@[simp, grind =]
lemma analyticAsymmetricPairing_apply (g N : ℕ) (u v : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticAsymmetricPairing g N u v =
      Complex.exp (-2 * ↑Real.pi * Complex.I * ↑N * complexDot g u.1 v.2) := (rfl)

/-- The analytic Weil pairing
`⟨Ω x₁ + y₁, Ω x₂ + y₂⟩ = exp(-2π i N ({}^t x₁ y₂ - {}^t x₂ y₁))`. -/
noncomputable def analyticWeilPairing (g N : ℕ)
    (u v : (Fin g → ℂ) × (Fin g → ℂ)) : ℂ :=
  Complex.exp
    (-2 * ↑Real.pi * Complex.I * ↑N * (complexDot g u.1 v.2 - complexDot g v.1 u.2))

/-- Unfolding identity for `analyticWeilPairing`. -/
theorem analyticWeilPairing_def (g N : ℕ) (u v : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticWeilPairing g N u v =
      Complex.exp
        (-2 * ↑Real.pi * Complex.I * ↑N * (complexDot g u.1 v.2 - complexDot g v.1 u.2)) := (rfl)

@[simp, grind =]
lemma analyticWeilPairing_apply (g N : ℕ) (u v : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticWeilPairing g N u v =
      Complex.exp
        (-2 * ↑Real.pi * Complex.I * ↑N * (complexDot g u.1 v.2 - complexDot g v.1 u.2)) := (rfl)

theorem analyticAsymmetricPairing_div_swap (g N : ℕ) (u v : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticAsymmetricPairing g N u v / analyticAsymmetricPairing g N v u =
      analyticWeilPairing g N u v := by
  simp only [analyticAsymmetricPairing_apply, analyticWeilPairing_apply, ← Complex.exp_sub]
  congr 1
  ring

@[grind =]
lemma analyticWeilPairing_self (g N : ℕ) (u : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticWeilPairing g N u u = 1 := by
  simp [analyticWeilPairing_apply]

theorem analyticWeilPairing_swap (g N : ℕ) (u v : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticWeilPairing g N v u = (analyticWeilPairing g N u v)⁻¹ := by
  simp only [analyticWeilPairing_apply, ← Complex.exp_neg]
  congr 1
  ring

theorem analyticAsymmetricPairing_add_left (g N : ℕ) (u₁ u₂ v : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticAsymmetricPairing g N (u₁ + u₂) v =
      analyticAsymmetricPairing g N u₁ v * analyticAsymmetricPairing g N u₂ v := by
  simp only [analyticAsymmetricPairing_apply, Prod.fst_add, complexDot_add_left, ← Complex.exp_add]
  congr 1
  ring

theorem analyticAsymmetricPairing_add_right (g N : ℕ) (u v₁ v₂ : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticAsymmetricPairing g N u (v₁ + v₂) =
      analyticAsymmetricPairing g N u v₁ * analyticAsymmetricPairing g N u v₂ := by
  simp only [analyticAsymmetricPairing_apply, Prod.snd_add, complexDot_add_right, ← Complex.exp_add]
  congr 1
  ring

theorem analyticWeilPairing_add_left (g N : ℕ) (u₁ u₂ v : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticWeilPairing g N (u₁ + u₂) v =
      analyticWeilPairing g N u₁ v * analyticWeilPairing g N u₂ v := by
  simp only [analyticWeilPairing_apply, Prod.fst_add, Prod.snd_add, complexDot_add_left,
    complexDot_add_right, ← Complex.exp_add]
  congr 1
  ring

theorem analyticWeilPairing_add_right (g N : ℕ) (u v₁ v₂ : (Fin g → ℂ) × (Fin g → ℂ)) :
    analyticWeilPairing g N u (v₁ + v₂) =
      analyticWeilPairing g N u v₁ * analyticWeilPairing g N u v₂ := by
  simp only [analyticWeilPairing_apply, Prod.fst_add, Prod.snd_add, complexDot_add_left,
    complexDot_add_right, ← Complex.exp_add]
  congr 1
  ring

/-- For $N$-torsion coordinates `(x₁/N, y₁/N)` and `(x₂/N, y₂/N)` with `N ≠ 0`, the analytic Weil
pairing takes values in `μ_N`. -/
theorem analyticWeilPairing_pow_N_eq_one (g : ℕ) {N : ℕ} (hN : N ≠ 0)
    (x₁ y₁ x₂ y₂ : Fin g → ℤ) :
    (analyticWeilPairing g N
      (fun i ↦ (x₁ i : ℂ) / (N : ℂ), fun i ↦ (y₁ i : ℂ) / (N : ℂ))
      (fun i ↦ (x₂ i : ℂ) / (N : ℂ), fun i ↦ (y₂ i : ℂ) / (N : ℂ))) ^ N = 1 := by
  rw [analyticWeilPairing_apply, ← Complex.exp_natCast_mul]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  have hterm : ∀ a b : Fin g → ℤ,
      (N : ℂ) * ((N : ℂ) *
        complexDot g (fun i ↦ (a i : ℂ) / (N : ℂ)) (fun i ↦ (b i : ℂ) / (N : ℂ))) =
        ∑ i : Fin g, (a i : ℂ) * (b i : ℂ) := by
    intro a b
    simp only [complexDot_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    calc
      (N : ℂ) * ((N : ℂ) * ((a i : ℂ) / (N : ℂ) * ((b i : ℂ) / (N : ℂ))))
        = ((N : ℂ) * ((a i : ℂ) / (N : ℂ))) * ((N : ℂ) * ((b i : ℂ) / (N : ℂ))) := by ring
      _ = (a i : ℂ) * (b i : ℂ) := by rw [mul_div_cancel₀ _ hN0, mul_div_cancel₀ _ hN0]
  have hexp :
      (N : ℂ) * (-2 * ↑Real.pi * Complex.I * ↑N *
        (complexDot g (fun i ↦ (x₁ i : ℂ) / (N : ℂ)) (fun i ↦ (y₂ i : ℂ) / (N : ℂ)) -
         complexDot g (fun i ↦ (x₂ i : ℂ) / (N : ℂ)) (fun i ↦ (y₁ i : ℂ) / (N : ℂ)))) =
      ((-(∑ i : Fin g, (x₁ i * y₂ i - x₂ i * y₁ i)) : ℤ) : ℂ) *
        (2 * ↑Real.pi * Complex.I) := by
    calc
      (N : ℂ) * (-2 * ↑Real.pi * Complex.I * ↑N *
          (complexDot g (fun i ↦ (x₁ i : ℂ) / (N : ℂ)) (fun i ↦ (y₂ i : ℂ) / (N : ℂ)) -
           complexDot g (fun i ↦ (x₂ i : ℂ) / (N : ℂ)) (fun i ↦ (y₁ i : ℂ) / (N : ℂ))))
        = (-2 * ↑Real.pi * Complex.I) *
            ((N : ℂ) * ((N : ℂ) *
              complexDot g (fun i ↦ (x₁ i : ℂ) / (N : ℂ)) (fun i ↦ (y₂ i : ℂ) / (N : ℂ))) -
             (N : ℂ) * ((N : ℂ) *
              complexDot g (fun i ↦ (x₂ i : ℂ) / (N : ℂ)) (fun i ↦ (y₁ i : ℂ) / (N : ℂ)))) := by
            ring
      _ = (-2 * ↑Real.pi * Complex.I) *
            ((∑ i : Fin g, (x₁ i : ℂ) * (y₂ i : ℂ)) -
             (∑ i : Fin g, (x₂ i : ℂ) * (y₁ i : ℂ))) := by
            rw [hterm x₁ y₂, hterm x₂ y₁]
      _ = ((-(∑ i : Fin g, (x₁ i * y₂ i - x₂ i * y₁ i)) : ℤ) : ℂ) *
            (2 * ↑Real.pi * Complex.I) := by
            push_cast
            rw [Finset.sum_sub_distrib]
            ring
  rw [hexp, Complex.exp_int_mul_two_pi_mul_I]

end AnalyticPairings

/-! ### Fundamental Theta Functions, Characteristics, and Analytic Weil Sets -/

section AnalyticThetaFunctions

private lemma exp_two_pi_I_mul_int (k : ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * (k : ℂ)) = 1 := by
  rw [mul_comm]
  exact Complex.exp_int_mul_two_pi_mul_I k

private lemma exp_two_pi_I_complexDot_int (g : ℕ) (m n : Fin g → ℤ) :
    Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) =
      1 := by
  have hcast :
      complexDot g (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ)) =
        ((∑ i : Fin g, m i * n i : ℤ) : ℂ) := by
    simp [complexDot_apply]
  rw [hcast]
  exact exp_two_pi_I_mul_int _

/-- Predicate asserting that `θ₀ : (Fin g → ℂ) → ℂ` satisfies the fundamental lattice
quasi-periodicity transformation law for period matrix `Ω`:
`θ₀(z + Ω m + n) = exp(-π i {}^t m Ω m - 2π i {}^t m z) * θ₀(z)` for all `m, n ∈ ℤ^g`. -/
def IsFundamentalTheta (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (θ₀ : (Fin g → ℂ) → ℂ) : Prop :=
  ∀ (z : Fin g → ℂ) (m n : Fin g → ℤ),
    θ₀ (z + latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) =
      Complex.exp
        (-↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (m i : ℂ)) -
          2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (m i : ℂ)) z) * θ₀ z

/-- Unfolding identity for `IsFundamentalTheta`. -/
theorem isFundamentalTheta_def (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (θ₀ : (Fin g → ℂ) → ℂ) :
    IsFundamentalTheta g Ω θ₀ =
      (∀ (z : Fin g → ℂ) (m n : Fin g → ℤ),
        θ₀ (z + latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) =
          Complex.exp
            (-↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (m i : ℂ)) -
              2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (m i : ℂ)) z) * θ₀ z) := (rfl)

@[simp, grind =]
lemma isFundamentalTheta_iff (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (θ₀ : (Fin g → ℂ) → ℂ) :
    IsFundamentalTheta g Ω θ₀ ↔
      ∀ (z : Fin g → ℂ) (m n : Fin g → ℤ),
        θ₀ (z + latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) =
          Complex.exp
            (-↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (m i : ℂ)) -
              2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (m i : ℂ)) z) * θ₀ z := Iff.rfl

/-- The theta function with characteristic `[a; b]`:
`θ[a; b](z, Ω) = exp(π i {}^t a Ω a + 2π i {}^t a (z + b)) * θ₀(z + Ω a + b)`. -/
noncomputable def thetaChar (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (θ₀ : (Fin g → ℂ) → ℂ)
    (a b z : Fin g → ℂ) : ℂ :=
  Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω a +
    2 * ↑Real.pi * Complex.I * complexDot g a (z + b)) *
    θ₀ (z + latticePoint g Ω a b)

/-- Unfolding identity for `thetaChar`. -/
theorem thetaChar_def (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (θ₀ : (Fin g → ℂ) → ℂ)
    (a b z : Fin g → ℂ) :
    thetaChar g Ω θ₀ a b z =
      Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω a +
        2 * ↑Real.pi * Complex.I * complexDot g a (z + b)) *
        θ₀ (z + latticePoint g Ω a b) := (rfl)

@[simp, grind =]
lemma thetaChar_apply (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (θ₀ : (Fin g → ℂ) → ℂ)
    (a b z : Fin g → ℂ) :
    thetaChar g Ω θ₀ a b z =
      Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω a +
        2 * ↑Real.pi * Complex.I * complexDot g a (z + b)) *
        θ₀ (z + latticePoint g Ω a b) := (rfl)

@[grind =]
lemma thetaChar_zero_zero (g : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ) (θ₀ : (Fin g → ℂ) → ℂ)
    (z : Fin g → ℂ) :
    thetaChar g Ω θ₀ 0 0 z = θ₀ z := by
  simp [thetaChar_apply]

/-- Lattice quasi-periodicity of `θ[a; b](z, Ω)` for a symmetric period matrix `Ω`:
`θ[a; b](z + Ω m + n) = exp(-π i {}^t m Ω m - 2π i {}^t m z) * exp(2π i ({}^t a n - {}^t b m)) *
θ[a; b](z)`. -/
theorem thetaChar_add_latticePoint (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm)
    {θ₀ : (Fin g → ℂ) → ℂ} (hθ : IsFundamentalTheta g Ω θ₀)
    (a b z : Fin g → ℂ) (m n : Fin g → ℤ) :
    thetaChar g Ω θ₀ a b (z + latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) =
      Complex.exp
        (-↑Real.pi * Complex.I * quadOmega g Ω (fun i ↦ (m i : ℂ)) -
          2 * ↑Real.pi * Complex.I * complexDot g (fun i ↦ (m i : ℂ)) z) *
        Complex.exp
          (2 * ↑Real.pi * Complex.I *
            (complexDot g a (fun i ↦ (n i : ℂ)) - complexDot g b (fun i ↦ (m i : ℂ)))) *
        thetaChar g Ω θ₀ a b z := by
  have hshift :
      z + latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ)) + latticePoint g Ω a b =
        (z + latticePoint g Ω a b) +
          latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ)) := by
    ext i; simp only [Pi.add_apply]; ring
  simp only [thetaChar_apply, hshift]
  rw [hθ (z + latticePoint g Ω a b) m n]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  congr 1
  set mc : Fin g → ℂ := fun i ↦ (m i : ℂ)
  set nc : Fin g → ℂ := fun i ↦ (n i : ℂ)
  have hdot1 : complexDot g a (z + latticePoint g Ω mc nc + b) =
      complexDot g a (z + b) + bilinOmega g Ω a mc + complexDot g a nc := by
    have hr : z + latticePoint g Ω mc nc + b = (z + b) + Ω.mulVec mc + nc := by
      ext i; simp only [latticePoint_apply, Pi.add_apply]; ring
    rw [hr, complexDot_add_right, complexDot_add_right, bilinOmega_apply]
  have hdot2 : complexDot g mc (z + latticePoint g Ω a b) =
      complexDot g mc z + bilinOmega g Ω mc a + complexDot g mc b := by
    have hr : z + latticePoint g Ω a b = z + Ω.mulVec a + b := by
      ext i; simp only [latticePoint_apply, Pi.add_apply]; ring
    rw [hr, complexDot_add_right, complexDot_add_right, bilinOmega_apply]
  rw [hdot1, hdot2, bilinOmega_symm g hΩ mc a, complexDot_comm g mc b]
  ring

/-- Integer characteristic shift law:
`θ[a + m; b + n](z, Ω) = exp(2π i {}^t a n) * θ[a; b](z, Ω)` for all `m, n ∈ ℤ^g`. -/
theorem thetaChar_add_int_char (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm)
    {θ₀ : (Fin g → ℂ) → ℂ} (hθ : IsFundamentalTheta g Ω θ₀)
    (a b z : Fin g → ℂ) (m n : Fin g → ℤ) :
    thetaChar g Ω θ₀ (a + fun i ↦ (m i : ℂ)) (b + fun i ↦ (n i : ℂ)) z =
      Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g a (fun i ↦ (n i : ℂ))) *
        thetaChar g Ω θ₀ a b z := by
  have hshift :
      z + latticePoint g Ω (a + fun i ↦ (m i : ℂ)) (b + fun i ↦ (n i : ℂ)) =
        (z + latticePoint g Ω a b) +
          latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ)) := by
    rw [latticePoint_add]
    ext i; simp only [Pi.add_apply]; ring
  simp only [thetaChar_apply, hshift]
  rw [hθ (z + latticePoint g Ω a b) m n]
  rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
  set mc : Fin g → ℂ := fun i ↦ (m i : ℂ)
  set nc : Fin g → ℂ := fun i ↦ (n i : ℂ)
  have hmn : Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g mc nc) = 1 :=
    exp_two_pi_I_complexDot_int g m n
  have hexp_eq :
      Complex.exp
        (↑Real.pi * Complex.I * quadOmega g Ω (a + mc) +
          2 * ↑Real.pi * Complex.I * complexDot g (a + mc) (z + (b + nc)) +
          (-↑Real.pi * Complex.I * quadOmega g Ω mc -
            2 * ↑Real.pi * Complex.I * complexDot g mc (z + latticePoint g Ω a b))) =
      Complex.exp (2 * ↑Real.pi * Complex.I * complexDot g mc nc) *
        Complex.exp
          (2 * ↑Real.pi * Complex.I * complexDot g a nc +
            (↑Real.pi * Complex.I * quadOmega g Ω a +
              2 * ↑Real.pi * Complex.I * complexDot g a (z + b))) := by
    rw [← Complex.exp_add]
    congr 1
    rw [quadOmega_add g hΩ a mc, complexDot_add_left]
    have h1 : complexDot g a (z + (b + nc)) = complexDot g a (z + b) + complexDot g a nc := by
      have hr : z + (b + nc) = (z + b) + nc := by ext i; simp only [Pi.add_apply]; ring
      rw [hr, complexDot_add_right]
    have h2 : complexDot g mc (z + (b + nc)) =
        complexDot g mc z + complexDot g mc b + complexDot g mc nc := by
      have hr : z + (b + nc) = (z + b) + nc := by ext i; simp only [Pi.add_apply]; ring
      rw [hr, complexDot_add_right, complexDot_add_right]
    have h3 : complexDot g mc (z + latticePoint g Ω a b) =
        complexDot g mc z + bilinOmega g Ω mc a + complexDot g mc b := by
      have hr : z + latticePoint g Ω a b = z + Ω.mulVec a + b := by
        ext i; simp only [latticePoint_apply, Pi.add_apply]; ring
      rw [hr, complexDot_add_right, complexDot_add_right, bilinOmega_apply]
    rw [h1, h2, h3, bilinOmega_symm g hΩ mc a]
    ring
  rw [hexp_eq, hmn, one_mul]

/-- The level-$N$ analytic Weil function
`f_{(a, b)}(z) = (θ[a; b](z, Ω) / θ[0; 0](z, Ω))^N`. -/
noncomputable def analyticWeilFunc (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (θ₀ : (Fin g → ℂ) → ℂ) (a b z : Fin g → ℂ) : ℂ :=
  (thetaChar g Ω θ₀ a b z / thetaChar g Ω θ₀ 0 0 z) ^ N

/-- Unfolding identity for `analyticWeilFunc`. -/
theorem analyticWeilFunc_def (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (θ₀ : (Fin g → ℂ) → ℂ) (a b z : Fin g → ℂ) :
    analyticWeilFunc g N Ω θ₀ a b z =
      (thetaChar g Ω θ₀ a b z / thetaChar g Ω θ₀ 0 0 z) ^ N := (rfl)

@[simp, grind =]
lemma analyticWeilFunc_apply (g N : ℕ) (Ω : Matrix (Fin g) (Fin g) ℂ)
    (θ₀ : (Fin g → ℂ) → ℂ) (a b z : Fin g → ℂ) :
    analyticWeilFunc g N Ω θ₀ a b z =
      (thetaChar g Ω θ₀ a b z / thetaChar g Ω θ₀ 0 0 z) ^ N := (rfl)

/-- For $N$-torsion characteristics `a = x/N`, `b = y/N`, the analytic Weil function `f_{(a, b)}`
is periodic under the full period lattice `Λ_Ω = Ω ℤ^g + ℤ^g`. -/
theorem analyticWeilFunc_add_latticePoint (g : ℕ) {N : ℕ} (hN : N ≠ 0)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm)
    {θ₀ : (Fin g → ℂ) → ℂ} (hθ : IsFundamentalTheta g Ω θ₀)
    (x y m n : Fin g → ℤ) (z : Fin g → ℂ) :
    analyticWeilFunc g N Ω θ₀
      (fun i ↦ (x i : ℂ) / (N : ℂ)) (fun i ↦ (y i : ℂ) / (N : ℂ))
      (z + latticePoint g Ω (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) =
    analyticWeilFunc g N Ω θ₀
      (fun i ↦ (x i : ℂ) / (N : ℂ)) (fun i ↦ (y i : ℂ) / (N : ℂ)) z := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [analyticWeilFunc_apply, thetaChar_zero_zero]
  rw [thetaChar_add_latticePoint g hΩ hθ, hθ z m n]
  set a : Fin g → ℂ := fun i ↦ (x i : ℂ) / (N : ℂ)
  set b : Fin g → ℂ := fun i ↦ (y i : ℂ) / (N : ℂ)
  set mc : Fin g → ℂ := fun i ↦ (m i : ℂ)
  set nc : Fin g → ℂ := fun i ↦ (n i : ℂ)
  set E := Complex.exp (-↑Real.pi * Complex.I * quadOmega g Ω mc -
    2 * ↑Real.pi * Complex.I * complexDot g mc z)
  have hE : E ≠ 0 := Complex.exp_ne_zero _
  set C := Complex.exp (2 * ↑Real.pi * Complex.I * (complexDot g a nc - complexDot g b mc))
  have hratio : E * C * thetaChar g Ω θ₀ a b z / (E * θ₀ z) =
      C * (thetaChar g Ω θ₀ a b z / θ₀ z) := by
    rw [mul_assoc, mul_div_mul_left _ _ hE, mul_div_assoc]
  rw [hratio, mul_pow]
  have hCN : C ^ N = 1 := by
    rw [← Complex.exp_natCast_mul]
    have hdot :
        (N : ℂ) * (2 * ↑Real.pi * Complex.I * (complexDot g a nc - complexDot g b mc)) =
          ((∑ i : Fin g, (x i * n i - y i * m i) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have h1 : (N : ℂ) * complexDot g a nc = ∑ i : Fin g, (x i : ℂ) * (n i : ℂ) := by
        simp only [complexDot_apply, a, nc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hN0]
      have h2 : (N : ℂ) * complexDot g b mc = ∑ i : Fin g, (y i : ℂ) * (m i : ℂ) := by
        simp only [complexDot_apply, b, mc, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hN0]
      calc
        (N : ℂ) * (2 * ↑Real.pi * Complex.I * (complexDot g a nc - complexDot g b mc))
          = (2 * ↑Real.pi * Complex.I) *
              ((N : ℂ) * complexDot g a nc - (N : ℂ) * complexDot g b mc) := by ring
        _ = (2 * ↑Real.pi * Complex.I) *
              ((∑ i : Fin g, (x i : ℂ) * (n i : ℂ)) - (∑ i : Fin g, (y i : ℂ) * (m i : ℂ))) := by
              rw [h1, h2]
        _ = ((∑ i : Fin g, (x i * n i - y i * m i) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
              push_cast
              rw [Finset.sum_sub_distrib]
              ring
    rw [hdot, Complex.exp_int_mul_two_pi_mul_I]
  rw [hCN, one_mul]

/-- Invariance of `analyticWeilFunc` under integer shifts of the characteristic `(a, b)` when `a ∈
(1/N) ℤ^g`. -/
theorem analyticWeilFunc_add_int_char (g : ℕ) {N : ℕ} (hN : N ≠ 0)
    {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm)
    {θ₀ : (Fin g → ℂ) → ℂ} (hθ : IsFundamentalTheta g Ω θ₀)
    (x m n : Fin g → ℤ) (b z : Fin g → ℂ) :
    analyticWeilFunc g N Ω θ₀
      ((fun i ↦ (x i : ℂ) / (N : ℂ)) + fun i ↦ (m i : ℂ))
      (b + fun i ↦ (n i : ℂ)) z =
    analyticWeilFunc g N Ω θ₀ (fun i ↦ (x i : ℂ) / (N : ℂ)) b z := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN
  simp only [analyticWeilFunc_apply, thetaChar_add_int_char g hΩ hθ, mul_div_assoc, mul_pow]
  have hpow :
      (Complex.exp (2 * ↑Real.pi * Complex.I *
        complexDot g (fun i ↦ (x i : ℂ) / (N : ℂ)) (fun i ↦ (n i : ℂ)))) ^ N = 1 := by
    rw [← Complex.exp_natCast_mul]
    have hdot :
        (N : ℂ) * (2 * ↑Real.pi * Complex.I *
          complexDot g (fun i ↦ (x i : ℂ) / (N : ℂ)) (fun i ↦ (n i : ℂ))) =
        ((∑ i : Fin g, x i * n i : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      have h1 : (N : ℂ) * complexDot g (fun i ↦ (x i : ℂ) / (N : ℂ)) (fun i ↦ (n i : ℂ)) =
          ∑ i : Fin g, (x i : ℂ) * (n i : ℂ) := by
        simp only [complexDot_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc, mul_div_cancel₀ _ hN0]
      calc
        (N : ℂ) * (2 * ↑Real.pi * Complex.I *
            complexDot g (fun i ↦ (x i : ℂ) / (N : ℂ)) (fun i ↦ (n i : ℂ)))
          = (2 * ↑Real.pi * Complex.I) *
              ((N : ℂ) * complexDot g (fun i ↦ (x i : ℂ) / (N : ℂ)) (fun i ↦ (n i : ℂ))) := by ring
        _ = (2 * ↑Real.pi * Complex.I) * (∑ i : Fin g, (x i : ℂ) * (n i : ℂ)) := by rw [h1]
        _ = ((∑ i : Fin g, x i * n i : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
              push_cast; ring
    rw [hdot, Complex.exp_int_mul_two_pi_mul_I]
  rw [hpow, one_mul]

/-- Normal Weil set cocycle identity for analytic Weil functions `f_{(a, b)}`:
whenever `θ₀(z + Ω a₁ + b₁) ≠ 0`,
`f_{(a₁, b₁)}(z) * f_{(a₂, b₂)}(z + Ω a₁ + b₁) =
  d_N((a₁, b₁), (a₂, b₂)) * f_{(a₁ + a₂, b₁ + b₂)}(z)`. -/
theorem analyticWeilFunc_cocycle (g N : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm)
    (θ₀ : (Fin g → ℂ) → ℂ) (a₁ b₁ a₂ b₂ z : Fin g → ℂ)
    (hθz1 : θ₀ (z + latticePoint g Ω a₁ b₁) ≠ 0) :
    analyticWeilFunc g N Ω θ₀ a₁ b₁ z *
      analyticWeilFunc g N Ω θ₀ a₂ b₂ (z + latticePoint g Ω a₁ b₁) =
    analyticAsymmetricPairing g N (a₁, b₁) (a₂, b₂) *
      analyticWeilFunc g N Ω θ₀ (a₁ + a₂) (b₁ + b₂) z := by
  simp only [analyticWeilFunc_apply, analyticAsymmetricPairing_apply, thetaChar_zero_zero,
    ← mul_pow]
  have hbase :
      (thetaChar g Ω θ₀ a₁ b₁ z / θ₀ z) *
        (thetaChar g Ω θ₀ a₂ b₂ (z + latticePoint g Ω a₁ b₁) /
          θ₀ (z + latticePoint g Ω a₁ b₁)) =
      Complex.exp (-2 * ↑Real.pi * Complex.I * complexDot g a₁ b₂) *
        (thetaChar g Ω θ₀ (a₁ + a₂) (b₁ + b₂) z / θ₀ z) := by
    simp only [thetaChar_apply]
    have hadd : z + latticePoint g Ω a₁ b₁ + latticePoint g Ω a₂ b₂ =
        z + latticePoint g Ω (a₁ + a₂) (b₁ + b₂) := by
      rw [latticePoint_add, add_assoc]
    rw [hadd]
    set E₁ := Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω a₁ +
      2 * ↑Real.pi * Complex.I * complexDot g a₁ (z + b₁))
    set E₂ := Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω a₂ +
      2 * ↑Real.pi * Complex.I * complexDot g a₂ (z + latticePoint g Ω a₁ b₁ + b₂))
    set E₁₂ := Complex.exp (↑Real.pi * Complex.I * quadOmega g Ω (a₁ + a₂) +
      2 * ↑Real.pi * Complex.I * complexDot g (a₁ + a₂) (z + (b₁ + b₂)))
    set T := θ₀ (z + latticePoint g Ω (a₁ + a₂) (b₁ + b₂))
    have hE : E₁ * E₂ = Complex.exp (-2 * ↑Real.pi * Complex.I * complexDot g a₁ b₂) * E₁₂ := by
      simp only [E₁, E₂, E₁₂, ← Complex.exp_add]
      congr 1
      rw [quadOmega_add g hΩ a₁ a₂, complexDot_add_left]
      have h1 : complexDot g a₂ (z + latticePoint g Ω a₁ b₁ + b₂) =
          complexDot g a₂ (z + b₂) + bilinOmega g Ω a₂ a₁ + complexDot g a₂ b₁ := by
        have hr : z + latticePoint g Ω a₁ b₁ + b₂ = (z + b₂) + Ω.mulVec a₁ + b₁ := by
          ext i; simp only [latticePoint_apply, Pi.add_apply]; ring
        rw [hr, complexDot_add_right, complexDot_add_right, bilinOmega_apply]
      have h2 : complexDot g a₁ (z + (b₁ + b₂)) =
          complexDot g a₁ (z + b₁) + complexDot g a₁ b₂ := by
        have hr : z + (b₁ + b₂) = (z + b₁) + b₂ := by ext i; simp only [Pi.add_apply]; ring
        rw [hr, complexDot_add_right]
      have h3 : complexDot g a₂ (z + (b₁ + b₂)) =
          complexDot g a₂ (z + b₂) + complexDot g a₂ b₁ := by
        have hr : z + (b₁ + b₂) = (z + b₂) + b₁ := by ext i; simp only [Pi.add_apply]; ring
        rw [hr, complexDot_add_right]
      rw [h1, h2, h3, bilinOmega_symm g hΩ a₂ a₁]
      ring
    calc
      (E₁ * θ₀ (z + latticePoint g Ω a₁ b₁) / θ₀ z) *
          (E₂ * T / θ₀ (z + latticePoint g Ω a₁ b₁))
        = (E₁ * E₂ * T) * θ₀ (z + latticePoint g Ω a₁ b₁) /
            (θ₀ z * θ₀ (z + latticePoint g Ω a₁ b₁)) := by ring
      _ = (E₁ * E₂ * T) / θ₀ z := mul_div_mul_right _ _ hθz1
      _ = Complex.exp (-2 * ↑Real.pi * Complex.I * complexDot g a₁ b₂) * (E₁₂ * T / θ₀ z) := by
            rw [hE]; ring
  rw [hbase, mul_pow, ← Complex.exp_natCast_mul]
  congr 2
  ring

/-- Half-integer characteristic reflection: for `k : Fin g → ℤ`,
`θ[a - k/2; β](z) = θ[a + k/2; β](z)` because shifting the top characteristic by an integer vector
`k` multiplies by `exp(2π i {}^t (a - k/2) 0) = 1`. -/
theorem thetaChar_sub_half_int_eq_add (g : ℕ) {Ω : Matrix (Fin g) (Fin g) ℂ} (hΩ : Ω.IsSymm)
    {θ₀ : (Fin g → ℂ) → ℂ} (hθ : IsFundamentalTheta g Ω θ₀)
    (a β : Fin g → ℂ) (k : Fin g → ℤ) (z : Fin g → ℂ) :
    thetaChar g Ω θ₀ (a - fun i ↦ (k i : ℂ) / 2) β z =
      thetaChar g Ω θ₀ (a + fun i ↦ (k i : ℂ) / 2) β z := by
  have hshift :
      (a + fun i ↦ (k i : ℂ) / 2) =
        (a - fun i ↦ (k i : ℂ) / 2) + fun i ↦ (k i : ℂ) := by
    ext i
    simp only [Pi.add_apply, Pi.sub_apply]
    ring
  have hb : β = β + fun i ↦ (((0 : Fin g → ℤ) i : ℤ) : ℂ) := by
    ext i; simp
  conv_rhs => rw [hshift, hb]
  rw [thetaChar_add_int_char g hΩ hθ _ β z k 0]
  simp

end AnalyticThetaFunctions

/-! ### Non-Vacuity Model Witness on the Siegel Upper Half-Space -/

section SiegelModelWitness

/-- Term `exp(π i τ n^2 + 2π i n z)` of the 1-dimensional Riemann theta series. -/
noncomputable def oneDimThetaTerm (τ z : ℂ) (n : ℤ) : ℂ :=
  Complex.exp (↑Real.pi * Complex.I * τ * (n : ℂ) ^ 2 + 2 * ↑Real.pi * Complex.I * (n : ℂ) * z)

private lemma norm_oneDimThetaTerm (τ z : ℂ) (n : ℤ) :
    ‖oneDimThetaTerm τ z n‖ =
      Real.exp (-Real.pi * τ.im * (n : ℝ) ^ 2 - 2 * Real.pi * z.im * (n : ℝ)) := by
  rw [oneDimThetaTerm, Complex.norm_exp]
  congr 1
  have h1 :
      ((Real.pi : ℂ) * Complex.I * τ * (n : ℂ) ^ 2).re = -Real.pi * τ.im * (n : ℝ) ^ 2 := by
    have hsq : ((n : ℂ) ^ 2) = (((n : ℝ) ^ 2 : ℝ) : ℂ) := by push_cast; rfl
    rw [hsq, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.mul_re, Complex.mul_re, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  have h2 :
      (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * z).re = -2 * Real.pi * z.im * (n : ℝ) := by
    have hcoeff : 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) =
        (((2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
    rw [hcoeff, Complex.mul_re, Complex.mul_re, Complex.mul_im]
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
    ring
  rw [Complex.add_re, h1, h2]
  ring

private lemma summable_oneDimThetaTerm {τ : ℂ} (hτ : 0 < τ.im) (z : ℂ) :
    Summable (oneDimThetaTerm τ z) := by
  have hnorm : Summable (fun n : ℤ ↦ ‖oneDimThetaTerm τ z n‖) := by
    have hpos : 0 < Real.pi * τ.im := mul_pos Real.pi_pos hτ
    have hbound : ∀ᶠ n : ℤ in Filter.cofinite,
        ‖oneDimThetaTerm τ z n‖ ≤ Real.exp (-(Real.pi * τ.im / 2) * |(n : ℝ)|) := by
      have hN : ∃ N : ℕ, ∀ n : ℤ, (N : ℝ) ≤ |(n : ℝ)| →
          2 * |2 * Real.pi * z.im| ≤ Real.pi * τ.im * |(n : ℝ)| := by
        obtain ⟨N, hN⟩ := exists_nat_gt (2 * |2 * Real.pi * z.im| / (Real.pi * τ.im) + 1)
        refine ⟨N, fun n hn ↦ ?_⟩
        have hlt : 2 * |2 * Real.pi * z.im| / (Real.pi * τ.im) ≤ |(n : ℝ)| := by linarith
        have hmul := (div_le_iff₀ hpos).mp hlt
        linarith
      rcases hN with ⟨N, hN⟩
      rw [Filter.eventually_cofinite]
      refine (Set.Finite.subset (Set.finite_Icc (-(N : ℤ)) (N : ℤ))) ?_
      intro n hn
      simp only [Set.mem_ofPred_eq, not_le] at hn
      simp only [Set.mem_Icc]
      by_contra hnot
      have habs : (N : ℝ) ≤ |(n : ℝ)| := by
        have h1 : (N : ℤ) < n ∨ n < -(N : ℤ) := by omega
        rcases h1 with h1 | h1
        · have : (N : ℝ) < (n : ℝ) := by exact_mod_cast h1
          linarith [le_abs_self (n : ℝ)]
        · have : (n : ℝ) < -(N : ℝ) := by exact_mod_cast h1
          linarith [neg_le_abs (n : ℝ)]
      have hineq := hN n habs
      have hsq : (n : ℝ) ^ 2 = |(n : ℝ)| * |(n : ℝ)| := by rw [← sq, sq_abs]
      have hlin : -2 * Real.pi * z.im * (n : ℝ) ≤ |2 * Real.pi * z.im| * |(n : ℝ)| := by
        have h1 : -2 * Real.pi * z.im * (n : ℝ) = -(2 * Real.pi * z.im * (n : ℝ)) := by ring
        rw [h1]
        calc
          -(2 * Real.pi * z.im * (n : ℝ))
            ≤ |-(2 * Real.pi * z.im * (n : ℝ))| := le_abs_self _
          _ = |2 * Real.pi * z.im| * |(n : ℝ)| := by rw [abs_neg, abs_mul]
      have habs_ge_one : (1 : ℝ) ≤ |(n : ℝ)| := by
        have h1 : (N : ℤ) < n ∨ n < -(N : ℤ) := by omega
        rcases h1 with h1 | h1
        · have hpos1 : (1 : ℤ) ≤ n := by omega
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpos1
          linarith [le_abs_self (n : ℝ)]
        · have hneg1 : n ≤ -1 := by omega
          have : (n : ℝ) ≤ -1 := by exact_mod_cast hneg1
          linarith [neg_le_abs (n : ℝ)]
      have hexp :
          -Real.pi * τ.im * (n : ℝ) ^ 2 - 2 * Real.pi * z.im * (n : ℝ) ≤
            -(Real.pi * τ.im / 2) * |(n : ℝ)| := by
        have habs_nn : 0 ≤ |(n : ℝ)| := abs_nonneg _
        have hmul : |2 * Real.pi * z.im| * |(n : ℝ)| ≤
            (Real.pi * τ.im / 2) * (|(n : ℝ)| * |(n : ℝ)|) := by nlinarith
        have h1 : |(n : ℝ)| ≤ |(n : ℝ)| * |(n : ℝ)| := by nlinarith
        have hquad : (Real.pi * τ.im / 2) * |(n : ℝ)| ≤
            (Real.pi * τ.im / 2) * (|(n : ℝ)| * |(n : ℝ)|) :=
          mul_le_mul_of_nonneg_left h1 (by linarith)
        nlinarith [hsq, hlin, hmul, hquad]
      have hle : ‖oneDimThetaTerm τ z n‖ ≤ Real.exp (-(Real.pi * τ.im / 2) * |(n : ℝ)|) := by
        rw [norm_oneDimThetaTerm]
        exact Real.exp_le_exp.mpr hexp
      exact not_lt_of_ge hle hn
    have hgeom : Summable (fun n : ℤ ↦ Real.exp (-(Real.pi * τ.im / 2) * |(n : ℝ)|)) := by
      have hr : Real.exp (-(Real.pi * τ.im / 2)) < 1 := by
        rw [Real.exp_lt_one_iff]
        linarith
      have hr0 : 0 ≤ Real.exp (-(Real.pi * τ.im / 2)) := Real.exp_nonneg _
      have hnat : Summable (fun k : ℕ ↦ (Real.exp (-(Real.pi * τ.im / 2))) ^ k) :=
        summable_geometric_of_lt_one hr0 hr
      have hnat' : Summable (fun k : ℕ ↦ Real.exp (-(Real.pi * τ.im / 2) * (k : ℝ))) := by
        refine hnat.congr fun k ↦ ?_
        rw [← Real.exp_natCast_mul]
        ring_nf
      rw [summable_int_iff_summable_nat_and_neg]
      refine ⟨?_, ?_⟩
      · refine hnat'.congr fun k ↦ ?_
        simp
      · refine hnat'.congr fun k ↦ ?_
        simp
    exact Summable.of_norm_bounded_eventually hgeom (hbound.mono fun n hn ↦ by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hn)
  exact hnorm.of_norm

/-- The classical 1-dimensional Riemann theta series
`θ(z, τ) = ∑' n : ℤ, exp(π i τ n^2 + 2π i n z)` for `Im(τ) > 0`. -/
noncomputable def oneDimTheta (τ z : ℂ) : ℂ :=
  ∑' n : ℤ, oneDimThetaTerm τ z n

/-- Unfolding identity for `oneDimTheta`. -/
theorem oneDimTheta_def (τ z : ℂ) :
    oneDimTheta τ z = ∑' n : ℤ, oneDimThetaTerm τ z n := (rfl)

/-- Periodicity of `oneDimTheta τ` under integer shifts `z ↦ z + k`:
`θ(z + k, τ) = θ(z, τ)`. -/
theorem oneDimTheta_add_int (τ z : ℂ) (k : ℤ) :
    oneDimTheta τ (z + k) = oneDimTheta τ z := by
  simp only [oneDimTheta_def]
  congr 1
  ext n
  simp only [oneDimThetaTerm]
  have h :
      ↑Real.pi * Complex.I * τ * (n : ℂ) ^ 2 + 2 * ↑Real.pi * Complex.I * (n : ℂ) * (z + (k : ℂ)) =
      (↑Real.pi * Complex.I * τ * (n : ℂ) ^ 2 + 2 * ↑Real.pi * Complex.I * (n : ℂ) * z) +
        ((n * k : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
    push_cast; ring
  rw [h, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Quasi-periodicity of `oneDimTheta τ` under `z ↦ z + m * τ`:
`θ(z + m * τ, τ) = exp(-π i τ m^2 - 2π i m z) * θ(z, τ)`. -/
theorem oneDimTheta_add_mul_tau (τ z : ℂ) (m : ℤ) :
    oneDimTheta τ (z + (m : ℂ) * τ) =
      Complex.exp (-↑Real.pi * Complex.I * τ * (m : ℂ) ^ 2 -
        2 * ↑Real.pi * Complex.I * (m : ℂ) * z) * oneDimTheta τ z := by
  rw [oneDimTheta_def, oneDimTheta_def, ← (Equiv.addRight m).tsum_eq (oneDimThetaTerm τ z),
    ← tsum_mul_left]
  congr 1
  ext n
  change oneDimThetaTerm τ (z + (m : ℂ) * τ) n =
    Complex.exp (-↑Real.pi * Complex.I * τ * (m : ℂ) ^ 2 -
      2 * ↑Real.pi * Complex.I * (m : ℂ) * z) * oneDimThetaTerm τ z (n + m)
  simp only [oneDimThetaTerm, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Strict positivity of `oneDimTheta Complex.I 0` (every term is `exp(-π n^2) > 0`, with the
`n = 0` term equal to `1`), proving `oneDimTheta Complex.I 0 ≠ 0`. -/
theorem oneDimTheta_I_zero_ne_zero : oneDimTheta Complex.I 0 ≠ 0 := by
  have hreal :
      ∀ n : ℤ, oneDimThetaTerm Complex.I 0 n = (Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℂ) := by
    intro n
    simp only [oneDimThetaTerm, mul_zero, add_zero, Complex.ofReal_exp]
    congr 1
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    calc
      ↑Real.pi * Complex.I * Complex.I * (n : ℂ) ^ 2
        = ↑Real.pi * (Complex.I * Complex.I) * (n : ℂ) ^ 2 := by ring
      _ = ↑Real.pi * (-1) * (n : ℂ) ^ 2 := by rw [hI]
      _ = ↑(-Real.pi * (n : ℝ) ^ 2) := by push_cast; ring
  have hsum : Summable (fun n : ℤ ↦ Real.exp (-Real.pi * (n : ℝ) ^ 2)) := by
    have h1 := summable_oneDimThetaTerm (τ := Complex.I) (by simp) 0
    have h2 : Summable (fun n : ℤ ↦ (Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℂ)) :=
      h1.congr hreal
    have h3 : Summable (fun n : ℤ ↦ Complex.reCLM (Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℂ)) :=
      Complex.reCLM.summable h2
    exact h3.congr fun n ↦ by simp only [Complex.reCLM_apply, Complex.ofReal_re]
  have htsum_eq : oneDimTheta Complex.I 0 =
      ((∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ) := by
    rw [oneDimTheta_def]
    calc
      ∑' n : ℤ, oneDimThetaTerm Complex.I 0 n
        = ∑' n : ℤ, (Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℂ) := by
            congr 1; ext n; exact hreal n
      _ = ((∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2) : ℝ) : ℂ) :=
            (Complex.ofReal_tsum _).symm
  rw [htsum_eq]
  have hpos : (0 : ℝ) < ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2) := by
    have hle :
        Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2) ≤
          ∑' n : ℤ, Real.exp (-Real.pi * (n : ℝ) ^ 2) :=
      hsum.le_tsum (0 : ℤ) (fun n _ ↦ Real.exp_nonneg _)
    have h0 : (0 : ℝ) < Real.exp (-Real.pi * ((0 : ℤ) : ℝ) ^ 2) := Real.exp_pos _
    linarith
  exact Complex.ofReal_ne_zero.mpr (ne_of_gt hpos)

/-- The canonical Siegel period matrix `Ω_I = i • 1` on `Fin g` lies in the Siegel upper half-space
`Matrix.IsSiegelUpperHalf`. -/
theorem isSiegelUpperHalf_I_smul_one (g : ℕ) :
    Matrix.IsSiegelUpperHalf (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) := by
  rw [Matrix.isSiegelUpperHalf_iff_dotProduct_mulVec]
  have hmat :
      (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)).map Complex.im =
        (1 : Matrix (Fin g) (Fin g) ℝ) := by
    ext i j
    simp only [Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    by_cases h : i = j
    · subst h; rfl
    · simp [h, Ne.symm h]
  · rw [hmat]
    exact Matrix.isSymm_one
  · intro x hx
    rw [hmat, Matrix.one_mulVec]
    have hne : ∃ i : Fin g, x i ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rcases hne with ⟨i₀, hi₀⟩
    have hnn : ∀ i : Fin g, 0 ≤ x i * x i := fun i ↦ mul_self_nonneg (x i)
    have hpos : 0 < x i₀ * x i₀ := mul_self_pos.mpr hi₀
    exact Finset.sum_pos' (fun i _ ↦ hnn i) ⟨i₀, Finset.mem_univ i₀, hpos⟩

/-- The genus-$g$ diagonal Riemann theta function `∏ j, oneDimTheta (i) (z j)` on `ℂ^g`,
providing a genuine classical analytic witness for `IsFundamentalTheta g (i • 1)`. -/
noncomputable def siegelModelTheta (g : ℕ) (z : Fin g → ℂ) : ℂ :=
  ∏ j : Fin g, oneDimTheta Complex.I (z j)

/-- Unfolding identity for `siegelModelTheta`. -/
theorem siegelModelTheta_def (g : ℕ) (z : Fin g → ℂ) :
    siegelModelTheta g z = ∏ j : Fin g, oneDimTheta Complex.I (z j) := (rfl)

/-- Non-vanishing of `siegelModelTheta g` at the origin `z = 0`. -/
theorem siegelModelTheta_zero_ne_zero (g : ℕ) : siegelModelTheta g 0 ≠ 0 := by
  rw [siegelModelTheta_def]
  exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ oneDimTheta_I_zero_ne_zero

/-- The diagonal Riemann theta series `siegelModelTheta g` genuinely satisfies the fundamental
quasi-periodicity law `IsFundamentalTheta g (i • 1)`. -/
theorem isFundamentalTheta_siegelModelTheta (g : ℕ) :
    IsFundamentalTheta g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (siegelModelTheta g) := by
  intro z m n
  simp only [siegelModelTheta_def]
  have hcoord : ∀ j : Fin g,
      (z + latticePoint g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))
        (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) j =
      (z j + (m j : ℂ) * Complex.I) + (n j : ℂ) := by
    intro j
    simp only [Pi.add_apply, latticePoint_apply, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, smul_eq_mul]
    ring
  have hprod :
      ∏ j : Fin g,
        oneDimTheta Complex.I
          ((z + latticePoint g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ))
            (fun i ↦ (m i : ℂ)) (fun i ↦ (n i : ℂ))) j) =
      ∏ j : Fin g,
        (Complex.exp (-↑Real.pi * Complex.I * Complex.I * (m j : ℂ) ^ 2 -
          2 * ↑Real.pi * Complex.I * (m j : ℂ) * z j) *
          oneDimTheta Complex.I (z j)) := by
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hcoord j, oneDimTheta_add_int, oneDimTheta_add_mul_tau]
  rw [hprod, Finset.prod_mul_distrib, ← Complex.exp_sum]
  congr 2
  have hquad :
      quadOmega g (Complex.I • (1 : Matrix (Fin g) (Fin g) ℂ)) (fun i ↦ (m i : ℂ)) =
        ∑ j : Fin g, Complex.I * (m j : ℂ) ^ 2 := by
    simp only [quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hquad, complexDot_apply, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Negative witness on nontrivial `ℂ`: the constant function `1` fails `IsFundamentalTheta` for
`g = 1` and `Ω = i • 1`. -/
theorem not_isFundamentalTheta_const_one :
    ¬ IsFundamentalTheta 1 (Complex.I • (1 : Matrix (Fin 1) (Fin 1) ℂ)) (fun _ ↦ 1) := by
  intro h
  have h1 := h 0 (fun _ ↦ 1) 0
  simp only [mul_one, quadOmega_apply, bilinOmega_apply, complexDot_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, Int.cast_one, Pi.zero_apply] at h1
  have harg : -↑Real.pi * Complex.I * (1 * Complex.I) - 2 * ↑Real.pi * Complex.I * (1 * 0) =
      (Real.pi : ℂ) := by
    calc
      -↑Real.pi * Complex.I * (1 * Complex.I) - 2 * ↑Real.pi * Complex.I * (1 * 0)
        = -↑Real.pi * (Complex.I * Complex.I) := by ring
      _ = -↑Real.pi * (-1) := by rw [Complex.I_mul_I]
      _ = ↑Real.pi := by ring
  rw [harg] at h1
  have hre := congrArg Complex.re h1
  simp only [Complex.one_re, ← Complex.ofReal_exp, Complex.ofReal_re] at hre
  have hgt : (1 : ℝ) < Real.exp Real.pi := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr Real.pi_pos
  linarith

end SiegelModelWitness

end AlgebraicGeometry

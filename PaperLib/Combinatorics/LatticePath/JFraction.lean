/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.LatticePath.Motzkin
public import PaperLib.RingTheory.PowerSeries.ContinuedFraction

/-!
# Jacobi Continued Fractions and Flajolet's Theorem

This module develops formal Jacobi-type continued fractions ($J$-fractions) in univariate formal
power series rings `R⟦X⟧` over arbitrary commutative rings `R` and proves Flajolet's theorem
identifying the ordinary generating series of weighted Motzkin paths from height `0` to height `0`
with the formal $J$-fraction determined by the level- and down-step weights.

## Main declarations

- `PowerSeries.jacobiFraction`, `PowerSeries.jacobiFraction_def`,
  `PowerSeries.constantCoeff_jacobiFraction`, `PowerSeries.isUnit_jacobiFraction`,
  `PowerSeries.jacobiFraction_congr`: formal Jacobi continued fraction
  `1 / (1 - γ 0 * X - lam 1 * X^2 / (1 - γ 1 * X - lam 2 * X^2 / ...))` built from
  `PowerSeries.cfLimit`, its unit/constant-term properties, and congruence for `k ≥ 1` down-weights.
- `PowerSeries.jacobiFraction_eq_inv`, `PowerSeries.mul_jacobiFraction_eq_one`,
  `PowerSeries.jacobiFraction_mul_eq_one`, `PowerSeries.eq_jacobiFraction_shift_of_recurrence`,
  `PowerSeries.eq_jacobiFraction_of_recurrence`, `PowerSeries.map_jacobiFraction`,
  `PowerSeries.jacobiFraction_eq_of_lam_eq_zero`,
  `PowerSeries.mul_jacobiFraction_eq_one_of_lam_eq_zero`,
  `PowerSeries.jacobiFraction_eq_of_lam_two_eq_zero`: shift-inverse recurrence, uniqueness for
  solutions of the $J$-fraction tail system, functoriality under `PowerSeries.map`, and explicit
  finite-depth truncation identities when `lam 1 = 0` or `lam 2 = 0`.
- `Combinatorics.motzkinSeries`, `Combinatorics.motzkinSeries_def`,
  `Combinatorics.coeff_motzkinSeries`, `Combinatorics.constantCoeff_motzkinSeries`,
  `Combinatorics.map_motzkinWeightSum`, `Combinatorics.map_motzkinSeries`: weighted Motzkin path
  generating series and ring-homomorphism functoriality.
- `Combinatorics.motzkinWeightSum_zero_zero_one`,
  `Combinatorics.motzkinWeightSum_zero_zero_succ_succ`,
  `Combinatorics.motzkinWeightSum_zero_zero_succ`, `Combinatorics.motzkinSeries_functional_eq`:
  first-return convolution recurrence for height-`0` to height-`0` weighted Motzkin paths and the
  resulting generating-series functional equation.
- `Combinatorics.motzkinSeries_eq_jacobiFraction`,
  `Combinatorics.coeff_jacobiFraction_eq_motzkinWeightSum`,
  `Combinatorics.coeff_jacobiFraction_zero`, `Combinatorics.coeff_jacobiFraction_one`,
  `Combinatorics.coeff_jacobiFraction_two`, `Combinatorics.coeff_jacobiFraction_three`,
  `Combinatorics.coeff_jacobiFraction_odd_of_forall_zero`,
  `Combinatorics.coeff_jacobiFraction_odd_of_gamma_zero`: Flajolet's $J$-fraction theorem,
  low-degree coefficient formulas, and Dyck odd-degree vanishing.
-/

public section

namespace PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-- The formal Jacobi-type continued fraction ($J$-fraction)
`1 / (1 - γ 0 * X - lam 1 * X^2 / (1 - γ 1 * X - lam 2 * X^2 / ...))` in `R⟦X⟧`,
defined as the inverse of the formal generalized continued fraction `PowerSeries.cfLimit` with
partial denominators `1 - C (γ k) * X` and partial numerators `-C (lam (k + 1)) * X ^ 2`. -/
@[expose]
noncomputable def jacobiFraction (γ lam : ℕ → R) : R⟦X⟧ :=
  Ring.inverse (cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -C (lam (k + 1)) * X ^ 2))

/-- Definitional expansion of `PowerSeries.jacobiFraction`. -/
theorem jacobiFraction_def (γ lam : ℕ → R) :
    jacobiFraction γ lam =
      Ring.inverse (cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -C (lam (k + 1)) * X ^ 2)) :=
  rfl

private lemma isUnit_constantCoeff_jDen (γ : ℕ → R) (k : ℕ) :
    IsUnit (constantCoeff (1 - C (γ k) * X)) := by
  simp

private lemma constantCoeff_jNum (lam : ℕ → R) (k : ℕ) :
    constantCoeff (-C (lam (k + 1)) * X ^ 2) = 0 := by
  simp

private lemma constantCoeff_cfLimit_jacobiFraction (γ lam : ℕ → R) :
    constantCoeff
      (cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -C (lam (k + 1)) * X ^ 2)) = 1 := by
  rw [constantCoeff_cfLimit (constantCoeff_jNum lam 0)]
  simp

private lemma isUnit_cfLimit_jacobiFraction (γ lam : ℕ → R) :
    IsUnit (cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -C (lam (k + 1)) * X ^ 2)) :=
  isUnit_cfLimit (isUnit_constantCoeff_jDen γ 0) (constantCoeff_jNum lam 0)

/-- The constant coefficient of any formal $J$-fraction `PowerSeries.jacobiFraction γ lam` is `1`.
-/
@[simp, grind =]
theorem constantCoeff_jacobiFraction (γ lam : ℕ → R) :
    constantCoeff (jacobiFraction γ lam) = 1 := by
  rw [jacobiFraction_def, (isUnit_cfLimit_jacobiFraction γ lam).map_ringInverse constantCoeff,
    constantCoeff_cfLimit_jacobiFraction, Ring.inverse_one]

/-- Every formal $J$-fraction `PowerSeries.jacobiFraction γ lam` is a unit in `R⟦X⟧`. -/
@[simp]
theorem isUnit_jacobiFraction (γ lam : ℕ → R) : IsUnit (jacobiFraction γ lam) :=
  isUnit_iff_constantCoeff.mpr (by rw [constantCoeff_jacobiFraction]; exact isUnit_one)

/-- Shift-inverse recurrence satisfied by `PowerSeries.jacobiFraction`:
`jacobiFraction γ lam =
Ring.inverse (1 - C (γ 0) * X - C (lam 1) * X ^ 2 * jacobiFraction γ' lam')`. -/
theorem jacobiFraction_eq_inv (γ lam : ℕ → R) :
    jacobiFraction γ lam =
      Ring.inverse (1 - C (γ 0) * X -
        C (lam 1) * X ^ 2 * jacobiFraction (fun k ↦ γ (k + 1)) (fun k ↦ lam (k + 1))) := by
  rw [jacobiFraction_def, jacobiFraction_def]
  have hshift := cfLimit_eq_add_mul_inv (isUnit_constantCoeff_jDen γ) (constantCoeff_jNum lam)
  rw [hshift]
  congr 1
  ring

/-- Cleared-denominator shift equation for `PowerSeries.jacobiFraction`:
`(1 - C (γ 0) * X - C (lam 1) * X ^ 2 * jacobiFraction γ' lam') * jacobiFraction γ lam = 1`.
-/
theorem mul_jacobiFraction_eq_one (γ lam : ℕ → R) :
    (1 - C (γ 0) * X -
      C (lam 1) * X ^ 2 * jacobiFraction (fun k ↦ γ (k + 1)) (fun k ↦ lam (k + 1))) *
      jacobiFraction γ lam = 1 := by
  have hshift := cfLimit_eq_add_mul_inv (isUnit_constantCoeff_jDen γ) (constantCoeff_jNum lam)
  have hcf : 1 - C (γ 0) * X -
      C (lam 1) * X ^ 2 * jacobiFraction (fun k ↦ γ (k + 1)) (fun k ↦ lam (k + 1)) =
      cfLimit (fun k ↦ 1 - C (γ k) * X) (fun k ↦ -C (lam (k + 1)) * X ^ 2) := by
    rw [jacobiFraction_def, hshift]
    ring
  rw [hcf, jacobiFraction_def]
  exact Ring.mul_inverse_cancel _ (isUnit_cfLimit_jacobiFraction γ lam)

/-- Right-factor cleared-denominator shift equation for `PowerSeries.jacobiFraction`. -/
theorem jacobiFraction_mul_eq_one (γ lam : ℕ → R) :
    jacobiFraction γ lam *
      (1 - C (γ 0) * X -
        C (lam 1) * X ^ 2 * jacobiFraction (fun k ↦ γ (k + 1)) (fun k ↦ lam (k + 1))) = 1 := by
  rw [mul_comm]
  exact mul_jacobiFraction_eq_one γ lam

/-- Uniqueness at arbitrary shift `h` for solutions of the $J$-fraction recurrence:
if `F : ℕ → R⟦X⟧` satisfies
`(1 - C (γ h) * X - C (lam (h + 1)) * X ^ 2 * F (h + 1)) * F h = 1` for all `h`, then
`F h = jacobiFraction (fun k ↦ γ (k + h)) (fun k ↦ lam (k + h))`. -/
theorem eq_jacobiFraction_shift_of_recurrence {γ lam : ℕ → R} {F : ℕ → R⟦X⟧}
    (hF : ∀ h, (1 - C (γ h) * X - C (lam (h + 1)) * X ^ 2 * F (h + 1)) * F h = 1)
    (h : ℕ) :
    F h = jacobiFraction (fun k ↦ γ (k + h)) (fun k ↦ lam (k + h)) := by
  have hFu : ∀ k, IsUnit (F k) := fun k ↦
    isUnit_iff_exists_inv.mpr
      ⟨1 - C (γ k) * X - C (lam (k + 1)) * X ^ 2 * F (k + 1), by rw [mul_comm]; exact hF k⟩
  have hinv : ∀ k, Ring.inverse (F k) =
      1 - C (γ k) * X - C (lam (k + 1)) * X ^ 2 * F (k + 1) := fun k ↦ by
    let uk := 1 - C (γ k) * X - C (lam (k + 1)) * X ^ 2 * F (k + 1)
    calc
      Ring.inverse (F k) = (uk * F k) * Ring.inverse (F k) := by rw [hF k, one_mul]
      _ = uk * (F k * Ring.inverse (F k)) := mul_assoc _ _ _
      _ = uk := by rw [Ring.mul_inverse_cancel _ (hFu k), mul_one]
  have hg : ∀ k, Ring.inverse (F k) =
      (1 - C (γ k) * X) + (-C (lam (k + 1)) * X ^ 2) *
        Ring.inverse (Ring.inverse (F (k + 1))) := fun k ↦ by
    rw [hinv k, Ring.inverse_inverse (hFu (k + 1))]
    ring
  have hcf := eq_cfLimit_shift_of_shift (g := fun k ↦ Ring.inverse (F k))
    (isUnit_constantCoeff_jDen γ) (constantCoeff_jNum lam) hg h
  have ha : (fun k ↦ 1 - C (γ (h + k)) * X) = (fun k ↦ 1 - C (γ (k + h)) * X) :=
    funext fun k ↦ congrArg (fun n ↦ 1 - C (γ n) * X) (Nat.add_comm h k)
  have hb : (fun k ↦ -C (lam (h + k + 1)) * X ^ 2) =
      (fun k ↦ -C (lam (k + 1 + h)) * X ^ 2) :=
    funext fun k ↦ congrArg (fun n ↦ -C (lam n) * X ^ 2) (by omega)
  have hFh : F h = Ring.inverse (Ring.inverse (F h)) := (Ring.inverse_inverse (hFu h)).symm
  rw [hFh, hcf, ha, hb]
  exact (jacobiFraction_def (fun k ↦ γ (k + h)) (fun k ↦ lam (k + h))).symm

/-- Uniqueness for solutions of the $J$-fraction recurrence at index `0`:
if `F : ℕ → R⟦X⟧` satisfies
`(1 - C (γ h) * X - C (lam (h + 1)) * X ^ 2 * F (h + 1)) * F h = 1` for all `h`, then
`F 0 = jacobiFraction γ lam`. -/
theorem eq_jacobiFraction_of_recurrence {γ lam : ℕ → R} {F : ℕ → R⟦X⟧}
    (hF : ∀ h, (1 - C (γ h) * X - C (lam (h + 1)) * X ^ 2 * F (h + 1)) * F h = 1) :
    F 0 = jacobiFraction γ lam :=
  eq_jacobiFraction_shift_of_recurrence hF 0

/-- Functoriality of `PowerSeries.jacobiFraction` under `PowerSeries.map f` for a ring homomorphism
`f : R →+* S`. -/
@[simp, grind =]
theorem map_jacobiFraction {S : Type*} [CommRing S] (f : R →+* S) (γ lam : ℕ → R) :
    PowerSeries.map f (jacobiFraction γ lam) = jacobiFraction (f ∘ γ) (f ∘ lam) := by
  rw [jacobiFraction_def, jacobiFraction_def,
    (isUnit_cfLimit_jacobiFraction γ lam).map_ringInverse (PowerSeries.map f),
    map_cfLimit f (isUnit_constantCoeff_jDen γ) (constantCoeff_jNum lam)]
  simp [map_sub, map_mul, map_neg, map_pow]

/-- Level-`1` truncation: when `lam 1 = 0`, `PowerSeries.jacobiFraction γ lam` equals
`Ring.inverse (1 - C (γ 0) * X)`. -/
theorem jacobiFraction_eq_of_lam_eq_zero {γ lam : ℕ → R} (hlam : lam 1 = 0) :
    jacobiFraction γ lam = Ring.inverse (1 - C (γ 0) * X) := by
  rw [jacobiFraction_eq_inv, hlam, map_zero, zero_mul, zero_mul, sub_zero]

/-- Cleared-denominator level-`1` truncation: when `lam 1 = 0`,
`(1 - C (γ 0) * X) * jacobiFraction γ lam = 1`. -/
theorem mul_jacobiFraction_eq_one_of_lam_eq_zero {γ lam : ℕ → R} (hlam : lam 1 = 0) :
    (1 - C (γ 0) * X) * jacobiFraction γ lam = 1 := by
  have h := mul_jacobiFraction_eq_one γ lam
  simpa [hlam] using h

/-- Explicit 2-level rational power series identity when `lam 2 = 0`:
`((1 - C (γ 0) * X) * (1 - C (γ 1) * X) - C (lam 1) * X ^ 2) * jacobiFraction γ lam =
1 - C (γ 1) * X`. -/
theorem jacobiFraction_eq_of_lam_two_eq_zero {γ lam : ℕ → R} (hlam : lam 2 = 0) :
    ((1 - C (γ 0) * X) * (1 - C (γ 1) * X) - C (lam 1) * X ^ 2) * jacobiFraction γ lam =
      1 - C (γ 1) * X := by
  have h1 := mul_jacobiFraction_eq_one γ lam
  have h2 : (1 - C (γ 1) * X) *
      jacobiFraction (fun k ↦ γ (k + 1)) (fun k ↦ lam (k + 1)) = 1 :=
    mul_jacobiFraction_eq_one_of_lam_eq_zero (γ := fun k ↦ γ (k + 1))
      (lam := fun k ↦ lam (k + 1)) hlam
  calc
    ((1 - C (γ 0) * X) * (1 - C (γ 1) * X) - C (lam 1) * X ^ 2) * jacobiFraction γ lam
      = ((1 - C (γ 0) * X) * (1 - C (γ 1) * X) -
          C (lam 1) * X ^ 2 *
            ((1 - C (γ 1) * X) * jacobiFraction (fun k ↦ γ (k + 1)) (fun k ↦ lam (k + 1)))) *
          jacobiFraction γ lam := by rw [h2, mul_one]
    _ = (1 - C (γ 1) * X) *
          ((1 - C (γ 0) * X -
            C (lam 1) * X ^ 2 * jacobiFraction (fun k ↦ γ (k + 1)) (fun k ↦ lam (k + 1))) *
            jacobiFraction γ lam) := by ring
    _ = 1 - C (γ 1) * X := by rw [h1, mul_one]

/-- Congruence for `PowerSeries.jacobiFraction`: `jacobiFraction γ lam` depends only on `γ k` for
all `k` and on `lam k` for `1 ≤ k` (and is independent of `lam 0`). -/
theorem jacobiFraction_congr {γ₁ γ₂ lam₁ lam₂ : ℕ → R}
    (hγ : ∀ k, γ₁ k = γ₂ k) (hlam : ∀ k, 1 ≤ k → lam₁ k = lam₂ k) :
    jacobiFraction γ₁ lam₁ = jacobiFraction γ₂ lam₂ := by
  rw [jacobiFraction_def, jacobiFraction_def]
  have ha : (fun k ↦ 1 - C (γ₁ k) * X) = (fun k ↦ 1 - C (γ₂ k) * X) :=
    funext fun k ↦ by rw [hγ k]
  have hb : (fun k ↦ -C (lam₁ (k + 1)) * X ^ 2) =
      (fun k ↦ -C (lam₂ (k + 1)) * X ^ 2) :=
    funext fun k ↦ by rw [hlam (k + 1) (Nat.le_add_left 1 k)]
  rw [ha, hb]

end CommRing

end PowerSeries

namespace Combinatorics

open scoped PowerSeries

/-! ### Weighted Motzkin Generating Series -/

/-- Ordinary generating series of weighted Motzkin paths from height `0` to height `0`:
`motzkinSeries γ lam = ∑_{n ≥ 0} motzkinWeightSum γ lam n 0 0 * X ^ n`. -/
@[expose]
noncomputable def motzkinSeries {R : Type*} [AddCommMonoid R] [Mul R] [One R]
    (γ lam : ℕ → R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ motzkinWeightSum γ lam n 0 0

/-- Definitional expansion of `Combinatorics.motzkinSeries`. -/
theorem motzkinSeries_def {R : Type*} [AddCommMonoid R] [Mul R] [One R] (γ lam : ℕ → R) :
    motzkinSeries γ lam = PowerSeries.mk fun n ↦ motzkinWeightSum γ lam n 0 0 :=
  rfl

/-- Coefficient extraction for `Combinatorics.motzkinSeries`. -/
@[simp, grind =]
theorem coeff_motzkinSeries {R : Type*} [Semiring R] (γ lam : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (motzkinSeries γ lam) = motzkinWeightSum γ lam n 0 0 :=
  PowerSeries.coeff_mk n _

/-- The constant coefficient of `Combinatorics.motzkinSeries γ lam` is `1`. -/
@[simp, grind =]
theorem constantCoeff_motzkinSeries {R : Type*} [Semiring R] (γ lam : ℕ → R) :
    PowerSeries.constantCoeff (motzkinSeries γ lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_motzkinSeries, motzkinWeightSum_def]
  have huniq : ∀ ω : MotzkinPath 0 0 0, ω = MotzkinPath.nil 0 := fun ω ↦ by cases ω; rfl
  have inst : Unique (MotzkinPath 0 0 0) := ⟨⟨MotzkinPath.nil 0⟩, huniq⟩
  rw [Fintype.sum_unique, huniq default, MotzkinPath.weight_nil]

/-- Ring homomorphisms commute with `Combinatorics.motzkinWeightSum`. -/
theorem map_motzkinWeightSum {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (γ lam : ℕ → R) (p j l : ℕ) :
    f (motzkinWeightSum γ lam p j l) = motzkinWeightSum (f ∘ γ) (f ∘ lam) p j l := by
  have hweight : ∀ {p j l : ℕ} (ω : MotzkinPath p j l),
      f (ω.weight γ lam) = ω.weight (f ∘ γ) (f ∘ lam) := by
    intro p j l ω
    induction ω with
    | nil _ => simp
    | @cons _ j _ _ s _ tail ih =>
      rw [MotzkinPath.weight_cons, MotzkinPath.weight_cons, map_mul, ih]
      cases s <;> simp
  rw [motzkinWeightSum_def, motzkinWeightSum_def, map_sum]
  exact Finset.sum_congr rfl fun ω _ ↦ hweight ω

/-- Functoriality of `Combinatorics.motzkinSeries` under `PowerSeries.map f` for a ring
homomorphism `f : R →+* S`. -/
@[simp, grind =]
theorem map_motzkinSeries {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (γ lam : ℕ → R) :
    PowerSeries.map f (motzkinSeries γ lam) = motzkinSeries (f ∘ γ) (f ∘ lam) := by
  ext n
  rw [PowerSeries.coeff_map, coeff_motzkinSeries, coeff_motzkinSeries, map_motzkinWeightSum]

/-! ### First-Return Decomposition and Convolution Recurrence -/

private lemma nextHeight?_add_one {s : MotzkinStep} {j k : ℕ}
    (hs : s.nextHeight? j = some k) : s.nextHeight? (j + 1) = some (k + 1) := by
  cases s with
  | up => simp_all
  | level => simp_all
  | down =>
    cases j with
    | zero => simp at hs
    | succ j' => simp_all

private lemma nextHeight?_sub_one {s : MotzkinStep} {j k : ℕ}
    (hs : s.nextHeight? (j + 1) = some (k + 1)) : s.nextHeight? j = some k := by
  cases s with
  | up => simp_all
  | level => simp_all
  | down =>
    cases j with
    | zero => simp at hs
    | succ j' => simp_all

private lemma nextHeight?_succ_eq_zero {s : MotzkinStep} {j : ℕ}
    (hs : s.nextHeight? (j + 1) = some 0) : j = 0 ∧ s = .down := by
  cases s with
  | up => simp at hs
  | level => simp at hs
  | down =>
    cases j with
    | zero => exact ⟨rfl, rfl⟩
    | succ j' => simp at hs

private def castLen {p₁ p₂ j l : ℕ} (h : p₁ = p₂) (ω : MotzkinPath p₁ j l) :
    MotzkinPath p₂ j l :=
  h ▸ ω

private lemma castLen_rfl {p j l : ℕ} (ω : MotzkinPath p j l) : castLen rfl ω = ω :=
  rfl

private lemma castLen_castLen {p₁ p₂ p₃ j l : ℕ} (h₁ : p₁ = p₂) (h₂ : p₂ = p₃)
    (ω : MotzkinPath p₁ j l) :
    castLen h₂ (castLen h₁ ω) = castLen (h₁.trans h₂) ω := by
  subst h₁; subst h₂; rfl

private lemma cons_castLen {p₁ p₂ j k l : ℕ} (h : p₁ = p₂) (s : MotzkinStep)
    (hs : s.nextHeight? j = some k) (ω : MotzkinPath p₁ k l) :
    MotzkinPath.cons s hs (castLen h ω) =
      castLen (congrArg (· + 1) h) (MotzkinPath.cons s hs ω) := by
  subst h; rfl

private lemma weight_castLen {R : Type*} [Mul R] [One R] (γ lam : ℕ → R)
    {p₁ p₂ j l : ℕ} (h : p₁ = p₂) (ω : MotzkinPath p₁ j l) :
    (castLen h ω).weight γ lam = ω.weight γ lam := by
  subst h; rfl

private def combineFirstReturn {r : ℕ} :
    ∀ {k j : ℕ}, MotzkinPath k j 0 → MotzkinPath r 0 0 →
      MotzkinPath (r + k + 1) (j + 1) 0
  | _, _, .nil _, β => .cons .down (MotzkinStep.nextHeight?_down_succ 0) β
  | _, _, .cons s hs α, β => .cons s (nextHeight?_add_one hs) (combineFirstReturn α β)

private def splitFirstReturn :
    ∀ {m j : ℕ}, MotzkinPath (m + 1) (j + 1) 0 →
      Σ k : Fin (m + 1), MotzkinPath k j 0 × MotzkinPath (m - k) 0 0
  | m, _, .cons (k := 0) _ hs tail =>
    ⟨⟨0, Nat.zero_lt_succ m⟩, (nextHeight?_succ_eq_zero hs).1.symm ▸ .nil 0, tail⟩
  | 0, _, .cons (k := _ + 1) _ _ tail => by cases tail
  | m' + 1, _, .cons (k := _ + 1) s hs tail =>
    let res := splitFirstReturn tail
    ⟨res.1.succ, .cons s (nextHeight?_sub_one hs) res.2.1,
      castLen (Nat.succ_sub_succ_eq_sub m' res.1.val).symm res.2.2⟩

private lemma splitFirstReturn_cons_zero {m j : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? (j + 1) = some 0) (tail : MotzkinPath m 0 0) :
    splitFirstReturn (MotzkinPath.cons s hs tail) =
      ⟨⟨0, Nat.zero_lt_succ m⟩, (nextHeight?_succ_eq_zero hs).1.symm ▸ MotzkinPath.nil 0,
        tail⟩ := by
  cases m <;> rfl

private lemma splitFirstReturn_cons_succ {m' j j' : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? (j + 1) = some (j' + 1)) (tail : MotzkinPath (m' + 1) (j' + 1) 0) :
    splitFirstReturn (MotzkinPath.cons s hs tail) =
      ⟨(splitFirstReturn tail).1.succ,
        MotzkinPath.cons s (nextHeight?_sub_one hs) (splitFirstReturn tail).2.1,
        castLen (Nat.succ_sub_succ_eq_sub m' (splitFirstReturn tail).1.val).symm
          (splitFirstReturn tail).2.2⟩ :=
  rfl

private lemma combineFirstReturn_nil {r : ℕ} (β : MotzkinPath r 0 0) :
    combineFirstReturn (MotzkinPath.nil 0) β =
      MotzkinPath.cons .down (MotzkinStep.nextHeight?_down_succ 0) β :=
  rfl

private lemma combineFirstReturn_cons {r k j k' : ℕ} (s : MotzkinStep)
    (hs : s.nextHeight? j = some k') (α : MotzkinPath k k' 0) (β : MotzkinPath r 0 0) :
    combineFirstReturn (MotzkinPath.cons s hs α) β =
      MotzkinPath.cons s (nextHeight?_add_one hs) (combineFirstReturn α β) :=
  rfl

private def combineCast {m j : ℕ}
    (p : Σ k : Fin (m + 1), MotzkinPath k j 0 × MotzkinPath (m - k) 0 0) :
    MotzkinPath (m + 1) (j + 1) 0 :=
  castLen (by have := p.1.isLt; omega) (combineFirstReturn p.2.1 p.2.2)

private lemma combineCast_succ {m' j k' : ℕ} (k : Fin (m' + 1)) (s : MotzkinStep)
    (hs : s.nextHeight? j =
      some k') (α : MotzkinPath k.val k' 0) (β : MotzkinPath (m' - k.val) 0 0) :
    combineCast
        ⟨k.succ, MotzkinPath.cons s hs α,
          castLen (Nat.succ_sub_succ_eq_sub m' k.val).symm β⟩ =
      MotzkinPath.cons s (nextHeight?_add_one hs) (combineCast ⟨k, α, β⟩) := by
  dsimp only [combineCast]
  rw [combineFirstReturn_cons]
  have hgen : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (β' : MotzkinPath r₁ 0 0)
      (h1 : r₂ + (k.val + 1) + 1 = m' + 1 + 1) (h2 : r₁ + k.val + 1 = m' + 1),
      castLen h1 (MotzkinPath.cons s (nextHeight?_add_one hs)
          (combineFirstReturn α (castLen hr β'))) =
        MotzkinPath.cons s (nextHeight?_add_one hs)
          (castLen h2 (combineFirstReturn α β')) := by
    intro r₁ r₂ hr β' h1 h2
    subst hr
    rw [castLen_rfl, ← cons_castLen h2]
  exact hgen (Nat.succ_sub_succ_eq_sub m' k.val).symm β _ _

private lemma combine_splitFirstReturn :
    ∀ {m j : ℕ} (ω : MotzkinPath (m + 1) (j + 1) 0),
      combineCast (splitFirstReturn ω) = ω
  | m, j, .cons (k := k') s hs tail => by
    cases k' with
    | zero =>
      obtain ⟨rfl, rfl⟩ := nextHeight?_succ_eq_zero hs
      rw [splitFirstReturn_cons_zero]
      dsimp only [combineCast]
      rw [combineFirstReturn_nil, castLen_rfl]
    | succ j' =>
      cases m with
      | zero => cases tail
      | succ m' =>
        have ih := combine_splitFirstReturn tail
        rw [congrArg combineCast (splitFirstReturn_cons_succ s hs tail)]
        rw [combineCast_succ (splitFirstReturn tail).1 s (nextHeight?_sub_one hs)
          (splitFirstReturn tail).2.1 (splitFirstReturn tail).2.2]
        exact congrArg (MotzkinPath.cons s hs) ih

private lemma split_combineFirstReturn_aux :
    ∀ (kval : ℕ) {m j : ℕ} (hk : kval < m + 1) (α : MotzkinPath kval j 0)
      (β : MotzkinPath (m - kval) 0 0),
      splitFirstReturn (combineCast ⟨⟨kval, hk⟩, α, β⟩) = ⟨⟨kval, hk⟩, α, β⟩
  | 0, m, j, hk, α, β => by
    cases α with
    | nil _ =>
      dsimp only [combineCast]
      rw [combineFirstReturn_nil, castLen_rfl, splitFirstReturn_cons_zero]
  | k' + 1, 0, j, hk, α, β => by
    omega
  | k' + 1, m' + 1, j, hk, α, β => by
    cases α with
    | cons s hs α' =>
      have hk' : k' < m' + 1 := Nat.lt_of_succ_lt_succ hk
      have hsub : m' + 1 - (k' + 1) = m' - k' := Nat.succ_sub_succ_eq_sub m' k'
      let β' : MotzkinPath (m' - k') 0 0 := castLen hsub β
      have hβ : β = castLen hsub.symm β' := by
        dsimp only [β']
        rw [castLen_castLen, castLen_rfl]
      have hcomb : combineCast ⟨⟨k' + 1, hk⟩, MotzkinPath.cons s hs α', β⟩ =
          MotzkinPath.cons s (nextHeight?_add_one hs) (combineCast ⟨⟨k', hk'⟩, α', β'⟩) := by
        conv_lhs => rw [hβ]
        exact combineCast_succ ⟨k', hk'⟩ s hs α' β'
      rw [hcomb, splitFirstReturn_cons_succ]
      have ih := split_combineFirstReturn_aux k' hk' α' β'
      rw [ih]
      dsimp only
      have hβ2 : castLen hsub.symm β' = β := hβ.symm
      rw [hβ2]
      rfl

private def firstReturnEquiv (m : ℕ) :
    (Σ k : Fin (m + 1), MotzkinPath k 0 0 × MotzkinPath (m - k) 0 0) ≃
      MotzkinPath (m + 1) 1 0 where
  toFun := combineCast
  invFun := splitFirstReturn
  left_inv p := split_combineFirstReturn_aux p.1.val p.1.isLt p.2.1 p.2.2
  right_inv := combine_splitFirstReturn

private lemma step_weight_succ {R : Type*} [One R] (γ lam : ℕ → R) (j : ℕ) (s : MotzkinStep) :
    s.weight γ lam (j + 1) = s.weight (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) j := by
  cases s <;> rfl

private lemma weight_combineFirstReturn {R : Type*} [CommSemiring R] (γ lam : ℕ → R) :
    ∀ {r k j : ℕ} (α : MotzkinPath k j 0) (β : MotzkinPath r 0 0),
      (combineFirstReturn α β).weight γ lam =
        lam 1 * (α.weight (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) * β.weight γ lam)
  | _, _, _, .nil _, β => by
    rw [combineFirstReturn_nil, MotzkinPath.weight_cons, MotzkinStep.weight_down,
      MotzkinPath.weight_nil, one_mul]
  | _, _, _, .cons s hs α, β => by
    rw [combineFirstReturn_cons, MotzkinPath.weight_cons, MotzkinPath.weight_cons,
      step_weight_succ, weight_combineFirstReturn γ lam α β]
    ring

private lemma motzkinWeightSum_one_zero_succ {R : Type*} [CommSemiring R] (γ lam : ℕ → R)
    (m : ℕ) :
    motzkinWeightSum γ lam (m + 1) 1 0 =
      lam 1 * ∑ k ∈ Finset.range (m + 1),
        motzkinWeightSum (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) k 0 0 *
          motzkinWeightSum γ lam (m - k) 0 0 := by
  rw [motzkinWeightSum_def, ← Fintype.sum_equiv (firstReturnEquiv m) _
    (fun ω ↦ ω.weight γ lam) (fun _ ↦ rfl)]
  have hterm : (∑ p : Σ k : Fin (m + 1), MotzkinPath k 0 0 × MotzkinPath (m - k) 0 0,
      (firstReturnEquiv m p).weight γ lam) =
      ∑ k : Fin (m + 1),
        lam 1 * (motzkinWeightSum (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) k 0 0 *
          motzkinWeightSum γ lam (m - k) 0 0) := by
    rw [Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    calc
      ∑ x : MotzkinPath k 0 0 × MotzkinPath (m - k) 0 0,
          (firstReturnEquiv m ⟨k, x⟩).weight γ lam
        = ∑ x : MotzkinPath k 0 0 × MotzkinPath (m - k) 0 0,
            (combineFirstReturn x.1 x.2).weight γ lam := by
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            exact weight_castLen γ lam _ (combineFirstReturn x.1 x.2)
      _ = ∑ x : MotzkinPath k 0 0 × MotzkinPath (m - k) 0 0,
            lam 1 * (x.1.weight (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) *
              x.2.weight γ lam) := by
            refine Finset.sum_congr rfl fun x _ ↦ weight_combineFirstReturn γ lam x.1 x.2
      _ = lam 1 * ∑ x : MotzkinPath k 0 0 × MotzkinPath (m - k) 0 0,
            x.1.weight (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) * x.2.weight γ lam := by
            rw [← Finset.mul_sum]
      _ = lam 1 * ((∑ α : MotzkinPath k 0 0, α.weight (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1))) *
            (∑ β : MotzkinPath (m - k) 0 0, β.weight γ lam)) := by
            rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
      _ = lam 1 * (motzkinWeightSum (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) k 0 0 *
            motzkinWeightSum γ lam (m - k) 0 0) := by
            simp only [motzkinWeightSum_def]
  rw [hterm, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k ↦
      motzkinWeightSum (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) k 0 0 *
        motzkinWeightSum γ lam (m - k) 0 0) (m + 1)]

/-- Length-`1` height-`0` to height-`0` weighted Motzkin path sum:
`motzkinWeightSum γ lam 1 0 0 = γ 0`. -/
theorem motzkinWeightSum_zero_zero_one {R : Type*} [CommSemiring R] (γ lam : ℕ → R) :
    motzkinWeightSum γ lam 1 0 0 = γ 0 := by
  rw [motzkinWeightSum_succ_left, motzkinWeightSum_zero, motzkinWeightSum_zero]
  simp

/-- First-return convolution recurrence at length `m + 2` for weighted Motzkin paths from `0` to
`0`. -/
theorem motzkinWeightSum_zero_zero_succ_succ {R : Type*} [CommSemiring R] (γ lam : ℕ → R)
    (m : ℕ) :
    motzkinWeightSum γ lam (m + 2) 0 0 =
      γ 0 * motzkinWeightSum γ lam (m + 1) 0 0 +
        lam 1 * ∑ k ∈ Finset.range (m + 1),
          motzkinWeightSum (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) k 0 0 *
            motzkinWeightSum γ lam (m - k) 0 0 := by
  rw [motzkinWeightSum_succ_left, add_zero, motzkinWeightSum_one_zero_succ, add_comm]

/-- Unified first-return convolution recurrence for weighted Motzkin paths from height `0` to
height `0` at length `n + 1`. -/
theorem motzkinWeightSum_zero_zero_succ {R : Type*} [CommSemiring R] (γ lam : ℕ → R) (n : ℕ) :
    motzkinWeightSum γ lam (n + 1) 0 0 =
      γ 0 * motzkinWeightSum γ lam n 0 0 +
        match n with
        | 0 => 0
        | m + 1 =>
          lam 1 * ∑ k ∈ Finset.range (m + 1),
            motzkinWeightSum (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) k 0 0 *
              motzkinWeightSum γ lam (m - k) 0 0 := by
  cases n with
  | zero =>
    rw [motzkinWeightSum_zero_zero_one, motzkinWeightSum_zero]
    simp
  | succ m =>
    exact motzkinWeightSum_zero_zero_succ_succ γ lam m

/-! ### Flajolet's J-Fraction Theorem -/

private lemma coeff_X_sq_mul_series {R : Type*} [CommSemiring R] (f : R⟦X⟧) (n : ℕ) :
    PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * f) = PowerSeries.coeff n f := by
  rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]

/-- First-return generating-series functional equation for weighted Motzkin paths over any
commutative semiring `R`:
`motzkinSeries γ lam = 1 + C (γ 0) * X * motzkinSeries γ lam +
C (lam 1) * X ^ 2 * motzkinSeries γ' lam' * motzkinSeries γ lam`. -/
theorem motzkinSeries_functional_eq {R : Type*} [CommSemiring R] (γ lam : ℕ → R) :
    motzkinSeries γ lam =
      1 + PowerSeries.C (γ 0) * PowerSeries.X * motzkinSeries γ lam +
        PowerSeries.C (lam 1) * PowerSeries.X ^ 2 *
          motzkinSeries (fun k ↦ γ (k + 1)) (fun k ↦ lam (k + 1)) * motzkinSeries γ lam := by
  let M : R⟦X⟧ := motzkinSeries γ lam
  let M' : R⟦X⟧ := motzkinSeries (fun k ↦ γ (k + 1)) (fun k ↦ lam (k + 1))
  ext n
  rcases n with _ | _ | m
  · simp [PowerSeries.coeff_zero_eq_constantCoeff]
  · have hzero : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * (M' * M)) = 0 := by
      rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
        zero_mul]
    rw [coeff_motzkinSeries, motzkinWeightSum_zero_zero_one, map_add, map_add,
      PowerSeries.coeff_one, ite_eq_right (fun h ↦ absurd h (by decide)), zero_add,
      mul_assoc (PowerSeries.C (γ 0)) PowerSeries.X M, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
      constantCoeff_motzkinSeries, mul_one,
      mul_assoc (PowerSeries.C (lam 1) * PowerSeries.X ^ 2) M' M,
      mul_assoc (PowerSeries.C (lam 1)) (PowerSeries.X ^ 2) (M' * M),
      PowerSeries.coeff_C_mul, hzero, mul_zero, add_zero]
  · rw [coeff_motzkinSeries, motzkinWeightSum_zero_zero_succ_succ, map_add, map_add,
      PowerSeries.coeff_one, ite_eq_right (fun h ↦ absurd h (by omega)), zero_add]
    have h1 : PowerSeries.coeff (m + 2) (PowerSeries.C (γ 0) * PowerSeries.X * M) =
        γ 0 * motzkinWeightSum γ lam (m + 1) 0 0 := by
      rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
        coeff_motzkinSeries]
    have h2 : PowerSeries.coeff (m + 2) (PowerSeries.C (lam 1) * PowerSeries.X ^ 2 * M' * M) =
        lam 1 * ∑ k ∈ Finset.range (m + 1),
          motzkinWeightSum (fun h ↦ γ (h + 1)) (fun h ↦ lam (h + 1)) k 0 0 *
            motzkinWeightSum γ lam (m - k) 0 0 := by
      rw [mul_assoc (PowerSeries.C (lam 1) * PowerSeries.X ^ 2) M' M,
        mul_assoc (PowerSeries.C (lam 1)) (PowerSeries.X ^ 2) (M' * M),
        PowerSeries.coeff_C_mul, coeff_X_sq_mul_series, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine congrArg (lam 1 * ·) (Finset.sum_congr rfl fun k _ ↦ ?_)
      rw [coeff_motzkinSeries, coeff_motzkinSeries]
    rw [h1, h2]

/-- **Flajolet's $J$-fraction theorem**: over any commutative ring `R`, the ordinary generating
series of weighted Motzkin paths from height `0` to height `0` equals the formal Jacobi-type
continued fraction `PowerSeries.jacobiFraction γ lam`. -/
theorem motzkinSeries_eq_jacobiFraction {R : Type*} [CommRing R] (γ lam : ℕ → R) :
    motzkinSeries γ lam = PowerSeries.jacobiFraction γ lam := by
  let F : ℕ → R⟦X⟧ := fun h ↦ motzkinSeries (fun k ↦ γ (k + h)) (fun k ↦ lam (k + h))
  have hrec : ∀ h, (1 - PowerSeries.C (γ h) * PowerSeries.X -
      PowerSeries.C (lam (h + 1)) * PowerSeries.X ^ 2 * F (h + 1)) * F h = 1 := by
    intro h
    dsimp only [F]
    have heq := motzkinSeries_functional_eq (fun k ↦ γ (k + h)) (fun k ↦ lam (k + h))
    have hγ' : (fun k ↦ γ (k + 1 + h)) = (fun k ↦ γ (k + h + 1)) :=
      funext fun k ↦ congrArg γ (by omega)
    have hlam' : (fun k ↦ lam (k + 1 + h)) = (fun k ↦ lam (k + h + 1)) :=
      funext fun k ↦ congrArg lam (by omega)
    rw [Nat.zero_add, hγ', hlam', Nat.add_comm 1 h] at heq
    have hγ'' : (fun k ↦ γ (k + (h + 1))) = (fun k ↦ γ (k + h + 1)) := rfl
    have hlam'' : (fun k ↦ lam (k + (h + 1))) = (fun k ↦ lam (k + h + 1)) := rfl
    rw [hγ'', hlam'']
    linear_combination heq
  exact PowerSeries.eq_jacobiFraction_of_recurrence hrec

/-- Every coefficient of `PowerSeries.jacobiFraction γ lam` equals the corresponding weighted
Motzkin path sum from height `0` to height `0`. -/
theorem coeff_jacobiFraction_eq_motzkinWeightSum {R : Type*} [CommRing R]
    (γ lam : ℕ → R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.jacobiFraction γ lam) = motzkinWeightSum γ lam n 0 0 := by
  rw [← motzkinSeries_eq_jacobiFraction, coeff_motzkinSeries]

/-- Degree-`0` coefficient of `PowerSeries.jacobiFraction γ lam`. -/
theorem coeff_jacobiFraction_zero {R : Type*} [CommRing R] (γ lam : ℕ → R) :
    PowerSeries.coeff 0 (PowerSeries.jacobiFraction γ lam) = 1 := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_jacobiFraction]

/-- Degree-`1` coefficient of `PowerSeries.jacobiFraction γ lam`: `γ 0`. -/
theorem coeff_jacobiFraction_one {R : Type*} [CommRing R] (γ lam : ℕ → R) :
    PowerSeries.coeff 1 (PowerSeries.jacobiFraction γ lam) = γ 0 := by
  rw [coeff_jacobiFraction_eq_motzkinWeightSum, motzkinWeightSum_zero_zero_one]

/-- Degree-`2` coefficient of `PowerSeries.jacobiFraction γ lam`: `γ 0 ^ 2 + lam 1`. -/
theorem coeff_jacobiFraction_two {R : Type*} [CommRing R] (γ lam : ℕ → R) :
    PowerSeries.coeff 2 (PowerSeries.jacobiFraction γ lam) = γ 0 ^ 2 + lam 1 := by
  rw [coeff_jacobiFraction_eq_motzkinWeightSum, motzkinWeightSum_zero_zero_succ_succ,
    motzkinWeightSum_zero_zero_one, Finset.range_one, Finset.sum_singleton, Nat.sub_zero,
    motzkinWeightSum_zero, motzkinWeightSum_zero]
  simp [sq]

/-- Degree-`3` coefficient of `PowerSeries.jacobiFraction γ lam`:
`γ 0 ^ 3 + 2 * γ 0 * lam 1 + γ 1 * lam 1`. -/
theorem coeff_jacobiFraction_three {R : Type*} [CommRing R] (γ lam : ℕ → R) :
    PowerSeries.coeff 3 (PowerSeries.jacobiFraction γ lam) =
      γ 0 ^ 3 + 2 * γ 0 * lam 1 + γ 1 * lam 1 := by
  rw [coeff_jacobiFraction_eq_motzkinWeightSum, motzkinWeightSum_zero_zero_succ_succ,
    Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]
  have h2 : motzkinWeightSum γ lam 2 0 0 = γ 0 ^ 2 + lam 1 := by
    rw [← coeff_jacobiFraction_eq_motzkinWeightSum, coeff_jacobiFraction_two]
  rw [h2, motzkinWeightSum_zero, motzkinWeightSum_zero, motzkinWeightSum_zero_zero_one,
    motzkinWeightSum_zero_zero_one]
  simp only [↓reduceIte, one_mul, mul_one]
  ring

/-- Odd-degree vanishing for formal $J$-fractions whenever all level-step weights vanish
pointwise (`∀ k, γ k = 0`). -/
theorem coeff_jacobiFraction_odd_of_forall_zero {R : Type*} [CommRing R] {γ : ℕ → R}
    (hγ : ∀ k, γ k = 0) (lam : ℕ → R) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (PowerSeries.jacobiFraction γ lam) = 0 := by
  rw [PowerSeries.jacobiFraction_congr hγ (fun _ _ ↦ rfl),
    coeff_jacobiFraction_eq_motzkinWeightSum]
  exact motzkinWeightSum_zero_left_of_odd lam ⟨m, by omega⟩

/-- Odd-degree vanishing for formal $J$-fractions with vanishing level weights `γ = 0`. -/
theorem coeff_jacobiFraction_odd_of_gamma_zero {R : Type*} [CommRing R] (lam : ℕ → R) (m : ℕ) :
    PowerSeries.coeff (2 * m + 1) (PowerSeries.jacobiFraction 0 lam) = 0 :=
  coeff_jacobiFraction_odd_of_forall_zero (fun _ ↦ rfl) lam m

end Combinatorics

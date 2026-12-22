module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Quadratic Functional Equations and Three-Variable Forms

Foundational algebraic theory of Cauchy's **quadratic functional equation** (also known as the
Jordan–von Neumann parallelogram equation)
$$f(x + y) + f(x - y) = 2 f(x) + 2 f(y) \qquad (x, y \in X)$$
and the **three-variable quadratic functional equation**
$$f(x + y - z) + f(x + z - y) + f(y + z - x)
  = f(x - y) + f(x - z) + f(z - y) + f(x) + f(y) + f(z)$$
on additive commutative groups `X` and `Y`, proved under standard Lean axioms.

We establish basic algebraic consequences (vanishing at `0` under `2`-torsion-freeness, evenness,
quadratic `ℕ`-, `ℤ`-, and `ℚ`-scaling, dyadic and triadic scaling laws over `ℚ`-vector spaces and
characteristic-zero division rings, and vector-space and homomorphism-composition closure), analyze
the three-variable residual and its even and odd parts, prove full equivalence between the
two-variable and three-variable quadratic equations together with the symmetric biadditive
polarization representation `f(x) = A(x, x)`, and exhibit positive and negative witnesses on real
inner product spaces, `ℝ`, and `ℂ`.

## Main declarations

- `FunctionalEquation.IsQuadraticMap`, `FunctionalEquation.isQuadraticMap_def`,
  `FunctionalEquation.isQuadraticMap_iff`, `FunctionalEquation.isQuadraticMap_congr`,
  `FunctionalEquation.IsQuadraticMap.congr`: definition and extensionality API for the quadratic
  functional equation.
- `FunctionalEquation.IsQuadraticMap.two_smul_map_zero`,
  `FunctionalEquation.IsQuadraticMap.map_zero`, `FunctionalEquation.IsQuadraticMap.map_neg`,
  `FunctionalEquation.IsQuadraticMap.map_sub`, `FunctionalEquation.IsQuadraticMap.map_two_nsmul`,
  `FunctionalEquation.IsQuadraticMap.map_nsmul`, `FunctionalEquation.IsQuadraticMap.map_zsmul`,
  `FunctionalEquation.IsQuadraticMap.map_two_pow_smul`,
  `FunctionalEquation.IsQuadraticMap.map_two_pow_smul_of_module`,
  `FunctionalEquation.IsQuadraticMap.map_cast_two_pow_smul`,
  `FunctionalEquation.IsQuadraticMap.map_inv_two_pow_smul`,
  `FunctionalEquation.IsQuadraticMap.map_rat_smul`,
  `FunctionalEquation.IsQuadraticMap.map_div_two`,
  `FunctionalEquation.IsQuadraticMap.map_div_three`: elementary algebraic identities and
  scaling laws for quadratic maps.
- `FunctionalEquation.IsQuadraticMap.zero`, `FunctionalEquation.IsQuadraticMap.add`,
  `FunctionalEquation.IsQuadraticMap.neg`, `FunctionalEquation.IsQuadraticMap.sub`,
  `FunctionalEquation.IsQuadraticMap.smul`, `FunctionalEquation.IsQuadraticMap.comp_addMonoidHom`,
  `FunctionalEquation.IsQuadraticMap.addMonoidHom_comp`: closure of quadratic maps under pointwise
  operations and additive homomorphism composition.
- `FunctionalEquation.IsThreeVarQuadratic`, `FunctionalEquation.isThreeVarQuadratic_def`,
  `FunctionalEquation.isThreeVarQuadratic_iff`, `FunctionalEquation.threeVarQuadraticResidual`,
  `FunctionalEquation.threeVarQuadraticResidual_def`,
  `FunctionalEquation.threeVarQuadraticResidual_apply`,
  `FunctionalEquation.isThreeVarQuadratic_iff_residual_eq_zero`: three-variable quadratic
  functional equation, residual operator, specializations, and even/odd part formulas.
- `FunctionalEquation.isThreeVarQuadratic_iff_isQuadraticMap`,
  `FunctionalEquation.isThreeVarQuadratic_iff_isQuadraticMap_of_module`,
  `FunctionalEquation.IsQuadraticMap.exists_symmetric_biadditive`,
  `FunctionalEquation.IsQuadraticMap.exists_symmetric_biadditive_of_module`,
  `FunctionalEquation.IsThreeVarQuadratic.exists_symmetric_biadditive`,
  `FunctionalEquation.IsThreeVarQuadratic.exists_symmetric_biadditive_of_module`,
  `FunctionalEquation.isQuadraticMap_of_biadditive`,
  `FunctionalEquation.isQuadraticMap_of_symmetric_biadditive`,
  `FunctionalEquation.isThreeVarQuadratic_of_symmetric_biadditive`: equivalence of the two forms
  and representation by biadditive and symmetric biadditive maps.
- `FunctionalEquation.isQuadraticMap_sq_real`, `FunctionalEquation.isThreeVarQuadratic_sq_real`,
  `FunctionalEquation.isQuadraticMap_norm_sq`,
  `FunctionalEquation.isQuadraticMap_normSq_complex`,
  `FunctionalEquation.isQuadraticMap_complex_normSq_ofReal`,
  `FunctionalEquation.isThreeVarQuadratic_normSq_complex`,
  `FunctionalEquation.not_isQuadraticMap_id_real`,
  `FunctionalEquation.not_isThreeVarQuadratic_id_real`: positive and negative witnesses on real
  inner product spaces, `ℝ`, and `ℂ`.

## References

* Abderrahman Baza, Mohamed Rossafi, Arul Joseph Gnanaprakasam, *Stability of quadratic
  functional equation in modular spaces*, arXiv:2505.07822 (2025) (source licensed under CC BY
  4.0).
-/

public section

namespace FunctionalEquation

section Helpers

private theorem eq_zero_of_nsmul_eq_zero_of_module (𝕜 : Type*) {Y : Type*}
    [DivisionRing 𝕜] [CharZero 𝕜] [AddCommGroup Y] [Module 𝕜 Y] {n : ℕ} (hn : n ≠ 0)
    {z : Y} (hz : n • z = 0) : z = 0 := by
  have hne : (n : 𝕜) ≠ 0 := Nat.cast_ne_zero.mpr hn
  calc z = ((n : 𝕜)⁻¹ * (n : 𝕜)) • z := by rw [inv_mul_cancel₀ hne, one_smul]
    _ = (n : 𝕜)⁻¹ • (n • z) := by rw [mul_smul, Nat.cast_smul_eq_nsmul]
    _ = 0 := by rw [hz, smul_zero]

end Helpers

section QuadraticMap

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- A map `f : X → Y` between additive commutative groups satisfies **Cauchy's quadratic
functional equation** if `f (x + y) + f (x - y) = 2 • f x + 2 • f y` for all `x, y : X`. -/
@[expose]
def IsQuadraticMap (f : X → Y) : Prop :=
  ∀ x y : X, f (x + y) + f (x - y) = 2 • f x + 2 • f y

/-- Definitional equality for `FunctionalEquation.IsQuadraticMap`. -/
theorem isQuadraticMap_def (f : X → Y) :
    IsQuadraticMap f = ∀ x y : X, f (x + y) + f (x - y) = 2 • f x + 2 • f y := by rfl

/-- Characterization of `FunctionalEquation.IsQuadraticMap`. -/
@[simp, grind =]
theorem isQuadraticMap_iff (f : X → Y) :
    IsQuadraticMap f ↔ ∀ x y : X, f (x + y) + f (x - y) = 2 • f x + 2 • f y := by rfl

/-- Congruence for `FunctionalEquation.IsQuadraticMap` under pointwise equality. -/
theorem isQuadraticMap_congr {f g : X → Y} (h : ∀ x, f x = g x) :
    IsQuadraticMap f ↔ IsQuadraticMap g := by simp only [isQuadraticMap_iff, h]

/-- Transport of `FunctionalEquation.IsQuadraticMap` along pointwise equality. -/
theorem IsQuadraticMap.congr {f g : X → Y} (hf : IsQuadraticMap f) (h : ∀ x, f x = g x) :
    IsQuadraticMap g := (isQuadraticMap_congr h).mp hf

/-- Any quadratic map `f : X → Y` satisfies `2 • f 0 = 0`. -/
theorem IsQuadraticMap.two_smul_map_zero {f : X → Y} (hf : IsQuadraticMap f) : 2 • f 0 = 0 := by
  have h := hf 0 0
  simp only [add_zero, sub_zero, two_nsmul] at h ⊢
  exact add_left_cancel (h.symm.trans (add_zero (f 0 + f 0)).symm)

/-- If `Y` has no `2`-torsion (`2 • z = 0 → z = 0`), any quadratic map vanishes at `0`. -/
theorem IsQuadraticMap.map_zero_of_two_smul_eq_zero {f : X → Y} (hf : IsQuadraticMap f)
    (h2 : ∀ z : Y, 2 • z = 0 → z = 0) : f 0 = 0 :=
  h2 (f 0) hf.two_smul_map_zero

/-- Any quadratic map taking values in a `ℚ`-vector space vanishes at `0`. -/
theorem IsQuadraticMap.map_zero [Module ℚ Y] {f : X → Y} (hf : IsQuadraticMap f) : f 0 = 0 :=
  eq_zero_of_nsmul_eq_zero_of_module ℚ (by decide) hf.two_smul_map_zero

/-- Any quadratic map into a module over a characteristic-zero division ring vanishes at `0`. -/
theorem IsQuadraticMap.map_zero_of_module (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] [Module 𝕜 Y]
    {f : X → Y} (hf : IsQuadraticMap f) : f 0 = 0 :=
  eq_zero_of_nsmul_eq_zero_of_module 𝕜 (by decide) hf.two_smul_map_zero

/-- Every quadratic map `f : X → Y` is an even function: `f (-x) = f x`. -/
theorem IsQuadraticMap.map_neg {f : X → Y} (hf : IsQuadraticMap f) (x : X) : f (-x) = f x := by
  have h := hf 0 x
  simp only [zero_add, zero_sub] at h
  rw [hf.two_smul_map_zero, zero_add, two_nsmul] at h
  exact add_left_cancel h

/-- Every quadratic map `f : X → Y` is symmetric under swapping differences:
`f (x - y) = f (y - x)`. -/
theorem IsQuadraticMap.map_sub {f : X → Y} (hf : IsQuadraticMap f) (x y : X) :
    f (x - y) = f (y - x) := by rw [← neg_sub y x, hf.map_neg]

/-- If `f : X → Y` is quadratic and `f 0 = 0`, then `f (2 • x) = 4 • f x`. -/
theorem IsQuadraticMap.map_two_nsmul_of_map_zero {f : X → Y} (hf : IsQuadraticMap f)
    (hf0 : f 0 = 0) (x : X) : f (2 • x) = 4 • f x := by
  have h := hf x x
  rw [← two_nsmul, sub_self, hf0, add_zero, ← add_nsmul] at h
  exact h

/-- For a quadratic map `f : X → Y` into a `ℚ`-vector space, `f (2 • x) = 4 • f x`. -/
theorem IsQuadraticMap.map_two_nsmul [Module ℚ Y] {f : X → Y} (hf : IsQuadraticMap f)
    (x : X) : f (2 • x) = 4 • f x :=
  hf.map_two_nsmul_of_map_zero hf.map_zero x

/-- If `f : X → Y` is quadratic and `f 0 = 0`, then `f (n • x) = n ^ 2 • f x` for all `n : ℕ`. -/
theorem IsQuadraticMap.map_nsmul_of_map_zero {f : X → Y} (hf : IsQuadraticMap f)
    (hf0 : f 0 = 0) (n : ℕ) (x : X) : f (n • x) = n ^ 2 • f x := by
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | m
    · simp [hf0]
    · simp
    · have hk1 : m + 1 < m + 2 := Nat.lt_succ_self _
      have hk0 : m < m + 2 := Nat.lt_trans (Nat.lt_succ_self _) hk1
      have hstep := hf ((m + 1) • x) x
      rw [show (m + 1) • x + x = (m + 1 + 1) • x by simp only [add_nsmul, one_nsmul],
        show (m + 1) • x - x = m • x by rw [add_nsmul, one_nsmul, add_sub_cancel_right],
        ih (m + 1) hk1, ih m hk0] at hstep
      refine add_right_cancel (b := m ^ 2 • f x) ?_
      rw [hstep, ← mul_smul, ← add_nsmul, ← add_nsmul]
      congr 1; ring

/-- If `f : X → Y` is quadratic and `Y` has no `2`-torsion, then `f (n • x) = n ^ 2 • f x`. -/
theorem IsQuadraticMap.map_nsmul_of_two_smul_eq_zero {f : X → Y} (hf : IsQuadraticMap f)
    (h2 : ∀ z : Y, 2 • z = 0 → z = 0) (n : ℕ) (x : X) : f (n • x) = n ^ 2 • f x :=
  hf.map_nsmul_of_map_zero (hf.map_zero_of_two_smul_eq_zero h2) n x

/-- For a quadratic map `f : X → Y` into a `ℚ`-vector space, `f (n • x) = n ^ 2 • f x`. -/
theorem IsQuadraticMap.map_nsmul [Module ℚ Y] {f : X → Y} (hf : IsQuadraticMap f)
    (n : ℕ) (x : X) : f (n • x) = n ^ 2 • f x :=
  hf.map_nsmul_of_map_zero hf.map_zero n x

/-- For a quadratic map `f : X → Y` into a module over a characteristic-zero division ring `𝕜`,
`f (n • x) = n ^ 2 • f x` for all `n : ℕ`. -/
theorem IsQuadraticMap.map_nsmul_of_module (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] [Module 𝕜 Y]
    {f : X → Y} (hf : IsQuadraticMap f) (n : ℕ) (x : X) : f (n • x) = n ^ 2 • f x :=
  hf.map_nsmul_of_map_zero (hf.map_zero_of_module 𝕜) n x

/-- If `f : X → Y` is quadratic and `f 0 = 0`, then `f (k • x) = k ^ 2 • f x` for all `k : ℤ`. -/
theorem IsQuadraticMap.map_zsmul_of_map_zero {f : X → Y} (hf : IsQuadraticMap f)
    (hf0 : f 0 = 0) (k : ℤ) (x : X) : f (k • x) = k ^ 2 • f x := by
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, natCast_zsmul, hf.map_nsmul_of_map_zero hf0 n x, ← natCast_zsmul]
    norm_cast
  | negSucc n =>
    rw [Int.negSucc_eq, neg_smul, hf.map_neg,
      show ((n : ℤ) + 1) • x = (n + 1) • x by rw [← Nat.cast_one, ← Nat.cast_add, natCast_zsmul],
      hf.map_nsmul_of_map_zero hf0 (n + 1) x, ← natCast_zsmul]
    congr 1

/-- If `f : X → Y` is quadratic and `Y` has no `2`-torsion, then `f (k • x) = k ^ 2 • f x`. -/
theorem IsQuadraticMap.map_zsmul_of_two_smul_eq_zero {f : X → Y} (hf : IsQuadraticMap f)
    (h2 : ∀ z : Y, 2 • z = 0 → z = 0) (k : ℤ) (x : X) : f (k • x) = k ^ 2 • f x :=
  hf.map_zsmul_of_map_zero (hf.map_zero_of_two_smul_eq_zero h2) k x

/-- For a quadratic map `f : X → Y` into a `ℚ`-vector space, `f (k • x) = k ^ 2 • f x`. -/
theorem IsQuadraticMap.map_zsmul [Module ℚ Y] {f : X → Y} (hf : IsQuadraticMap f)
    (k : ℤ) (x : X) : f (k • x) = k ^ 2 • f x :=
  hf.map_zsmul_of_map_zero hf.map_zero k x

/-- For a quadratic map `f : X → Y` into a module over a characteristic-zero division ring `𝕜`,
`f (k • x) = k ^ 2 • f x` for all `k : ℤ`. -/
theorem IsQuadraticMap.map_zsmul_of_module (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜] [Module 𝕜 Y]
    {f : X → Y} (hf : IsQuadraticMap f) (k : ℤ) (x : X) : f (k • x) = k ^ 2 • f x :=
  hf.map_zsmul_of_map_zero (hf.map_zero_of_module 𝕜) k x

/-- If `f : X → Y` is quadratic and `f 0 = 0`, then `f (2 ^ n • x) = 4 ^ n • f x`. -/
theorem IsQuadraticMap.map_two_pow_smul_of_map_zero {f : X → Y} (hf : IsQuadraticMap f)
    (hf0 : f 0 = 0) (n : ℕ) (x : X) : f (2 ^ n • x) = 4 ^ n • f x := by
  rw [hf.map_nsmul_of_map_zero hf0 (2 ^ n) x, ← pow_mul, mul_comm, pow_mul]; norm_num

/-- If `f : X → Y` is quadratic and `Y` has no `2`-torsion, `f (2 ^ n • x) = 4 ^ n • f x`. -/
theorem IsQuadraticMap.map_two_pow_smul_of_two_smul_eq_zero {f : X → Y} (hf : IsQuadraticMap f)
    (h2 : ∀ z : Y, 2 • z = 0 → z = 0) (n : ℕ) (x : X) : f (2 ^ n • x) = 4 ^ n • f x :=
  hf.map_two_pow_smul_of_map_zero (hf.map_zero_of_two_smul_eq_zero h2) n x

/-- For a quadratic map `f : X → Y` into a `ℚ`-vector space, `f (2 ^ n • x) = 4 ^ n • f x`. -/
theorem IsQuadraticMap.map_two_pow_smul [Module ℚ Y] {f : X → Y} (hf : IsQuadraticMap f)
    (n : ℕ) (x : X) : f (2 ^ n • x) = 4 ^ n • f x :=
  hf.map_two_pow_smul_of_map_zero hf.map_zero n x

/-- For a quadratic map `f : X → Y` into a module over a characteristic-zero division ring `𝕜`,
`f (2 ^ n • x) = 4 ^ n • f x` for all `n : ℕ`. -/
theorem IsQuadraticMap.map_two_pow_smul_of_module (𝕜 : Type*) [DivisionRing 𝕜] [CharZero 𝕜]
    [Module 𝕜 Y] {f : X → Y} (hf : IsQuadraticMap f) (n : ℕ) (x : X) :
    f (2 ^ n • x) = 4 ^ n • f x :=
  hf.map_two_pow_smul_of_map_zero (hf.map_zero_of_module 𝕜) n x

/-- For a quadratic map `f : X → Y` between modules over a characteristic-zero division ring `𝕜`,
`f ((2 : 𝕜) ^ n • x) = (4 : 𝕜) ^ n • f x` for all `n : ℕ`. -/
theorem IsQuadraticMap.map_cast_two_pow_smul {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [Module 𝕜 X] [Module 𝕜 Y] {f : X → Y} (hf : IsQuadraticMap f) (n : ℕ) (x : X) :
    f ((2 : 𝕜) ^ n • x) = (4 : 𝕜) ^ n • f x := by
  rw [show (2 : 𝕜) ^ n = ((2 ^ n : ℕ) : 𝕜) by norm_cast, Nat.cast_smul_eq_nsmul,
    show (4 : 𝕜) ^ n = ((4 ^ n : ℕ) : 𝕜) by norm_cast, Nat.cast_smul_eq_nsmul]
  exact hf.map_two_pow_smul_of_module 𝕜 n x

/-- For a quadratic map `f : X → Y` between modules over a characteristic-zero division ring `𝕜`,
`f (((2 : 𝕜)⁻¹) ^ n • x) = ((4 : 𝕜)⁻¹) ^ n • f x` for all `n : ℕ`. -/
theorem IsQuadraticMap.map_inv_two_pow_smul {𝕜 : Type*} [DivisionRing 𝕜] [CharZero 𝕜]
    [Module 𝕜 X] [Module 𝕜 Y] {f : X → Y} (hf : IsQuadraticMap f) (n : ℕ) (x : X) :
    f (((2 : 𝕜)⁻¹) ^ n • x) = ((4 : 𝕜)⁻¹) ^ n • f x := by
  have h2ne : (2 : 𝕜) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have h4ne : (4 : 𝕜) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hfwd := hf.map_cast_two_pow_smul (𝕜 := 𝕜) n (((2 : 𝕜)⁻¹) ^ n • x)
  rw [← mul_smul, inv_pow, mul_inv_cancel₀ h2ne, one_smul] at hfwd
  calc f (((2 : 𝕜)⁻¹) ^ n • x)
      = ((4 : 𝕜) ^ n)⁻¹ • ((4 : 𝕜) ^ n • f (((2 : 𝕜)⁻¹) ^ n • x)) := by
          rw [← mul_smul, inv_mul_cancel₀ h4ne, one_smul]
    _ = ((4 : 𝕜)⁻¹) ^ n • f x := by rw [inv_pow, ← hfwd, inv_pow]

/-- Every quadratic map `f : X → Y` between `ℚ`-vector spaces is `ℚ`-quadratic homogeneous:
`f (q • x) = (q ^ 2) • f x`. -/
theorem IsQuadraticMap.map_rat_smul [Module ℚ X] [Module ℚ Y] {f : X → Y}
    (hf : IsQuadraticMap f) (q : ℚ) (x : X) :
    f (q • x) = (q ^ 2) • f x := by
  have hden : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have h1 : ((q.den : ℚ) ^ 2) • f (q • x) = f ((q.den : ℕ) • (q • x)) := by
    rw [hf.map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_pow]
  have h2 : (q.den : ℕ) • (q • x) = q.num • x := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_smul, Rat.den_mul_eq_num, Int.cast_smul_eq_zsmul]
  rw [h2, hf.map_zsmul, ← Int.cast_smul_eq_zsmul ℚ, Int.cast_pow] at h1
  have hnum : (q.num : ℚ) = (q.den : ℚ) * q := by
    rw [mul_comm, ← Rat.mul_den_eq_num]
  apply smul_right_injective Y (pow_ne_zero 2 hden)
  calc ((q.den : ℚ) ^ 2) • f (q • x)
      = ((q.num : ℚ) ^ 2) • f x := h1
    _ = (((q.den : ℚ) ^ 2) * q ^ 2) • f x := by
        congr 1
        rw [hnum]
        ring
    _ = ((q.den : ℚ) ^ 2) • (q ^ 2 • f x) := mul_smul _ _ _

/-- Dyadic halving law `(4 : ℚ) • f ((2 : ℚ)⁻¹ • x) = f x` for quadratic maps between
`ℚ`-vector spaces. -/
theorem IsQuadraticMap.map_div_two [Module ℚ X] [Module ℚ Y] {f : X → Y}
    (hf : IsQuadraticMap f) (x : X) :
    (4 : ℚ) • f ((2 : ℚ)⁻¹ • x) = f x := by
  rw [hf.map_rat_smul, smul_smul]
  norm_num

/-- Triadic trisection law `(9 : ℚ) • f ((3 : ℚ)⁻¹ • x) = f x` for quadratic maps between
`ℚ`-vector spaces. -/
theorem IsQuadraticMap.map_div_three [Module ℚ X] [Module ℚ Y] {f : X → Y}
    (hf : IsQuadraticMap f) (x : X) :
    (9 : ℚ) • f ((3 : ℚ)⁻¹ • x) = f x := by
  rw [hf.map_rat_smul, smul_smul]
  norm_num

/-- The zero map satisfies Cauchy's quadratic functional equation. -/
theorem IsQuadraticMap.zero : IsQuadraticMap (0 : X → Y) := by
  intro _ _
  simp

/-- The pointwise sum of two quadratic maps is quadratic. -/
theorem IsQuadraticMap.add {f g : X → Y} (hf : IsQuadraticMap f) (hg : IsQuadraticMap g) :
    IsQuadraticMap (f + g) := by
  intro x y
  calc (f + g) (x + y) + (f + g) (x - y)
      = (f (x + y) + f (x - y)) + (g (x + y) + g (x - y)) := by
          simp only [Pi.add_apply]; abel
    _ = (2 • f x + 2 • f y) + (2 • g x + 2 • g y) := by rw [hf x y, hg x y]
    _ = 2 • (f + g) x + 2 • (f + g) y := by
          simp only [Pi.add_apply, nsmul_add]; abel

/-- The pointwise negation of a quadratic map is quadratic. -/
theorem IsQuadraticMap.neg {f : X → Y} (hf : IsQuadraticMap f) :
    IsQuadraticMap (-f) := by
  intro x y
  calc (-f) (x + y) + (-f) (x - y)
      = -(f (x + y) + f (x - y)) := by simp only [Pi.neg_apply]; abel
    _ = -(2 • f x + 2 • f y) := by rw [hf x y]
    _ = 2 • (-f) x + 2 • (-f) y := by
          simp only [Pi.neg_apply]; abel

/-- The pointwise difference of two quadratic maps is quadratic. -/
theorem IsQuadraticMap.sub {f g : X → Y} (hf : IsQuadraticMap f) (hg : IsQuadraticMap g) :
    IsQuadraticMap (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Scalar multiples of a quadratic map are quadratic. -/
theorem IsQuadraticMap.smul {R : Type*} [Semiring R] [Module R Y] (c : R) {f : X → Y}
    (hf : IsQuadraticMap f) : IsQuadraticMap (c • f) := by
  intro x y
  calc (c • f) (x + y) + (c • f) (x - y)
      = c • (f (x + y) + f (x - y)) := by simp only [Pi.smul_apply, smul_add]
    _ = c • (2 • f x + 2 • f y) := by rw [hf x y]
    _ = 2 • (c • f) x + 2 • (c • f) y := by
          simp only [Pi.smul_apply, smul_add, smul_comm c (2 : ℕ)]

/-- Precomposition of a quadratic map with an additive group homomorphism is quadratic. -/
theorem IsQuadraticMap.comp_addMonoidHom {W : Type*} [AddCommGroup W] {f : X → Y}
    (hf : IsQuadraticMap f) (φ : W →+ X) : IsQuadraticMap (f ∘ φ) := by
  intro u v
  simp only [Function.comp_apply, map_add, _root_.map_sub]
  exact hf (φ u) (φ v)

/-- Postcomposition of a quadratic map with an additive group homomorphism is quadratic. -/
theorem IsQuadraticMap.addMonoidHom_comp {Z : Type*} [AddCommGroup Z] {f : X → Y}
    (hf : IsQuadraticMap f) (ψ : Y →+ Z) : IsQuadraticMap (ψ ∘ f) := by
  intro x y
  simp only [Function.comp_apply, ← _root_.map_nsmul, ← map_add]
  exact congrArg ψ (hf x y)

end QuadraticMap

section ThreeVarQuadratic

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- A map `f : X → Y` satisfies the **three-variable quadratic functional equation** if
`f (x + y - z) + f (x + z - y) + f (y + z - x) =
  f (x - y) + f (x - z) + f (z - y) + f x + f y + f z` for all `x, y, z : X`. -/
def IsThreeVarQuadratic (f : X → Y) : Prop :=
  ∀ x y z : X,
    f (x + y - z) + f (x + z - y) + f (y + z - x) =
      f (x - y) + f (x - z) + f (z - y) + f x + f y + f z

/-- Definitional equality for `FunctionalEquation.IsThreeVarQuadratic`. -/
theorem isThreeVarQuadratic_def (f : X → Y) :
    IsThreeVarQuadratic f =
      ∀ x y z : X,
        f (x + y - z) + f (x + z - y) + f (y + z - x) =
          f (x - y) + f (x - z) + f (z - y) + f x + f y + f z := by rfl

/-- Characterization of `FunctionalEquation.IsThreeVarQuadratic`. -/
@[simp, grind =]
theorem isThreeVarQuadratic_iff (f : X → Y) :
    IsThreeVarQuadratic f ↔
      ∀ x y z : X,
        f (x + y - z) + f (x + z - y) + f (y + z - x) =
          f (x - y) + f (x - z) + f (z - y) + f x + f y + f z := by rfl

/-- Congruence for `FunctionalEquation.IsThreeVarQuadratic` under pointwise equality. -/
theorem isThreeVarQuadratic_congr {f g : X → Y} (h : ∀ x, f x = g x) :
    IsThreeVarQuadratic f ↔ IsThreeVarQuadratic g := by simp only [isThreeVarQuadratic_iff, h]

/-- Transport of `FunctionalEquation.IsThreeVarQuadratic` along pointwise equality. -/
theorem IsThreeVarQuadratic.congr {f g : X → Y} (hf : IsThreeVarQuadratic f)
    (h : ∀ x, f x = g x) : IsThreeVarQuadratic g := (isThreeVarQuadratic_congr h).mp hf

/-- The residual operator associated to the three-variable quadratic functional equation. -/
def threeVarQuadraticResidual (f : X → Y) (x y z : X) : Y :=
  f (x + y - z) + f (x + z - y) + f (y + z - x) -
    f (x - y) - f (x - z) - f (z - y) - f x - f y - f z

/-- Definitional equality for `FunctionalEquation.threeVarQuadraticResidual`. -/
theorem threeVarQuadraticResidual_def (f : X → Y) (x y z : X) :
    threeVarQuadraticResidual f x y z =
      f (x + y - z) + f (x + z - y) + f (y + z - x) -
        f (x - y) - f (x - z) - f (z - y) - f x - f y - f z := by rfl

/-- Pointwise evaluation formula for `FunctionalEquation.threeVarQuadraticResidual`. -/
@[simp, grind =]
theorem threeVarQuadraticResidual_apply (f : X → Y) (x y z : X) :
    threeVarQuadraticResidual f x y z =
      f (x + y - z) + f (x + z - y) + f (y + z - x) -
        f (x - y) - f (x - z) - f (z - y) - f x - f y - f z := by rfl

/-- A map satisfies `IsThreeVarQuadratic` if and only if its three-variable quadratic residual
vanishes identically. -/
theorem isThreeVarQuadratic_iff_residual_eq_zero (f : X → Y) :
    IsThreeVarQuadratic f ↔ ∀ x y z : X, threeVarQuadraticResidual f x y z = 0 := by
  have hrew : ∀ x y z : X,
      threeVarQuadraticResidual f x y z =
        (f (x + y - z) + f (x + z - y) + f (y + z - x)) -
          (f (x - y) + f (x - z) + f (z - y) + f x + f y + f z) := fun x y z ↦ by
    rw [threeVarQuadraticResidual_def]; abel
  simp only [isThreeVarQuadratic_iff, hrew, sub_eq_zero]

/-- Evaluating the three-variable quadratic residual at `(0, 0, 0)` yields `-(3 • f 0)`. -/
theorem threeVarQuadraticResidual_zero_zero_zero (f : X → Y) :
    threeVarQuadraticResidual f 0 0 0 = -(3 • f 0) := by
  simp only [threeVarQuadraticResidual_def, add_zero, sub_self]; abel_nf

/-- Evaluating the three-variable quadratic residual at `(x, 0, 0)` gives `f (-x) - f x`
whenever `f 0 = 0`. -/
theorem threeVarQuadraticResidual_self_zero_zero {f : X → Y} (hf0 : f 0 = 0) (x : X) :
    threeVarQuadraticResidual f x 0 0 = f (-x) - f x := by
  simp only [threeVarQuadraticResidual_def, add_zero, sub_zero, zero_sub, sub_self, hf0]; abel

/-- Evaluating the three-variable quadratic residual at `(x, x, 0)` gives
`f (2 • x) - 3 • f x - f (-x)` (for any `f : X → Y`, without assuming `f 0 = 0`). -/
theorem threeVarQuadraticResidual_self_self_zero (f : X → Y) (x : X) :
    threeVarQuadraticResidual f x x 0 = f (2 • x) - 3 • f x - f (-x) := by
  simp only [threeVarQuadraticResidual_def, sub_zero, sub_self, zero_sub]
  rw [← two_nsmul]; abel_nf

/-- Evaluating the three-variable quadratic residual at `(x, 0, x)` gives
`f (2 • x) - 4 • f x` (for any `f : X → Y`, without assuming `f 0 = 0`). -/
theorem threeVarQuadraticResidual_two_smul_self (f : X → Y) (x : X) :
    threeVarQuadraticResidual f x 0 x = f (2 • x) - 4 • f x := by
  simp only [threeVarQuadraticResidual_def, add_zero, sub_self, zero_add, sub_zero]
  rw [← two_nsmul]; abel_nf

/-- Additivity of `threeVarQuadraticResidual` in the function argument. -/
theorem threeVarQuadraticResidual_add (f g : X → Y) (x y z : X) :
    threeVarQuadraticResidual (f + g) x y z =
      threeVarQuadraticResidual f x y z + threeVarQuadraticResidual g x y z := by
  simp only [threeVarQuadraticResidual_def, Pi.add_apply]; abel

/-- Subtraction linearity of `threeVarQuadraticResidual` in the function argument. -/
theorem threeVarQuadraticResidual_sub (f g : X → Y) (x y z : X) :
    threeVarQuadraticResidual (f - g) x y z =
      threeVarQuadraticResidual f x y z - threeVarQuadraticResidual g x y z := by
  simp only [threeVarQuadraticResidual_def, Pi.sub_apply]; abel

/-- Scalar linearity of `threeVarQuadraticResidual` in the function argument. -/
theorem threeVarQuadraticResidual_smul {R : Type*} [Semiring R] [Module R Y]
    (c : R) (f : X → Y) (x y z : X) :
    threeVarQuadraticResidual (c • f) x y z = c • threeVarQuadraticResidual f x y z := by
  simp only [threeVarQuadraticResidual_def, Pi.smul_apply, smul_add, smul_sub]

/-- Composing with negation negates all three arguments of `threeVarQuadraticResidual`. -/
theorem threeVarQuadraticResidual_comp_neg (f : X → Y) (x y z : X) :
    threeVarQuadraticResidual (fun t ↦ f (-t)) x y z =
      threeVarQuadraticResidual f (-x) (-y) (-z) := by
  simp only [threeVarQuadraticResidual_def]
  rw [show -(x + y - z) = -x + -y - -z by abel, show -(x + z - y) = -x + -z - -y by abel,
    show -(y + z - x) = -y + -z - -x by abel, show -(x - y) = -x - -y by abel,
    show -(x - z) = -x - -z by abel, show -(z - y) = -z - -y by abel]

/-- Three-variable quadratic residual of the even part `t ↦ (2⁻¹ : 𝕜) • (f t + f (-t))`. -/
theorem threeVarQuadraticResidual_evenPart {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 Y]
    (f : X → Y) (x y z : X) :
    threeVarQuadraticResidual (fun t ↦ (2⁻¹ : 𝕜) • (f t + f (-t))) x y z =
      (2⁻¹ : 𝕜) •
        (threeVarQuadraticResidual f x y z + threeVarQuadraticResidual f (-x) (-y) (-z)) := by
  change threeVarQuadraticResidual ((2⁻¹ : 𝕜) • (f + fun t ↦ f (-t))) x y z = _
  rw [threeVarQuadraticResidual_smul, threeVarQuadraticResidual_add,
    threeVarQuadraticResidual_comp_neg]

/-- Three-variable quadratic residual of the odd part `t ↦ (2⁻¹ : 𝕜) • (f t - f (-t))`. -/
theorem threeVarQuadraticResidual_oddPart {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 Y]
    (f : X → Y) (x y z : X) :
    threeVarQuadraticResidual (fun t ↦ (2⁻¹ : 𝕜) • (f t - f (-t))) x y z =
      (2⁻¹ : 𝕜) •
        (threeVarQuadraticResidual f x y z - threeVarQuadraticResidual f (-x) (-y) (-z)) := by
  change threeVarQuadraticResidual ((2⁻¹ : 𝕜) • (f - fun t ↦ f (-t))) x y z = _
  rw [threeVarQuadraticResidual_smul, threeVarQuadraticResidual_sub,
    threeVarQuadraticResidual_comp_neg]

/-- The even part `t ↦ (2⁻¹ : 𝕜) • (f t + f (-t))` of a solution of `IsThreeVarQuadratic` also
satisfies `IsThreeVarQuadratic`. -/
theorem IsThreeVarQuadratic.evenPart {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 Y]
    {f : X → Y} (hf : IsThreeVarQuadratic f) :
    IsThreeVarQuadratic (fun t ↦ (2⁻¹ : 𝕜) • (f t + f (-t))) := by
  rw [isThreeVarQuadratic_iff_residual_eq_zero] at hf ⊢
  intro x y z
  rw [threeVarQuadraticResidual_evenPart, hf x y z, hf (-x) (-y) (-z), add_zero, smul_zero]

/-- The odd part `t ↦ (2⁻¹ : 𝕜) • (f t - f (-t))` of a solution of `IsThreeVarQuadratic` also
satisfies `IsThreeVarQuadratic`. -/
theorem IsThreeVarQuadratic.oddPart {𝕜 : Type*} [DivisionRing 𝕜] [Module 𝕜 Y]
    {f : X → Y} (hf : IsThreeVarQuadratic f) :
    IsThreeVarQuadratic (fun t ↦ (2⁻¹ : 𝕜) • (f t - f (-t))) := by
  rw [isThreeVarQuadratic_iff_residual_eq_zero] at hf ⊢
  intro x y z
  rw [threeVarQuadraticResidual_oddPart, hf x y z, hf (-x) (-y) (-z), sub_zero, smul_zero]

end ThreeVarQuadratic

section EquivalenceAndBiadditive

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Every solution of the three-variable quadratic functional equation satisfies `3 • f 0 = 0`. -/
theorem IsThreeVarQuadratic.three_smul_map_zero {f : X → Y} (hf : IsThreeVarQuadratic f) :
    3 • f 0 = 0 := by
  have h := (isThreeVarQuadratic_iff_residual_eq_zero f).mp hf 0 0 0
  rwa [threeVarQuadraticResidual_zero_zero_zero, neg_eq_zero] at h

/-- If `Y` has no `3`-torsion (`3 • z = 0 → z = 0`), then every solution of the three-variable
quadratic equation vanishes at `0`. -/
theorem IsThreeVarQuadratic.map_zero_of_three_smul_eq_zero {f : X → Y}
    (hf : IsThreeVarQuadratic f) (h3 : ∀ z : Y, 3 • z = 0 → z = 0) : f 0 = 0 :=
  h3 (f 0) hf.three_smul_map_zero

/-- Any solution of the three-variable quadratic equation vanishing at `0` is even. -/
theorem IsThreeVarQuadratic.map_neg_of_map_zero {f : X → Y} (hf : IsThreeVarQuadratic f)
    (hf0 : f 0 = 0) (x : X) : f (-x) = f x := by
  have h := (isThreeVarQuadratic_iff_residual_eq_zero f).mp hf x 0 0
  rw [threeVarQuadraticResidual_self_zero_zero hf0] at h
  exact sub_eq_zero.mp h

/-- Any solution of the three-variable quadratic equation vanishing at `0` satisfies Cauchy's
two-variable quadratic functional equation. -/
theorem IsThreeVarQuadratic.isQuadraticMap_of_map_zero {f : X → Y} (hf : IsThreeVarQuadratic f)
    (hf0 : f 0 = 0) : IsQuadraticMap f := by
  intro x y
  have h := hf x y 0
  have heven : f (y - x) = f (x - y) := by rw [← neg_sub x y, hf.map_neg_of_map_zero hf0]
  simp only [sub_zero, add_zero, zero_sub, hf0, heven, hf.map_neg_of_map_zero hf0 y] at h
  refine add_left_cancel (a := f (x - y)) ?_
  calc f (x - y) + (f (x + y) + f (x - y))
      = f (x + y) + f (x - y) + f (x - y) := by abel
    _ = f (x - y) + f x + f y + f x + f y := h
    _ = f (x - y) + (2 • f x + 2 • f y) := by rw [two_nsmul, two_nsmul]; abel

/-- If `Y` has no `3`-torsion (`3 • z = 0 → z = 0`), then every solution of the three-variable
quadratic functional equation is a quadratic map. -/
theorem IsThreeVarQuadratic.isQuadraticMap_of_three_smul_eq_zero {f : X → Y}
    (hf : IsThreeVarQuadratic f) (h3 : ∀ z : Y, 3 • z = 0 → z = 0) : IsQuadraticMap f :=
  hf.isQuadraticMap_of_map_zero (hf.map_zero_of_three_smul_eq_zero h3)

/-- Unconditionally, `2 • threeVarQuadraticResidual f x y z = 0` for any quadratic map `f`. -/
theorem IsQuadraticMap.two_smul_threeVarQuadraticResidual_eq_zero {f : X → Y}
    (hf : IsQuadraticMap f) (x y z : X) : 2 • threeVarQuadraticResidual f x y z = 0 := by
  have h1 := hf x (y - z)
  have h2 := hf y (x - z)
  have h3 := hf z (x - y)
  rw [show x + (y - z) = x + y - z by abel, show x - (y - z) = x + z - y by abel,
    hf.map_sub y z] at h1
  rw [show y + (x - z) = x + y - z by abel, show y - (x - z) = y + z - x by abel] at h2
  rw [show z + (x - y) = x + z - y by abel, show z - (x - y) = y + z - x by abel] at h3
  have hsum : 2 • (f (x + y - z) + f (x + z - y) + f (y + z - x)) =
      2 • (f (x - y) + f (x - z) + f (z - y) + f x + f y + f z) := by
    calc 2 • (f (x + y - z) + f (x + z - y) + f (y + z - x))
        = (f (x + y - z) + f (x + z - y)) + (f (x + y - z) + f (y + z - x)) +
            (f (x + z - y) + f (y + z - x)) := by rw [two_nsmul]; abel
      _ = (2 • f x + 2 • f (z - y)) + (2 • f y + 2 • f (x - z)) +
            (2 • f z + 2 • f (x - y)) := by rw [h1, h2, h3]
      _ = 2 • (f (x - y) + f (x - z) + f (z - y) + f x + f y + f z) := by
            simp only [two_nsmul]; abel
  rw [threeVarQuadraticResidual_def]
  rw [show 2 • (f (x + y - z) + f (x + z - y) + f (y + z - x) -
        f (x - y) - f (x - z) - f (z - y) - f x - f y - f z) =
      2 • (f (x + y - z) + f (x + z - y) + f (y + z - x)) -
        2 • (f (x - y) + f (x - z) + f (z - y) + f x + f y + f z) by simp only [two_nsmul]; abel,
    hsum, sub_self]

/-- If `Y` has no `2`-torsion (`2 • z = 0 → z = 0`), then every quadratic map satisfies the
three-variable quadratic functional equation. -/
theorem IsQuadraticMap.isThreeVarQuadratic_of_two_smul_eq_zero {f : X → Y}
    (hf : IsQuadraticMap f) (h2 : ∀ z : Y, 2 • z = 0 → z = 0) : IsThreeVarQuadratic f :=
  (isThreeVarQuadratic_iff_residual_eq_zero f).mpr fun x y z ↦
    h2 _ (hf.two_smul_threeVarQuadraticResidual_eq_zero x y z)

/-- Equivalence of the three-variable and two-variable quadratic functional equations when `Y`
has neither `2`-torsion nor `3`-torsion. -/
theorem isThreeVarQuadratic_iff_isQuadraticMap_of_nsmul_eq_zero (f : X → Y)
    (h2 : ∀ z : Y, 2 • z = 0 → z = 0) (h3 : ∀ z : Y, 3 • z = 0 → z = 0) :
    IsThreeVarQuadratic f ↔ IsQuadraticMap f :=
  ⟨fun hf ↦ hf.isQuadraticMap_of_three_smul_eq_zero h3,
    fun hf ↦ hf.isThreeVarQuadratic_of_two_smul_eq_zero h2⟩

/-- Equivalence of the three-variable and two-variable quadratic functional equations when `Y`
is an additive torsion-free group (`IsAddTorsionFree Y`). -/
theorem isThreeVarQuadratic_iff_isQuadraticMap_of_isAddTorsionFree [IsAddTorsionFree Y]
    (f : X → Y) : IsThreeVarQuadratic f ↔ IsQuadraticMap f :=
  isThreeVarQuadratic_iff_isQuadraticMap_of_nsmul_eq_zero f
    (fun z hz ↦ eq_of_nsmul_eq_nsmul_of_addCommute (n := 2) (by decide) (AddCommute.all z 0)
      (by rwa [nsmul_zero]))
    (fun z hz ↦ eq_of_nsmul_eq_nsmul_of_addCommute (n := 3) (by decide) (AddCommute.all z 0)
      (by rwa [nsmul_zero]))

/-- Equivalence of the three-variable and two-variable quadratic functional equations for maps
into a module over a characteristic-zero division ring `𝕜`. -/
theorem isThreeVarQuadratic_iff_isQuadraticMap_of_module (𝕜 : Type*) [DivisionRing 𝕜]
    [CharZero 𝕜] [Module 𝕜 Y] (f : X → Y) : IsThreeVarQuadratic f ↔ IsQuadraticMap f :=
  isThreeVarQuadratic_iff_isQuadraticMap_of_nsmul_eq_zero f
    (fun _ hz ↦ eq_zero_of_nsmul_eq_zero_of_module 𝕜 (by decide) hz)
    (fun _ hz ↦ eq_zero_of_nsmul_eq_zero_of_module 𝕜 (by decide) hz)

/-- Equivalence of the three-variable and two-variable quadratic functional equations for maps
into a `ℚ`-vector space. -/
theorem isThreeVarQuadratic_iff_isQuadraticMap [Module ℚ Y] (f : X → Y) :
    IsThreeVarQuadratic f ↔ IsQuadraticMap f :=
  isThreeVarQuadratic_iff_isQuadraticMap_of_module ℚ f

/-- Unscaled polarization `P x y = f (x + y) - f (x - y)` of a quadratic map satisfies
`2 • P (x + z) y = 2 • P x y + 2 • P z y` in any `AddCommGroup`. -/
private theorem two_smul_polar_add_left {f : X → Y} (hf : IsQuadraticMap f) (x z y : X) :
    2 • (f ((x + z) + y) - f ((x + z) - y)) =
      2 • (f (x + y) - f (x - y)) + 2 • (f (z + y) - f (z - y)) := by
  let P : X → X → Y := fun u v ↦ f (u + v) - f (u - v)
  have hP0 : ∀ v : X, P 0 v = 0 := fun v ↦ by
    simp only [P, zero_add, zero_sub, hf.map_neg, sub_self]
  have hPjensen : ∀ a b v : X, P (a + b) v + P (a - b) v = 2 • P a v := fun a b v ↦ by
    have hplus := hf (a + v) b
    have hminus := hf (a - v) b
    rw [show a + v + b = (a + b) + v by abel, show a + v - b = (a - b) + v by abel] at hplus
    rw [show a - v + b = (a + b) - v by abel, show a - v - b = (a - b) - v by abel] at hminus
    have hsub := congrArg₂ (· - ·) hplus hminus
    simp only [P, two_nsmul] at hsub ⊢
    abel_nf at hsub ⊢; exact hsub
  have hPdouble : ∀ u v : X, P (2 • u) v = 2 • P u v := fun u v ↦ by
    have hd := hPjensen u u v
    rwa [sub_self, hP0 v, add_zero, ← two_nsmul] at hd
  have hmid := hPjensen (x + z) (x - z) y
  rwa [show (x + z) + (x - z) = 2 • x by rw [two_nsmul]; abel,
    show (x + z) - (x - z) = 2 • z by rw [two_nsmul]; abel,
    hPdouble x y, hPdouble z y, eq_comm] at hmid

/-- Any quadratic map `f : X → Y` into a module over a characteristic-zero division ring `𝕜`
is the diagonal `x ↦ A x x` of a symmetric biadditive map `A : X →+ X →+ Y`. -/
theorem IsQuadraticMap.exists_symmetric_biadditive_of_module (𝕜 : Type*) [DivisionRing 𝕜]
    [CharZero 𝕜] [Module 𝕜 Y] {f : X → Y} (hf : IsQuadraticMap f) :
    ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x := by
  have hPadd_left : ∀ x z y : X,
      (f ((x + z) + y) - f ((x + z) - y)) =
        (f (x + y) - f (x - y)) + (f (z + y) - f (z - y)) := fun x z y ↦ by
    have hdiff : 2 • ((f ((x + z) + y) - f ((x + z) - y)) -
        ((f (x + y) - f (x - y)) + (f (z + y) - f (z - y)))) = 0 := by
      rw [smul_sub, smul_add, two_smul_polar_add_left hf x z y, sub_self]
    exact sub_eq_zero.mp (eq_zero_of_nsmul_eq_zero_of_module 𝕜 (by decide) hdiff)
  have hPsymm : ∀ x y : X, f (x + y) - f (x - y) = f (y + x) - f (y - x) := fun x y ↦ by
    rw [add_comm x y, hf.map_sub x y]
  have hPadd_right : ∀ x y w : X,
      (f (x + (y + w)) - f (x - (y + w))) =
        (f (x + y) - f (x - y)) + (f (x + w) - f (x - w)) := fun x y w ↦ by
    rw [hPsymm x (y + w), hPadd_left y w x, hPsymm y x, hPsymm w x]
  let innerHom : X → X →+ Y := fun x ↦
    { toFun := fun y ↦ (4 : 𝕜)⁻¹ • (f (x + y) - f (x - y))
      map_zero' := by simp only [add_zero, sub_zero, sub_self, smul_zero]
      map_add' := fun y w ↦ by rw [hPadd_right x y w, smul_add] }
  let A : X →+ X →+ Y :=
    { toFun := innerHom
      map_zero' := by
        ext y
        simp only [innerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, zero_add, zero_sub,
          hf.map_neg, sub_self, smul_zero, AddMonoidHom.zero_apply]
      map_add' := fun x z ↦ by
        ext y
        simp only [innerHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddMonoidHom.add_apply,
          hPadd_left x z y, smul_add] }
  refine ⟨A, fun x y ↦ ?_, fun x ↦ ?_⟩
  · change (4 : 𝕜)⁻¹ • (f (x + y) - f (x - y)) = (4 : 𝕜)⁻¹ • (f (y + x) - f (y - x))
    rw [hPsymm]
  · change (4 : 𝕜)⁻¹ • (f (x + x) - f (x - x)) = f x
    have hxx := hf x x; rw [sub_self] at hxx
    have hdiag : f (x + x) - f 0 = 4 • f x := by
      rw [show f (x + x) - f 0 = (f (x + x) + f 0) - 2 • f 0 by rw [two_nsmul]; abel,
        hxx, hf.two_smul_map_zero, sub_zero]
      simp only [two_nsmul]; abel_nf
    rw [sub_self, hdiag, ← Nat.cast_smul_eq_nsmul 𝕜 4 (f x)]
    change (4 : 𝕜)⁻¹ • ((4 : 𝕜) • f x) = f x
    rw [← mul_smul, inv_mul_cancel₀ (by norm_num : (4 : 𝕜) ≠ 0), one_smul]

/-- Any quadratic map `f : X → Y` into a `ℚ`-vector space is the diagonal `x ↦ A x x` of a
symmetric biadditive map `A : X →+ X →+ Y`. -/
theorem IsQuadraticMap.exists_symmetric_biadditive [Module ℚ Y] {f : X → Y}
    (hf : IsQuadraticMap f) :
    ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x :=
  hf.exists_symmetric_biadditive_of_module ℚ

/-- Any map `f : X → Y` represented as the diagonal `A x x = f x` of a biadditive map
`A : X →+ X →+ Y` (not necessarily symmetric) satisfies Cauchy's quadratic functional equation. -/
theorem isQuadraticMap_of_biadditive {f : X → Y} {A : X →+ X →+ Y}
    (hf : ∀ x, A x x = f x) : IsQuadraticMap f := by
  intro x y
  rw [← hf (x + y), ← hf (x - y), ← hf x, ← hf y]
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, two_nsmul]
  abel

/-- Any map `f : X → Y` represented as the diagonal `A x x = f x` of a symmetric biadditive map
`A : X →+ X →+ Y` satisfies Cauchy's quadratic functional equation. -/
theorem isQuadraticMap_of_symmetric_biadditive {f : X → Y} {A : X →+ X →+ Y}
    (hA : ∀ x y, A x y = A y x) (hf : ∀ x, A x x = f x) : IsQuadraticMap f := by
  intro x y
  rw [← hf (x + y), ← hf (x - y), ← hf x, ← hf y]
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply, hA y x, two_nsmul]
  abel

/-- Any map `f : X → Y` represented as the diagonal `A x x = f x` of a symmetric biadditive map
`A : X →+ X →+ Y` satisfies the three-variable quadratic functional equation. -/
theorem isThreeVarQuadratic_of_symmetric_biadditive {f : X → Y} {A : X →+ X →+ Y}
    (hA : ∀ x y, A x y = A y x) (hf : ∀ x, A x x = f x) : IsThreeVarQuadratic f := by
  intro x y z
  rw [← hf (x + y - z), ← hf (x + z - y), ← hf (y + z - x),
    ← hf (x - y), ← hf (x - z), ← hf (z - y), ← hf x, ← hf y, ← hf z]
  simp only [map_add, map_sub, AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
    hA y x, hA z x, hA z y]
  abel

/-- Any solution `f : X → Y` of the three-variable quadratic functional equation taking values
in a module over a characteristic-zero division ring `𝕜` is the diagonal `A x x = f x` of a
symmetric biadditive map `A : X →+ X →+ Y`. -/
theorem IsThreeVarQuadratic.exists_symmetric_biadditive_of_module (𝕜 : Type*) [DivisionRing 𝕜]
    [CharZero 𝕜] [Module 𝕜 Y] {f : X → Y} (hf : IsThreeVarQuadratic f) :
    ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x :=
  ((isThreeVarQuadratic_iff_isQuadraticMap_of_module 𝕜 f).mp
    hf).exists_symmetric_biadditive_of_module 𝕜

/-- Any solution `f : X → Y` of the three-variable quadratic functional equation taking values
in a `ℚ`-vector space is the diagonal `A x x = f x` of a symmetric biadditive map
`A : X →+ X →+ Y`. -/
theorem IsThreeVarQuadratic.exists_symmetric_biadditive [Module ℚ Y] {f : X → Y}
    (hf : IsThreeVarQuadratic f) :
    ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x :=
  hf.exists_symmetric_biadditive_of_module ℚ

/-- Characterization of `IsQuadraticMap` by symmetric biadditive representation over a
characteristic-zero division ring `𝕜`. -/
theorem isQuadraticMap_iff_exists_symmetric_biadditive_of_module (𝕜 : Type*) [DivisionRing 𝕜]
    [CharZero 𝕜] [Module 𝕜 Y] (f : X → Y) :
    IsQuadraticMap f ↔ ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x :=
  ⟨fun hf ↦ hf.exists_symmetric_biadditive_of_module 𝕜,
    fun ⟨_, hA, hf⟩ ↦ isQuadraticMap_of_symmetric_biadditive hA hf⟩

/-- Characterization of `IsQuadraticMap` by symmetric biadditive representation over `ℚ`. -/
theorem isQuadraticMap_iff_exists_symmetric_biadditive [Module ℚ Y] (f : X → Y) :
    IsQuadraticMap f ↔ ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x :=
  isQuadraticMap_iff_exists_symmetric_biadditive_of_module ℚ f

/-- Characterization of `IsThreeVarQuadratic` by symmetric biadditive representation over a
characteristic-zero division ring `𝕜`. -/
theorem isThreeVarQuadratic_iff_exists_symmetric_biadditive_of_module (𝕜 : Type*)
    [DivisionRing 𝕜] [CharZero 𝕜] [Module 𝕜 Y] (f : X → Y) :
    IsThreeVarQuadratic f ↔ ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x :=
  ⟨fun hf ↦ hf.exists_symmetric_biadditive_of_module 𝕜,
    fun ⟨_, hA, hf⟩ ↦ isThreeVarQuadratic_of_symmetric_biadditive hA hf⟩

/-- Characterization of `IsThreeVarQuadratic` by symmetric biadditive representation over `ℚ`. -/
theorem isThreeVarQuadratic_iff_exists_symmetric_biadditive [Module ℚ Y] (f : X → Y) :
    IsThreeVarQuadratic f ↔ ∃ A : X →+ X →+ Y, (∀ x y, A x y = A y x) ∧ ∀ x, A x x = f x :=
  isThreeVarQuadratic_iff_exists_symmetric_biadditive_of_module ℚ f

end EquivalenceAndBiadditive

section Witnesses

/-- The real squaring map `x ↦ x ^ 2` satisfies Cauchy's quadratic functional equation. -/
theorem isQuadraticMap_sq_real : IsQuadraticMap (fun x : ℝ ↦ x ^ 2) := by
  intro x y; simp only [two_nsmul]; ring

/-- The real squaring map `x ↦ x ^ 2` satisfies the three-variable quadratic equation. -/
theorem isThreeVarQuadratic_sq_real : IsThreeVarQuadratic (fun x : ℝ ↦ x ^ 2) :=
  (isThreeVarQuadratic_iff_isQuadraticMap _).mpr isQuadraticMap_sq_real

/-- On any real inner product space `E`, the squared norm `x ↦ ‖x‖ ^ 2` satisfies Cauchy's
quadratic functional equation (the parallelogram law). -/
theorem isQuadraticMap_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsQuadraticMap (fun x : E ↦ ‖x‖ ^ 2) := by
  intro x y
  have hp := parallelogram_law_with_norm ℝ x y
  simp only [two_nsmul]
  linarith

/-- The squared complex modulus `z ↦ ‖z‖ ^ 2` satisfies Cauchy's quadratic functional equation. -/
theorem isQuadraticMap_normSq_complex : IsQuadraticMap (fun z : ℂ ↦ ‖z‖ ^ 2) := by
  intro z w
  have hsq : ∀ u : ℂ, ‖u‖ ^ 2 = u.re * u.re + u.im * u.im := fun u ↦ by
    rw [sq, Complex.norm_mul_self_eq_normSq, Complex.normSq_apply]
  simp only [hsq, two_nsmul, Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  ring

/-- On `ℂ`, the complex-valued squared modulus `z ↦ (‖z‖ ^ 2 : ℂ)` satisfies Cauchy's
quadratic functional equation. -/
theorem isQuadraticMap_complex_normSq_ofReal :
    IsQuadraticMap (fun z : ℂ ↦ ((‖z‖ ^ 2 : ℝ) : ℂ)) :=
  isQuadraticMap_normSq_complex.addMonoidHom_comp Complex.ofRealHom.toAddMonoidHom

/-- The squared complex modulus `z ↦ ‖z‖ ^ 2` satisfies the three-variable quadratic equation. -/
theorem isThreeVarQuadratic_normSq_complex : IsThreeVarQuadratic (fun z : ℂ ↦ ‖z‖ ^ 2) :=
  (isThreeVarQuadratic_iff_isQuadraticMap _).mpr isQuadraticMap_normSq_complex

/-- The identity map `id : ℝ → ℝ` does not satisfy Cauchy's quadratic functional equation. -/
theorem not_isQuadraticMap_id_real : ¬ IsQuadraticMap (id : ℝ → ℝ) := by
  intro h
  have h11 := h 1 1
  simp only [id_eq, sub_self, two_nsmul] at h11
  norm_num at h11

/-- The identity map `id : ℝ → ℝ` does not satisfy the three-variable quadratic equation. -/
theorem not_isThreeVarQuadratic_id_real : ¬ IsThreeVarQuadratic (id : ℝ → ℝ) :=
  fun h ↦ not_isQuadraticMap_id_real ((isThreeVarQuadratic_iff_isQuadraticMap _).mp h)

end Witnesses

end FunctionalEquation

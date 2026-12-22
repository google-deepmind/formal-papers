/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.JordanBanach.Exponential

/-!
# Complex JB*-Algebras, Jordan Unitaries, and Symmetrized $C^*$-Models

This module develops the theory of complex JB*-algebras (`JordanBanach.NonUnitalJBStarAlgebra` and
`JordanBanach.JBStarAlgebra`), Jordan unitaries (`CommJordan.IsJordanUnitary`), and the canonical
JB*-algebra structure on the symmetrized algebra `NormSymAlg ℂ C` of any complex $C^*$-algebra `C`:

1. **JB*-algebra classes and automatic continuity**: `JordanBanach.NonUnitalJBStarAlgebra` and
   `JordanBanach.JBStarAlgebra` extend `NonUnitalJordanBanachAlgebra ℂ` and `JordanBanachAlgebra ℂ`
   with a conjugate-linear involution satisfying `‖{a, star a, a}‖ = ‖a‖ ^ 3`. The cube identity
   yields `‖star a‖ ≤ 3 * ‖a‖`, `3`-Lipschitz continuity of `star`, `‖(1 : A)‖ ≤ 1` (`‖(1 : A)‖ = 1`
   when nontrivial), and `‖JordanBanach.exp ℂ a‖ ≤ Real.exp ‖a‖`.
2. **Involution compatibility and Jordan unitaries**: `star` commutes with `rightMulPow`,
   `unitalMulPow`, `CommJordan.quadOp`, `CommJordan.jordanTriple`, and `JordanBanach.exp`. Over any
   unital commutative Jordan `R`-algebra with `Invertible (2 : R)`, `IsJordanInverse R x y` is
   equivalent to `x * y = 1 ∧ (x * x) * y = x`. An element `u` is a Jordan unitary
   (`CommJordan.IsJordanUnitary u`) when `u * star u = 1` and `(u * u) * star u = u`; unitaries are
   closed under `1`, `star`, `CommJordan.quadOp`, and exponentials of skew-adjoint elements
   (including `JordanBanach.exp ℂ (Complex.I • a)` for self-adjoint `a`).
3. **Unitary norm bounds and quadratic-operator isometries**: in a complex JB*-algebra, every
   Jordan unitary satisfies `‖u‖ ≤ 1` (`‖u‖ = 1` when nontrivial) and `JordanBanach.quadOpCLM ℂ u`
   is a linear isometry (`‖CommJordan.quadOp ℂ u y‖ = ‖y‖` and `‖quadOpCLM ℂ u‖ ≤ 1`).
4. **Symmetrized Banach and $C^*$-models**: `NormSymAlg.ofNormSym_exp` identifies the Jordan
   exponential on `NormSymAlg 𝕜 B` with `NormedSpace.exp` on `B`, every complex $C^*$-algebra `C`
   induces a canonical `JordanBanach.JBStarAlgebra (NormSymAlg ℂ C)` structure (via the
   standard-Lean-axiom $C^*$-triple identity `‖x * star x * x‖ = ‖x‖ ^ 3`), and
   `pauli_jbStar_nonassoc_witness` exhibits a concrete nonassociative unital JB*-algebra.

## Main declarations

* `JordanBanach.NonUnitalJBStarAlgebra`, `JordanBanach.JBStarAlgebra`,
  `JordanBanach.NonUnitalJBStarAlgebra.norm_star_le_three_norm`,
  `JordanBanach.NonUnitalJBStarAlgebra.lipschitzWith_star`,
  `JordanBanach.NonUnitalJBStarAlgebra.continuous_star`,
  `JordanBanach.JBStarAlgebra.norm_one_le`, `JordanBanach.JBStarAlgebra.norm_one`,
  `JordanBanach.JBStarAlgebra.norm_exp_le`
* `CommJordan.star_rightMulPow`, `CommJordan.star_unitalMulPow`, `CommJordan.star_quadOp`,
  `CommJordan.star_jordanTriple`, `JordanBanach.star_expTerm`, `JordanBanach.star_exp`
* `CommJordan.isJordanInverse_iff_mul_eq_one_and_sq_mul`, `CommJordan.IsJordanUnitary`,
  `CommJordan.isJordanUnitary_iff`, `CommJordan.isJordanUnitary_iff_isJordanInverse_star`,
  `CommJordan.IsJordanUnitary.quadOp`, `JordanBanach.isJordanUnitary_exp_of_star_eq_neg`,
  `JordanBanach.isJordanUnitary_exp_I_smul`, `JordanBanach.isJordanUnitary_exp_real_I_smul`
* `JordanBanach.JBStarAlgebra.norm_le_one_of_isJordanUnitary`,
  `JordanBanach.JBStarAlgebra.norm_eq_one_of_isJordanUnitary`,
  `JordanBanach.JBStarAlgebra.norm_quadOpCLM_le_one_of_isJordanUnitary`,
  `JordanBanach.JBStarAlgebra.norm_quadOp_eq_of_isJordanUnitary`
* `NormSymAlg.ofNormSym_unitalMulPow`, `NormSymAlg.ofNormSym_exp`, `NormSymAlg.exp_toNormSym`,
  `NormSymAlg.instStarRing`, `NormSymAlg.instJBStarAlgebra`, `Complex.instJBStarAlgebra`,
  `CStarAlgebra.pauli_jbStar_nonassoc_witness`

## References

* Sarah Chehade, Andrea Delgado, Shuzhou Wang, Zhenhua Wang, *Error estimates and higher order
  Trotter product formulas in Jordan-Banach algebras*, arXiv:2412.20604 (2024) (source licensed
  under CC BY 4.0).
-/

public section

noncomputable section

open PaperLib.CommJordan PaperLib.JordanBanach
open PaperLib (NormSymAlg)
open scoped Nat

/-! ### 1. Involution Compatibility on Commutative Nonassociative Rings -/

namespace CommJordan

/-- Involution commutes with right-nested positive powers in any commutative nonassociative
star ring. -/
theorem star_rightMulPow {J : Type*} [NonUnitalNonAssocCommRing J] [StarMul J]
    (x : J) (n : ℕ) : star (rightMulPow x n) = rightMulPow (star x) n := by
  induction n with
  | zero => simp
  | succ k ih => rw [rightMulPow_succ, rightMulPow_succ, star_mul', ih]

/-- Involution commutes with unital right-nested powers in any unital commutative nonassociative
star ring. -/
theorem star_unitalMulPow {J : Type*} [NonAssocCommRing J] [StarMul J]
    (x : J) (n : ℕ) : star (unitalMulPow x n) = unitalMulPow (star x) n := by
  cases n with
  | zero => simp
  | succ k => simpa only [unitalMulPow_succ] using star_rightMulPow x k

/-- Involution commutes with `CommJordan.quadOp R`, without requiring `[StarModule R J]`. -/
theorem star_quadOp (R : Type*) {J : Type*} [CommRing R] [NonUnitalNonAssocCommRing J]
    [Module R J] [SMulCommClass R J J] [StarRing J] (a b : J) :
    star (quadOp R a b) = quadOp R (star a) (star b) := by
  rw [quadOp_apply, quadOp_apply, two_smul, two_smul, star_sub, star_add, star_mul', star_mul',
    star_mul', star_mul']

/-- Involution commutes with the normalized Jordan triple product `CommJordan.jordanTriple`. -/
theorem star_jordanTriple {J : Type*} [NonUnitalNonAssocCommRing J] [StarRing J]
    (x y z : J) :
    star (jordanTriple x y z) = jordanTriple (star x) (star y) (star z) := by
  simp only [jordanTriple_apply, star_sub, star_add, star_mul']

end CommJordan

/-! ### 2. Complex JB*-Algebra Typeclasses, Automatic Continuity, and Unit Norm -/

namespace JordanBanach

/-- A non-unital complex JB*-algebra: a complete complex non-unital Jordan–Banach algebra equipped
with a conjugate-linear ring involution satisfying `‖{a, star a, a}‖ = ‖a‖ ^ 3`. -/
class NonUnitalJBStarAlgebra (A : Type*) extends
    NonUnitalJordanBanachAlgebra ℂ A, StarRing A, StarModule ℂ A where
  /-- The JB*-triple norm identity `‖{a, a^*, a}‖ = ‖a‖ ^ 3`. -/
  norm_jordanTriple_star_self : ∀ a : A, ‖PaperLib.CommJordan.jordanTriple a (star a) a‖ = ‖a‖ ^ 3

/-- A unital complex JB*-algebra: a complete complex unital Jordan–Banach algebra equipped with a
conjugate-linear ring involution satisfying `‖{a, star a, a}‖ = ‖a‖ ^ 3`. -/
class JBStarAlgebra (A : Type*) extends
    JordanBanachAlgebra ℂ A, StarRing A, StarModule ℂ A where
  /-- The JB*-triple norm identity `‖{a, a^*, a}‖ = ‖a‖ ^ 3`. -/
  norm_jordanTriple_star_self : ∀ a : A, ‖PaperLib.CommJordan.jordanTriple a (star a) a‖ = ‖a‖ ^ 3

/-- Every unital complex JB*-algebra is a non-unital complex JB*-algebra. -/
instance (priority := 100) JBStarAlgebra.toNonUnitalJBStarAlgebra (A : Type*) [JBStarAlgebra A] :
    NonUnitalJBStarAlgebra A where
  lmul_comm_rmul_rmul := IsCommJordan.lmul_comm_rmul_rmul
  norm_mul_le := JordanBanachAlgebra.norm_mul_le
  star_mul := star_mul
  star_add := star_add
  norm_jordanTriple_star_self := JBStarAlgebra.norm_jordanTriple_star_self

namespace NonUnitalJBStarAlgebra

variable {A : Type*} [NonUnitalJBStarAlgebra A]

/-- Quadratic-operator form `‖CommJordan.quadOp ℂ a (star a)‖ = ‖a‖ ^ 3` of the JB*-norm
identity. -/
theorem norm_quadOp_star_self (a : A) : ‖CommJordan.quadOp ℂ a (star a)‖ = ‖a‖ ^ 3 := by
  rw [PaperLib.CommJordan.quadOp_eq_jordanTriple]
  exact norm_jordanTriple_star_self a

/-- Automatic involution bound `‖star a‖ ≤ 3 * ‖a‖` deduced from `‖{a^*, a, a^*}‖ = ‖a^*‖ ^ 3`. -/
theorem norm_star_le_three_norm (a : A) : ‖star a‖ ≤ 3 * ‖a‖ := by
  have htriple :
      ‖PaperLib.CommJordan.jordanTriple (star a) a (star a)‖ ≤ 3 * ‖star a‖ ^ 2 * ‖a‖ := by
    simpa only [sq, mul_assoc] using norm_jordanTriple_le ℂ (star a) a (star a)
  have hcube : ‖star a‖ ^ 3 ≤ 3 * ‖star a‖ ^ 2 * ‖a‖ := by
    have heq := norm_jordanTriple_star_self (star a)
    rw [star_star] at heq
    linarith
  rcases eq_or_lt_of_le (norm_nonneg (star a)) with h0 | hpos
  · rw [← h0]
    positivity
  · refine le_of_mul_le_mul_left ?_ (pow_pos hpos 2)
    calc
      ‖star a‖ ^ 2 * ‖star a‖ = ‖star a‖ ^ 3 := by ring
      _ ≤ 3 * ‖star a‖ ^ 2 * ‖a‖ := hcube
      _ = ‖star a‖ ^ 2 * (3 * ‖a‖) := by ring

/-- In any non-unital complex JB*-algebra, `star` is `3`-Lipschitz. -/
theorem lipschitzWith_star : LipschitzWith 3 (star : A → A) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_ofNat, dist_eq_norm, ← starAddEquiv_apply, ← map_sub] using
      norm_star_le_three_norm (x - y)

/-- Continuity of `star` on any non-unital complex JB*-algebra. -/
theorem continuous_star : Continuous (star : A → A) :=
  lipschitzWith_star.continuous

/-- Automatic `ContinuousStar` instance on any non-unital complex JB*-algebra. -/
instance (priority := 100) toContinuousStar : ContinuousStar A :=
  ⟨continuous_star⟩

end NonUnitalJBStarAlgebra

private lemma le_one_of_cube_eq {x : ℝ} (hcube : x ^ 3 = x) : x ≤ 1 := by
  by_contra! hgt
  have hsq : 1 < x ^ 2 := one_lt_pow₀ hgt (Nat.succ_ne_zero 1)
  nlinarith

private lemma eq_one_of_pos_of_cube_eq {x : ℝ} (hpos : 0 < x) (hcube : x ^ 3 = x) : x = 1 := by
  have hsq : x ^ 2 = 1 := mul_left_cancel₀ hpos.ne' (by
    calc
      x * x ^ 2 = x ^ 3 := by ring
      _ = x * 1 := by rw [hcube, mul_one])
  nlinarith

namespace JBStarAlgebra

variable {A : Type*} [JBStarAlgebra A]

private lemma norm_one_cube_eq : ‖(1 : A)‖ ^ 3 = ‖(1 : A)‖ := by
  have h := NonUnitalJBStarAlgebra.norm_jordanTriple_star_self (1 : A)
  simpa only [star_one, PaperLib.CommJordan.jordanTriple_one_one] using h.symm

/-- In any unital complex JB*-algebra, `‖(1 : A)‖ ≤ 1`. -/
theorem norm_one_le : ‖(1 : A)‖ ≤ 1 :=
  le_one_of_cube_eq norm_one_cube_eq

/-- In any nontrivial unital complex JB*-algebra, `‖(1 : A)‖ = 1`. -/
theorem norm_one [Nontrivial A] : ‖(1 : A)‖ = 1 :=
  eq_one_of_pos_of_cube_eq (norm_pos_iff.mpr one_ne_zero) norm_one_cube_eq

/-- In any unital complex JB*-algebra, `‖unitalMulPow a n‖ ≤ ‖a‖ ^ n` holds for all `n : ℕ`. -/
theorem norm_unitalMulPow_le (a : A) (n : ℕ) : ‖unitalMulPow a n‖ ≤ ‖a‖ ^ n :=
  PaperLib.JordanBanach.norm_unitalMulPow_le norm_one_le a n

/-- In any unital complex JB*-algebra, `‖JordanBanach.exp ℂ a‖ ≤ Real.exp ‖a‖`. -/
theorem norm_exp_le (a : A) : ‖JordanBanach.exp ℂ a‖ ≤ Real.exp ‖a‖ :=
  JordanBanach.norm_exp_le_of_norm_one_le ℂ norm_one_le a

end JBStarAlgebra

/-- Involution commutes with each Jordan exponential series term `expTerm 𝕜 a n`. -/
theorem star_expTerm (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    [StarRing A] [StarModule 𝕜 A] (a : A) (n : ℕ) :
    star (expTerm 𝕜 a n) = expTerm 𝕜 (star a) n := by
  rw [expTerm_def, expTerm_def, star_smul, star_inv₀, star_natCast, CommJordan.star_unitalMulPow]

/-- Involution commutes with `JordanBanach.exp 𝕜` when `star` is continuous. -/
theorem star_exp (𝕜 : Type*) {A : Type*} [RCLike 𝕜] [JordanBanachAlgebra 𝕜 A]
    [StarRing A] [StarModule 𝕜 A] [ContinuousStar A] (a : A) :
    star (exp 𝕜 a) = exp 𝕜 (star a) := by
  have hsum : HasSum (fun n : ℕ ↦ star (expTerm 𝕜 a n)) (star (exp 𝕜 a)) :=
    (hasSum_exp 𝕜 a).map (starAddEquiv : A ≃+ A) continuous_star
  simp_rw [star_expTerm 𝕜 a] at hsum
  exact hsum.unique (hasSum_exp 𝕜 (star a))

end JordanBanach

/-! ### 3. Algebraic Jordan Inverses, Jordan Unitaries, and Unitary Operator Bounds -/

namespace CommJordan

section JordanInverseChar

variable (R : Type*) {J : Type*} [CommRing R] [Invertible (2 : R)] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J]

/-- Over a commutative ring `R` with `Invertible (2 : R)`, `y` is a Jordan inverse of `x` in a
unital commutative Jordan `R`-algebra if and only if `x * y = 1` and `(x * x) * y = x`. -/
theorem isJordanInverse_iff_mul_eq_one_and_sq_mul (x y : J) :
    IsJordanInverse R x y ↔ x * y = 1 ∧ (x * x) * y = x := by
  constructor
  · intro h
    have hmul : x * y = 1 := h.mul_eq_one
    have hquad := congrArg (fun f : Module.End R J ↦ f 1)
      (quadOp_mul_mulLeft_add_mulLeft_mul_quadOp R x y)
    have hq1 : quadOp R x y = x := ((isJordanInverse_iff R x y).mp h).1
    simp only [LinearMap.add_apply, _root_.mul_apply_eq_comp, LinearMap.mulLeft_apply, mul_one,
      quadOp_apply_one, hmul, polarizedQuadOp_one_right, LinearMap.smul_apply] at hquad
    rw [hq1, two_smul, mul_comm y (x * x)] at hquad
    exact ⟨hmul, add_left_cancel hquad⟩
  · rintro ⟨hxy, hxxy⟩
    have hyx : y * x = 1 := mul_comm y x ▸ hxy
    have hq1 : quadOp R x y = x := by
      rw [quadOp_apply, hxy, mul_one, two_smul, hxxy, add_sub_cancel_right]
    have h1 := mul_mul_mul_apply R x x y y
    have h2 : (x * x) * (y * y) = 1 := by
      simp only [hxxy, hxy, mul_one, add_sub_cancel_right] at h1
      exact h1.symm
    have h3 := mul_mul_mul_apply R x y x y
    simp only [hxy, hyx, h2, one_mul, mul_one] at h3
    have h4 : x * (x * (y * y)) = 1 :=
      eq_of_sub_eq_zero (by linear_combination (norm := abel) h3)
    have hq2 : quadOp R x (y * y) = 1 := by
      rw [quadOp_apply, h4, h2, two_smul, add_sub_cancel_right]
    exact (isJordanInverse_iff R x y).mpr ⟨hq1, hq2⟩

end JordanInverseChar

/-- An element `u` of a unital commutative nonassociative star ring is a *Jordan unitary* if
`u * star u = 1` and `(u * u) * star u = u`. -/
def IsJordanUnitary {J : Type*} [NonAssocCommRing J] [Star J] (u : J) : Prop :=
  u * star u = 1 ∧ (u * u) * star u = u

/-- Unapplied definitional equality for `CommJordan.IsJordanUnitary`. -/
theorem isJordanUnitary_def {J : Type*} [NonAssocCommRing J] [Star J] (u : J) :
    IsJordanUnitary u = (u * star u = 1 ∧ (u * u) * star u = u) :=
  propext Iff.rfl

@[simp, grind =]
theorem isJordanUnitary_iff {J : Type*} [NonAssocCommRing J] [Star J] (u : J) :
    IsJordanUnitary u ↔ u * star u = 1 ∧ (u * u) * star u = u :=
  Iff.rfl

/-- The multiplicative identity `1` is a Jordan unitary. -/
theorem isJordanUnitary_one {J : Type*} [NonAssocCommRing J] [StarMul J] :
    IsJordanUnitary (1 : J) := by
  simp [isJordanUnitary_iff]

/-- Jordan unitarity is preserved by `star`. -/
theorem IsJordanUnitary.star {J : Type*} [NonAssocCommRing J] [StarMul J] {u : J}
    (hu : IsJordanUnitary u) : IsJordanUnitary (Star.star u) := by
  rcases hu with ⟨h1, h2⟩
  refine ⟨by rw [star_star, mul_comm, h1], ?_⟩
  simpa only [star_mul', star_star] using congrArg Star.star h2

theorem isJordanUnitary_star_iff {J : Type*} [NonAssocCommRing J] [StarMul J] (u : J) :
    IsJordanUnitary (star u) ↔ IsJordanUnitary u :=
  ⟨fun h ↦ by simpa only [star_star] using h.star, fun h ↦ h.star⟩

section JordanUnitaryAlg

variable (R : Type*) {J : Type*} [CommRing R] [Invertible (2 : R)] [NonAssocCommRing J]
  [Module R J] [SMulCommClass R J J] [IsCommJordan J]

/-- Over a commutative ring `R` with `Invertible (2 : R)`, `u` is a Jordan unitary if and only if
`star u` is its Jordan inverse. -/
theorem isJordanUnitary_iff_isJordanInverse_star [Star J] (u : J) :
    IsJordanUnitary u ↔ IsJordanInverse R u (star u) :=
  (isJordanUnitary_iff u).trans (isJordanInverse_iff_mul_eq_one_and_sq_mul R u (star u)).symm

/-- For any Jordan unitary `u`, `star u` is its Jordan inverse. -/
theorem IsJordanUnitary.isJordanInverse [Star J] {u : J} (hu : IsJordanUnitary u) :
    IsJordanInverse R u (Star.star u) :=
  (isJordanUnitary_iff_isJordanInverse_star R u).mp hu

/-- Every Jordan unitary is Jordan-invertible. -/
theorem IsJordanUnitary.isJordanInvertible [Star J] {u : J} (hu : IsJordanUnitary u) :
    IsJordanInvertible R u :=
  (isJordanInvertible_iff R u).mpr ⟨Star.star u, hu.isJordanInverse R⟩

/-- Jordan unitaries are closed under McCrimmon's quadratic operator `CommJordan.quadOp R u v`. -/
theorem IsJordanUnitary.quadOp [StarRing J] {u v : J} (hu : IsJordanUnitary u)
    (hv : IsJordanUnitary v) : IsJordanUnitary (CommJordan.quadOp R u v) := by
  rw [isJordanUnitary_iff_isJordanInverse_star R (CommJordan.quadOp R u v), star_quadOp]
  exact (hu.isJordanInverse R).quadOp (hv.isJordanInverse R)

end JordanUnitaryAlg

end CommJordan

namespace JordanBanach

/-- The Jordan exponential `exp 𝕜 x` of any skew-adjoint element (`star x = -x`) is a Jordan
unitary. -/
theorem isJordanUnitary_exp_of_star_eq_neg (𝕜 : Type*) {A : Type*} [RCLike 𝕜]
    [JordanBanachAlgebra 𝕜 A] [StarRing A] [StarModule 𝕜 A] [ContinuousStar A]
    {x : A} (hx : star x = -x) : CommJordan.IsJordanUnitary (exp 𝕜 x) := by
  let _inst2 : Invertible (2 : 𝕜) := invertibleOfNonzero (by norm_num)
  rw [CommJordan.isJordanUnitary_iff_isJordanInverse_star 𝕜 (exp 𝕜 x), star_exp, hx]
  exact isJordanInverse_exp_neg 𝕜 x

/-- For any self-adjoint element `a` in a complex Jordan–Banach $*$-algebra with continuous
involution, `exp ℂ (Complex.I • a)` is a Jordan unitary. -/
theorem isJordanUnitary_exp_I_smul {A : Type*} [JordanBanachAlgebra ℂ A] [StarRing A]
    [StarModule ℂ A] [ContinuousStar A] {a : A} (ha : IsSelfAdjoint a) :
    CommJordan.IsJordanUnitary (exp ℂ (Complex.I • a)) := by
  refine isJordanUnitary_exp_of_star_eq_neg ℂ ?_
  rw [star_smul, Complex.star_def, Complex.conj_I, ha.star_eq, neg_smul]

/-- For any self-adjoint element `a` and real scalar `r : ℝ`, `exp ℂ (((r : ℂ) * Complex.I) • a)`
is a Jordan unitary. -/
theorem isJordanUnitary_exp_real_I_smul {A : Type*} [JordanBanachAlgebra ℂ A] [StarRing A]
    [StarModule ℂ A] [ContinuousStar A] {a : A} (ha : IsSelfAdjoint a) (r : ℝ) :
    CommJordan.IsJordanUnitary (exp ℂ (((r : ℂ) * Complex.I) • a)) := by
  refine isJordanUnitary_exp_of_star_eq_neg ℂ ?_
  simp only [star_smul, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    ha.star_eq, mul_neg, neg_smul]

namespace JBStarAlgebra

variable {A : Type*} [JBStarAlgebra A]

/-- Every Jordan unitary `u` in a unital complex JB*-algebra satisfies `‖u‖ ≤ 1`. -/
theorem norm_le_one_of_isJordanUnitary {u : A} (hu : CommJordan.IsJordanUnitary u) : ‖u‖ ≤ 1 := by
  let _inst2 : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have hinv := ((CommJordan.isJordanInverse_iff ℂ u (star u)).mp (hu.isJordanInverse ℂ)).1
  have hcube : ‖u‖ ^ 3 = ‖u‖ := by
    rw [← NonUnitalJBStarAlgebra.norm_quadOp_star_self u, hinv]
  exact le_one_of_cube_eq hcube

/-- Every Jordan unitary `u` in a nontrivial unital complex JB*-algebra has unit norm
`‖u‖ = 1`. -/
theorem norm_eq_one_of_isJordanUnitary [Nontrivial A] {u : A}
    (hu : CommJordan.IsJordanUnitary u) : ‖u‖ = 1 := by
  let _inst2 : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  have hinv := ((CommJordan.isJordanInverse_iff ℂ u (star u)).mp (hu.isJordanInverse ℂ)).1
  have hcube : ‖u‖ ^ 3 = ‖u‖ := by
    rw [← NonUnitalJBStarAlgebra.norm_quadOp_star_self u, hinv]
  have hu0 : u ≠ 0 := fun h ↦
    one_ne_zero (by simpa only [h, zero_mul] using hu.1.symm)
  exact eq_one_of_pos_of_cube_eq (norm_pos_iff.mpr hu0) hcube

/-- For every Jordan unitary `u` in a unital complex JB*-algebra, the quadratic operator
`quadOpCLM ℂ u` has operator norm at most `1`. -/
theorem norm_quadOpCLM_le_one_of_isJordanUnitary {u : A}
    (hu : CommJordan.IsJordanUnitary u) : ‖quadOpCLM ℂ u‖ ≤ 1 := by
  let _inst2 : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  set C : ℝ := ‖quadOpCLM ℂ u‖
  have hpow3 : ∀ y : A, ‖quadOpCLM ℂ u y‖ ^ 3 ≤ C * ‖y‖ ^ 3 := fun y ↦ by
    have hquad : CommJordan.quadOp ℂ (CommJordan.quadOp ℂ u y)
          (star (CommJordan.quadOp ℂ u y)) =
        CommJordan.quadOp ℂ u (CommJordan.quadOp ℂ y (star y)) := by
      rw [CommJordan.star_quadOp, CommJordan.quadOp_quadOp_apply,
        ← _root_.mul_apply_eq_comp (CommJordan.quadOp ℂ u) (CommJordan.quadOp ℂ (star u)),
        (hu.isJordanInverse ℂ).quadOp_mul_quadOp, one_apply_eq_self]
    calc
      ‖quadOpCLM ℂ u y‖ ^ 3 = ‖CommJordan.quadOp ℂ u y‖ ^ 3 := rfl
      _ = ‖CommJordan.quadOp ℂ (CommJordan.quadOp ℂ u y)
            (star (CommJordan.quadOp ℂ u y))‖ :=
        (NonUnitalJBStarAlgebra.norm_quadOp_star_self _).symm
      _ = ‖CommJordan.quadOp ℂ u (CommJordan.quadOp ℂ y (star y))‖ := by rw [hquad]
      _ = ‖quadOpCLM ℂ u (CommJordan.quadOp ℂ y (star y))‖ := rfl
      _ ≤ C * ‖CommJordan.quadOp ℂ y (star y)‖ := ContinuousLinearMap.le_opNorm _ _
      _ = C * ‖y‖ ^ 3 := by rw [NonUnitalJBStarAlgebra.norm_quadOp_star_self y]
  by_contra! hgt
  let M : ℝ := (1 + C) / 2
  have hM_def : M = (1 + C) / 2 := rfl
  have hM_nonneg : 0 ≤ M := by positivity
  have hMC : M < C := by linarith [hM_def]
  have hCM3 : C ≤ M ^ 3 := by
    have h1 : 0 < C - 1 := sub_pos.mpr hgt
    have h2 : 0 < C ^ 2 + 4 * C - 1 := by nlinarith
    have hdiff : M ^ 3 - C = (C - 1) * (C ^ 2 + 4 * C - 1) / 8 := by
      rw [hM_def]
      ring
    linarith [div_pos (mul_pos h1 h2) (by positivity : (0 : ℝ) < 8)]
  have hbound : C ≤ M := by
    refine ContinuousLinearMap.opNorm_le_bound _ hM_nonneg fun y ↦ ?_
    have hy3 : ‖quadOpCLM ℂ u y‖ ^ 3 ≤ (M * ‖y‖) ^ 3 := by
      calc
        ‖quadOpCLM ℂ u y‖ ^ 3 ≤ C * ‖y‖ ^ 3 := hpow3 y
        _ ≤ M ^ 3 * ‖y‖ ^ 3 := mul_le_mul_of_nonneg_right hCM3 (by positivity)
        _ = (M * ‖y‖) ^ 3 := by ring
    exact le_of_pow_le_pow_left₀ (Nat.succ_ne_zero 2) (by positivity) hy3
  exact not_le_of_gt hMC hbound

/-- For every Jordan unitary `u` in a unital complex JB*-algebra, `CommJordan.quadOp ℂ u` is
non-expansive. -/
theorem norm_quadOp_le_of_isJordanUnitary {u : A} (hu : CommJordan.IsJordanUnitary u) (y : A) :
    ‖CommJordan.quadOp ℂ u y‖ ≤ ‖y‖ := by
  calc
    ‖CommJordan.quadOp ℂ u y‖ = ‖quadOpCLM ℂ u y‖ := rfl
    _ ≤ ‖quadOpCLM ℂ u‖ * ‖y‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖y‖ := mul_le_mul_of_nonneg_right
        (norm_quadOpCLM_le_one_of_isJordanUnitary hu) (norm_nonneg y)
    _ = ‖y‖ := one_mul _

/-- For every Jordan unitary `u` in a unital complex JB*-algebra, `CommJordan.quadOp ℂ u` is a
linear isometry. -/
theorem norm_quadOp_eq_of_isJordanUnitary {u : A} (hu : CommJordan.IsJordanUnitary u) (y : A) :
    ‖CommJordan.quadOp ℂ u y‖ = ‖y‖ := by
  let _inst2 : Invertible (2 : ℂ) := invertibleOfNonzero (by norm_num)
  refine le_antisymm (norm_quadOp_le_of_isJordanUnitary hu y) ?_
  have hleft : CommJordan.quadOp ℂ (star u) (CommJordan.quadOp ℂ u y) = y := by
    rw [← _root_.mul_apply_eq_comp, (hu.isJordanInverse ℂ).quadOp_mul_quadOp_symm,
      one_apply_eq_self]
  calc
    ‖y‖ = ‖CommJordan.quadOp ℂ (star u) (CommJordan.quadOp ℂ u y)‖ := by rw [hleft]
    _ ≤ ‖CommJordan.quadOp ℂ u y‖ :=
      norm_quadOp_le_of_isJordanUnitary hu.star (CommJordan.quadOp ℂ u y)

/-- In any nontrivial unital complex JB*-algebra, `‖quadOpCLM ℂ u‖ = 1` for every Jordan
unitary `u`. -/
theorem norm_quadOpCLM_eq_one_of_isJordanUnitary [Nontrivial A] {u : A}
    (hu : CommJordan.IsJordanUnitary u) : ‖quadOpCLM ℂ u‖ = 1 := by
  refine le_antisymm (norm_quadOpCLM_le_one_of_isJordanUnitary hu) ?_
  have h1 : ‖(1 : A)‖ = 1 := norm_one
  have hle : ‖quadOpCLM ℂ u (1 : A)‖ ≤ ‖quadOpCLM ℂ u‖ * ‖(1 : A)‖ :=
    ContinuousLinearMap.le_opNorm _ _
  have heq : ‖quadOpCLM ℂ u (1 : A)‖ = 1 := by
    simpa only [quadOpCLM_apply, h1] using norm_quadOp_eq_of_isJordanUnitary hu (1 : A)
  simpa only [heq, h1, mul_one] using hle

end JBStarAlgebra

end JordanBanach

/-! ### 4. Symmetrized Banach Exponentials and Canonical $C^*$-Algebra JB*-Models -/

namespace NormSymAlg

open PaperLib.NormSymAlg

/-- In `NormSymAlg R B` over an associative unital ring `B`, unital Jordan powers coincide with
associative powers: `ofNormSym (unitalMulPow x n) = (ofNormSym x) ^ n`. -/
@[simp]
theorem ofNormSym_unitalMulPow {R B : Type*} [CommRing R] [Invertible (2 : R)] [Ring B]
    [Module R B] (x : NormSymAlg R B) (n : ℕ) :
    ofNormSym (unitalMulPow x n) = (ofNormSym x) ^ n := by
  have hright : ∀ k : ℕ, ofNormSym (rightMulPow x k) = (ofNormSym x) ^ (k + 1) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [rightMulPow_succ, ofNormSym_mul, ih, ← pow_succ', ← pow_succ, ← two_smul R,
        invOf_smul_smul]
  cases n with
  | zero => simp
  | succ k => simpa only [unitalMulPow_succ] using hright k

/-- In the symmetrized Jordan–Banach algebra `NormSymAlg 𝕜 B` of a complete normed `𝕜`-algebra `B`,
`ofNormSym` intertwines `JordanBanach.exp 𝕜` with `NormedSpace.exp`. -/
@[simp]
theorem ofNormSym_exp {𝕜 B : Type*} [RCLike 𝕜] [NormedRing B] [CompleteSpace B]
    [NormedAlgebra 𝕜 B] (x : NormSymAlg 𝕜 B) :
    ofNormSym (JordanBanach.exp 𝕜 x) = NormedSpace.exp (ofNormSym x) := by
  have hiso : Isometry (ofNormSym : NormSymAlg 𝕜 B → B) :=
    Isometry.of_dist_eq fun _ _ ↦ rfl
  let L : NormSymAlg 𝕜 B →L[𝕜] B :=
    { toLinearMap := (linearEquiv 𝕜).symm.toLinearMap
      cont := hiso.continuous }
  have hsum : HasSum (fun n ↦ L (JordanBanach.expTerm 𝕜 x n)) (L (JordanBanach.exp 𝕜 x)) :=
    (JordanBanach.hasSum_exp 𝕜 x).map L L.continuous
  have hterm : (fun n ↦ L (JordanBanach.expTerm 𝕜 x n)) =
      fun n ↦ (n !⁻¹ : 𝕜) • (ofNormSym x) ^ n := by
    ext n
    change ofNormSym (JordanBanach.expTerm 𝕜 x n) = _
    rw [JordanBanach.expTerm_def, ofNormSym_smul, ofNormSym_unitalMulPow]
  rw [hterm] at hsum
  exact hsum.unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := 𝕜) (ofNormSym x))

/-- Wrapping `NormedSpace.exp b` into `NormSymAlg 𝕜 B` equals `JordanBanach.exp 𝕜 (toNormSym 𝕜 b)`.
-/
theorem exp_toNormSym {𝕜 B : Type*} [RCLike 𝕜] [NormedRing B] [CompleteSpace B]
    [NormedAlgebra 𝕜 B] (b : B) :
    JordanBanach.exp 𝕜 (toNormSym 𝕜 b) = toNormSym 𝕜 (NormedSpace.exp b) := by
  apply ext
  rw [ofNormSym_exp, ofNormSym_toNormSym, ofNormSym_toNormSym]

/-- Involution on `NormSymAlg R B` inherited from `B`. -/
instance instStar {R B : Type*} [Star B] : Star (NormSymAlg R B) where
  star x := toNormSym R (star (ofNormSym x))

@[simp, grind =]
theorem ofNormSym_star {R B : Type*} [Star B] (x : NormSymAlg R B) :
    ofNormSym (star x) = star (ofNormSym x) := rfl

@[simp, grind =]
theorem toNormSym_star {R B : Type*} [Star B] (b : B) :
    toNormSym R (star b) = star (toNormSym R b) := rfl

@[simp]
theorem isSelfAdjoint_toNormSym_iff {R B : Type*} [Star B] (b : B) :
    IsSelfAdjoint (toNormSym R b) ↔ IsSelfAdjoint b := by
  simp only [IsSelfAdjoint, ← toNormSym_star, Equiv.apply_eq_iff_eq]

private lemma star_invOf_two {R : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)] :
    star (⅟(2 : R)) = ⅟(2 : R) := by
  have h : (2 : R) * star (⅟(2 : R)) = 1 := by
    have hs := congrArg star (invOf_mul_self (2 : R))
    simpa only [star_mul, star_ofNat, star_one] using hs
  calc
    star (⅟(2 : R)) = (⅟(2 : R) * 2) * star (⅟(2 : R)) := by rw [invOf_mul_self, one_mul]
    _ = ⅟(2 : R) * ((2 : R) * star (⅟(2 : R))) := mul_assoc _ _ _
    _ = ⅟(2 : R) := by rw [h, mul_one]

/-- `StarRing` structure on `NormSymAlg R B` inherited from an associative star `R`-algebra `B`. -/
instance instStarRing {R B : Type*} [CommRing R] [StarRing R] [Invertible (2 : R)]
    [NonUnitalNonAssocRing B] [StarRing B] [Module R B] [StarModule R B] :
    StarRing (NormSymAlg R B) where
  star_involutive x := ext (star_star (ofNormSym x))
  star_mul x y := ext <| by
    rw [ofNormSym_star, ofNormSym_mul, ofNormSym_mul, star_smul, star_invOf_two, star_add,
      star_mul, star_mul, ofNormSym_star, ofNormSym_star, add_comm]
  star_add x y := ext (star_add (ofNormSym x) (ofNormSym y))

/-- `StarModule` structure on `NormSymAlg R B` inherited from `B`. -/
instance instStarModule {R S B : Type*} [Star S] [Star B] [SMul S B] [StarModule S B] :
    StarModule S (NormSymAlg R B) where
  star_smul s x := ext (star_smul s (ofNormSym x))

private lemma cstar_norm_mul_star_mul_self {C : Type*} [NonUnitalNormedRing C] [StarRing C]
    [CStarRing C] (x : C) : ‖x * star x * x‖ = ‖x‖ ^ 3 := by
  have hle : ‖x * star x * x‖ ≤ ‖x‖ ^ 3 := by
    calc
      ‖x * star x * x‖ ≤ ‖x * star x‖ * ‖x‖ := norm_mul_le _ _
      _ ≤ (‖x‖ * ‖star x‖) * ‖x‖ :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ = ‖x‖ ^ 3 := by rw [norm_star]; ring
  refine le_antisymm hle ?_
  have h4 : ‖x‖ ^ 4 ≤ ‖x‖ * ‖x * star x * x‖ := by
    have hsq : ‖(star x * x) * (star x * x)‖ = ‖x‖ ^ 4 := by
      have hsa : star (star x * x) = star x * x := by rw [star_mul, star_star]
      calc
        ‖(star x * x) * (star x * x)‖ = ‖star (star x * x) * (star x * x)‖ := by rw [hsa]
        _ = ‖star x * x‖ * ‖star x * x‖ := CStarRing.norm_star_mul_self
        _ = (‖x‖ * ‖x‖) * (‖x‖ * ‖x‖) := by rw [CStarRing.norm_star_mul_self]
        _ = ‖x‖ ^ 4 := by ring
    calc
      ‖x‖ ^ 4 = ‖(star x * x) * (star x * x)‖ := hsq.symm
      _ = ‖star x * (x * star x * x)‖ := by simp only [mul_assoc]
      _ ≤ ‖star x‖ * ‖x * star x * x‖ := norm_mul_le _ _
      _ = ‖x‖ * ‖x * star x * x‖ := by rw [norm_star]
  rcases eq_or_lt_of_le (norm_nonneg x) with h0 | hpos
  · rw [← h0]; norm_num
  · refine le_of_mul_le_mul_left ?_ hpos
    simpa only [show ‖x‖ * ‖x‖ ^ 3 = ‖x‖ ^ 4 by ring] using h4

/-- Every complex $C^*$-algebra `C` carries a canonical `JordanBanach.JBStarAlgebra` structure on
its normalized symmetrized algebra `NormSymAlg ℂ C`. -/
instance instJBStarAlgebra (C : Type*) [CStarAlgebra C] :
    JordanBanach.JBStarAlgebra (NormSymAlg ℂ C) where
  norm_jordanTriple_star_self a := by
    rw [PaperLib.CommJordan.jordanTriple_self ℂ, ← norm_ofNormSym, ofNormSym_quadOp, ofNormSym_star]
    exact cstar_norm_mul_star_mul_self (ofNormSym a)

end NormSymAlg

/-- The complex field `ℂ` is a unital complex JB*-algebra. -/
instance Complex.instJBStarAlgebra : JordanBanach.JBStarAlgebra ℂ where
  norm_jordanTriple_star_self a := by
    rw [PaperLib.CommJordan.jordanTriple_self ℂ, CommJordan.quadOp_apply, two_smul]
    have h : a * (a * star a) + a * (a * star a) - a * a * star a = a * (a * star a) := by ring
    rw [h, norm_mul, norm_mul, norm_star]
    ring

namespace Complex

/-- Unit-circle Jordan unitary witness in `ℂ`: for every `r : ℝ`, `JordanBanach.exp ℂ (I • (r : ℂ))`
is a Jordan unitary of norm `1`. -/
theorem isJordanUnitary_exp_I_smul (r : ℝ) :
    CommJordan.IsJordanUnitary (JordanBanach.exp ℂ (I • (r : ℂ))) ∧
      ‖JordanBanach.exp ℂ (I • (r : ℂ))‖ = 1 := by
  have hsa : IsSelfAdjoint (r : ℂ) := by
    rw [isSelfAdjoint_iff, Complex.star_def, Complex.conj_ofReal]
  have hu := JordanBanach.isJordanUnitary_exp_I_smul hsa
  exact ⟨hu, JordanBanach.JBStarAlgebra.norm_eq_one_of_isJordanUnitary hu⟩

/-- Hypothesis-sharpness witness on `ℂ`: `JordanBanach.exp ℂ (1 : ℂ)` is Jordan-invertible yet not
a Jordan unitary, showing that skew-adjointness cannot be dropped from unitarity of exponentials. -/
theorem exists_isJordanInvertible_not_isJordanUnitary :
    ∃ x : ℂ, CommJordan.IsJordanInvertible ℂ x ∧ ¬ CommJordan.IsJordanUnitary x := by
  refine ⟨JordanBanach.exp ℂ (1 : ℂ),
    (CommJordan.isJordanInvertible_iff ℂ _).mpr
      ⟨JordanBanach.exp ℂ (-1 : ℂ), JordanBanach.isJordanInverse_exp_neg ℂ (1 : ℂ)⟩,
    fun hu ↦ ?_⟩
  have hle : ‖JordanBanach.exp ℂ (1 : ℂ)‖ ≤ 1 :=
    JordanBanach.JBStarAlgebra.norm_le_one_of_isJordanUnitary hu
  have hgt : 1 < ‖JordanBanach.exp ℂ (1 : ℂ)‖ := by
    rw [Complex.jordanBanach_exp_eq_exp, ← Complex.ofReal_one, Complex.norm_exp_ofReal]
    exact Real.one_lt_exp_iff.mpr zero_lt_one
  exact not_le_of_gt hgt hle

end Complex

namespace CStarAlgebra

/-- Nonassociative complex JB*-algebra witness: in the unital complex JB*-algebra
`NormSymAlg ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))`, the self-adjoint Pauli
elements `toNormSym ℂ pauliX` and `toNormSym ℂ pauliZ` fail to associate and generate norm-`1`
Jordan unitaries under `exp ℂ (Complex.I • ·)`. -/
theorem pauli_jbStar_nonassoc_witness :
    ∃ x z : NormSymAlg ℂ (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)),
      IsSelfAdjoint x ∧ IsSelfAdjoint z ∧ x * z * z ≠ x * (z * z) ∧
        CommJordan.IsJordanUnitary (JordanBanach.exp ℂ (Complex.I • x)) ∧
        ‖JordanBanach.exp ℂ (Complex.I • x)‖ = 1 := by
  let E := EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)
  let x : NormSymAlg ℂ E := NormSymAlg.toNormSym ℂ pauliX
  let z : NormSymAlg ℂ E := NormSymAlg.toNormSym ℂ pauliZ
  have hx : IsSelfAdjoint x := (NormSymAlg.isSelfAdjoint_toNormSym_iff pauliX).mpr
    isSelfAdjoint_pauliX
  have hz : IsSelfAdjoint z := (NormSymAlg.isSelfAdjoint_toNormSym_iff pauliZ).mpr
    isSelfAdjoint_pauliZ
  have hxz_op : pauliX * pauliZ + pauliZ * pauliX = 0 := by
    ext v i; fin_cases i <;> simp [mul_apply_eq_comp]
  have hzz_op : pauliZ * pauliZ = 1 := by
    ext v i; fin_cases i <;> simp [mul_apply_eq_comp]
  have hxz : x * z = 0 := by
    apply NormSymAlg.ext
    rw [NormSymAlg.ofNormSym_mul, show NormSymAlg.ofNormSym x = pauliX from rfl,
      show NormSymAlg.ofNormSym z = pauliZ from rfl, hxz_op, smul_zero, NormSymAlg.ofNormSym_zero]
  have hzz : z * z = 1 := by
    apply NormSymAlg.ext
    rw [NormSymAlg.ofNormSym_mul_self, show NormSymAlg.ofNormSym z = pauliZ from rfl, hzz_op,
      NormSymAlg.ofNormSym_one]
  have hna : x * z * z ≠ x * (z * z) := by
    rw [hxz, zero_mul, hzz, mul_one]
    intro h0
    have hval := congrArg (fun t : NormSymAlg ℂ E ↦
      (NormSymAlg.ofNormSym t) (WithLp.toLp 2 ![0, 1]) 0) h0
    change (0 : ℂ) = pauliX (WithLp.toLp 2 ![0, 1]) 0 at hval
    simp [pauliX_apply] at hval
  have hu := JordanBanach.isJordanUnitary_exp_I_smul hx
  exact ⟨x, z, hx, hz, hna, hu, JordanBanach.JBStarAlgebra.norm_eq_one_of_isJordanUnitary hu⟩

end CStarAlgebra

end

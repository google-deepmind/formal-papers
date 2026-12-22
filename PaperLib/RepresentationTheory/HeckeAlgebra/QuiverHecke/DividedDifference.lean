module

public import PaperLib.RepresentationTheory.KazhdanLusztig.NilHecke
public import TauCeti.GroupTheory.Coxeter.LongestElement
public import TauCeti.GroupTheory.Coxeter.Matsumoto
public import TauCeti.GroupTheory.Perm.Coxeter

import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Multivariate Divided-Difference Operators, Coxeter Braid Relations, and Matsumoto Operators

Swap divided-difference operators on `MvPolynomial σ R` over arbitrary commutative rings `R`,
disjoint commutation, the three-strand Yang–Baxter braid identity, Matsumoto reduced-word operators
`PaperLib.MvPolynomial.permDividedDiff` on `MvPolynomial (Fin n) R`, Demazure staircase
triangularity, and polynomial-operator linear independence. All results are proved under standard
Lean axioms.

## Main definitions

* `PaperLib.MvPolynomial.swapDividedDiff`: swap divided-difference operator `∂_{a,b}` on
  `MvPolynomial σ R` for `a ≠ b`.
* `PaperLib.MvPolynomial.swapDemazureOperator`, `PaperLib.MvPolynomial.swapRankTwoBasis`:
  bundled nil-Hecke Demazure operator and rank-two Frobenius basis `{1, X a}` over the
  swap-invariant subring.
* `PaperLib.MvPolynomial.staircaseMonomial`, `PaperLib.MvPolynomial.schubertDemazurePoly`:
  Demazure staircase monomial `δ_n` and Schubert–Demazure polynomial `𝔖_w = ∂_{w⁻¹ w₀}(δ_n)`.
* `PaperLib.MvPolynomial.adjDividedDiff`, `PaperLib.MvPolynomial.permDividedDiff`: adjacent
  Coxeter divided-difference operators `∂_r` and Matsumoto reduced-word operators `∂_w`.

## Main results

* `PaperLib.MvPolynomial.isLeftRegular_X_sub_X`,
  `PaperLib.MvPolynomial.X_sub_X_dvd_sub_rename_swap`,
  `PaperLib.MvPolynomial.mul_swapDividedDiff`, `PaperLib.MvPolynomial.swapDividedDiff_mul`:
  existence, uniqueness, and twisted Leibniz calculus of `∂_{a,b}`.
* `PaperLib.MvPolynomial.swapDividedDiff_comm`,
  `PaperLib.MvPolynomial.swapDividedDiff_braid_vandermonde`,
  `PaperLib.MvPolynomial.swapDividedDiff_braid`,
  `PaperLib.MvPolynomial.prod_map_adjDividedDiff_braidWord`: disjoint commutation and type-A
  Yang–Baxter braid relations.
* `PaperLib.MvPolynomial.permDividedDiff_wordProd`,
  `PaperLib.MvPolynomial.permDividedDiff_mul_of_length_add`,
  `PaperLib.MvPolynomial.permDividedDiff_mul_eq_zero_of_length_lt`,
  `PaperLib.MvPolynomial.permDividedDiff_eq_zero_of_totalDegree_lt`: nil-Hecke multiplication and
  degree annihilation for Matsumoto operators `∂_w`.
* `PaperLib.MvPolynomial.isLongest_permCoxeterSystem_revPerm`,
  `PaperLib.MvPolynomial.permDividedDiff_revPerm_staircaseMonomial`,
  `PaperLib.MvPolynomial.permDividedDiff_schubertDemazurePoly_of_length_le`,
  `PaperLib.MvPolynomial.eq_zero_of_sum_lmul_comp_permDividedDiff_eq_zero`: staircase
  normalization, triangularity, and left polynomial-module linear independence of `{∂_w}`.

## References

* I. N. Bernstein, I. M. Gel'fand, and S. I. Gel'fand, *Schubert cells and cohomology of the spaces
  G/P*, Russian Math. Surveys 28 (1973), no. 3, 1–26, `doi:10.1070/rm1973v028n03abeh001557`.
* Michel Demazure, *Désingularisation des variétés de Schubert généralisées*, Ann. Sci. École Norm.
  Sup. (4) 7 (1974), 53–88, `doi:10.24033/asens.1261`.
* Bertram Kostant and Shrawan Kumar, *The nil Hecke ring and cohomology of G/P for a Kac–Moody
  group G*, Adv. Math. 62 (1986), no. 3, 187–237, `doi:10.1016/0001-8708(86)90101-5`.
* I. G. Macdonald, *Notes on Schubert Polynomials*, Publications du LaCIM, vol. 6, Université du
  Québec à Montréal, 1991, ISBN 978-2-89276-086-6.
* William Fulton, *Young Tableaux: With Applications to Representation Theory and Geometry*,
  London Math. Soc. Student Texts, vol. 35, Cambridge Univ. Press, 1997, ISBN 978-0-521-56724-4.

## Tags

divided-difference operator, Demazure operator, nil-Hecke, Schubert polynomial, braid relation
-/

public section

open MvPolynomial

namespace PaperLib.MvPolynomial

open TauCeti TauCeti.BraidGroup CoxeterSystem

section Regularity

variable {R σ : Type*} [CommRing R]

/-- For `a ≠ b` in `σ`, `X a - X b` is left-regular in `MvPolynomial σ R`. -/
theorem isLeftRegular_X_sub_X {a b : σ} (hab : a ≠ b) :
    IsLeftRegular (X a - X b : MvPolynomial σ R) := by
  classical
  let e : Option {x : σ // x ≠ a} ≃ σ := Equiv.optionSubtypeNe a
  let Φ : MvPolynomial σ R ≃ₐ[R] Polynomial (MvPolynomial {x : σ // x ≠ a} R) :=
    (renameEquiv R e.symm).trans (optionEquivLeft R {x : σ // x ≠ a})
  have hΦ : Φ (X a - X b) = Polynomial.X - Polynomial.C (X ⟨b, hab.symm⟩) := by
    simp [Φ, map_sub, show e.symm a = none from e.symm_apply_eq.mpr rfl,
      show e.symm b = some ⟨b, hab.symm⟩ from e.symm_apply_eq.mpr rfl]
  have hreg : IsLeftRegular (Φ (X a - X b)) :=
    hΦ ▸ (Polynomial.monic_X_sub_C _).isRegular.left
  exact fun _ _ hpq ↦ Φ.injective (hreg (by simpa only [map_mul] using congrArg Φ hpq))

/-- `X a - X b` divides `f - rename (Equiv.swap a b) f` in `MvPolynomial σ R`. -/
theorem X_sub_X_dvd_sub_rename_swap [DecidableEq σ] (a b : σ) (f : MvPolynomial σ R) :
    X a - X b ∣ f - rename (Equiv.swap a b) f := by
  induction f using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => rw [map_add, add_sub_add_comm]; exact dvd_add hp hq
  | mul_X p x hp =>
    have hsplit : p * X x - rename (Equiv.swap a b) (p * X x) =
        (p - rename (Equiv.swap a b) p) * X x +
          rename (Equiv.swap a b) p * (X x - X (Equiv.swap a b x)) := by
      rw [map_mul, rename_X]; ring
    rw [hsplit]
    refine dvd_add (dvd_mul_of_dvd_left hp _) (dvd_mul_of_dvd_right ?_ _)
    by_cases hxa : x = a
    · subst hxa; rw [Equiv.swap_apply_left]
    · by_cases hxb : x = b
      · subst hxb; rw [Equiv.swap_apply_right]; exact ⟨-1, by ring⟩
      · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb, sub_self]; exact dvd_zero _

end Regularity

section SwapOperator

variable {R σ : Type*} [CommRing R] [DecidableEq σ]

/-- The swap divided-difference operator `∂_{a,b} : MvPolynomial σ R →ₗ[R] MvPolynomial σ R` for
`a ≠ b`, characterized by `(X a - X b) * swapDividedDiff hab f = f - rename (Equiv.swap a b) f`. -/
@[expose] noncomputable def swapDividedDiff {a b : σ} (hab : a ≠ b) :
    MvPolynomial σ R →ₗ[R] MvPolynomial σ R where
  toFun f := (X_sub_X_dvd_sub_rename_swap a b f).choose
  map_add' p q := isLeftRegular_X_sub_X hab <| by
    beta_reduce; rw [mul_add, ← (X_sub_X_dvd_sub_rename_swap a b (p + q)).choose_spec,
      ← (X_sub_X_dvd_sub_rename_swap a b p).choose_spec,
      ← (X_sub_X_dvd_sub_rename_swap a b q).choose_spec, map_add]; abel
  map_smul' r p := isLeftRegular_X_sub_X hab <| by
    beta_reduce; rw [RingHom.id_apply, mul_smul_comm,
      ← (X_sub_X_dvd_sub_rename_swap a b (r • p)).choose_spec,
      ← (X_sub_X_dvd_sub_rename_swap a b p).choose_spec, map_smul, smul_sub]

/-- Definitional unfolding of `PaperLib.MvPolynomial.swapDividedDiff`. -/
lemma swapDividedDiff_def {a b : σ} (hab : a ≠ b) :
    swapDividedDiff (R := R) hab =
      ⟨⟨fun f ↦ (X_sub_X_dvd_sub_rename_swap a b f).choose,
        (swapDividedDiff (R := R) hab).map_add'⟩, (swapDividedDiff (R := R) hab).map_smul'⟩ := rfl

/-- Defining identity `(X a - X b) * swapDividedDiff hab f = f - rename (Equiv.swap a b) f`. -/
@[simp, grind =] theorem mul_swapDividedDiff {a b : σ} (hab : a ≠ b) (f : MvPolynomial σ R) :
    (X a - X b) * swapDividedDiff hab f = f - rename (Equiv.swap a b) f :=
  (X_sub_X_dvd_sub_rename_swap a b f).choose_spec.symm

/-- Uniqueness characterization of `PaperLib.MvPolynomial.swapDividedDiff`. -/
theorem swapDividedDiff_eq_iff {a b : σ} (hab : a ≠ b) {f g : MvPolynomial σ R} :
    swapDividedDiff hab f = g ↔ (X a - X b) * g = f - rename (Equiv.swap a b) f :=
  ⟨fun h ↦ h ▸ mul_swapDividedDiff hab f, fun h ↦
    isLeftRegular_X_sub_X hab (by beta_reduce; rw [mul_swapDividedDiff, h])⟩

/-- `PaperLib.MvPolynomial.swapDividedDiff` vanishes on `f` iff `rename (Equiv.swap a b) f = f`. -/
@[simp, grind =] theorem swapDividedDiff_eq_zero_iff {a b : σ} (hab : a ≠ b)
    {f : MvPolynomial σ R} : swapDividedDiff hab f = 0 ↔ rename (Equiv.swap a b) f = f := by
  rw [swapDividedDiff_eq_iff, mul_zero, eq_comm, sub_eq_zero, eq_comm]

/-- `PaperLib.MvPolynomial.swapDividedDiff` vanishes on scalar constants `C c`. -/
@[simp, grind =] theorem swapDividedDiff_C {a b : σ} (hab : a ≠ b) (c : R) :
    swapDividedDiff hab (C c) = 0 := by rw [swapDividedDiff_eq_zero_iff, rename_C]

/-- `PaperLib.MvPolynomial.swapDividedDiff` vanishes at `1`. -/
@[simp, grind =] theorem swapDividedDiff_one {a b : σ} (hab : a ≠ b) :
    swapDividedDiff hab (1 : MvPolynomial σ R) = 0 := by rw [← C_1, swapDividedDiff_C]

/-- `PaperLib.MvPolynomial.swapDividedDiff` maps `X a` to `1`. -/
@[simp, grind =] theorem swapDividedDiff_X_left {a b : σ} (hab : a ≠ b) :
    swapDividedDiff hab (X a : MvPolynomial σ R) = 1 := by
  rw [swapDividedDiff_eq_iff, mul_one, rename_X, Equiv.swap_apply_left]

/-- `PaperLib.MvPolynomial.swapDividedDiff` maps `X b` to `-1`. -/
@[simp, grind =] theorem swapDividedDiff_X_right {a b : σ} (hab : a ≠ b) :
    swapDividedDiff hab (X b : MvPolynomial σ R) = -1 := by
  rw [swapDividedDiff_eq_iff, mul_neg, mul_one, rename_X, Equiv.swap_apply_right, neg_sub]

/-- `PaperLib.MvPolynomial.swapDividedDiff` vanishes on `X x` for `x ≠ a` and `x ≠ b`. -/
@[simp, grind =] theorem swapDividedDiff_X_of_ne {a b x : σ} (hab : a ≠ b) (hxa : x ≠ a)
    (hxb : x ≠ b) :
    swapDividedDiff hab (X x : MvPolynomial σ R) = 0 := by
  rw [swapDividedDiff_eq_zero_iff, rename_X, Equiv.swap_apply_of_ne_of_ne hxa hxb]

/-- Geometric-sum formula for `PaperLib.MvPolynomial.swapDividedDiff` on `X a ^ p`. -/
theorem swapDividedDiff_X_pow {a b : σ} (hab : a ≠ b) (p : ℕ) :
    swapDividedDiff hab (X a ^ p : MvPolynomial σ R) =
      ∑ k ∈ Finset.range p, X a ^ k * X b ^ (p - 1 - k) := by
  rw [swapDividedDiff_eq_iff, map_pow, rename_X, Equiv.swap_apply_left, mul_comm, geom_sum₂_mul]

/-- Root antisymmetry `∂_{b,a}(f) = -∂_{a,b}(f)` upon exchanging `a` and `b`. -/
theorem swapDividedDiff_symm {a b : σ} (hab : a ≠ b) (f : MvPolynomial σ R) :
    swapDividedDiff hab.symm f = -swapDividedDiff hab f := by
  rw [swapDividedDiff_eq_iff, Equiv.swap_comm, ← mul_swapDividedDiff hab f]; ring

private lemma rename_swap_self (a b : σ) (f : MvPolynomial σ R) :
    rename (Equiv.swap a b) (rename (Equiv.swap a b) f) = f := by
  rw [rename_rename, show (Equiv.swap a b ∘ Equiv.swap a b) = id from
    funext (Equiv.swap_apply_self a b), rename_id_apply]

/-- Every polynomial in the image of `swapDividedDiff hab` is fixed by `Equiv.swap a b`. -/
@[simp, grind =]
theorem rename_swap_swapDividedDiff_self {a b : σ} (hab : a ≠ b) (f : MvPolynomial σ R) :
    rename (Equiv.swap a b) (swapDividedDiff hab f) = swapDividedDiff hab f := by
  apply isLeftRegular_X_sub_X hab; beta_reduce
  have h := congrArg (rename (Equiv.swap a b)) (mul_swapDividedDiff hab f)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, Equiv.swap_apply_left,
    Equiv.swap_apply_right, rename_swap_self] at h
  linear_combination -mul_swapDividedDiff hab f - h

/-- Precomposing `swapDividedDiff hab` with `rename (Equiv.swap a b)` negates the output. -/
@[simp, grind =]
theorem swapDividedDiff_rename_swap_self {a b : σ} (hab : a ≠ b) (f : MvPolynomial σ R) :
    swapDividedDiff hab (rename (Equiv.swap a b) f) = -swapDividedDiff hab f := by
  rw [swapDividedDiff_eq_iff, rename_swap_self, mul_neg, mul_swapDividedDiff, neg_sub]

/-- Nilpotency `∂_{a,b}(∂_{a,b}(f)) = 0` of `PaperLib.MvPolynomial.swapDividedDiff`. -/
@[simp, grind =] theorem swapDividedDiff_swapDividedDiff_self {a b : σ} (hab : a ≠ b)
    (f : MvPolynomial σ R) :
    swapDividedDiff hab (swapDividedDiff hab f) = 0 :=
  (swapDividedDiff_eq_zero_iff hab).mpr (rename_swap_swapDividedDiff_self hab f)

/-- Composition form of nilpotency: `∂_{a,b} ∘ₗ ∂_{a,b} = 0`. -/
@[simp, grind =] lemma swapDividedDiff_comp_self {a b : σ} (hab : a ≠ b) :
    swapDividedDiff (R := R) hab ∘ₗ swapDividedDiff hab = 0 :=
  LinearMap.ext fun f ↦ swapDividedDiff_swapDividedDiff_self hab f

/-- Twisted Leibniz rule `∂_{a,b}(f * g) = ∂_{a,b}(f) * g + s_{a,b}(f) * ∂_{a,b}(g)`. -/
theorem swapDividedDiff_mul {a b : σ} (hab : a ≠ b) (f g : MvPolynomial σ R) :
    swapDividedDiff hab (f * g) =
      swapDividedDiff hab f * g + rename (Equiv.swap a b) f * swapDividedDiff hab g := by
  rw [swapDividedDiff_eq_iff, mul_add, ← mul_assoc, mul_swapDividedDiff, mul_left_comm,
    mul_swapDividedDiff, map_mul]; ring

/-- Symmetric twisted Leibniz rule `∂_{a,b}(f * g) = f * ∂_{a,b}(g) + ∂_{a,b}(f) * s_{a,b}(g)`. -/
theorem swapDividedDiff_mul_symm {a b : σ} (hab : a ≠ b) (f g : MvPolynomial σ R) :
    swapDividedDiff hab (f * g) =
      f * swapDividedDiff hab g + swapDividedDiff hab f * rename (Equiv.swap a b) g := by
  rw [mul_comm f g, swapDividedDiff_mul]; ring

/-- `s_{a,b}`-invariant linearity: if `rename (Equiv.swap a b) f = f`, then
`swapDividedDiff hab (f * g) = f * swapDividedDiff hab g`. -/
theorem swapDividedDiff_mul_of_rename_swap_eq {a b : σ} (hab : a ≠ b) {f : MvPolynomial σ R}
    (hf : rename (Equiv.swap a b) f = f) (g : MvPolynomial σ R) :
    swapDividedDiff hab (f * g) = f * swapDividedDiff hab g := by
  rw [swapDividedDiff_mul, (swapDividedDiff_eq_zero_iff hab).mpr hf, zero_mul, zero_add, hf]

/-- Operator commutation `∂_{a,b} ∘ m_f - m_{s_{a,b}(f)} ∘ ∂_{a,b} = m_{∂_{a,b}(f)}`. -/
theorem swapDividedDiff_comp_lmul_sub {a b : σ} (hab : a ≠ b) (f : MvPolynomial σ R) :
    swapDividedDiff hab ∘ₗ Algebra.lmul R (MvPolynomial σ R) f -
        Algebra.lmul R (MvPolynomial σ R) (rename (Equiv.swap a b) f) ∘ₗ swapDividedDiff hab =
      Algebra.lmul R (MvPolynomial σ R) (swapDividedDiff hab f) :=
  LinearMap.ext fun g ↦ by
    change swapDividedDiff hab (f * g) - rename (Equiv.swap a b) f * swapDividedDiff hab g =
      swapDividedDiff hab f * g
    rw [swapDividedDiff_mul, add_sub_cancel_right]

/-- Nil-Hecke operator commutation `∂_{a,b} ∘ m_{X a} - m_{X b} ∘ ∂_{a,b} = id`. -/
theorem swapDividedDiff_comp_lmul_X_left {a b : σ} (hab : a ≠ b) :
    swapDividedDiff hab ∘ₗ Algebra.lmul R (MvPolynomial σ R) (X a) -
        Algebra.lmul R (MvPolynomial σ R) (X b) ∘ₗ swapDividedDiff hab = LinearMap.id := by
  have h := swapDividedDiff_comp_lmul_sub (R := R) hab (X a)
  rwa [rename_X, Equiv.swap_apply_left, swapDividedDiff_X_left, map_one] at h

/-- Nil-Hecke operator commutation `m_{X a} ∘ ∂_{a,b} - ∂_{a,b} ∘ m_{X b} = id`. -/
theorem lmul_X_left_comp_swapDividedDiff {a b : σ} (hab : a ≠ b) :
    Algebra.lmul R (MvPolynomial σ R) (X a) ∘ₗ swapDividedDiff hab -
        swapDividedDiff hab ∘ₗ Algebra.lmul R (MvPolynomial σ R) (X b) = LinearMap.id :=
  LinearMap.ext fun g ↦ by
    change X a * swapDividedDiff hab g - swapDividedDiff hab (X b * g) = g
    rw [swapDividedDiff_mul, swapDividedDiff_X_right, rename_X, Equiv.swap_apply_right]; ring

/-- Coordinate multiplication by `X x` (`x ≠ a`, `x ≠ b`) commutes with `swapDividedDiff hab`. -/
theorem swapDividedDiff_comp_lmul_X_of_ne {a b x : σ} (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b) :
    swapDividedDiff hab ∘ₗ Algebra.lmul R (MvPolynomial σ R) (X x) =
      Algebra.lmul R (MvPolynomial σ R) (X x) ∘ₗ swapDividedDiff hab :=
  sub_eq_zero.mp <| by
    simpa only [rename_X, Equiv.swap_apply_of_ne_of_ne hxa hxb,
      swapDividedDiff_X_of_ne hab hxa hxb, map_zero] using
      swapDividedDiff_comp_lmul_sub (R := R) hab (X x)

/-- Permutation equivariance `π(∂_{a,b}(f)) = ∂_{π(a), π(b)}(π(f))` for `π : Equiv.Perm σ`. -/
theorem rename_perm_swapDividedDiff (π : Equiv.Perm σ) {a b : σ} (hab : a ≠ b)
    (f : MvPolynomial σ R) :
    rename π (swapDividedDiff hab f) = swapDividedDiff (π.injective.ne hab) (rename π f) := by
  symm; rw [swapDividedDiff_eq_iff]
  have h := congrArg (rename π) (mul_swapDividedDiff hab f)
  rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename] at h
  have hconj : (π ∘ Equiv.swap a b : σ → σ) = (Equiv.swap (π a) (π b) ∘ π : σ → σ) := by
    ext x; simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs <;> simp_all [π.injective.eq_iff]
  rwa [hconj, ← rename_rename] at h

/-- `PaperLib.MvPolynomial.swapDividedDiff` lowers total degree by at least `1`. -/
theorem totalDegree_swapDividedDiff_le {a b : σ} (hab : a ≠ b) (f : MvPolynomial σ R) :
    (swapDividedDiff hab f).totalDegree ≤ f.totalDegree - 1 := by
  let _ : GradedAlgebra (homogeneousSubmodule σ R) := MvPolynomial.gradedAlgebra
  conv_lhs => rw [← sum_homogeneousComponent f, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun d hd ↦ ?_)
  rw [Finset.mem_range] at hd
  rcases d with _ | d
  · rw [homogeneousComponent_zero, swapDividedDiff_C, totalDegree_zero]; exact Nat.zero_le _
  · have hhom : MvPolynomial.IsHomogeneous
        (swapDividedDiff hab (homogeneousComponent (d + 1) f)) d := by
      rw [← mem_homogeneousSubmodule]
      refine TauCeti.GradedAlgebra.mem_of_mul_mem_add_of_mem_nonZeroDivisorsLeft
        (homogeneousSubmodule σ R)
        (Submodule.sub_mem _ (isHomogeneous_X R a) (isHomogeneous_X R b))
        (isLeftRegular_X_sub_X hab).mem_nonZeroDivisorsLeft ?_
      have hf := homogeneousComponent_isHomogeneous (d + 1) f
      rw [mul_swapDividedDiff, add_comm 1 d]
      exact Submodule.sub_mem _ hf hf.rename_isHomogeneous
    have hle := hhom.totalDegree_le; omega

/-- `rename (Equiv.swap a b)` and `swapDividedDiff hab` satisfy `NilHecke.IsDemazureOperator`. -/
theorem isDemazureOperator_swap {a b : σ} (hab : a ≠ b) :
    NilHecke.IsDemazureOperator
      (rename (Equiv.swap a b) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R).toRingHom
      (swapDividedDiff (R := R) hab).toAddMonoidHom where
  s_apply_s := rename_swap_self a b
  s_demazure := rename_swap_swapDividedDiff_self hab
  demazure_of_s_eq := (swapDividedDiff_eq_zero_iff hab).mpr
  demazure_mul := swapDividedDiff_mul hab

variable (R) in
/-- Bundled `NilHecke.DemazureOperator` on `MvPolynomial σ R` attached to `a ≠ b`. -/
@[expose] noncomputable def swapDemazureOperator {a b : σ} (hab : a ≠ b) :
    NilHecke.DemazureOperator (MvPolynomial σ R) :=
  let _ := isDemazureOperator_swap (R := R) hab
  NilHecke.DemazureOperator.ofIsDemazureOperator
    (rename (Equiv.swap a b) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R).toRingHom
    (swapDividedDiff (R := R) hab).toAddMonoidHom

/-- Definitional unfolding of `PaperLib.MvPolynomial.swapDemazureOperator`. -/
lemma swapDemazureOperator_def {a b : σ} (hab : a ≠ b) :
    swapDemazureOperator R hab =
      let _ := isDemazureOperator_swap (R := R) hab
      NilHecke.DemazureOperator.ofIsDemazureOperator
        (rename (Equiv.swap a b) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R).toRingHom
        (swapDividedDiff (R := R) hab).toAddMonoidHom := rfl

/-- The involution of `swapDemazureOperator R hab` is `rename (Equiv.swap a b)`. -/
@[simp, grind =] lemma swapDemazureOperator_s_apply {a b : σ} (hab : a ≠ b) (f : MvPolynomial σ R) :
    (swapDemazureOperator R hab).s f = rename (Equiv.swap a b) f := rfl

/-- The Demazure operator of `swapDemazureOperator R hab` is `swapDividedDiff hab`. -/
@[simp, grind =] lemma swapDemazureOperator_demazure_apply {a b : σ} (hab : a ≠ b)
    (f : MvPolynomial σ R) :
    (swapDemazureOperator R hab).demazure f = swapDividedDiff hab f := rfl

variable (R) in
/-- Frobenius basis `{1, X a}` over `(swapDemazureOperator R hab).invariantSubring`. -/
noncomputable def swapRankTwoBasis {a b : σ} (hab : a ≠ b) :
    Module.Basis (Fin 2) (swapDemazureOperator R hab).invariantSubring (MvPolynomial σ R) :=
  (swapDemazureOperator R hab).rankTwoBasis (Λ := X a) (swapDividedDiff_X_left hab)

/-- Definitional unfolding of `PaperLib.MvPolynomial.swapRankTwoBasis`. -/
lemma swapRankTwoBasis_def {a b : σ} (hab : a ≠ b) :
    swapRankTwoBasis R hab =
      (swapDemazureOperator R hab).rankTwoBasis (Λ := X a) (swapDividedDiff_X_left hab) := by
  rfl

/-- First Frobenius basis vector `swapRankTwoBasis R hab 0` equals `1`. -/
@[simp, grind =] lemma swapRankTwoBasis_zero {a b : σ} (hab : a ≠ b) :
    swapRankTwoBasis R hab 0 = 1 :=
  (swapDemazureOperator R hab).rankTwoBasis_zero (swapDividedDiff_X_left hab)

/-- Second Frobenius basis vector `swapRankTwoBasis R hab 1` equals `X a`. -/
@[simp, grind =] lemma swapRankTwoBasis_one {a b : σ} (hab : a ≠ b) :
    swapRankTwoBasis R hab 1 = X a :=
  (swapDemazureOperator R hab).rankTwoBasis_one (swapDividedDiff_X_left hab)

/-- Over `[Nontrivial R]`, `MvPolynomial σ R` has rank `2` over the swap-invariant subring. -/
theorem finrank_swapInvariantSubring [Nontrivial R] {a b : σ} (hab : a ≠ b) :
    Module.finrank (swapDemazureOperator R hab).invariantSubring (MvPolynomial σ R) = 2 :=
  (swapDemazureOperator R hab).finrank_eq_two (swapDividedDiff_X_left hab)

/-- Disjoint swap operators commute: `∂_{a,b}(∂_{c,d}(f)) = ∂_{c,d}(∂_{a,b}(f))`. -/
theorem swapDividedDiff_comm {a b c d : σ} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (f : MvPolynomial σ R) :
    swapDividedDiff hab (swapDividedDiff hcd f) = swapDividedDiff hcd (swapDividedDiff hab f) := by
  rw [swapDividedDiff_eq_iff]
  have hs_ab_c : Equiv.swap a b c = c := Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
  have hs_ab_d : Equiv.swap a b d = d := Equiv.swap_apply_of_ne_of_ne had.symm hbd.symm
  have hequiv : rename (Equiv.swap a b) (swapDividedDiff hcd f) =
      swapDividedDiff hcd (rename (Equiv.swap a b) f) := by
    rw [rename_perm_swapDividedDiff (Equiv.swap a b) hcd f]; congr!
  have hinv_root : rename (Equiv.swap c d) (X a - X b : MvPolynomial σ R) = X a - X b := by
    rw [map_sub, rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne hac had,
      Equiv.swap_apply_of_ne_of_ne hbc hbd]
  rw [← swapDividedDiff_mul_of_rename_swap_eq hcd hinv_root, mul_swapDividedDiff, map_sub, hequiv]

/-- Disjoint commutation `∂_{a,b} ∘ₗ ∂_{c,d} = ∂_{c,d} ∘ₗ ∂_{a,b}` as `R`-linear maps. -/
theorem swapDividedDiff_comp_comm {a b c d : σ} (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) :
    swapDividedDiff (R := R) hab ∘ₗ swapDividedDiff hcd =
      swapDividedDiff hcd ∘ₗ swapDividedDiff hab :=
  LinearMap.ext fun f ↦ swapDividedDiff_comm hab hcd hac had hbc hbd f

/-- Six-term Vandermonde numerator identity for `∂_{a,b}(∂_{b,c}(∂_{a,b}(f)))`. -/
theorem swapDividedDiff_braid_vandermonde {a b c : σ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (f : MvPolynomial σ R) :
    (X a - X c) * ((X b - X c) * ((X a - X b) *
        swapDividedDiff hab (swapDividedDiff hbc (swapDividedDiff hab f)))) =
      f - rename (Equiv.swap a b) f - rename (Equiv.swap b c) f +
        rename (Equiv.swap a b * Equiv.swap b c) f +
        rename (Equiv.swap b c * Equiv.swap a b) f - rename (Equiv.swap a c) f := by
  set s₁ : Equiv.Perm σ := Equiv.swap a b
  set s₂ : Equiv.Perm σ := Equiv.swap b c
  have hs₁c : s₁ c = c := Equiv.swap_apply_of_ne_of_ne hac.symm hbc.symm
  have hs₂a : s₂ a = a := Equiv.swap_apply_of_ne_of_ne hab hac
  have hbp : ((s₁ * s₂ : Equiv.Perm σ) ∘ (s₁ : Equiv.Perm σ)) =
      (Equiv.swap a c : Equiv.Perm σ) := by
    ext x; simp only [Function.comp_apply, Equiv.Perm.mul_apply, s₁, s₂, Equiv.swap_apply_def]
    split_ifs <;> simp_all
  have eq1 := mul_swapDividedDiff hab (swapDividedDiff hbc (swapDividedDiff hab f))
  have eq2 := mul_swapDividedDiff hbc (swapDividedDiff hab f)
  have eq3 : (X a - X c) * rename s₁ (swapDividedDiff hbc (swapDividedDiff hab f)) =
      swapDividedDiff hab f - rename (s₁ * s₂) (swapDividedDiff hab f) := by
    have h := congrArg (rename s₁) eq2
    rwa [map_mul, map_sub, map_sub, rename_X, rename_X,
      show s₁ b = a from Equiv.swap_apply_right a b, hs₁c, rename_swap_swapDividedDiff_self,
      rename_rename] at h
  have eq4 : (X a - X c) * rename s₂ (swapDividedDiff hab f) =
      rename s₂ f - rename (s₂ * s₁) f := by
    have h := congrArg (rename s₂) (mul_swapDividedDiff hab f)
    rwa [map_mul, map_sub, map_sub, rename_X, rename_X, hs₂a,
      show s₂ b = c from Equiv.swap_apply_left b c, rename_rename] at h
  have eq5 : (X b - X c) * rename (s₁ * s₂) (swapDividedDiff hab f) =
      rename (s₁ * s₂) f - rename (Equiv.swap a c) f := by
    have h := congrArg (rename (s₁ * s₂)) (mul_swapDividedDiff hab f)
    rwa [map_mul, map_sub, map_sub, rename_X, rename_X, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hs₂a, show s₁ a = b from Equiv.swap_apply_left a b,
      show s₂ b = c from Equiv.swap_apply_left b c, hs₁c, rename_rename, hbp] at h
  linear_combination (X a - X c) * (X b - X c) * eq1 + (X a - X c) * eq2 - (X b - X c) * eq3 +
    mul_swapDividedDiff hab f - eq4 + eq5

/-- Three-strand Yang–Baxter braid identity for `PaperLib.MvPolynomial.swapDividedDiff`. -/
theorem swapDividedDiff_braid {a b c : σ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (f : MvPolynomial σ R) :
    swapDividedDiff hab (swapDividedDiff hbc (swapDividedDiff hab f)) =
      swapDividedDiff hbc (swapDividedDiff hab (swapDividedDiff hbc f)) := by
  apply isLeftRegular_X_sub_X hab; apply isLeftRegular_X_sub_X hbc; apply isLeftRegular_X_sub_X hac
  beta_reduce
  have hlhs := swapDividedDiff_braid_vandermonde hab hbc hac f
  have hrhs := swapDividedDiff_braid_vandermonde hbc.symm hab.symm hac.symm f
  have h3 : swapDividedDiff hbc.symm (swapDividedDiff hab.symm (swapDividedDiff hbc.symm f)) =
      -swapDividedDiff hbc (swapDividedDiff hab (swapDividedDiff hbc f)) := by
    rw [swapDividedDiff_symm hbc, swapDividedDiff_symm hab, map_neg, neg_neg,
      swapDividedDiff_symm hbc, map_neg, map_neg]
  rw [h3, Equiv.swap_comm c b, Equiv.swap_comm b a, Equiv.swap_comm c a] at hrhs
  linear_combination hlhs - hrhs

/-- Three-strand Yang–Baxter braid identity in `Module.End R (MvPolynomial σ R)`. -/
theorem swapDividedDiff_comp_braid {a b c : σ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c) :
    swapDividedDiff (R := R) hab ∘ₗ swapDividedDiff hbc ∘ₗ swapDividedDiff hab =
      swapDividedDiff hbc ∘ₗ swapDividedDiff hab ∘ₗ swapDividedDiff hbc :=
  LinearMap.ext fun f ↦ swapDividedDiff_braid hab hbc hac f

end SwapOperator

/-- In `TauCeti.permCoxeterSystem n`, `Fin.revPerm` has Coxeter length `n.choose 2`. -/
@[simp, grind =] theorem permCoxeterSystem_length_revPerm (n : ℕ) :
    (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) = n.choose 2 := by
  rw [permCoxeterSystem_length_eq_card_inversion, show (Finset.univ.filter fun p : Fin n × Fin n ↦
      p.1 < p.2 ∧ Fin.revPerm p.2 < Fin.revPerm p.1) =
      Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 from
    Finset.filter_congr fun _ _ ↦ by simp, Fintype.card_product_filter_lt, Fintype.card_fin]

/-- `Fin.revPerm : Equiv.Perm (Fin n)` is the longest element of `TauCeti.permCoxeterSystem n`. -/
theorem isLongest_permCoxeterSystem_revPerm (n : ℕ) :
    (permCoxeterSystem n).IsLongest (Fin.revPerm : Equiv.Perm (Fin n)) := by
  rw [CoxeterSystem.isLongest_iff]; intro u
  rw [permCoxeterSystem_length_eq_card_inversion, permCoxeterSystem_length_eq_card_inversion,
    permCoxeterSystem_length_revPerm]
  have hS : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card = n.choose 2 := by
    rw [Fintype.card_product_filter_lt, Fintype.card_fin]
  let A := Finset.univ.filter fun p : Fin n × Fin n ↦
    p.1 < p.2 ∧ (u * Fin.revPerm : Equiv.Perm (Fin n)) p.2 <
      (u * Fin.revPerm : Equiv.Perm (Fin n)) p.1
  let A' := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.1 < u p.2
  let B := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 ∧ u p.2 < u p.1
  let e : Fin n × Fin n ≃ Fin n × Fin n :=
    ⟨fun p ↦ (p.2.rev, p.1.rev), fun p ↦ (p.2.rev, p.1.rev), fun ⟨_, _⟩ ↦ by simp,
      fun ⟨_, _⟩ ↦ by simp⟩
  have hAe : A.map e.toEmbedding = A' := by ext ⟨x, y⟩; simp [A, A', e]
  have hunion : A' ∪ B = Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2 := by
    ext ⟨x, y⟩; simp only [A', B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hxy ↦
      (u.injective.ne hxy.ne).lt_or_gt.imp (⟨hxy, ·⟩) (⟨hxy, ·⟩)⟩
  have hdisj : Disjoint A' B := Finset.disjoint_left.mpr fun _ hp1 hp2 ↦
    lt_asymm (Finset.mem_filter.mp hp1).2.2 (Finset.mem_filter.mp hp2).2.2
  rw [← hS, ← Finset.card_map e.toEmbedding, hAe, ← Finset.card_union_of_disjoint hdisj, hunion]

section Staircase

variable (R : Type*) [CommSemiring R]

/-- The Demazure staircase monomial `δ_n = ∏ i : Fin n, X i ^ (n - 1 - i)`. -/
noncomputable def staircaseMonomial (n : ℕ) : MvPolynomial (Fin n) R :=
  ∏ i : Fin n, X i ^ (n - 1 - (i : ℕ))

/-- Definitional unfolding of `PaperLib.MvPolynomial.staircaseMonomial`. -/
lemma staircaseMonomial_def (n : ℕ) :
    staircaseMonomial R n = ∏ i : Fin n, X i ^ (n - 1 - (i : ℕ)) := by rfl

/-- The empty staircase monomial `staircaseMonomial R 0` equals `1`. -/
@[simp, grind =] lemma staircaseMonomial_zero : staircaseMonomial R 0 = 1 := Finset.prod_empty

/-- The one-variable staircase monomial `staircaseMonomial R 1` equals `1`. -/
@[simp, grind =] lemma staircaseMonomial_one : staircaseMonomial R 1 = 1 := by
  simp [staircaseMonomial_def]

end Staircase

section FinOperators

variable {R : Type*} [CommRing R] {n : ℕ}

variable (R) in
/-- Adjacent divided-difference operator `∂_r = ∂_{r, r+1}` on `MvPolynomial (Fin n) R`. -/
@[expose] noncomputable def adjDividedDiff (r : Fin (n - 1)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  swapDividedDiff (strand_ne_strandSucc r)

/-- Definitional unfolding of `PaperLib.MvPolynomial.adjDividedDiff`. -/
lemma adjDividedDiff_def (r : Fin (n - 1)) :
    adjDividedDiff R r = swapDividedDiff (strand_ne_strandSucc r) := rfl

/-- Evaluation of `adjDividedDiff R r` on a polynomial `f`. -/
@[simp, grind =] lemma adjDividedDiff_apply (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    adjDividedDiff R r f = swapDividedDiff (strand_ne_strandSucc r) f := rfl

/-- Defining identity `(X (strand r) - X (strandSucc r)) * adjDividedDiff R r f = f - s_r(f)`. -/
theorem mul_adjDividedDiff (r : Fin (n - 1)) (f : MvPolynomial (Fin n) R) :
    (X (strand r) - X (strandSucc r)) * adjDividedDiff R r f =
      f - rename (transposition r) f := by
  rw [adjDividedDiff_apply, transposition_eq_swap, mul_swapDividedDiff]

/-- Uniqueness characterization of `PaperLib.MvPolynomial.adjDividedDiff`. -/
theorem adjDividedDiff_eq_iff (r : Fin (n - 1)) {f g : MvPolynomial (Fin n) R} :
    adjDividedDiff R r f = g ↔
      (X (strand r) - X (strandSucc r)) * g = f - rename (transposition r) f := by
  rw [adjDividedDiff_apply, transposition_eq_swap, swapDividedDiff_eq_iff]

/-- Nilpotency `adjDividedDiff R r * adjDividedDiff R r = 0`. -/
@[simp, grind =] theorem adjDividedDiff_sq (r : Fin (n - 1)) :
    adjDividedDiff R r * adjDividedDiff R r = 0 :=
  swapDividedDiff_comp_self (strand_ne_strandSucc r)

/-- Distant adjacent divided-difference operators (`|r - s| ≥ 2`) commute. -/
theorem adjDividedDiff_comm {r s : Fin (n - 1)} (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    adjDividedDiff R r * adjDividedDiff R s = adjDividedDiff R s * adjDividedDiff R r := by
  refine swapDividedDiff_comp_comm (strand_ne_strandSucc r) (strand_ne_strandSucc s) ?_ ?_ ?_ ?_ <;>
    (intro he; have := congrArg Fin.val he; simp at this; omega)

/-- Neighbouring adjacent operators (`|r - s| = 1`) satisfy the Yang–Baxter braid relation. -/
theorem adjDividedDiff_braid {r s : Fin (n - 1)} (h : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r) :
    adjDividedDiff R r * adjDividedDiff R s * adjDividedDiff R r =
      adjDividedDiff R s * adjDividedDiff R r * adjDividedDiff R s := by
  suffices hfwd : ∀ {i j : Fin (n - 1)}, (i : ℕ) + 1 = j →
      adjDividedDiff R i * adjDividedDiff R j * adjDividedDiff R i =
        adjDividedDiff R j * adjDividedDiff R i * adjDividedDiff R j from
    h.elim hfwd fun h' ↦ (hfwd h').symm
  intro i j hij; apply LinearMap.ext; intro f
  change adjDividedDiff R i (adjDividedDiff R j (adjDividedDiff R i f)) =
    adjDividedDiff R j (adjDividedDiff R i (adjDividedDiff R j f))
  simp only [adjDividedDiff_apply]
  have hjs : strand j = strandSucc i := strand_eq_strandSucc_of_succ hij
  have heq : ∀ g : MvPolynomial (Fin n) R, swapDividedDiff (strand_ne_strandSucc j) g =
      swapDividedDiff (hjs ▸ strand_ne_strandSucc j) g := fun _ ↦ by congr!
  rw [heq (swapDividedDiff (strand_ne_strandSucc i) f), heq f,
    heq (swapDividedDiff (strand_ne_strandSucc i) _)]
  exact swapDividedDiff_braid (strand_ne_strandSucc i) (hjs ▸ strand_ne_strandSucc j)
    (strand_ne_strandSucc_of_succ hij) f

/-- `PaperLib.MvPolynomial.adjDividedDiff` satisfies all braid relations of
`CoxeterMatrix.A (n - 1)`. -/
theorem prod_map_adjDividedDiff_braidWord (r s : Fin (n - 1)) :
    ((braidWord (CoxeterMatrix.A (n - 1)) r s).map (adjDividedDiff R)).prod =
      ((braidWord (CoxeterMatrix.A (n - 1)) s r).map (adjDividedDiff R)).prod := by
  rcases eq_or_ne r s with rfl | hrs
  · rfl
  have hv : (r : ℕ) ≠ (s : ℕ) := fun h ↦ hrs (Fin.ext h)
  by_cases hadj : (r : ℕ) + 1 = s ∨ (s : ℕ) + 1 = r
  · rw [braidWord, coxeterMatrixA_eq_three hadj, braidWord, coxeterMatrixA_eq_three hadj.symm,
      prod_map_alternatingWord_three, prod_map_alternatingWord_three]
    exact (adjDividedDiff_braid hadj).symm
  · have h2 : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r := by omega
    rw [braidWord, coxeterMatrixA_eq_two h2, braidWord, coxeterMatrixA_eq_two h2.symm,
      prod_map_alternatingWord_two, prod_map_alternatingWord_two]
    exact adjDividedDiff_comm h2

/-- First nil-Hecke dot-crossing relation `∂_r * m_{X_r} - m_{X_{r+1}} * ∂_r = 1`. -/
theorem adjDividedDiff_mul_lmul_X_strand_sub (r : Fin (n - 1)) :
    adjDividedDiff R r * Algebra.lmul R (MvPolynomial (Fin n) R) (X (strand r)) -
        Algebra.lmul R (MvPolynomial (Fin n) R) (X (strandSucc r)) * adjDividedDiff R r = 1 :=
  swapDividedDiff_comp_lmul_X_left (strand_ne_strandSucc r)

/-- Second nil-Hecke dot-crossing relation `m_{X_r} * ∂_r - ∂_r * m_{X_{r+1}} = 1`. -/
theorem lmul_X_strand_mul_adjDividedDiff_sub (r : Fin (n - 1)) :
    Algebra.lmul R (MvPolynomial (Fin n) R) (X (strand r)) * adjDividedDiff R r -
        adjDividedDiff R r * Algebra.lmul R (MvPolynomial (Fin n) R) (X (strandSucc r)) = 1 :=
  lmul_X_left_comp_swapDividedDiff (strand_ne_strandSucc r)

/-- Distant nil-Hecke dot-crossing commutation for `i ≠ strand r` and `i ≠ strandSucc r`. -/
theorem adjDividedDiff_mul_lmul_X_of_ne (r : Fin (n - 1)) {i : Fin n} (hi : i ≠ strand r)
    (hi' : i ≠ strandSucc r) :
    adjDividedDiff R r * Algebra.lmul R (MvPolynomial (Fin n) R) (X i) =
      Algebra.lmul R (MvPolynomial (Fin n) R) (X i) * adjDividedDiff R r :=
  swapDividedDiff_comp_lmul_X_of_ne (strand_ne_strandSucc r) hi hi'

variable (R) in
/-- Matsumoto's reduced-word operator `∂_w ∈ Module.End R (MvPolynomial (Fin n) R)`. -/
noncomputable def permDividedDiff (w : Equiv.Perm (Fin n)) :
    Module.End R (MvPolynomial (Fin n) R) :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (adjDividedDiff R)
    prod_map_adjDividedDiff_braidWord).exists.choose w

/-- Definitional unfolding of `PaperLib.MvPolynomial.permDividedDiff`. -/
lemma permDividedDiff_def (w : Equiv.Perm (Fin n)) :
    permDividedDiff R w =
      (existsUnique_reducedWordLift (permCoxeterSystem n) (adjDividedDiff R)
        prod_map_adjDividedDiff_braidWord).exists.choose w := by rfl

/-- On any reduced word `ω`, `permDividedDiff` evaluates to `(ω.map (adjDividedDiff R)).prod`. -/
theorem permDividedDiff_wordProd {ω : List (Fin (n - 1))}
    (hω : (permCoxeterSystem n).IsReduced ω) :
    permDividedDiff R ((permCoxeterSystem n).wordProd ω) = (ω.map (adjDividedDiff R)).prod :=
  (existsUnique_reducedWordLift (permCoxeterSystem n) (adjDividedDiff R)
    prod_map_adjDividedDiff_braidWord).exists.choose_spec ω hω

/-- At the identity permutation `1`, `permDividedDiff R 1 = 1`. -/
@[simp, grind =] theorem permDividedDiff_one : permDividedDiff R (1 : Equiv.Perm (Fin n)) = 1 := by
  simpa using permDividedDiff_wordProd (R := R) (n := n) (ω := [])
    (by simp [CoxeterSystem.IsReduced])

/-- At a simple reflection `transposition r`, `permDividedDiff` agrees with `adjDividedDiff R r`. -/
@[simp, grind =] theorem permDividedDiff_transposition (r : Fin (n - 1)) :
    permDividedDiff R (transposition r) = adjDividedDiff R r := by
  have hred : (permCoxeterSystem n).IsReduced [r] := by
    rw [CoxeterSystem.IsReduced, wordProd_singleton, length_simple, List.length_singleton]
  simpa only [wordProd_singleton, permCoxeterSystem_simple, List.map_singleton,
    List.prod_singleton] using permDividedDiff_wordProd (R := R) hred

/-- Length-additive multiplicativity `∂_u * ∂_v = ∂_{u * v}` when `ℓ(u * v) = ℓ(u) + ℓ(v)`. -/
theorem permDividedDiff_mul_of_length_add {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (u * v) =
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    permDividedDiff R u * permDividedDiff R v = permDividedDiff R (u * v) := by
  obtain ⟨ω₁, hω₁, rfl⟩ := (permCoxeterSystem n).exists_isReduced u
  obtain ⟨ω₂, hω₂, rfl⟩ := (permCoxeterSystem n).exists_isReduced v
  have hred : (permCoxeterSystem n).IsReduced (ω₁ ++ ω₂) := by
    rw [CoxeterSystem.IsReduced, wordProd_append, h, hω₁.eq, hω₂.eq, List.length_append]
  rw [← wordProd_append, permDividedDiff_wordProd hω₁, permDividedDiff_wordProd hω₂,
    permDividedDiff_wordProd hred, List.map_append, List.prod_append]

/-- Non-reduced vanishing `∂_u * ∂_v = 0` when `ℓ(u * v) < ℓ(u) + ℓ(v)`. -/
theorem permDividedDiff_mul_eq_zero_of_length_lt {u v : Equiv.Perm (Fin n)}
    (h : (permCoxeterSystem n).length (u * v) <
      (permCoxeterSystem n).length u + (permCoxeterSystem n).length v) :
    permDividedDiff R u * permDividedDiff R v = 0 := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced v
  induction ω generalizing u with
  | nil => simp at h
  | cons r ω ih =>
    have hω' : (permCoxeterSystem n).IsReduced ω := by simpa using hω.drop 1
    have hadd_v : (permCoxeterSystem n).length
        ((permCoxeterSystem n).simple r * (permCoxeterSystem n).wordProd ω) =
        (permCoxeterSystem n).length ((permCoxeterSystem n).simple r) +
          (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd ω) := by
      rw [← wordProd_cons, hω.eq, hω'.eq, List.length_cons, length_simple, add_comm]
    rw [wordProd_cons, ← permDividedDiff_mul_of_length_add hadd_v, permCoxeterSystem_simple,
      permDividedDiff_transposition, ← mul_assoc]
    by_cases hd : (permCoxeterSystem n).IsRightDescent u r
    · have hu_eq : u = (u * (permCoxeterSystem n).simple r) * (permCoxeterSystem n).simple r := by
        rw [simple_mul_simple_cancel_right]
      have hu_d : (permCoxeterSystem n).length u =
          (permCoxeterSystem n).length (u * (permCoxeterSystem n).simple r) +
            (permCoxeterSystem n).length ((permCoxeterSystem n).simple r) := by
        rw [length_simple]; exact ((permCoxeterSystem n).isRightDescent_iff.mp hd).symm
      have hop : permDividedDiff R u * adjDividedDiff R r = 0 := by
        conv_lhs => rw [hu_eq]
        rw [← permDividedDiff_mul_of_length_add (hu_eq ▸ hu_d), permCoxeterSystem_simple,
          permDividedDiff_transposition, mul_assoc, adjDividedDiff_sq, mul_zero]
      rw [hop, zero_mul]
    · have hu_add : (permCoxeterSystem n).length (u * (permCoxeterSystem n).simple r) =
          (permCoxeterSystem n).length u +
            (permCoxeterSystem n).length ((permCoxeterSystem n).simple r) := by
        rw [(permCoxeterSystem n).not_isRightDescent_iff.mp hd, length_simple]
      have hmul_u := permDividedDiff_mul_of_length_add (R := R) hu_add
      rw [permCoxeterSystem_simple, permDividedDiff_transposition] at hmul_u
      rw [hmul_u]; refine ih hω' ?_
      have h' : (permCoxeterSystem n).length (u * (permCoxeterSystem n).wordProd (r :: ω)) <
          (permCoxeterSystem n).length u +
            ((permCoxeterSystem n).length ((permCoxeterSystem n).simple r) +
              (permCoxeterSystem n).length ((permCoxeterSystem n).wordProd ω)) := by
        simpa only [wordProd_cons, hadd_v] using h
      rw [show u * transposition r * (permCoxeterSystem n).wordProd ω =
          u * (permCoxeterSystem n).wordProd (r :: ω) by
          rw [wordProd_cons, permCoxeterSystem_simple, mul_assoc],
        ← permCoxeterSystem_simple, hu_add]; omega

private lemma prod_map_adjDividedDiff_eq_zero_of_lt_length (ω : List (Fin (n - 1))) :
    ∀ {f : MvPolynomial (Fin n) R},
      f.totalDegree < ω.length → ((ω.map (adjDividedDiff R)).prod) f = 0 := by
  induction ω using List.reverseRecOn with
  | nil => intro _ hf; exact absurd hf (Nat.not_lt_zero _)
  | append_singleton ω r ih =>
    intro f hf
    rw [List.length_append, List.length_singleton] at hf
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton,
      mul_apply_eq_comp]
    rcases eq_or_ne ω.length 0 with h0 | hpos
    · rw [h0] at hf
      rw [List.length_eq_zero_iff.mp h0, List.map_nil, List.prod_nil, one_apply_eq_self,
        adjDividedDiff_apply, totalDegree_eq_zero_iff_eq_C.mp (by omega : f.totalDegree = 0),
        swapDividedDiff_C]
    · have hdeg := totalDegree_swapDividedDiff_le (strand_ne_strandSucc r) f
      rw [adjDividedDiff_apply]; exact ih (by omega)

/-- Degree annihilation `∂_w(f) = 0` when `f.totalDegree < ℓ(w)`. -/
theorem permDividedDiff_eq_zero_of_totalDegree_lt {w : Equiv.Perm (Fin n)}
    {f : MvPolynomial (Fin n) R} (hf : f.totalDegree < (permCoxeterSystem n).length w) :
    permDividedDiff R w f = 0 := by
  obtain ⟨ω, hω, rfl⟩ := (permCoxeterSystem n).exists_isReduced w
  rw [permDividedDiff_wordProd hω]
  exact prod_map_adjDividedDiff_eq_zero_of_lt_length ω (hω.eq ▸ hf)


variable (R) in
/-- The Schubert–Demazure polynomial `𝔖_w = ∂_{w⁻¹ * w₀}(δ_n)` in `MvPolynomial (Fin n) R`. -/
noncomputable def schubertDemazurePoly {n : ℕ} (w : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin n) R :=
  permDividedDiff R (w⁻¹ * Fin.revPerm) (staircaseMonomial R n)

/-- Definitional unfolding of `PaperLib.MvPolynomial.schubertDemazurePoly`. -/
lemma schubertDemazurePoly_def {n : ℕ} (w : Equiv.Perm (Fin n)) :
    schubertDemazurePoly R w =
      permDividedDiff R (w⁻¹ * Fin.revPerm) (staircaseMonomial R n) := by rfl

private lemma prod_map_adjDividedDiff_mul_of_forall_rename_eq {n : ℕ}
    (ω : List (Fin (n - 1))) {g : MvPolynomial (Fin n) R}
    (hg : ∀ s ∈ ω, rename (transposition s) g = g) (h : MvPolynomial (Fin n) R) :
    ((ω.map (adjDividedDiff R)).prod) (g * h) = g * ((ω.map (adjDividedDiff R)).prod) h := by
  induction ω generalizing h with
  | nil => simp
  | cons r ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, mul_apply_eq_comp,
      ih (fun s hs ↦ hg s (List.mem_cons_of_mem r hs)) h, adjDividedDiff_apply,
      swapDividedDiff_mul_of_rename_swap_eq (strand_ne_strandSucc r)
        (transposition_eq_swap r ▸ hg r (List.mem_cons_self ..)), ← adjDividedDiff_apply]

private lemma rename_succ_prod_map_adjDividedDiff {m : ℕ} (ω : List (Fin (m + 1 - 1)))
    (f : MvPolynomial (Fin (m + 1)) R) :
    rename Fin.succ (((ω.map (adjDividedDiff (n := m + 1) R)).prod) f) =
      (((ω.map Fin.succ).map (adjDividedDiff (n := m + 2) R)).prod) (rename Fin.succ f) := by
  induction ω with
  | nil => simp
  | cons r ω ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp, List.map_cons, List.map_cons,
      List.prod_cons, mul_apply_eq_comp, ← ih]; symm; rw [adjDividedDiff_eq_iff]
    have hmul := congrArg (rename (Fin.succ : Fin (m + 1) → Fin (m + 2)))
      (mul_adjDividedDiff (n := m + 1) r (((ω.map (adjDividedDiff R)).prod) f))
    rw [map_mul, map_sub, map_sub, rename_X, rename_X, rename_rename] at hmul
    have htr : (Fin.succ ∘ transposition (n := m + 1) r : Fin (m + 1) → Fin (m + 2)) =
        transposition (n := m + 2) r.succ ∘ Fin.succ := funext fun _ ↦ Fin.ext <| by
      simp only [Function.comp_apply, Fin.val_succ, val_transposition_apply]; split_ifs <;> omega
    rwa [show (strand (n := m + 1) r).succ = strand (n := m + 2) r.succ from Fin.ext (by simp),
      show (strandSucc (n := m + 1) r).succ = strandSucc (n := m + 2) r.succ from
        Fin.ext (by simp), htr, ← rename_rename] at hmul

private lemma prod_reverse_finRange_X_zero_pow :
    ∀ m : ℕ, ((((List.finRange m).reverse.map (adjDividedDiff (n := m + 1) R)).prod)
      (X (0 : Fin (m + 1)) ^ m) : MvPolynomial (Fin (m + 1)) R) = 1
  | 0 => by simp
  | m + 1 => by
    rw [List.finRange_succ, List.reverse_cons, ← List.map_reverse, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, mul_apply_eq_comp]
    have hadj : adjDividedDiff (n := m + 2) R (0 : Fin (m + 1)) (X 0 ^ (m + 1)) =
        ∑ k ∈ Finset.range (m + 1),
          X (0 : Fin (m + 2)) ^ k * X (1 : Fin (m + 2)) ^ (m - k) := by
      have h := swapDividedDiff_X_pow (R := R)
        (hab := strand_ne_strandSucc (n := m + 2) (0 : Fin (m + 1))) (m + 1)
      rw [← adjDividedDiff_apply, show strand (n := m + 2) (0 : Fin (m + 1)) = 0 from
          Fin.ext (by simp),
        show strandSucc (n := m + 2) (0 : Fin (m + 1)) = 1 from Fin.ext (by simp)] at h
      exact h.trans (Finset.sum_congr rfl fun _ _ ↦ rfl)
    rw [hadj, map_sum, Finset.sum_range_succ', pow_zero, one_mul, Nat.sub_zero]
    have hhead : ((((List.finRange m).reverse.map Fin.succ).map
        (adjDividedDiff (n := m + 2) R)).prod) (X (1 : Fin (m + 2)) ^ m) = 1 := by
      rw [show (X (1 : Fin (m + 2)) ^ m : MvPolynomial (Fin (m + 2)) R) =
          rename Fin.succ (X (0 : Fin (m + 1)) ^ m) by rw [map_pow, rename_X]; rfl,
        ← rename_succ_prod_map_adjDividedDiff, prod_reverse_finRange_X_zero_pow m, map_one]
    rw [hhead, Finset.sum_eq_zero, zero_add]
    intro k hk; rw [Finset.mem_range] at hk
    have hfix0 : ∀ s ∈ (List.finRange m).reverse.map Fin.succ,
        rename (transposition s) (X (0 : Fin (m + 2)) ^ (k + 1) : MvPolynomial (Fin (m + 2)) R) =
          X 0 ^ (k + 1) := fun s hs ↦ by
      obtain ⟨r, -, rfl⟩ := List.mem_map.mp hs
      rw [map_pow, rename_X, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
        (intro he; have := congrArg Fin.val he; simp at this)
    rw [prod_map_adjDividedDiff_mul_of_forall_rename_eq _ hfix0]
    have hX : (X (1 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) R).totalDegree ≤ 1 := by
      simpa [X] using totalDegree_monomial_le (Finsupp.single (1 : Fin (m + 2)) 1) (1 : R)
    have hdeg := (totalDegree_pow (X (1 : Fin (m + 2)) : MvPolynomial (Fin (m + 2)) R)
      (m - (k + 1))).trans (Nat.mul_le_mul_left _ hX)
    rw [prod_map_adjDividedDiff_eq_zero_of_lt_length _
      (by simp only [List.length_map, List.length_reverse, List.length_finRange]; omega), mul_zero]

private lemma decomposeFin'Symm_zero_wordProd {m : ℕ} (ω : List (Fin m)) :
    Equiv.Perm.decomposeFin'Symm 0 ((permCoxeterSystem (m + 1)).wordProd ω) =
      (permCoxeterSystem (m + 2)).wordProd (ω.map Fin.succ) := by
  induction ω with
  | nil => ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩ <;> simp
  | cons r ω ih =>
    rw [wordProd_cons, List.map_cons, wordProd_cons, ← ih, permCoxeterSystem_simple,
      permCoxeterSystem_simple]
    ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
    · simp [Equiv.Perm.mul_apply, val_transposition_apply]
    · simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin'Symm_succ, Fin.zero_succAbove,
        Fin.val_succ, val_transposition_apply]; split_ifs <;> omega

private lemma length_inv_finRotate (m : ℕ) :
    (permCoxeterSystem (m + 2)).length (finRotate (m + 2))⁻¹ = m + 1 := by
  have h : (finRotate (m + 2))⁻¹ = Equiv.Perm.decomposeFin'Symm (Fin.last (m + 1)) 1 := by
    apply inv_eq_of_mul_eq_one_right; ext x
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
    · simp [Equiv.Perm.mul_apply]
    · simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin'Symm_succ, Fin.succAbove_last,
        Equiv.Perm.coe_one, id_eq, coe_finRotate, Fin.castSucc_ne_last, ↓reduceIte,
        Fin.val_castSucc, Fin.val_succ]
  rw [h, Equiv.Perm.permCoxeterSystem_length_decomposeFin'Symm, Fin.val_last,
    (permCoxeterSystem (m + 1)).length_one, add_zero]

private lemma revPerm_eq_inv_finRotate_mul (m : ℕ) :
    (Fin.revPerm : Equiv.Perm (Fin (m + 2))) =
      (finRotate (m + 2))⁻¹ * Equiv.Perm.decomposeFin'Symm 0 Fin.revPerm := by
  suffices h : finRotate (m + 2) * Fin.revPerm = Equiv.Perm.decomposeFin'Symm 0 Fin.revPerm by
    rw [← h, inv_mul_cancel_left]
  ext x; rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨j, rfl⟩
  · simp [Equiv.Perm.mul_apply, Fin.rev_zero]
  · simp only [Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin'Symm_succ, Fin.zero_succAbove,
      Fin.revPerm_apply, coe_finRotate, Fin.val_rev, Fin.val_succ]
    split_ifs with h
    · have hj := congrArg Fin.val h; simp only [Fin.val_rev, Fin.val_succ, Fin.val_last] at hj
      have := j.isLt; omega
    · have := j.isLt; omega

/-- Staircase normalization `permDividedDiff R Fin.revPerm (staircaseMonomial R n) = 1`. -/
@[simp, grind =] theorem permDividedDiff_revPerm_staircaseMonomial (n : ℕ) :
    permDividedDiff R (Fin.revPerm : Equiv.Perm (Fin n)) (staircaseMonomial R n) = 1 := by
  induction n with
  | zero =>
    rw [Subsingleton.elim (Fin.revPerm : Equiv.Perm (Fin 0)) 1, permDividedDiff_one,
      staircaseMonomial_zero, one_apply_eq_self]
  | succ n ih =>
    rcases n with _ | m
    · rw [Subsingleton.elim (Fin.revPerm : Equiv.Perm (Fin 1)) 1, permDividedDiff_one,
        staircaseMonomial_one, one_apply_eq_self]
    · set c : Equiv.Perm (Fin (m + 2)) := (finRotate (m + 2))⁻¹
      set w' : Equiv.Perm (Fin (m + 2)) :=
        Equiv.Perm.decomposeFin'Symm 0 (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
      have hc_len : (permCoxeterSystem (m + 2)).length c = m + 1 := length_inv_finRotate m
      have hw'_len : (permCoxeterSystem (m + 2)).length w' = (m + 1).choose 2 := by
        rw [Equiv.Perm.permCoxeterSystem_length_decomposeFin'Symm, Fin.val_zero, zero_add,
          permCoxeterSystem_length_revPerm]
      have hrev_len : (permCoxeterSystem (m + 2)).length (c * w') =
          (permCoxeterSystem (m + 2)).length c + (permCoxeterSystem (m + 2)).length w' := by
        rw [← revPerm_eq_inv_finRotate_mul m, permCoxeterSystem_length_revPerm, hc_len, hw'_len,
          Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [revPerm_eq_inv_finRotate_mul m, ← permDividedDiff_mul_of_length_add hrev_len,
        mul_apply_eq_comp]
      have hstair : staircaseMonomial R (m + 2) =
          X (0 : Fin (m + 2)) ^ (m + 1) * rename Fin.succ (staircaseMonomial R (m + 1)) := by
        rw [staircaseMonomial_def, staircaseMonomial_def, Fin.prod_univ_succ, Fin.val_zero,
          Nat.sub_zero, Nat.add_sub_cancel, map_prod]
        refine congrArg (X 0 ^ (m + 1) * ·) (Finset.prod_congr rfl fun j _ ↦ ?_)
        rw [map_pow, rename_X, Fin.val_succ]; congr 1; omega
      obtain ⟨ω, hω, hωprod⟩ :=
        (permCoxeterSystem (m + 1)).exists_isReduced (Fin.revPerm : Equiv.Perm (Fin (m + 1)))
      have hω'_prod : (permCoxeterSystem (m + 2)).wordProd (ω.map Fin.succ) = w' := by
        rw [← decomposeFin'Symm_zero_wordProd, ← hωprod]
      have hω'_red : (permCoxeterSystem (m + 2)).IsReduced (ω.map Fin.succ) := by
        rw [CoxeterSystem.IsReduced, hω'_prod, hw'_len, List.length_map, ← hω.eq, ← hωprod,
          permCoxeterSystem_length_revPerm]
      have hw'_eval : permDividedDiff R w' (staircaseMonomial R (m + 2)) =
          X (0 : Fin (m + 2)) ^ (m + 1) := by
        rw [← hω'_prod, permDividedDiff_wordProd hω'_red, hstair]
        have hfix0 : ∀ s ∈ ω.map Fin.succ,
            rename (transposition s) (X (0 : Fin (m + 2)) ^ (m + 1) :
              MvPolynomial (Fin (m + 2)) R) = X 0 ^ (m + 1) := fun s hs ↦ by
          obtain ⟨r, -, rfl⟩ := List.mem_map.mp hs
          rw [map_pow, rename_X, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
            (intro he; have := congrArg Fin.val he; simp at this)
        rw [prod_map_adjDividedDiff_mul_of_forall_rename_eq _ hfix0,
          ← rename_succ_prod_map_adjDividedDiff, ← permDividedDiff_wordProd hω, ← hωprod,
          ih, map_one, mul_one]
      have hc_word : (permCoxeterSystem (m + 2)).wordProd (List.finRange (m + 1)).reverse = c :=
        (wordProd_reverse _ _).trans
          (congrArg Inv.inv (permCoxeterSystem_wordProd_finRange (n := m + 2)))
      have hc_red : (permCoxeterSystem (m + 2)).IsReduced (List.finRange (m + 1)).reverse := by
        rw [CoxeterSystem.IsReduced, hc_word, hc_len, List.length_reverse, List.length_finRange]
      rw [hw'_eval, ← hc_word, permDividedDiff_wordProd hc_red]
      exact prod_reverse_finRange_X_zero_pow (m + 1)

/-- Staircase triangularity: for `ℓ(w) ≤ ℓ(u)`, `∂_u(𝔖_w) = if u = w then 1 else 0`. -/
theorem permDividedDiff_schubertDemazurePoly_of_length_le {n : ℕ} {u w : Equiv.Perm (Fin n)}
    (hlen : (permCoxeterSystem n).length w ≤ (permCoxeterSystem n).length u) :
    permDividedDiff R u (schubertDemazurePoly R w) = if u = w then 1 else 0 := by
  have hw0 := isLongest_permCoxeterSystem_revPerm n
  have hcomp_w : (permCoxeterSystem n).length (w⁻¹ * Fin.revPerm) +
      (permCoxeterSystem n).length w =
      (permCoxeterSystem n).length (Fin.revPerm : Equiv.Perm (Fin n)) := by
    have := hw0.length_mul_add_length w⁻¹; rwa [(permCoxeterSystem n).length_inv] at this
  split_ifs with huw
  · subst huw; rw [schubertDemazurePoly_def, ← mul_apply_eq_comp]
    have hadd : (permCoxeterSystem n).length (u * (u⁻¹ * Fin.revPerm)) =
        (permCoxeterSystem n).length u + (permCoxeterSystem n).length (u⁻¹ * Fin.revPerm) := by
      rw [mul_inv_cancel_left]; omega
    rw [permDividedDiff_mul_of_length_add hadd, mul_inv_cancel_left,
      permDividedDiff_revPerm_staircaseMonomial]
  · rw [schubertDemazurePoly_def, ← mul_apply_eq_comp]
    have hne_w0 : u * (w⁻¹ * Fin.revPerm) ≠ Fin.revPerm := fun heq ↦
      huw <| eq_of_mul_inv_eq_one <| by
        have hmul := congrArg (· * (Fin.revPerm : Equiv.Perm (Fin n))) heq
        simpa only [← mul_assoc, hw0.mul_mul_cancel_right, hw0.mul_self] using hmul
    have hsum := hw0.length_mul_add_length (u * (w⁻¹ * Fin.revPerm))
    have hne1 : u * (w⁻¹ * Fin.revPerm) * Fin.revPerm ≠ 1 := fun h1 ↦
      hne_w0 (hw0.inv_eq ▸ eq_inv_of_mul_eq_one_left h1)
    have hpos : 0 < (permCoxeterSystem n).length (u * (w⁻¹ * Fin.revPerm) * Fin.revPerm) :=
      Nat.pos_of_ne_zero fun h0 ↦ hne1 ((permCoxeterSystem n).length_eq_zero_iff.mp h0)
    rw [permDividedDiff_mul_eq_zero_of_length_lt (by omega), LinearMap.zero_apply]

/-- Left `MvPolynomial (Fin n) R`-linear independence of `(permDividedDiff R w)_w`. -/
theorem eq_zero_of_sum_lmul_comp_permDividedDiff_eq_zero {n : ℕ}
    {P : Equiv.Perm (Fin n) → MvPolynomial (Fin n) R}
    (hsum : (∑ w : Equiv.Perm (Fin n),
        Algebra.lmul R (MvPolynomial (Fin n) R) (P w) * permDividedDiff R w) = 0) :
    ∀ w : Equiv.Perm (Fin n), P w = 0 := by
  classical
  by_contra hnot; push Not at hnot
  let S : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter fun w ↦ P w ≠ 0
  obtain ⟨w, hw⟩ := hnot
  obtain ⟨w₀, hw₀S, hw₀min⟩ := Finset.exists_min_image S (permCoxeterSystem n).length
    ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩⟩
  have hw₀_ne : P w₀ ≠ 0 := (Finset.mem_filter.mp hw₀S).2
  have heval : (∑ u : Equiv.Perm (Fin n),
      P u * permDividedDiff R u (schubertDemazurePoly R w₀)) = 0 := by
    have h0 := LinearMap.congr_fun hsum (schubertDemazurePoly R w₀)
    rw [LinearMap.sum_apply, LinearMap.zero_apply] at h0
    exact (Finset.sum_congr rfl fun _ _ ↦ rfl).trans h0
  have hterm : ∀ u : Equiv.Perm (Fin n),
      P u * permDividedDiff R u (schubertDemazurePoly R w₀) = if u = w₀ then P w₀ else 0 :=
    fun u ↦ by
      by_cases hPu : P u = 0
      · split_ifs with huw₀ <;> [exact absurd (huw₀ ▸ hPu) hw₀_ne; rw [hPu, zero_mul]]
      · rw [permDividedDiff_schubertDemazurePoly_of_length_le
          (hw₀min u (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hPu⟩))]
        split_ifs with huw₀ <;> [exact huw₀ ▸ mul_one _; exact mul_zero _]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at heval
  exact hw₀_ne heval


/-- Concrete witness over `ℤ`: `adjDividedDiff ℤ 0 (X 0 ^ 2) ≠ 0` on `MvPolynomial (Fin 2) ℤ`. -/
theorem adjDividedDiff_int_X_zero_sq_ne_zero :
    adjDividedDiff ℤ (0 : Fin (2 - 1)) (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) ≠ 0 := by
  have heval : adjDividedDiff ℤ (0 : Fin (2 - 1)) (X 0 ^ 2 : MvPolynomial (Fin 2) ℤ) =
      X 0 + X 1 := by
    rw [adjDividedDiff_eq_iff, transposition_eq_swap,
      show strand (n := 2) 0 = 0 from Fin.ext (by simp),
      show strandSucc (n := 2) 0 = 1 from Fin.ext (by simp),
      map_pow, rename_X, Equiv.swap_apply_left]; ring
  rw [heval]; intro h0; have h1 := congrArg (eval fun _ ↦ (1 : ℤ)) h0; simp at h1

/-- Concrete witness over `ℤ`: `adjDividedDiff ℤ 0` and `adjDividedDiff ℤ 1` do not commute. -/
theorem adjDividedDiff_int_zero_one_not_comm :
    adjDividedDiff ℤ (0 : Fin (3 - 1)) * adjDividedDiff ℤ (1 : Fin (3 - 1)) ≠
      adjDividedDiff ℤ (1 : Fin (3 - 1)) * adjDividedDiff ℤ (0 : Fin (3 - 1)) := by
  intro hcomm
  have heval : adjDividedDiff ℤ (0 : Fin 2)
      (adjDividedDiff ℤ (1 : Fin 2) (X 0 * X 1 ^ 2 : MvPolynomial (Fin 3) ℤ)) =
      adjDividedDiff ℤ (1 : Fin 2)
        (adjDividedDiff ℤ (0 : Fin 2) (X 0 * X 1 ^ 2 : MvPolynomial (Fin 3) ℤ)) :=
    LinearMap.congr_fun hcomm (X 0 * X 1 ^ 2)
  have hs : strand (n := 3) 0 = 0 ∧ strandSucc (n := 3) 0 = 1 ∧
      strand (n := 3) 1 = 1 ∧ strandSucc (n := 3) 1 = 2 :=
    ⟨Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp), Fin.ext (by simp)⟩
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  have h1 : adjDividedDiff ℤ (1 : Fin 2) (X 0 * X 1 ^ 2 : MvPolynomial (Fin 3) ℤ) =
      X 0 * (X 1 + X 2) := by
    rw [adjDividedDiff_eq_iff, transposition_eq_swap, hs.2.2.1, hs.2.2.2, map_mul, map_pow,
      rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]; ring
  have h2 : adjDividedDiff ℤ (0 : Fin 2) (X 0 * (X 1 + X 2) : MvPolynomial (Fin 3) ℤ) = X 2 := by
    rw [adjDividedDiff_eq_iff, transposition_eq_swap, hs.1, hs.2.1, map_mul, map_add, rename_X,
      rename_X, rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne h20 h21]; ring
  have h3 : adjDividedDiff ℤ (0 : Fin 2) (X 0 * X 1 ^ 2 : MvPolynomial (Fin 3) ℤ) =
      -X 0 * X 1 := by
    rw [adjDividedDiff_eq_iff, transposition_eq_swap, hs.1, hs.2.1, map_mul, map_pow, rename_X,
      rename_X, Equiv.swap_apply_left, Equiv.swap_apply_right]; ring
  have h4 : adjDividedDiff ℤ (1 : Fin 2) (-X 0 * X 1 : MvPolynomial (Fin 3) ℤ) = -X 0 := by
    rw [adjDividedDiff_eq_iff, transposition_eq_swap, hs.2.2.1, hs.2.2.2, map_mul, map_neg,
      rename_X, rename_X, Equiv.swap_apply_of_ne_of_ne h01 h02, Equiv.swap_apply_left]; ring
  rw [h1, h2, h3, h4] at heval
  have hev := congrArg (eval ![1, 0, 1]) heval; simp at hev

end FinOperators

end PaperLib.MvPolynomial

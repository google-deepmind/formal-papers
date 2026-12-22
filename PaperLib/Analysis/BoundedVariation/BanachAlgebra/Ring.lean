module

public import PaperLib.Analysis.BoundedVariation.BanachAlgebra.Basic
public import Mathlib.Analysis.Normed.Algebra.Basic

import TauCeti.Topology.EMetricSpace.BoundedVariation

/-!
# Pointwise Bounded-Variation Banach Algebras and Wiener–BV Inversion

This module equips `BoundedVariationFun α A` with its exact-constant Banach-algebra structure
(`‖f * g‖ ≤ ‖f‖ * ‖g‖`, `NormedRing`, `NormedCommRing`, `NormOneClass`, `NormedAlgebra ℝ`), proves
the unbundled Leibniz product and unit-inverse variation bounds, establishes the Wiener–BV unit
characterization over general normed rings and normed division rings, and provides explicit
non-constant positive and unbounded-inverse negative unit witnesses.

## Main declarations

* `eVariationOn_mul_le_of_norm_le`, `eVariationOn_units_inv_le`, `BoundedVariationOn.units_inv`:
  unbundled Leibniz product and pointwise unit-inverse variation bounds in seminormed rings.
* `BoundedVariationFun.eVariationOn_mul_le`, `BoundedVariationFun.variation_mul_le`,
  `BoundedVariationFun.norm_mul_le`, `BoundedVariationFun.instNormedRing`,
  `BoundedVariationFun.instNormedCommRing`, `BoundedVariationFun.instNormOneClass`,
  `BoundedVariationFun.instNormedAlgebra`, `BoundedVariationFun.evalRingHom`: exact-constant
  Banach-algebra structure on `BoundedVariationFun α A`.
* `BoundedVariationFun.unitOfPointwise`, `BoundedVariationFun.norm_inv_unitOfPointwise_le`,
  `BoundedVariationFun.isUnit_iff`, `BoundedVariationFun.isUnit_iff_exists_pos_le_norm`:
  Wiener–BV unit characterizations over normed rings and normed division rings.
* `BoundedVariationFun.shiftedInvOneAddSqBV`, `BoundedVariationFun.isUnit_shiftedInvOneAddSqBV`,
  `BoundedVariationFun.expNegIciBV`, `BoundedVariationFun.not_isUnit_expNegIciBV`: explicit
  non-constant unit witness on `ℝ` and pointwise-invertible non-unit witness on `[0, ∞)`.

## References

* Souvick Bera, Daniel J. Nordman, Soutir Bandyopadhyay, *Frequency Domain Resampling for
  Gridded Spatial Data*, arXiv:2504.19337 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

noncomputable section

open Set
open scoped ENNReal

/-! ### Algebraic variation estimates on `BoundedVariationOn` -/

section UnbundledVariation

variable {α : Type*} [LinearOrder α]

/-- Leibniz product bound for `eVariationOn` in any seminormed ring `A` (without commutativity or
algebra assumptions): if `‖f x‖ ≤ C` and `‖g x‖ ≤ D` on `s` (`0 ≤ C`, `0 ≤ D`), then
`eVariationOn (f * g) s ≤ ENNReal.ofReal C * eVariationOn g s +
ENNReal.ofReal D * eVariationOn f s`. -/
theorem eVariationOn_mul_le_of_norm_le {A : Type*} [SeminormedRing A] {f g : α → A} {s : Set α}
    {C D : ℝ} (hC0 : 0 ≤ C) (hD0 : 0 ≤ D) (hf : ∀ x ∈ s, ‖f x‖ ≤ C)
    (hg : ∀ x ∈ s, ‖g x‖ ≤ D) :
    eVariationOn (f * g) s ≤
      ENNReal.ofReal C * eVariationOn g s + ENNReal.ofReal D * eVariationOn f s := by
  refine iSup_le fun ⟨n, u, hu, hus⟩ ↦ ?_
  calc
    ∑ i ∈ Finset.range n, edist ((f * g) (u (i + 1))) ((f * g) (u i)) ≤
        ∑ i ∈ Finset.range n, (ENNReal.ofReal C * edist (g (u (i + 1))) (g (u i)) +
          ENNReal.ofReal D * edist (f (u (i + 1))) (f (u i))) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hdecomp : f (u (i + 1)) * g (u (i + 1)) - f (u i) * g (u i) =
          f (u (i + 1)) * (g (u (i + 1)) - g (u i)) + (f (u (i + 1)) - f (u i)) * g (u i) := by
        rw [mul_sub, sub_mul, sub_add_sub_cancel]
      have hnorm : dist ((f * g) (u (i + 1))) ((f * g) (u i)) ≤
          C * dist (g (u (i + 1))) (g (u i)) + D * dist (f (u (i + 1))) (f (u i)) := by
        rw [Pi.mul_apply, Pi.mul_apply, dist_eq_norm, dist_eq_norm, dist_eq_norm, hdecomp]
        refine ((norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))).trans ?_
        refine add_le_add (mul_le_mul_of_nonneg_right (hf _ (hus _)) (norm_nonneg _)) ?_
        rw [mul_comm D]; exact mul_le_mul_of_nonneg_left (hg _ (hus _)) (norm_nonneg _)
      rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_mul hC0, ← ENNReal.ofReal_mul hD0,
        ← ENNReal.ofReal_add (mul_nonneg hC0 dist_nonneg) (mul_nonneg hD0 dist_nonneg)]
      exact ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal C * (∑ i ∈ Finset.range n, edist (g (u (i + 1))) (g (u i))) +
          ENNReal.ofReal D * (∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ ENNReal.ofReal C * eVariationOn g s + ENNReal.ofReal D * eVariationOn f s := by
      gcongr <;> exact eVariationOn.sum_le hu hus

private lemma units_inv_sub_units_inv {R : Type*} [Ring R] {a b : R} {ux uy : Rˣ}
    (hx : (ux : R) = a) (hy : (uy : R) = b) :
    (↑uy⁻¹ : R) - (↑ux⁻¹ : R) = -((↑uy⁻¹ : R) * (b - a) * (↑ux⁻¹ : R)) := by
  rw [← hx, ← hy, mul_sub, sub_mul, Units.inv_mul, one_mul, mul_assoc, Units.mul_inv, mul_one,
    neg_sub]

/-- Quantitative variation estimate for pointwise inverses of unit-valued maps into a unital
seminormed ring `A`: if `(u x : A) = f x` and `‖(↑(u x)⁻¹ : A)‖ ≤ M` for all `x ∈ s`, then
`eVariationOn (fun x ↦ (↑(u x)⁻¹ : A)) s ≤ ENNReal.ofReal (M ^ 2) * eVariationOn f s`. -/
theorem eVariationOn_units_inv_le {A : Type*} [SeminormedRing A] {f : α → A} {s : Set α}
    {u : α → Aˣ} {M : ℝ} (hu : ∀ x ∈ s, (u x : A) = f x)
    (hM : ∀ x ∈ s, ‖(↑(u x)⁻¹ : A)‖ ≤ M) :
    eVariationOn (fun x ↦ (↑(u x)⁻¹ : A)) s ≤ ENNReal.ofReal (M ^ 2) * eVariationOn f s := by
  refine iSup_le fun ⟨n, p, hp_mono, hp_mem⟩ ↦ ?_
  calc
    ∑ i ∈ Finset.range n, edist (↑(u (p (i + 1)))⁻¹ : A) (↑(u (p i))⁻¹ : A) ≤
        ∑ i ∈ Finset.range n, ENNReal.ofReal (M ^ 2) * edist (f (p (i + 1))) (f (p i)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hx : p i ∈ s := hp_mem i
      have hy : p (i + 1) ∈ s := hp_mem (i + 1)
      have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM _ hx)
      have hdist : dist (↑(u (p (i + 1)))⁻¹ : A) (↑(u (p i))⁻¹ : A) ≤
          M ^ 2 * dist (f (p (i + 1))) (f (p i)) := by
        rw [dist_eq_norm, dist_eq_norm, units_inv_sub_units_inv (hu _ hx) (hu _ hy), norm_neg]
        refine ((norm_mul_le _ _).trans
          (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))).trans ?_
        refine (mul_le_mul (mul_le_mul_of_nonneg_right (hM _ hy) (norm_nonneg _)) (hM _ hx)
          (norm_nonneg _) (mul_nonneg hM0 (norm_nonneg _))).trans_eq ?_
        ring
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_mul (sq_nonneg M)]
      exact ENNReal.ofReal_le_ofReal hdist
    _ = ENNReal.ofReal (M ^ 2) * ∑ i ∈ Finset.range n, edist (f (p (i + 1))) (f (p i)) := by
      rw [Finset.mul_sum]
    _ ≤ ENNReal.ofReal (M ^ 2) * eVariationOn f s := by
      gcongr; exact eVariationOn.sum_le hp_mono hp_mem

/-- Pointwise inverses of unit-valued bounded-variation maps with uniformly bounded inverse norms
have bounded variation on `s`. -/
theorem BoundedVariationOn.units_inv {A : Type*} [SeminormedRing A] {f : α → A} {s : Set α}
    (hf : BoundedVariationOn f s) {u : α → Aˣ} {M : ℝ} (hu : ∀ x ∈ s, (u x : A) = f x)
    (hM : ∀ x ∈ s, ‖(↑(u x)⁻¹ : A)‖ ≤ M) :
    BoundedVariationOn (fun x ↦ (↑(u x)⁻¹ : A)) s :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf)
    (eVariationOn_units_inv_le hu hM)

end UnbundledVariation

/-! ### Exact-constant Banach algebra structure and Wiener–BV unit characterization -/

namespace BoundedVariationFun

section NormedRing

variable {α A : Type*} [LinearOrder α] [NormedRing A]

/-- Product variation estimate in `BoundedVariationFun α A` for any normed ring `A`:
`eVariationOn (f * g) Set.univ ≤ ENNReal.ofReal f.supNorm * eVariationOn g Set.univ +
ENNReal.ofReal g.supNorm * eVariationOn f Set.univ`. -/
theorem eVariationOn_mul_le (f g : BoundedVariationFun α A) :
    eVariationOn (⇑f * ⇑g) univ ≤
      ENNReal.ofReal f.supNorm * eVariationOn g univ +
        ENNReal.ofReal g.supNorm * eVariationOn f univ :=
  eVariationOn_mul_le_of_norm_le f.supNorm_nonneg g.supNorm_nonneg
    (fun x _ ↦ f.norm_apply_le_supNorm x) (fun x _ ↦ g.norm_apply_le_supNorm x)

/-- Pointwise multiplication on `BoundedVariationFun α A`. -/
instance instMul : Mul (BoundedVariationFun α A) where
  mul f g := ⟨(⇑f * ⇑g : α → A), by
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top g.boundedVariationOn,
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.boundedVariationOn⟩) (eVariationOn_mul_le f g)⟩

/-- Multiplicative identity `const 1` on `BoundedVariationFun α A`. -/
instance instOne : One (BoundedVariationFun α A) := ⟨const 1⟩

/-- Natural-number cast on `BoundedVariationFun α A`. -/
instance instNatCast : NatCast (BoundedVariationFun α A) := ⟨fun n ↦ const (n : A)⟩

/-- Integer cast on `BoundedVariationFun α A`. -/
instance instIntCast : IntCast (BoundedVariationFun α A) := ⟨fun n ↦ const (n : A)⟩

/-- Natural-number power on `BoundedVariationFun α A`. -/
instance instNatPow : Pow (BoundedVariationFun α A) ℕ := ⟨fun f n ↦ npowRec n f⟩

@[simp, grind =] theorem mul_apply (f g : BoundedVariationFun α A) (x : α) :
    (f * g) x = f x * g x := (rfl)

@[simp, grind =] theorem one_apply (x : α) : (1 : BoundedVariationFun α A) x = 1 := (rfl)

@[simp, grind =] theorem natCast_apply (n : ℕ) (x : α) :
    (n : BoundedVariationFun α A) x = n := (rfl)

@[simp, grind =] theorem intCast_apply (n : ℤ) (x : α) :
    (n : BoundedVariationFun α A) x = n := (rfl)

/-- Function coercion distributes over multiplication on `BoundedVariationFun α A`. -/
theorem coe_mul (f g : BoundedVariationFun α A) : ⇑(f * g) = ⇑f * ⇑g := (rfl)

/-- Function coercion of `1 : BoundedVariationFun α A` is `1`. -/
theorem coe_one : ((1 : BoundedVariationFun α A) : α → A) = 1 := (rfl)

/-- Function coercion commutes with natural-number casts into `BoundedVariationFun α A`. -/
theorem coe_natCast (n : ℕ) : ((n : BoundedVariationFun α A) : α → A) = n := (rfl)

/-- Function coercion commutes with integer casts into `BoundedVariationFun α A`. -/
theorem coe_intCast (n : ℤ) : ((n : BoundedVariationFun α A) : α → A) = n := (rfl)

@[simp, grind =] theorem pow_apply (f : BoundedVariationFun α A) (n : ℕ) (x : α) :
    (f ^ n) x = f x ^ n := by
  induction n with
  | zero => change (1 : BoundedVariationFun α A) x = f x ^ 0; rw [one_apply, pow_zero]
  | succ k ih => change (f ^ k * f) x = f x ^ (k + 1); rw [mul_apply, ih, pow_succ]

/-- Function coercion commutes with natural-number powers on `BoundedVariationFun α A`. -/
theorem coe_pow (f : BoundedVariationFun α A) (n : ℕ) : ⇑(f ^ n) = ⇑f ^ n := funext (pow_apply f n)

@[simp, grind =] theorem const_one : const (α := α) (1 : A) = 1 := (rfl)

@[simp, grind =] theorem const_mul (a b : A) : const (α := α) (a * b) = const a * const b :=
  ext fun _ ↦ rfl

/-- Pointwise unital ring structure on `BoundedVariationFun α A`. -/
instance instRing : Ring (BoundedVariationFun α A) :=
  DFunLike.coe_injective.ring _ coe_zero coe_one coe_add coe_mul coe_neg coe_sub
    (fun n f ↦ coe_nsmul n f) (fun n f ↦ coe_zsmul n f) coe_pow coe_natCast coe_intCast

/-- Submultiplicativity of `supNorm` on `BoundedVariationFun α A`. -/
theorem supNorm_mul_le (f g : BoundedVariationFun α A) :
    (f * g).supNorm ≤ f.supNorm * g.supNorm :=
  (supNorm_le_iff (mul_nonneg f.supNorm_nonneg g.supNorm_nonneg)).mpr fun x ↦
    (norm_mul_le (f x) (g x)).trans (mul_le_mul (f.norm_apply_le_supNorm x)
      (g.norm_apply_le_supNorm x) (norm_nonneg _) f.supNorm_nonneg)

/-- Leibniz product bound for real-valued `variation` on `BoundedVariationFun α A`. -/
theorem variation_mul_le (f g : BoundedVariationFun α A) :
    (f * g).variation ≤ f.supNorm * g.variation + g.supNorm * f.variation := by
  have h1 : ENNReal.ofReal f.supNorm * eVariationOn g univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top g.boundedVariationOn
  have h2 : ENNReal.ofReal g.supNorm * eVariationOn f univ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.boundedVariationOn
  have htr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1, h2⟩) (eVariationOn_mul_le f g)
  rwa [ENNReal.toReal_add h1 h2, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal f.supNorm_nonneg, ENNReal.toReal_ofReal g.supNorm_nonneg] at htr

/-- Exact submultiplicativity `‖f * g‖ ≤ ‖f‖ * ‖g‖` on `BoundedVariationFun α A` without any
multiplicative constant loss. -/
theorem norm_mul_le (f g : BoundedVariationFun α A) : ‖f * g‖ ≤ ‖f‖ * ‖g‖ := by
  rw [norm_def, norm_def, norm_def]
  nlinarith [supNorm_mul_le f g, variation_mul_le f g, f.variation_nonneg, g.variation_nonneg]

/-- `BoundedVariationFun α A` is a unital normed ring under `‖f‖ = f.supNorm + f.variation`. -/
instance instNormedRing : NormedRing (BoundedVariationFun α A) where
  __ := instRing
  __ := instNormedAddCommGroup
  norm_mul_le := norm_mul_le

/-- On a nonempty domain, `BoundedVariationFun α A` inherits `‖1‖ = 1` from `A`. -/
instance instNormOneClass [Nonempty α] [NormOneClass A] :
    NormOneClass (BoundedVariationFun α A) where
  norm_one := by rw [← const_one, norm_const, norm_one]

/-- Pointwise evaluation at `x : α` as a ring homomorphism `BoundedVariationFun α A →+* A`. -/
def evalRingHom (x : α) : BoundedVariationFun α A →+* A where
  toFun f := f x
  map_one' := one_apply x
  map_mul' f g := mul_apply f g x
  map_zero' := zero_apply x
  map_add' f g := add_apply f g x

@[simp, grind =] theorem evalRingHom_apply (x : α) (f : BoundedVariationFun α A) :
    evalRingHom x f = f x := (rfl)

/-- Evaluating a unit of `BoundedVariationFun α A` at any point `x : α` yields a unit in `A`. -/
theorem isUnit_apply {f : BoundedVariationFun α A} (hf : IsUnit f) (x : α) : IsUnit (f x) :=
  hf.map (evalRingHom x)

/-- Pointwise evaluation of the inverse of a unit in `BoundedVariationFun α A` agrees with
`Ring.inverse` in `A`. -/
@[simp, grind =] theorem val_inv_apply (U : (BoundedVariationFun α A)ˣ) (x : α) :
    (↑U⁻¹ : BoundedVariationFun α A) x = Ring.inverse ((U : BoundedVariationFun α A) x) := by
  let ux : Aˣ := Units.map (evalRingHom x).toMonoidHom U
  have hval : (ux : A) = (U : BoundedVariationFun α A) x := rfl
  have hinv : (↑ux⁻¹ : A) = (↑U⁻¹ : BoundedVariationFun α A) x := rfl
  rw [← hval, Ring.inverse_unit, hinv]

/-- For a unit `f : BoundedVariationFun α A`, `Ring.inverse f` evaluates pointwise to
`Ring.inverse (f x)`. -/
theorem ringInverse_apply {f : BoundedVariationFun α A} (hf : IsUnit f) (x : α) :
    Ring.inverse f x = Ring.inverse (f x) := by
  obtain ⟨U, rfl⟩ := hf; rw [Ring.inverse_unit, val_inv_apply]

/-- Explicit Wiener–BV unit constructor on `BoundedVariationFun α A` from pointwise units
`u : α → Aˣ` with `(u x : A) = f x` and uniformly bounded inverses `‖(↑(u x)⁻¹ : A)‖ ≤ M`. -/
def unitOfPointwise (f : BoundedVariationFun α A) (u : α → Aˣ) {M : ℝ}
    (hu : ∀ x, (u x : A) = f x) (hM : ∀ x, ‖(↑(u x)⁻¹ : A)‖ ≤ M) :
    (BoundedVariationFun α A)ˣ where
  val := f
  inv := ⟨fun x ↦ (↑(u x)⁻¹ : A), by
    exact f.boundedVariationOn.units_inv (fun x _ ↦ hu x) (fun x _ ↦ hM x)⟩
  val_inv := ext fun x ↦ by change f x * (↑(u x)⁻¹ : A) = 1; rw [← hu x, Units.mul_inv]
  inv_val := ext fun x ↦ by change (↑(u x)⁻¹ : A) * f x = 1; rw [← hu x, Units.inv_mul]

@[simp, grind =] theorem val_unitOfPointwise (f : BoundedVariationFun α A) (u : α → Aˣ) {M : ℝ}
    (hu : ∀ x, (u x : A) = f x) (hM : ∀ x, ‖(↑(u x)⁻¹ : A)‖ ≤ M) :
    (unitOfPointwise f u hu hM : BoundedVariationFun α A) = f := (rfl)

/-- Pointwise evaluation of `(unitOfPointwise f u hu hM)⁻¹` at `x` equals `(u x)⁻¹`. -/
theorem val_inv_unitOfPointwise_apply (f : BoundedVariationFun α A) (u : α → Aˣ)
    {M : ℝ} (hu : ∀ x, (u x : A) = f x) (hM : ∀ x, ‖(↑(u x)⁻¹ : A)‖ ≤ M) (x : α) :
    (↑(unitOfPointwise f u hu hM)⁻¹ : BoundedVariationFun α A) x = (↑(u x)⁻¹ : A) := (rfl)

/-- Quantitative norm bound `‖u⁻¹‖ ≤ M + M ^ 2 * f.variation` on `(unitOfPointwise f u hu hM)⁻¹`. -/
theorem norm_inv_unitOfPointwise_le (f : BoundedVariationFun α A) (u : α → Aˣ) {M : ℝ}
    (hM0 : 0 ≤ M) (hu : ∀ x, (u x : A) = f x) (hM : ∀ x, ‖(↑(u x)⁻¹ : A)‖ ≤ M) :
    ‖(↑(unitOfPointwise f u hu hM)⁻¹ : BoundedVariationFun α A)‖ ≤ M + M ^ 2 * f.variation := by
  rw [norm_def]
  have hsup : (↑(unitOfPointwise f u hu hM)⁻¹ : BoundedVariationFun α A).supNorm ≤ M :=
    (supNorm_le_iff hM0).mpr hM
  have hvar : (↑(unitOfPointwise f u hu hM)⁻¹ : BoundedVariationFun α A).variation ≤
      M ^ 2 * f.variation := by
    have htr := ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top f.boundedVariationOn)
      (eVariationOn_units_inv_le (s := univ) (fun x _ ↦ hu x) (fun x _ ↦ hM x))
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg M)] at htr
  exact add_le_add hsup hvar

/-- **Wiener–BV Unit Characterization**: `f : BoundedVariationFun α A` is a two-sided unit iff it
admits pointwise units `u : α → Aˣ` with `(u x : A) = f x` and uniformly bounded inverse norms. -/
theorem isUnit_iff {f : BoundedVariationFun α A} :
    IsUnit f ↔ ∃ (u : α → Aˣ) (M : ℝ), (∀ x, (u x : A) = f x) ∧ ∀ x, ‖(↑(u x)⁻¹ : A)‖ ≤ M := by
  refine ⟨?_, fun ⟨u, M, hu, hM⟩ ↦ (unitOfPointwise f u hu hM).isUnit⟩
  rintro ⟨U, rfl⟩
  exact ⟨fun x ↦ Units.map (evalRingHom x).toMonoidHom U,
    (↑U⁻¹ : BoundedVariationFun α A).supNorm, fun _ ↦ rfl,
    fun x ↦ (↑U⁻¹ : BoundedVariationFun α A).norm_apply_le_supNorm x⟩

end NormedRing

section NormedCommRing

variable {α A : Type*} [LinearOrder α] [NormedCommRing A]

/-- Commutative ring structure on `BoundedVariationFun α A` when `A` is commutative. -/
instance instCommRing : CommRing (BoundedVariationFun α A) where
  __ := instRing
  mul_comm f g := ext fun x ↦ mul_comm (f x) (g x)

/-- Commutative normed ring structure on `BoundedVariationFun α A`. -/
instance instNormedCommRing : NormedCommRing (BoundedVariationFun α A) where
  __ := instNormedRing
  mul_comm := instCommRing.mul_comm

end NormedCommRing

section NormedAlgebra

variable {α A : Type*} [LinearOrder α] [NormedRing A] [NormedAlgebra ℝ A]

/-- Real algebra structure on `BoundedVariationFun α A` via constant scalar functions. -/
instance instAlgebra : Algebra ℝ (BoundedVariationFun α A) where
  algebraMap := RingHom.comp
    { toFun := const, map_one' := const_one, map_mul' := const_mul,
      map_zero' := const_zero, map_add' := const_add }
    (algebraMap ℝ A)
  commutes' c f := ext fun x ↦ Algebra.commutes c (f x)
  smul_def' c f := ext fun x ↦ Algebra.smul_def c (f x)

@[simp, grind =] theorem algebraMap_apply (c : ℝ) (x : α) :
    algebraMap ℝ (BoundedVariationFun α A) c x = algebraMap ℝ A c := (rfl)

/-- `BoundedVariationFun α A` is a real normed algebra (Banach algebra when `A` is complete). -/
instance instNormedAlgebra : NormedAlgebra ℝ (BoundedVariationFun α A) where
  __ := instAlgebra
  norm_smul_le c f := by rw [norm_def, norm_def, supNorm_smul, variation_smul, mul_add]

end NormedAlgebra

section NormedDivisionRing

variable {α D : Type*} [LinearOrder α] [NormedDivisionRing D]

/-- Over any normed division ring `D`, `f : BoundedVariationFun α D` is a unit iff `‖f x‖` is
uniformly bounded away from zero (`∃ δ > 0, ∀ x, δ ≤ ‖f x‖`). -/
theorem isUnit_iff_exists_pos_le_norm {f : BoundedVariationFun α D} :
    IsUnit f ↔ ∃ δ > 0, ∀ x, δ ≤ ‖f x‖ := by
  rw [isUnit_iff]; constructor
  · rintro ⟨u, M, hu, hM⟩
    let B : ℝ := max M 0 + 1
    have hB : 0 < B := by positivity
    refine ⟨B⁻¹, inv_pos.mpr hB, fun x ↦ ?_⟩
    have hfx_ne : f x ≠ 0 := hu x ▸ Units.ne_zero (u x)
    have hinv_eq : (↑(u x)⁻¹ : D) = (f x)⁻¹ :=
      mul_left_cancel₀ hfx_ne (by rw [mul_inv_cancel₀ hfx_ne, ← hu x, Units.mul_inv])
    have hinv_le : ‖f x‖⁻¹ ≤ B := by
      rw [← norm_inv, ← hinv_eq]
      exact (hM x).trans ((le_max_left M 0).trans (le_add_of_nonneg_right zero_le_one))
    exact inv_le_of_inv_le₀ (norm_pos_iff.mpr hfx_ne) hinv_le
  · rintro ⟨δ, hδ, hle⟩
    have hne : ∀ x, f x ≠ 0 := fun x ↦ norm_pos_iff.mp (hδ.trans_le (hle x))
    refine ⟨fun x ↦ Units.mk0 (f x) (hne x), δ⁻¹, fun _ ↦ rfl, fun x ↦ ?_⟩
    rw [Units.val_inv_eq_inv_val, Units.val_mk0, norm_inv]; exact inv_anti₀ hδ (hle x)

end NormedDivisionRing

/-! ### Explicit positive and negative unit witnesses -/

section UnitWitnesses

private lemma boundedVariationOn_invOneAddSq :
    BoundedVariationOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) univ := by
  have hpos : ∀ x : ℝ, 0 < 1 + x ^ 2 := fun x ↦ by positivity
  have hmono_left : MonotoneOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Iic 0) := fun x hx y hy hxy ↦ by
    have : y ^ 2 ≤ x ^ 2 := by nlinarith [mem_Iic.mp hx, mem_Iic.mp hy]
    exact inv_anti₀ (hpos y) (by linarith)
  have hmono_right : MonotoneOn (-(fun x : ℝ ↦ (1 + x ^ 2)⁻¹)) (Ici 0) := fun x hx y hy hxy ↦ by
    have : x ^ 2 ≤ y ^ 2 := by nlinarith [mem_Ici.mp hx, mem_Ici.mp hy]
    exact neg_le_neg (inv_anti₀ (hpos x) (by linarith))
  have hbv_left : BoundedVariationOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Iic 0) :=
    hmono_left.boundedVariationOn (C := 1) fun x _ ↦ by
      rw [abs_of_pos (inv_pos.mpr (hpos x))]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
  have hbv_right : BoundedVariationOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Ici 0) := by
    have hneg := hmono_right.boundedVariationOn (C := 1) fun x _ ↦ by
      rw [Pi.neg_apply, abs_neg, abs_of_pos (inv_pos.mpr (hpos x))]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])
    rwa [BoundedVariationOn, eVariationOn.neg] at hneg
  rw [BoundedVariationOn, ← Iic_union_Ici (a := (0 : ℝ)),
    eVariationOn.union _ ⟨mem_Iic.mpr le_rfl, fun _ hx ↦ hx⟩ ⟨mem_Ici.mpr le_rfl, fun _ hx ↦ hx⟩]
  exact ENNReal.add_ne_top.mpr ⟨hbv_left, hbv_right⟩

/-- Explicit non-constant invertible profile `x ↦ 1 + (1 + x ^ 2)⁻¹` in
`BoundedVariationFun ℝ ℝ`. -/
def shiftedInvOneAddSqBV : BoundedVariationFun ℝ ℝ :=
  1 + ⟨fun x : ℝ ↦ (1 + x ^ 2)⁻¹, by exact boundedVariationOn_invOneAddSq⟩

@[simp, grind =] theorem shiftedInvOneAddSqBV_apply (x : ℝ) :
    shiftedInvOneAddSqBV x = 1 + (1 + x ^ 2)⁻¹ := (rfl)

/-- `shiftedInvOneAddSqBV` is genuinely non-constant (`f 0 = 2 ≠ 3 / 2 = f 1`). -/
theorem shiftedInvOneAddSqBV_zero_ne_one :
    shiftedInvOneAddSqBV 0 ≠ shiftedInvOneAddSqBV 1 := by
  rw [shiftedInvOneAddSqBV_apply, shiftedInvOneAddSqBV_apply]; norm_num

/-- `shiftedInvOneAddSqBV` is a unit in the Banach algebra `BoundedVariationFun ℝ ℝ`. -/
theorem isUnit_shiftedInvOneAddSqBV : IsUnit shiftedInvOneAddSqBV := by
  refine isUnit_iff_exists_pos_le_norm.mpr ⟨1, zero_lt_one, fun x ↦ ?_⟩
  rw [shiftedInvOneAddSqBV_apply]
  have hpos : 0 ≤ (1 + x ^ 2)⁻¹ := by positivity
  rw [Real.norm_of_nonneg (by linarith)]; linarith

private lemma boundedVariationOn_expNegIci :
    BoundedVariationOn (fun x : Ici (0 : ℝ) ↦ Real.exp (-(x : ℝ))) univ := by
  have hmono : MonotoneOn (-(fun x : Ici (0 : ℝ) ↦ Real.exp (-(x : ℝ)))) univ :=
    fun x _ y _ hxy ↦ neg_le_neg (Real.exp_le_exp.mpr (neg_le_neg hxy))
  have hbv := hmono.boundedVariationOn (C := 1) fun x _ ↦ by
    rw [Pi.neg_apply, abs_neg, abs_of_pos (Real.exp_pos _)]
    simpa only [neg_zero, Real.exp_zero] using Real.exp_le_exp.mpr (neg_nonpos.mpr x.property)
  rwa [BoundedVariationOn, eVariationOn.neg] at hbv

/-- Decaying exponential `x ↦ Real.exp (-x)` on `Set.Ici (0 : ℝ)`, witnessing that pointwise
invertibility without a uniform inverse bound fails to give a unit in `BoundedVariationFun`. -/
def expNegIciBV : BoundedVariationFun (Ici (0 : ℝ)) ℝ :=
  ⟨fun x ↦ Real.exp (-(x : ℝ)), by exact boundedVariationOn_expNegIci⟩

@[simp, grind =] theorem expNegIciBV_apply (x : Ici (0 : ℝ)) :
    expNegIciBV x = Real.exp (-(x : ℝ)) := (rfl)

/-- Every pointwise evaluation `expNegIciBV x` (`x ∈ [0, ∞)`) is a unit in `ℝ`. -/
theorem isUnit_expNegIciBV_apply (x : Ici (0 : ℝ)) : IsUnit (expNegIciBV x) :=
  isUnit_iff_ne_zero.mpr (Real.exp_ne_zero _)

/-- `expNegIciBV` is not a unit in `BoundedVariationFun (Set.Ici (0 : ℝ)) ℝ` since `Real.exp` is
unbounded on `[0, ∞)`. -/
theorem not_isUnit_expNegIciBV : ¬ IsUnit expNegIciBV := by
  rw [isUnit_iff_exists_pos_le_norm]; rintro ⟨δ, hδ, hle⟩
  have hx₀ := hle ⟨δ⁻¹, (inv_pos.mpr hδ).le⟩
  rw [expNegIciBV_apply, Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_neg,
    le_inv_comm₀ hδ (Real.exp_pos _)] at hx₀
  linarith [Real.add_one_le_exp δ⁻¹]

end UnitWitnesses

end BoundedVariationFun

end

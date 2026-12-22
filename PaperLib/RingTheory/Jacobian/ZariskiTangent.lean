module

public import Mathlib.RingTheory.Ideal.Cotangent
public import TauCeti.RingTheory.MvPolynomial.Ideal
public import TauCeti.RingTheory.MvPolynomial.Jacobian.Basic
public import TauCeti.Topology.Algebra.MvPolynomial.ZeroLocus

import TauCeti.RingTheory.MvPolynomial.LineRestriction

/-!
# Affine Zariski Tangent Spaces, Point Derivations, and Taylor Expansions

For a multivariate polynomial family `g : τ → MvPolynomial σ R` and an affine point `x : σ → R`,
`TauCeti.jacobiMatrixAt g x` is the `τ × σ` Jacobian matrix with `(j, i)`-entry
`eval x (pderiv i (g j))`, and `TauCeti.affineZeroLocus g` is the common vanishing locus of `g`.
This module defines the ideal affine zero locus `Ideal.affineZeroLocus I` bridged to
`TauCeti.affineZeroLocus` and `MvPolynomial.zeroLocus`, the point vanishing ideal
`MvPolynomial.pointVanishingIdeal x`, the affine Zariski tangent subspace
`MvPolynomial.zariskiTangentSubspace g x = LinearMap.ker (TauCeti.jacobiMatrixAt g x).mulVecLin`,
the first-order Taylor polynomial `MvPolynomial.firstOrderTaylor x f` and its congruence modulo
`(pointVanishingIdeal x) ^ 2`, directional derivatives `MvPolynomial.directionalDerivAt x v`,
pointed Leibniz derivations `MvPolynomial.IsPointDerivationAt x D`, canonical `R`-linear
equivalences with point derivations and with the cotangent dual
`Module.Dual R (pointVanishingIdeal x).Cotangent`, and the univariate Taylor line restriction
`MvPolynomial.taylorLinePoly x v f` characterizing tangent vectors modulo `Polynomial.X ^ 2`.

## Main declarations

- `Ideal.affineZeroLocus`, `Ideal.affineZeroLocus_span_range_eq`,
  `Ideal.affineZeroLocus_eq_zeroLocus`: ideal affine zero locus in `σ → R` bridged to
  `TauCeti.affineZeroLocus` and `MvPolynomial.zeroLocus`.
- `MvPolynomial.pointVanishingIdeal`, `MvPolynomial.pointVanishingIdeal_eq_span_X_sub_C`,
  `MvPolynomial.isMaximal_pointVanishingIdeal`: point vanishing ideal `RingHom.ker (eval x)`,
  coordinate-shift generation, and maximality over a field.
- `MvPolynomial.zariskiTangentSubspace`, `MvPolynomial.mem_zariskiTangentSubspace_iff_snd_aeval`:
  affine Zariski tangent subspace `LinearMap.ker (TauCeti.jacobiMatrixAt g x).mulVecLin` and its
  dual-number characterization over `TrivSqZeroExt R R`.
- `MvPolynomial.firstOrderTaylor`, `MvPolynomial.sub_firstOrderTaylor_mem_pointVanishingIdeal_sq`:
  first-order multivariate Taylor polynomial at `x` and remainder membership in `𝔪_x ^ 2`.
- `MvPolynomial.directionalDerivAt`, `MvPolynomial.IsPointDerivationAt`,
  `MvPolynomial.pointDerivationSubmodule`, `MvPolynomial.tangentPointDerivationSubmodule`:
  directional derivative functional over commutative semirings and point derivations at `x`.
- `MvPolynomial.pointDerivationEquiv`, `MvPolynomial.zariskiTangentPointDerivationEquiv`,
  `MvPolynomial.pointCotangentDualEquiv`: canonical `R`-linear equivalences between `σ → R` /
  `zariskiTangentSubspace g x`, point derivations, and
  `Module.Dual R (pointVanishingIdeal x).Cotangent`.
- `MvPolynomial.taylorLinePoly`, `MvPolynomial.dvd_X_sq_taylorLinePoly_sub`,
  `MvPolynomial.mem_zariskiTangentSubspace_iff_forall_dvd_X_sq_taylorLinePoly`: univariate Taylor
  line restriction `f(x + t v)` and the `X ^ 2`-divisibility tangent criterion.
- `MvPolynomial.not_isPointDerivationAt_eval_zero_linearMap`,
  `MvPolynomial.ne_zero_directionalDerivAt_zero_single`: concrete positive and negative point
  derivation witnesses on `MvPolynomial (Fin 2) ℚ`.
-/

@[expose] public section

section ZeroLocusAndPointIdeal

open MvPolynomial

variable {σ τ R k : Type*}

namespace Ideal

section CommSemiring

variable [CommSemiring R]

/-- The affine zero locus in `σ → R` of an ideal `I ≤ MvPolynomial σ R`, consisting of all points
`x : σ → R` at which every polynomial `f ∈ I` evaluates to `0`. -/
def affineZeroLocus (I : Ideal (MvPolynomial σ R)) : Set (σ → R) :=
  {x | ∀ f ∈ I, eval x f = 0}

/-- Defining set-comprehension equation for `Ideal.affineZeroLocus`. -/
theorem affineZeroLocus_def (I : Ideal (MvPolynomial σ R)) :
    affineZeroLocus I = {x | ∀ f ∈ I, eval x f = 0} :=
  rfl

/-- A point `x : σ → R` belongs to `Ideal.affineZeroLocus I` if and only if every `f ∈ I` vanishes
at `x`. -/
@[simp, grind =]
theorem mem_affineZeroLocus_iff {I : Ideal (MvPolynomial σ R)} {x : σ → R} :
    x ∈ affineZeroLocus I ↔ ∀ f ∈ I, eval x f = 0 :=
  Iff.rfl

/-- The affine zero locus of the zero ideal `⊥` is the entire affine space `Set.univ`. -/
@[simp]
theorem affineZeroLocus_bot :
    affineZeroLocus (⊥ : Ideal (MvPolynomial σ R)) = Set.univ := by
  ext x
  simp

/-- Over a nontrivial commutative semiring, the affine zero locus of `⊤` is empty. -/
@[simp]
theorem affineZeroLocus_top [Nontrivial R] :
    affineZeroLocus (⊤ : Ideal (MvPolynomial σ R)) = ∅ := by
  ext x
  simp only [mem_affineZeroLocus_iff, Submodule.mem_top, forall_true_left, Set.mem_empty_iff_false,
    iff_false, not_forall]
  exact ⟨1, by simp⟩

/-- `Ideal.affineZeroLocus` reverses ideal inclusion. -/
theorem affineZeroLocus_antitone :
    Antitone (affineZeroLocus : Ideal (MvPolynomial σ R) → Set (σ → R)) :=
  fun _ _ hIJ _ hx f hf ↦ hx f (hIJ hf)

/-- The affine zero locus of `Ideal.span s` is the set of common zeros of elements of `s`. -/
theorem affineZeroLocus_span (s : Set (MvPolynomial σ R)) :
    affineZeroLocus (Ideal.span s) = {x | ∀ f ∈ s, eval x f = 0} := by
  ext x
  refine ⟨fun hx f hf ↦ hx f (Ideal.subset_span hf), fun hx f hf ↦ ?_⟩
  induction hf using Submodule.span_induction with
  | mem p hp => exact hx p hp
  | zero => simp
  | add p q _ _ ihp ihq => simp [ihp, ihq]
  | smul c p _ ihp => simp [smul_eq_mul, ihp]

/-- The ideal affine zero locus of the ideal generated by a family `g : τ → MvPolynomial σ R`
agrees identically with `TauCeti.affineZeroLocus g`. -/
@[simp, grind =]
theorem affineZeroLocus_span_range_eq (g : τ → MvPolynomial σ R) :
    affineZeroLocus (Ideal.span (Set.range g)) = TauCeti.affineZeroLocus g := by
  ext x
  rw [affineZeroLocus_span]
  simp [TauCeti.mem_affineZeroLocus]

/-- A point `x : σ → R` belongs to `Ideal.affineZeroLocus (Ideal.span (Set.range g))` if and only
if `eval x (g j) = 0` for every `j : τ`. -/
@[grind =]
theorem mem_affineZeroLocus_span_range_iff {g : τ → MvPolynomial σ R} {x : σ → R} :
    x ∈ affineZeroLocus (Ideal.span (Set.range g)) ↔ ∀ j : τ, eval x (g j) = 0 := by
  rw [affineZeroLocus_span_range_eq, TauCeti.mem_affineZeroLocus]

end CommSemiring

/-- Over a field `k`, `Ideal.affineZeroLocus I` coincides with `MvPolynomial.zeroLocus k I`. -/
theorem affineZeroLocus_eq_zeroLocus [Field k] (I : Ideal (MvPolynomial σ k)) :
    affineZeroLocus I = MvPolynomial.zeroLocus k I := by
  ext x
  simp [MvPolynomial.mem_zeroLocus_iff, aeval_eq_eval]

end Ideal

namespace MvPolynomial

section CommSemiring

variable [CommSemiring R]

/-- The point vanishing ideal `𝔪_x = RingHom.ker (eval x)` in `MvPolynomial σ R`, consisting of all
polynomials that evaluate to `0` at `x : σ → R`. -/
noncomputable def pointVanishingIdeal (x : σ → R) : Ideal (MvPolynomial σ R) :=
  RingHom.ker (eval x)

/-- Defining equation for `MvPolynomial.pointVanishingIdeal` as `RingHom.ker (eval x)`. -/
theorem pointVanishingIdeal_def (x : σ → R) :
    pointVanishingIdeal x = RingHom.ker (eval x) :=
  rfl

/-- A polynomial `f : MvPolynomial σ R` belongs to `pointVanishingIdeal x` if and only if
`eval x f = 0`. -/
@[simp, grind =]
theorem mem_pointVanishingIdeal_iff {x : σ → R} {f : MvPolynomial σ R} :
    f ∈ pointVanishingIdeal x ↔ eval x f = 0 :=
  Iff.rfl

/-- An ideal `I ≤ MvPolynomial σ R` is contained in `pointVanishingIdeal x` if and only if
`x ∈ Ideal.affineZeroLocus I`. -/
theorem le_pointVanishingIdeal_iff_mem_affineZeroLocus
    {I : Ideal (MvPolynomial σ R)} {x : σ → R} :
    I ≤ pointVanishingIdeal x ↔ x ∈ Ideal.affineZeroLocus I :=
  Iff.rfl

end CommSemiring

section CommRing

variable [CommRing R]

/-- Every shifted coordinate generator `X i - C (x i)` belongs to `pointVanishingIdeal x`. -/
theorem X_sub_C_mem_pointVanishingIdeal (x : σ → R) (i : σ) :
    X i - C (x i) ∈ pointVanishingIdeal x := by
  simp

/-- Centering any polynomial `f` by its value `C (eval x f)` yields an element of
`pointVanishingIdeal x`. -/
theorem sub_C_eval_mem_pointVanishingIdeal (x : σ → R) (f : MvPolynomial σ R) :
    f - C (eval x f) ∈ pointVanishingIdeal x := by
  simp

/-- Over a commutative ring `R`, the point vanishing ideal `pointVanishingIdeal x` is generated by
the linear coordinate shifts `X i - C (x i)`. -/
theorem pointVanishingIdeal_eq_span_X_sub_C (x : σ → R) :
    pointVanishingIdeal x = Ideal.span (Set.range fun i : σ ↦ X i - C (x i)) :=
  ker_eval x

end CommRing

/-- Over a field `k`, the point vanishing ideal `pointVanishingIdeal x` is a maximal ideal. -/
theorem isMaximal_pointVanishingIdeal [Field k] (x : σ → k) :
    (pointVanishingIdeal x).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨by simp, fun J f hJ hfx hfJ ↦ ?_⟩
  rw [mem_pointVanishingIdeal_iff] at hfx
  have hmem : 1 - C (eval x f)⁻¹ * f ∈ pointVanishingIdeal x := by
    simp [inv_mul_cancel₀ hfx]
  have h1 : (1 : MvPolynomial σ k) = (1 - C (eval x f)⁻¹ * f) + C (eval x f)⁻¹ * f := by ring
  exact h1 ▸ J.add_mem (hJ hmem) (J.mul_mem_left _ hfJ)

end MvPolynomial

end ZeroLocusAndPointIdeal

section ZariskiTangentAndTaylor

open MvPolynomial Matrix

variable {σ τ R : Type*}

namespace MvPolynomial

section ZariskiTangent

variable [CommSemiring R] [Fintype σ]

/-- The affine Zariski tangent subspace `T_x(V(g)) ≤ (σ → R)` of a polynomial family
`g : τ → MvPolynomial σ R` at `x : σ → R`, defined as the kernel of
`(TauCeti.jacobiMatrixAt g x).mulVecLin`. -/
noncomputable def zariskiTangentSubspace
    (g : τ → MvPolynomial σ R) (x : σ → R) : Submodule R (σ → R) :=
  LinearMap.ker (TauCeti.jacobiMatrixAt g x).mulVecLin

/-- Defining equation for `MvPolynomial.zariskiTangentSubspace` as the kernel of
`(TauCeti.jacobiMatrixAt g x).mulVecLin`. -/
theorem zariskiTangentSubspace_def (g : τ → MvPolynomial σ R) (x : σ → R) :
    zariskiTangentSubspace g x = LinearMap.ker (TauCeti.jacobiMatrixAt g x).mulVecLin :=
  rfl

/-- A vector `v : σ → R` belongs to `zariskiTangentSubspace g x` if and only if
`(TauCeti.jacobiMatrixAt g x).mulVec v = 0`. -/
@[simp, grind =]
theorem mem_zariskiTangentSubspace_iff
    {g : τ → MvPolynomial σ R} {x v : σ → R} :
    v ∈ zariskiTangentSubspace g x ↔ (TauCeti.jacobiMatrixAt g x).mulVec v = 0 :=
  Iff.rfl

/-- Dual-number characterization of `zariskiTangentSubspace g x`: `v` lies in the Zariski tangent
subspace at `x` if and only if the `ε`-component of `g j` evaluated at `x + ε v` in
`TrivSqZeroExt R R` vanishes for every `j : τ`. -/
theorem mem_zariskiTangentSubspace_iff_snd_aeval
    {g : τ → MvPolynomial σ R} {x v : σ → R} :
    v ∈ zariskiTangentSubspace g x ↔
      ∀ j : τ,
        (aeval (fun i ↦ TrivSqZeroExt.inl (x i) + TrivSqZeroExt.inr (v i) :
          σ → TrivSqZeroExt R R) (g j)).snd = 0 := by
  rw [mem_zariskiTangentSubspace_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Pi.zero_apply, TauCeti.jacobiMatrixAt_mulVec_apply_eq_snd_aeval]

end ZariskiTangent

section FirstOrderTaylor

variable [CommRing R] [Fintype σ]

/-- The first-order Taylor polynomial of `f : MvPolynomial σ R` at `x : σ → R`:
`C (eval x f) + ∑ i, C (eval x (pderiv i f)) * (X i - C (x i))`. -/
noncomputable def firstOrderTaylor (x : σ → R) (f : MvPolynomial σ R) : MvPolynomial σ R :=
  C (eval x f) + ∑ i : σ, C (eval x (pderiv i f)) * (X i - C (x i))

/-- Defining sum expansion for `MvPolynomial.firstOrderTaylor`. -/
theorem firstOrderTaylor_def (x : σ → R) (f : MvPolynomial σ R) :
    firstOrderTaylor x f = C (eval x f) + ∑ i : σ, C (eval x (pderiv i f)) * (X i - C (x i)) :=
  rfl

/-- The first-order Taylor polynomial of a constant polynomial `C c` is `C c`. -/
@[simp, grind =]
theorem firstOrderTaylor_C (x : σ → R) (c : R) :
    firstOrderTaylor x (C c) = C c := by
  simp [firstOrderTaylor_def]

/-- The first-order Taylor polynomial of `0` is `0`. -/
@[simp]
theorem firstOrderTaylor_zero (x : σ → R) :
    firstOrderTaylor x 0 = 0 := by
  simpa using firstOrderTaylor_C x 0

/-- The first-order Taylor polynomial of `1` is `1`. -/
@[simp]
theorem firstOrderTaylor_one (x : σ → R) :
    firstOrderTaylor x 1 = 1 := by
  simpa using firstOrderTaylor_C x 1

/-- The first-order Taylor polynomial of a coordinate indeterminate `X j` is `X j`. -/
@[simp, grind =]
theorem firstOrderTaylor_X (x : σ → R) (j : σ) :
    firstOrderTaylor x (X j) = X j := by
  classical
  rw [firstOrderTaylor_def, eval_X, Finset.sum_eq_single j]
  · simp only [pderiv_X, Pi.single_eq_same, map_one, one_mul]
    ring
  · intro i _ hij
    simp [pderiv_X, Pi.single_eq_of_ne hij.symm]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- `MvPolynomial.firstOrderTaylor` preserves addition. -/
theorem firstOrderTaylor_add (x : σ → R) (f h : MvPolynomial σ R) :
    firstOrderTaylor x (f + h) = firstOrderTaylor x f + firstOrderTaylor x h := by
  simp only [firstOrderTaylor_def, map_add, Finset.sum_add_distrib, add_mul]
  ring

/-- `MvPolynomial.firstOrderTaylor` preserves negation. -/
theorem firstOrderTaylor_neg (x : σ → R) (f : MvPolynomial σ R) :
    firstOrderTaylor x (-f) = -firstOrderTaylor x f := by
  simp only [firstOrderTaylor_def, map_neg, neg_mul, Finset.sum_neg_distrib]
  ring

/-- `MvPolynomial.firstOrderTaylor` preserves subtraction. -/
theorem firstOrderTaylor_sub (x : σ → R) (f h : MvPolynomial σ R) :
    firstOrderTaylor x (f - h) = firstOrderTaylor x f - firstOrderTaylor x h := by
  rw [sub_eq_add_neg, firstOrderTaylor_add, firstOrderTaylor_neg, ← sub_eq_add_neg]

/-- Product identity for `MvPolynomial.firstOrderTaylor`:
`T₁(x, f * h) = C (f(x)) * T₁(x, h) + C (h(x)) * T₁(x, f) - C (f(x) * h(x))`. -/
theorem firstOrderTaylor_mul (x : σ → R) (f h : MvPolynomial σ R) :
    firstOrderTaylor x (f * h) =
      C (eval x f) * firstOrderTaylor x h + C (eval x h) * firstOrderTaylor x f -
        C (eval x f * eval x h) := by
  have hsum :
      ∑ i : σ, C (eval x (pderiv i (f * h))) * (X i - C (x i)) =
        C (eval x f) * ∑ i : σ, C (eval x (pderiv i h)) * (X i - C (x i)) +
          C (eval x h) * ∑ i : σ, C (eval x (pderiv i f)) * (X i - C (x i)) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib, pderiv_mul, map_add, map_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp only [firstOrderTaylor_def, hsum, map_mul]
  ring

/-- Evaluating `firstOrderTaylor x f` at `x` recovers `eval x f`. -/
@[simp, grind =]
theorem eval_firstOrderTaylor (x : σ → R) (f : MvPolynomial σ R) :
    eval x (firstOrderTaylor x f) = eval x f := by
  simp [firstOrderTaylor_def]

/-- Differentiating `firstOrderTaylor x f` with respect to `j` gives the constant polynomial
`C (eval x (pderiv j f))`. -/
@[simp, grind =]
theorem pderiv_firstOrderTaylor (j : σ) (x : σ → R) (f : MvPolynomial σ R) :
    pderiv j (firstOrderTaylor x f) = C (eval x (pderiv j f)) := by
  classical
  rw [firstOrderTaylor_def, map_add, pderiv_C, zero_add, map_sum, Finset.sum_eq_single j]
  · simp [pderiv_X]
  · intro i _ hij
    simp [pderiv_X, Pi.single_eq_of_ne hij]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- First-order Taylor congruence modulo `𝔪_x ^ 2`: for all `f : MvPolynomial σ R` and `x : σ → R`,
the remainder `f - firstOrderTaylor x f` belongs to `(pointVanishingIdeal x) ^ 2`. -/
theorem sub_firstOrderTaylor_mem_pointVanishingIdeal_sq (x : σ → R) (f : MvPolynomial σ R) :
    f - firstOrderTaylor x f ∈ (pointVanishingIdeal x) ^ 2 := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq =>
    have heq : p + q - firstOrderTaylor x (p + q) =
        (p - firstOrderTaylor x p) + (q - firstOrderTaylor x q) := by
      rw [firstOrderTaylor_add]
      ring
    exact heq ▸ Submodule.add_mem _ ihp ihq
  | mul_X p j ihp =>
    have heq :
        p * X j - firstOrderTaylor x (p * X j) =
          C (x j) * (p - firstOrderTaylor x p) + (p - C (eval x p)) * (X j - C (x j)) := by
      rw [firstOrderTaylor_mul, firstOrderTaylor_X, eval_X, map_mul]
      ring
    have hprod : (p - C (eval x p)) * (X j - C (x j)) ∈ (pointVanishingIdeal x) ^ 2 := by
      rw [sq]
      exact Submodule.mul_mem_mul (sub_C_eval_mem_pointVanishingIdeal x p)
        (X_sub_C_mem_pointVanishingIdeal x j)
    exact heq ▸ Submodule.add_mem _ (Ideal.mul_mem_left _ _ ihp) hprod

end FirstOrderTaylor

end MvPolynomial

end ZariskiTangentAndTaylor

section DirectionalDerivAndPointDerivations

open MvPolynomial Matrix

variable {σ τ R : Type*}

namespace MvPolynomial

section DirectionalDerivSemiring

variable [CommSemiring R] [Fintype σ]

/-- The directional derivative functional `D_{x, v} : MvPolynomial σ R →ₗ[R] R` at `x : σ → R`
along `v : σ → R`, sending `f` to `∑ i, v i * eval x (pderiv i f)`. -/
noncomputable def directionalDerivAt (x v : σ → R) : MvPolynomial σ R →ₗ[R] R where
  toFun f := ∑ i : σ, v i * eval x (pderiv i f)
  map_add' f h := by simp only [map_add, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [smul_eq_C_mul, pderiv_C_mul, map_mul, eval_C, smul_eq_mul, RingHom.id_apply,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Defining equation for `MvPolynomial.directionalDerivAt`. -/
theorem directionalDerivAt_def (x v : σ → R) :
    ⇑(directionalDerivAt x v) = fun f ↦ ∑ i : σ, v i * eval x (pderiv i f) :=
  rfl

/-- Pointwise evaluation formula for `MvPolynomial.directionalDerivAt`. -/
@[grind =]
theorem directionalDerivAt_apply (x v : σ → R) (f : MvPolynomial σ R) :
    directionalDerivAt x v f = ∑ i : σ, v i * eval x (pderiv i f) :=
  rfl

/-- The directional derivative along the zero direction vector `0 : σ → R` is the zero functional.
-/
@[simp]
theorem directionalDerivAt_zero (x : σ → R) :
    directionalDerivAt x (0 : σ → R) = 0 :=
  LinearMap.ext fun _ ↦ by simp [directionalDerivAt_apply]

/-- `directionalDerivAt x v` is additive in the direction vector `v`. -/
theorem directionalDerivAt_add_left (x u w : σ → R) :
    directionalDerivAt x (u + w) = directionalDerivAt x u + directionalDerivAt x w :=
  LinearMap.ext fun f ↦ by
    simp only [directionalDerivAt_apply, Pi.add_apply, add_mul, Finset.sum_add_distrib,
      LinearMap.add_apply]

/-- `directionalDerivAt x v` commutes with `R`-scalar multiplication in the direction vector `v`. -/
theorem directionalDerivAt_smul_left (x : σ → R) (c : R) (v : σ → R) :
    directionalDerivAt x (c • v) = c • directionalDerivAt x v :=
  LinearMap.ext fun f ↦ by
    simp only [directionalDerivAt_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
      LinearMap.smul_apply]

/-- Every directional derivative vanishes on constant polynomials `C c`. -/
@[simp]
theorem directionalDerivAt_C (x v : σ → R) (c : R) :
    directionalDerivAt x v (C c) = 0 := by
  simp [directionalDerivAt_apply]

/-- Evaluating `directionalDerivAt x v` on the indeterminate `X j` returns `v j`. -/
@[simp]
theorem directionalDerivAt_X (x v : σ → R) (j : σ) :
    directionalDerivAt x v (X j) = v j := by
  classical
  simp only [directionalDerivAt_apply, pderiv_X]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Pi.single_eq_of_ne hij.symm]
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

/-- Pointed Leibniz product rule for `MvPolynomial.directionalDerivAt`:
`D_{x, v}(f * h) = f(x) * D_{x, v}(h) + h(x) * D_{x, v}(f)`. -/
theorem directionalDerivAt_mul (x v : σ → R) (f h : MvPolynomial σ R) :
    directionalDerivAt x v (f * h) =
      eval x f * directionalDerivAt x v h + eval x h * directionalDerivAt x v f := by
  simp only [directionalDerivAt_apply, pderiv_mul, map_add, map_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every directional derivative at `x` vanishes identically on `(pointVanishingIdeal x) ^ 2`. -/
theorem directionalDerivAt_eq_zero_of_mem_pointVanishingIdeal_sq
    (x v : σ → R) {f : MvPolynomial σ R} (hf : f ∈ (pointVanishingIdeal x) ^ 2) :
    directionalDerivAt x v f = 0 := by
  rw [sq] at hf
  refine Submodule.mul_induction_on hf (fun p hp q hq ↦ ?_) (fun p q hp hq ↦ ?_)
  · rw [directionalDerivAt_mul, mem_pointVanishingIdeal_iff.mp hp,
      mem_pointVanishingIdeal_iff.mp hq, zero_mul, zero_mul, add_zero]
  · rw [map_add, hp, hq, add_zero]

/-- For any polynomial family `g : τ → MvPolynomial σ R`, evaluating `directionalDerivAt x v` on
`g j` equals the `j`-th coordinate of `(TauCeti.jacobiMatrixAt g x).mulVec v`. -/
theorem directionalDerivAt_eq_mulVec_jacobiMatrixAt
    (g : τ → MvPolynomial σ R) (x v : σ → R) (j : τ) :
    directionalDerivAt x v (g j) = (TauCeti.jacobiMatrixAt g x).mulVec v j := by
  simp only [directionalDerivAt_apply, mulVec, dotProduct, TauCeti.jacobiMatrixAt_apply, mul_comm]

/-- If `x ∈ TauCeti.affineZeroLocus g` and `v ∈ zariskiTangentSubspace g x`, then
`directionalDerivAt x v` vanishes on every polynomial in `Ideal.span (Set.range g)`. -/
theorem directionalDerivAt_eq_zero_of_mem_span_range
    {g : τ → MvPolynomial σ R} {x v : σ → R}
    (hx : x ∈ TauCeti.affineZeroLocus g) (hv : v ∈ zariskiTangentSubspace g x)
    {f : MvPolynomial σ R} (hf : f ∈ Ideal.span (Set.range g)) :
    directionalDerivAt x v f = 0 := by
  have hx' : x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g)) := by
    rwa [Ideal.affineZeroLocus_span_range_eq]
  rw [mem_zariskiTangentSubspace_iff] at hv
  induction hf using Submodule.span_induction with
  | mem p hp =>
    rcases hp with ⟨j, rfl⟩
    rw [directionalDerivAt_eq_mulVec_jacobiMatrixAt, hv, Pi.zero_apply]
  | zero => simp
  | add p q _ _ ihp ihq => rw [map_add, ihp, ihq, add_zero]
  | smul c p hp ihp =>
    rw [smul_eq_mul, directionalDerivAt_mul, ihp, hx' p hp, mul_zero, zero_mul, add_zero]

end DirectionalDerivSemiring

section DirectionalDerivRing

variable [CommRing R] [Fintype σ]

/-- Evaluating `directionalDerivAt x v` on `X j - C (x j)` recovers `v j`. -/
theorem directionalDerivAt_X_sub_C (x v : σ → R) (j : σ) :
    directionalDerivAt x v (X j - C (x j)) = v j := by
  rw [map_sub, directionalDerivAt_X, directionalDerivAt_C, sub_zero]

/-- Applying `directionalDerivAt x v` to `firstOrderTaylor x f` agrees with
`directionalDerivAt x v f`. -/
@[simp]
theorem directionalDerivAt_firstOrderTaylor (x v : σ → R) (f : MvPolynomial σ R) :
    directionalDerivAt x v (firstOrderTaylor x f) = directionalDerivAt x v f := by
  simp [directionalDerivAt_apply]

end DirectionalDerivRing

section PointDerivationsSemiring

variable [CommSemiring R]

/-- An `R`-linear functional `D : MvPolynomial σ R →ₗ[R] R` is a *point derivation* at `x : σ → R`
if it satisfies the pointed Leibniz rule `D (f * h) = eval x f * D h + eval x h * D f` for all
`f, h : MvPolynomial σ R`. -/
def IsPointDerivationAt (x : σ → R) (D : MvPolynomial σ R →ₗ[R] R) : Prop :=
  ∀ f h : MvPolynomial σ R, D (f * h) = eval x f * D h + eval x h * D f

/-- Characterization of `MvPolynomial.IsPointDerivationAt` via the pointed Leibniz rule at `x`. -/
@[simp, grind =]
theorem isPointDerivationAt_iff {x : σ → R} {D : MvPolynomial σ R →ₗ[R] R} :
    IsPointDerivationAt x D ↔
      ∀ f h : MvPolynomial σ R, D (f * h) = eval x f * D h + eval x h * D f :=
  Iff.rfl

/-- Every directional derivative `directionalDerivAt x v` is a point derivation at `x`. -/
theorem isPointDerivationAt_directionalDerivAt [Fintype σ] (x v : σ → R) :
    IsPointDerivationAt x (directionalDerivAt x v) :=
  directionalDerivAt_mul x v

/-- Any point derivation at `x` vanishes identically on `(pointVanishingIdeal x) ^ 2`. -/
theorem IsPointDerivationAt.eq_zero_of_mem_pointVanishingIdeal_sq
    {x : σ → R} {D : MvPolynomial σ R →ₗ[R] R} (hD : IsPointDerivationAt x D)
    {f : MvPolynomial σ R} (hf : f ∈ (pointVanishingIdeal x) ^ 2) :
    D f = 0 := by
  rw [sq] at hf
  refine Submodule.mul_induction_on hf (fun p hp q hq ↦ ?_) (fun p q hp hq ↦ ?_)
  · rw [hD p q, mem_pointVanishingIdeal_iff.mp hp, mem_pointVanishingIdeal_iff.mp hq,
      zero_mul, zero_mul, add_zero]
  · rw [map_add, hp, hq, add_zero]

/-- The `R`-submodule of all point derivations at `x : σ → R` inside `MvPolynomial σ R →ₗ[R] R`. -/
def pointDerivationSubmodule (x : σ → R) : Submodule R (MvPolynomial σ R →ₗ[R] R) where
  carrier := {D | IsPointDerivationAt x D}
  add_mem' {D₁ D₂} h₁ h₂ f h := by
    simp only [LinearMap.add_apply, h₁ f h, h₂ f h]
    ring
  zero_mem' _ _ := by simp
  smul_mem' c {D} hD f h := by
    simp only [LinearMap.smul_apply, smul_eq_mul, hD f h]
    ring

/-- Membership in `MvPolynomial.pointDerivationSubmodule x` is equivalent to
`MvPolynomial.IsPointDerivationAt x`. -/
@[simp, grind =]
theorem mem_pointDerivationSubmodule_iff {x : σ → R} {D : MvPolynomial σ R →ₗ[R] R} :
    D ∈ pointDerivationSubmodule x ↔ IsPointDerivationAt x D :=
  Iff.rfl

/-- The `R`-submodule of point derivations at `x : σ → R` that annihilate every polynomial `g j` of
`g : τ → MvPolynomial σ R`. -/
def tangentPointDerivationSubmodule
    (g : τ → MvPolynomial σ R) (x : σ → R) : Submodule R (MvPolynomial σ R →ₗ[R] R) where
  carrier := {D | IsPointDerivationAt x D ∧ ∀ j : τ, D (g j) = 0}
  add_mem' {D₁ D₂} h₁ h₂ :=
    ⟨(pointDerivationSubmodule x).add_mem h₁.1 h₂.1, fun j ↦ by simp [h₁.2 j, h₂.2 j]⟩
  zero_mem' := ⟨(pointDerivationSubmodule x).zero_mem, fun _ ↦ rfl⟩
  smul_mem' c {D} hD :=
    ⟨(pointDerivationSubmodule x).smul_mem c hD.1, fun j ↦ by simp [hD.2 j]⟩

/-- Membership characterization for `MvPolynomial.tangentPointDerivationSubmodule`. -/
@[simp, grind =]
theorem mem_tangentPointDerivationSubmodule_iff
    {g : τ → MvPolynomial σ R} {x : σ → R} {D : MvPolynomial σ R →ₗ[R] R} :
    D ∈ tangentPointDerivationSubmodule g x ↔
      IsPointDerivationAt x D ∧ ∀ j : τ, D (g j) = 0 :=
  Iff.rfl

end PointDerivationsSemiring

section PointDerivationsRing

variable [CommRing R]

/-- Over a commutative ring `R`, every point derivation at `x` vanishes at `1`. -/
theorem IsPointDerivationAt.apply_one {x : σ → R} {D : MvPolynomial σ R →ₗ[R] R}
    (hD : IsPointDerivationAt x D) : D 1 = 0 :=
  add_left_cancel (a := D 1) (by simpa using (hD 1 1).symm)

/-- Over a commutative ring `R`, every point derivation at `x` vanishes on constant polynomials
`C c`. -/
theorem IsPointDerivationAt.apply_C {x : σ → R} {D : MvPolynomial σ R →ₗ[R] R}
    (hD : IsPointDerivationAt x D) (c : R) : D (C c) = 0 := by
  rw [← mul_one (C c), ← smul_eq_C_mul, D.map_smul, hD.apply_one, smul_zero]

/-- Over a commutative ring `R` and finite variable set `σ`, every point derivation `D` at `x`
equals `directionalDerivAt x (fun i ↦ D (X i))`. -/
theorem IsPointDerivationAt.eq_directionalDerivAt [Fintype σ] {x : σ → R}
    {D : MvPolynomial σ R →ₗ[R] R} (hD : IsPointDerivationAt x D) (f : MvPolynomial σ R) :
    D f = directionalDerivAt x (fun i ↦ D (X i)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [hD.apply_C, directionalDerivAt_C]
  | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
  | mul_X p j ihp => rw [hD p (X j), ihp, directionalDerivAt_mul, directionalDerivAt_X, eval_X]

/-- Canonical `R`-linear isomorphism `(σ → R) ≃ₗ[R] pointDerivationSubmodule x` sending `v` to
`directionalDerivAt x v` and `D` to `fun i ↦ D (X i)`. -/
noncomputable def pointDerivationEquiv [Fintype σ] (x : σ → R) :
    (σ → R) ≃ₗ[R] pointDerivationSubmodule x where
  toFun v := ⟨directionalDerivAt x v, isPointDerivationAt_directionalDerivAt x v⟩
  map_add' u w := Subtype.ext (directionalDerivAt_add_left x u w)
  map_smul' c v := Subtype.ext (directionalDerivAt_smul_left x c v)
  invFun D i := D.val (X i)
  left_inv v := funext fun i ↦ directionalDerivAt_X x v i
  right_inv D := Subtype.ext <| LinearMap.ext fun f ↦ (D.property.eq_directionalDerivAt f).symm

/-- Forward evaluation formula for `MvPolynomial.pointDerivationEquiv`. -/
@[simp, grind =]
theorem pointDerivationEquiv_apply [Fintype σ] (x v : σ → R) (f : MvPolynomial σ R) :
    (pointDerivationEquiv x v).val f = directionalDerivAt x v f :=
  rfl

/-- Inverse evaluation formula for `MvPolynomial.pointDerivationEquiv`. -/
@[simp, grind =]
theorem pointDerivationEquiv_symm_apply [Fintype σ] (x : σ → R)
    (D : pointDerivationSubmodule x) (i : σ) :
    (pointDerivationEquiv x).symm D i = D.val (X i) :=
  rfl

/-- Canonical `R`-linear isomorphism `zariskiTangentSubspace g x ≃ₗ[R]
tangentPointDerivationSubmodule g x` sending a tangent vector `v` to `directionalDerivAt x v` and
an annihilating point derivation `D` to `fun i ↦ D (X i)`. -/
noncomputable def zariskiTangentPointDerivationEquiv [Fintype σ]
    (g : τ → MvPolynomial σ R) (x : σ → R) :
    zariskiTangentSubspace g x ≃ₗ[R] tangentPointDerivationSubmodule g x where
  toFun v := ⟨directionalDerivAt x v.val, isPointDerivationAt_directionalDerivAt x v.val, fun j ↦ by
    rw [directionalDerivAt_eq_mulVec_jacobiMatrixAt, mem_zariskiTangentSubspace_iff.mp v.property,
      Pi.zero_apply]⟩
  map_add' u w := Subtype.ext (directionalDerivAt_add_left x u.val w.val)
  map_smul' c v := Subtype.ext (directionalDerivAt_smul_left x c v.val)
  invFun D := ⟨fun i ↦ D.val (X i), by
    rw [mem_zariskiTangentSubspace_iff]
    ext j
    rw [Pi.zero_apply, ← directionalDerivAt_eq_mulVec_jacobiMatrixAt,
      ← D.property.1.eq_directionalDerivAt (g j), D.property.2 j]⟩
  left_inv v := Subtype.ext <| funext fun i ↦ directionalDerivAt_X x v.val i
  right_inv D := Subtype.ext <| LinearMap.ext fun f ↦ (D.property.1.eq_directionalDerivAt f).symm

/-- Forward evaluation formula for `MvPolynomial.zariskiTangentPointDerivationEquiv`. -/
@[simp, grind =]
theorem zariskiTangentPointDerivationEquiv_apply [Fintype σ]
    (g : τ → MvPolynomial σ R) (x : σ → R) (v : zariskiTangentSubspace g x)
    (f : MvPolynomial σ R) :
    (zariskiTangentPointDerivationEquiv g x v).val f = directionalDerivAt x v.val f :=
  rfl

/-- Inverse evaluation formula for `MvPolynomial.zariskiTangentPointDerivationEquiv`. -/
@[simp, grind =]
theorem zariskiTangentPointDerivationEquiv_symm_apply [Fintype σ]
    (g : τ → MvPolynomial σ R) (x : σ → R)
    (D : tangentPointDerivationSubmodule g x) (i : σ) :
    ((zariskiTangentPointDerivationEquiv g x).symm D).val i = D.val (X i) :=
  rfl

/-- Canonical `R`-linear isomorphism between `σ → R` and the `R`-linear dual of the cotangent
module `(pointVanishingIdeal x).Cotangent`, obtained by descending `directionalDerivAt x v` via
`Ideal.Cotangent.lift`, with inverse `φ ↦ fun i ↦ φ (toCotangent ⟨X i - C (x i), _⟩)`. -/
noncomputable def pointCotangentDualEquiv [Fintype σ] (x : σ → R) :
    (σ → R) ≃ₗ[R] Module.Dual R (pointVanishingIdeal x).Cotangent where
  toFun v := Ideal.Cotangent.lift
    { toFun := fun f ↦ directionalDerivAt x v f.val
      map_add' := fun a b ↦ map_add (directionalDerivAt x v) a.val b.val
      map_smul' := fun c a ↦ map_smul (directionalDerivAt x v) c a.val }
    fun a b ↦ directionalDerivAt_eq_zero_of_mem_pointVanishingIdeal_sq x v
      (by rw [sq]; exact Submodule.mul_mem_mul a.property b.property)
  map_add' u w := LinearMap.ext fun z ↦ by
    obtain ⟨f, rfl⟩ := (pointVanishingIdeal x).toCotangent_surjective z
    simp [directionalDerivAt_add_left]
  map_smul' c v := LinearMap.ext fun z ↦ by
    obtain ⟨f, rfl⟩ := (pointVanishingIdeal x).toCotangent_surjective z
    simp [directionalDerivAt_smul_left]
  invFun φ i :=
    φ ((pointVanishingIdeal x).toCotangent ⟨X i - C (x i), X_sub_C_mem_pointVanishingIdeal x i⟩)
  left_inv v := funext fun i ↦ directionalDerivAt_X_sub_C x v i
  right_inv φ := LinearMap.ext fun z ↦ by
    obtain ⟨⟨f, hf⟩, rfl⟩ := (pointVanishingIdeal x).toCotangent_surjective z
    have hlin : ∑ i : σ, C (eval x (pderiv i f)) * (X i - C (x i)) ∈ pointVanishingIdeal x :=
      Submodule.sum_mem _ fun i _ ↦
        Ideal.mul_mem_left _ _ (X_sub_C_mem_pointVanishingIdeal x i)
    have hcot :
        (pointVanishingIdeal x).toCotangent ⟨f, hf⟩ =
          (pointVanishingIdeal x).toCotangent
            ⟨∑ i : σ, C (eval x (pderiv i f)) * (X i - C (x i)), hlin⟩ := by
      rw [Ideal.toCotangent_eq]
      have hrem := sub_firstOrderTaylor_mem_pointVanishingIdeal_sq x f
      have heq :
          f - ∑ i : σ, C (eval x (pderiv i f)) * (X i - C (x i)) = f - firstOrderTaylor x f := by
        simp [firstOrderTaylor_def, mem_pointVanishingIdeal_iff.mp hf]
      exact heq ▸ hrem
    have hdecomp :
        (⟨∑ i : σ, C (eval x (pderiv i f)) * (X i - C (x i)), hlin⟩ : pointVanishingIdeal x) =
          ∑ i : σ, eval x (pderiv i f) •
            (⟨X i - C (x i), X_sub_C_mem_pointVanishingIdeal x i⟩ : pointVanishingIdeal x) := by
      ext
      simp [smul_eq_C_mul]
    have hphi :
        φ ((pointVanishingIdeal x).toCotangent ⟨f, hf⟩) =
          ∑ i : σ, eval x (pderiv i f) *
            φ ((pointVanishingIdeal x).toCotangent
              ⟨X i - C (x i), X_sub_C_mem_pointVanishingIdeal x i⟩) := by
      rw [hcot, hdecomp, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcot_smul :
          (pointVanishingIdeal x).toCotangent
              (eval x (pderiv i f) •
                (⟨X i - C (x i), X_sub_C_mem_pointVanishingIdeal x i⟩ : pointVanishingIdeal x)) =
            eval x (pderiv i f) • (pointVanishingIdeal x).toCotangent
              ⟨X i - C (x i), X_sub_C_mem_pointVanishingIdeal x i⟩ := by
        rw [← algebraMap_smul (MvPolynomial σ R), (pointVanishingIdeal x).toCotangent.map_smul,
          algebraMap_smul]
      rw [hcot_smul, φ.map_smul, smul_eq_mul]
    have hleft :
        Ideal.Cotangent.lift
          { toFun := fun g : pointVanishingIdeal x ↦
              directionalDerivAt x
                (fun i ↦ φ ((pointVanishingIdeal x).toCotangent
                  ⟨X i - C (x i), X_sub_C_mem_pointVanishingIdeal x i⟩)) g.val
            map_add' := fun a b ↦ map_add _ a.val b.val
            map_smul' := fun c a ↦ map_smul _ c a.val }
          (fun a b ↦ directionalDerivAt_eq_zero_of_mem_pointVanishingIdeal_sq x _
            (by rw [sq]; exact Submodule.mul_mem_mul a.property b.property))
          ((pointVanishingIdeal x).toCotangent ⟨f, hf⟩) =
          ∑ i : σ, φ ((pointVanishingIdeal x).toCotangent
              ⟨X i - C (x i), X_sub_C_mem_pointVanishingIdeal x i⟩) *
            eval x (pderiv i f) :=
      rfl
    rw [hleft, hphi]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Forward evaluation formula for `MvPolynomial.pointCotangentDualEquiv`. -/
@[simp, grind =]
theorem pointCotangentDualEquiv_apply [Fintype σ] (x v : σ → R) (f : pointVanishingIdeal x) :
    pointCotangentDualEquiv x v ((pointVanishingIdeal x).toCotangent f) =
      directionalDerivAt x v f.val :=
  rfl

/-- Inverse evaluation formula for `MvPolynomial.pointCotangentDualEquiv`. -/
@[simp, grind =]
theorem pointCotangentDualEquiv_symm_apply [Fintype σ] (x : σ → R)
    (φ : Module.Dual R (pointVanishingIdeal x).Cotangent) (i : σ) :
    (pointCotangentDualEquiv x).symm φ i =
      φ ((pointVanishingIdeal x).toCotangent
        ⟨X i - C (x i), X_sub_C_mem_pointVanishingIdeal x i⟩) :=
  rfl

end PointDerivationsRing

end MvPolynomial

end DirectionalDerivAndPointDerivations

section TaylorLineAndWitnesses

open MvPolynomial

variable {σ τ R : Type*}

namespace MvPolynomial

section TaylorLineSemiring

variable [CommSemiring R]

/-- The univariate Taylor line polynomial `f(x + t v) : Polynomial R` obtained by substituting
`X i ↦ C (x i) + C (v i) * X` into `f : MvPolynomial σ R`. -/
noncomputable def taylorLinePoly (x v : σ → R) (f : MvPolynomial σ R) : Polynomial R :=
  aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) f

/-- Defining `aeval` formula for `MvPolynomial.taylorLinePoly`. -/
theorem taylorLinePoly_def (x v : σ → R) (f : MvPolynomial σ R) :
    taylorLinePoly x v f =
      aeval (fun i ↦ Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X) f :=
  rfl

/-- `MvPolynomial.taylorLinePoly` maps a constant polynomial `C c` to `Polynomial.C c`. -/
@[simp]
theorem taylorLinePoly_C (x v : σ → R) (c : R) :
    taylorLinePoly x v (C c) = Polynomial.C c := by
  simp [taylorLinePoly_def]

/-- `MvPolynomial.taylorLinePoly` preserves `0`. -/
@[simp]
theorem taylorLinePoly_zero (x v : σ → R) :
    taylorLinePoly x v 0 = 0 :=
  map_zero _

/-- `MvPolynomial.taylorLinePoly` preserves `1`. -/
@[simp]
theorem taylorLinePoly_one (x v : σ → R) :
    taylorLinePoly x v 1 = 1 :=
  map_one _

/-- `MvPolynomial.taylorLinePoly` sends the indeterminate `X i` to
`Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X`. -/
@[simp]
theorem taylorLinePoly_X (x v : σ → R) (i : σ) :
    taylorLinePoly x v (X i) = Polynomial.C (x i) + Polynomial.C (v i) * Polynomial.X :=
  aeval_X _ i

/-- `MvPolynomial.taylorLinePoly` preserves addition. -/
@[simp]
theorem taylorLinePoly_add (x v : σ → R) (f h : MvPolynomial σ R) :
    taylorLinePoly x v (f + h) = taylorLinePoly x v f + taylorLinePoly x v h :=
  map_add _ f h

/-- `MvPolynomial.taylorLinePoly` preserves multiplication. -/
@[simp]
theorem taylorLinePoly_mul (x v : σ → R) (f h : MvPolynomial σ R) :
    taylorLinePoly x v (f * h) = taylorLinePoly x v f * taylorLinePoly x v h :=
  map_mul _ f h

/-- Evaluating `taylorLinePoly x v f` at `t : R` agrees with `eval (x + t • v) f`
(`MvPolynomial.eval_aeval_C_add_C_mul_X`). -/
@[simp]
theorem eval_taylorLinePoly (x v : σ → R) (f : MvPolynomial σ R) (t : R) :
    (taylorLinePoly x v f).eval t = eval (x + t • v) f :=
  eval_aeval_C_add_C_mul_X f x v t

/-- Evaluating `taylorLinePoly x v f` at `0` recovers `eval x f`. -/
theorem eval_zero_taylorLinePoly (x v : σ → R) (f : MvPolynomial σ R) :
    (taylorLinePoly x v f).eval 0 = eval x f := by
  simp

end TaylorLineSemiring

section TaylorLineRing

variable [CommRing R]

/-- `MvPolynomial.taylorLinePoly` preserves negation. -/
@[simp]
theorem taylorLinePoly_neg (x v : σ → R) (f : MvPolynomial σ R) :
    taylorLinePoly x v (-f) = -taylorLinePoly x v f :=
  map_neg _ f

/-- `MvPolynomial.taylorLinePoly` preserves subtraction. -/
@[simp]
theorem taylorLinePoly_sub (x v : σ → R) (f h : MvPolynomial σ R) :
    taylorLinePoly x v (f - h) = taylorLinePoly x v f - taylorLinePoly x v h :=
  map_sub _ f h

/-- First-order univariate line expansion modulo `X ^ 2`: for every `x, v : σ → R` and
`f : MvPolynomial σ R`, `Polynomial.X ^ 2` divides
`taylorLinePoly x v f - (C (eval x f) + C (directionalDerivAt x v f) * X)`. -/
theorem dvd_X_sq_taylorLinePoly_sub [Fintype σ] (x v : σ → R) (f : MvPolynomial σ R) :
    Polynomial.X ^ 2 ∣
      taylorLinePoly x v f -
        (Polynomial.C (eval x f) + Polynomial.C (directionalDerivAt x v f) * Polynomial.X) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q ihp ihq =>
    have heq :
        taylorLinePoly x v (p + q) -
          (Polynomial.C (eval x (p + q)) +
            Polynomial.C (directionalDerivAt x v (p + q)) * Polynomial.X) =
          (taylorLinePoly x v p -
            (Polynomial.C (eval x p) + Polynomial.C (directionalDerivAt x v p) * Polynomial.X)) +
          (taylorLinePoly x v q -
            (Polynomial.C (eval x q) +
              Polynomial.C (directionalDerivAt x v q) * Polynomial.X)) := by
      simp only [taylorLinePoly_add, map_add]
      ring
    exact heq ▸ dvd_add ihp ihq
  | mul_X p j ihp =>
    rcases ihp with ⟨q, hq⟩
    have htp : taylorLinePoly x v p =
        Polynomial.X ^ 2 * q +
          (Polynomial.C (eval x p) + Polynomial.C (directionalDerivAt x v p) * Polynomial.X) :=
      eq_add_of_sub_eq hq
    have hdir : directionalDerivAt x v (p * X j) =
        x j * directionalDerivAt x v p + v j * eval x p := by
      rw [directionalDerivAt_mul, directionalDerivAt_X, eval_X]
      ring
    refine ⟨q * (Polynomial.C (x j) + Polynomial.C (v j) * Polynomial.X) +
      Polynomial.C (directionalDerivAt x v p * v j), ?_⟩
    rw [taylorLinePoly_mul, taylorLinePoly_X, htp, hdir]
    simp only [map_mul, map_add, eval_X]
    ring

/-- Infinitesimal line criterion for the Zariski tangent space: at any common zero
`x ∈ TauCeti.affineZeroLocus g`, a vector `v : σ → R` belongs to `zariskiTangentSubspace g x` if
and only if `Polynomial.X ^ 2 ∣ taylorLinePoly x v (g j)` for every `j : τ`. -/
theorem mem_zariskiTangentSubspace_iff_forall_dvd_X_sq_taylorLinePoly [Fintype σ]
    {g : τ → MvPolynomial σ R} {x : σ → R} (hx : x ∈ TauCeti.affineZeroLocus g) (v : σ → R) :
    v ∈ zariskiTangentSubspace g x ↔
      ∀ j : τ, Polynomial.X ^ 2 ∣ taylorLinePoly x v (g j) := by
  have hx' := TauCeti.mem_affineZeroLocus.mp hx
  rw [mem_zariskiTangentSubspace_iff, funext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [Pi.zero_apply, ← directionalDerivAt_eq_mulVec_jacobiMatrixAt]
  have hsub := dvd_X_sq_taylorLinePoly_sub x v (g j)
  rw [hx' j, map_zero, zero_add] at hsub
  refine ⟨fun h0 ↦ by rwa [h0, map_zero, zero_mul, sub_zero] at hsub, fun hdvd ↦ ?_⟩
  have hlin : Polynomial.X ^ 2 ∣ Polynomial.C (directionalDerivAt x v (g j)) * Polynomial.X := by
    have heq :
        Polynomial.C (directionalDerivAt x v (g j)) * Polynomial.X =
          taylorLinePoly x v (g j) -
            (taylorLinePoly x v (g j) -
              Polynomial.C (directionalDerivAt x v (g j)) * Polynomial.X) := by ring
    exact heq ▸ dvd_sub hdvd hsub
  rcases hlin with ⟨q, hq⟩
  have hcoeff := congr_arg (fun p : Polynomial R ↦ p.coeff 1) hq
  rw [Polynomial.coeff_C_mul_X] at hcoeff
  simpa [sq, mul_assoc] using hcoeff

/-- Variant of `mem_zariskiTangentSubspace_iff_forall_dvd_X_sq_taylorLinePoly` phrased with
`Ideal.affineZeroLocus (Ideal.span (Set.range g))`. -/
theorem mem_zariskiTangentSubspace_iff_forall_dvd_X_sq_taylorLinePoly_of_mem_ideal [Fintype σ]
    {g : τ → MvPolynomial σ R} {x : σ → R}
    (hx : x ∈ Ideal.affineZeroLocus (Ideal.span (Set.range g))) (v : σ → R) :
    v ∈ zariskiTangentSubspace g x ↔
      ∀ j : τ, Polynomial.X ^ 2 ∣ taylorLinePoly x v (g j) := by
  rw [Ideal.affineZeroLocus_span_range_eq] at hx
  exact mem_zariskiTangentSubspace_iff_forall_dvd_X_sq_taylorLinePoly hx v

end TaylorLineRing

section Witnesses

/-- Non-tautology witness: on `MvPolynomial (Fin 2) ℚ`, the `ℚ`-linear evaluation map at `0` is
not a point derivation at `0`. -/
theorem not_isPointDerivationAt_eval_zero_linearMap :
    ¬ IsPointDerivationAt (0 : Fin 2 → ℚ) (aeval (0 : Fin 2 → ℚ)).toLinearMap := by
  intro hD
  have h1 := hD.apply_one
  simp at h1

/-- Non-vacuity witness: on `MvPolynomial (Fin 2) ℚ`, the directional derivative at `0` along
`![1, 0]` is a nonzero point derivation at `0`. -/
theorem ne_zero_directionalDerivAt_zero_single :
    IsPointDerivationAt (0 : Fin 2 → ℚ) (directionalDerivAt 0 ![1, 0]) ∧
      directionalDerivAt (0 : Fin 2 → ℚ) ![1, 0] ≠ 0 := by
  refine ⟨isPointDerivationAt_directionalDerivAt 0 ![1, 0], fun h0 ↦ ?_⟩
  have hX := DFunLike.congr_fun h0 (X 0)
  simp at hX

end Witnesses

end MvPolynomial

end TaylorLineAndWitnesses

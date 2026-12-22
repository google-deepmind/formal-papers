module

public import Mathlib.Geometry.Convex.Cone.Dual
public import Mathlib.RingTheory.Polynomial.HilbertPoly
public import TauCeti.AlgebraicGeometry.IntersectionNumber.Basic
public import TauCeti.LinearAlgebra.PerfectPairing.BaseChange
public import TauCeti.LinearAlgebra.SesquilinearForm.NumericalQuotient.Functoriality

import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Numerical Equivalence Scalar Extensions, Dual Nef Cones, and Kleiman–Snapper Polynomials

Given a $\mathbb{Z}$-bilinear pairing $b : L \to_{\mathbb{Z}} M \to_{\mathbb{Z}} \mathbb{Z}$ between
additive commutative groups $L$ and $M$, `TauCeti.LeftNumericalQuotient` and
`TauCeti.RightNumericalQuotient` form the integral numerical quotients $L / \mathrm{rad}_L(b)$ and
$M / \mathrm{rad}_R(b)$. This module develops $\mathbb{Q}$- and $\mathbb{R}$-scalar extensions of
numerical quotients (Néron–Severi spaces), dual Mori and nef cones, curve-family specialization on
`TauCeti.AlgebraicGeometry.LineBundleClass`, projection-formula pullback, dual-basis Künneth
splitting, $k$-ary multilinear descent, and multivariate Kleiman–Snapper numerical polynomials.

## Main declarations

- `TauCeti.ratLeftNumericalPairing`, `TauCeti.realLeftNumericalPairing`, `TauCeti.ratDivPairing`,
  `TauCeti.realDivPairing`, `TauCeti.ratDivQuotientEquiv`, `TauCeti.realDivQuotientEquiv`,
  `TauCeti.ratToRealLeftNumericalEquiv`: $\mathbb{Q}$/$\mathbb{R}$-extended pairings, unconditional
  non-degeneracy, and intrinsic divisor-quotient equivalences.
- `TauCeti.rank_rat_leftNumericalQuotient_eq_rank_real`,
  `TauCeti.finrank_rat_leftNumericalQuotient_eq_finrank_real`,
  `TauCeti.finrank_int_leftNumericalQuotient_eq_finrank_real`: Picard rank identities.
- `TauCeti.moriCone`, `TauCeti.nefCone`, `TauCeti.nefCone_eq_dual_moriCone`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.curveFamilyPairing`,
  `TauCeti.AlgebraicGeometry.LineBundleClass.tmul_inv_mk_toInvertibleSheaf_mem_nefCone`: dual Mori
  and nef cones and curve-family specialization to `LineBundleClass`.
- `TauCeti.pullbackLeftNumericalMap`, `TauCeti.pullbackLeftNumericalMap_injective`,
  `TauCeti.kunnethLeftNumericalEquiv`, `TauCeti.IsLeftNumericalInvariant`,
  `TauCeti.descendLeftNumericalMultilinear`: projection-formula pullback, dual-basis Künneth
  equivalence, and unique $k$-ary multilinear descent.
- `MvPolynomial.homogMultiIndices`, `MvPolynomial.leMultiIndices`, `MvPolynomial.snapperHomogPoly`,
  `MvPolynomial.snapperPoly`, `MvPolynomial.projectiveSnapperPoly`, `MvPolynomial.funext_natCast`,
  `MvPolynomial.funext_intCast`, `MvPolynomial.tendsto_eval_snapperPoly_div_pow`,
  `MvPolynomial.exists_nat_eval_snapperPoly_pos`: Kleiman–Snapper polynomials and ray positivity.
-/

@[expose] public section

open scoped TensorProduct

namespace TauCeti

section ScalarExtensionAndCones
universe u₁ u₂
variable {L : Type u₁} {M : Type u₂} [AddCommGroup L] [AddCommGroup M] (b : L →ₗ[ℤ] M →ₗ[ℤ] ℤ)

/-- $\mathbb{Q}$-linear extension of `TauCeti.leftNumericalPairing` on
$\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b)$. -/
noncomputable def ratLeftNumericalPairing :
    (ℚ ⊗[ℤ] LeftNumericalQuotient b) →ₗ[ℚ] (M →ₗ[ℤ] ℚ) :=
  ((leftNumericalPairing b).compr₂ (Algebra.linearMap ℤ ℚ)).liftBaseChange ℚ

/-- Definitional unfolding of `ratLeftNumericalPairing`. -/
theorem ratLeftNumericalPairing_def : ratLeftNumericalPairing b =
    ((leftNumericalPairing b).compr₂ (Algebra.linearMap ℤ ℚ)).liftBaseChange ℚ := by rfl

/-- Evaluation of `TauCeti.ratLeftNumericalPairing` on a pure tensor. -/
@[simp, grind =] theorem ratLeftNumericalPairing_tmul (q : ℚ) (x : LeftNumericalQuotient b)
    (y : M) : ratLeftNumericalPairing b (q ⊗ₜ[ℤ] x) y = q * (leftNumericalPairing b x y : ℚ) := by
  simp [ratLeftNumericalPairing]

/-- Evaluation of `TauCeti.ratLeftNumericalPairing` on a pure tensor of a quotient class. -/
theorem ratLeftNumericalPairing_tmul_mk (q : ℚ) (x : L) (y : M) :
    ratLeftNumericalPairing b (q ⊗ₜ[ℤ] leftNumericalQuotientMk b x) y = q * (b x y : ℚ) := by simp

/-- $\mathbb{R}$-linear extension of `TauCeti.leftNumericalPairing` on
$\mathbb{R} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b)$. -/
noncomputable def realLeftNumericalPairing :
    (ℝ ⊗[ℤ] LeftNumericalQuotient b) →ₗ[ℝ] (M →ₗ[ℤ] ℝ) :=
  ((leftNumericalPairing b).compr₂ (Algebra.linearMap ℤ ℝ)).liftBaseChange ℝ

/-- Definitional unfolding of `realLeftNumericalPairing`. -/
theorem realLeftNumericalPairing_def : realLeftNumericalPairing b =
    ((leftNumericalPairing b).compr₂ (Algebra.linearMap ℤ ℝ)).liftBaseChange ℝ := by rfl

/-- Evaluation of `TauCeti.realLeftNumericalPairing` on a pure tensor. -/
@[simp, grind =] theorem realLeftNumericalPairing_tmul (r : ℝ) (x : LeftNumericalQuotient b)
    (y : M) : realLeftNumericalPairing b (r ⊗ₜ[ℤ] x) y = r * (leftNumericalPairing b x y : ℝ) := by
  simp [realLeftNumericalPairing]

/-- Evaluation of `TauCeti.realLeftNumericalPairing` on a pure tensor of a quotient class. -/
theorem realLeftNumericalPairing_tmul_mk (r : ℝ) (x : L) (y : M) :
    realLeftNumericalPairing b (r ⊗ₜ[ℤ] leftNumericalQuotientMk b x) y = r * (b x y : ℝ) := by simp

/-- The $\mathbb{Q}$-linear extension of $b$ on $\mathbb{Q} \otimes_{\mathbb{Z}} L$. -/
noncomputable def ratDivPairing : (ℚ ⊗[ℤ] L) →ₗ[ℚ] (M →ₗ[ℤ] ℚ) :=
  (b.compr₂ (Algebra.linearMap ℤ ℚ)).liftBaseChange ℚ

/-- Definitional unfolding of `ratDivPairing`. -/
theorem ratDivPairing_def :
    ratDivPairing b = (b.compr₂ (Algebra.linearMap ℤ ℚ)).liftBaseChange ℚ := by rfl

/-- Evaluation of `TauCeti.ratDivPairing` on a pure tensor. -/
@[simp, grind =] theorem ratDivPairing_tmul (q : ℚ) (x : L) (y : M) :
    ratDivPairing b (q ⊗ₜ[ℤ] x) y = q * (b x y : ℚ) := by simp [ratDivPairing]

/-- The $\mathbb{R}$-linear extension of $b$ on $\mathbb{R} \otimes_{\mathbb{Z}} L$. -/
noncomputable def realDivPairing : (ℝ ⊗[ℤ] L) →ₗ[ℝ] (M →ₗ[ℤ] ℝ) :=
  (b.compr₂ (Algebra.linearMap ℤ ℝ)).liftBaseChange ℝ

/-- Definitional unfolding of `realDivPairing`. -/
theorem realDivPairing_def :
    realDivPairing b = (b.compr₂ (Algebra.linearMap ℤ ℝ)).liftBaseChange ℝ := by rfl

/-- Evaluation of `TauCeti.realDivPairing` on a pure tensor. -/
@[simp, grind =] theorem realDivPairing_tmul (r : ℝ) (x : L) (y : M) :
    realDivPairing b (r ⊗ₜ[ℤ] x) y = r * (b x y : ℝ) := by simp [realDivPairing]

/-- Canonical $\mathbb{R}$-linear base-change associativity equivalence
$\mathbb{R} \otimes_{\mathbb{Q}} (\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b))
\simeq_{\mathbb{R}} \mathbb{R} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b)$. -/
noncomputable def ratToRealLeftNumericalEquiv :
    (ℝ ⊗[ℚ] (ℚ ⊗[ℤ] LeftNumericalQuotient b)) ≃ₗ[ℝ] ℝ ⊗[ℤ] LeftNumericalQuotient b :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ (LeftNumericalQuotient b)

/-- Definitional unfolding of `ratToRealLeftNumericalEquiv`. -/
theorem ratToRealLeftNumericalEquiv_def : ratToRealLeftNumericalEquiv b =
    TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ (LeftNumericalQuotient b) := by rfl

/-- Action of `TauCeti.ratToRealLeftNumericalEquiv` on a nested pure tensor. -/
@[simp, grind =] theorem ratToRealLeftNumericalEquiv_tmul (r : ℝ) (q : ℚ)
    (x : LeftNumericalQuotient b) :
    ratToRealLeftNumericalEquiv b (r ⊗ₜ[ℚ] (q ⊗ₜ[ℤ] x)) = (q • r) ⊗ₜ[ℤ] x :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul ℤ ℚ ℝ r x q

/-- Action of the inverse of `TauCeti.ratToRealLeftNumericalEquiv` on a pure tensor. -/
@[simp, grind =] theorem ratToRealLeftNumericalEquiv_symm_tmul (r : ℝ)
    (x : LeftNumericalQuotient b) :
    (ratToRealLeftNumericalEquiv b).symm (r ⊗ₜ[ℤ] x) = r ⊗ₜ[ℚ] (1 ⊗ₜ[ℤ] x) :=
  TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul ℤ ℚ ℝ r x

private theorem exists_inv_natCast_tmul {N : Type*} [AddCommGroup N] (w : ℚ ⊗[ℤ] N) :
    ∃ n : ℕ, 0 < n ∧ ∃ x : N, w = (n : ℚ)⁻¹ ⊗ₜ[ℤ] x := by
  induction w using TensorProduct.inductionOn with
  | tmul q x =>
    refine ⟨q.den, q.den_pos, q.num • x, ?_⟩
    rw [← TensorProduct.smul_tmul, zsmul_eq_mul, ← div_eq_mul_inv, Rat.num_div_den]
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨n₁, hn₁, x₁, rfl⟩; rcases ih₂ with ⟨n₂, hn₂, x₂, rfl⟩
    refine ⟨n₁ * n₂, Nat.mul_pos hn₁ hn₂, (n₂ : ℤ) • x₁ + (n₁ : ℤ) • x₂, ?_⟩
    have h1 : (n₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn₁.ne'
    have h2 : (n₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hn₂.ne'
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul]
    congr 1 <;> (congr 1; push_cast [zsmul_eq_mul]; field_simp [h1, h2])

private theorem injective_ratLift {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    (p : N →ₗ[ℤ] P →ₗ[ℤ] ℤ) (hp : p.SeparatingLeft) :
    Function.Injective ((p.compr₂ (Algebra.linearMap ℤ ℚ)).liftBaseChange ℚ) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz
  rcases exists_inv_natCast_tmul z with ⟨n, hn, x, rfl⟩; rw [LinearMap.mem_ker] at hz
  have hx : x = 0 := hp x fun y ↦ by
    have hy : (p.compr₂ (Algebra.linearMap ℤ ℚ)).liftBaseChange ℚ ((n : ℚ)⁻¹ ⊗ₜ[ℤ] x) y = 0 := by
      simpa using LinearMap.congr_fun hz y
    simp only [LinearMap.liftBaseChange_tmul, LinearMap.compr₂_apply, Algebra.linearMap_apply,
      eq_intCast, LinearMap.smul_apply, smul_eq_mul] at hy
    exact_mod_cast (mul_eq_zero.mp hy).resolve_left (inv_ne_zero (Nat.cast_ne_zero.mpr hn.ne'))
  rw [hx, TensorProduct.tmul_zero]

private theorem injective_realLift {N P : Type*} [AddCommGroup N] [AddCommGroup P]
    (p : N →ₗ[ℤ] P →ₗ[ℤ] ℤ) (hp : p.SeparatingLeft) :
    Function.Injective ((p.compr₂ (Algebra.linearMap ℤ ℝ)).liftBaseChange ℝ) := by
  set pQ := (p.compr₂ (Algebra.linearMap ℤ ℚ)).liftBaseChange ℚ
  set pR := (p.compr₂ (Algebra.linearMap ℤ ℝ)).liftBaseChange ℝ
  let e := TensorProduct.AlgebraTensorModule.cancelBaseChange ℤ ℚ ℝ ℝ N
  have hcompat : ∀ (r : ℝ) (v : ℚ ⊗[ℤ] N) (y : P), pR (e (r ⊗ₜ[ℚ] v)) y = (pQ v y) • r := by
    intro r v y; induction v using TensorProduct.inductionOn with
    | tmul q x =>
      simp only [e, pR, pQ, TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        LinearMap.liftBaseChange_tmul, LinearMap.compr₂_apply, Algebra.linearMap_apply,
        eq_intCast, LinearMap.smul_apply, smul_eq_mul, Algebra.smul_def, eq_ratCast,
        Rat.cast_mul, Rat.cast_intCast]
      ring
    | add v₁ v₂ ih₁ ih₂ =>
      rw [TensorProduct.tmul_add, map_add, map_add, LinearMap.add_apply, map_add,
        LinearMap.add_apply, add_smul, ih₁, ih₂]
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro z hz; rw [LinearMap.mem_ker] at hz
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  rcases TensorProduct.eq_repr_basis_left B (e.symm z) with ⟨c, hc⟩
  have hz_eq : z = e (c.sum fun i n ↦ B i ⊗ₜ[ℚ] n) := by rw [hc, LinearEquiv.apply_symm_apply]
  have hc0 : c = 0 := by
    ext i; rw [FunLike.coe_zero, Pi.zero_apply]
    by_cases hi : i ∈ c.support
    · apply injective_ratLift p hp; rw [map_zero]; ext y
      have hy : pR z y = 0 := by simpa using LinearMap.congr_fun hz y
      rw [hz_eq, Finsupp.sum, map_sum, map_sum, LinearMap.sum_apply] at hy
      simp only [hcompat] at hy
      exact linearIndependent_iff'.mp B.linearIndependent c.support (fun j ↦ pQ (c j) y) hy i hi
    · exact Finsupp.notMem_support_iff.mp hi
  rw [hz_eq, hc0, Finsupp.sum_zero_index, map_zero]

/-- **Unconditional rational non-degeneracy**: `TauCeti.ratLeftNumericalPairing` is injective for
every $\mathbb{Z}$-bilinear pairing $b$, with no finite-generation assumption on $L$ or $M$. -/
theorem ratLeftNumericalPairing_injective : Function.Injective (ratLeftNumericalPairing b) :=
  injective_ratLift (leftNumericalPairing b) (leftNumericalPairing_separatingLeft b)

/-- The kernel of `TauCeti.ratLeftNumericalPairing` is trivial. -/
@[simp] theorem ker_ratLeftNumericalPairing : LinearMap.ker (ratLeftNumericalPairing b) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (ratLeftNumericalPairing_injective b)

/-- **Unconditional real non-degeneracy**: `TauCeti.realLeftNumericalPairing` is injective for every
$\mathbb{Z}$-bilinear pairing $b$, with no finite-generation assumption on $L$ or $M$. -/
theorem realLeftNumericalPairing_injective : Function.Injective (realLeftNumericalPairing b) :=
  injective_realLift (leftNumericalPairing b) (leftNumericalPairing_separatingLeft b)

/-- The kernel of `TauCeti.realLeftNumericalPairing` is trivial. -/
@[simp] theorem ker_realLeftNumericalPairing : LinearMap.ker (realLeftNumericalPairing b) = ⊥ :=
  LinearMap.ker_eq_bot.mpr (realLeftNumericalPairing_injective b)

private theorem baseChangePairing_numericalPairing_real_one_mk
    (z : ℝ ⊗[ℤ] LeftNumericalQuotient b) (y : M) :
    (numericalPairing b).baseChangePairing ℝ z ((1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y) =
      realLeftNumericalPairing b z y := by
  induction z using TensorProduct.inductionOn with
  | tmul r x => obtain ⟨x₀, rfl⟩ := leftNumericalQuotientMk_surjective b x; simp
  | add z₁ z₂ ih₁ ih₂ => simp [map_add, LinearMap.add_apply, ih₁, ih₂]

/-- Bilateral non-degeneracy of `(TauCeti.numericalPairing b).baseChangePairing ℝ` holds
unconditionally for every $\mathbb{Z}$-bilinear pairing $b$. -/
theorem baseChangePairing_numericalPairing_real_nondegenerate :
    ((numericalPairing b).baseChangePairing ℝ).Nondegenerate := by
  have hright : ∀ (w' : ℝ ⊗[ℤ] RightNumericalQuotient b) (x : L),
      (((rightNumericalPairing b).flip.compr₂ (Algebra.linearMap ℤ ℝ)).liftBaseChange ℝ w') x =
        (numericalPairing b).baseChangePairing ℝ ((1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk b x) w' :=
    fun w' x ↦ by
      induction w' using TensorProduct.inductionOn with
      | tmul r y => obtain ⟨y₀, rfl⟩ := rightNumericalQuotientMk_surjective b y; simp
      | add w₁ w₂ ih₁ ih₂ => simp [map_add, LinearMap.add_apply, ih₁, ih₂]
  refine ⟨fun z hz ↦ realLeftNumericalPairing_injective b (LinearMap.ext fun y ↦ ?_),
    fun w hw ↦ injective_realLift (rightNumericalPairing b).flip
      (rightNumericalPairing_separatingRight b) (LinearMap.ext fun x ↦ ?_)⟩
  · simpa [baseChangePairing_numericalPairing_real_one_mk] using
      hz ((1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y)
  · rw [hright w x, hw ((1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk b x), map_zero, LinearMap.zero_apply]

/-- Over any commutative ring $A$, `(leftNumericalQuotientMk b).baseChange A` is surjective. -/
theorem baseChange_leftNumericalQuotientMk_surjective (A : Type*) [CommRing A] :
    Function.Surjective ((leftNumericalQuotientMk b).baseChange A) := fun z ↦ by
  induction z using TensorProduct.inductionOn with
  | tmul a q => obtain ⟨x, rfl⟩ := leftNumericalQuotientMk_surjective b q; exact ⟨a ⊗ₜ[ℤ] x, rfl⟩
  | add u v ihu ihv =>
    rcases ihu with ⟨u₀, rfl⟩; rcases ihv with ⟨v₀, rfl⟩; exact ⟨u₀ + v₀, map_add _ u₀ v₀⟩

/-- Kernel identity $\ker(\mathrm{ratDivPairing}(b)) = \ker(\pi_L \otimes_{\mathbb{Z}} 1)$. -/
theorem ker_ratDivPairing_eq :
    LinearMap.ker (ratDivPairing b) = LinearMap.ker ((leftNumericalQuotientMk b).baseChange ℚ) := by
  have hcomp : (ratLeftNumericalPairing b).comp ((leftNumericalQuotientMk b).baseChange ℚ) =
      ratDivPairing b := TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by ext; simp
  ext z; rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hcomp, LinearMap.comp_apply]
  exact ⟨fun h ↦ ratLeftNumericalPairing_injective b (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- **Intrinsic rational divisor-quotient equivalence**:
$(\mathbb{Q} \otimes_{\mathbb{Z}} L) / \ker(\mathrm{ratDivPairing}(b)) \simeq_{\mathbb{Q}}
\mathbb{Q} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b)$. -/
noncomputable def ratDivQuotientEquiv :
    ((ℚ ⊗[ℤ] L) ⧸ LinearMap.ker (ratDivPairing b)) ≃ₗ[ℚ] ℚ ⊗[ℤ] LeftNumericalQuotient b :=
  (Submodule.quotEquivOfEq _ _ (ker_ratDivPairing_eq b)).trans
    (((leftNumericalQuotientMk b).baseChange ℚ).quotKerEquivOfSurjective
      (baseChange_leftNumericalQuotientMk_surjective b ℚ))

/-- Action of `TauCeti.ratDivQuotientEquiv` on the quotient class of a pure tensor. -/
@[simp, grind =] theorem ratDivQuotientEquiv_mk_tmul (q : ℚ) (x : L) :
    ratDivQuotientEquiv b (Submodule.Quotient.mk (q ⊗ₜ[ℤ] x)) =
      q ⊗ₜ[ℤ] leftNumericalQuotientMk b x := by rfl

/-- Action of `(TauCeti.ratDivQuotientEquiv b).symm` on a pure tensor of a numerical class. -/
@[simp, grind =] theorem ratDivQuotientEquiv_symm_tmul_mk (q : ℚ) (x : L) :
    (ratDivQuotientEquiv b).symm (q ⊗ₜ[ℤ] leftNumericalQuotientMk b x) =
      Submodule.Quotient.mk (q ⊗ₜ[ℤ] x) := (ratDivQuotientEquiv b).injective (by simp)

/-- Kernel identity $\ker(\mathrm{realDivPairing}(b)) = \ker(\pi_L \otimes_{\mathbb{Z}} 1)$. -/
theorem ker_realDivPairing_eq : LinearMap.ker (realDivPairing b) =
    LinearMap.ker ((leftNumericalQuotientMk b).baseChange ℝ) := by
  have hcomp : (realLeftNumericalPairing b).comp ((leftNumericalQuotientMk b).baseChange ℝ) =
      realDivPairing b := TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by ext; simp
  ext z; rw [LinearMap.mem_ker, LinearMap.mem_ker, ← hcomp, LinearMap.comp_apply]
  exact ⟨fun h ↦ realLeftNumericalPairing_injective b (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

/-- **Intrinsic real divisor-quotient equivalence**:
$(\mathbb{R} \otimes_{\mathbb{Z}} L) / \ker(\mathrm{realDivPairing}(b)) \simeq_{\mathbb{R}}
\mathbb{R} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b)$. -/
noncomputable def realDivQuotientEquiv :
    ((ℝ ⊗[ℤ] L) ⧸ LinearMap.ker (realDivPairing b)) ≃ₗ[ℝ] ℝ ⊗[ℤ] LeftNumericalQuotient b :=
  (Submodule.quotEquivOfEq _ _ (ker_realDivPairing_eq b)).trans
    (((leftNumericalQuotientMk b).baseChange ℝ).quotKerEquivOfSurjective
      (baseChange_leftNumericalQuotientMk_surjective b ℝ))

/-- Action of `TauCeti.realDivQuotientEquiv` on the quotient class of a pure tensor. -/
@[simp, grind =] theorem realDivQuotientEquiv_mk_tmul (r : ℝ) (x : L) :
    realDivQuotientEquiv b (Submodule.Quotient.mk (r ⊗ₜ[ℤ] x)) =
      r ⊗ₜ[ℤ] leftNumericalQuotientMk b x := by rfl

/-- Action of `(TauCeti.realDivQuotientEquiv b).symm` on a pure tensor of a numerical class. -/
@[simp, grind =] theorem realDivQuotientEquiv_symm_tmul_mk (r : ℝ) (x : L) :
    (realDivQuotientEquiv b).symm (r ⊗ₜ[ℤ] leftNumericalQuotientMk b x) =
      Submodule.Quotient.mk (r ⊗ₜ[ℤ] x) := (realDivQuotientEquiv b).injective (by simp)

/-- Unconditionally as cardinals, the $\mathbb{Q}$- and $\mathbb{R}$-dimensions of the
scalar-extended left numerical quotients agree. -/
theorem rank_rat_leftNumericalQuotient_eq_rank_real :
    Module.rank ℚ (ℚ ⊗[ℤ] LeftNumericalQuotient b) =
      Module.rank ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b) := by
  rw [← LinearEquiv.rank_eq (ratToRealLeftNumericalEquiv b),
    Module.rank_baseChange (R := ℝ) (S := ℚ) (M' := ℚ ⊗[ℤ] LeftNumericalQuotient b),
    Cardinal.lift_uzero]

/-- When `TauCeti.LeftNumericalQuotient` is free over $\mathbb{Z}$, its cardinal $\mathbb{Z}$-rank
equals the $\mathbb{R}$-dimension of its real scalar extension. -/
theorem rank_int_leftNumericalQuotient_eq_rank_real [Module.Free ℤ (LeftNumericalQuotient b)] :
    Module.rank ℤ (LeftNumericalQuotient b) = Module.rank ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b) := by
  rw [Module.rank_baseChange (R := ℝ) (S := ℤ) (M' := LeftNumericalQuotient b), Cardinal.lift_uzero]

/-- **Picard number invariance from $\mathbb{Q}$ to $\mathbb{R}$**: `Module.finrank` agrees across
the rational and real numerical quotients. -/
theorem finrank_rat_leftNumericalQuotient_eq_finrank_real :
    Module.finrank ℚ (ℚ ⊗[ℤ] LeftNumericalQuotient b) =
      Module.finrank ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b) := by
  simp only [Module.finrank, rank_rat_leftNumericalQuotient_eq_rank_real]

/-- When `TauCeti.LeftNumericalQuotient` is finite and free over $\mathbb{Z}$, its integral
`Module.finrank` agrees with the $\mathbb{R}$-dimension of its real scalar extension. -/
theorem finrank_int_leftNumericalQuotient_eq_finrank_real
    [Module.Free ℤ (LeftNumericalQuotient b)] [Module.Finite ℤ (LeftNumericalQuotient b)] :
    Module.finrank ℤ (LeftNumericalQuotient b) =
      Module.finrank ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b) := by
  let B := Module.Free.chooseBasis ℤ (LeftNumericalQuotient b)
  rw [Module.finrank_eq_card_chooseBasisIndex ℤ (LeftNumericalQuotient b),
    Module.finrank_eq_card_basis (B.baseChange ℝ)]

/-- The **Mori cone** in $\mathbb{R} \otimes_{\mathbb{Z}} \mathrm{RightNumericalQuotient}(b)$
generated by the numerical classes of elements in $S \subseteq M$. -/
noncomputable def moriCone (S : Set M) : PointedCone ℝ (ℝ ⊗[ℤ] RightNumericalQuotient b) :=
  PointedCone.hull ℝ ((fun y ↦ (1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y) '' S)

/-- Definitional unfolding of `moriCone`. -/
theorem moriCone_def (S : Set M) : moriCone b S =
    PointedCone.hull ℝ ((fun y ↦ (1 : ℝ) ⊗ₜ[ℤ] rightNumericalQuotientMk b y) '' S) := by rfl

/-- The **nef cone** in $\mathbb{R} \otimes_{\mathbb{Z}} \mathrm{LeftNumericalQuotient}(b)$ dual to
$S \subseteq M$, consisting of classes $z$ pairing nonnegatively with all $y \in S$. -/
noncomputable def nefCone (S : Set M) : PointedCone ℝ (ℝ ⊗[ℤ] LeftNumericalQuotient b) where
  carrier := {z | ∀ y ∈ S, 0 ≤ realLeftNumericalPairing b z y}
  zero_mem' := by simp
  add_mem' {u v} hu hv y hy := by
    rw [map_add, LinearMap.add_apply]; exact add_nonneg (hu y hy) (hv y hy)
  smul_mem' c z hz y hy := by
    rw [← Nonneg.coe_smul, map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact mul_nonneg c.val_nonneg (hz y hy)

/-- Definitional unfolding of `nefCone`. -/
theorem nefCone_def (S : Set M) : (nefCone b S : Set (ℝ ⊗[ℤ] LeftNumericalQuotient b)) =
    {z | ∀ y ∈ S, 0 ≤ realLeftNumericalPairing b z y} := by rfl

/-- Membership characterization for `TauCeti.nefCone`. -/
@[simp, grind =] theorem mem_nefCone_iff {S : Set M} {z : ℝ ⊗[ℤ] LeftNumericalQuotient b} :
    z ∈ nefCone b S ↔ ∀ y ∈ S, 0 ≤ realLeftNumericalPairing b z y := Iff.rfl

/-- The nef cone dual to the empty set is the top cone `⊤`. -/
@[simp] theorem nefCone_empty : nefCone b ∅ = ⊤ := by ext z; simp

/-- Enlarging $S \subseteq M$ shrinks `TauCeti.nefCone` antitonically. -/
theorem nefCone_anti {S₁ S₂ : Set M} (h : S₁ ⊆ S₂) : nefCone b S₂ ≤ nefCone b S₁ :=
  fun _ hz y hy ↦ hz y (h hy)

/-- The nef cone dual to a union $S_1 \cup S_2$ is the infimum of the individual nef cones. -/
@[simp] theorem nefCone_union (S₁ S₂ : Set M) :
    nefCone b (S₁ ∪ S₂) = nefCone b S₁ ⊓ nefCone b S₂ := by ext z; simp [or_imp, forall_and]

/-- **Kleiman–Mori algebraic cone duality**: `TauCeti.nefCone` is `PointedCone.dual` of
`TauCeti.moriCone` with respect to `(TauCeti.numericalPairing b).baseChangePairing ℝ`. -/
theorem nefCone_eq_dual_moriCone (S : Set M) : nefCone b S =
    PointedCone.dual ((numericalPairing b).baseChangePairing ℝ).flip (moriCone b S) := by
  rw [moriCone_def, PointedCone.dual_hull]
  ext z; simp [baseChangePairing_numericalPairing_real_one_mk]

/-- Every element of `TauCeti.moriCone` pairs nonnegatively with `TauCeti.nefCone`. -/
theorem moriCone_le_dual_nefCone (S : Set M) :
    moriCone b S ≤ PointedCone.dual ((numericalPairing b).baseChangePairing ℝ) (nefCone b S) := by
  rw [nefCone_eq_dual_moriCone]; exact PointedCone.subset_dual_dual
end ScalarExtensionAndCones

section PullbackKunnethAndMultilinear

section ProjectionFormula
universe u₁ u₂ u₃ u₄ u₅
variable {R R₁ R₂ : Type*} {L : Type u₁} {M : Type u₂} {L' : Type u₃} {M' : Type u₄}
variable {P : Type u₅} [CommRing R] [CommRing R₁] [CommRing R₂]
variable [AddCommGroup L] [Module R₁ L] [AddCommGroup M] [Module R₂ M]
variable [AddCommGroup L'] [Module R₁ L'] [AddCommGroup M'] [Module R₂ M']
variable [AddCommGroup P] [Module R P] {ρ : R₁ →+* R} {σ : R₂ →+* R}
variable (b : L →ₛₗ[ρ] M →ₛₗ[σ] P) (b' : L' →ₛₗ[ρ] M' →ₛₗ[σ] P)
/-- Under $b'(f^* x, y) = b(x, f_* y)$, $f^*$ carries `leftRadical b` into `leftRadical b'`. -/
theorem leftRadical_le_comap_of_projection_formula (fPull : L →ₗ[R₁] L') (fPush : M' → M)
    (hproj : ∀ (x : L) (y : M'), b' (fPull x) y = b x (fPush y)) :
    leftRadical b ≤ (leftRadical b').comap fPull := by
  intro x hx; rw [Submodule.mem_comap, mem_leftRadical_iff]
  exact fun y ↦ (hproj x y).trans ((mem_leftRadical_iff b x).mp hx (fPush y))

/-- Under $b'(f^* x, y) = b(x, f_* y)$ with $f_*$ surjective, $(f^*)^{-1}(\mathrm{rad}_L(b')) =
\mathrm{rad}_L(b)$. -/
theorem comap_leftRadical_eq_of_projection_formula (fPull : L →ₗ[R₁] L') (fPush : M' → M)
    (hsurj : Function.Surjective fPush)
    (hproj : ∀ (x : L) (y : M'), b' (fPull x) y = b x (fPush y)) :
    (leftRadical b').comap fPull = leftRadical b := by
  refine le_antisymm (fun x hx ↦ ?_)
    (leftRadical_le_comap_of_projection_formula b b' fPull fPush hproj)
  rw [Submodule.mem_comap, mem_leftRadical_iff] at hx
  rw [mem_leftRadical_iff]; intro y; rcases hsurj y with ⟨y', rfl⟩; rw [← hproj]; exact hx y'

/-- Induced pullback linear map $\mathrm{LeftNumericalQuotient}(b) \to_{R_1}
\mathrm{LeftNumericalQuotient}(b')$ for $(f^*, f_*)$ satisfying $b'(f^* x, y) = b(x, f_* y)$. -/
def pullbackLeftNumericalMap (fPull : L →ₗ[R₁] L') (fPush : M' → M)
    (hproj : ∀ (x : L) (y : M'), b' (fPull x) y = b x (fPush y)) :
    LeftNumericalQuotient b →ₗ[R₁] LeftNumericalQuotient b' :=
  leftNumericalMap b b' fPull (leftRadical_le_comap_of_projection_formula b b' fPull fPush hproj)

/-- Definitional unfolding of `pullbackLeftNumericalMap`. -/
theorem pullbackLeftNumericalMap_def (fPull : L →ₗ[R₁] L') (fPush : M' → M)
    (hproj : ∀ (x : L) (y : M'), b' (fPull x) y = b x (fPush y)) :
    pullbackLeftNumericalMap b b' fPull fPush hproj =
      leftNumericalMap b b' fPull
        (leftRadical_le_comap_of_projection_formula b b' fPull fPush hproj) := by rfl

/-- Action of `TauCeti.pullbackLeftNumericalMap` on a numerical quotient class. -/
@[simp, grind =] theorem pullbackLeftNumericalMap_mk (fPull : L →ₗ[R₁] L') (fPush : M' → M)
    (hproj : ∀ (x : L) (y : M'), b' (fPull x) y = b x (fPush y)) (x : L) :
    pullbackLeftNumericalMap b b' fPull fPush hproj (leftNumericalQuotientMk b x) =
      leftNumericalQuotientMk b' (fPull x) := leftNumericalMap_mk b b' fPull _ x

/-- **Pullback injectivity under projection formula**: if $b'(f^* x, y) = b(x, f_* y)$ and
$f_* : M' \to M$ is surjective, then `TauCeti.pullbackLeftNumericalMap` is injective. -/
theorem pullbackLeftNumericalMap_injective (fPull : L →ₗ[R₁] L') (fPush : M' → M)
    (hsurj : Function.Surjective fPush)
    (hproj : ∀ (x : L) (y : M'), b' (fPull x) y = b x (fPush y)) :
    Function.Injective (pullbackLeftNumericalMap b b' fPull fPush hproj) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro q hq
  obtain ⟨x, rfl⟩ := leftNumericalQuotientMk_surjective b q
  rw [LinearMap.mem_ker, pullbackLeftNumericalMap_mk, leftNumericalQuotientMk_eq_zero_iff] at hq
  rwa [leftNumericalQuotientMk_eq_zero_iff,
    ← comap_leftRadical_eq_of_projection_formula b b' fPull fPush hsurj hproj]
end ProjectionFormula

section DualBasisKunneth
universe u₁ u₂ u₃
variable {R : Type*} {L : Type u₁} {M : Type u₂} {I : Type u₃}
variable [CommRing R] [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R M]
variable [Fintype I] [DecidableEq I] (b : L →ₗ[R] M →ₗ[R] R)

/-- **Dual-basis Künneth equivalence**: for finite dual families $H : I \to L$ and $C : I \to M$
with $b(H_i, C_j) = \delta_{i, j}$ spanning $L$ modulo `TauCeti.leftRadical`, evaluation against
$(C_i)_{i \in I}$ defines $\mathrm{LeftNumericalQuotient}(b) \simeq_R (I \to R)$. -/
def kunnethLeftNumericalEquiv (H : I → L) (C : I → M)
    (hHC : ∀ i j : I, b (H i) (C j) = if i = j then 1 else 0)
    (hSpan : ∀ x : L, ∃ c : I → R, x - ∑ i : I, c i • H i ∈ leftRadical b) :
    LeftNumericalQuotient b ≃ₗ[R] (I → R) where
  toFun q i := leftNumericalPairing b q (C i)
  invFun d := leftNumericalQuotientMk b (∑ i : I, d i • H i)
  map_add' _ _ := funext fun _ ↦ by simp
  map_smul' _ _ := funext fun _ ↦ by simp
  left_inv q := by
    obtain ⟨x, rfl⟩ := leftNumericalQuotientMk_surjective b q; rcases hSpan x with ⟨c, hc⟩
    have hc_eq : ∀ j : I, b x (C j) = c j := fun j ↦ by
      simpa [map_sub, LinearMap.sub_apply, sub_eq_zero, map_sum, LinearMap.sum_apply, hHC] using
        (mem_leftRadical_iff b _).mp hc (C j)
    simp only [leftNumericalPairing_mk, hc_eq]
    rw [leftNumericalQuotientMk_eq_iff, ← neg_sub, Submodule.neg_mem_iff]; exact hc
  right_inv d := funext fun j ↦ by simp [map_sum, LinearMap.sum_apply, hHC]

/-- Definitional unfolding of `kunnethLeftNumericalEquiv`. -/
theorem kunnethLeftNumericalEquiv_def (H : I → L) (C : I → M)
    (hHC : ∀ i j : I, b (H i) (C j) = if i = j then 1 else 0)
    (hSpan : ∀ x : L, ∃ c : I → R, x - ∑ i : I, c i • H i ∈ leftRadical b)
    (q : LeftNumericalQuotient b) :
    kunnethLeftNumericalEquiv b H C hHC hSpan q = fun i : I ↦ leftNumericalPairing b q (C i) := by
  rfl

/-- Action of `TauCeti.kunnethLeftNumericalEquiv` on a numerical quotient class. -/
@[simp, grind =] theorem kunnethLeftNumericalEquiv_mk (H : I → L) (C : I → M)
    (hHC : ∀ i j : I, b (H i) (C j) = if i = j then 1 else 0)
    (hSpan : ∀ x : L, ∃ c : I → R, x - ∑ i : I, c i • H i ∈ leftRadical b) (x : L) :
    kunnethLeftNumericalEquiv b H C hHC hSpan (leftNumericalQuotientMk b x) =
      fun i : I ↦ b x (C i) := funext fun i ↦ leftNumericalPairing_mk b x (C i)

/-- Action of `(TauCeti.kunnethLeftNumericalEquiv ...).symm` on a coordinate tuple. -/
@[simp, grind =] theorem kunnethLeftNumericalEquiv_symm_apply (H : I → L) (C : I → M)
    (hHC : ∀ i j : I, b (H i) (C j) = if i = j then 1 else 0)
    (hSpan : ∀ x : L, ∃ c : I → R, x - ∑ i : I, c i • H i ∈ leftRadical b) (d : I → R) :
    (kunnethLeftNumericalEquiv b H C hHC hSpan).symm d =
      leftNumericalQuotientMk b (∑ i : I, d i • H i) := by rfl
end DualBasisKunneth

section MultilinearDescent
universe u₁ u₂ u₃ u₄
variable {R R₀ R₂ : Type*} {L : Type u₁} {M : Type u₂} {Q : Type u₃} {P : Type u₄}
variable [CommRing R] [CommRing R₀] [CommRing R₂]
variable [AddCommGroup L] [Module R L] [AddCommGroup M] [Module R₂ M]
variable [AddCommGroup Q] [Module R₀ Q] [AddCommGroup P] [Module R P]
variable {ρ : R →+* R₀} {σ : R₂ →+* R₀} (b : L →ₛₗ[ρ] M →ₛₗ[σ] Q)

/-- A $k$-ary $R$-multilinear map $I : L^k \to P$ is **left-numerically invariant** if $I$ vanishes
whenever any coordinate lies in `TauCeti.leftRadical` of $b$. -/
def IsLeftNumericalInvariant {k : ℕ} (I : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) P)
    : Prop :=
  ∀ (m : Fin k → L) (i : Fin k) (d : L), d ∈ leftRadical b → I (Function.update m i d) = 0

/-- Definitional characterization of `TauCeti.IsLeftNumericalInvariant`. -/
@[grind =] theorem isLeftNumericalInvariant_iff {k : ℕ}
    (I : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) P) :
    IsLeftNumericalInvariant b I ↔
      ∀ (m : Fin k → L) (i : Fin k) (d : L), d ∈ leftRadical b → I (Function.update m i d) = 0 :=
  Iff.rfl

/-- Any $k$-ary multilinear map satisfying `TauCeti.IsLeftNumericalInvariant` takes equal values on
tuples agreeing coordinatewise modulo `TauCeti.leftRadical`. -/
theorem IsLeftNumericalInvariant.congr_of_sub_mem_leftRadical {k : ℕ}
    {I : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) P} (hI : IsLeftNumericalInvariant b I)
    {D₁ D₂ : Fin k → L} (hD : ∀ i : Fin k, D₁ i - D₂ i ∈ leftRadical b) : I D₁ = I D₂ := by
  have haux : ∀ n : ℕ, n ≤ k →
      I (fun i : Fin k ↦ if (i : ℕ) < n then D₁ i else D₂ i) = I D₂ := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      intro hn; let idx : Fin k := ⟨n, hn⟩
      let m : Fin k → L := fun i ↦ if (i : ℕ) < n then D₁ i else D₂ i
      have hupd1 : Function.update m idx (D₁ idx) =
          fun i : Fin k ↦ if (i : ℕ) < n + 1 then D₁ i else D₂ i := by
        ext i; by_cases hi : i = idx
        · subst hi; simp [idx]
        · have hne : (i : ℕ) ≠ n := fun h ↦ hi (Fin.ext h)
          have hiff : (i : ℕ) < n ↔ (i : ℕ) < n + 1 := by omega
          simp [Function.update_of_ne hi, m, hiff]
      have hupd2 : Function.update m idx (D₂ idx) = m := by
        ext i; by_cases hi : i = idx
        · subst hi; simp [m, idx]
        · simp [Function.update_of_ne hi]
      have hsub := I.map_update_sub m idx (D₁ idx) (D₂ idx)
      rw [hI m idx (D₁ idx - D₂ idx) (hD idx), hupd1, hupd2] at hsub
      exact (sub_eq_zero.mp hsub.symm).trans (ih (Nat.le_of_lt hn))
  simpa [Fin.is_lt] using haux k le_rfl

private theorem choose_sub_mem_leftRadical (q : LeftNumericalQuotient b) (x : L)
    (hq : q = leftNumericalQuotientMk b x) :
    Classical.choose (leftNumericalQuotientMk_surjective b q) - x ∈ leftRadical b := by
  rw [← leftNumericalQuotientMk_eq_iff,
    Classical.choose_spec (leftNumericalQuotientMk_surjective b q), hq]

private theorem apply_choose_update {k : ℕ} [DecidableEq (Fin k)]
    {I : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) P} (hI : IsLeftNumericalInvariant b I)
    (m : Fin k → LeftNumericalQuotient b) (i : Fin k) (q : LeftNumericalQuotient b) (x : L)
    (hq : q = leftNumericalQuotientMk b x) :
    I (fun j ↦ Classical.choose (leftNumericalQuotientMk_surjective b (Function.update m i q j))) =
      I (Function.update
        (fun j ↦ Classical.choose (leftNumericalQuotientMk_surjective b (m j))) i x) := by
  refine hI.congr_of_sub_mem_leftRadical b fun j ↦ ?_
  by_cases hj : j = i
  · subst hj; simpa using choose_sub_mem_leftRadical b q x hq
  · simp [Function.update_of_ne hj]

/-- Canonical descended $k$-ary multilinear map $\mathrm{LeftNumericalQuotient}(b)^k \to P$ of a
left-numerically invariant multilinear map $I : L^k \to P$. -/
noncomputable def descendLeftNumericalMultilinear {k : ℕ}
    (I : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) P) (hI : IsLeftNumericalInvariant b I) :
    MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ LeftNumericalQuotient b) P where
  toFun m := I (fun j ↦ Classical.choose (leftNumericalQuotientMk_surjective b (m j)))
  map_update_add' m i x y := by
    let rep := fun q ↦ Classical.choose (leftNumericalQuotientMk_surjective b q)
    have hmk : ∀ q, q = leftNumericalQuotientMk b (rep q) :=
      fun q ↦ (Classical.choose_spec (leftNumericalQuotientMk_surjective b q)).symm
    have hxy := apply_choose_update b hI m i (x + y) (rep x + rep y) <| by
      rw [map_add, ← hmk x, ← hmk y]
    rw [hxy, apply_choose_update b hI m i x _ (hmk x), apply_choose_update b hI m i y _ (hmk y),
      I.map_update_add]
  map_update_smul' m i c x := by
    let rep := fun q ↦ Classical.choose (leftNumericalQuotientMk_surjective b q)
    have hmk : ∀ q, q = leftNumericalQuotientMk b (rep q) :=
      fun q ↦ (Classical.choose_spec (leftNumericalQuotientMk_surjective b q)).symm
    have hcx := apply_choose_update b hI m i (c • x) (c • rep x) <| by rw [map_smul, ← hmk x]
    rw [hcx, apply_choose_update b hI m i x _ (hmk x), I.map_update_smul]

/-- Definitional unfolding of `descendLeftNumericalMultilinear`. -/
theorem descendLeftNumericalMultilinear_def {k : ℕ}
    (I : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) P) (hI : IsLeftNumericalInvariant b I)
    (m : Fin k → LeftNumericalQuotient b) : descendLeftNumericalMultilinear b I hI m =
      I (fun j ↦ Classical.choose (leftNumericalQuotientMk_surjective b (m j))) := by rfl

/-- Evaluation of `TauCeti.descendLeftNumericalMultilinear` on a tuple of quotient classes. -/
@[simp, grind =] theorem descendLeftNumericalMultilinear_mk {k : ℕ}
    (I : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) P) (hI : IsLeftNumericalInvariant b I)
    (D : Fin k → L) :
    descendLeftNumericalMultilinear b I hI (leftNumericalQuotientMk b ∘ D) = I D :=
  hI.congr_of_sub_mem_leftRadical b fun i ↦ choose_sub_mem_leftRadical b _ (D i) rfl

/-- `TauCeti.descendLeftNumericalMultilinear` is the unique $k$-ary multilinear map on
`TauCeti.LeftNumericalQuotient` agreeing with $I$ on quotient representatives. -/
theorem descendLeftNumericalMultilinear_unique {k : ℕ}
    (I : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) P) (hI : IsLeftNumericalInvariant b I)
    (J : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ LeftNumericalQuotient b) P)
    (hJ : ∀ D : Fin k → L, J (leftNumericalQuotientMk b ∘ D) = I D) :
    J = descendLeftNumericalMultilinear b I hI := by
  ext m; choose D hD using fun i ↦ leftNumericalQuotientMk_surjective b (m i)
  rw [show m = (leftNumericalQuotientMk b ∘ D) from funext fun i ↦ (hD i).symm, hJ D,
    descendLeftNumericalMultilinear_mk]

/-- Existence and uniqueness of $k$-ary multilinear descent to `TauCeti.LeftNumericalQuotient`. -/
theorem existsUnique_descendLeftNumericalMultilinear {k : ℕ}
    (I : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ L) P) (hI : IsLeftNumericalInvariant b I) :
    ∃! J : MultilinearMap (RingHom.id R) (fun _ : Fin k ↦ LeftNumericalQuotient b) P,
      ∀ D : Fin k → L, J (leftNumericalQuotientMk b ∘ D) = I D :=
  ⟨descendLeftNumericalMultilinear b I hI, descendLeftNumericalMultilinear_mk b I hI,
    descendLeftNumericalMultilinear_unique b I hI⟩
end MultilinearDescent

end PullbackKunnethAndMultilinear
end TauCeti

section CurveFamilyBridge
open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.LineBundleClass
universe u v
variable (k : Type u) [Field k] {X : Scheme.{u}} {ι : Type v} {C : ι → Scheme.{u}}
variable [∀ i, (C i).Over (Spec (.of k))] [∀ i, IsIntegral (C i)]
variable [∀ i, IsProper (C i ↘ Spec (.of k))] [∀ i, RelativeDimensionLE 1 (C i ↘ Spec (.of k))]
variable (f : ∀ i, C i ⟶ X)

/-- Canonical $\mathbb{Z}$-bilinear curve-family intersection pairing between
`Additive (LineBundleClass X)` and the free $1$-cycle group $\iota \to_0 \mathbb{Z}$. -/
noncomputable def curveFamilyPairing :
    Additive (LineBundleClass X) →ₗ[ℤ] (ι →₀ ℤ) →ₗ[ℤ] ℤ where
  toFun a := Finsupp.linearCombination ℤ (fun i ↦ intersectionNumberHom k (f i) a)
  map_add' _ _ := by ext i; simp
  map_smul' _ _ := by ext i; simp [zsmul_eq_mul]

/-- Definitional unfolding of `curveFamilyPairing`. -/
theorem curveFamilyPairing_def (a : Additive (LineBundleClass X)) : curveFamilyPairing k f a =
    Finsupp.linearCombination ℤ (fun i ↦ intersectionNumberHom k (f i) a) := by rfl

/-- Evaluation of `curveFamilyPairing` on a single-curve cycle `Finsupp.single i n`. -/
@[simp, grind =] theorem curveFamilyPairing_single (a : Additive (LineBundleClass X)) (i : ι)
    (n : ℤ) :
    curveFamilyPairing k f a (Finsupp.single i n) = n * intersectionNumber k (f i) a.toMul := by
  simp [curveFamilyPairing]

/-- Evaluation of `curveFamilyPairing` on a finite formal $1$-cycle combination. -/
theorem curveFamilyPairing_apply (a : Additive (LineBundleClass X)) (z : ι →₀ ℤ) :
    curveFamilyPairing k f a z = z.sum fun i n ↦ n * intersectionNumber k (f i) a.toMul := by
  simp [curveFamilyPairing, Finsupp.linearCombination_apply]

/-- Membership in the left radical of `curveFamilyPairing` is vanishing on every curve $C_i$. -/
theorem mem_leftRadical_curveFamilyPairing_iff (a : Additive (LineBundleClass X)) :
    a ∈ TauCeti.leftRadical (curveFamilyPairing k f) ↔
      ∀ i : ι, intersectionNumber k (f i) a.toMul = 0 := by
  rw [TauCeti.mem_leftRadical_iff]
  refine ⟨fun h i ↦ by simpa using h (Finsupp.single i 1), fun h z ↦ ?_⟩
  rw [curveFamilyPairing_apply, Finsupp.sum]; exact Finset.sum_eq_zero fun i _ ↦ by simp [h i]

/-- **Effective Cartier divisors meeting a curve family properly are nef**: if
$I = \mathcal{O}_X(-D)$ is effective Cartier on $X$ and pulls back to an effective Cartier divisor
on each curve $C_i$, then $1 \otimes [\mathcal{O}_X(D)]$ lies in `TauCeti.nefCone`. -/
theorem tmul_inv_mk_toInvertibleSheaf_mem_nefCone
    [∀ i, FiniteDimensional k (Cohomology (InvertibleSheaf.trivial (C i)).obj 0)]
    [∀ i, FiniteDimensional k (Cohomology (InvertibleSheaf.trivial (C i)).obj 1)]
    {I : X.IdealSheafData} (hI : I.IsEffectiveCartier)
    (hI' : ∀ i : ι, (I.comap (f i)).IsEffectiveCartier) :
    (1 : ℝ) ⊗ₜ[ℤ] TauCeti.leftNumericalQuotientMk (curveFamilyPairing k f)
        (Additive.ofMul (mk hI.toInvertibleSheaf)⁻¹) ∈
      TauCeti.nefCone (curveFamilyPairing k f) (Set.range fun i : ι ↦ Finsupp.single i 1) := by
  rw [TauCeti.mem_nefCone_iff]; rintro _ ⟨i, rfl⟩
  rw [TauCeti.realLeftNumericalPairing_tmul_mk, one_mul, curveFamilyPairing_single, one_mul,
    toMul_ofMul]
  exact_mod_cast intersectionNumber_inv_mk_toInvertibleSheaf_nonneg k (f i) hI (hI' i)
end TauCeti.AlgebraicGeometry.LineBundleClass
end CurveFamilyBridge

namespace MvPolynomial

section KleimanSnapperDefinitionsAndDegree
/-- Multi-indices $\alpha \in (\{0, \dots, r - 1\} \to_0 \mathbb{N})$ of weight
$\sum_{i=0}^{r-1} \alpha_i = d$. -/
noncomputable def homogMultiIndices (r d : ℕ) : Finset (Fin r →₀ ℕ) :=
  ((Fintype.piFinset fun _ : Fin r ↦ Finset.range (d + 1)).filter
    fun f ↦ ∑ i : Fin r, f i = d).map Finsupp.equivFunOnFinite.symm.toEmbedding

/-- Definitional unfolding of `homogMultiIndices`. -/
theorem homogMultiIndices_def (r d : ℕ) : homogMultiIndices r d =
    ((Fintype.piFinset fun _ : Fin r ↦ Finset.range (d + 1)).filter
      fun f ↦ ∑ i : Fin r, f i = d).map Finsupp.equivFunOnFinite.symm.toEmbedding := by rfl

/-- Membership characterization for `MvPolynomial.homogMultiIndices`. -/
@[simp, grind =] theorem mem_homogMultiIndices_iff {r d : ℕ} {α : Fin r →₀ ℕ} :
    α ∈ homogMultiIndices r d ↔ ∑ i : Fin r, α i = d := by
  simp only [homogMultiIndices, Finset.mem_map, Equiv.toEmbedding_apply, Finset.mem_filter,
    Fintype.mem_piFinset, Finset.mem_range]
  refine ⟨?_, fun h ↦ ⟨α, ⟨fun i ↦ ?_, h⟩, by ext i; simp⟩⟩
  · rintro ⟨g, ⟨_, hg⟩, rfl⟩; simpa using hg
  · have hi := Finset.single_le_sum (f := α) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i); omega

/-- Multi-indices $\alpha \in (\{0, \dots, r - 1\} \to_0 \mathbb{N})$ of weight
$\sum_{i=0}^{r-1} \alpha_i \le d$. -/
noncomputable def leMultiIndices (r d : ℕ) : Finset (Fin r →₀ ℕ) :=
  (Finset.range (d + 1)).biUnion (homogMultiIndices r)

/-- Definitional unfolding of `leMultiIndices`. -/
theorem leMultiIndices_def (r d : ℕ) :
    leMultiIndices r d = (Finset.range (d + 1)).biUnion (homogMultiIndices r) := by rfl

/-- Membership characterization for `MvPolynomial.leMultiIndices`. -/
@[simp, grind =] theorem mem_leMultiIndices_iff {r d : ℕ} {α : Fin r →₀ ℕ} :
    α ∈ leMultiIndices r d ↔ ∑ i : Fin r, α i ≤ d := by
  simp only [leMultiIndices, Finset.mem_biUnion, Finset.mem_range, mem_homogMultiIndices_iff]
  exact ⟨fun ⟨k, hk, heq⟩ ↦ by omega, fun h ↦ ⟨∑ i : Fin r, α i, by omega, rfl⟩⟩

variable {R : Type*} [CommRing R]

/-- Homogeneous degree-$d$ $r$-variable Kleiman–Snapper polynomial
$\sum_{|\alpha| = d} c_\alpha X^\alpha \in R[X_0, \dots, X_{r-1}]$. -/
noncomputable def snapperHomogPoly (r d : ℕ) (c : (Fin r →₀ ℕ) → R) : MvPolynomial (Fin r) R :=
  ∑ α ∈ homogMultiIndices r d, monomial α (c α)

/-- Definitional unfolding of `snapperHomogPoly`. -/
theorem snapperHomogPoly_def (r d : ℕ) (c : (Fin r →₀ ℕ) → R) :
    snapperHomogPoly r d c = ∑ α ∈ homogMultiIndices r d, monomial α (c α) := by rfl

/-- Degree-$\le d$ $r$-variable Kleiman–Snapper polynomial
$\sum_{|\alpha| \le d} c_\alpha X^\alpha \in R[X_0, \dots, X_{r-1}]$. -/
noncomputable def snapperPoly (r d : ℕ) (c : (Fin r →₀ ℕ) → R) : MvPolynomial (Fin r) R :=
  ∑ α ∈ leMultiIndices r d, monomial α (c α)

/-- Definitional unfolding of `snapperPoly`. -/
theorem snapperPoly_def (r d : ℕ) (c : (Fin r →₀ ℕ) → R) :
    snapperPoly r d c = ∑ α ∈ leMultiIndices r d, monomial α (c α) := by rfl

/-- Coefficient extraction for `MvPolynomial.snapperHomogPoly`. -/
@[simp, grind =] theorem coeff_snapperHomogPoly (r d : ℕ) (c : (Fin r →₀ ℕ) → R) (α : Fin r →₀ ℕ) :
    (snapperHomogPoly r d c).coeff α = if α ∈ homogMultiIndices r d then c α else 0 := by
  simp [snapperHomogPoly, coeff_monomial]

/-- Coefficient extraction for `MvPolynomial.snapperPoly`. -/
@[simp, grind =] theorem coeff_snapperPoly (r d : ℕ) (c : (Fin r →₀ ℕ) → R) (α : Fin r →₀ ℕ) :
    (snapperPoly r d c).coeff α = if α ∈ leMultiIndices r d then c α else 0 := by
  simp [snapperPoly, coeff_monomial]

/-- Evaluation formula for `MvPolynomial.snapperHomogPoly`. -/
@[simp, grind =] theorem eval_snapperHomogPoly (r d : ℕ) (c : (Fin r →₀ ℕ) → R) (v : Fin r → R) :
    eval v (snapperHomogPoly r d c) =
      ∑ α ∈ homogMultiIndices r d, c α * ∏ i : Fin r, v i ^ α i := by
  rw [snapperHomogPoly, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

/-- Evaluation formula for `MvPolynomial.snapperPoly`. -/
@[simp, grind =] theorem eval_snapperPoly (r d : ℕ) (c : (Fin r →₀ ℕ) → R) (v : Fin r → R) :
    eval v (snapperPoly r d c) = ∑ α ∈ leMultiIndices r d, c α * ∏ i : Fin r, v i ^ α i := by
  rw [snapperPoly, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by
    rw [eval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _)]

/-- Decomposition of `MvPolynomial.snapperPoly` into its homogeneous components. -/
theorem snapperPoly_eq_sum_snapperHomogPoly (r d : ℕ) (c : (Fin r →₀ ℕ) → R) :
    snapperPoly r d c = ∑ k ∈ Finset.range (d + 1), snapperHomogPoly r k c := by
  rw [snapperPoly, leMultiIndices, Finset.sum_biUnion]
  · rfl
  · intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun α h₁ h₂ ↦ ?_
    rw [mem_homogMultiIndices_iff] at h₁ h₂; exact hne (h₁.symm.trans h₂)

/-- Every `MvPolynomial.snapperHomogPoly` of parameter $d$ is homogeneous of degree $d$. -/
theorem isHomogeneous_snapperHomogPoly (r d : ℕ) (c : (Fin r →₀ ℕ) → R) :
    IsHomogeneous (snapperHomogPoly r d c) d := by
  refine IsHomogeneous.sum _ _ d fun α hα ↦ isHomogeneous_monomial (c α) ?_
  rw [Finsupp.degree_eq_sum]; exact mem_homogMultiIndices_iff.mp hα

private theorem snapperHomogPoly_ne_zero_of_exists {r d : ℕ} {c : (Fin r →₀ ℕ) → R}
    (h : ∃ α ∈ homogMultiIndices r d, c α ≠ 0) : snapperHomogPoly r d c ≠ 0 := by
  rcases h with ⟨α, hα, hc⟩; intro h0
  have := congr_arg (fun p : MvPolynomial (Fin r) R ↦ p.coeff α) h0; simp [hα, hc] at this

/-- Sharp total degree of `MvPolynomial.snapperHomogPoly` under a nonzero degree-$d$ witness. -/
theorem totalDegree_snapperHomogPoly_eq {r d : ℕ} {c : (Fin r →₀ ℕ) → R}
    (h : ∃ α ∈ homogMultiIndices r d, c α ≠ 0) : (snapperHomogPoly r d c).totalDegree = d :=
  (isHomogeneous_snapperHomogPoly r d c).totalDegree (snapperHomogPoly_ne_zero_of_exists h)

/-- The total degree of `MvPolynomial.snapperPoly` is at most $d$. -/
theorem totalDegree_snapperPoly_le (r d : ℕ) (c : (Fin r →₀ ℕ) → R) :
    (snapperPoly r d c).totalDegree ≤ d := by
  rw [snapperPoly_eq_sum_snapperHomogPoly]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  by_cases h0 : snapperHomogPoly r k c = 0
  · rw [h0, totalDegree_zero]; exact Nat.zero_le d
  · rw [(isHomogeneous_snapperHomogPoly r k c).totalDegree h0]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hk)

/-- **Sharp total degree of `MvPolynomial.snapperPoly`** under a nonzero degree-$d$ witness. -/
theorem totalDegree_snapperPoly_eq {r d : ℕ} {c : (Fin r →₀ ℕ) → R}
    (h : ∃ α ∈ homogMultiIndices r d, c α ≠ 0) : (snapperPoly r d c).totalDegree = d := by
  refine le_antisymm (totalDegree_snapperPoly_le r d c) ?_; rcases h with ⟨α, hα, hc⟩
  have hsum : ∑ i : Fin r, α i = d := mem_homogMultiIndices_iff.mp hα
  have hmem : α ∈ (snapperPoly r d c).support := by simp [hsum.le, hc]
  have hle := le_totalDegree hmem; rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), hsum] at hle

/-- For $d \ge 1$, `snapperPoly` has total degree $d$ iff some degree-$d$ coefficient is nonzero. -/
theorem totalDegree_snapperPoly_eq_iff {r d : ℕ} (hd : 1 ≤ d) (c : (Fin r →₀ ℕ) → R) :
    (snapperPoly r d c).totalDegree = d ↔ ∃ α ∈ homogMultiIndices r d, c α ≠ 0 := by
  refine ⟨fun hdeg ↦ ?_, totalDegree_snapperPoly_eq⟩
  by_contra hno; push Not at hno
  have hlt : (snapperPoly r d c).totalDegree ≤ d - 1 := by
    rw [totalDegree, Finset.sup_le_iff]; intro α hα; rw [mem_support_iff, coeff_snapperPoly] at hα
    by_cases hm : α ∈ leMultiIndices r d
    · simp only [hm, ite_true] at hα
      have hle : ∑ i : Fin r, α i ≤ d := mem_leMultiIndices_iff.mp hm
      have hne : ∑ i : Fin r, α i ≠ d := fun heq ↦
        hα (hno α (mem_homogMultiIndices_iff.mpr heq))
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]; omega
    · simp [hm] at hα
  omega
end KleimanSnapperDefinitionsAndDegree

section IdentityTheoremAndHilbertBridge
/-- **Multivariate polynomial identity theorem on $\mathbb{N}^\sigma$** over a characteristic-zero
integral domain. -/
theorem funext_natCast {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {σ : Type*}
    {p q : MvPolynomial σ R}
    (h : ∀ u : σ → ℕ, eval (fun i ↦ (u i : R)) p = eval (fun i ↦ (u i : R)) q) : p = q := by
  refine funext_set (fun _ : σ ↦ Set.range (Nat.cast : ℕ → R))
    (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
  choose u hu using fun i ↦ hx i (Set.mem_univ i)
  rw [show x = fun i : σ ↦ (u i : R) from _root_.funext fun i ↦ (hu i).symm]; exact h u

/-- Equality of polynomials over a characteristic-zero domain iff equal on $\mathbb{N}^\sigma$. -/
theorem funext_natCast_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {σ : Type*}
    {p q : MvPolynomial σ R} :
    p = q ↔ ∀ u : σ → ℕ, eval (fun i ↦ (u i : R)) p = eval (fun i ↦ (u i : R)) q :=
  ⟨fun h _ ↦ by rw [h], funext_natCast⟩

/-- **Multivariate polynomial identity theorem on $\mathbb{Z}^\sigma$** over a characteristic-zero
integral domain. -/
theorem funext_intCast {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {σ : Type*}
    {p q : MvPolynomial σ R}
    (h : ∀ u : σ → ℤ, eval (fun i ↦ (u i : R)) p = eval (fun i ↦ (u i : R)) q) : p = q :=
  funext_natCast fun u ↦ by simpa using h fun i ↦ (u i : ℤ)

/-- Equality of polynomials over a characteristic-zero domain iff equal on $\mathbb{Z}^\sigma$. -/
theorem funext_intCast_iff {R : Type*} [CommRing R] [IsDomain R] [CharZero R] {σ : Type*}
    {p q : MvPolynomial σ R} :
    p = q ↔ ∀ u : σ → ℤ, eval (fun i ↦ (u i : R)) p = eval (fun i ↦ (u i : R)) q :=
  ⟨fun h _ ↦ by rw [h], funext_intCast⟩

/-- Multi-bundle projective Kleiman–Snapper polynomial obtained by substituting
$\sum_{i=0}^{r-1} a_i X_i$ into `Polynomial.preHilbertPoly`. -/
noncomputable def projectiveSnapperPoly (F : Type*) [Field F] {r : ℕ} (d : ℕ)
    (a : Fin r → F) : MvPolynomial (Fin r) F :=
  Polynomial.aeval (∑ i : Fin r, C (a i) * X i) (Polynomial.preHilbertPoly F d 0)

/-- Definitional unfolding of `projectiveSnapperPoly`. -/
theorem projectiveSnapperPoly_def (F : Type*) [Field F] {r : ℕ} (d : ℕ) (a : Fin r → F) :
    projectiveSnapperPoly F d a =
      Polynomial.aeval (∑ i : Fin r, C (a i) * X i) (Polynomial.preHilbertPoly F d 0) := by rfl

/-- Evaluation of `MvPolynomial.projectiveSnapperPoly` at a vector $v \in F^r$. -/
@[simp, grind =] theorem eval_projectiveSnapperPoly (F : Type*) [Field F] {r : ℕ} (d : ℕ)
    (a v : Fin r → F) : eval v (projectiveSnapperPoly F d a) =
      (Polynomial.preHilbertPoly F d 0).eval (∑ i : Fin r, a i * v i) := by
  rw [projectiveSnapperPoly, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have hcomp : (eval v).comp C = RingHom.id F := by ext x; simp
  simp [hcomp]

/-- At natural-number degrees $a_i$ and twists $u_i$ over a characteristic-zero field $F$,
`MvPolynomial.projectiveSnapperPoly` evaluates to $\binom{\sum_i a_i u_i + d}{d}$. -/
theorem eval_projectiveSnapperPoly_natCast (F : Type*) [Field F] [CharZero F] {r : ℕ} (d : ℕ)
    (a u : Fin r → ℕ) :
    eval (fun i ↦ (u i : F)) (projectiveSnapperPoly F d (fun i ↦ (a i : F))) =
      (((∑ i : Fin r, a i * u i) + d).choose d : F) := by
  rw [eval_projectiveSnapperPoly]
  have hcast : (∑ i : Fin r, (a i : F) * (u i : F)) = ((∑ i : Fin r, a i * u i : ℕ) : F) := by
    push_cast; rfl
  rw [hcast, Polynomial.preHilbertPoly_eq_choose_add_sub F d (Nat.zero_le _), Nat.sub_zero]

/-- Over a characteristic-zero field $F$, `projectiveSnapperPoly` has total degree at most $d$. -/
theorem totalDegree_projectiveSnapperPoly_le (F : Type*) [Field F] [CharZero F] {r : ℕ} (d : ℕ)
    (a : Fin r → F) : (projectiveSnapperPoly F d a).totalDegree ≤ d := by
  rw [projectiveSnapperPoly]
  set L : MvPolynomial (Fin r) F := ∑ i : Fin r, C (a i) * X i
  set P : Polynomial F := Polynomial.preHilbertPoly F d 0
  have hL : L.totalDegree ≤ 1 := (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun i _ ↦ by
    refine (totalDegree_mul _ _).trans ?_; rw [totalDegree_C, totalDegree_X, zero_add]
  rw [P.as_sum_range_C_mul_X_pow, Polynomial.natDegree_preHilbertPoly F d 0, map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun k hk ↦ ?_)
  rw [Finset.mem_range] at hk; rw [map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X]
  refine (totalDegree_mul _ _).trans ?_
  rw [show (algebraMap F (MvPolynomial (Fin r) F) (P.coeff k)).totalDegree = 0 from
    totalDegree_C (P.coeff k), zero_add]
  exact (totalDegree_pow L k).trans ((Nat.mul_le_mul_left k hL).trans (by omega))
end IdentityTheoremAndHilbertBridge

section AsymptoticRayPositivity
private theorem eval_snapperHomogPoly_smul {R : Type*} [CommRing R] (r k : ℕ)
    (c : (Fin r →₀ ℕ) → R) (x : R) (v : Fin r → R) :
    eval (fun i ↦ x * v i) (snapperHomogPoly r k c) =
      eval v (snapperHomogPoly r k c) * x ^ k := by
  rw [eval_snapperHomogPoly, eval_snapperHomogPoly, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  have hsum := mem_homogMultiIndices_iff.mp hα
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum]; ring

/-- Expansion of `snapperPoly` along $i \mapsto x v_i$ into homogeneous ray coefficients. -/
theorem eval_snapperPoly_smul {R : Type*} [CommRing R] (r d : ℕ)
    (c : (Fin r →₀ ℕ) → R) (x : R) (v : Fin r → R) :
    eval (fun i ↦ x * v i) (snapperPoly r d c) =
      ∑ k ∈ Finset.range (d + 1), eval v (snapperHomogPoly r k c) * x ^ k := by
  rw [snapperPoly_eq_sum_snapperHomogPoly, map_sum]
  exact Finset.sum_congr rfl fun k _ ↦ eval_snapperHomogPoly_smul r k c x v

/-- **Normalized Kleiman–Snapper asymptotic ray limit**: for $P = \mathrm{snapperPoly}(r, d, c)$
over $\mathbb{R}$ and any ray $v \in \mathbb{R}^r$, $P(m v) / m^d \to P_d(v)$ as $m \to \infty$. -/
theorem tendsto_eval_snapperPoly_div_pow (r d : ℕ) (c : (Fin r →₀ ℕ) → ℝ) (v : Fin r → ℝ) :
    Filter.Tendsto
      (fun m : ℕ ↦ eval (fun i ↦ (m : ℝ) * v i) (snapperPoly r d c) / (m : ℝ) ^ d)
      Filter.atTop (nhds (eval v (snapperHomogPoly r d c))) := by
  have hlow : ∀ n : ℕ, n ≤ d → Filter.Tendsto
      (fun m : ℕ ↦ ∑ k ∈ Finset.range n, eval v (snapperHomogPoly r k c) * ((m : ℝ) ^ (d - k))⁻¹)
      Filter.atTop (nhds 0) := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      intro hn
      have hpow0 : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ)⁻¹) ^ (d - n))
          Filter.atTop (nhds ((0 : ℝ) ^ (d - n))) :=
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).pow (d - n)
      have hpow : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) ^ (d - n))⁻¹) Filter.atTop (nhds 0) := by
        simpa [inv_pow, zero_pow (Nat.sub_ne_zero_of_lt hn)] using hpow0
      have hterm : Filter.Tendsto
          (fun m : ℕ ↦ eval v (snapperHomogPoly r n c) * ((m : ℝ) ^ (d - n))⁻¹)
          Filter.atTop (nhds 0) := by simpa using hpow.const_mul (eval v (snapperHomogPoly r n c))
      simpa [Finset.sum_range_succ] using (ih (Nat.le_of_lt hn)).add hterm
  have hmain : Filter.Tendsto
      (fun m : ℕ ↦ (∑ k ∈ Finset.range d,
          eval v (snapperHomogPoly r k c) * ((m : ℝ) ^ (d - k))⁻¹) +
        eval v (snapperHomogPoly r d c))
      Filter.atTop (nhds (eval v (snapperHomogPoly r d c))) := by
    simpa using (hlow d le_rfl).add_const (eval v (snapperHomogPoly r d c))
  refine hmain.congr' ?_; filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [eval_snapperPoly_smul, Finset.sum_range_succ, add_div,
    mul_div_cancel_right₀ _ (pow_ne_zero d hm0)]
  congr 1; rw [div_eq_mul_inv, Finset.sum_mul]; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hpow_eq : (m : ℝ) ^ d = (m : ℝ) ^ k * (m : ℝ) ^ (d - k) := by
    rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt (Finset.mem_range.mp hk))]
  rw [hpow_eq, mul_inv, ← mul_assoc, mul_inv_cancel_right₀ (pow_ne_zero k hm0)]

/-- When $d \ge 1$ and $P_d(v) > 0$, $P(m v) \to +\infty$ as $m \to \infty$ in $\mathbb{N}$
regardless of the signs of lower-degree terms. -/
theorem tendsto_eval_snapperPoly_atTop {r d : ℕ} (hd : 1 ≤ d) (c : (Fin r →₀ ℕ) → ℝ)
    (v : Fin r → ℝ) (hlead : 0 < eval v (snapperHomogPoly r d c)) :
    Filter.Tendsto (fun m : ℕ ↦ eval (fun i ↦ (m : ℝ) * v i) (snapperPoly r d c))
      Filter.atTop Filter.atTop := by
  have hev := (tendsto_eval_snapperPoly_div_pow r d c v).eventually
    (Ioi_mem_nhds (half_lt_self hlead))
  have hpow : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ d) Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono (fun m : ℕ ↦ ?_) tendsto_natCast_atTop_atTop
    by_cases hm : m = 0
    · subst hm; rw [Nat.cast_zero, zero_pow (by omega)]
    · exact le_self_pow₀ (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm) (by omega)
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_
    (Filter.Tendsto.const_mul_atTop (half_pos hlead) hpow)
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with m hm hm1
  exact le_of_lt ((lt_div_iff₀ (pow_pos (by exact_mod_cast hm1) d)).mp hm)

/-- **Unconditional eventual positivity along positive-intersection rays**: when $d \ge 1$ and
$P_d(v) > 0$, there exists $M_0 \in \mathbb{N}$ such that $P(m v) > 0$ for all $m \ge M_0$. -/
theorem exists_nat_eval_snapperPoly_pos {r d : ℕ} (hd : 1 ≤ d) (c : (Fin r →₀ ℕ) → ℝ)
    (v : Fin r → ℝ) (hlead : 0 < eval v (snapperHomogPoly r d c)) :
    ∃ M₀ : ℕ, ∀ m ≥ M₀, 0 < eval (fun i ↦ (m : ℝ) * v i) (snapperPoly r d c) :=
  Filter.eventually_atTop.mp ((tendsto_eval_snapperPoly_atTop hd c v hlead).eventually_gt_atTop 0)
end AsymptoticRayPositivity
end MvPolynomial

section Witnesses

namespace TauCeti
/-- Concrete $\mathbb{Z}$-bilinear pairing $((a, b), n) \mapsto a n$ on $(\mathbb{Z} \times
\mathbb{Z}) \times \mathbb{Z}$, with left radical $\{0\} \times \mathbb{Z}$. -/
def fstIntPairing : (ℤ × ℤ) →ₗ[ℤ] ℤ →ₗ[ℤ] ℤ :=
  (LinearMap.mul ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ)

/-- Definitional unfolding of `fstIntPairing`. -/
theorem fstIntPairing_def : fstIntPairing = (LinearMap.mul ℤ ℤ).comp (LinearMap.fst ℤ ℤ ℤ) := by rfl

/-- Evaluation of `TauCeti.fstIntPairing`. -/
@[simp, grind =] theorem fstIntPairing_apply (p : ℤ × ℤ) (n : ℤ) :
    fstIntPairing p n = p.1 * n := by rfl

/-- Distinct elements $(1, 2)$ and $(1, 5)$ have equal numerical classes under `fstIntPairing`. -/
theorem leftNumericalQuotientMk_fstIntPairing_eq :
    leftNumericalQuotientMk fstIntPairing (1, 2) =
      leftNumericalQuotientMk fstIntPairing (1, 5) := by
  rw [leftNumericalQuotientMk_eq_iff, mem_leftRadical_iff]; intro n; simp

/-- Elements $(1, 0)$ and $(2, 0)$ have distinct numerical classes under `fstIntPairing`. -/
theorem leftNumericalQuotientMk_fstIntPairing_ne :
    leftNumericalQuotientMk fstIntPairing (1, 0) ≠
      leftNumericalQuotientMk fstIntPairing (2, 0) := by
  rw [ne_eq, leftNumericalQuotientMk_eq_iff, mem_leftRadical_iff]
  intro h; have h1 := h 1; revert h1; decide

/-- Positive witness for `TauCeti.nefCone` under `TauCeti.fstIntPairing`. -/
theorem tmul_fstIntPairing_mem_nefCone :
    (1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk fstIntPairing (1, 2) ∈
      nefCone fstIntPairing ({1} : Set ℤ) := by rw [mem_nefCone_iff]; rintro y rfl; simp

/-- Negative witness for `TauCeti.nefCone` under `TauCeti.fstIntPairing`. -/
theorem neg_tmul_fstIntPairing_notMem_nefCone :
    (-1 : ℝ) ⊗ₜ[ℤ] leftNumericalQuotientMk fstIntPairing (1, 2) ∉
      nefCone fstIntPairing ({1} : Set ℤ) := by
  rw [mem_nefCone_iff]; intro h; have h1 := h 1 rfl; norm_num at h1

/-- $2$-ary $\mathbb{Z}$-multilinear form $((a_0, b_0), (a_1, b_1)) \mapsto a_0 a_1$. -/
def fstProdMultilinear : MultilinearMap (RingHom.id ℤ) (fun _ : Fin 2 ↦ ℤ × ℤ) ℤ :=
  (MultilinearMap.mkPiAlgebraFin ℤ 2 ℤ).compLinearMap fun _ ↦ LinearMap.fst ℤ ℤ ℤ

/-- Evaluation of `TauCeti.fstProdMultilinear`. -/
@[simp, grind =] theorem fstProdMultilinear_apply (m : Fin 2 → ℤ × ℤ) :
    fstProdMultilinear m = (m 0).1 * (m 1).1 := by simp [fstProdMultilinear]

/-- Positive witness for `TauCeti.IsLeftNumericalInvariant` on $\mathbb{Z} \times \mathbb{Z}$. -/
theorem isLeftNumericalInvariant_fstProdMultilinear :
    IsLeftNumericalInvariant fstIntPairing fstProdMultilinear := by
  intro m i d hd
  have hd0 : d.1 = 0 := by simpa using (mem_leftRadical_iff fstIntPairing d).mp hd 1
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [hd0]

/-- $2$-ary $\mathbb{Z}$-multilinear form $((a_0, b_0), (a_1, b_1)) \mapsto b_0 b_1$. -/
def sndProdMultilinear : MultilinearMap (RingHom.id ℤ) (fun _ : Fin 2 ↦ ℤ × ℤ) ℤ :=
  (MultilinearMap.mkPiAlgebraFin ℤ 2 ℤ).compLinearMap fun _ ↦ LinearMap.snd ℤ ℤ ℤ

/-- Evaluation of `TauCeti.sndProdMultilinear`. -/
@[simp, grind =] theorem sndProdMultilinear_apply (m : Fin 2 → ℤ × ℤ) :
    sndProdMultilinear m = (m 0).2 * (m 1).2 := by simp [sndProdMultilinear]

/-- Negative non-tautology witness for `TauCeti.IsLeftNumericalInvariant`. -/
theorem not_isLeftNumericalInvariant_sndProdMultilinear :
    ¬ IsLeftNumericalInvariant fstIntPairing sndProdMultilinear := by
  intro h
  have hmem : ((0 : ℤ), (1 : ℤ)) ∈ leftRadical fstIntPairing := by
    rw [mem_leftRadical_iff]; intro n; simp
  have h0 := h (fun _ ↦ (0, 1)) 0 (0, 1) hmem; revert h0; decide
end TauCeti

namespace MvPolynomial
/-- Concrete quadratic Kleiman–Snapper polynomial $X_0^2 - 5 \in \mathbb{R}[X_0]$. -/
noncomputable def quadraticMinusFiveSnapper : MvPolynomial (Fin 1) ℝ :=
  snapperPoly 1 2 (fun α ↦ if α = Finsupp.single 0 2 then 1 else if α = 0 then -5 else 0)

/-- Definitional unfolding of `quadraticMinusFiveSnapper`. -/
theorem quadraticMinusFiveSnapper_def : quadraticMinusFiveSnapper =
    snapperPoly 1 2 (fun α ↦ if α = Finsupp.single 0 2 then 1 else if α = 0 then -5 else 0) := by
  rfl

private theorem homogMultiIndices_one (k : ℕ) :
    homogMultiIndices 1 k = {Finsupp.single 0 k} := by
  ext α; simp only [mem_homogMultiIndices_iff, Fin.sum_univ_one, Finset.mem_singleton]
  refine ⟨fun h ↦ Finsupp.ext fun i ↦ ?_, fun h ↦ by simp [h]⟩
  rw [Subsingleton.elim i 0, h, Finsupp.single_eq_same]

/-- `MvPolynomial.quadraticMinusFiveSnapper` coincides with $X_0^2 - 5$ in $\mathbb{R}[X_0]$. -/
theorem quadraticMinusFiveSnapper_eq : quadraticMinusFiveSnapper = X 0 ^ 2 - C 5 := by
  refine funext_natCast fun u ↦ ?_
  have h02 : (0 : Fin 1 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h ↦ by simpa using Finsupp.ext_iff.mp h 0
  have h12 : Finsupp.single (0 : Fin 1) 1 ≠ Finsupp.single 0 2 := fun h ↦ by
    simpa using Finsupp.ext_iff.mp h 0
  have h10 : Finsupp.single (0 : Fin 1) 1 ≠ 0 := fun h ↦ by simpa using Finsupp.ext_iff.mp h 0
  rw [quadraticMinusFiveSnapper_def, snapperPoly_eq_sum_snapperHomogPoly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, map_add,
    eval_snapperHomogPoly, homogMultiIndices_one, Finset.sum_singleton, Fin.prod_univ_one,
    Finsupp.single_zero, FunLike.coe_zero, Pi.zero_apply, pow_zero, mul_one,
    Finsupp.single_eq_same, h02, h12, h10, ite_true, ite_false, zero_mul, add_zero, map_sub,
    map_pow, eval_X, eval_C]
  ring

/-- `MvPolynomial.quadraticMinusFiveSnapper` has total degree $2$. -/
theorem totalDegree_quadraticMinusFiveSnapper : quadraticMinusFiveSnapper.totalDegree = 2 :=
  totalDegree_snapperPoly_eq ⟨Finsupp.single 0 2, by simp, by simp⟩

/-- At $0$, `MvPolynomial.quadraticMinusFiveSnapper` evaluates to $-5 < 0$. -/
theorem eval_quadraticMinusFiveSnapper_zero_neg : eval 0 quadraticMinusFiveSnapper < 0 := by
  rw [quadraticMinusFiveSnapper_eq]; norm_num

/-- `MvPolynomial.quadraticMinusFiveSnapper` is strictly positive at $(m)$ for every $m \ge 3$. -/
theorem eval_quadraticMinusFiveSnapper_pos_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    0 < eval (fun _ ↦ (m : ℝ)) quadraticMinusFiveSnapper := by
  rw [quadraticMinusFiveSnapper_eq]; simp only [map_sub, map_pow, eval_X, eval_C]
  have hmR : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  nlinarith
end MvPolynomial

end Witnesses

end

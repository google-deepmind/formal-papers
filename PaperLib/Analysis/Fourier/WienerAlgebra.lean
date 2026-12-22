module

public import TauCeti.Analysis.Sobolev.Circle.Basic

import Mathlib.Analysis.CStarAlgebra.GelfandDuality
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Fourier.AddCircle
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Topology.Algebra.InfiniteSum.DiscreteConvolution

/-!
# Discrete $\ell^1(G)$ Convolution $\star$-Algebras, the Wiener Algebra, and Wiener's $1/f$ Theorem

This module constructs the discrete unital Banach $\star$-algebra `AddLpOneAlgebra G` on any
additive group `G` (wrapping `lp (fun _ : G ↦ ℂ) 1` via `toConv`/`ofConv` so group involution does
not collide with Mathlib's pointwise `Star` on `lp`), develops the Wiener algebra
`AddCircle.wienerSubalgebra T` (`T > 0`) and its unital $\star$-isomorphism with `AddLpOneAlgebra ℤ`
via Fourier synthesis, bridges Bernstein's supercritical Sobolev embedding (`s > 1 / 2`) from
`TauCeti.CircleSobolev s ℂ`, classifies all Gelfand characters of `AddLpOneAlgebra ℤ` and
`AddCircle.wienerSubalgebra T`, and proves Wiener's $1/f$ Tauberian invertibility theorem with
explicit separating witnesses on `UnitAddCircle`.

## Main declarations

* `DiscreteConvolution.AddLpOneAlgebra`,
  `DiscreteConvolution.AddLpOneAlgebra.linearIsometryEquiv`,
  `DiscreteConvolution.AddLpOneAlgebra.single`: discrete $\ell^1(G, ℂ)$ unital Banach
  $\star$-algebra on `[AddGroup G]` (`NormedCommRing` on `[AddCommGroup G]`).
* `AddCircle.HasAbsSummableFourier`, `AddCircle.wienerNorm`, `AddCircle.wienerSubalgebra`,
  `AddCircle.fourierSynthesis`, `AddCircle.fourierSynthesisStarAlgEquiv`: Wiener $\star$-subalgebra
  of `C(AddCircle T, ℂ)` and its unital $\star$-isomorphism with `AddLpOneAlgebra ℤ`.
* `AddCircle.circleSobolevToLpOne`, `AddCircle.toContinuousMap_mem_wienerSubalgebra`,
  `AddCircle.wienerNorm_toContinuousMap_le`: Bernstein's supercritical Sobolev embedding.
* `DiscreteConvolution.AddLpOneAlgebra.circleCharAlgHom`,
  `DiscreteConvolution.AddLpOneAlgebra.algHomEquivCircle`,
  `AddCircle.existsUnique_addLpOne_algHom_eq_fourierSynthesis`,
  `AddCircle.existsUnique_wienerSubalgebra_algHom_eq_eval`, `AddCircle.wienerAlgHomEquivAddCircle`:
  Gelfand character classification and automatic $\star$-preservation.
* `AddCircle.isUnit_iff_forall_fourierSynthesis_ne_zero`,
  `AddCircle.spectrum_eq_range_fourierSynthesis`, `AddCircle.wienerSubalgebra_isUnit_iff`,
  `AddCircle.HasAbsSummableFourier.inv`, `AddCircle.unitHalfStep`: Wiener's $1/f$ Tauberian
  invertibility theorem and separating witnesses on `UnitAddCircle`.
* `DiscreteConvolution.AddLpOneAlgebra.ofConv_unit_inv_im_eq_zero`,
  `DiscreteConvolution.AddLpOneAlgebra.ofConv_im_eq_zero_of_mul_eq_one`: preservation of real
  coordinates under inversion in `AddLpOneAlgebra G`.
* `DiscreteConvolution.AddLpOneAlgebra.angleCharAlgHom`,
  `DiscreteConvolution.AddLpOneAlgebra.spectrum_eq_range_angleChar`,
  `DiscreteConvolution.AddLpOneAlgebra.isUnit_iff_angleChar_ne_zero`: angle-parameterized Fourier
  evaluation on `AddLpOneAlgebra ℤ`, its Gelfand spectrum, and Wiener's $1/f$ theorem.

## References

* Dmitry Treschev, *$\mu$-norm and regularity*, arXiv:2112.15078 (2021) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal ComplexConjugate

namespace DiscreteConvolution

/-- The discrete $\ell^1(G, \mathbb{C})$ convolution $\star$-algebra on an additive group `G`,
wrapping `lp (fun _ : G ↦ ℂ) 1` via `toConv` and `ofConv`. -/
@[ext]
structure AddLpOneAlgebra (G : Type*) [AddGroup G] where
  /-- Regard an absolutely summable family on `G` as an element of the convolution algebra. -/
  toConv ::
  /-- The underlying `ℓ¹` family of an element of the discrete convolution algebra. -/
  ofConv : lp (fun _ : G ↦ ℂ) 1

namespace AddLpOneAlgebra

section AddGroup
variable {G : Type*} [AddGroup G]

/-- Unwrapping `toConv f` recovers the underlying $\ell^1$ family `f`. -/
@[simp] theorem ofConv_toConv (f : lp (fun _ : G ↦ ℂ) 1) :
    (toConv f : AddLpOneAlgebra G).ofConv = f := (rfl)

/-- Wrapping `a.ofConv` via `toConv` recovers `a`. -/
@[simp] theorem toConv_ofConv (a : AddLpOneAlgebra G) : toConv a.ofConv = a := (rfl)

/-- `ofConv` is injective on `AddLpOneAlgebra G`. -/
theorem ofConv_injective : Function.Injective (ofConv : AddLpOneAlgebra G → lp (fun _ : G ↦ ℂ) 1) :=
  fun _ _ ↦ AddLpOneAlgebra.ext

variable (G) in
/-- Equivalence between `AddLpOneAlgebra G` and `lp (fun _ : G ↦ ℂ) 1`. -/
def equiv : AddLpOneAlgebra G ≃ lp (fun _ : G ↦ ℂ) 1 := ⟨ofConv, toConv, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `equiv G` is `ofConv`. -/
@[simp] theorem equiv_apply (a : AddLpOneAlgebra G) : equiv G a = a.ofConv := (rfl)

/-- Inverse evaluation of `equiv G` is `toConv`. -/
@[simp] theorem equiv_symm_apply (f : lp (fun _ : G ↦ ℂ) 1) : (equiv G).symm f = toConv f := (rfl)

/-- Additive commutative group structure on `AddLpOneAlgebra G`. -/
instance instAddCommGroup : AddCommGroup (AddLpOneAlgebra G) := (equiv G).addCommGroup

variable (G) in
/-- Additive equivalence between `AddLpOneAlgebra G` and `lp (fun _ : G ↦ ℂ) 1`. -/
def addEquiv : AddLpOneAlgebra G ≃+ lp (fun _ : G ↦ ℂ) 1 := { equiv G with map_add' _ _ := rfl }

/-- Forward evaluation of `addEquiv G` is `ofConv`. -/
@[simp] theorem addEquiv_apply (a : AddLpOneAlgebra G) : addEquiv G a = a.ofConv := (rfl)

/-- Inverse evaluation of `addEquiv G` is `toConv`. -/
@[simp] theorem addEquiv_symm_apply (f : lp (fun _ : G ↦ ℂ) 1) :
    (addEquiv G).symm f = toConv f := (rfl)

/-- Complex module structure on `AddLpOneAlgebra G`. -/
instance instModule : Module ℂ (AddLpOneAlgebra G) := (addEquiv G).module ℂ

/-- Every coordinate of `0 : AddLpOneAlgebra G` is `0`. -/
@[simp] theorem ofConv_zero_apply (g : G) : (0 : AddLpOneAlgebra G).ofConv g = 0 := (rfl)

/-- Addition in `AddLpOneAlgebra G` acts coordinatewise on `ofConv`. -/
@[simp] theorem ofConv_add_apply (a b : AddLpOneAlgebra G) (g : G) :
    (a + b).ofConv g = a.ofConv g + b.ofConv g := (rfl)

/-- Negation in `AddLpOneAlgebra G` acts coordinatewise on `ofConv`. -/
@[simp] theorem ofConv_neg_apply (a : AddLpOneAlgebra G) (g : G) :
    (-a).ofConv g = -a.ofConv g := (rfl)

/-- Subtraction in `AddLpOneAlgebra G` acts coordinatewise on `ofConv`. -/
@[simp] theorem ofConv_sub_apply (a b : AddLpOneAlgebra G) (g : G) :
    (a - b).ofConv g = a.ofConv g - b.ofConv g := (rfl)

/-- Complex scalar multiplication in `AddLpOneAlgebra G` acts coordinatewise on `ofConv`. -/
@[simp] theorem ofConv_smul_apply (c : ℂ) (a : AddLpOneAlgebra G) (g : G) :
    (c • a).ofConv g = c * a.ofConv g := (rfl)

variable (G) in
/-- Complex linear equivalence between `AddLpOneAlgebra G` and `lp (fun _ : G ↦ ℂ) 1`. -/
def linearEquiv : AddLpOneAlgebra G ≃ₗ[ℂ] lp (fun _ : G ↦ ℂ) 1 :=
  { addEquiv G with map_smul' _ _ := rfl }

/-- Forward evaluation of `linearEquiv G` is `ofConv`. -/
@[simp] theorem linearEquiv_apply (a : AddLpOneAlgebra G) : linearEquiv G a = a.ofConv := (rfl)

/-- Inverse evaluation of `linearEquiv G` is `toConv`. -/
@[simp] theorem linearEquiv_symm_apply (f : lp (fun _ : G ↦ ℂ) 1) :
    (linearEquiv G).symm f = toConv f := (rfl)

/-- Normed additive commutative group structure on `AddLpOneAlgebra G` induced by `ofConv`. -/
instance instNormedAddCommGroup : NormedAddCommGroup (AddLpOneAlgebra G) :=
  NormedAddCommGroup.induced _ _ (linearEquiv G : AddLpOneAlgebra G ≃ₗ[ℂ] _)
    (linearEquiv G).injective

/-- Normed complex vector space structure on `AddLpOneAlgebra G` induced by `ofConv`. -/
instance instNormedSpace : NormedSpace ℂ (AddLpOneAlgebra G) :=
  NormedSpace.induced ℂ _ _ (linearEquiv G : AddLpOneAlgebra G ≃ₗ[ℂ] _)

/-- Definitional equation `‖a‖ = ‖a.ofConv‖` for the $\ell^1$ norm on `AddLpOneAlgebra G`. -/
theorem norm_def (a : AddLpOneAlgebra G) : ‖a‖ = ‖a.ofConv‖ := (rfl)

/-- The $\ell^1$ norm of `a.ofConv` equals `‖a‖`. -/
@[simp] theorem norm_ofConv (a : AddLpOneAlgebra G) : ‖a.ofConv‖ = ‖a‖ := (rfl)

/-- The norm of `toConv f` in `AddLpOneAlgebra G` equals the $\ell^1$ norm of `f`. -/
@[simp] theorem norm_toConv (f : lp (fun _ : G ↦ ℂ) 1) :
    ‖(toConv f : AddLpOneAlgebra G)‖ = ‖f‖ := (rfl)

variable (G) in
/-- Complex linear isometric equivalence between `AddLpOneAlgebra G` and `lp (fun _ : G ↦ ℂ) 1`. -/
def linearIsometryEquiv : AddLpOneAlgebra G ≃ₗᵢ[ℂ] lp (fun _ : G ↦ ℂ) 1 :=
  { linearEquiv G with norm_map' := norm_ofConv }

/-- Forward evaluation of `linearIsometryEquiv G` is `ofConv`. -/
@[simp] theorem linearIsometryEquiv_apply (a : AddLpOneAlgebra G) :
    linearIsometryEquiv G a = a.ofConv := (rfl)

/-- Inverse evaluation of `linearIsometryEquiv G` is `toConv`. -/
@[simp] theorem linearIsometryEquiv_symm_apply (f : lp (fun _ : G ↦ ℂ) 1) :
    (linearIsometryEquiv G).symm f = toConv f := (rfl)

/-- Completeness of `AddLpOneAlgebra G` inherited isometrically from `lp (fun _ : G ↦ ℂ) 1`. -/
instance instCompleteSpace : CompleteSpace (AddLpOneAlgebra G) :=
  (linearIsometryEquiv G).toIsometryEquiv.completeSpace_iff.2 inferInstance

/-- The $\ell^1$ norm of `a : AddLpOneAlgebra G` is the unconditional sum of `‖a.ofConv g‖`. -/
theorem hasSum_norm (a : AddLpOneAlgebra G) : HasSum (fun g : G ↦ ‖a.ofConv g‖) ‖a‖ :=
  lp.hasSum_norm_one a.ofConv

/-- The $\ell^1$ norm of `a : AddLpOneAlgebra G` equals `∑' g : G, ‖a.ofConv g‖`. -/
theorem tsum_norm_ofConv (a : AddLpOneAlgebra G) : (∑' g : G, ‖a.ofConv g‖) = ‖a‖ :=
  (hasSum_norm a).tsum_eq

/-- The coordinate norms `g ↦ ‖a.ofConv g‖` of `a : AddLpOneAlgebra G` are summable. -/
theorem summable_norm_ofConv (a : AddLpOneAlgebra G) : Summable fun g : G ↦ ‖a.ofConv g‖ :=
  (hasSum_norm a).summable

/-- Every coordinate of `a : AddLpOneAlgebra G` has norm at most `‖a‖`. -/
theorem norm_ofConv_apply_le (a : AddLpOneAlgebra G) (g : G) : ‖a.ofConv g‖ ≤ ‖a‖ :=
  lp.norm_apply_le_norm one_ne_zero a.ofConv g

/-- The point-mass element `c δ_g` in `AddLpOneAlgebra G` supported at `g`. -/
def single (g : G) (c : ℂ) : AddLpOneAlgebra G :=
  let := Classical.decEq G; toConv (lp.single 1 g c)

/-- Under `[DecidableEq G]`, `single g c` equals `toConv (lp.single 1 g c)`. -/
theorem single_def [DecidableEq G] (g : G) (c : ℂ) : single g c = toConv (lp.single 1 g c) := by
  ext h; simp only [single, ofConv_toConv, lp.single_apply, Pi.single_apply]; congr 1

/-- Under `[DecidableEq G]`, `(single g c).ofConv` equals `lp.single 1 g c`. -/
@[simp] theorem ofConv_single [DecidableEq G] (g : G) (c : ℂ) :
    (single g c).ofConv = lp.single 1 g c := by rw [single_def, ofConv_toConv]

/-- Under `[DecidableEq G]`, the `h`-coordinate of `single g c` equals `Pi.single g c h`. -/
theorem ofConv_single_apply [DecidableEq G] (g h : G) (c : ℂ) :
    (single g c).ofConv h = (Pi.single g c : G → ℂ) h := by rw [ofConv_single, lp.single_apply]

/-- The `g`-coordinate of the point mass `single g c` is `c`. -/
@[simp] theorem ofConv_single_self (g : G) (c : ℂ) : (single g c).ofConv g = c := by classical simp

/-- Every coordinate of `single g c` at `h ≠ g` vanishes. -/
theorem ofConv_single_of_ne {g h : G} (c : ℂ) (hne : h ≠ g) : (single g c).ofConv h = 0 := by
  classical rw [ofConv_single_apply, Pi.single_eq_of_ne hne]

/-- Scaling the value of a point mass pulls out as complex scalar multiplication. -/
@[simp] theorem single_smul (g : G) (r c : ℂ) : single g (r * c) = r • single g c := by
  ext h; rw [ofConv_smul_apply]
  by_cases hgh : h = g
  · subst hgh; simp
  · simp [ofConv_single_of_ne _ hgh]

/-- The $\ell^1$ norm of the point mass `single g c` is `‖c‖`. -/
@[simp] theorem norm_single (g : G) (c : ℂ) : ‖single g c‖ = ‖c‖ := by
  classical rw [← norm_ofConv, ofConv_single, lp.norm_single zero_lt_one]

/-- Every `a : AddLpOneAlgebra G` is the unconditional $\ell^1$-norm sum of its point masses. -/
theorem hasSum_single (a : AddLpOneAlgebra G) : HasSum (fun g : G ↦ single g (a.ofConv g)) a := by
  classical
  simpa only [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    linearIsometryEquiv_symm_apply, toConv_ofConv, single_def] using
    (lp.hasSum_single (p := 1) ENNReal.one_ne_top a.ofConv).mapL
      (linearIsometryEquiv G).symm.toContinuousLinearEquiv.toContinuousLinearMap

/-- For `a, b : AddLpOneAlgebra G` and `g : G`, `h ↦ a.ofConv h * b.ofConv (g - h)` is summable. -/
theorem summable_ofConv_mul_sub (a b : AddLpOneAlgebra G) (g : G) :
    Summable fun h : G ↦ a.ofConv h * b.ofConv (g - h) :=
  Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun h ↦ (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (norm_ofConv_apply_le b (g - h)) (norm_nonneg _)))
    ((summable_norm_ofConv a).mul_right ‖b‖)

private theorem hasSum_tsum_norm_mul_sub (a b : AddLpOneAlgebra G) :
    HasSum (fun g : G ↦ ∑' h : G, ‖a.ofConv h‖ * ‖b.ofConv (g - h)‖) (‖a‖ * ‖b‖) := by
  have ha : Summable fun h : G ↦ ‖‖a.ofConv h‖‖ := by simpa using summable_norm_ofConv a
  have hb : Summable fun h : G ↦ ‖‖b.ofConv h‖‖ := by simpa using summable_norm_ofConv b
  simpa only [tsum_norm_ofConv] using DiscreteConvolution.hasSum_tsum_mul_sub ha hb

private theorem memℓp_conv (a b : AddLpOneAlgebra G) :
    Memℓp (fun g : G ↦ ∑' h : G, a.ofConv h * b.ofConv (g - h)) 1 := by
  refine memℓp_gen ?_; simp only [ENNReal.toReal_one, Real.rpow_one]
  exact Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
    (fun g ↦ (norm_tsum_le_tsum_norm (summable_ofConv_mul_sub a b g).norm).trans_eq
      (tsum_congr fun _ ↦ norm_mul _ _)) (hasSum_tsum_norm_mul_sub a b).summable

/-- Discrete additive convolution `(a * b).ofConv g = ∑' h : G, a.ofConv h * b.ofConv (g - h)`. -/
instance instMul : Mul (AddLpOneAlgebra G) where
  mul a b := toConv ⟨fun g ↦ ∑' h : G, a.ofConv h * b.ofConv (g - h), by exact memℓp_conv a b⟩

/-- Coordinatewise discrete convolution formula for `(a * b).ofConv g`. -/
@[simp, grind =] theorem ofConv_mul_apply (a b : AddLpOneAlgebra G) (g : G) :
    (a * b).ofConv g = ∑' h : G, a.ofConv h * b.ofConv (g - h) := (rfl)

/-- Submultiplicativity of the $\ell^1$ norm under discrete convolution: `‖a * b‖ ≤ ‖a‖ * ‖b‖`. -/
theorem norm_mul_le (a b : AddLpOneAlgebra G) : ‖a * b‖ ≤ ‖a‖ * ‖b‖ :=
  hasSum_le (fun g ↦ (norm_tsum_le_tsum_norm (summable_ofConv_mul_sub a b g).norm).trans_eq
    (tsum_congr fun _ ↦ norm_mul _ _)) (hasSum_norm (a * b)) (hasSum_tsum_norm_mul_sub a b)

/-- The identity element of `AddLpOneAlgebra G` is the point mass `single 0 1` at `0 : G`. -/
instance instOne : One (AddLpOneAlgebra G) := ⟨single 0 1⟩

/-- Definitional equation `(1 : AddLpOneAlgebra G) = single 0 1`. -/
theorem one_def : (1 : AddLpOneAlgebra G) = single 0 1 := (rfl)

/-- Under `[DecidableEq G]`, the `g`-coordinate of `1` equals `Pi.single 0 1 g`. -/
@[simp] theorem ofConv_one_apply [DecidableEq G] (g : G) :
    (1 : AddLpOneAlgebra G).ofConv g = (Pi.single 0 1 : G → ℂ) g := ofConv_single_apply 0 g 1

/-- The `0`-coordinate of the identity element `1 : AddLpOneAlgebra G` is `1`. -/
@[simp] theorem ofConv_one_zero : (1 : AddLpOneAlgebra G).ofConv 0 = 1 := ofConv_single_self 0 1

/-- Every coordinate of `1 : AddLpOneAlgebra G` at `g ≠ 0` vanishes. -/
theorem ofConv_one_of_ne {g : G} (hg : g ≠ 0) : (1 : AddLpOneAlgebra G).ofConv g = 0 :=
  ofConv_single_of_ne 1 hg

/-- The unit `1 = single 0 1` in `AddLpOneAlgebra G` has $\ell^1$ norm `1`. -/
instance instNormOneClass : NormOneClass (AddLpOneAlgebra G) where
  norm_one := by rw [one_def, norm_single, norm_one]

/-- Product of point masses on a general additive group:
`single g₁ c₁ * single g₂ c₂ = single (g₂ + g₁) (c₁ * c₂)`. -/
theorem single_mul_single_rev (g₁ g₂ : G) (c₁ c₂ : ℂ) :
    single g₁ c₁ * single g₂ c₂ = single (g₂ + g₁) (c₁ * c₂) := by
  ext g; rw [ofConv_mul_apply, tsum_eq_single g₁]
  · rw [ofConv_single_self]
    by_cases hg : g - g₁ = g₂
    · rw [hg, ofConv_single_self, sub_eq_iff_eq_add.mp hg, ofConv_single_self]
    · rw [ofConv_single_of_ne c₂ hg, mul_zero,
        ofConv_single_of_ne (c₁ * c₂) fun h ↦ hg (sub_eq_iff_eq_add.mpr h)]
  · intro h hh; rw [ofConv_single_of_ne c₁ hh, zero_mul]

private theorem mul_assoc_aux (a b c : AddLpOneAlgebra G) : a * b * c = a * (b * c) := by
  ext g
  let F : G × G → ℂ := fun p ↦ a.ofConv p.1 * b.ofConv p.2 * c.ofConv (g - p.1 - p.2)
  have hF : Summable F := by
    have hab := (summable_norm_ofConv a).mul_of_nonneg (summable_norm_ofConv b)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
    refine Summable.of_norm <| Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ ?_)
      (hab.mul_right ‖c‖)
    simp only [F, norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_ofConv_apply_le c _) (by positivity)
  have hrhs : (∑' p : G × G, F p) = (a * (b * c)).ofConv g :=
    hF.tsum_prod.trans <| tsum_congr fun u ↦ (tsum_congr fun v ↦ mul_assoc _ _ _).trans
      ((summable_ofConv_mul_sub b c (g - u)).tsum_mul_left (a.ofConv u))
  let e : G × G ≃ G × G :=
    ⟨fun q ↦ (q.2, q.1 - q.2), fun p ↦ (p.2 + p.1, p.1), fun _ ↦ by simp, fun _ ↦ by simp⟩
  have hsub (w u : G) : g - u - (w - u) = g - w := by simp [sub_eq_add_neg, neg_add_rev, add_assoc]
  have hlhs : (∑' p : G × G, F p) = (a * b * c).ofConv g :=
    (e.tsum_eq F).symm.trans <| (e.summable_iff.2 hF).tsum_prod.trans <| tsum_congr fun w ↦
      (tsum_congr fun u ↦ congrArg (fun x ↦ a.ofConv u * b.ofConv (w - u) * c.ofConv x)
        (hsub w u)).trans ((summable_ofConv_mul_sub a b w).tsum_mul_right (c.ofConv (g - w)))
  exact hlhs.symm.trans hrhs

private theorem one_mul_aux (a : AddLpOneAlgebra G) : 1 * a = a := by
  ext g; rw [ofConv_mul_apply, tsum_eq_single 0 (fun h hh ↦ by rw [ofConv_one_of_ne hh, zero_mul])]
  simp

private theorem mul_one_aux (a : AddLpOneAlgebra G) : a * 1 = a := by
  ext g; rw [ofConv_mul_apply, tsum_eq_single g
    (fun h hh ↦ by rw [ofConv_one_of_ne (sub_ne_zero.2 hh.symm), mul_zero])]; simp

/-- Unital Banach ring structure on `AddLpOneAlgebra G` for any additive group `G`. -/
instance instNormedRing : NormedRing (AddLpOneAlgebra G) where
  __ := instNormedAddCommGroup
  __ := instMul
  __ := instOne
  mul_assoc a b c := by exact mul_assoc_aux a b c
  one_mul a := by exact one_mul_aux a
  mul_one a := by exact mul_one_aux a
  left_distrib a b c := by
    ext g; simp only [ofConv_mul_apply, ofConv_add_apply, mul_add]
    exact (summable_ofConv_mul_sub a b g).tsum_add (summable_ofConv_mul_sub a c g)
  right_distrib a b c := by
    ext g; simp only [ofConv_mul_apply, ofConv_add_apply, add_mul]
    exact (summable_ofConv_mul_sub a c g).tsum_add (summable_ofConv_mul_sub b c g)
  zero_mul a := by ext g; simp
  mul_zero a := by ext g; simp
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_le

/-- Unital complex Banach algebra structure on `AddLpOneAlgebra G`. -/
instance instNormedAlgebra : NormedAlgebra ℂ (AddLpOneAlgebra G) :=
  { Algebra.ofModule
      (fun c a b ↦ by
        ext g; simp only [ofConv_mul_apply, ofConv_smul_apply, mul_assoc]
        exact (summable_ofConv_mul_sub a b g).tsum_mul_left c)
      (fun c a b ↦ by
        ext g; simp only [ofConv_mul_apply, ofConv_smul_apply, mul_left_comm]
        exact (summable_ofConv_mul_sub a b g).tsum_mul_left c) with
    norm_smul_le := norm_smul_le }

/-- The scalar embedding `algebraMap ℂ (AddLpOneAlgebra G) c` equals `single 0 c`. -/
@[simp] theorem algebraMap_eq_single (c : ℂ) :
    algebraMap ℂ (AddLpOneAlgebra G) c = single 0 c := by
  rw [Algebra.algebraMap_eq_smul_one, one_def, ← single_smul, mul_one]

/-- Every unital $\mathbb{C}$-algebra homomorphism `AddLpOneAlgebra G →ₐ[ℂ] ℂ` is contractive. -/
theorem norm_algHom_le (φ : AddLpOneAlgebra G →ₐ[ℂ] ℂ) (a : AddLpOneAlgebra G) : ‖φ a‖ ≤ ‖a‖ := by
  simpa [Metric.mem_closedBall] using
    spectrum.subset_closedBall_norm a (AlgHom.apply_mem_spectrum φ a)

private theorem hasSum_norm_involution (a : AddLpOneAlgebra G) :
    HasSum (fun g : G ↦ ‖star (a.ofConv (-g))‖) ‖a‖ := by
  simpa only [Function.comp_def, Equiv.neg_apply, norm_star] using
    (Equiv.neg G).hasSum_iff.2 (hasSum_norm a)

private theorem memℓp_involution (a : AddLpOneAlgebra G) :
    Memℓp (fun g : G ↦ star (a.ofConv (-g))) 1 := by
  refine memℓp_gen ?_
  simpa only [ENNReal.toReal_one, Real.rpow_one] using (hasSum_norm_involution a).summable

/-- Group involution on `AddLpOneAlgebra G`: `(star a).ofConv g = star (a.ofConv (-g))`. -/
instance instStar : Star (AddLpOneAlgebra G) where
  star a := toConv ⟨fun g ↦ star (a.ofConv (-g)), by exact memℓp_involution a⟩

/-- Coordinatewise formula `(star a).ofConv g = star (a.ofConv (-g))` for the involution. -/
@[simp, grind =] theorem ofConv_star_apply (a : AddLpOneAlgebra G) (g : G) :
    (star a).ofConv g = star (a.ofConv (-g)) := (rfl)

/-- The group involution sends `single g c` to `single (-g) (star c)`. -/
@[simp] theorem star_single (g : G) (c : ℂ) : star (single g c) = single (-g) (star c) := by
  ext h; rw [ofConv_star_apply]
  by_cases hgh : h = -g
  · subst hgh; simp
  · rw [ofConv_single_of_ne c (fun h0 ↦ hgh (neg_eq_iff_eq_neg.mp h0)), star_zero,
      ofConv_single_of_ne (star c) hgh]

/-- `AddLpOneAlgebra G` is a $\star$-ring, reversing products even for non-abelian `G`. -/
instance instStarRing : StarRing (AddLpOneAlgebra G) where
  star_involutive a := by ext g; simp
  star_add a b := by ext g; simp
  star_mul a b := by
    ext g
    change starRingEnd ℂ (∑' h : G, a.ofConv h * b.ofConv (-g - h)) =
      ∑' k : G, star (b.ofConv (-k)) * star (a.ofConv (-(g - k)))
    refine (Complex.conj_tsum _).trans <|
      ((Equiv.subRight g).tsum_eq _).symm.trans (tsum_congr fun k ↦ ?_)
    have h1 : -g - (k - g) = -k := by simp [sub_eq_add_neg, neg_add_rev]
    simp only [Equiv.subRight_apply, map_mul, RCLike.star_def, h1, neg_sub g k, mul_comm]

/-- Complex $\star$-module structure on `AddLpOneAlgebra G`. -/
instance instStarModule : StarModule ℂ (AddLpOneAlgebra G) where star_smul c a := by ext g; simp

/-- Isometric involution on `AddLpOneAlgebra G` (`‖star a‖ = ‖a‖`). -/
instance instNormedStarGroup : NormedStarGroup (AddLpOneAlgebra G) where
  norm_star_le a := le_of_eq <| (hasSum_norm (star a)).unique (hasSum_norm_involution a)

private theorem memℓp_conjCoeff (a : AddLpOneAlgebra G) :
    Memℓp (fun g : G ↦ star (a.ofConv g)) 1 := by
  refine memℓp_gen ?_
  simpa only [ENNReal.toReal_one, Real.rpow_one, norm_star] using summable_norm_ofConv a

private def conjCoeff (a : AddLpOneAlgebra G) : AddLpOneAlgebra G :=
  toConv ⟨fun g ↦ star (a.ofConv g), by exact memℓp_conjCoeff a⟩

private theorem ofConv_conjCoeff (a : AddLpOneAlgebra G) (g : G) :
    (conjCoeff a).ofConv g = star (a.ofConv g) := (rfl)

private theorem conjCoeff_one : conjCoeff (1 : AddLpOneAlgebra G) = 1 := by
  ext g; rw [ofConv_conjCoeff]
  by_cases hg : g = 0
  · subst hg; simp
  · simp [ofConv_one_of_ne hg]

private theorem conjCoeff_mul (a b : AddLpOneAlgebra G) :
    conjCoeff (a * b) = conjCoeff a * conjCoeff b := by
  ext g
  change starRingEnd ℂ (∑' h : G, a.ofConv h * b.ofConv (g - h)) =
    ∑' h : G, star (a.ofConv h) * star (b.ofConv (g - h))
  refine (Complex.conj_tsum _).trans (tsum_congr fun h ↦ ?_)
  simp [RCLike.star_def]

private theorem conjCoeff_eq_self_iff {a : AddLpOneAlgebra G} :
    conjCoeff a = a ↔ ∀ g : G, (a.ofConv g).im = 0 := by
  refine ⟨fun h g ↦ Complex.conj_eq_iff_im.mp ?_, fun h ↦ ?_⟩
  · simpa [ofConv_conjCoeff, RCLike.star_def] using
      congrArg (fun x : AddLpOneAlgebra G ↦ x.ofConv g) h
  · ext g; rw [ofConv_conjCoeff, RCLike.star_def]; exact Complex.conj_eq_iff_im.mpr (h g)

/-- If `a : AddLpOneAlgebra G` has real coordinates and is a unit, its inverse in
`AddLpOneAlgebra G` also has real coordinates. -/
theorem ofConv_unit_inv_im_eq_zero {a : AddLpOneAlgebra G}
    (hre : ∀ g : G, (a.ofConv g).im = 0) (ha : IsUnit a) (g : G) :
    ((↑ha.unit⁻¹ : AddLpOneAlgebra G).ofConv g).im = 0 := by
  have ha' : conjCoeff a = a := conjCoeff_eq_self_iff.mpr hre
  have hmul : a * conjCoeff (↑ha.unit⁻¹ : AddLpOneAlgebra G) = 1 := by
    calc a * conjCoeff (↑ha.unit⁻¹ : AddLpOneAlgebra G)
        = conjCoeff a * conjCoeff (↑ha.unit⁻¹ : AddLpOneAlgebra G) := by rw [ha']
      _ = conjCoeff (a * ↑ha.unit⁻¹) := (conjCoeff_mul _ _).symm
      _ = 1 := by rw [ha.mul_val_inv, conjCoeff_one]
  have hinv : conjCoeff (↑ha.unit⁻¹ : AddLpOneAlgebra G) = ↑ha.unit⁻¹ := by
    calc conjCoeff (↑ha.unit⁻¹ : AddLpOneAlgebra G)
        = (↑ha.unit⁻¹ * a) * conjCoeff (↑ha.unit⁻¹ : AddLpOneAlgebra G) := by
          rw [ha.val_inv_mul, one_mul]
      _ = ↑ha.unit⁻¹ * (a * conjCoeff (↑ha.unit⁻¹ : AddLpOneAlgebra G)) := mul_assoc _ _ _
      _ = ↑ha.unit⁻¹ := by rw [hmul, mul_one]
  exact conjCoeff_eq_self_iff.mp hinv g

end AddGroup

section AddCommGroup
variable {G : Type*} [AddCommGroup G]

/-- When `G` is abelian, `AddLpOneAlgebra G` is a commutative Banach algebra. -/
instance instNormedCommRing : NormedCommRing (AddLpOneAlgebra G) where
  __ := instNormedRing
  mul_comm a b := by
    ext g; simp only [ofConv_mul_apply]
    exact ((Equiv.subLeft g).tsum_eq _).symm.trans
      (tsum_congr fun k ↦ by simp [Equiv.subLeft_apply, mul_comm])

/-- Product of point masses on an additive commutative group:
`single g₁ c₁ * single g₂ c₂ = single (g₁ + g₂) (c₁ * c₂)`. -/
@[simp] theorem single_mul_single (g₁ g₂ : G) (c₁ c₂ : ℂ) :
    single g₁ c₁ * single g₂ c₂ = single (g₁ + g₂) (c₁ * c₂) := by
  rw [single_mul_single_rev, add_comm]

/-- If `a : AddLpOneAlgebra G` on an additive commutative group has real coordinates and
`a * b = 1`, then `b` also has real coordinates. -/
theorem ofConv_im_eq_zero_of_mul_eq_one {a b : AddLpOneAlgebra G}
    (hre : ∀ g : G, (a.ofConv g).im = 0) (hab : a * b = 1) (g : G) :
    (b.ofConv g).im = 0 := by
  have ha : conjCoeff a = a := conjCoeff_eq_self_iff.mpr hre
  have hmul : a * conjCoeff b = 1 := by rw [← ha, ← conjCoeff_mul, hab, conjCoeff_one]
  have hb : conjCoeff b = b := by
    calc conjCoeff b = (b * a) * conjCoeff b := by rw [mul_comm b a, hab, one_mul]
      _ = b * (a * conjCoeff b) := mul_assoc _ _ _
      _ = b := by rw [hmul, mul_one]
  exact conjCoeff_eq_self_iff.mp hb g

end AddCommGroup

/-! ### Characters of `AddLpOneAlgebra ℤ` via `Circle` -/

section CharactersZ

private theorem summable_ofConv_mul_circle_zpow (z : Circle) (a : AddLpOneAlgebra ℤ) :
    Summable fun n : ℤ ↦ a.ofConv n * (z : ℂ) ^ n :=
  Summable.of_norm <| by
    simpa only [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one] using
      summable_norm_ofConv a

/-- The unital $\mathbb{C}$-algebra homomorphism `AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ` associated to
`z : Circle`, sending `a` to `∑' n : ℤ, a.ofConv n * (z : ℂ) ^ n`. -/
def circleCharAlgHom (z : Circle) : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ where
  toFun a := ∑' n : ℤ, a.ofConv n * (z : ℂ) ^ n
  map_one' := by rw [tsum_eq_single 0 (fun n hn ↦ by rw [ofConv_one_of_ne hn, zero_mul])]; simp
  map_mul' a b := by
    have ha : Summable fun m : ℤ ↦ ‖a.ofConv m * (z : ℂ) ^ m‖ := by
      simpa [norm_mul, norm_zpow] using summable_norm_ofConv a
    have hb : Summable fun k : ℤ ↦ ‖b.ofConv k * (z : ℂ) ^ k‖ := by
      simpa [norm_mul, norm_zpow] using summable_norm_ofConv b
    refine Eq.trans (tsum_congr fun n ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub ha hb).tsum_eq
    refine ((summable_ofConv_mul_sub a b n).tsum_mul_right _).symm.trans (tsum_congr fun m ↦ ?_)
    have hz : (z : ℂ) ^ m * (z : ℂ) ^ (n - m) = (z : ℂ) ^ n := by
      rw [← zpow_add₀ (Circle.coe_ne_zero z), add_sub_cancel]
    rw [← hz]; ring
  map_zero' := by simp
  map_add' a b := by
    simp only [ofConv_add_apply, add_mul]
    exact (summable_ofConv_mul_circle_zpow z a).tsum_add (summable_ofConv_mul_circle_zpow z b)
  commutes' c := by
    rw [algebraMap_eq_single, Algebra.algebraMap_self_apply,
      tsum_eq_single 0 (fun n hn ↦ by rw [ofConv_single_of_ne c hn, zero_mul])]; simp

/-- Evaluation formula for `circleCharAlgHom z` on `a : AddLpOneAlgebra ℤ`. -/
@[simp, grind =] theorem circleCharAlgHom_apply (z : Circle) (a : AddLpOneAlgebra ℤ) :
    circleCharAlgHom z a = ∑' n : ℤ, a.ofConv n * (z : ℂ) ^ n := (rfl)

/-- Evaluation of `circleCharAlgHom z` on a point mass `single n c`. -/
theorem circleCharAlgHom_single (z : Circle) (n : ℤ) (c : ℂ) :
    circleCharAlgHom z (single n c) = c * (z : ℂ) ^ n := by
  rw [circleCharAlgHom_apply,
    tsum_eq_single n (fun m hm ↦ by rw [ofConv_single_of_ne c hm, zero_mul])]; simp

/-- Every circle character `circleCharAlgHom z` preserves the group involution `star`. -/
theorem circleCharAlgHom_star (z : Circle) (a : AddLpOneAlgebra ℤ) :
    circleCharAlgHom z (star a) = star (circleCharAlgHom z a) := by
  change (∑' n : ℤ, star (a.ofConv (-n)) * (z : ℂ) ^ n) =
    starRingEnd ℂ (∑' n : ℤ, a.ofConv n * (z : ℂ) ^ n)
  refine Eq.symm <| (Complex.conj_tsum _).trans <|
    ((Equiv.neg ℤ).tsum_eq _).symm.trans (tsum_congr fun n ↦ ?_)
  simp only [Equiv.neg_apply, map_mul, RCLike.star_def]; congr 1
  rw [map_zpow₀, ← Circle.coe_inv_eq_conj, Circle.coe_inv, zpow_neg, inv_zpow, inv_inv]

/-- Every `φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ` sends `single 1 1` to an element of modulus `1`. -/
theorem norm_algHom_single_one (φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) : ‖φ (single 1 1)‖ = 1 := by
  have h1 : ‖φ (single 1 1)‖ ≤ 1 := by simpa using norm_algHom_le φ (single (1 : ℤ) 1)
  have h2 : ‖φ (single (-1) 1)‖ ≤ 1 := by simpa using norm_algHom_le φ (single (-1 : ℤ) 1)
  have hprod : ‖φ (single 1 1)‖ * ‖φ (single (-1) 1)‖ = 1 := by
    rw [← norm_mul, ← map_mul, single_mul_single, add_neg_cancel, mul_one, ← one_def, map_one,
      norm_one]
  nlinarith [norm_nonneg (φ (single 1 1)), norm_nonneg (φ (single (-1) 1))]

private theorem algHom_apply_single (φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) (n : ℤ) (c : ℂ) :
    φ (single n c) = c * φ (single 1 1) ^ n := by
  have hne : φ (single 1 1) ≠ 0 := fun h0 ↦ by have := norm_algHom_single_one φ; simp [h0] at this
  have h1 : φ (single n 1) = φ (single 1 1) ^ n := by
    induction n using Int.induction_on with
    | zero => rw [zpow_zero, ← one_def, map_one]
    | succ k ih =>
      have hstep : single ((k : ℤ) + 1) (1 : ℂ) = single (k : ℤ) 1 * single 1 1 := by simp
      rw [hstep, map_mul, ih, zpow_add_one₀ hne]
    | pred k ih =>
      have h := congrArg φ (show single (-(k : ℤ)) (1 : ℂ) = single (-(k : ℤ) - 1) 1 * single 1 1
        by simp [sub_add_cancel])
      rw [map_mul, ih] at h; rw [zpow_sub_one₀ hne, h, mul_inv_cancel_right₀ hne]
  rw [show single n c = c • single n 1 by rw [← single_smul, mul_one],
    AlgHom.map_smul_of_tower, smul_eq_mul, h1]

private def circleOfAlgHom (φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) : Circle :=
  ⟨φ (single 1 1), mem_sphere_zero_iff_norm.2 (norm_algHom_single_one φ)⟩

private theorem algHom_eq_circleCharAlgHom (φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) :
    φ = circleCharAlgHom (circleOfAlgHom φ) := by
  ext a; let φCLM := φ.toLinearMap.mkContinuous 1 fun b ↦ by simpa using norm_algHom_le φ b
  have hsum := (hasSum_single a).mapL φCLM
  simp only [show ∀ n : ℤ, φCLM (single n (a.ofConv n)) = a.ofConv n * φ (single 1 1) ^ n from
    fun n ↦ algHom_apply_single φ n (a.ofConv n)] at hsum
  exact hsum.tsum_eq.symm

/-- Every `φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ` arises from a unique `z : Circle` via
`circleCharAlgHom z` (namely `z = φ (single 1 1)`). -/
theorem existsUnique_circleCharAlgHom (φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) :
    ∃! z : Circle, φ = circleCharAlgHom z := by
  refine ⟨circleOfAlgHom φ, algHom_eq_circleCharAlgHom φ, fun w hw ↦ Subtype.ext ?_⟩
  have h := congrArg (fun ψ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ ↦ ψ (single 1 1)) hw
  rw [circleCharAlgHom_single, one_mul, zpow_one] at h; exact h.symm

/-- Equivalence between `AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ` and `Circle`. -/
def algHomEquivCircle : (AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) ≃ Circle where
  toFun := circleOfAlgHom
  invFun := circleCharAlgHom
  left_inv φ := (algHom_eq_circleCharAlgHom φ).symm
  right_inv z := Subtype.ext <| by
    change circleCharAlgHom z (single 1 1) = (z : ℂ)
    rw [circleCharAlgHom_single, one_mul, zpow_one]

/-- The `Circle` point corresponding to `φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ` is `φ (single 1 1)`. -/
@[simp] theorem coe_algHomEquivCircle_apply (φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) :
    (algHomEquivCircle φ : ℂ) = φ (single 1 1) := (rfl)

/-- The inverse of `algHomEquivCircle` maps `z : Circle` to `circleCharAlgHom z`. -/
@[simp] theorem algHomEquivCircle_symm_apply (z : Circle) :
    algHomEquivCircle.symm z = circleCharAlgHom z := (rfl)

/-- Every `φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ` automatically preserves `star`. -/
theorem algHom_map_star (φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) (a : AddLpOneAlgebra ℤ) :
    φ (star a) = star (φ a) := by rw [algHom_eq_circleCharAlgHom φ, circleCharAlgHom_star]

end CharactersZ
end AddLpOneAlgebra
end DiscreteConvolution

namespace AddCircle
open DiscreteConvolution

/-! ### The Wiener algebra $A(\mathbb{T}_T)$ and Fourier synthesis -/

section SynthesisDef
variable (T : ℝ)

/-- Fourier synthesis `∑' n : ℤ, a.ofConv n • fourier n` in `C(AddCircle T, ℂ)`. -/
def fourierSynthesis (a : AddLpOneAlgebra ℤ) : C(AddCircle T, ℂ) :=
  ∑' n : ℤ, a.ofConv n • fourier (T := T) n

/-- Definitional equation for `fourierSynthesis T a` as the unconditional sum
`∑' n : ℤ, a.ofConv n • fourier (T := T) n`. -/
theorem fourierSynthesis_def (a : AddLpOneAlgebra ℤ) :
    fourierSynthesis T a = ∑' n : ℤ, a.ofConv n • fourier (T := T) n := (rfl)
end SynthesisDef

section SynthesisBasic
variable {T : ℝ}

/-- Fourier synthesis sends a point mass `single n c` to the scaled character `c • fourier n`. -/
@[simp] theorem fourierSynthesis_single (n : ℤ) (c : ℂ) :
    fourierSynthesis T (AddLpOneAlgebra.single n c) = c • fourier (T := T) n := by
  rw [fourierSynthesis_def, tsum_eq_single n (fun m hm ↦ ?_),
    AddLpOneAlgebra.ofConv_single_self]
  rw [AddLpOneAlgebra.ofConv_single_of_ne c hm, zero_smul ℂ (fourier (T := T) m)]

/-- Fourier synthesis sends the identity element `1` to the constant function `1`. -/
@[simp] theorem fourierSynthesis_one : fourierSynthesis T 1 = 1 := by
  rw [AddLpOneAlgebra.one_def, fourierSynthesis_single, one_smul]; ext x; exact fourier_zero

/-- Fourier synthesis sends `0` to `0`. -/
@[simp] theorem fourierSynthesis_zero : fourierSynthesis T 0 = 0 := by
  rw [fourierSynthesis_def]
  simp_rw [AddLpOneAlgebra.ofConv_zero_apply, zero_smul ℂ (fourier (T := T) _), tsum_zero]
end SynthesisBasic

section WienerAlgebra
variable {T : ℝ} [hT : Fact (0 < T)]

/-- `f : AddCircle T → ℂ` has an absolutely summable Fourier series if
`∑' n : ℤ, ‖fourierCoeff f n‖` converges. -/
def HasAbsSummableFourier (f : AddCircle T → ℂ) : Prop := Summable fun n : ℤ ↦ ‖fourierCoeff f n‖

/-- Characterization of `HasAbsSummableFourier f` as summability of `‖fourierCoeff f n‖`. -/
@[simp, grind =] theorem hasAbsSummableFourier_iff (f : AddCircle T → ℂ) :
    HasAbsSummableFourier f ↔ Summable fun n : ℤ ↦ ‖fourierCoeff f n‖ := Iff.rfl

/-- The Wiener norm `∑' n : ℤ, ‖fourierCoeff f n‖` of `f : AddCircle T → ℂ`. -/
def wienerNorm (f : AddCircle T → ℂ) : ℝ := ∑' n : ℤ, ‖fourierCoeff f n‖

/-- Definitional equation `wienerNorm f = ∑' n : ℤ, ‖fourierCoeff f n‖`. -/
theorem wienerNorm_def (f : AddCircle T → ℂ) : wienerNorm f = ∑' n : ℤ, ‖fourierCoeff f n‖ := (rfl)

private theorem summable_norm_fourierSynthesis_term (a : AddLpOneAlgebra ℤ) :
    Summable fun n : ℤ ↦ ‖a.ofConv n • fourier (T := T) n‖ := by
  simpa only [norm_smul, fourier_norm, mul_one] using a.summable_norm_ofConv

/-- Uniform convergence of Fourier synthesis `n ↦ a.ofConv n • fourier n` in `C(AddCircle T, ℂ)`. -/
theorem hasSum_fourierSynthesis (a : AddLpOneAlgebra ℤ) :
    HasSum (fun n : ℤ ↦ a.ofConv n • fourier (T := T) n) (fourierSynthesis T a) :=
  (summable_norm_fourierSynthesis_term (T := T) a).of_norm.hasSum

/-- Pointwise unconditional convergence of Fourier synthesis at `x : AddCircle T`. -/
theorem hasSum_fourierSynthesis_apply (a : AddLpOneAlgebra ℤ) (x : AddCircle T) :
    HasSum (fun n : ℤ ↦ a.ofConv n * fourier n x) (fourierSynthesis T a x) := by
  simpa only [ContinuousMap.evalCLM_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    using (hasSum_fourierSynthesis (T := T) a).mapL (ContinuousMap.evalCLM ℂ x)

/-- Pointwise evaluation formula `fourierSynthesis T a x = ∑' n : ℤ, a.ofConv n * fourier n x`. -/
@[simp, grind =] theorem fourierSynthesis_apply (a : AddLpOneAlgebra ℤ) (x : AddCircle T) :
    fourierSynthesis T a x = ∑' n : ℤ, a.ofConv n * fourier n x :=
  (hasSum_fourierSynthesis_apply a x).tsum_eq.symm

/-- Contractivity of Fourier synthesis: `‖fourierSynthesis T a‖ ≤ ‖a‖`. -/
theorem norm_fourierSynthesis_le (a : AddLpOneAlgebra ℤ) : ‖fourierSynthesis T a‖ ≤ ‖a‖ :=
  (norm_tsum_le_tsum_norm (summable_norm_fourierSynthesis_term (T := T) a)).trans_eq <| by
    simp only [norm_smul, fourier_norm, mul_one, AddLpOneAlgebra.tsum_norm_ofConv]

private def fourierCoeffCLM (n : ℤ) : C(AddCircle T, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun f := fourierCoeff (f : AddCircle T → ℂ) n
      map_add' f g := congrFun (fourierCoeff_add
        (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))) n
      map_smul' c f := fourierCoeff_const_smul (f : AddCircle T → ℂ) c n }
    1 fun f ↦ by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]; rw [one_mul, fourierCoeff]
      have hbound : ∀ᵐ x ∂haarAddCircle (T := T), ‖fourier (-n) x • f x‖ ≤ ‖f‖ :=
        Filter.Eventually.of_forall fun x ↦ by
          rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
          exact ContinuousMap.norm_coe_le_norm f x
      exact (norm_integral_le_of_norm_le_const hbound).trans_eq (by simp)

/-- The $n$-th Fourier coefficient of `fourierSynthesis T a` recovers `a.ofConv n`. -/
@[simp] theorem fourierCoeff_fourierSynthesis (a : AddLpOneAlgebra ℤ) (n : ℤ) :
    fourierCoeff (fourierSynthesis T a : AddCircle T → ℂ) n = a.ofConv n := by
  have h := (hasSum_fourierSynthesis (T := T) a).mapL (fourierCoeffCLM (T := T) n)
  have hterm (m : ℤ) : fourierCoeffCLM (T := T) n (a.ofConv m • fourier (T := T) m) =
      a.ofConv m * (Pi.single m 1 : ℤ → ℂ) n := by
    rw [map_smul, smul_eq_mul]; congr 1; exact congrFun (fourierCoeff_fourier (T := T) m) n
  simp only [hterm] at h; have htsum := h.tsum_eq
  rw [tsum_eq_single n (fun m hm ↦ by simp [Pi.single_eq_of_ne (Ne.symm hm)])] at htsum
  simpa [fourierCoeffCLM] using htsum.symm

/-- Every synthesized function `fourierSynthesis T a` has an absolutely summable Fourier series. -/
theorem hasAbsSummableFourier_fourierSynthesis (a : AddLpOneAlgebra ℤ) :
    HasAbsSummableFourier (fourierSynthesis T a : AddCircle T → ℂ) := by
  simpa [HasAbsSummableFourier] using a.summable_norm_ofConv

/-- Fourier synthesis is isometric for the Wiener norm (`wienerNorm (fourierSynthesis T a) = ‖a‖`).
-/
@[simp] theorem wienerNorm_fourierSynthesis (a : AddLpOneAlgebra ℤ) :
    wienerNorm (fourierSynthesis T a : AddCircle T → ℂ) = ‖a‖ := by
  simp [wienerNorm_def, AddLpOneAlgebra.tsum_norm_ofConv]

/-- Fourier synthesis preserves addition on `AddLpOneAlgebra ℤ`. -/
@[simp] theorem fourierSynthesis_add (a b : AddLpOneAlgebra ℤ) :
    fourierSynthesis T (a + b) = fourierSynthesis T a + fourierSynthesis T b := by
  refine (hasSum_fourierSynthesis (T := T) (a + b)).unique ?_
  convert (hasSum_fourierSynthesis (T := T) a).add (hasSum_fourierSynthesis (T := T) b) using 1
  ext n; simp [add_smul]

/-- Fourier synthesis preserves complex scalar multiplication on `AddLpOneAlgebra ℤ`. -/
@[simp] theorem fourierSynthesis_smul (c : ℂ) (a : AddLpOneAlgebra ℤ) :
    fourierSynthesis T (c • a) = c • fourierSynthesis T a := by
  refine (hasSum_fourierSynthesis (T := T) (c • a)).unique ?_
  convert (hasSum_fourierSynthesis (T := T) a).const_smul c using 1
  ext n; simp [mul_smul]

/-- Fourier synthesis intertwines discrete convolution with pointwise multiplication. -/
@[simp] theorem fourierSynthesis_mul (a b : AddLpOneAlgebra ℤ) :
    fourierSynthesis T (a * b) = fourierSynthesis T a * fourierSynthesis T b := by
  ext x; rw [mul_apply, fourierSynthesis_apply, fourierSynthesis_apply,
    fourierSynthesis_apply]
  have ha : Summable fun m : ℤ ↦ ‖a.ofConv m * fourier m x‖ := by
    simpa [norm_mul, fourier_apply] using a.summable_norm_ofConv
  have hb : Summable fun k : ℤ ↦ ‖b.ofConv k * fourier k x‖ := by
    simpa [norm_mul, fourier_apply] using b.summable_norm_ofConv
  refine Eq.trans (tsum_congr fun n ↦ ?_) (DiscreteConvolution.hasSum_tsum_mul_sub ha hb).tsum_eq
  refine ((a.summable_ofConv_mul_sub b n).tsum_mul_right _).symm.trans (tsum_congr fun m ↦ ?_)
  have hf : fourier (T := T) m x * fourier (n - m) x = fourier n x := by
    rw [← fourier_add, add_sub_cancel]
  rw [← hf]; ring

/-- Fourier synthesis intertwines the group involution with pointwise complex conjugation. -/
@[simp] theorem fourierSynthesis_star (a : AddLpOneAlgebra ℤ) :
    fourierSynthesis T (star a) = star (fourierSynthesis T a) := by
  ext x; rw [ContinuousMap.star_apply, fourierSynthesis_apply, fourierSynthesis_apply]
  change (∑' n : ℤ, star (a.ofConv (-n)) * fourier n x) =
    starRingEnd ℂ (∑' n : ℤ, a.ofConv n * fourier n x)
  refine Eq.symm <| (Complex.conj_tsum _).trans <|
    ((Equiv.neg ℤ).tsum_eq _).symm.trans (tsum_congr fun n ↦ ?_)
  simp only [Equiv.neg_apply, map_mul, ← fourier_neg, neg_neg, RCLike.star_def]

variable (T) in
/-- Fourier synthesis bundled as `AddLpOneAlgebra ℤ →⋆ₐ[ℂ] C(AddCircle T, ℂ)`. -/
def fourierSynthesisStarAlgHom : AddLpOneAlgebra ℤ →⋆ₐ[ℂ] C(AddCircle T, ℂ) where
  toFun := fourierSynthesis T
  map_one' := fourierSynthesis_one
  map_mul' := fourierSynthesis_mul
  map_zero' := fourierSynthesis_zero
  map_add' := fourierSynthesis_add
  commutes' c := by
    rw [AddLpOneAlgebra.algebraMap_eq_single, fourierSynthesis_single,
      Algebra.algebraMap_eq_smul_one, ← fourierSynthesis_one, AddLpOneAlgebra.one_def,
      fourierSynthesis_single, one_smul]
  map_star' := fourierSynthesis_star

/-- Application of `fourierSynthesisStarAlgHom T` agrees with `fourierSynthesis T`. -/
@[simp] theorem fourierSynthesisStarAlgHom_apply (a : AddLpOneAlgebra ℤ) :
    fourierSynthesisStarAlgHom T a = fourierSynthesis T a := (rfl)

private def fourierAnalysisAux {f : C(AddCircle T, ℂ)}
    (hf : HasAbsSummableFourier (f : AddCircle T → ℂ)) : AddLpOneAlgebra ℤ :=
  AddLpOneAlgebra.toConv ⟨fourierCoeff (f : AddCircle T → ℂ),
    memℓp_gen <| by simpa using (hasAbsSummableFourier_iff _).mp hf⟩

private theorem fourierSynthesis_fourierAnalysisAux {f : C(AddCircle T, ℂ)}
    (hf : HasAbsSummableFourier (f : AddCircle T → ℂ)) :
    fourierSynthesis T (fourierAnalysisAux hf) = f := by
  rw [← sub_eq_zero, ContinuousMap.eq_zero_iff_forall_fourierCoeff_eq_zero]
  intro n
  have h1 : Integrable (fourierSynthesis T (fourierAnalysisAux hf)) haarAddCircle :=
    (fourierSynthesis T (fourierAnalysisAux hf)).continuous
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h2 : Integrable f haarAddCircle :=
    f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hsub : (⇑(fourierSynthesis T (fourierAnalysisAux hf) - f) : AddCircle T → ℂ) =
      ⇑(fourierSynthesis T (fourierAnalysisAux hf)) + -⇑f := by ext x; exact sub_eq_add_neg _ _
  rw [hsub, congrFun (AddCircle.fourierCoeff_add h1 h2.neg) n, Pi.add_apply,
    fourierCoeff_fourierSynthesis]
  have hneg : fourierCoeff (-⇑f) n = -fourierCoeff (⇑f) n := by
    simpa using AddCircle.fourierCoeff_const_smul (⇑f) (-1 : ℂ) n
  rw [hneg]; exact add_neg_cancel (fourierCoeff (⇑f) n)

private theorem hasAbsSummableFourier_iff_mem_range (f : C(AddCircle T, ℂ)) :
    HasAbsSummableFourier (f : AddCircle T → ℂ) ↔ f ∈ Set.range (fourierSynthesis T) :=
  ⟨fun hf ↦ ⟨fourierAnalysisAux hf, fourierSynthesis_fourierAnalysisAux hf⟩,
    by rintro ⟨a, rfl⟩; exact hasAbsSummableFourier_fourierSynthesis a⟩

variable (T) in
/-- The Wiener algebra $A(\mathbb{T}_T)$ of continuous functions on `AddCircle T` with absolutely
summable Fourier series, bundled as a unital $\star$-subalgebra of `C(AddCircle T, ℂ)`. -/
def wienerSubalgebra : StarSubalgebra ℂ C(AddCircle T, ℂ) where
  carrier := {f : C(AddCircle T, ℂ) | HasAbsSummableFourier (f : AddCircle T → ℂ)}
  mul_mem' {f g} hf hg := by
    obtain ⟨a, rfl⟩ := (hasAbsSummableFourier_iff_mem_range f).1 hf
    obtain ⟨b, rfl⟩ := (hasAbsSummableFourier_iff_mem_range g).1 hg
    exact (hasAbsSummableFourier_iff_mem_range _).2 ⟨a * b, fourierSynthesis_mul a b⟩
  one_mem' := (hasAbsSummableFourier_iff_mem_range 1).2 ⟨1, fourierSynthesis_one⟩
  add_mem' {f g} hf hg := by
    obtain ⟨a, rfl⟩ := (hasAbsSummableFourier_iff_mem_range f).1 hf
    obtain ⟨b, rfl⟩ := (hasAbsSummableFourier_iff_mem_range g).1 hg
    exact (hasAbsSummableFourier_iff_mem_range _).2 ⟨a + b, fourierSynthesis_add a b⟩
  zero_mem' := (hasAbsSummableFourier_iff_mem_range 0).2 ⟨0, fourierSynthesis_zero⟩
  algebraMap_mem' c := (hasAbsSummableFourier_iff_mem_range _).2
    ⟨algebraMap ℂ _ c, (fourierSynthesisStarAlgHom T).commutes c⟩
  star_mem' {f} hf := by
    obtain ⟨a, rfl⟩ := (hasAbsSummableFourier_iff_mem_range f).1 hf
    exact (hasAbsSummableFourier_iff_mem_range _).2 ⟨star a, fourierSynthesis_star a⟩

/-- Membership in `wienerSubalgebra T` is equivalent to `HasAbsSummableFourier`. -/
@[simp, grind =] theorem mem_wienerSubalgebra_iff (f : C(AddCircle T, ℂ)) :
    f ∈ wienerSubalgebra T ↔ HasAbsSummableFourier (f : AddCircle T → ℂ) := Iff.rfl

/-- Every Fourier monomial `fourier n` belongs to `wienerSubalgebra T`. -/
theorem fourier_mem_wienerSubalgebra (n : ℤ) : fourier (T := T) n ∈ wienerSubalgebra T :=
  (hasAbsSummableFourier_iff_mem_range _).2 ⟨AddLpOneAlgebra.single n 1, by simp⟩

variable (T) in
/-- Unital $\star$-algebra isomorphism `AddLpOneAlgebra ℤ ≃⋆ₐ[ℂ] wienerSubalgebra T` via Fourier
synthesis, with inverse given by `fourierCoeff`. -/
def fourierSynthesisStarAlgEquiv : AddLpOneAlgebra ℤ ≃⋆ₐ[ℂ] wienerSubalgebra T where
  toFun a := ⟨fourierSynthesis T a, hasAbsSummableFourier_fourierSynthesis a⟩
  invFun f := fourierAnalysisAux f.property
  left_inv a := by ext n; exact fourierCoeff_fourierSynthesis a n
  right_inv f := Subtype.ext <| fourierSynthesis_fourierAnalysisAux f.property
  map_mul' a b := Subtype.ext <| fourierSynthesis_mul a b
  map_add' a b := Subtype.ext <| fourierSynthesis_add a b
  map_smul' c a := Subtype.ext <| fourierSynthesis_smul c a
  map_star' a := Subtype.ext <| fourierSynthesis_star a

/-- Coercing `fourierSynthesisStarAlgEquiv T a` to `C(AddCircle T, ℂ)` yields
`fourierSynthesis T a`. -/
@[simp] theorem coe_fourierSynthesisStarAlgEquiv_apply (a : AddLpOneAlgebra ℤ) :
    ((fourierSynthesisStarAlgEquiv T a : wienerSubalgebra T) : C(AddCircle T, ℂ)) =
      fourierSynthesis T a := (rfl)

/-- The `n`-th coordinate of `(fourierSynthesisStarAlgEquiv T).symm f` is `fourierCoeff f n`. -/
@[simp] theorem ofConv_fourierSynthesisStarAlgEquiv_symm_apply (f : wienerSubalgebra T) (n : ℤ) :
    ((fourierSynthesisStarAlgEquiv T).symm f).ofConv n =
      fourierCoeff ((f : C(AddCircle T, ℂ)) : AddCircle T → ℂ) n := (rfl)

/-! ### Bernstein's supercritical periodic Sobolev embedding (`s > 1 / 2`) -/

section SobolevEmbedding
variable {s : ℝ}

/-- For `s > 1 / 2`, every `c : TauCeti.CircleSobolev s ℂ` has coefficients in `ℓ¹(ℤ, ℂ)`. -/
theorem memℓp_one_circleSobolev_coeff (hs : 1 / 2 < s) (c : TauCeti.CircleSobolev s ℂ) :
    Memℓp c.coeff 1 :=
  memℓp_gen <| by simpa using TauCeti.CircleSobolev.summable_norm_coeff hs c

/-- Bernstein's coefficient embedding of `TauCeti.CircleSobolev s ℂ` (`s > 1 / 2`) into
`AddLpOneAlgebra ℤ`. -/
def circleSobolevToLpOne (hs : 1 / 2 < s) (c : TauCeti.CircleSobolev s ℂ) : AddLpOneAlgebra ℤ :=
  AddLpOneAlgebra.toConv ⟨c.coeff, memℓp_one_circleSobolev_coeff hs c⟩

/-- Definitional equation for `circleSobolevToLpOne hs c` via `AddLpOneAlgebra.toConv`. -/
theorem circleSobolevToLpOne_def (hs : 1 / 2 < s) (c : TauCeti.CircleSobolev s ℂ) :
    circleSobolevToLpOne hs c =
      AddLpOneAlgebra.toConv ⟨c.coeff, memℓp_one_circleSobolev_coeff hs c⟩ := (rfl)

/-- The `n`-th coordinate of `circleSobolevToLpOne hs c` is `c.coeff n`. -/
@[simp, grind =] theorem ofConv_circleSobolevToLpOne_apply (hs : 1 / 2 < s)
    (c : TauCeti.CircleSobolev s ℂ) (n : ℤ) :
    (circleSobolevToLpOne hs c).ofConv n = c.coeff n := (rfl)

/-- Fourier synthesis on `circleSobolevToLpOne hs c` agrees with `toContinuousMap T hs c`. -/
@[simp] theorem fourierSynthesis_circleSobolevToLpOne (hs : 1 / 2 < s)
    (c : TauCeti.CircleSobolev s ℂ) :
    fourierSynthesis T (circleSobolevToLpOne hs c) =
      TauCeti.CircleSobolev.toContinuousMap T hs c := by
  ext x; rw [fourierSynthesis_apply, TauCeti.CircleSobolev.toContinuousMap_apply]
  exact tsum_congr fun n ↦ by simp [mul_comm]

/-- Bernstein's supercritical Sobolev embedding: for `s > 1 / 2`,
`TauCeti.CircleSobolev.toContinuousMap T hs c ∈ wienerSubalgebra T`. -/
theorem toContinuousMap_mem_wienerSubalgebra (hs : 1 / 2 < s) (c : TauCeti.CircleSobolev s ℂ) :
    TauCeti.CircleSobolev.toContinuousMap T hs c ∈ wienerSubalgebra T := by
  rw [← fourierSynthesis_circleSobolevToLpOne hs c, mem_wienerSubalgebra_iff]
  exact hasAbsSummableFourier_fourierSynthesis (circleSobolevToLpOne hs c)

/-- For `s > 1 / 2`, `wienerNorm (toContinuousMap T hs c) = ‖circleSobolevToLpOne hs c‖`. -/
@[simp] theorem wienerNorm_toContinuousMap (hs : 1 / 2 < s) (c : TauCeti.CircleSobolev s ℂ) :
    wienerNorm (TauCeti.CircleSobolev.toContinuousMap T hs c : AddCircle T → ℂ) =
      ‖circleSobolevToLpOne hs c‖ := by
  rw [← fourierSynthesis_circleSobolevToLpOne hs c, wienerNorm_fourierSynthesis]

/-- Bernstein's quantitative Wiener-norm bound on `toContinuousMap T hs c` for `s > 1 / 2`. -/
theorem wienerNorm_toContinuousMap_le (hs : 1 / 2 < s) (c : TauCeti.CircleSobolev s ℂ) :
    wienerNorm (TauCeti.CircleSobolev.toContinuousMap T hs c : AddCircle T → ℂ) ≤
      Real.sqrt (∑' n : ℤ, (1 + |(n : ℝ)|) ^ (-2 * s)) * ‖c‖ := by
  rw [wienerNorm_toContinuousMap, ← AddLpOneAlgebra.tsum_norm_ofConv]
  simp only [ofConv_circleSobolevToLpOne_apply]
  refine (TauCeti.CircleSobolev.tsum_norm_coeff_le hs c).trans_eq ?_
  congr 2; exact tsum_congr fun n ↦ by rw [TauCeti.CircleSobolev.weight_def, neg_mul]

end SobolevEmbedding

/-! ### Characters of `AddLpOneAlgebra ℤ` and `wienerSubalgebra T` via `AddCircle T` -/

section CharactersAddCircle

/-- Evaluating `circleCharAlgHom (toCircle x)` recovers `fourierSynthesis T a x`. -/
theorem circleCharAlgHom_toCircle (x : AddCircle T) (a : AddLpOneAlgebra ℤ) :
    AddLpOneAlgebra.circleCharAlgHom (toCircle x) a = fourierSynthesis T a x := by
  rw [AddLpOneAlgebra.circleCharAlgHom_apply, fourierSynthesis_apply]
  exact tsum_congr fun n ↦ by rw [fourier_apply, toCircle_zsmul, Circle.coe_zpow]

variable (T) in
/-- Every `φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ` is evaluation of `fourierSynthesis T` at a unique
`x : AddCircle T`. -/
theorem existsUnique_addLpOne_algHom_eq_fourierSynthesis (φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) :
    ∃! x : AddCircle T, ∀ a : AddLpOneAlgebra ℤ, φ a = fourierSynthesis T a x := by
  let hhomeo := homeomorphCircle (T := T) hT.out.ne'
  obtain ⟨z, hz, hz_uniq⟩ := AddLpOneAlgebra.existsUnique_circleCharAlgHom φ
  refine ⟨hhomeo.symm z, fun a ↦ ?_, fun y hy ↦ ?_⟩
  · have hzx : toCircle (hhomeo.symm z) = z := by
      simpa only [hhomeo, homeomorphCircle_apply] using hhomeo.apply_symm_apply z
    calc
      φ a = AddLpOneAlgebra.circleCharAlgHom z a := by rw [hz]
      _ = AddLpOneAlgebra.circleCharAlgHom (toCircle (hhomeo.symm z)) a := by rw [hzx]
      _ = fourierSynthesis T a (hhomeo.symm z) := circleCharAlgHom_toCircle _ _
  · have hzy : toCircle y = z := hz_uniq (toCircle y) <| by
      ext a; rw [circleCharAlgHom_toCircle, hy a]
    exact hhomeo.injective <| by
      simpa only [hhomeo, homeomorphCircle_apply, hzy] using (hhomeo.apply_symm_apply z).symm

variable (T) in
/-- Equivalence between `AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ` and `AddCircle T`. -/
def addLpOneAlgHomEquivAddCircle : (AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) ≃ AddCircle T :=
  AddLpOneAlgebra.algHomEquivCircle.trans (homeomorphCircle (T := T) hT.out.ne').toEquiv.symm

/-- Applying `toCircle` to `addLpOneAlgHomEquivAddCircle T φ` recovers `algHomEquivCircle φ`. -/
@[simp] theorem toCircle_addLpOneAlgHomEquivAddCircle (φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ) :
    toCircle (addLpOneAlgHomEquivAddCircle T φ) = AddLpOneAlgebra.algHomEquivCircle φ := by
  rw [← homeomorphCircle_apply (T := T) hT.out.ne']
  exact (homeomorphCircle (T := T) hT.out.ne').apply_symm_apply _

/-- The inverse of `addLpOneAlgHomEquivAddCircle T` sends `x` to evaluation of
`fourierSynthesis T · x`. -/
@[simp] theorem addLpOneAlgHomEquivAddCircle_symm_apply (x : AddCircle T) (a : AddLpOneAlgebra ℤ) :
    (addLpOneAlgHomEquivAddCircle T).symm x a = fourierSynthesis T a x := by
  change AddLpOneAlgebra.circleCharAlgHom (homeomorphCircle (T := T) hT.out.ne' x) a = _
  rw [homeomorphCircle_apply, circleCharAlgHom_toCircle]

variable (T) in
/-- Point evaluation at `x : AddCircle T` on `wienerSubalgebra T`. -/
def wienerEvalAlgHom (x : AddCircle T) : wienerSubalgebra T →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalStarAlgHom ℂ ℂ x).toAlgHom.comp (wienerSubalgebra T).val

/-- Evaluation formula `wienerEvalAlgHom T x f = (f : C(AddCircle T, ℂ)) x`. -/
@[simp, grind =] theorem wienerEvalAlgHom_apply (x : AddCircle T) (f : wienerSubalgebra T) :
    wienerEvalAlgHom T x f = (f : C(AddCircle T, ℂ)) x := (rfl)

variable (T) in
/-- Every `ψ : wienerSubalgebra T →ₐ[ℂ] ℂ` is point evaluation at a unique `x : AddCircle T`. -/
theorem existsUnique_wienerSubalgebra_algHom_eq_eval (ψ : wienerSubalgebra T →ₐ[ℂ] ℂ) :
    ∃! x : AddCircle T, ∀ f : wienerSubalgebra T, ψ f = (f : C(AddCircle T, ℂ)) x := by
  let φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ := ψ.comp (AlgHom.ofClass (fourierSynthesisStarAlgEquiv T))
  obtain ⟨x, hx, hx_uniq⟩ := existsUnique_addLpOne_algHom_eq_fourierSynthesis T φ
  refine ⟨x, fun f ↦ ?_, fun y hy ↦ hx_uniq y fun a ↦ hy (fourierSynthesisStarAlgEquiv T a)⟩
  have ha := hx ((fourierSynthesisStarAlgEquiv T).symm f)
  have hfa := (fourierSynthesisStarAlgEquiv T).apply_symm_apply f
  have hval : fourierSynthesis T ((fourierSynthesisStarAlgEquiv T).symm f) =
      (f : C(AddCircle T, ℂ)) := congrArg Subtype.val hfa
  calc
    ψ f = φ ((fourierSynthesisStarAlgEquiv T).symm f) := by simp [φ, hfa]
    _ = fourierSynthesis T ((fourierSynthesisStarAlgEquiv T).symm f) x := ha
    _ = (f : C(AddCircle T, ℂ)) x := by rw [hval]

variable (T) in
/-- Equivalence between `wienerSubalgebra T →ₐ[ℂ] ℂ` and `AddCircle T`. -/
def wienerAlgHomEquivAddCircle : (wienerSubalgebra T →ₐ[ℂ] ℂ) ≃ AddCircle T where
  toFun ψ := addLpOneAlgHomEquivAddCircle T
    (ψ.comp (AlgHom.ofClass (fourierSynthesisStarAlgEquiv T)))
  invFun := wienerEvalAlgHom T
  left_inv ψ := by
    ext f
    set φ : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ := ψ.comp (AlgHom.ofClass (fourierSynthesisStarAlgEquiv T))
    have eval_eq := congrArg (fun η : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ ↦
      η ((fourierSynthesisStarAlgEquiv T).symm f))
      ((addLpOneAlgHomEquivAddCircle T).symm_apply_apply φ)
    have hfa := (fourierSynthesisStarAlgEquiv T).apply_symm_apply f
    have hval : fourierSynthesis T ((fourierSynthesisStarAlgEquiv T).symm f) =
        (f : C(AddCircle T, ℂ)) := congrArg Subtype.val hfa
    rw [addLpOneAlgHomEquivAddCircle_symm_apply, hval] at eval_eq
    simpa [wienerEvalAlgHom_apply, φ, hfa] using eval_eq
  right_inv x := by
    refine (addLpOneAlgHomEquivAddCircle T).symm.injective ?_
    rw [Equiv.symm_apply_apply]; ext a; simp [wienerEvalAlgHom_apply]

/-- The inverse of `wienerAlgHomEquivAddCircle T` sends `x : AddCircle T` to
`wienerEvalAlgHom T x`. -/
@[simp] theorem wienerAlgHomEquivAddCircle_symm_apply (x : AddCircle T) :
    (wienerAlgHomEquivAddCircle T).symm x = wienerEvalAlgHom T x := (rfl)

/-- Evaluating `f : wienerSubalgebra T` at `wienerAlgHomEquivAddCircle T ψ` recovers `ψ f`. -/
@[simp] theorem wienerEvalAlgHom_wienerAlgHomEquivAddCircle (ψ : wienerSubalgebra T →ₐ[ℂ] ℂ)
    (f : wienerSubalgebra T) :
    (f : C(AddCircle T, ℂ)) (wienerAlgHomEquivAddCircle T ψ) = ψ f := by
  change wienerEvalAlgHom T (wienerAlgHomEquivAddCircle T ψ) f = ψ f
  rw [← wienerAlgHomEquivAddCircle_symm_apply, Equiv.symm_apply_apply]

/-- Every `ψ : wienerSubalgebra T →ₐ[ℂ] ℂ` automatically preserves `star`. -/
theorem wienerSubalgebra_algHom_map_star (ψ : wienerSubalgebra T →ₐ[ℂ] ℂ)
    (f : wienerSubalgebra T) : ψ (star f) = star (ψ f) := by
  rw [← wienerEvalAlgHom_wienerAlgHomEquivAddCircle ψ (star f),
    ← wienerEvalAlgHom_wienerAlgHomEquivAddCircle ψ f]; rfl

end CharactersAddCircle

/-! ### Wiener's $1/f$ Tauberian invertibility theorem and spectrum -/

section WienerTauberian

variable (T) in
/-- **Wiener's Tauberian invertibility theorem for `AddLpOneAlgebra ℤ`.** -/
theorem isUnit_iff_forall_fourierSynthesis_ne_zero {a : AddLpOneAlgebra ℤ} :
    IsUnit a ↔ ∀ x : AddCircle T, fourierSynthesis T a x ≠ 0 := by
  refine ⟨fun ha x ↦ ((ContinuousMap.isUnit_iff_forall_ne_zero _).1
    (ha.map (fourierSynthesisStarAlgHom T))) x, fun hne ↦ ?_⟩
  by_contra ha
  obtain ⟨χ, hχ⟩ := WeakDual.CharacterSpace.exists_apply_eq_zero ha
  obtain ⟨x, hx, -⟩ := existsUnique_addLpOne_algHom_eq_fourierSynthesis T
    (WeakDual.CharacterSpace.equivAlgHom χ)
  exact hne x (by rw [← hx a]; exact hχ)

variable (T) in
/-- The complex spectrum of `a : AddLpOneAlgebra ℤ` equals `Set.range (fourierSynthesis T a)`. -/
theorem spectrum_eq_range_fourierSynthesis (a : AddLpOneAlgebra ℤ) :
    spectrum ℂ a = Set.range (fourierSynthesis T a) := by
  have hmap (z : ℂ) (x : AddCircle T) :
      fourierSynthesis T (algebraMap ℂ (AddLpOneAlgebra ℤ) z - a) x =
        z - fourierSynthesis T a x := by
    rw [← fourierSynthesisStarAlgHom_apply, map_sub, AlgHomClass.commutes]; rfl
  ext z; rw [spectrum.mem_iff, isUnit_iff_forall_fourierSynthesis_ne_zero T]; push Not
  simp only [Set.mem_range, hmap z, sub_eq_zero]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩, fun ⟨x, hx⟩ ↦ ⟨x, hx.symm⟩⟩

/-- **Wiener's $1/f$ unit theorem for `wienerSubalgebra T`.** -/
theorem wienerSubalgebra_isUnit_iff {f : wienerSubalgebra T} :
    IsUnit f ↔ ∀ x : AddCircle T, (f : C(AddCircle T, ℂ)) x ≠ 0 := by
  have hf : fourierSynthesis T ((fourierSynthesisStarAlgEquiv T).symm f) =
      (f : C(AddCircle T, ℂ)) :=
    congrArg Subtype.val ((fourierSynthesisStarAlgEquiv T).apply_symm_apply f)
  have heq : IsUnit f ↔ IsUnit ((fourierSynthesisStarAlgEquiv T).symm f) :=
    ⟨fun h ↦ h.map (fourierSynthesisStarAlgEquiv T).symm.toRingEquiv.toRingHom,
      fun h ↦ by simpa using h.map (fourierSynthesisStarAlgEquiv T).toRingEquiv.toRingHom⟩
  rw [heq, isUnit_iff_forall_fourierSynthesis_ne_zero T, hf]

/-- The complex spectrum of `f : wienerSubalgebra T` is `Set.range (f : C(AddCircle T, ℂ))`. -/
theorem wienerSubalgebra_spectrum_eq_range (f : wienerSubalgebra T) :
    spectrum ℂ f = Set.range (f : C(AddCircle T, ℂ)) := by
  have hf : fourierSynthesis T ((fourierSynthesisStarAlgEquiv T).symm f) =
      (f : C(AddCircle T, ℂ)) :=
    congrArg Subtype.val ((fourierSynthesisStarAlgEquiv T).apply_symm_apply f)
  have hsymm : (fourierSynthesisStarAlgEquiv T).symm.toAlgEquiv f =
      (fourierSynthesisStarAlgEquiv T).symm f := rfl
  rw [← AlgEquiv.spectrum_eq (fourierSynthesisStarAlgEquiv T).symm.toAlgEquiv f, hsymm,
    spectrum_eq_range_fourierSynthesis T, hf]

/-- **Wiener's $1/f$ theorem on `C(AddCircle T, ℂ)`.** If `f : C(AddCircle T, ℂ)` has an absolutely
summable Fourier series and vanishes nowhere, then `x ↦ (f x)⁻¹` also has an absolutely summable
Fourier series. -/
theorem HasAbsSummableFourier.inv {f : C(AddCircle T, ℂ)}
    (hf : HasAbsSummableFourier (f : AddCircle T → ℂ)) (hne : ∀ x : AddCircle T, f x ≠ 0) :
    HasAbsSummableFourier (fun x : AddCircle T ↦ (f x)⁻¹) := by
  let F : wienerSubalgebra T := ⟨f, hf⟩
  obtain ⟨u, hu⟩ := (wienerSubalgebra_isUnit_iff (T := T) (f := F)).2 hne
  let g : C(AddCircle T, ℂ) := ((↑u⁻¹ : wienerSubalgebra T) : C(AddCircle T, ℂ))
  have hmul : f * g = 1 := by
    have hF : (u : wienerSubalgebra T) * ↑u⁻¹ = 1 := Units.mul_inv u
    rw [hu] at hF; exact congrArg Subtype.val hF
  have hrec : (fun x : AddCircle T ↦ (f x)⁻¹) = (g : AddCircle T → ℂ) := by
    ext x; exact inv_eq_of_mul_eq_one_right (by simpa using DFunLike.congr_fun hmul x)
  rw [hrec]; exact (↑u⁻¹ : wienerSubalgebra T).property

end WienerTauberian
end WienerAlgebra

/-! ### Explicit separating witnesses on `UnitAddCircle` -/

section UnitWitnesses

/-- The non-constant function `2 + fourier 1` on `UnitAddCircle` lies in `wienerSubalgebra 1`. -/
theorem two_add_fourier_one_mem_wienerSubalgebra :
    (2 + fourier 1 : C(UnitAddCircle, ℂ)) ∈ wienerSubalgebra 1 :=
  add_mem (by simp) (fourier_mem_wienerSubalgebra 1)

/-- `2 + fourier 1` vanishes nowhere on `UnitAddCircle`. -/
theorem two_add_fourier_one_apply_ne_zero (x : UnitAddCircle) : (2 : ℂ) + fourier 1 x ≠ 0 := by
  intro h; have h1 : ‖fourier 1 x‖ = 1 := by rw [fourier_apply]; exact Circle.norm_coe _
  have hnorm := congrArg norm (eq_neg_of_add_eq_zero_left h)
  rw [norm_neg, h1] at hnorm; norm_num at hnorm

/-- `⟨2 + fourier 1, ...⟩` is a unit in `wienerSubalgebra 1`. -/
theorem isUnit_two_add_fourier_one :
    IsUnit (⟨2 + fourier 1, two_add_fourier_one_mem_wienerSubalgebra⟩ : wienerSubalgebra 1) :=
  wienerSubalgebra_isUnit_iff.2 two_add_fourier_one_apply_ne_zero

/-- The reciprocal `x ↦ (2 + fourier 1 x)⁻¹` on `UnitAddCircle` has an absolutely summable Fourier
series. -/
theorem hasAbsSummableFourier_inv_two_add_fourier_one :
    HasAbsSummableFourier (fun x : UnitAddCircle ↦ ((2 : ℂ) + fourier 1 x)⁻¹) := by
  have hfun : (fun x : UnitAddCircle ↦ ((2 : ℂ) + fourier 1 x)⁻¹) =
      fun x : UnitAddCircle ↦ ((2 + fourier 1 : C(UnitAddCircle, ℂ)) x)⁻¹ := by
    ext x; rw [add_apply]; rfl
  rw [hfun]; exact HasAbsSummableFourier.inv
    ((mem_wienerSubalgebra_iff _).1 two_add_fourier_one_mem_wienerSubalgebra)
    two_add_fourier_one_apply_ne_zero

/-- `1 - fourier 1` on `UnitAddCircle` belongs to `wienerSubalgebra 1`. -/
theorem one_sub_fourier_one_mem_wienerSubalgebra :
    (1 - fourier 1 : C(UnitAddCircle, ℂ)) ∈ wienerSubalgebra 1 :=
  sub_mem (wienerSubalgebra (1 : ℝ)).one_mem (fourier_mem_wienerSubalgebra 1)

/-- `1 - fourier 1` vanishes at `0 : UnitAddCircle`. -/
theorem one_sub_fourier_one_eval_zero :
    ((1 - fourier 1 : C(UnitAddCircle, ℂ)) (0 : UnitAddCircle)) = 0 := by simp

/-- Because `1 - fourier 1` vanishes at `0`, it is not a unit in `wienerSubalgebra 1`. -/
theorem not_isUnit_one_sub_fourier_one :
    ¬ IsUnit (⟨1 - fourier 1, one_sub_fourier_one_mem_wienerSubalgebra⟩ : wienerSubalgebra 1) := by
  rw [wienerSubalgebra_isUnit_iff]; push Not; exact ⟨0, one_sub_fourier_one_eval_zero⟩

/-- The periodic half-period step function on `UnitAddCircle`, lifted from
`Set.indicator (Set.Ioc 0 (1 / 2)) 1` on `(0, 1]`. -/
def unitHalfStep : UnitAddCircle → ℂ :=
  AddCircle.liftIoc 1 0 (Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) 1)

/-- Definitional equation for `unitHalfStep` as the period-`1` lift of
`Set.indicator (Set.Ioc 0 (1 / 2)) 1`. -/
theorem unitHalfStep_def :
    unitHalfStep = AddCircle.liftIoc 1 0 (Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) 1) := (rfl)

/-- At every positive odd harmonic `2 * k + 1` (`k : ℕ`), `‖fourierCoeff unitHalfStep (2*k + 1)‖`
equals `1 / (Real.pi * (2 * k + 1))`. -/
theorem norm_fourierCoeff_unitHalfStep_odd (k : ℕ) :
    ‖fourierCoeff unitHalfStep (2 * (k : ℤ) + 1)‖ = 1 / (Real.pi * (2 * (k : ℝ) + 1)) := by
  set n : ℤ := 2 * (k : ℤ) + 1
  have hn_pos : (0 : ℝ) < 2 * (k : ℝ) + 1 := by positivity
  have hn_cast : (n : ℝ) = 2 * (k : ℝ) + 1 := by simp [n]
  set c : ℂ := -2 * Real.pi * Complex.I * n
  have hc_ne : c ≠ 0 := by
    simp only [c, ne_eq, mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, Complex.ofReal_eq_zero,
      Real.pi_ne_zero, Complex.I_ne_zero, Int.cast_eq_zero, false_or]; omega
  have hcoeff : fourierCoeff unitHalfStep n = (Complex.exp (c * (1 / 2 : ℝ)) - 1) / c := by
    rw [unitHalfStep_def, fourierCoeff_liftIoc_eq, fourierCoeffOn_eq_integral, zero_add, sub_zero,
      div_self one_ne_zero, one_smul, intervalIntegral.integral_of_le zero_le_one]
    have hind : EqOn
        (fun x : ℝ ↦ fourier (-n) (x : UnitAddCircle) •
          Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) (1 : ℝ → ℂ) x)
        (Set.indicator (Set.Ioc (0 : ℝ) (1 / 2)) fun x : ℝ ↦ fourier (-n) (x : UnitAddCircle))
        (Set.Ioc 0 1) := fun x _ ↦ by
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) (1 / 2)
      · simp only [Set.indicator_of_mem hx, Pi.one_apply, smul_eq_mul, mul_one]
      · simp only [Set.indicator_of_notMem hx, smul_zero]
    have hinter : Set.Ioc (0 : ℝ) 1 ∩ Set.Ioc 0 (1 / 2) = Set.Ioc 0 (1 / 2) :=
      Set.inter_eq_right.2 (Set.Ioc_subset_Ioc_right (by norm_num))
    rw [setIntegral_congr_fun measurableSet_Ioc hind, setIntegral_indicator measurableSet_Ioc,
      hinter, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hexp (x : ℝ) : fourier (-n) (x : UnitAddCircle) = Complex.exp (c * x) := by
      rw [fourier_coe_apply]; congr 1; simp only [c]; push_cast; ring
    simp_rw [hexp]; rw [integral_exp_mul_complex hc_ne]; simp
  have hexp_half : Complex.exp (c * (1 / 2 : ℝ)) = -1 := by
    set m : ℤ := -(k : ℤ)
    have hsplit : c * ((1 / 2 : ℝ) : ℂ) =
        (m : ℂ) * (2 * Real.pi * Complex.I) - Real.pi * Complex.I := by
      simp only [c, n, m]; push_cast; ring
    rw [hsplit, Complex.exp_sub, Complex.exp_int_mul_two_pi_mul_I m, Complex.exp_pi_mul_I]; norm_num
  rw [hcoeff, hexp_half, norm_div]
  have hnum : ‖(-1 - 1 : ℂ)‖ = 2 := by norm_num
  have hden : ‖c‖ = 2 * Real.pi * (2 * (k : ℝ) + 1) := by
    simp only [c, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, ← Complex.ofReal_intCast,
      hn_cast, Real.norm_of_nonneg hn_pos.le]
  rw [hnum, hden]; field_simp

/-- The discontinuous periodic step function `unitHalfStep` does not have an absolutely summable
Fourier series (`¬ HasAbsSummableFourier unitHalfStep`). -/
theorem not_hasAbsSummableFourier_unitHalfStep : ¬ HasAbsSummableFourier unitHalfStep := by
  rw [hasAbsSummableFourier_iff]; intro hs
  have hinj : Function.Injective fun k : ℕ ↦ (2 * (k : ℤ) + 1 : ℤ) := fun a b h ↦ by
    dsimp only at h; omega
  have hodd : Summable fun k : ℕ ↦ 1 / (Real.pi * (2 * (k : ℝ) + 1)) := by
    simpa only [Function.comp_def, norm_fourierCoeff_unitHalfStep_odd] using hs.comp_injective hinj
  have hharm : Summable fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)⁻¹ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦ ?_)
      (hodd.mul_left (2 * Real.pi))
    have hle : 2 * (k : ℝ) + 1 ≤ 2 * ((k : ℝ) + 1) := by linarith
    calc
      (((k + 1 : ℕ) : ℝ))⁻¹ = 1 / ((k : ℝ) + 1) := by push_cast; rw [one_div]
      _ = 2 * Real.pi * (1 / (Real.pi * (2 * ((k : ℝ) + 1)))) := by field_simp
      _ ≤ 2 * Real.pi * (1 / (Real.pi * (2 * (k : ℝ) + 1))) := by gcongr
  exact Real.not_summable_natCast_inv ((summable_nat_add_iff 1).1 hharm)

end UnitWitnesses
end AddCircle

/-! ### Angle-parameterized Fourier characters on `AddLpOneAlgebra ℤ` -/

namespace DiscreteConvolution
namespace AddLpOneAlgebra

section AngleCharactersZ

/-- Angle-parameterized Fourier evaluation character `AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ` at `θ : ℝ`,
defined canonically as `circleCharAlgHom (Circle.exp θ)`. -/
def angleCharAlgHom (θ : ℝ) : AddLpOneAlgebra ℤ →ₐ[ℂ] ℂ :=
  circleCharAlgHom (Circle.exp θ)

/-- Definitional equation `angleCharAlgHom θ = circleCharAlgHom (Circle.exp θ)`. -/
theorem angleCharAlgHom_def (θ : ℝ) :
    angleCharAlgHom θ = circleCharAlgHom (Circle.exp θ) := (rfl)

private theorem circle_exp_zpow (θ : ℝ) (k : ℤ) :
    ((Circle.exp θ : ℂ)) ^ k = Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [Circle.coe_exp, ← Complex.exp_intCast_mul]; congr 1; ring

/-- Pointwise evaluation formula for `angleCharAlgHom θ a`. -/
@[grind =] theorem angleCharAlgHom_apply (θ : ℝ) (a : AddLpOneAlgebra ℤ) :
    angleCharAlgHom θ a =
      ∑' k : ℤ, a.ofConv k * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [angleCharAlgHom_def, circleCharAlgHom_apply]
  exact tsum_congr fun k ↦ by rw [circle_exp_zpow]

/-- `angleCharAlgHom θ a` agrees with `AddCircle.fourierSynthesis (2 * π) a` at
`(θ : AddCircle (2 * π))`. -/
theorem angleCharAlgHom_eq_fourierSynthesis (θ : ℝ) (a : AddLpOneAlgebra ℤ) :
    angleCharAlgHom θ a =
      AddCircle.fourierSynthesis (2 * Real.pi) a (θ : AddCircle (2 * Real.pi)) := by
  have _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hto : AddCircle.toCircle (θ : AddCircle (2 * Real.pi)) = Circle.exp θ := by
    rw [AddCircle.toCircle_apply_mk, div_self Real.two_pi_pos.ne', one_mul]
  rw [angleCharAlgHom_def, ← hto, AddCircle.circleCharAlgHom_toCircle]

/-- Uniform contractivity `‖angleCharAlgHom θ a‖ ≤ ‖a‖` by the $\ell^1$ norm. -/
theorem norm_angleCharAlgHom_le (θ : ℝ) (a : AddLpOneAlgebra ℤ) :
    ‖angleCharAlgHom θ a‖ ≤ ‖a‖ :=
  norm_algHom_le (angleCharAlgHom θ) a

/-- For each fixed angle `θ : ℝ`, `angleCharAlgHom θ` is continuous on `AddLpOneAlgebra ℤ`. -/
theorem continuous_angleCharAlgHom (θ : ℝ) : Continuous (angleCharAlgHom θ) :=
  ((angleCharAlgHom θ).toLinearMap.mkContinuous 1 fun a ↦ by
    simpa using norm_angleCharAlgHom_le θ a).continuous

/-- For each `a : AddLpOneAlgebra ℤ`, `θ ↦ angleCharAlgHom θ a` is continuous on `ℝ`. -/
theorem continuous_angleCharAlgHom_left (a : AddLpOneAlgebra ℤ) :
    Continuous fun θ : ℝ ↦ angleCharAlgHom θ a := by
  simp_rw [angleCharAlgHom_eq_fourierSynthesis]
  exact (AddCircle.fourierSynthesis (2 * Real.pi) a).continuous.comp continuous_quot_mk

/-- `angleCharAlgHom` is `2π`-periodic in the angle variable `θ`. -/
@[simp] theorem angleCharAlgHom_add_two_pi (θ : ℝ) (a : AddLpOneAlgebra ℤ) :
    angleCharAlgHom (θ + 2 * Real.pi) a = angleCharAlgHom θ a := by
  rw [angleCharAlgHom_eq_fourierSynthesis, angleCharAlgHom_eq_fourierSynthesis]
  simp only [QuotientAddGroup.mk_add, AddCircle.coe_period, add_zero]

/-- Periodicity predicate `Function.Periodic (angleCharAlgHom · a) (2 * π)`. -/
theorem periodic_angleCharAlgHom (a : AddLpOneAlgebra ℤ) :
    Function.Periodic (fun θ : ℝ ↦ angleCharAlgHom θ a) (2 * Real.pi) :=
  fun θ ↦ angleCharAlgHom_add_two_pi θ a

/-- At `θ = 0`, `angleCharAlgHom 0 a` is the sum of all coordinates of `a`. -/
theorem angleCharAlgHom_zero_apply (a : AddLpOneAlgebra ℤ) :
    angleCharAlgHom 0 a = ∑' k : ℤ, a.ofConv k := by
  simp [angleCharAlgHom_apply]

/-- Evaluation of `angleCharAlgHom θ` on a point mass `single k c`. -/
@[simp, grind =] theorem angleCharAlgHom_single (θ : ℝ) (k : ℤ) (c : ℂ) :
    angleCharAlgHom θ (single k c) = c * Complex.exp (Complex.I * (k : ℂ) * (θ : ℂ)) := by
  rw [angleCharAlgHom_def, circleCharAlgHom_single, circle_exp_zpow]

/-- Every angle character `angleCharAlgHom θ` preserves the group involution `star`. -/
theorem angleCharAlgHom_star (θ : ℝ) (a : AddLpOneAlgebra ℤ) :
    angleCharAlgHom θ (star a) = star (angleCharAlgHom θ a) :=
  circleCharAlgHom_star (Circle.exp θ) a

/-- Extensionality for `AddLpOneAlgebra ℤ` by angle-parameterized Fourier evaluation. -/
theorem ext_angleCharAlgHom {a b : AddLpOneAlgebra ℤ}
    (h : ∀ θ : ℝ, angleCharAlgHom θ a = angleCharAlgHom θ b) : a = b := by
  have _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  have hsyn : AddCircle.fourierSynthesis (2 * Real.pi) a =
      AddCircle.fourierSynthesis (2 * Real.pi) b := by
    ext x
    induction x using QuotientAddGroup.induction_on with
    | _ θ => rw [← angleCharAlgHom_eq_fourierSynthesis, ← angleCharAlgHom_eq_fourierSynthesis, h θ]
  ext n
  rw [← AddCircle.fourierCoeff_fourierSynthesis (T := 2 * Real.pi) a n,
    ← AddCircle.fourierCoeff_fourierSynthesis (T := 2 * Real.pi) b n, hsyn]

/-- The Gelfand spectrum of `a : AddLpOneAlgebra ℤ` over `ℂ` equals the range of
`θ ↦ angleCharAlgHom θ a` on `ℝ`. -/
theorem spectrum_eq_range_angleChar (a : AddLpOneAlgebra ℤ) :
    spectrum ℂ a = Set.range (fun θ : ℝ ↦ angleCharAlgHom θ a) := by
  have _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [AddCircle.spectrum_eq_range_fourierSynthesis (2 * Real.pi) a]
  ext z
  simp only [Set.mem_range]
  refine ⟨?_, fun ⟨θ, hθ⟩ ↦ ⟨(θ : AddCircle (2 * Real.pi)),
    (angleCharAlgHom_eq_fourierSynthesis θ a).symm.trans hθ⟩⟩
  rintro ⟨x, rfl⟩
  induction x using QuotientAddGroup.induction_on with
  | _ θ => exact ⟨θ, angleCharAlgHom_eq_fourierSynthesis θ a⟩

/-- **Wiener's $1/f$ theorem (angle form)**: `a : AddLpOneAlgebra ℤ` is a unit if and only if
`angleCharAlgHom θ a` vanishes nowhere on `ℝ`. -/
theorem isUnit_iff_angleChar_ne_zero (a : AddLpOneAlgebra ℤ) :
    IsUnit a ↔ ∀ θ : ℝ, angleCharAlgHom θ a ≠ 0 := by
  have _ : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  rw [AddCircle.isUnit_iff_forall_fourierSynthesis_ne_zero (2 * Real.pi)]
  refine ⟨fun h θ ↦ by rw [angleCharAlgHom_eq_fourierSynthesis]; exact h _, fun h x ↦ ?_⟩
  induction x using QuotientAddGroup.induction_on with
  | _ θ => rw [← angleCharAlgHom_eq_fourierSynthesis]; exact h θ

end AngleCharactersZ
end AddLpOneAlgebra
end DiscreteConvolution


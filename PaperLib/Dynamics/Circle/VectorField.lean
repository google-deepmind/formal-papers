module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Continuously Differentiable Circle Vector Fields and Periodic Endpoint Gluing

This module defines the real Banach space $C^1(\mathbb{S}^1)$ (`CircleC1VectorField`) of
$1$-periodic continuously differentiable maps $f : \mathbb{R} \to \mathbb{R}$ equipped with the
$C^1$-norm $\|f\|_1 = \sup_{x \in [0, 1]} |f(x)| + \sup_{x \in [0, 1]} |f'(x)|$, its quotient
evaluation and derivative maps on `UnitAddCircle`, concrete trigonometric and constant witnesses,
hyperbolic zero sets and predicates, and the $C^k$ ($k \in \mathbb{N}$) endpoint-derivative gluing
characterizations on $[0, 1]$.

## Main declarations

- `CircleC1VectorField`, `CircleC1VectorField.toCircle`, `CircleC1VectorField.derivToCircle`,
  `CircleC1VectorField.const`, `CircleC1VectorField.sinTwoPi`,
  `CircleC1VectorField.oneSubCosTwoPi`: the real Banach space $C^1(\mathbb{S}^1)$ of $1$-periodic
  $C^1$ vector fields (`CircleC1VectorField.continuous_coe`,
  `CircleC1VectorField.differentiable_coe`, `CircleC1VectorField.hasDerivAt_coe`,
  `CircleC1VectorField.map_add_one`, `CircleC1VectorField.map_add_int`,
  `CircleC1VectorField.map_fract`, `CircleC1VectorField.deriv_add_int`,
  `CircleC1VectorField.deriv_fract`, `CircleC1VectorField.zero_eq_const`,
  `CircleC1VectorField.deriv_add_apply`, `CircleC1VectorField.deriv_neg_apply`,
  `CircleC1VectorField.deriv_sub_apply`, `CircleC1VectorField.deriv_smul_apply`,
  `CircleC1VectorField.norm_def`, `CircleC1VectorField.norm_le_of_bounds`,
  `CircleC1VectorField.deriv_sinTwoPi`, `CircleC1VectorField.deriv_oneSubCosTwoPi`), quotient
  evaluation and derivative maps on `UnitAddCircle` (`CircleC1VectorField.toCircle_def`,
  `CircleC1VectorField.derivToCircle_def`), and concrete witnesses
  (`CircleC1VectorField.const_def`, `CircleC1VectorField.sinTwoPi_def`,
  `CircleC1VectorField.oneSubCosTwoPi_def`).
- `CircleC1VectorField.circleZeroSet`, `CircleC1VectorField.IsHyperbolicZero`,
  `CircleC1VectorField.HasOnlyHyperbolicZeros`: circle zero sets and hyperbolic zero predicates
  (`CircleC1VectorField.circleZeroSet_def`, `CircleC1VectorField.isHyperbolicZero_def`,
  `CircleC1VectorField.isHyperbolicZero_coe_iff`, `CircleC1VectorField.hasOnlyHyperbolicZeros_def`).
- `periodicFractExt`, `Function.Periodic.contDiff_iff_contDiffOn_Icc`,
  `Function.Periodic.contDiff_one_iff_contDiffOn_Icc`,
  `contDiffOn_Icc_and_iteratedDerivWithin_eq_iff_exists_periodic`,
  `CircleC1VectorField.ofContDiffOnIcc`: $1$-periodic fractional-part extensions
  (`periodicFractExt_def`, `periodic_periodicFractExt`, `periodicFractExt_eq_of_mem_Ico`,
  `eqOn_periodicFractExt_Icc`, `contDiff_periodicFractExt_of_contDiffOn_Icc`,
  `iteratedDerivWithin_Icc_eq_iteratedDeriv`) and $C^k$ / $C^1$ endpoint-derivative gluing on
  $[0, 1]$ (`CircleC1VectorField.ofContDiffOnIcc_def`).

## References

* Stephen C. Preston, *Solar models and McKean's breakdown theorem for the $\mu$CH and $\mu$DP
  equations*, arXiv:2107.11917 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section CircleVectorFieldSpace

open Filter Function Set
open scoped ContDiff Topology

/-- A $C^1$ autonomous vector field on the unit circle $\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$,
represented as a $1$-periodic continuously differentiable map $f : \mathbb{R} \to \mathbb{R}$. -/
@[ext]
structure CircleC1VectorField where
  /-- Underlying $1$-periodic continuously differentiable function $\mathbb{R} \to \mathbb{R}$. -/
  toFun : ℝ → ℝ
  /-- Periodicity with period $1$: $f(x + 1) = f(x)$ for all $x \in \mathbb{R}$. -/
  periodic : Periodic toFun 1
  /-- Continuous differentiability of class $C^1$ on $\mathbb{R}$. -/
  contDiff : ContDiff ℝ 1 toFun

namespace CircleC1VectorField

/-- Coercion of a `CircleC1VectorField` to its underlying function $\mathbb{R} \to \mathbb{R}$
(inducing `CoeFun`). -/
instance instFunLike : FunLike CircleC1VectorField ℝ ℝ where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- The `toFun` field of a `CircleC1VectorField` coincides with its function coercion. -/
@[simp, grind =] lemma toFun_eq_coe (f : CircleC1VectorField) : f.toFun = ⇑f := rfl

/-- Function coercion of `CircleC1VectorField.mk f hper hcd` recovers `f`. -/
@[simp, grind =] lemma coe_mk (f : ℝ → ℝ) (hper : Periodic f 1) (hcd : ContDiff ℝ 1 f) :
    ⇑(mk f hper hcd) = f := rfl

/-- Every $f \in C^1(\mathbb{S}^1)$ is continuous on $\mathbb{R}$. -/
lemma continuous_coe (f : CircleC1VectorField) : Continuous f := f.contDiff.continuous

/-- Every $f \in C^1(\mathbb{S}^1)$ is differentiable everywhere on $\mathbb{R}$. -/
lemma differentiable_coe (f : CircleC1VectorField) : Differentiable ℝ f :=
  f.contDiff.differentiable one_ne_zero

/-- Pointwise derivative witness `HasDerivAt f (deriv f x) x` for $f \in C^1(\mathbb{S}^1)$. -/
lemma hasDerivAt_coe (f : CircleC1VectorField) (x : ℝ) : HasDerivAt f (deriv f x) x :=
  (f.differentiable_coe x).hasDerivAt

/-- For every $f \in C^1(\mathbb{S}^1)$, the derivative $f' : \mathbb{R} \to \mathbb{R}$ is
continuous. -/
lemma continuous_deriv (f : CircleC1VectorField) : Continuous (deriv f) :=
  f.contDiff.continuous_deriv_one

/-- Period-$1$ invariance $f(x + 1) = f(x)$ for $f \in C^1(\mathbb{S}^1)$. -/
lemma map_add_one (f : CircleC1VectorField) (x : ℝ) : f (x + 1) = f x := f.periodic x

/-- Integer-translation invariance $f(x + k) = f(x)$ for $f \in C^1(\mathbb{S}^1)$ and
$k \in \mathbb{Z}$. -/
lemma map_add_int (f : CircleC1VectorField) (x : ℝ) (k : ℤ) : f (x + k) = f x := by
  simpa using f.periodic.int_mul k x

/-- Fractional-part evaluation $f(\{x\}) = f(x)$ for $f \in C^1(\mathbb{S}^1)$. -/
lemma map_fract (f : CircleC1VectorField) (x : ℝ) : f (Int.fract x) = f x := by
  have h := (f.map_add_int (Int.fract x) ⌊x⌋).symm; rwa [Int.fract_add_floor] at h

/-- For every $f \in C^1(\mathbb{S}^1)$, the derivative $f' : \mathbb{R} \to \mathbb{R}$ is
$1$-periodic. -/
lemma periodic_deriv (f : CircleC1VectorField) : Periodic (deriv f) 1 := fun x ↦ by
  have hfun : (fun u : ℝ ↦ f (u + 1)) = ⇑f := funext f.periodic
  calc
    deriv f (x + 1) = deriv (fun u : ℝ ↦ f (u + 1)) x := (deriv_comp_add_const (⇑f) 1 x).symm
    _ = deriv f x := by rw [hfun]

/-- Integer-translation invariance $f'(x + k) = f'(x)$ of the derivative for
$f \in C^1(\mathbb{S}^1)$ and $k \in \mathbb{Z}$. -/
lemma deriv_add_int (f : CircleC1VectorField) (x : ℝ) (k : ℤ) :
    deriv f (x + k) = deriv f x := by
  simpa using f.periodic_deriv.int_mul k x

/-- Fractional-part evaluation $f'(\{x\}) = f'(x)$ of the derivative for
$f \in C^1(\mathbb{S}^1)$. -/
lemma deriv_fract (f : CircleC1VectorField) (x : ℝ) : deriv f (Int.fract x) = deriv f x := by
  have h := (f.deriv_add_int (Int.fract x) ⌊x⌋).symm; rwa [Int.fract_add_floor] at h

/-- Quotient evaluation $\bar{f} : \mathbb{S}^1 \to \mathbb{R}$ descending $f$ to
`UnitAddCircle`. -/
noncomputable def toCircle (f : CircleC1VectorField) : UnitAddCircle → ℝ := f.periodic.lift

/-- Definitional equality for `CircleC1VectorField.toCircle`. -/
lemma toCircle_def (f : CircleC1VectorField) : f.toCircle = f.periodic.lift := rfl

/-- Evaluation of `f.toCircle` on a projected point `(x : UnitAddCircle)` equals `f x`. -/
@[simp, grind =] lemma toCircle_coe (f : CircleC1VectorField) (x : ℝ) :
    f.toCircle (x : UnitAddCircle) = f x := f.periodic.lift_coe x

/-- Continuity of the quotient evaluation map $\bar{f} : \mathbb{S}^1 \to \mathbb{R}$ on
`UnitAddCircle`. -/
lemma continuous_toCircle (f : CircleC1VectorField) : Continuous f.toCircle :=
  continuous_coinduced_dom.mpr f.continuous_coe

/-- Quotient derivative $\overline{f'} : \mathbb{S}^1 \to \mathbb{R}$ descending `deriv f` to
`UnitAddCircle`. -/
noncomputable def derivToCircle (f : CircleC1VectorField) : UnitAddCircle → ℝ :=
  f.periodic_deriv.lift

/-- Definitional equality for `CircleC1VectorField.derivToCircle`. -/
lemma derivToCircle_def (f : CircleC1VectorField) :
    f.derivToCircle = f.periodic_deriv.lift := rfl

/-- Evaluation of `f.derivToCircle` on `(x : UnitAddCircle)` equals `deriv f x`. -/
@[simp, grind =] lemma derivToCircle_coe (f : CircleC1VectorField) (x : ℝ) :
    f.derivToCircle (x : UnitAddCircle) = deriv f x := f.periodic_deriv.lift_coe x

/-- Continuity of the quotient derivative map $\overline{f'} : \mathbb{S}^1 \to \mathbb{R}$ on
`UnitAddCircle`. -/
lemma continuous_derivToCircle (f : CircleC1VectorField) : Continuous f.derivToCircle :=
  continuous_coinduced_dom.mpr f.continuous_deriv

/-- The constant vector field $x \mapsto c$ in $C^1(\mathbb{S}^1)$ for $c \in \mathbb{R}$. -/
def const (c : ℝ) : CircleC1VectorField where
  toFun _ := c
  periodic _ := rfl
  contDiff := contDiff_const

/-- Definitional equality for `CircleC1VectorField.const`. -/
lemma const_def (c : ℝ) : const c = ⟨fun _ ↦ c, fun _ ↦ rfl, contDiff_const⟩ := rfl

/-- Pointwise evaluation of the constant circle vector field `const c`. -/
@[simp, grind =] lemma const_apply (c x : ℝ) : const c x = c := rfl

/-- The derivative of a constant circle vector field `const c` vanishes identically. -/
@[simp, grind =] lemma deriv_const_apply (c x : ℝ) : deriv (const c) x = 0 := deriv_const x c

/-- The sinusoidal vector field $x \mapsto \sin(2\pi x)$ in $C^1(\mathbb{S}^1)$. -/
noncomputable def sinTwoPi : CircleC1VectorField where
  toFun x := Real.sin (2 * Real.pi * x)
  periodic x := by
    dsimp only
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.sin_add_two_pi]
  contDiff := Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)

/-- Definitional equality for the underlying function of `sinTwoPi`. -/
lemma sinTwoPi_def : ⇑sinTwoPi = fun x : ℝ ↦ Real.sin (2 * Real.pi * x) := rfl

/-- Pointwise evaluation of `sinTwoPi` at $x \in \mathbb{R}$. -/
@[simp, grind =] lemma sinTwoPi_apply (x : ℝ) : sinTwoPi x = Real.sin (2 * Real.pi * x) := rfl

/-- Derivative formula $\frac{d}{dx}\sin(2\pi x) = 2\pi \cos(2\pi x)$ for `sinTwoPi`. -/
lemma deriv_sinTwoPi (x : ℝ) :
    deriv sinTwoPi x = 2 * Real.pi * Real.cos (2 * Real.pi * x) := by
  have h : HasDerivAt (fun u : ℝ ↦ Real.sin (2 * Real.pi * u))
      ((2 * Real.pi * 1) • Real.cos (2 * Real.pi * x)) x :=
    (Real.hasDerivAt_sin (2 * Real.pi * x)).scomp x ((hasDerivAt_id x).const_mul (2 * Real.pi))
  rw [sinTwoPi_def, h.deriv, smul_eq_mul, mul_one]

/-- The nonconstant degenerate vector field $x \mapsto 1 - \cos(2\pi x)$ in $C^1(\mathbb{S}^1)$,
which vanishes with zero derivative at every integer. -/
noncomputable def oneSubCosTwoPi : CircleC1VectorField where
  toFun x := 1 - Real.cos (2 * Real.pi * x)
  periodic x := by
    dsimp only
    rw [show 2 * Real.pi * (x + 1) = 2 * Real.pi * x + 2 * Real.pi by ring, Real.cos_add_two_pi]
  contDiff := contDiff_const.sub (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))

/-- Definitional equality for the underlying function of `oneSubCosTwoPi`. -/
lemma oneSubCosTwoPi_def : ⇑oneSubCosTwoPi = fun x : ℝ ↦ 1 - Real.cos (2 * Real.pi * x) := rfl

/-- Pointwise evaluation of `oneSubCosTwoPi` at $x \in \mathbb{R}$. -/
@[simp, grind =] lemma oneSubCosTwoPi_apply (x : ℝ) :
    oneSubCosTwoPi x = 1 - Real.cos (2 * Real.pi * x) := rfl

/-- Derivative formula $\frac{d}{dx}(1 - \cos(2\pi x)) = 2\pi \sin(2\pi x)$ for
`oneSubCosTwoPi`. -/
lemma deriv_oneSubCosTwoPi (x : ℝ) :
    deriv oneSubCosTwoPi x = 2 * Real.pi * Real.sin (2 * Real.pi * x) := by
  have hcos : HasDerivAt (fun u : ℝ ↦ Real.cos (2 * Real.pi * u))
      ((2 * Real.pi * 1) • (-Real.sin (2 * Real.pi * x))) x :=
    (Real.hasDerivAt_cos (2 * Real.pi * x)).scomp x ((hasDerivAt_id x).const_mul (2 * Real.pi))
  have h : HasDerivAt (fun u : ℝ ↦ 1 - Real.cos (2 * Real.pi * u))
      (0 - (2 * Real.pi * 1) • (-Real.sin (2 * Real.pi * x))) x :=
    (hasDerivAt_const x (1 : ℝ)).sub hcos
  rw [oneSubCosTwoPi_def, h.deriv, smul_eq_mul]
  ring

/-- Zero vector field in $C^1(\mathbb{S}^1)$. -/
instance instZero : Zero CircleC1VectorField where zero := const 0

/-- Pointwise addition of circle vector fields in $C^1(\mathbb{S}^1)$. -/
instance instAdd : Add CircleC1VectorField where
  add f g := ⟨fun x ↦ f x + g x, f.periodic.add g.periodic, f.contDiff.add g.contDiff⟩

/-- Pointwise negation of a circle vector field in $C^1(\mathbb{S}^1)$. -/
instance instNeg : Neg CircleC1VectorField where
  neg f := ⟨fun x ↦ -f x, fun x ↦ congr_arg Neg.neg (f.map_add_one x), f.contDiff.neg⟩

/-- Pointwise subtraction of circle vector fields in $C^1(\mathbb{S}^1)$. -/
instance instSub : Sub CircleC1VectorField where
  sub f g := ⟨fun x ↦ f x - g x, f.periodic.sub g.periodic, f.contDiff.sub g.contDiff⟩

/-- Additive commutative group structure on $C^1(\mathbb{S}^1)$ under pointwise operations. -/
instance instAddCommGroup : AddCommGroup CircleC1VectorField where
  nsmul := nsmulRec
  zsmul := zsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  add_assoc f g h := CircleC1VectorField.ext <| funext fun x ↦ add_assoc (f x) (g x) (h x)
  zero_add f := CircleC1VectorField.ext <| funext fun x ↦ zero_add (f x)
  add_zero f := CircleC1VectorField.ext <| funext fun x ↦ add_zero (f x)
  sub_eq_add_neg f g := CircleC1VectorField.ext <| funext fun x ↦ sub_eq_add_neg (f x) (g x)
  neg_add_cancel f := CircleC1VectorField.ext <| funext fun x ↦ neg_add_cancel (f x)
  add_comm f g := CircleC1VectorField.ext <| funext fun x ↦ add_comm (f x) (g x)

/-- Real vector space structure on $C^1(\mathbb{S}^1)$ under pointwise scalar multiplication. -/
instance instModule : Module ℝ CircleC1VectorField where
  smul c f := ⟨fun x ↦ c * f x, fun x ↦ by simp only [f.map_add_one x],
    contDiff_const.mul f.contDiff⟩
  one_smul f := CircleC1VectorField.ext <| funext fun x ↦ one_mul (f x)
  mul_smul c d f := CircleC1VectorField.ext <| funext fun x ↦ mul_assoc c d (f x)
  smul_zero c := CircleC1VectorField.ext <| funext fun _ ↦ mul_zero c
  smul_add c f g := CircleC1VectorField.ext <| funext fun x ↦ mul_add c (f x) (g x)
  add_smul c d f := CircleC1VectorField.ext <| funext fun x ↦ add_mul c d (f x)
  zero_smul f := CircleC1VectorField.ext <| funext fun x ↦ zero_mul (f x)

/-- Pointwise evaluation of the zero circle vector field. -/
@[simp, grind =] lemma zero_apply (x : ℝ) : (0 : CircleC1VectorField) x = 0 := rfl

/-- Pointwise evaluation of the sum of two circle vector fields. -/
@[simp, grind =] lemma add_apply (f g : CircleC1VectorField) (x : ℝ) : (f + g) x = f x + g x := rfl

/-- Pointwise evaluation of the negation of a circle vector field. -/
@[simp, grind =] lemma neg_apply (f : CircleC1VectorField) (x : ℝ) : (-f) x = -f x := rfl

/-- Pointwise evaluation of the difference of two circle vector fields. -/
@[simp, grind =] lemma sub_apply (f g : CircleC1VectorField) (x : ℝ) : (f - g) x = f x - g x := rfl

/-- Pointwise evaluation of a scalar multiple of a circle vector field. -/
@[simp, grind =] lemma smul_apply (c : ℝ) (f : CircleC1VectorField) (x : ℝ) :
    (c • f) x = c * f x := rfl

/-- The zero vector field in $C^1(\mathbb{S}^1)$ coincides with `const 0`. -/
lemma zero_eq_const : (0 : CircleC1VectorField) = const 0 := rfl

private lemma coe_add_fun (f g : CircleC1VectorField) : ⇑(f + g) = fun x ↦ f x + g x := rfl

private lemma coe_neg_fun (f : CircleC1VectorField) : ⇑(-f) = fun x ↦ -f x := rfl

private lemma coe_sub_fun (f g : CircleC1VectorField) : ⇑(f - g) = fun x ↦ f x - g x := rfl

private lemma coe_smul_fun (c : ℝ) (f : CircleC1VectorField) : ⇑(c • f) = fun x ↦ c * f x := rfl

/-- Pointwise additivity of `deriv` on `CircleC1VectorField`. -/
lemma deriv_add_apply (f g : CircleC1VectorField) (x : ℝ) :
    deriv (f + g) x = deriv f x + deriv g x :=
  coe_add_fun f g ▸ ((f.hasDerivAt_coe x).add (g.hasDerivAt_coe x)).deriv

/-- Pointwise negation formula for `deriv` on `CircleC1VectorField`. -/
lemma deriv_neg_apply (f : CircleC1VectorField) (x : ℝ) : deriv (-f) x = -deriv f x :=
  coe_neg_fun f ▸ (f.hasDerivAt_coe x).neg.deriv

/-- Pointwise subtraction formula for `deriv` on `CircleC1VectorField`. -/
lemma deriv_sub_apply (f g : CircleC1VectorField) (x : ℝ) :
    deriv (f - g) x = deriv f x - deriv g x :=
  coe_sub_fun f g ▸ ((f.hasDerivAt_coe x).sub (g.hasDerivAt_coe x)).deriv

/-- Pointwise scalar-multiplication formula for `deriv` on `CircleC1VectorField`. -/
lemma deriv_smul_apply (c : ℝ) (f : CircleC1VectorField) (x : ℝ) :
    deriv (c • f) x = c * deriv f x :=
  coe_smul_fun c f ▸ ((f.hasDerivAt_coe x).const_mul c).deriv

/-- Nontriviality of $C^1(\mathbb{S}^1)$, witnessed by $0$ and $\sin(2\pi x)$. -/
instance instNontrivial : Nontrivial CircleC1VectorField where
  exists_pair_ne := ⟨0, sinTwoPi, fun h ↦ by
    have hval := DFunLike.congr_fun h (1 / 4)
    rw [zero_apply, sinTwoPi_apply,
      show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two] at hval
    exact zero_ne_one hval⟩

/-- The sinusoidal vector field $\sin(2\pi x)$ is distinct from every constant vector field. -/
theorem sinTwoPi_ne_const (c : ℝ) : sinTwoPi ≠ const c := fun h ↦ by
  have h0 := DFunLike.congr_fun h 0
  have h1 := DFunLike.congr_fun h (1 / 4)
  rw [sinTwoPi_apply, const_apply, mul_zero, Real.sin_zero] at h0
  rw [sinTwoPi_apply, const_apply,
    show 2 * Real.pi * (1 / 4 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h1
  linarith

/-- The degenerate vector field $1 - \cos(2\pi x)$ is nonzero in $C^1(\mathbb{S}^1)$. -/
theorem oneSubCosTwoPi_ne_zero : oneSubCosTwoPi ≠ 0 := fun h ↦ by
  have h1 := DFunLike.congr_fun h (1 / 2)
  rw [oneSubCosTwoPi_apply, zero_apply,
    show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi] at h1
  linarith

private lemma nonempty_abs_image_Icc (g : ℝ → ℝ) :
    ((fun x : ℝ ↦ |g x|) '' Icc 0 1).Nonempty := ⟨|g 0|, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩

private lemma bddAbove_abs_image_Icc {g : ℝ → ℝ} (hg : Continuous g) :
    BddAbove ((fun x : ℝ ↦ |g x|) '' Icc 0 1) := (isCompact_Icc.image hg.abs).bddAbove

/-- Nonemptiness of the set $\{|\bar{f}(p)| : p \in \mathbb{S}^1\}$ for
$f \in C^1(\mathbb{S}^1)$. -/
theorem nonempty_abs_toCircle_image_univ (f : CircleC1VectorField) :
    ((fun p : UnitAddCircle ↦ |f.toCircle p|) '' univ).Nonempty :=
  ⟨|f.toCircle 0|, 0, trivial, rfl⟩

/-- Boundedness above of $\{|\bar{f}(p)| : p \in \mathbb{S}^1\}$ on compact `UnitAddCircle`. -/
theorem bddAbove_abs_toCircle_image_univ (f : CircleC1VectorField) :
    BddAbove ((fun p : UnitAddCircle ↦ |f.toCircle p|) '' univ) :=
  (isCompact_univ.image f.continuous_toCircle.abs).bddAbove

/-- Nonemptiness of $\{|\overline{f'}(p)| : p \in \mathbb{S}^1\}$ for $f \in C^1(\mathbb{S}^1)$. -/
theorem nonempty_abs_derivToCircle_image_univ (f : CircleC1VectorField) :
    ((fun p : UnitAddCircle ↦ |f.derivToCircle p|) '' univ).Nonempty :=
  ⟨|f.derivToCircle 0|, 0, trivial, rfl⟩

/-- Boundedness above of $\{|\overline{f'}(p)| : p \in \mathbb{S}^1\}$ on compact
`UnitAddCircle`. -/
theorem bddAbove_abs_derivToCircle_image_univ (f : CircleC1VectorField) :
    BddAbove ((fun p : UnitAddCircle ↦ |f.derivToCircle p|) '' univ) :=
  (isCompact_univ.image f.continuous_derivToCircle.abs).bddAbove

private lemma abs_image_Icc_eq_lift_image_univ {g : ℝ → ℝ} (hg : Periodic g 1) :
    (fun x : ℝ ↦ |g x|) '' Icc 0 1 = (fun p : UnitAddCircle ↦ |hg.lift p|) '' univ := by
  ext y
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨(x : UnitAddCircle), trivial, congr_arg abs (hg.lift_coe x)⟩
  · rintro ⟨p, -, rfl⟩
    let u := (AddCircle.equivIco (1 : ℝ) 0 p : ℝ)
    have hu : u ∈ Ico (0 : ℝ) 1 := by simpa [u] using (AddCircle.equivIco (1 : ℝ) 0 p).property
    have hcoe : (u : UnitAddCircle) = p := AddCircle.coe_equivIco
    refine ⟨u, ⟨hu.1, hu.2.le⟩, ?_⟩
    dsimp only
    rw [← hcoe, hg.lift_coe]

/-- The $C^1$-norm $\|f\|_1 = \sup_{x \in [0, 1]} |f(x)| + \sup_{x \in [0, 1]} |f'(x)|$ on
`CircleC1VectorField`. -/
noncomputable instance instNorm : Norm CircleC1VectorField where
  norm f := sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) +
    sSup ((fun x : ℝ ↦ |deriv f x|) '' Icc 0 1)

/-- Explicit $[0, 1]$ supremum formula for the $C^1$-norm on `CircleC1VectorField`. -/
@[grind =]
lemma norm_def (f : CircleC1VectorField) :
    ‖f‖ = sSup ((fun x : ℝ ↦ |f x|) '' Icc 0 1) +
      sSup ((fun x : ℝ ↦ |deriv f x|) '' Icc 0 1) := rfl

/-- Equality of the $[0, 1]$ supremum definition of $\|f\|_1$ with the circle supremum
$\sup_{p \in \mathbb{S}^1} |\bar{f}(p)| + \sup_{p \in \mathbb{S}^1} |\overline{f'}(p)|$ on
`UnitAddCircle`. -/
theorem norm_eq_circle_sSup (f : CircleC1VectorField) :
    ‖f‖ = sSup ((fun p : UnitAddCircle ↦ |f.toCircle p|) '' univ) +
      sSup ((fun p : UnitAddCircle ↦ |f.derivToCircle p|) '' univ) := by
  have hp : Periodic (⇑f) 1 := f.periodic
  rw [norm_def, toCircle_def, derivToCircle_def,
    abs_image_Icc_eq_lift_image_univ hp, abs_image_Icc_eq_lift_image_univ f.periodic_deriv]

private lemma sSup_abs_Icc_nonneg {g : ℝ → ℝ} (hg : Continuous g) :
    0 ≤ sSup ((fun x : ℝ ↦ |g x|) '' Icc 0 1) :=
  (abs_nonneg (g 0)).trans <|
    le_csSup (bddAbove_abs_image_Icc hg) ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩

private lemma abs_apply_le_sSup (f : CircleC1VectorField) (x : ℝ) :
    |f x| ≤ sSup ((fun u : ℝ ↦ |f u|) '' Icc 0 1) := by
  rw [← f.map_fract x]
  exact le_csSup (bddAbove_abs_image_Icc f.continuous_coe)
    ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩

private lemma abs_deriv_le_sSup (f : CircleC1VectorField) (x : ℝ) :
    |deriv f x| ≤ sSup ((fun u : ℝ ↦ |deriv f u|) '' Icc 0 1) := by
  rw [← f.deriv_fract x]
  exact le_csSup (bddAbove_abs_image_Icc f.continuous_deriv)
    ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, rfl⟩

/-- Pointwise $C^0$ bound: $|f(x)| \le \|f\|_1$ for all $f \in C^1(\mathbb{S}^1)$ and
$x \in \mathbb{R}$. -/
theorem abs_apply_le_norm (f : CircleC1VectorField) (x : ℝ) : |f x| ≤ ‖f‖ := by
  rw [norm_def]
  linarith [f.abs_apply_le_sSup x, sSup_abs_Icc_nonneg f.continuous_deriv]

/-- Pointwise derivative bound: $|f'(x)| \le \|f\|_1$ for all $f \in C^1(\mathbb{S}^1)$ and
$x \in \mathbb{R}$. -/
theorem abs_deriv_le_norm (f : CircleC1VectorField) (x : ℝ) : |deriv f x| ≤ ‖f‖ := by
  rw [norm_def]
  linarith [f.abs_deriv_le_sSup x, sSup_abs_Icc_nonneg f.continuous_coe]

/-- Pointwise circle bound: $|\bar{f}(p)| \le \|f\|_1$ for all $f \in C^1(\mathbb{S}^1)$ and
$p \in \mathbb{S}^1$. -/
theorem abs_toCircle_le_norm (f : CircleC1VectorField) (p : UnitAddCircle) :
    |f.toCircle p| ≤ ‖f‖ := by
  induction p using QuotientAddGroup.induction_on with
  | H x => simpa only [toCircle_coe] using f.abs_apply_le_norm x

/-- Pointwise circle derivative bound: $|\overline{f'}(p)| \le \|f\|_1$ for all
$f \in C^1(\mathbb{S}^1)$ and $p \in \mathbb{S}^1$. -/
theorem abs_derivToCircle_le_norm (f : CircleC1VectorField) (p : UnitAddCircle) :
    |f.derivToCircle p| ≤ ‖f‖ := by
  induction p using QuotientAddGroup.induction_on with
  | H x => simpa only [derivToCircle_coe] using f.abs_deriv_le_norm x

/-- Upper bound criterion for the $C^1$-norm from uniform bounds on $|f|$ and $|f'|$ over
$[0, 1]$. -/
lemma norm_le_of_bounds {f : CircleC1VectorField} {A B : ℝ}
    (hA : ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ A)
    (hB : ∀ x ∈ Icc (0 : ℝ) 1, |deriv f x| ≤ B) :
    ‖f‖ ≤ A + B := by
  rw [norm_def]
  refine add_le_add ?_ ?_
  · refine csSup_le (nonempty_abs_image_Icc f) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hA x hx
  · refine csSup_le (nonempty_abs_image_Icc (deriv f)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact hB x hx

/-- For every $c \in \mathbb{R}$, the $C^1$-norm of the constant vector field `const c` equals
$|c|$. -/
@[simp, grind =]
theorem norm_const (c : ℝ) : ‖const c‖ = |c| := by
  apply le_antisymm
  · simpa only [add_zero] using norm_le_of_bounds (f := const c) (A := |c|) (B := 0)
      (fun _ _ ↦ le_rfl) (fun x _ ↦ by simp only [deriv_const_apply, abs_zero, le_rfl])
  · simpa only [const_apply] using (const c).abs_apply_le_norm 0

private lemma norm_zero_eq : ‖(0 : CircleC1VectorField)‖ = 0 := by
  rw [zero_eq_const, norm_const, abs_zero]

private lemma norm_neg_eq (f : CircleC1VectorField) : ‖-f‖ = ‖f‖ := by
  have hle : ∀ g : CircleC1VectorField, ‖-g‖ ≤ ‖g‖ := fun g ↦ by
    rw [norm_def]
    refine norm_le_of_bounds (fun x _ ↦ ?_) (fun x _ ↦ ?_)
    · rw [neg_apply, abs_neg]
      exact g.abs_apply_le_sSup x
    · rw [deriv_neg_apply, abs_neg]
      exact g.abs_deriv_le_sSup x
  exact le_antisymm (hle f) (by simpa only [neg_neg] using hle (-f))

private lemma norm_add_le_add (f g : CircleC1VectorField) : ‖f + g‖ ≤ ‖f‖ + ‖g‖ := by
  have h1 : ∀ x ∈ Icc (0 : ℝ) 1,
      |(f + g) x| ≤ sSup ((fun u : ℝ ↦ |f u|) '' Icc 0 1) +
        sSup ((fun u : ℝ ↦ |g u|) '' Icc 0 1) := fun x _ ↦ by
    rw [add_apply]
    exact (abs_add_le (f x) (g x)).trans
      (add_le_add (f.abs_apply_le_sSup x) (g.abs_apply_le_sSup x))
  have h2 : ∀ x ∈ Icc (0 : ℝ) 1,
      |deriv (f + g) x| ≤ sSup ((fun u : ℝ ↦ |deriv f u|) '' Icc 0 1) +
        sSup ((fun u : ℝ ↦ |deriv g u|) '' Icc 0 1) := fun x _ ↦ by
    rw [deriv_add_apply]
    exact (abs_add_le _ _).trans (add_le_add (f.abs_deriv_le_sSup x) (g.abs_deriv_le_sSup x))
  calc
    ‖f + g‖ ≤ (sSup ((fun u : ℝ ↦ |f u|) '' Icc 0 1) +
        sSup ((fun u : ℝ ↦ |g u|) '' Icc 0 1)) +
        (sSup ((fun u : ℝ ↦ |deriv f u|) '' Icc 0 1) +
        sSup ((fun u : ℝ ↦ |deriv g u|) '' Icc 0 1)) := norm_le_of_bounds h1 h2
    _ = ‖f‖ + ‖g‖ := by rw [norm_def, norm_def]; ring

/-- Normed additive commutative group structure on $C^1(\mathbb{S}^1)$ with the $C^1$-norm. -/
noncomputable instance instNormedAddCommGroup : NormedAddCommGroup CircleC1VectorField where
  dist f g := ‖-f + g‖
  dist_self f := by rw [neg_add_cancel, norm_zero_eq]
  dist_comm f g := by rw [show -f + g = -(-g + f) by abel, norm_neg_eq]
  dist_triangle f g h := by
    rw [show -f + h = (-f + g) + (-g + h) by abel]
    exact norm_add_le_add (-f + g) (-g + h)
  eq_of_dist_eq_zero {f g} h := by
    apply DFunLike.ext
    intro x
    have h0 : (-f + g) x = 0 := abs_nonpos_iff.mp (h ▸ (-f + g).abs_apply_le_norm x)
    rw [add_apply, neg_apply] at h0
    linarith
  dist_eq _ _ := rfl

/-- Real normed vector space structure on $C^1(\mathbb{S}^1)$. -/
noncomputable instance instNormedSpace : NormedSpace ℝ CircleC1VectorField where
  norm_smul_le c f := by
    rw [Real.norm_eq_abs]
    refine (norm_le_of_bounds
      (A := |c| * sSup ((fun u : ℝ ↦ |f u|) '' Icc 0 1))
      (B := |c| * sSup ((fun u : ℝ ↦ |deriv f u|) '' Icc 0 1)) ?_ ?_).trans_eq ?_
    · intro x _
      rw [smul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left (f.abs_apply_le_sSup x) (abs_nonneg c)
    · intro x _
      rw [deriv_smul_apply, abs_mul]
      exact mul_le_mul_of_nonneg_left (f.abs_deriv_le_sSup x) (abs_nonneg c)
    · rw [norm_def, mul_add]

private lemma cauchySeq_eval_of_le_norm {u : ℕ → CircleC1VectorField} (hu : CauchySeq u)
    (Φ : CircleC1VectorField → ℝ) (hsub : ∀ f g, Φ (f - g) = Φ f - Φ g)
    (hle : ∀ f, |Φ f| ≤ ‖f‖) :
    CauchySeq (fun n ↦ Φ (u n)) :=
  Metric.cauchySeq_iff.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    rw [Real.dist_eq, ← hsub]
    exact (hle (u m - u n)).trans_lt (by simpa only [dist_eq_norm] using hN m hm n hn)

/-- Completeness of $C^1(\mathbb{S}^1)$ under the $C^1$-norm, making `CircleC1VectorField` a real
Banach space. -/
instance instCompleteSpace : CompleteSpace CircleC1VectorField where
  complete {F} hF :=
    (Metric.complete_of_cauchySeq_tendsto fun u hu ↦ by
      have hc_val : ∀ x : ℝ, CauchySeq (fun n ↦ u n x) := fun x ↦
        cauchySeq_eval_of_le_norm hu (fun f ↦ f x) (fun f g ↦ sub_apply f g x)
          (fun f ↦ f.abs_apply_le_norm x)
      have hc_der : ∀ x : ℝ, CauchySeq (fun n ↦ deriv (u n) x) := fun x ↦
        cauchySeq_eval_of_le_norm hu (fun f ↦ deriv f x) (fun f g ↦ deriv_sub_apply f g x)
          (fun f ↦ f.abs_deriv_le_norm x)
      choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hc_val x)
      choose g' hg' using fun x ↦ cauchySeq_tendsto_of_complete (hc_der x)
      have hbound : ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, ∀ x : ℝ,
          |u n x - g x| ≤ ε ∧ |deriv (u n) x - g' x| ≤ ε := fun ε hε ↦ by
        obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
        refine ⟨N, fun n hn x ↦ ⟨?_, ?_⟩⟩
        · refine le_of_tendsto ((tendsto_const_nhds.sub (hg x)).abs) (eventually_atTop.mpr ⟨N,
            fun m hm ↦ ?_⟩)
          rw [← sub_apply]
          exact ((u n - u m).abs_apply_le_norm x).trans
            (by simpa only [dist_eq_norm] using (hN n hn m hm).le)
        · refine le_of_tendsto ((tendsto_const_nhds.sub (hg' x)).abs) (eventually_atTop.mpr ⟨N,
            fun m hm ↦ ?_⟩)
          rw [← deriv_sub_apply]
          exact ((u n - u m).abs_deriv_le_norm x).trans
            (by simpa only [dist_eq_norm] using (hN n hn m hm).le)
      have hunif_der : TendstoUniformly (fun n x ↦ deriv (u n) x) g' atTop := by
        rw [Metric.tendstoUniformly_iff]
        intro ε hε
        obtain ⟨N, hN⟩ := hbound (ε / 2) (half_pos hε)
        refine eventually_atTop.mpr ⟨N, fun n hn x ↦ ?_⟩
        rw [Real.dist_eq, abs_sub_comm]
        exact (hN n hn x).2.trans_lt (half_lt_self hε)
      have hg_per : Periodic g 1 := fun x ↦
        tendsto_nhds_unique (by simpa only [map_add_one] using hg (x + 1)) (hg x)
      have hhasDeriv : ∀ x : ℝ, HasDerivAt g (g' x) x :=
        hasDerivAt_of_tendstoUniformly hunif_der
          (Eventually.of_forall fun n x ↦ (u n).hasDerivAt_coe x) hg
      have hg_diff : Differentiable ℝ g := fun x ↦ (hhasDeriv x).differentiableAt
      have hg_deriv_eq : deriv g = g' := funext fun x ↦ (hhasDeriv x).deriv
      have hg'_cont : Continuous g' :=
        hunif_der.continuous (Eventually.of_forall fun n ↦ (u n).continuous_deriv).frequently
      have hg_cd : ContDiff ℝ 1 g := by
        rw [show (1 : WithTop ℕ∞) = (0 : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
        exact ⟨hg_diff, fun h ↦ absurd h (by simp), hg_deriv_eq ▸ contDiff_zero.mpr hg'_cont⟩
      let limField : CircleC1VectorField := ⟨g, hg_per, hg_cd⟩
      refine ⟨limField, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
      obtain ⟨N, hN⟩ := hbound (ε / 3) (by positivity)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hle : ‖u n - limField‖ ≤ ε / 3 + ε / 3 :=
        norm_le_of_bounds
          (fun x _ ↦ by simpa only [sub_apply, limField, coe_mk] using (hN n hn x).1)
          (fun x _ ↦ by
            rw [deriv_sub_apply, show ⇑limField = g from rfl, hg_deriv_eq]
            exact (hN n hn x).2)
      linarith).complete hF

/-- The zero set $\{p \in \mathbb{S}^1 : \bar{f}(p) = 0\}$ of a circle vector field
$f \in C^1(\mathbb{S}^1)$ on `UnitAddCircle`. -/
def circleZeroSet (f : CircleC1VectorField) : Set UnitAddCircle :=
  {p : UnitAddCircle | f.toCircle p = 0}

/-- Definitional equality for `CircleC1VectorField.circleZeroSet`. -/
lemma circleZeroSet_def (f : CircleC1VectorField) :
    f.circleZeroSet = {p : UnitAddCircle | f.toCircle p = 0} := rfl

/-- Membership criterion for the circle zero set `f.circleZeroSet`. -/
@[simp, grind =] lemma mem_circleZeroSet_iff (f : CircleC1VectorField) (p : UnitAddCircle) :
    p ∈ f.circleZeroSet ↔ f.toCircle p = 0 := Iff.rfl

/-- The equilibrium set `f.circleZeroSet` of any $f \in C^1(\mathbb{S}^1)$ is closed in
`UnitAddCircle`. -/
theorem isClosed_circleZeroSet (f : CircleC1VectorField) : IsClosed f.circleZeroSet :=
  isClosed_eq f.continuous_toCircle continuous_const

/-- A point $p \in \mathbb{S}^1$ is a hyperbolic zero of $f \in C^1(\mathbb{S}^1)$ if
$\bar{f}(p) = 0$ and $\overline{f'}(p) \ne 0$. -/
def IsHyperbolicZero (f : CircleC1VectorField) (p : UnitAddCircle) : Prop :=
  f.toCircle p = 0 ∧ f.derivToCircle p ≠ 0

/-- Definitional equality for `CircleC1VectorField.IsHyperbolicZero`. -/
lemma isHyperbolicZero_def (f : CircleC1VectorField) (p : UnitAddCircle) :
    f.IsHyperbolicZero p = (f.toCircle p = 0 ∧ f.derivToCircle p ≠ 0) := rfl

/-- Characterization of `CircleC1VectorField.IsHyperbolicZero` via `toCircle` and
`derivToCircle`. -/
@[simp, grind =] lemma isHyperbolicZero_iff (f : CircleC1VectorField) (p : UnitAddCircle) :
    f.IsHyperbolicZero p ↔ f.toCircle p = 0 ∧ f.derivToCircle p ≠ 0 := Iff.rfl

/-- Real-coordinate characterization of `IsHyperbolicZero` at `(x : UnitAddCircle)`. -/
@[grind =] lemma isHyperbolicZero_coe_iff (f : CircleC1VectorField) (x : ℝ) :
    f.IsHyperbolicZero (x : UnitAddCircle) ↔ f x = 0 ∧ deriv f x ≠ 0 := by
  rw [isHyperbolicZero_iff, toCircle_coe, derivToCircle_coe]

/-- A circle vector field $f \in C^1(\mathbb{S}^1)$ has only hyperbolic zeros if every real zero
$x \in \mathbb{R}$ of $f$ satisfies $f'(x) \ne 0$. -/
def HasOnlyHyperbolicZeros (f : CircleC1VectorField) : Prop :=
  ∀ x : ℝ, f x = 0 → deriv f x ≠ 0

/-- Definitional equality for `CircleC1VectorField.HasOnlyHyperbolicZeros`. -/
lemma hasOnlyHyperbolicZeros_def (f : CircleC1VectorField) :
    f.HasOnlyHyperbolicZeros = (∀ x : ℝ, f x = 0 → deriv f x ≠ 0) := rfl

/-- Characterization of `CircleC1VectorField.HasOnlyHyperbolicZeros` by nonvanishing derivative at
every real zero. -/
@[simp, grind =] lemma hasOnlyHyperbolicZeros_iff (f : CircleC1VectorField) :
    f.HasOnlyHyperbolicZeros ↔ ∀ x : ℝ, f x = 0 → deriv f x ≠ 0 := Iff.rfl

/-- Equivalence of `HasOnlyHyperbolicZeros` with nonvanishing of `f.derivToCircle` at every circle
zero of `f.toCircle`. -/
theorem hasOnlyHyperbolicZeros_iff_forall_circle (f : CircleC1VectorField) :
    f.HasOnlyHyperbolicZeros ↔
      ∀ p : UnitAddCircle, f.toCircle p = 0 → f.derivToCircle p ≠ 0 := by
  rw [hasOnlyHyperbolicZeros_iff]
  refine ⟨fun hf p hp ↦ ?_, fun hf x hx ↦ ?_⟩
  · induction p using QuotientAddGroup.induction_on with
    | H x => rw [toCircle_coe] at hp; rw [derivToCircle_coe]; exact hf x hp
  · simpa only [derivToCircle_coe] using hf (x : UnitAddCircle) (by simpa only [toCircle_coe])

/-- The origin $0 \in \mathbb{S}^1$ is a hyperbolic zero of $\sin(2\pi x)$. -/
theorem isHyperbolicZero_sinTwoPi_zero :
    sinTwoPi.IsHyperbolicZero (0 : UnitAddCircle) := by
  rw [← AddCircle.coe_zero (1 : ℝ), isHyperbolicZero_coe_iff, sinTwoPi_apply, deriv_sinTwoPi]
  simp [Real.pi_ne_zero]

/-- The origin $0 \in \mathbb{S}^1$ is a non-hyperbolic zero of $1 - \cos(2\pi x)$. -/
theorem not_isHyperbolicZero_oneSubCosTwoPi_zero :
    ¬ oneSubCosTwoPi.IsHyperbolicZero (0 : UnitAddCircle) := by
  rw [← AddCircle.coe_zero (1 : ℝ), isHyperbolicZero_coe_iff, oneSubCosTwoPi_apply,
    deriv_oneSubCosTwoPi]
  simp

/-- Every zero of the sinusoidal vector field $\sin(2\pi x)$ is hyperbolic. -/
theorem hasOnlyHyperbolicZeros_sinTwoPi : sinTwoPi.HasOnlyHyperbolicZeros := fun x hx hderiv ↦ by
  rw [sinTwoPi_apply] at hx
  rw [deriv_sinTwoPi] at hderiv
  have hcos : Real.cos (2 * Real.pi * x) = 0 :=
    (mul_eq_zero.mp hderiv).resolve_left (mul_ne_zero two_ne_zero Real.pi_ne_zero)
  have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * x)
  rw [hx, hcos] at hsq
  norm_num at hsq

/-- Any nonzero constant vector field has only hyperbolic zeros (vacuously, as it has no zeros). -/
theorem hasOnlyHyperbolicZeros_const {c : ℝ} (hc : c ≠ 0) :
    (const c).HasOnlyHyperbolicZeros := fun _ hx ↦ absurd hx hc

/-- The nonconstant vector field $1 - \cos(2\pi x)$ does not have only hyperbolic zeros. -/
theorem not_hasOnlyHyperbolicZeros_oneSubCosTwoPi :
    ¬ oneSubCosTwoPi.HasOnlyHyperbolicZeros := fun h ↦
  h 0 (by simp [oneSubCosTwoPi_apply]) (by simp [deriv_oneSubCosTwoPi])

end CircleC1VectorField

end CircleVectorFieldSpace

section PeriodicContDiffGluing

open Function Set
open scoped ContDiff Topology

private lemma periodic_iteratedDeriv {f : ℝ → ℝ} (hf : Periodic f 1) (m : ℕ) :
    Periodic (iteratedDeriv m f) 1 := by
  induction m with
  | zero => simpa only [iteratedDeriv_zero] using hf
  | succ m ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : (fun u : ℝ ↦ iteratedDeriv m f (u + 1)) = iteratedDeriv m f := funext ih
    calc
      deriv (iteratedDeriv m f) (x + 1)
          = deriv (fun u : ℝ ↦ iteratedDeriv m f (u + 1)) x :=
            (deriv_comp_add_const (iteratedDeriv m f) 1 x).symm
      _ = deriv (iteratedDeriv m f) x := by rw [hfun]

/-- For a $C^k$ function $f : \mathbb{R} \to \mathbb{R}$ and $m \le k$, the $m$-th iterated
derivative within $[0, 1]$ coincides with `iteratedDeriv m f` on $[0, 1]$. -/
lemma iteratedDerivWithin_Icc_eq_iteratedDeriv {f : ℝ → ℝ} {k m : ℕ}
    (hf : ContDiff ℝ k f) (hm : m ≤ k) :
    EqOn (iteratedDerivWithin m f (Icc 0 1)) (iteratedDeriv m f) (Icc 0 1) := by
  induction m with
  | zero => intro x _; simp only [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | succ m ih =>
    intro x hx
    have hmk : m < k := Nat.lt_of_succ_le hm
    have hdiff : DifferentiableAt ℝ (iteratedDeriv m f) x :=
      hf.differentiable_iteratedDeriv m (by exact_mod_cast hmk) x
    have hcongr := derivWithin_congr (ih (Nat.le_of_lt hmk)) (ih (Nat.le_of_lt hmk) hx)
    rw [iteratedDerivWithin_succ, hcongr,
      hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc zero_lt_one x hx),
      iteratedDeriv_succ]

/-- The $1$-periodic extension $x \mapsto f_0(\{x\})$ of $f_0 : \mathbb{R} \to \mathbb{R}$
from $[0, 1)$ to $\mathbb{R}$. -/
noncomputable def periodicFractExt (f₀ : ℝ → ℝ) (x : ℝ) : ℝ := f₀ (Int.fract x)

/-- Definitional equality for `periodicFractExt`. -/
lemma periodicFractExt_def (f₀ : ℝ → ℝ) : periodicFractExt f₀ = fun x ↦ f₀ (Int.fract x) := rfl

/-- Pointwise evaluation of `periodicFractExt f₀` at $x \in \mathbb{R}$. -/
@[simp, grind =] lemma periodicFractExt_apply (f₀ : ℝ → ℝ) (x : ℝ) :
    periodicFractExt f₀ x = f₀ (Int.fract x) := rfl

/-- The fractional-part extension `periodicFractExt f₀` is $1$-periodic. -/
lemma periodic_periodicFractExt (f₀ : ℝ → ℝ) : Periodic (periodicFractExt f₀) 1 :=
  fun x ↦ congr_arg f₀ (Int.fract_add_one x)

/-- On $[0, 1)$, `periodicFractExt f₀` agrees with `f₀`. -/
lemma periodicFractExt_eq_of_mem_Ico (f₀ : ℝ → ℝ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    periodicFractExt f₀ x = f₀ x := congr_arg f₀ (Int.fract_eq_self.mpr hx)

/-- When $f_0(0) = f_0(1)$, `periodicFractExt f₀` agrees with $f_0$ on $[0, 1]$. -/
lemma eqOn_periodicFractExt_Icc {f₀ : ℝ → ℝ} (h01 : f₀ 0 = f₀ 1) :
    EqOn (periodicFractExt f₀) f₀ (Icc 0 1) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.2 with rfl | hlt
  · simp only [periodicFractExt_apply, Int.fract_one, h01]
  · exact periodicFractExt_eq_of_mem_Ico f₀ ⟨hx.1, hlt⟩

private lemma eqOn_periodicFractExt_add_one_Icc {f₀ : ℝ → ℝ} (h01 : f₀ 0 = f₀ 1) :
    EqOn (periodicFractExt f₀) (fun u : ℝ ↦ f₀ (u + 1)) (Icc (-1) 0) := fun u hu ↦ by
  rw [(periodic_periodicFractExt f₀ u).symm]
  exact eqOn_periodicFractExt_Icc h01 ⟨by linarith [hu.1], by linarith [hu.2]⟩

/-- If $f_0 : \mathbb{R} \to \mathbb{R}$ is $C^k$ on $[0, 1]$ and its iterated derivatives within
$[0, 1]$ up to order $k$ match at $0$ and $1$, then `periodicFractExt f₀` is $C^k$ on
$\mathbb{R}$. -/
lemma contDiff_periodicFractExt_of_contDiffOn_Icc :
    ∀ (k : ℕ) {f₀ : ℝ → ℝ}, ContDiffOn ℝ k f₀ (Icc 0 1) →
      (∀ m ≤ k, iteratedDerivWithin m f₀ (Icc 0 1) 0 = iteratedDerivWithin m f₀ (Icc 0 1) 1) →
      ContDiff ℝ k (periodicFractExt f₀)
  | 0, f₀, hcd, hend => by
    have h01 : f₀ 0 = f₀ 1 := by simpa only [iteratedDerivWithin_zero] using hend 0 le_rfl
    have hlift : Continuous (AddCircle.liftIco (1 : ℝ) 0 f₀) :=
      AddCircle.liftIco_zero_continuous h01 (contDiffOn_zero.mp hcd)
    have heq : periodicFractExt f₀ =
        (AddCircle.liftIco (1 : ℝ) 0 f₀) ∘ ((↑) : ℝ → UnitAddCircle) := by
      ext x
      have hx : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      have hproj : (x : UnitAddCircle) = ((Int.fract x : ℝ) : UnitAddCircle) := by
        have hper : Periodic ((↑) : ℝ → UnitAddCircle) 1 := AddCircle.coe_add_period (1 : ℝ)
        have h1 := hper.int_mul ⌊x⌋ (Int.fract x)
        rwa [mul_one, Int.fract_add_floor] at h1
      rw [periodicFractExt_apply, Function.comp_apply, hproj, AddCircle.liftIco_zero_coe_apply hx]
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiff_zero, heq]
    exact hlift.comp (AddCircle.continuous_mk' 1)
  | k + 1, f₀, hcd, hend => by
    have huniq : UniqueDiffOn ℝ (Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have h01 : f₀ 0 = f₀ 1 := by simpa only [iteratedDerivWithin_zero] using hend 0 (Nat.zero_le _)
    set g₀ : ℝ → ℝ := derivWithin f₀ (Icc 0 1)
    have hchar := (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv huniq).mp hcd
    have hg₀_cd : ContDiffOn ℝ k g₀ (Icc 0 1) := by
      rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv huniq]
      refine ⟨fun m hm ↦ ?_, fun m hm ↦ ?_⟩
      · simpa only [g₀, ← iteratedDerivWithin_succ'] using hchar.1 (m + 1) (Nat.succ_le_succ hm)
      · simpa only [g₀, ← iteratedDerivWithin_succ'] using hchar.2 (m + 1) (Nat.succ_lt_succ hm)
    have hg₀_end : ∀ m ≤ k,
        iteratedDerivWithin m g₀ (Icc 0 1) 0 = iteratedDerivWithin m g₀ (Icc 0 1) 1 := fun m hm ↦ by
      simpa only [g₀, ← iteratedDerivWithin_succ'] using hend (m + 1) (Nat.succ_le_succ hm)
    have hg_cd : ContDiff ℝ k (periodicFractExt g₀) :=
      contDiff_periodicFractExt_of_contDiffOn_Icc k hg₀_cd hg₀_end
    have hg01 : g₀ 0 = g₀ 1 := by
      simpa only [iteratedDerivWithin_zero] using hg₀_end 0 (Nat.zero_le _)
    have hf₀_diff : DifferentiableOn ℝ f₀ (Icc 0 1) := by
      simpa only [iteratedDerivWithin_zero] using hchar.2 0 (Nat.zero_lt_succ k)
    have hderiv_Ico : ∀ x ∈ Ico (0 : ℝ) 1,
        HasDerivAt (periodicFractExt f₀) (periodicFractExt g₀ x) x := by
      intro x hx
      rw [periodicFractExt_eq_of_mem_Ico g₀ hx]
      rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
      · have hright_Icc : HasDerivWithinAt (periodicFractExt f₀) (g₀ 0) (Icc 0 1) 0 :=
          ((hf₀_diff 0 ⟨le_rfl, zero_le_one⟩).hasDerivWithinAt).congr
            (eqOn_periodicFractExt_Icc h01) (by simp only [periodicFractExt_apply, Int.fract_zero])
        have hright : HasDerivWithinAt (periodicFractExt f₀) (g₀ 0) (Ici 0) 0 :=
          hright_Icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE zero_lt_one)
        have hshift : HasDerivWithinAt (fun u : ℝ ↦ u + 1) 1 (Icc (-1) 0) 0 :=
          ((hasDerivAt_id (0 : ℝ)).add_const (1 : ℝ)).hasDerivWithinAt
        have hmaps : MapsTo (fun u : ℝ ↦ u + 1) (Icc (-1 : ℝ) 0) (Icc 0 1) :=
          fun u hu ↦ ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hcomp : HasDerivWithinAt (fun u : ℝ ↦ f₀ (u + 1)) (g₀ 1 * 1) (Icc (-1) 0) 0 := by
          have hf1 : HasDerivWithinAt f₀ (g₀ 1) (Icc 0 1) ((0 : ℝ) + 1) := by
            rw [zero_add]
            exact (hf₀_diff 1 ⟨zero_le_one, le_rfl⟩).hasDerivWithinAt
          exact HasDerivWithinAt.comp (0 : ℝ) hf1 hshift hmaps
        rw [mul_one, ← hg01] at hcomp
        have hleft_Icc : HasDerivWithinAt (periodicFractExt f₀) (g₀ 0) (Icc (-1) 0) 0 :=
          hcomp.congr (eqOn_periodicFractExt_add_one_Icc h01)
            (by simp only [periodicFractExt_apply, Int.fract_zero, zero_add, h01])
        have hleft : HasDerivWithinAt (periodicFractExt f₀) (g₀ 0) (Iic 0) 0 :=
          hleft_Icc.mono_of_mem_nhdsWithin (Icc_mem_nhdsLE (by norm_num))
        have hunion := hleft.union hright
        rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      · have hIcc : HasDerivWithinAt (periodicFractExt f₀) (g₀ x) (Icc 0 1) x :=
          ((hf₀_diff x ⟨hx.1, hx.2.le⟩).hasDerivWithinAt).congr
            (eqOn_periodicFractExt_Icc h01) (periodicFractExt_eq_of_mem_Ico f₀ hx)
        exact hIcc.hasDerivAt (Icc_mem_nhds hx_pos hx.2)
    have hderiv_all : ∀ x : ℝ,
        HasDerivAt (periodicFractExt f₀) (periodicFractExt g₀ x) x := fun x ↦ by
      have hx : Int.fract x ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg x, Int.fract_lt_one x⟩
      have hcomp : HasDerivAt (fun u : ℝ ↦ periodicFractExt f₀ (u - (⌊x⌋ : ℝ)))
          (periodicFractExt g₀ (Int.fract x) * 1) x :=
        HasDerivAt.comp (h₂ := periodicFractExt f₀) x (hderiv_Ico (Int.fract x) hx)
          ((hasDerivAt_id x).sub_const (⌊x⌋ : ℝ))
      have hfun : (fun u : ℝ ↦ periodicFractExt f₀ (u - (⌊x⌋ : ℝ))) = periodicFractExt f₀ := by
        ext u
        simpa [sub_eq_add_neg] using (periodic_periodicFractExt f₀).int_mul (-⌊x⌋) u
      have hgper : periodicFractExt g₀ (Int.fract x) = periodicFractExt g₀ x := by
        have h1 := ((periodic_periodicFractExt g₀).int_mul ⌊x⌋ (Int.fract x)).symm
        rwa [mul_one, Int.fract_add_floor] at h1
      rwa [hfun, mul_one, hgper] at hcomp
    have hdiff : Differentiable ℝ (periodicFractExt f₀) := fun x ↦ (hderiv_all x).differentiableAt
    have hderiv_eq : deriv (periodicFractExt f₀) = periodicFractExt g₀ :=
      funext fun x ↦ (hderiv_all x).deriv
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : WithTop ℕ∞) + 1 from rfl, contDiff_succ_iff_deriv]
    exact ⟨hdiff, fun htop ↦ absurd htop WithTop.coe_ne_top, hderiv_eq ▸ hg_cd⟩

/-- Endpoint-derivative gluing equivalence for $1$-periodic functions of class $C^k$ ($k \in
\mathbb{N}$): a $1$-periodic function $f : \mathbb{R} \to \mathbb{R}$ is $C^k$ on $\mathbb{R}$ if
and only if $f$ is $C^k$ on $[0, 1]$ and all iterated derivatives within $[0, 1]$ of order
$m \le k$ match at $0$ and $1$. -/
theorem _root_.Function.Periodic.contDiff_iff_contDiffOn_Icc {f : ℝ → ℝ}
    (hf : Periodic f 1) (k : ℕ) :
    ContDiff ℝ k f ↔ ContDiffOn ℝ k f (Icc 0 1) ∧
      ∀ m ≤ k, iteratedDerivWithin m f (Icc 0 1) 0 = iteratedDerivWithin m f (Icc 0 1) 1 := by
  constructor
  · intro hcd
    refine ⟨hcd.contDiffOn, fun m hm ↦ ?_⟩
    have heq := iteratedDerivWithin_Icc_eq_iteratedDeriv hcd hm
    rw [heq ⟨le_rfl, zero_le_one⟩, heq ⟨zero_le_one, le_rfl⟩]
    simpa only [zero_add] using (periodic_iteratedDeriv hf m 0).symm
  · rintro ⟨hcd, hend⟩
    have hext : periodicFractExt f = f := by
      ext x
      rw [periodicFractExt_apply]
      have h := (hf.int_mul ⌊x⌋ (Int.fract x)).symm
      rwa [mul_one, Int.fract_add_floor] at h
    exact hext ▸ contDiff_periodicFractExt_of_contDiffOn_Icc k hcd hend

/-- Endpoint-derivative gluing equivalence for $1$-periodic functions of class $C^1$: a
$1$-periodic function $f : \mathbb{R} \to \mathbb{R}$ is $C^1$ on $\mathbb{R}$ if and only if $f$
is $C^1$ on $[0, 1]$ and its within-interval derivatives at $0$ and $1$ coincide. -/
theorem _root_.Function.Periodic.contDiff_one_iff_contDiffOn_Icc {f : ℝ → ℝ}
    (hf : Periodic f 1) :
    ContDiff ℝ 1 f ↔ ContDiffOn ℝ 1 f (Icc 0 1) ∧
      derivWithin f (Icc 0 1) 0 = derivWithin f (Icc 0 1) 1 := by
  simpa using (hf.contDiff_iff_contDiffOn_Icc 1).trans <|
    and_congr_right fun _ ↦ ⟨fun h ↦ by simpa only [iteratedDerivWithin_one] using h 1 le_rfl,
      fun h m hm ↦ by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
        · simpa only [iteratedDerivWithin_zero, zero_add] using (hf 0).symm
        · simpa only [iteratedDerivWithin_one] using h⟩

/-- Extension characterization of $C^k$ ($k \in \mathbb{N}$) functions on $[0, 1]$ with matching
iterated endpoint derivatives: a function $f_0 : \mathbb{R} \to \mathbb{R}$ satisfies these
conditions on $[0, 1]$ if and only if it agrees on $[0, 1]$ with a $1$-periodic $C^k$ function on
$\mathbb{R}$. -/
theorem contDiffOn_Icc_and_iteratedDerivWithin_eq_iff_exists_periodic (f₀ : ℝ → ℝ) (k : ℕ) :
    (ContDiffOn ℝ k f₀ (Icc 0 1) ∧
      ∀ m ≤ k, iteratedDerivWithin m f₀ (Icc 0 1) 0 = iteratedDerivWithin m f₀ (Icc 0 1) 1) ↔
      ∃ f : ℝ → ℝ, Periodic f 1 ∧ ContDiff ℝ k f ∧ EqOn f₀ f (Icc 0 1) := by
  constructor
  · rintro ⟨hcd, hend⟩
    have h01 : f₀ 0 = f₀ 1 := by simpa only [iteratedDerivWithin_zero] using hend 0 (Nat.zero_le _)
    exact ⟨periodicFractExt f₀, periodic_periodicFractExt f₀,
      contDiff_periodicFractExt_of_contDiffOn_Icc k hcd hend,
      (eqOn_periodicFractExt_Icc h01).symm⟩
  · rintro ⟨f, hper, hcd, heq⟩
    have hf_props := (hper.contDiff_iff_contDiffOn_Icc k).mp hcd
    refine ⟨hf_props.1.congr heq, fun m hm ↦ ?_⟩
    rw [iteratedDerivWithin_congr heq ⟨le_rfl, zero_le_one⟩,
      iteratedDerivWithin_congr heq ⟨zero_le_one, le_rfl⟩]
    exact hf_props.2 m hm

namespace CircleC1VectorField

/-- Construct a circle vector field in $C^1(\mathbb{S}^1)$ by extending a function
$f_0 : \mathbb{R} \to \mathbb{R}$ that is $C^1$ on $[0, 1]$ with matching values and derivatives at
$0$ and $1$. -/
noncomputable def ofContDiffOnIcc (f₀ : ℝ → ℝ)
    (hcd : ContDiffOn ℝ 1 f₀ (Icc 0 1)) (hval : f₀ 0 = f₀ 1)
    (hderiv : derivWithin f₀ (Icc 0 1) 0 = derivWithin f₀ (Icc 0 1) 1) :
    CircleC1VectorField where
  toFun := periodicFractExt f₀
  periodic := periodic_periodicFractExt f₀
  contDiff := contDiff_periodicFractExt_of_contDiffOn_Icc 1 hcd fun m hm ↦ by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm with rfl | rfl
    · simpa only [iteratedDerivWithin_zero] using hval
    · simpa only [iteratedDerivWithin_one] using hderiv

/-- Underlying function of `CircleC1VectorField.ofContDiffOnIcc` is `periodicFractExt f₀`. -/
lemma ofContDiffOnIcc_def (f₀ : ℝ → ℝ)
    (hcd : ContDiffOn ℝ 1 f₀ (Icc 0 1)) (hval : f₀ 0 = f₀ 1)
    (hderiv : derivWithin f₀ (Icc 0 1) 0 = derivWithin f₀ (Icc 0 1) 1) :
    ⇑(ofContDiffOnIcc f₀ hcd hval hderiv) = periodicFractExt f₀ := rfl

/-- Pointwise evaluation of `CircleC1VectorField.ofContDiffOnIcc` at $x \in \mathbb{R}$. -/
@[simp, grind =] lemma ofContDiffOnIcc_apply (f₀ : ℝ → ℝ)
    (hcd : ContDiffOn ℝ 1 f₀ (Icc 0 1)) (hval : f₀ 0 = f₀ 1)
    (hderiv : derivWithin f₀ (Icc 0 1) 0 = derivWithin f₀ (Icc 0 1) 1) (x : ℝ) :
    ofContDiffOnIcc f₀ hcd hval hderiv x = f₀ (Int.fract x) := rfl

/-- On $[0, 1]$, `CircleC1VectorField.ofContDiffOnIcc` agrees with $f_0$. -/
theorem ofContDiffOnIcc_eqOn_Icc {f₀ : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 f₀ (Icc 0 1)) (hval : f₀ 0 = f₀ 1)
    (hderiv : derivWithin f₀ (Icc 0 1) 0 = derivWithin f₀ (Icc 0 1) 1) :
    EqOn (ofContDiffOnIcc f₀ hcd hval hderiv) f₀ (Icc 0 1) :=
  eqOn_periodicFractExt_Icc hval

/-- On $[0, 1]$, the derivative of `CircleC1VectorField.ofContDiffOnIcc` agrees with
`derivWithin f₀ (Icc 0 1)`. -/
theorem deriv_ofContDiffOnIcc_eqOn_Icc {f₀ : ℝ → ℝ}
    (hcd : ContDiffOn ℝ 1 f₀ (Icc 0 1)) (hval : f₀ 0 = f₀ 1)
    (hderiv : derivWithin f₀ (Icc 0 1) 0 = derivWithin f₀ (Icc 0 1) 1) :
    EqOn (deriv (ofContDiffOnIcc f₀ hcd hval hderiv)) (derivWithin f₀ (Icc 0 1)) (Icc 0 1) := by
  intro x hx
  set g := ofContDiffOnIcc f₀ hcd hval hderiv
  have hg_cd : ContDiff ℝ (1 : ℕ) ⇑g := g.contDiff
  have heq : EqOn (⇑g) f₀ (Icc 0 1) := ofContDiffOnIcc_eqOn_Icc hcd hval hderiv
  have h1 := iteratedDerivWithin_Icc_eq_iteratedDeriv (k := 1) (m := 1) hg_cd le_rfl hx
  simp only [iteratedDerivWithin_one, iteratedDeriv_one] at h1
  rw [← h1]
  exact derivWithin_congr heq (heq hx)

end CircleC1VectorField

end PeriodicContDiffGluing

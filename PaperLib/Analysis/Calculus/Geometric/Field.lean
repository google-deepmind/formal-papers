module

public import Mathlib.Algebra.Field.MinimalAxioms
public import Mathlib.Algebra.Order.Hom.Ring
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Defs.LinearOrder

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Positivity

/-!
# Geometric Real and Complex Fields (`GeometricReal`, `GeometricComplex`)

This module formalizes the geometric (multiplicative) real field $\mathbb{R}(G) = (0, \infty)$
and the geometric complex field $\mathbb{C}(G)$ (the exponential cover of $\mathbb{C} \setminus
\{0\}$ transported from $\mathbb{C}$ via $e_G : \mathbb{C} \xrightarrow{\sim} \mathbb{C}(G)$),
following Grossman–Katz (1972) and Türkmen–Başar (2012).

## Main declarations

* `GeometricCalculus.GeometricReal`: subtype `{x : ℝ // 0 < x}` equipped with its geometric
  ordered field structure (`0_G = 1`, `1_G = e`, `x ⊕ y = x * y`, `x ⊙ y = exp (log x * log y)`),
  field and ordered-ring isomorphisms `GeometricReal.expRingEquiv : ℝ ≃+* GeometricReal`,
  `GeometricReal.expOrderRingIso : ℝ ≃+*o GeometricReal`, homeomorphism `GeometricReal.expHomeo`,
  densely normed `ℝ`-algebra structure, limit transfer lemmas (`GeometricReal.tendsto_nhds_iff`,
  `GeometricReal.tendsto_iff`), and geometric absolute values `GeometricReal.gabs` (in `ℝ(G)`)
  and `GeometricReal.geomAbs` (in `ℝ`).
* `GeometricCalculus.GeometricComplex`: exponential-cover carrier for $\mathbb{C}(G)$ with
  `ofComplex` ($e_G$) and `toComplex` ($\log_G$), complete densely normed field and normed
  `ℝ`- and `GeometricReal`-algebra structures, isomorphism
  `GeometricComplex.ofComplexRingEquiv : ℂ ≃+* GeometricComplex`, homeomorphism
  `GeometricComplex.expComplexHomeo`, geometric modulus
  `GeometricComplex.gnorm : GeometricComplex → GeometricReal` and `GeometricComplex.geomAbs`,
  and real embedding `GeometricComplex.ofGeometricReal : GeometricReal →+* GeometricComplex`.
* `GeometricCalculus.GeometricComplex.one_le_val_gnorm`, `val_gnorm_eq_one_iff`,
  `gnorm_le_one_iff`, `gnorm_neg`, `gnorm_add_le`, `gnorm_mul`, `tendsto_val_gnorm_sub_one_iff`.

## References

* Saubhagyalaxmi Singh, *New Generalized Geometric Difference Sequence Spaces*, arXiv:2211.00284
  (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Topology

namespace GeometricCalculus

/-! ### Geometric Real Field `ℝ(G)` -/

/-- The geometric real field $\mathbb{R}(G) = (0, \infty)$ equipped with multiplicative addition
$x \oplus y = x y$, geometric multiplication $x \odot y = e^{(\ln x)(\ln y)}$, additive identity
$0_G = 1$, and multiplicative identity $1_G = e$. -/
@[ext]
structure GeometricReal where
  /-- Underlying positive real value. -/
  val : ℝ
  /-- Strict positivity of the underlying real value. -/
  pos : 0 < val

namespace GeometricReal

/-- Coercion from `GeometricReal` to its underlying positive real number. -/
instance : CoeOut GeometricReal ℝ where
  coe x := x.val

theorem val_mk (x : ℝ) (hx : 0 < x) : (⟨x, hx⟩ : GeometricReal).val = x := rfl

/-- Injectivity of `GeometricReal.val`. -/
theorem val_injective : Function.Injective GeometricReal.val := fun _ _ h ↦ GeometricReal.ext h

/-- Embed an ordinary real number into $\mathbb{R}(G)$ via $t \mapsto e^t$. -/
@[expose] noncomputable def ofReal (t : ℝ) : GeometricReal :=
  ⟨Real.exp t, Real.exp_pos t⟩

/-- Extract the ordinary real logarithm $\ln x$ of a geometric real number $x \in \mathbb{R}(G)$. -/
@[expose] noncomputable def toReal (x : GeometricReal) : ℝ :=
  Real.log x.val

/-- Definitional formula for `GeometricReal.ofReal`. -/
theorem ofReal_def (t : ℝ) : ofReal t = ⟨Real.exp t, Real.exp_pos t⟩ := rfl

/-- Definitional formula for `GeometricReal.toReal`. -/
theorem toReal_def (x : GeometricReal) : toReal x = Real.log x.val := rfl

@[simp, grind =]
theorem val_ofReal (t : ℝ) : (ofReal t).val = Real.exp t := rfl

@[simp, grind =]
theorem toReal_ofReal (t : ℝ) : toReal (ofReal t) = t :=
  Real.log_exp t

@[simp, grind =]
theorem ofReal_toReal (x : GeometricReal) : ofReal (toReal x) = x := by
  ext; exact Real.exp_log x.pos

/-- Equiv between `ℝ` and `GeometricReal` given by `exp` and `log`. -/
@[expose] noncomputable def equivReal : ℝ ≃ GeometricReal where
  toFun := ofReal
  invFun := toReal
  left_inv := toReal_ofReal
  right_inv := ofReal_toReal

@[simp, grind =]
theorem equivReal_apply (t : ℝ) : equivReal t = ofReal t := rfl

@[simp, grind =]
theorem equivReal_symm_apply (x : GeometricReal) : equivReal.symm x = toReal x := rfl

theorem ofReal_injective : Function.Injective ofReal := equivReal.injective

theorem toReal_injective : Function.Injective toReal := equivReal.symm.injective

@[simp]
theorem ofReal_inj {s t : ℝ} : ofReal s = ofReal t ↔ s = t := ofReal_injective.eq_iff

@[simp]
theorem toReal_inj {x y : GeometricReal} : toReal x = toReal y ↔ x = y := toReal_injective.eq_iff

/-- Linear order on `GeometricReal` inherited from `(0, ∞) ⊆ ℝ`. -/
noncomputable instance : LinearOrder GeometricReal :=
  LinearOrder.lift' (fun x : GeometricReal ↦ x.val) (fun _ _ h ↦ GeometricReal.ext h)

@[simp, grind =]
theorem le_iff_val_le {x y : GeometricReal} : x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp, grind =]
theorem lt_iff_val_lt {x y : GeometricReal} : x < y ↔ x.val < y.val := Iff.rfl

theorem val_le_val {x y : GeometricReal} : x.val ≤ y.val ↔ x ≤ y := Iff.rfl

theorem val_lt_val {x y : GeometricReal} : x.val < y.val ↔ x < y := Iff.rfl

@[grind =]
theorem ofReal_le_ofReal {s t : ℝ} : ofReal s ≤ ofReal t ↔ s ≤ t := Real.exp_le_exp

@[grind =]
theorem ofReal_lt_ofReal {s t : ℝ} : ofReal s < ofReal t ↔ s < t := Real.exp_lt_exp

@[simp, grind =]
theorem toReal_le_toReal {x y : GeometricReal} : toReal x ≤ toReal y ↔ x ≤ y := by
  rw [← ofReal_le_ofReal, ofReal_toReal, ofReal_toReal]

@[simp, grind =]
theorem toReal_lt_toReal {x y : GeometricReal} : toReal x < toReal y ↔ x < y := by
  rw [← ofReal_lt_ofReal, ofReal_toReal, ofReal_toReal]

/-- Geometric additive identity `0_G = 1`. -/
instance : Zero GeometricReal := ⟨⟨1, zero_lt_one⟩⟩

/-- Geometric multiplicative identity `1_G = e`. -/
noncomputable instance : One GeometricReal := ⟨ofReal 1⟩

/-- Geometric addition `x ⊕ y = x * y`. -/
instance : Add GeometricReal := ⟨fun x y ↦ ⟨x.val * y.val, mul_pos x.pos y.pos⟩⟩

/-- Geometric negation `⊖ x = x⁻¹`. -/
noncomputable instance : Neg GeometricReal := ⟨fun x ↦ ⟨x.val⁻¹, inv_pos.2 x.pos⟩⟩

/-- Geometric multiplication `x ⊙ y = exp (log x * log y)`. -/
noncomputable instance : Mul GeometricReal :=
  ⟨fun x y ↦ ofReal (toReal x * toReal y)⟩

/-- Geometric reciprocal `x⁻¹_G = exp ((log x)⁻¹)`. -/
noncomputable instance : Inv GeometricReal := ⟨fun x ↦ ofReal (toReal x)⁻¹⟩

@[simp, grind =]
theorem val_zero : (0 : GeometricReal).val = 1 := rfl

@[simp, grind =]
theorem val_one : (1 : GeometricReal).val = Real.exp 1 := rfl

@[simp, grind =]
theorem val_add (x y : GeometricReal) : (x + y).val = x.val * y.val := rfl

@[simp, grind =]
theorem val_neg (x : GeometricReal) : (-x).val = x.val⁻¹ := rfl

@[simp, grind =]
theorem val_mul (x y : GeometricReal) :
    (x * y).val = Real.exp (Real.log x.val * Real.log y.val) := rfl

@[simp, grind =]
theorem val_inv (x : GeometricReal) : (x⁻¹).val = Real.exp (Real.log x.val)⁻¹ := rfl

@[simp, grind =]
theorem toReal_zero : toReal 0 = 0 := Real.log_one

@[simp, grind =]
theorem toReal_one : toReal 1 = 1 := Real.log_exp 1

@[simp, grind =]
theorem toReal_add (x y : GeometricReal) : toReal (x + y) = toReal x + toReal y :=
  Real.log_mul x.pos.ne' y.pos.ne'

@[simp, grind =]
theorem toReal_neg (x : GeometricReal) : toReal (-x) = -toReal x :=
  Real.log_inv x.val

@[simp, grind =]
theorem toReal_mul (x y : GeometricReal) : toReal (x * y) = toReal x * toReal y :=
  Real.log_exp _

@[simp, grind =]
theorem toReal_inv (x : GeometricReal) : toReal x⁻¹ = (toReal x)⁻¹ :=
  Real.log_exp _

/-- `GeometricReal` forms a commutative field transported from `ℝ` via `exp`/`log`. -/
noncomputable instance : Field GeometricReal :=
  Field.ofMinimalAxioms GeometricReal
    (fun a b c ↦ toReal_injective (by simp [add_assoc]))
    (fun a ↦ toReal_injective (by simp))
    (fun a ↦ toReal_injective (by simp))
    (fun a b c ↦ toReal_injective (by simp [mul_assoc]))
    (fun a b ↦ toReal_injective (by simp [mul_comm]))
    (fun a ↦ toReal_injective (by simp))
    (fun a ha ↦ toReal_injective <| by
      have ha' : toReal a ≠ 0 := fun h ↦ ha (toReal_injective (by simpa using h))
      simp [mul_inv_cancel₀ ha'])
    (toReal_injective (by simp))
    (fun a b c ↦ toReal_injective (by simp [mul_add]))
    ⟨0, 1, fun h ↦ by have := congrArg toReal h; simp at this⟩

@[simp, grind =]
theorem val_sub (x y : GeometricReal) : (x - y).val = x.val / y.val := by
  rw [sub_eq_add_neg, val_add, val_neg, div_eq_mul_inv]

@[simp, grind =]
theorem toReal_sub (x y : GeometricReal) : toReal (x - y) = toReal x - toReal y := by
  rw [sub_eq_add_neg, toReal_add, toReal_neg, sub_eq_add_neg]

@[simp, grind =]
theorem toReal_div (x y : GeometricReal) : toReal (x / y) = toReal x / toReal y := by
  rw [div_eq_mul_inv, toReal_mul, toReal_inv, div_eq_mul_inv]

@[simp, grind =]
theorem val_div (x y : GeometricReal) :
    (x / y).val = Real.exp (Real.log x.val / Real.log y.val) := by
  rw [div_eq_mul_inv, val_mul, val_inv, Real.log_exp, div_eq_mul_inv]

@[simp, grind =]
theorem val_sum {ι : Type*} (s : Finset ι) (f : ι → GeometricReal) :
    (∑ k ∈ s, f k).val = ∏ k ∈ s, (f k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, val_add, ih]

/-- Finite geometric sums add in logarithmic `toReal` coordinates. -/
theorem toReal_sum {ι : Type*} (s : Finset ι) (f : ι → GeometricReal) :
    (∑ k ∈ s, f k).toReal = ∑ k ∈ s, (f k).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, toReal_add, ih]

@[simp, grind =]
theorem ofReal_zero : ofReal 0 = 0 := by ext; simp

@[simp, grind =]
theorem ofReal_one : ofReal 1 = 1 := rfl

@[simp, grind =]
theorem ofReal_add (s t : ℝ) : ofReal (s + t) = ofReal s + ofReal t := by
  ext; exact Real.exp_add s t

@[simp, grind =]
theorem ofReal_neg (t : ℝ) : ofReal (-t) = -ofReal t := by
  ext; exact Real.exp_neg t

@[simp, grind =]
theorem ofReal_sub (s t : ℝ) : ofReal (s - t) = ofReal s - ofReal t := by
  apply toReal_injective; simp

@[simp, grind =]
theorem ofReal_mul (s t : ℝ) : ofReal (s * t) = ofReal s * ofReal t := by
  apply toReal_injective; simp

@[simp, grind =]
theorem ofReal_inv (t : ℝ) : ofReal t⁻¹ = (ofReal t)⁻¹ := by
  apply toReal_injective; simp

@[simp, grind =]
theorem ofReal_div (s t : ℝ) : ofReal (s / t) = ofReal s / ofReal t := by
  apply toReal_injective; simp

/-- Ring isomorphism `ℝ ≃+* GeometricReal` given by `t ↦ exp t`. -/
@[expose] noncomputable def expRingEquiv : ℝ ≃+* GeometricReal where
  toFun := ofReal
  invFun := toReal
  left_inv := toReal_ofReal
  right_inv := ofReal_toReal
  map_mul' := ofReal_mul
  map_add' := ofReal_add

@[simp, grind =]
theorem expRingEquiv_apply (t : ℝ) : expRingEquiv t = ofReal t := rfl

@[simp, grind =]
theorem expRingEquiv_symm_apply (x : GeometricReal) : expRingEquiv.symm x = toReal x := rfl

/-- Ordered-ring isomorphism `ℝ ≃+*o GeometricReal` given by `t ↦ exp t`. -/
@[expose] noncomputable def expOrderRingIso : ℝ ≃+*o GeometricReal where
  toFun := ofReal
  invFun := toReal
  left_inv := toReal_ofReal
  right_inv := ofReal_toReal
  map_mul' := ofReal_mul
  map_add' := ofReal_add
  map_le_map_iff' := ofReal_le_ofReal

@[simp, grind =]
theorem expOrderRingIso_apply (t : ℝ) : expOrderRingIso t = ofReal t := rfl

@[simp, grind =]
theorem expOrderRingIso_symm_apply (x : GeometricReal) : expOrderRingIso.symm x = toReal x := rfl

/-- `GeometricReal` is a strictly ordered ring under its geometric field operations and inherited
real order. -/
instance : IsStrictOrderedRing GeometricReal where
  add_le_add_left a b hab c := by
    rw [← toReal_le_toReal] at hab ⊢
    simp [hab]
  le_of_add_le_add_left a b c h := by
    rw [← toReal_le_toReal] at h ⊢
    simp only [toReal_add] at h
    linarith
  mul_lt_mul_of_pos_left a ha b c hbc := by
    rw [← toReal_lt_toReal] at ha hbc ⊢
    simp only [toReal_zero, toReal_mul] at ha ⊢
    exact mul_lt_mul_of_pos_left hbc ha
  mul_lt_mul_of_pos_right a ha b c hbc := by
    rw [← toReal_lt_toReal] at ha hbc ⊢
    simp only [toReal_zero, toReal_mul] at ha ⊢
    exact mul_lt_mul_of_pos_right hbc ha
  zero_le_one := by
    rw [← toReal_le_toReal]
    simp

/-- Geometric real scalar multiplication `(r : ℝ) • x = ⟨x.val ^ r, _⟩`. -/
noncomputable instance : SMul ℝ GeometricReal :=
  ⟨fun r x ↦ ⟨x.val ^ r, Real.rpow_pos_of_pos x.pos r⟩⟩

@[simp, grind =]
theorem val_smul (r : ℝ) (x : GeometricReal) : (r • x).val = x.val ^ r := rfl

@[simp, grind =]
theorem toReal_smul (r : ℝ) (x : GeometricReal) : (r • x).toReal = r * x.toReal := by
  simp [toReal_def, Real.log_rpow x.pos]

/-- `ℝ`-algebra structure on `GeometricReal` with `algebraMap ℝ GeometricReal = ofReal`. -/
noncomputable instance : Algebra ℝ GeometricReal where
  smul := (· • ·)
  algebraMap := expRingEquiv.toRingHom
  commutes' _ _ := mul_comm _ _
  smul_def' _ _ := toReal_injective (by simp)

@[simp, grind =]
theorem algebraMap_apply (r : ℝ) : algebraMap ℝ GeometricReal r = ofReal r := rfl

/-- Geometric absolute value $|x|^G = \max(x, x^{-1}) = \exp(|\ln x|) \in \mathbb{R}(G)$. -/
@[expose] noncomputable def gabs (x : GeometricReal) : GeometricReal :=
  ofReal |toReal x|

/-- Definitional formula for `GeometricReal.gabs`. -/
theorem gabs_def (x : GeometricReal) : gabs x = ofReal |toReal x| := rfl

@[simp, grind =]
theorem toReal_gabs (x : GeometricReal) : toReal (gabs x) = |toReal x| :=
  toReal_ofReal _

@[simp, grind =]
theorem val_gabs (x : GeometricReal) : (gabs x).val = Real.exp |Real.log x.val| := rfl

theorem gabs_eq_max (x : GeometricReal) : (gabs x).val = max x.val x.val⁻¹ := by
  rw [val_gabs]
  rcases le_total 0 (Real.log x.val) with h | h
  · rw [abs_of_nonneg h, Real.exp_log x.pos, max_eq_left]
    have hx1 : 1 ≤ x.val := by simpa using (Real.le_log_iff_exp_le x.pos).1 h
    calc x.val⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hx1
      _ ≤ x.val := hx1
  · rw [abs_of_nonpos h, Real.exp_neg, Real.exp_log x.pos, max_eq_right]
    have hx1 : x.val ≤ 1 := by simpa using (Real.log_le_iff_le_exp x.pos).1 h
    calc x.val ≤ 1 := hx1
      _ ≤ x.val⁻¹ := (one_le_inv₀ x.pos).2 hx1

theorem one_le_val_gabs (x : GeometricReal) : 1 ≤ (gabs x).val := by
  rw [val_gabs]; exact Real.one_le_exp (abs_nonneg _)

theorem zero_le_gabs (x : GeometricReal) : (0 : GeometricReal) ≤ gabs x :=
  one_le_val_gabs x

@[simp, grind =]
theorem gabs_zero : gabs 0 = 0 := toReal_injective (by simp)

@[simp, grind =]
theorem gabs_one : gabs 1 = 1 := toReal_injective (by simp)

@[simp, grind =]
theorem gabs_neg (x : GeometricReal) : gabs (-x) = gabs x :=
  toReal_injective (by simp)

@[simp, grind =]
theorem gabs_ofReal (t : ℝ) : gabs (ofReal t) = ofReal |t| :=
  toReal_injective (by simp)

theorem gabs_mul (x y : GeometricReal) : gabs (x * y) = gabs x * gabs y :=
  toReal_injective (by simp [abs_mul])

theorem gabs_add_le (x y : GeometricReal) : gabs (x + y) ≤ gabs x + gabs y := by
  rw [← toReal_le_toReal]; simp [abs_add_le]

theorem gabs_eq_zero_iff {x : GeometricReal} : gabs x = 0 ↔ x = 0 := by
  rw [← toReal_inj, toReal_gabs, toReal_zero, abs_eq_zero, ← toReal_zero, toReal_inj]

/-- Normed field structure on `GeometricReal` induced from `ℝ` via `expRingEquiv.symm` (`toReal`),
with `‖x‖ = |log x.val|`, generating the exact geometric metric topology
(`|x ⊖ y|^G → 1 ↔ ‖x - y‖ → 0`). -/
noncomputable instance : NormedField GeometricReal :=
  NormedField.induced GeometricReal ℝ expRingEquiv.symm.toRingHom toReal_injective

@[simp, grind =]
theorem norm_eq_abs_toReal (x : GeometricReal) : ‖x‖ = |toReal x| := rfl

@[grind =]
theorem norm_ofReal (r : ℝ) : ‖ofReal r‖ = |r| := by simp

theorem dist_eq_abs_toReal_sub (x y : GeometricReal) : dist x y = |toReal x - toReal y| := rfl

@[simp, grind =]
theorem dist_ofReal (r s : ℝ) : dist (ofReal r) (ofReal s) = dist r s := by
  simp [dist_eq_abs_toReal_sub, Real.dist_eq]

/-- Densely normed field instance on `GeometricReal`. -/
noncomputable instance : DenselyNormedField GeometricReal where
  lt_norm_lt x _ hx hxy :=
    let ⟨r, hr⟩ := exists_between hxy
    ⟨ofReal r, by simpa [norm_ofReal, abs_of_nonneg (hx.trans_lt hr.1).le] using hr⟩

/-- Normed `ℝ`-algebra structure on `GeometricReal`. -/
noncomputable instance : NormedAlgebra ℝ GeometricReal where
  norm_smul_le r x := by
    rw [norm_eq_abs_toReal, toReal_smul, abs_mul, Real.norm_eq_abs]
    exact le_rfl

/-- `toReal : GeometricReal → ℝ` is an isometry. -/
theorem isometry_toReal : Isometry toReal :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `ofReal : ℝ → GeometricReal` is an isometry. -/
theorem isometry_ofReal : Isometry ofReal :=
  Isometry.of_dist_eq fun s t ↦ by simp [dist_eq_abs_toReal_sub, Real.dist_eq]

/-- `GeometricReal` is complete (isometric to `ℝ` via `toReal`). -/
instance : CompleteSpace GeometricReal :=
  (isometry_toReal.isUniformInducing.completeSpace_congr equivReal.symm.surjective).2 inferInstance

/-- `toReal : GeometricReal → ℝ` is continuous. -/
theorem continuous_toReal : Continuous toReal :=
  isometry_toReal.continuous

/-- `ofReal : ℝ → GeometricReal` is continuous. -/
theorem continuous_ofReal : Continuous ofReal :=
  isometry_ofReal.continuous

/-- Homeomorphism `ℝ ≃ₜ GeometricReal` given by `ofReal` and `toReal`. -/
@[expose] noncomputable def expHomeo : ℝ ≃ₜ GeometricReal where
  toEquiv := equivReal
  continuous_toFun := continuous_ofReal
  continuous_invFun := continuous_toReal

@[simp, grind =]
theorem expHomeo_apply (r : ℝ) : expHomeo r = ofReal r := rfl

@[simp, grind =]
theorem expHomeo_symm_apply (x : GeometricReal) : expHomeo.symm x = x.toReal := rfl

/-- Convergence in `GeometricReal` holds for any filter iff the underlying positive reals converge
in `ℝ`. -/
theorem tendsto_nhds_iff {β : Type*} {F : Filter β} {u : β → GeometricReal} {l : GeometricReal} :
    Tendsto u F (𝓝 l) ↔ Tendsto (fun n ↦ (u n).val) F (𝓝 l.val) := by
  constructor
  · intro h
    have hlog : Tendsto (fun n ↦ (u n).toReal) F (𝓝 l.toReal) :=
      (continuous_toReal.tendsto l).comp h
    have hexp : Tendsto (fun n ↦ Real.exp (u n).toReal) F (𝓝 (Real.exp l.toReal)) :=
      (Real.continuous_exp.tendsto l.toReal).comp hlog
    simpa only [toReal_def, Real.exp_log (pos _)] using hexp
  · intro h
    have hlog : Tendsto (fun n ↦ (u n).toReal) F (𝓝 l.toReal) :=
      ((Real.continuousAt_log l.pos.ne').tendsto).comp h
    have hexp : Tendsto (fun n ↦ ofReal (u n).toReal) F (𝓝 (ofReal l.toReal)) :=
      (continuous_ofReal.tendsto l.toReal).comp hlog
    simpa only [ofReal_toReal] using hexp

/-- Convergence of sequences in `GeometricReal` along `atTop` holds iff the underlying
positive reals converge in `ℝ`. -/
theorem tendsto_iff {ι : Type*} [Preorder ι] {u : ι → GeometricReal} {l : GeometricReal} :
    Tendsto u atTop (𝓝 l) ↔ Tendsto (fun n ↦ (u n).val) atTop (𝓝 l.val) :=
  tendsto_nhds_iff

/-- Order preservation under limits in `GeometricReal`: if `f → a` and eventually `f ≤ b`, then
`a ≤ b`. -/
theorem le_of_tendsto {β : Type*} {F : Filter β} [NeBot F] {f : β → GeometricReal}
    {a b : GeometricReal} (lim : Tendsto f F (𝓝 a)) (h : ∀ᶠ c in F, f c ≤ b) : a ≤ b :=
  val_le_val.1 (_root_.le_of_tendsto (tendsto_nhds_iff.1 lim) (h.mono fun _ hc ↦ val_le_val.2 hc))

/-- Dual order preservation under limits in `GeometricReal`: if `f → a` and eventually `b ≤ f`,
then `b ≤ a`. -/
theorem ge_of_tendsto {β : Type*} {F : Filter β} [NeBot F] {f : β → GeometricReal}
    {a b : GeometricReal} (lim : Tendsto f F (𝓝 a)) (h : ∀ᶠ c in F, b ≤ f c) : b ≤ a :=
  val_le_val.1 (_root_.ge_of_tendsto (tendsto_nhds_iff.1 lim) (h.mono fun _ hc ↦ val_le_val.2 hc))

/-- Two-sequence limit comparison in `GeometricReal`. -/
theorem le_of_tendsto_of_tendsto {β : Type*} {F : Filter β} [NeBot F] {f g : β → GeometricReal}
    {a b : GeometricReal} (hf : Tendsto f F (𝓝 a)) (hg : Tendsto g F (𝓝 b))
    (h : ∀ᶠ c in F, f c ≤ g c) : a ≤ b :=
  val_le_val.1 (_root_.le_of_tendsto_of_tendsto (tendsto_nhds_iff.1 hf) (tendsto_nhds_iff.1 hg)
    (h.mono fun _ hc ↦ val_le_val.2 hc))

/-- Geometric absolute value `|x|_G = max x.val x.val⁻¹` in `ℝ`. -/
@[expose] noncomputable def geomAbs (x : GeometricReal) : ℝ := max x.val x.val⁻¹

theorem geomAbs_def (x : GeometricReal) : x.geomAbs = max x.val x.val⁻¹ := rfl

theorem geomAbs_eq_val_gabs (x : GeometricReal) : x.geomAbs = (gabs x).val :=
  (gabs_eq_max x).symm

/-- Identity `|x|_G = exp ‖x‖`. -/
theorem geomAbs_eq_exp_norm (x : GeometricReal) : x.geomAbs = Real.exp ‖x‖ := by
  rw [geomAbs_eq_val_gabs, val_gabs, norm_eq_abs_toReal, toReal_def]

/-- Every geometric absolute value satisfies `1 ≤ |x|_G`. -/
theorem one_le_geomAbs (x : GeometricReal) : 1 ≤ x.geomAbs := by
  rw [geomAbs_eq_exp_norm]
  exact Real.one_le_exp (norm_nonneg x)

/-- Positivity of the geometric absolute value `0 < |x|_G`. -/
theorem geomAbs_pos (x : GeometricReal) : 0 < x.geomAbs :=
  zero_lt_one.trans_le (one_le_geomAbs x)

@[simp] theorem geomAbs_zero : (0 : GeometricReal).geomAbs = 1 := by simp [geomAbs_def]

@[simp]
theorem geomAbs_neg (x : GeometricReal) : (-x).geomAbs = x.geomAbs := by
  simp [geomAbs_eq_exp_norm]

/-- Geometric triangle inequality `|x ⊕ y|_G ≤ |x|_G * |y|_G`. -/
theorem geomAbs_add_le (x y : GeometricReal) : (x + y).geomAbs ≤ x.geomAbs * y.geomAbs := by
  rw [geomAbs_eq_exp_norm, geomAbs_eq_exp_norm, geomAbs_eq_exp_norm, ← Real.exp_add]
  exact Real.exp_le_exp.2 (norm_add_le x y)

/-- Multiplicativity formula `|x ⊙ y|_G = exp (log |x|_G * log |y|_G)`. -/
theorem geomAbs_mul (x y : GeometricReal) :
    (x * y).geomAbs = Real.exp (Real.log x.geomAbs * Real.log y.geomAbs) := by
  simp [geomAbs_eq_exp_norm, norm_mul]

/-- Power-form multiplicativity formula `|x ⊙ y|_G = |x|_G ^ (log |y|_G)`. -/
theorem geomAbs_mul_eq_rpow (x y : GeometricReal) :
    (x * y).geomAbs = x.geomAbs ^ Real.log y.geomAbs := by
  rw [geomAbs_mul, Real.rpow_def_of_pos (geomAbs_pos x)]

@[simp]
theorem geomAbs_ofReal (r : ℝ) : (ofReal r).geomAbs = Real.exp |r| := by
  simp [geomAbs_eq_exp_norm]

/-- Geometric convergence of a sequence in `ℝ(G)`: `|x_n ⊖ L|^G → 1` in `ℝ` iff `x_n → L` in
`GeometricReal`. -/
theorem tendsto_val_gabs_sub_one_iff {ι : Type*} {F : Filter ι} {x : ι → GeometricReal}
    {L : GeometricReal} :
    Tendsto (fun i ↦ (gabs (x i - L)).val) F (𝓝 1) ↔ Tendsto x F (𝓝 L) := by
  have heq : ∀ i, (gabs (x i - L)).val = Real.exp (dist (x i) L) := fun i ↦ by
    rw [gabs_def, val_ofReal, toReal_sub, dist_eq_abs_toReal_sub]
  simp_rw [heq]
  constructor
  · intro h
    have hlog : Tendsto (fun i ↦ Real.log (Real.exp (dist (x i) L))) F (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h
    simp only [Real.log_exp, Real.log_one] at hlog
    exact tendsto_iff_dist_tendsto_zero.2 hlog
  · intro h
    have hdist : Tendsto (fun i ↦ dist (x i) L) F (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 h
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp hdist

end GeometricReal

/-! ### Geometric Complex Field `ℂ(G)` -/

/-- The geometric complex field $\mathbb{C}(G)$, realized as the exponential cover of
$\mathbb{C} \setminus \{0\}$ with formal coordinate bijection $e_G : \mathbb{C} \xrightarrow{\sim}
\mathbb{C}(G)$ (`ofComplex`) and inverse $\log_G : \mathbb{C}(G) \xrightarrow{\sim} \mathbb{C}$
(`toComplex`), equipped with the transported complex field operations and geometric modulus
$|x|^G = \exp(\|\log_G x\|) \in \mathbb{R}(G)$. -/
@[ext]
structure GeometricComplex where
  /-- The underlying complex logarithm $\log_G(x) \in \mathbb{C}$. -/
  toComplex : ℂ

namespace GeometricComplex

/-- Map an ordinary complex number $z \in \mathbb{C}$ to $e_G(z) \in \mathbb{C}(G)$. -/
@[expose] def ofComplex (z : ℂ) : GeometricComplex := ⟨z⟩

/-- Definitional formula for `GeometricComplex.ofComplex`. -/
theorem ofComplex_def (z : ℂ) : ofComplex z = ⟨z⟩ := rfl

@[simp, grind =]
theorem toComplex_ofComplex (z : ℂ) : (ofComplex z).toComplex = z := rfl

@[simp, grind =]
theorem ofComplex_toComplex (x : GeometricComplex) : ofComplex x.toComplex = x := rfl

/-- Bijection `ℂ ≃ GeometricComplex` given by `ofComplex` and `toComplex`. -/
@[expose] def equivComplex : ℂ ≃ GeometricComplex where
  toFun := ofComplex
  invFun := toComplex
  left_inv := toComplex_ofComplex
  right_inv := ofComplex_toComplex

@[simp, grind =]
theorem equivComplex_apply (z : ℂ) : equivComplex z = ofComplex z := rfl

@[simp, grind =]
theorem equivComplex_symm_apply (x : GeometricComplex) : equivComplex.symm x = x.toComplex := rfl

theorem ofComplex_injective : Function.Injective ofComplex := equivComplex.injective

theorem toComplex_injective : Function.Injective toComplex := equivComplex.symm.injective

@[simp]
theorem ofComplex_inj {z w : ℂ} : ofComplex z = ofComplex w ↔ z = w := ofComplex_injective.eq_iff

@[simp]
theorem toComplex_inj {x y : GeometricComplex} : x.toComplex = y.toComplex ↔ x = y :=
  toComplex_injective.eq_iff

/-- Geometric additive identity `0_G = e_G(0)`. -/
instance : Zero GeometricComplex := ⟨ofComplex 0⟩

/-- Geometric multiplicative identity `1_G = e_G(1)`. -/
instance : One GeometricComplex := ⟨ofComplex 1⟩

/-- Geometric addition `x ⊕ y = e_G(log_G x + log_G y)`. -/
instance : Add GeometricComplex := ⟨fun x y ↦ ofComplex (x.toComplex + y.toComplex)⟩

/-- Geometric negation `⊖ x = e_G(-log_G x)`. -/
instance : Neg GeometricComplex := ⟨fun x ↦ ofComplex (-x.toComplex)⟩

/-- Geometric multiplication `x ⊙ y = e_G(log_G x * log_G y)`. -/
instance : Mul GeometricComplex := ⟨fun x y ↦ ofComplex (x.toComplex * y.toComplex)⟩

/-- Geometric reciprocal `x⁻¹_G = e_G((log_G x)⁻¹)`. -/
noncomputable instance : Inv GeometricComplex := ⟨fun x ↦ ofComplex x.toComplex⁻¹⟩

@[simp, grind =] theorem toComplex_zero : (0 : GeometricComplex).toComplex = 0 := rfl

@[simp, grind =] theorem toComplex_one : (1 : GeometricComplex).toComplex = 1 := rfl

@[simp, grind =]
theorem toComplex_add (x y : GeometricComplex) : (x + y).toComplex = x.toComplex + y.toComplex :=
  rfl

@[simp, grind =]
theorem toComplex_neg (x : GeometricComplex) : (-x).toComplex = -x.toComplex := rfl

@[simp, grind =]
theorem toComplex_mul (x y : GeometricComplex) : (x * y).toComplex = x.toComplex * y.toComplex :=
  rfl

@[simp, grind =]
theorem toComplex_inv (x : GeometricComplex) : x⁻¹.toComplex = x.toComplex⁻¹ := rfl

/-- `GeometricComplex` forms a commutative field isomorphic to `ℂ`. -/
noncomputable instance : Field GeometricComplex :=
  Field.ofMinimalAxioms GeometricComplex
    (fun a b c ↦ toComplex_injective (add_assoc _ _ _))
    (fun a ↦ toComplex_injective (zero_add _))
    (fun a ↦ toComplex_injective (neg_add_cancel _))
    (fun a b c ↦ toComplex_injective (mul_assoc _ _ _))
    (fun a b ↦ toComplex_injective (mul_comm _ _))
    (fun a ↦ toComplex_injective (one_mul _))
    (fun a ha ↦ toComplex_injective <| by
      have ha' : a.toComplex ≠ 0 := fun h ↦ ha (toComplex_injective h)
      exact mul_inv_cancel₀ ha')
    (toComplex_injective inv_zero)
    (fun a b c ↦ toComplex_injective (mul_add _ _ _))
    ⟨0, 1, fun h ↦ zero_ne_one (congrArg toComplex h)⟩

@[simp, grind =]
theorem toComplex_sub (x y : GeometricComplex) : (x - y).toComplex = x.toComplex - y.toComplex := by
  rw [sub_eq_add_neg, toComplex_add, toComplex_neg, sub_eq_add_neg]

@[simp, grind =]
theorem toComplex_div (x y : GeometricComplex) : (x / y).toComplex = x.toComplex / y.toComplex := by
  rw [div_eq_mul_inv, toComplex_mul, toComplex_inv, div_eq_mul_inv]

@[simp, grind =] theorem ofComplex_zero : ofComplex 0 = 0 := rfl

@[simp, grind =] theorem ofComplex_one : ofComplex 1 = 1 := rfl

@[simp, grind =]
theorem ofComplex_add (z w : ℂ) : ofComplex (z + w) = ofComplex z + ofComplex w := rfl

@[simp, grind =]
theorem ofComplex_neg (z : ℂ) : ofComplex (-z) = -ofComplex z := rfl

@[simp, grind =]
theorem ofComplex_sub (z w : ℂ) : ofComplex (z - w) = ofComplex z - ofComplex w :=
  toComplex_injective (by simp)

@[simp, grind =]
theorem ofComplex_mul (z w : ℂ) : ofComplex (z * w) = ofComplex z * ofComplex w := rfl

@[simp, grind =]
theorem ofComplex_inv (z : ℂ) : ofComplex z⁻¹ = (ofComplex z)⁻¹ := rfl

@[simp, grind =]
theorem ofComplex_div (z w : ℂ) : ofComplex (z / w) = ofComplex z / ofComplex w :=
  toComplex_injective (by simp)

/-- The geometric imaginary unit `i_G = e_G(i)`. -/
@[expose] def I : GeometricComplex := ofComplex Complex.I

@[simp, grind =]
theorem toComplex_I : I.toComplex = Complex.I := rfl

@[simp, grind =]
theorem I_sq : I ^ 2 = -1 := by
  apply toComplex_injective
  simp [pow_two]

/-- Ring isomorphism `ℂ ≃+* GeometricComplex` given by `ofComplex` ($e_G$). -/
@[expose] def ofComplexRingEquiv : ℂ ≃+* GeometricComplex where
  toFun := ofComplex
  invFun := toComplex
  left_inv := toComplex_ofComplex
  right_inv := ofComplex_toComplex
  map_mul' := ofComplex_mul
  map_add' := ofComplex_add

@[simp, grind =]
theorem ofComplexRingEquiv_apply (z : ℂ) : ofComplexRingEquiv z = ofComplex z := rfl

@[simp, grind =]
theorem ofComplexRingEquiv_symm_apply (x : GeometricComplex) :
    ofComplexRingEquiv.symm x = x.toComplex := rfl

@[simp, grind =]
theorem toComplex_natCast (n : ℕ) : (n : GeometricComplex).toComplex = (n : ℂ) :=
  map_natCast ofComplexRingEquiv.symm.toRingHom n

@[simp, grind =]
theorem toComplex_intCast (z : ℤ) : (z : GeometricComplex).toComplex = (z : ℂ) :=
  map_intCast ofComplexRingEquiv.symm.toRingHom z

@[simp, grind =]
theorem toComplex_pow (x : GeometricComplex) (n : ℕ) : (x ^ n).toComplex = x.toComplex ^ n :=
  map_pow ofComplexRingEquiv.symm.toRingHom x n

/-- Canonical embedding of the geometric real field `ℝ(G)` into `ℂ(G)`. -/
@[expose] noncomputable def ofGeometricReal : GeometricReal →+* GeometricComplex where
  toFun r := ofComplex (GeometricReal.toReal r)
  map_one' := by simp
  map_mul' x y := by simp
  map_zero' := by simp
  map_add' x y := by simp

@[simp, grind =]
theorem toComplex_ofGeometricReal (r : GeometricReal) :
    (ofGeometricReal r).toComplex = (GeometricReal.toReal r : ℂ) := rfl

/-- Real scalar multiplication on `GeometricComplex`. -/
noncomputable instance : SMul ℝ GeometricComplex := ⟨fun r z ↦ ofComplex (r • z.toComplex)⟩

@[simp, grind =]
theorem toComplex_smul_real (r : ℝ) (z : GeometricComplex) :
    (r • z).toComplex = r • z.toComplex := rfl

/-- `GeometricReal`-scalar multiplication on `GeometricComplex`. -/
noncomputable instance : SMul GeometricReal GeometricComplex :=
  ⟨fun x z ↦ ofComplex (x.toReal • z.toComplex)⟩

@[simp, grind =]
theorem toComplex_smul_geometricReal (x : GeometricReal) (z : GeometricComplex) :
    (x • z).toComplex = x.toReal • z.toComplex := rfl

/-- `GeometricReal`-algebra structure on `GeometricComplex` via `ofGeometricReal`. -/
noncomputable instance : Algebra GeometricReal GeometricComplex where
  smul := (· • ·)
  algebraMap := ofGeometricReal
  commutes' _ _ := mul_comm _ _
  smul_def' x z := toComplex_injective (by simp [Complex.real_smul])

@[simp, grind =]
theorem algebraMap_geometricReal_apply (x : GeometricReal) :
    algebraMap GeometricReal GeometricComplex x = ofGeometricReal x := rfl

/-- `ℝ`-algebra structure on `GeometricComplex` via `r ↦ ofGeometricReal (GeometricReal.ofReal r)`.
-/
noncomputable instance : Algebra ℝ GeometricComplex where
  smul := (· • ·)
  algebraMap := ofGeometricReal.comp GeometricReal.expRingEquiv.toRingHom
  commutes' _ _ := mul_comm _ _
  smul_def' r z := toComplex_injective (by simp [Complex.real_smul])

@[simp, grind =]
theorem algebraMap_real_apply (r : ℝ) :
    algebraMap ℝ GeometricComplex r = ofGeometricReal (GeometricReal.ofReal r) := rfl

/-- Scalar tower compatibility `ℝ → GeometricReal → GeometricComplex`. -/
instance : IsScalarTower ℝ GeometricReal GeometricComplex where
  smul_assoc r x z := toComplex_injective (by simp [mul_smul])

/-- Geometric modulus $|x|^G = \exp(\|\log_G x\|) \in \mathbb{R}(G)$. -/
@[expose] noncomputable def gnorm (x : GeometricComplex) : GeometricReal :=
  GeometricReal.ofReal ‖x.toComplex‖

/-- Definitional formula for `GeometricComplex.gnorm`. -/
theorem gnorm_def (x : GeometricComplex) : gnorm x = GeometricReal.ofReal ‖x.toComplex‖ := rfl

@[simp, grind =]
theorem toReal_gnorm (x : GeometricComplex) : GeometricReal.toReal (gnorm x) = ‖x.toComplex‖ :=
  GeometricReal.toReal_ofReal _

@[simp, grind =]
theorem val_gnorm (x : GeometricComplex) : (gnorm x).val = Real.exp ‖x.toComplex‖ := rfl

/-- Lower bound `1 ≤ (gnorm x).val` in `ℝ`. -/
theorem one_le_val_gnorm (x : GeometricComplex) : 1 ≤ (gnorm x).val :=
  Real.one_le_exp (norm_nonneg _)

theorem gnorm_ge_zero (x : GeometricComplex) : (0 : GeometricReal) ≤ gnorm x :=
  one_le_val_gnorm x

@[simp, grind =]
theorem gnorm_zero : gnorm 0 = 0 := GeometricReal.toReal_injective (by simp)

@[simp, grind =]
theorem gnorm_one : gnorm 1 = 1 := GeometricReal.toReal_injective (by simp)

@[simp, grind =]
theorem gnorm_neg (x : GeometricComplex) : gnorm (-x) = gnorm x :=
  GeometricReal.toReal_injective (by simp)

theorem gnorm_eq_zero_iff {x : GeometricComplex} : gnorm x = 0 ↔ x = 0 := by
  rw [← GeometricReal.toReal_inj, toReal_gnorm, GeometricReal.toReal_zero, norm_eq_zero,
    ← toComplex_zero, toComplex_inj]

/-- Definiteness of `gnorm`: `(gnorm x).val = 1` iff `x = 0`. -/
theorem val_gnorm_eq_one_iff {x : GeometricComplex} : (gnorm x).val = 1 ↔ x = 0 := by
  rw [← gnorm_eq_zero_iff]
  exact ⟨fun h ↦ GeometricReal.ext h, fun h ↦ congrArg GeometricReal.val h⟩

/-- Unit-ball equivalence: `gnorm x ≤ 1` in `GeometricReal` iff `‖x.toComplex‖ ≤ 1` in `ℂ`. -/
theorem gnorm_le_one_iff {x : GeometricComplex} : gnorm x ≤ 1 ↔ ‖x.toComplex‖ ≤ 1 := by
  rw [← GeometricReal.toReal_le_toReal, toReal_gnorm, GeometricReal.toReal_one]

/-- Real unit-ball equivalence: `(gnorm x).val ≤ Real.exp 1` iff `‖x.toComplex‖ ≤ 1`. -/
theorem val_gnorm_le_exp_one_iff {x : GeometricComplex} :
    (gnorm x).val ≤ Real.exp 1 ↔ ‖x.toComplex‖ ≤ 1 := by
  rw [val_gnorm, Real.exp_le_exp]

/-- Triangle inequality for `gnorm` in `ℝ(G)`. -/
theorem gnorm_add_le (x y : GeometricComplex) : gnorm (x + y) ≤ gnorm x + gnorm y := by
  rw [← GeometricReal.toReal_le_toReal]
  simp only [toReal_gnorm, toComplex_add, GeometricReal.toReal_add]
  exact norm_add_le _ _

theorem gnorm_sub_le (x y : GeometricComplex) : gnorm (x - y) ≤ gnorm x + gnorm y := by
  simpa [sub_eq_add_neg, gnorm_neg] using gnorm_add_le x (-y)

/-- Multiplicativity of `gnorm` under geometric multiplication `⊙`. -/
theorem gnorm_mul (x y : GeometricComplex) : gnorm (x * y) = gnorm x * gnorm y :=
  GeometricReal.toReal_injective (by simp)

theorem gnorm_ofGeometricReal (r : GeometricReal) :
    gnorm (ofGeometricReal r) = GeometricReal.gabs r :=
  GeometricReal.toReal_injective (by simp)

theorem gnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → GeometricComplex) :
    gnorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, gnorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (gnorm_add_le _ _).trans (add_le_add_right ih _)

/-- Normed field structure on `GeometricComplex` induced from `ℂ` via `ofComplexRingEquiv.symm`
(`toComplex`), with `‖x‖ = ‖x.toComplex‖`, so that `gnorm x = GeometricReal.ofReal ‖x‖` and
`|x ⊖ y|^G → 1 ↔ dist x y → 0`. -/
noncomputable instance : NormedField GeometricComplex :=
  NormedField.induced GeometricComplex ℂ ofComplexRingEquiv.symm.toRingHom toComplex_injective

@[simp, grind =]
theorem norm_eq_norm_toComplex (x : GeometricComplex) : ‖x‖ = ‖x.toComplex‖ := rfl

@[simp, grind =]
theorem norm_ofComplex (z : ℂ) : ‖ofComplex z‖ = ‖z‖ := rfl

@[grind =]
theorem norm_ofGeometricReal (x : GeometricReal) : ‖ofGeometricReal x‖ = ‖x‖ := by
  rw [norm_eq_norm_toComplex, toComplex_ofGeometricReal, Complex.norm_real, Real.norm_eq_abs,
    GeometricReal.norm_eq_abs_toReal]

theorem dist_eq_dist_toComplex (x y : GeometricComplex) : dist x y = dist x.toComplex y.toComplex :=
  rfl

@[simp, grind =]
theorem dist_ofComplex (z w : ℂ) : dist (ofComplex z) (ofComplex w) = dist z w := rfl

/-- Densely normed field instance on `GeometricComplex`. -/
noncomputable instance : DenselyNormedField GeometricComplex where
  lt_norm_lt x y hx hxy :=
    let ⟨z, hz⟩ := DenselyNormedField.lt_norm_lt (α := ℂ) x y hx hxy
    ⟨ofComplex z, by simpa using hz⟩

/-- Normed `GeometricReal`-algebra structure on `GeometricComplex`. -/
noncomputable instance : NormedAlgebra GeometricReal GeometricComplex where
  norm_smul_le x z := by
    rw [norm_eq_norm_toComplex, toComplex_smul_geometricReal, norm_smul, Real.norm_eq_abs,
      ← GeometricReal.norm_eq_abs_toReal, norm_eq_norm_toComplex]

/-- Normed `ℝ`-algebra structure on `GeometricComplex`. -/
noncomputable instance : NormedAlgebra ℝ GeometricComplex where
  norm_smul_le r z := by
    rw [norm_eq_norm_toComplex, toComplex_smul_real, norm_smul, norm_eq_norm_toComplex]

/-- `toComplex : GeometricComplex → ℂ` is an isometry. -/
theorem isometry_toComplex : Isometry GeometricComplex.toComplex :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `ofComplex : ℂ → GeometricComplex` is an isometry. -/
theorem isometry_ofComplex : Isometry ofComplex :=
  Isometry.of_dist_eq fun _ _ ↦ rfl

/-- `GeometricComplex` is complete (isometric to `ℂ` via `toComplex`). -/
instance : CompleteSpace GeometricComplex :=
  (isometry_toComplex.isUniformInducing.completeSpace_congr equivComplex.symm.surjective).2
    inferInstance

/-- `toComplex : GeometricComplex → ℂ` is continuous. -/
theorem continuous_toComplex : Continuous toComplex :=
  isometry_toComplex.continuous

/-- `ofComplex : ℂ → GeometricComplex` is continuous. -/
theorem continuous_ofComplex : Continuous ofComplex :=
  isometry_ofComplex.continuous

/-- Homeomorphism `ℂ ≃ₜ GeometricComplex` given by `ofComplex` and `toComplex`. -/
@[expose] noncomputable def expComplexHomeo : ℂ ≃ₜ GeometricComplex where
  toEquiv := equivComplex
  continuous_toFun := continuous_ofComplex
  continuous_invFun := continuous_toComplex

@[simp, grind =]
theorem expComplexHomeo_apply (z : ℂ) : expComplexHomeo z = ofComplex z := rfl

@[simp, grind =]
theorem expComplexHomeo_symm_apply (z : GeometricComplex) :
    expComplexHomeo.symm z = z.toComplex := rfl

/-- Geometric complex absolute value `|z|_G = exp ‖z‖` in `ℝ`. -/
@[expose] noncomputable def geomAbs (z : GeometricComplex) : ℝ := Real.exp ‖z‖

theorem geomAbs_def (z : GeometricComplex) : z.geomAbs = Real.exp ‖z‖ := rfl

theorem geomAbs_eq_val_gnorm (z : GeometricComplex) : z.geomAbs = (gnorm z).val := rfl

/-- Every geometric complex absolute value satisfies `1 ≤ |z|_G`. -/
theorem one_le_geomAbs (z : GeometricComplex) : 1 ≤ z.geomAbs := by
  rw [geomAbs_def]
  exact Real.one_le_exp (norm_nonneg z)

/-- Positivity of the geometric complex absolute value `0 < |z|_G`. -/
theorem geomAbs_pos (z : GeometricComplex) : 0 < z.geomAbs :=
  zero_lt_one.trans_le (one_le_geomAbs z)

@[simp] theorem geomAbs_zero : (0 : GeometricComplex).geomAbs = 1 := by simp [geomAbs_def]

@[simp] theorem geomAbs_neg (z : GeometricComplex) : (-z).geomAbs = z.geomAbs := by
  simp [geomAbs_def]

/-- Geometric triangle inequality `|z ⊕ w|_G ≤ |z|_G * |w|_G` on `GeometricComplex`. -/
theorem geomAbs_add_le (z w : GeometricComplex) : (z + w).geomAbs ≤ z.geomAbs * w.geomAbs := by
  rw [geomAbs_def, geomAbs_def, geomAbs_def, ← Real.exp_add]
  exact Real.exp_le_exp.2 (norm_add_le z w)

@[simp] theorem geomAbs_ofComplex (z : ℂ) : (ofComplex z).geomAbs = Real.exp ‖z‖ := by
  simp [geomAbs_def]

/-- Geometric limit equivalence: $|x_i \ominus L|^G \to 1$ in $\mathbb{R}$ if and only if
$x_i \to L$ in `GeometricComplex` (equivalently `x_i.toComplex → L.toComplex` in `ℂ`). -/
theorem tendsto_val_gnorm_sub_one_iff {ι : Type*} {F : Filter ι} {x : ι → GeometricComplex}
    {L : GeometricComplex} :
    Tendsto (fun i ↦ (gnorm (x i - L)).val) F (𝓝 1) ↔ Tendsto x F (𝓝 L) := by
  constructor
  · intro h
    have hlog : Tendsto (fun i ↦ Real.log (gnorm (x i - L)).val) F (𝓝 (Real.log 1)) :=
      (Real.continuousAt_log one_ne_zero).tendsto.comp h
    simp only [val_gnorm, Real.log_exp, Real.log_one] at hlog
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.1 hlog ε hε] with i hi
    rw [dist_eq_norm, norm_eq_norm_toComplex]
    simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hi
  · intro h
    have hdist : Tendsto (fun i ↦ dist (x i) L) F (𝓝 0) :=
      tendsto_iff_dist_tendsto_zero.1 h
    have hexp := (Real.continuous_exp.tendsto 0).comp hdist
    simpa [Function.comp_def, val_gnorm, dist_eq_norm, norm_eq_norm_toComplex, Real.exp_zero]
      using hexp

/-- Continuity equivalence: `x i → L` in `GeometricComplex` iff `(x i).toComplex → L.toComplex`. -/
theorem tendsto_iff_toComplex {ι : Type*} {F : Filter ι} {x : ι → GeometricComplex}
    {L : GeometricComplex} :
    Tendsto x F (𝓝 L) ↔ Tendsto (fun i ↦ (x i).toComplex) F (𝓝 L.toComplex) := by
  constructor
  · intro h
    exact (continuous_toComplex.tendsto L).comp h
  · intro h
    have hcomp := (continuous_ofComplex.tendsto L.toComplex).comp h
    simpa [Function.comp_def] using hcomp

end GeometricComplex

end GeometricCalculus

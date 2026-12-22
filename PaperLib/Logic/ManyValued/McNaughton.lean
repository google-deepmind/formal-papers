module

public import PaperLib.Logic.NonClassical.MVAlgebra
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.UnitInterval

import Mathlib.Algebra.Order.Pi
import Mathlib.Topology.Order.ProjIcc

/-!
# Piecewise-Linear McNaughton Functions, MV-Algebra Structure, and Rational Polyhedra

This module formalizes integer-coefficient affine linear forms on the $n$-dimensional real unit
cube, their unit-interval truncations, piecewise-linear McNaughton functions with explicit finite
constituent sets, the MV-algebra of bundled McNaughton functions equipped with coordinate
projections and point-evaluation MV-homomorphisms, and finite decompositions of the unit cube and
zero loci into compact rational convex polyhedra.

## Main declarations

- `McNaughton.unitCube`, `McNaughton.IntAffineForm`, `McNaughton.IntAffineForm.evalReal`,
  `McNaughton.IntAffineForm.evalGroup`, `McNaughton.IntAffineForm.sharp`: the $n$-dimensional unit
  cube, integer affine linear forms, real and additive-group evaluations, and unit-interval
  truncation.
- `McNaughton.IsMcNaughtonWithConstituents`, `McNaughton.IsMcNaughtonFunction`,
  `McNaughton.IsMcNaughtonWithConstituents.sharp`, `McNaughton.IsMcNaughtonFunction.neg`,
  `McNaughton.IsMcNaughtonFunction.lukAdd`, `McNaughton.IsMcNaughtonFunction.sup`,
  `McNaughton.IsMcNaughtonFunction.inf`: McNaughton functions on the unit cube and closure under
  Łukasiewicz connectives.
- `McNaughton.McNaughtonFun`, `McNaughton.McNaughtonFun.instMVAlgebra`,
  `McNaughton.McNaughtonFun.ofSharp`, `McNaughton.McNaughtonFun.proj`,
  `McNaughton.McNaughtonFun.evalMVHom`: bundled McNaughton functions on `[0, 1]^n`, their pointwise
  MV-algebra structure, coordinate projections, and point-evaluation MV-homomorphisms.
- `McNaughton.PolyhedronOfForms`, `McNaughton.cubeZeroLocus`,
  `McNaughton.IsMcNaughtonWithConstituents.orderingCellForms`,
  `McNaughton.IsMcNaughtonWithConstituents.exists_polyhedral_cover`,
  `McNaughton.IsMcNaughtonWithConstituents.exists_polyhedral_cover_of_cubeZeroLocus`: rational
  convex polyhedra cut out by integer affine forms, polyhedral linearity cell covers, and
  polyhedral zero-locus decompositions.

## References

* R. McNaughton (1951), A theorem about infinite-valued sentential logics, J. Symbolic Logic
  16(1), 1-13 — missing foundational definition of McNaughton functions in docstring and
  annotations.
* R. L. O. Cignoli, I. M. L. D'Ottaviano, and D. Mundici (2000), Algebraic Foundations of
  Many-Valued Reasoning, Kluwer — missing standard textbook reference for McNaughton functions,
  Gamma/group evaluation, and rational polyhedral zero loci.
* D. Mundici (1994), A constructive proof of McNaughton's theorem in infinite-valued logic, J.
  Symbolic Logic 59(2), 596-602 — missing classical reference for polyhedral linearity cell
  decompositions.
-/

@[expose] public section

namespace McNaughton

/-! ### Part 1: Integer Affine Forms and McNaughton Predicates -/

section IntAffineForms

/-- The $n$-dimensional unit cube `{x : Fin n → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1}`. -/
def unitCube (n : ℕ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1}

/-- Definitional unfolding of `unitCube`. -/
theorem unitCube_def (n : ℕ) :
    unitCube n = {x : Fin n → ℝ | ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1} := rfl

/-- Membership characterization for `unitCube n`. -/
@[simp, grind =] theorem mem_unitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i : Fin n, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl

/-- The $n$-dimensional unit cube `unitCube n` coincides with the closed order interval
`Set.Icc (0 : Fin n → ℝ) 1`. -/
theorem unitCube_eq_Icc (n : ℕ) : unitCube n = Set.Icc (0 : Fin n → ℝ) 1 := by
  ext x; simp [Set.mem_Icc, Pi.le_def, forall_and]

/-- The $n$-dimensional unit cube `unitCube n` is closed in `Fin n → ℝ`. -/
theorem isClosed_unitCube (n : ℕ) : IsClosed (unitCube n) := unitCube_eq_Icc n ▸ isClosed_Icc

/-- The $n$-dimensional unit cube `unitCube n` is compact in `Fin n → ℝ`. -/
theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := unitCube_eq_Icc n ▸ isCompact_Icc

/-- The $n$-dimensional unit cube `unitCube n` is convex over `ℝ`. -/
theorem convex_unitCube (n : ℕ) : Convex ℝ (unitCube n) := unitCube_eq_Icc n ▸ convex_Icc 0 1

/-- An $n$-variable integer-coefficient affine linear form $s_0 + \sum_{i=0}^{n-1} s_i x_i$. -/
@[ext]
structure IntAffineForm (n : ℕ) : Type where
  /-- Constant integer offset $s_0 \in \mathbb{Z}$. -/
  const : ℤ
  /-- Integer coefficient vector $s : \mathrm{Fin}\,n \to \mathbb{Z}$. -/
  coeffs : Fin n → ℤ

namespace IntAffineForm

variable {n : ℕ}

/-- Decidable equality on `IntAffineForm n`. -/
instance instDecidableEq : DecidableEq (IntAffineForm n) :=
  fun h₁ h₂ ↦ decidable_of_iff (h₁.const = h₂.const ∧ h₁.coeffs = h₂.coeffs)
    ⟨fun ⟨hc, hcf⟩ ↦ IntAffineForm.ext hc hcf,
      fun h ↦ ⟨congrArg const h, congrArg coeffs h⟩⟩

/-- Constant integer affine form $x \mapsto c$. -/
def constForm (c : ℤ) : IntAffineForm n := ⟨c, 0⟩

/-- Definitional unfolding of `constForm`. -/
theorem constForm_def (c : ℤ) : (constForm c : IntAffineForm n) = ⟨c, 0⟩ := rfl

/-- Constant term of `constForm c`. -/
@[simp, grind =] theorem constForm_const (c : ℤ) :
    (constForm c : IntAffineForm n).const = c := rfl

/-- Linear coefficient vector of `constForm c`. -/
@[simp, grind =] theorem constForm_coeffs (c : ℤ) : (constForm c : IntAffineForm n).coeffs = 0 :=
  rfl

/-- Zero integer affine form $0$. -/
def zero : IntAffineForm n := constForm 0

/-- Definitional unfolding of `IntAffineForm.zero`. -/
theorem zero_def : (zero : IntAffineForm n) = constForm 0 := rfl

/-- Constant term of `IntAffineForm.zero`. -/
@[simp, grind =] theorem zero_const : (zero : IntAffineForm n).const = 0 := rfl

/-- Linear coefficient vector of `IntAffineForm.zero`. -/
@[simp, grind =] theorem zero_coeffs : (zero : IntAffineForm n).coeffs = 0 := rfl

/-- Constant one integer affine form $1$. -/
def one : IntAffineForm n := constForm 1

/-- Definitional unfolding of `IntAffineForm.one`. -/
theorem one_def : (one : IntAffineForm n) = constForm 1 := rfl

/-- Constant term of `IntAffineForm.one`. -/
@[simp, grind =] theorem one_const : (one : IntAffineForm n).const = 1 := rfl

/-- Linear coefficient vector of `IntAffineForm.one`. -/
@[simp, grind =] theorem one_coeffs : (one : IntAffineForm n).coeffs = 0 := rfl

/-- `IntAffineForm n` is nontrivial, witnessed by `zero` and `one`. -/
instance instNontrivial : Nontrivial (IntAffineForm n) :=
  ⟨⟨zero, one, fun h ↦ zero_ne_one (congrArg const h)⟩⟩

/-- Coordinate projection integer affine form $x \mapsto x_i$. -/
def varForm (i : Fin n) : IntAffineForm n := ⟨0, Pi.single i 1⟩

/-- Definitional unfolding of `varForm`. -/
theorem varForm_def (i : Fin n) : varForm i = ⟨0, Pi.single i 1⟩ := rfl

/-- Constant term of `varForm i`. -/
@[simp, grind =] theorem varForm_const (i : Fin n) : (varForm i).const = 0 := rfl

/-- Linear coefficient vector of `varForm i`. -/
@[simp, grind =] theorem varForm_coeffs (i : Fin n) : (varForm i).coeffs = Pi.single i 1 := rfl

/-- Pointwise sum of two integer affine forms. -/
def add (h₁ h₂ : IntAffineForm n) : IntAffineForm n :=
  ⟨h₁.const + h₂.const, h₁.coeffs + h₂.coeffs⟩

/-- Definitional unfolding of `IntAffineForm.add`. -/
theorem add_def (h₁ h₂ : IntAffineForm n) :
    h₁.add h₂ = ⟨h₁.const + h₂.const, h₁.coeffs + h₂.coeffs⟩ := rfl

/-- Constant term of `h₁.add h₂`. -/
@[simp, grind =] theorem add_const (h₁ h₂ : IntAffineForm n) :
    (h₁.add h₂).const = h₁.const + h₂.const := rfl

/-- Linear coefficient vector of `h₁.add h₂`. -/
@[simp, grind =] theorem add_coeffs (h₁ h₂ : IntAffineForm n) :
    (h₁.add h₂).coeffs = h₁.coeffs + h₂.coeffs := rfl

/-- Pointwise negation of an integer affine form. -/
def neg (h : IntAffineForm n) : IntAffineForm n := ⟨-h.const, -h.coeffs⟩

/-- Definitional unfolding of `IntAffineForm.neg`. -/
theorem neg_def (h : IntAffineForm n) : h.neg = ⟨-h.const, -h.coeffs⟩ := rfl

/-- Constant term of `h.neg`. -/
@[simp, grind =] theorem neg_const (h : IntAffineForm n) : h.neg.const = -h.const := rfl

/-- Linear coefficient vector of `h.neg`. -/
@[simp, grind =] theorem neg_coeffs (h : IntAffineForm n) : h.neg.coeffs = -h.coeffs := rfl

/-- Pointwise difference of two integer affine forms. -/
def sub (h₁ h₂ : IntAffineForm n) : IntAffineForm n :=
  ⟨h₁.const - h₂.const, h₁.coeffs - h₂.coeffs⟩

/-- Definitional unfolding of `IntAffineForm.sub`. -/
theorem sub_def (h₁ h₂ : IntAffineForm n) :
    h₁.sub h₂ = ⟨h₁.const - h₂.const, h₁.coeffs - h₂.coeffs⟩ := rfl

/-- Constant term of `h₁.sub h₂`. -/
@[simp, grind =] theorem sub_const (h₁ h₂ : IntAffineForm n) :
    (h₁.sub h₂).const = h₁.const - h₂.const := rfl

/-- Linear coefficient vector of `h₁.sub h₂`. -/
@[simp, grind =] theorem sub_coeffs (h₁ h₂ : IntAffineForm n) :
    (h₁.sub h₂).coeffs = h₁.coeffs - h₂.coeffs := rfl

/-- Formal complement $1 - h$ of an integer affine form. -/
def oneSub (h : IntAffineForm n) : IntAffineForm n := ⟨1 - h.const, -h.coeffs⟩

/-- Definitional unfolding of `IntAffineForm.oneSub`. -/
theorem oneSub_def (h : IntAffineForm n) : h.oneSub = ⟨1 - h.const, -h.coeffs⟩ := rfl

/-- Constant term of `h.oneSub`. -/
@[simp, grind =] theorem oneSub_const (h : IntAffineForm n) : h.oneSub.const = 1 - h.const := rfl

/-- Linear coefficient vector of `h.oneSub`. -/
@[simp, grind =] theorem oneSub_coeffs (h : IntAffineForm n) : h.oneSub.coeffs = -h.coeffs := rfl

/-- Integer scalar multiple $k \cdot h$ of an integer affine form. -/
def zsmul (k : ℤ) (h : IntAffineForm n) : IntAffineForm n :=
  ⟨k * h.const, fun i ↦ k * h.coeffs i⟩

/-- Definitional unfolding of `IntAffineForm.zsmul`. -/
theorem zsmul_def (k : ℤ) (h : IntAffineForm n) :
    h.zsmul k = ⟨k * h.const, fun i ↦ k * h.coeffs i⟩ := rfl

/-- Constant term of `h.zsmul k`. -/
@[simp, grind =] theorem zsmul_const (k : ℤ) (h : IntAffineForm n) :
    (h.zsmul k).const = k * h.const := rfl

/-- Coordinate `i` of the linear coefficient vector of `h.zsmul k`. -/
@[simp, grind =] theorem zsmul_coeffs (k : ℤ) (h : IntAffineForm n) (i : Fin n) :
    (h.zsmul k).coeffs i = k * h.coeffs i := rfl

/-- Real evaluation $h_{\mathbb{R}}(x) = s_0 + \sum_{i=0}^{n-1} s_i x_i$ on `Fin n → ℝ`. -/
def evalReal (h : IntAffineForm n) (x : Fin n → ℝ) : ℝ :=
  (h.const : ℝ) + ∑ i : Fin n, (h.coeffs i : ℝ) * x i

/-- Definitional unfolding of `IntAffineForm.evalReal`. -/
theorem evalReal_def (h : IntAffineForm n) (x : Fin n → ℝ) :
    h.evalReal x = (h.const : ℝ) + ∑ i : Fin n, (h.coeffs i : ℝ) * x i := rfl

/-- Evaluation $h_{G, u}(a) = s_0 \cdot u + \sum_{i=0}^{n-1} s_i \cdot a_i$ in an additive
commutative group `G` at a distinguished element `u : G`. -/
def evalGroup {G : Type*} [AddCommGroup G] (h : IntAffineForm n) (u : G) (a : Fin n → G) : G :=
  h.const • u + ∑ i : Fin n, h.coeffs i • a i

/-- Definitional unfolding of `IntAffineForm.evalGroup`. -/
theorem evalGroup_def {G : Type*} [AddCommGroup G] (h : IntAffineForm n) (u : G)
    (a : Fin n → G) :
    h.evalGroup u a = h.const • u + ∑ i : Fin n, h.coeffs i • a i := rfl

/-- Real evaluation `evalReal` coincides with `evalGroup` in `ℝ` at the unit `1 : ℝ`. -/
theorem evalReal_eq_evalGroup (h : IntAffineForm n) (x : Fin n → ℝ) :
    h.evalReal x = h.evalGroup (1 : ℝ) x := by simp [evalReal_def, evalGroup_def, zsmul_eq_mul]

section EvalGroup
variable {G : Type*} [AddCommGroup G]

/-- Additive-group evaluation of `constForm c` equals `c • u`. -/
@[simp, grind =] theorem evalGroup_constForm (c : ℤ) (u : G) (a : Fin n → G) :
    (constForm c : IntAffineForm n).evalGroup u a = c • u := by simp [evalGroup_def]

/-- Additive-group evaluation of `IntAffineForm.zero` equals `0`. -/
@[simp, grind =] theorem evalGroup_zero (u : G) (a : Fin n → G) :
    (zero : IntAffineForm n).evalGroup u a = 0 := by simp [zero_def]

/-- Additive-group evaluation of `IntAffineForm.one` equals `u`. -/
@[simp, grind =] theorem evalGroup_one (u : G) (a : Fin n → G) :
    (one : IntAffineForm n).evalGroup u a = u := by simp [one_def]

/-- Additive-group evaluation of `varForm i` extracts coordinate `a i`. -/
@[simp, grind =] theorem evalGroup_varForm (i : Fin n) (u : G) (a : Fin n → G) :
    (varForm i).evalGroup u a = a i := by simp [evalGroup_def, Pi.single_apply]

/-- Additive-group evaluation preserves sums of integer affine forms. -/
@[simp, grind =] theorem evalGroup_add (h₁ h₂ : IntAffineForm n) (u : G) (a : Fin n → G) :
    (h₁.add h₂).evalGroup u a = h₁.evalGroup u a + h₂.evalGroup u a := by
  simp only [evalGroup_def, add_const, add_coeffs, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  abel

/-- Additive-group evaluation preserves negation of integer affine forms. -/
@[simp, grind =] theorem evalGroup_neg (h : IntAffineForm n) (u : G) (a : Fin n → G) :
    h.neg.evalGroup u a = -h.evalGroup u a := by
  simp only [evalGroup_def, neg_const, neg_coeffs, Pi.neg_apply, neg_smul, Finset.sum_neg_distrib]
  abel

/-- Additive-group evaluation preserves differences of integer affine forms. -/
@[simp, grind =] theorem evalGroup_sub (h₁ h₂ : IntAffineForm n) (u : G) (a : Fin n → G) :
    (h₁.sub h₂).evalGroup u a = h₁.evalGroup u a - h₂.evalGroup u a := by
  simp only [evalGroup_def, sub_const, sub_coeffs, Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
  abel

/-- Additive-group evaluation of `h.oneSub` equals `u - h.evalGroup u a`. -/
@[simp, grind =] theorem evalGroup_oneSub (h : IntAffineForm n) (u : G) (a : Fin n → G) :
    h.oneSub.evalGroup u a = u - h.evalGroup u a := by
  simp only [evalGroup_def, oneSub_const, oneSub_coeffs, Pi.neg_apply, sub_smul, one_smul,
    neg_smul, Finset.sum_neg_distrib]
  abel

/-- Additive-group evaluation preserves integer scalar multiples of affine forms. -/
@[simp, grind =] theorem evalGroup_zsmul (k : ℤ) (h : IntAffineForm n) (u : G) (a : Fin n → G) :
    (h.zsmul k).evalGroup u a = k • h.evalGroup u a := by
  simp only [evalGroup_def, zsmul_const, zsmul_coeffs, mul_smul, smul_add, ← Finset.smul_sum]

end EvalGroup

/-- Real evaluation of `constForm c` equals `(c : ℝ)`. -/
@[simp, grind =] theorem evalReal_constForm (c : ℤ) (x : Fin n → ℝ) :
    (constForm c : IntAffineForm n).evalReal x = c := by simp [evalReal_eq_evalGroup]

/-- Real evaluation of `IntAffineForm.zero` equals `0`. -/
@[simp, grind =] theorem evalReal_zero (x : Fin n → ℝ) :
    (zero : IntAffineForm n).evalReal x = 0 := by simp [evalReal_eq_evalGroup]

/-- Real evaluation of `IntAffineForm.one` equals `1`. -/
@[simp, grind =] theorem evalReal_one (x : Fin n → ℝ) :
    (one : IntAffineForm n).evalReal x = 1 := by simp [evalReal_eq_evalGroup]

/-- Real evaluation of `varForm i` extracts coordinate `x i`. -/
@[simp, grind =] theorem evalReal_varForm (i : Fin n) (x : Fin n → ℝ) :
    (varForm i).evalReal x = x i := by simp [evalReal_eq_evalGroup]

/-- Real evaluation preserves sums of integer affine forms. -/
@[simp, grind =] theorem evalReal_add (h₁ h₂ : IntAffineForm n) (x : Fin n → ℝ) :
    (h₁.add h₂).evalReal x = h₁.evalReal x + h₂.evalReal x := by
  simp [evalReal_eq_evalGroup]

/-- Real evaluation preserves negation of integer affine forms. -/
@[simp, grind =] theorem evalReal_neg (h : IntAffineForm n) (x : Fin n → ℝ) :
    h.neg.evalReal x = -h.evalReal x := by simp [evalReal_eq_evalGroup]

/-- Real evaluation preserves differences of integer affine forms. -/
@[simp, grind =] theorem evalReal_sub (h₁ h₂ : IntAffineForm n) (x : Fin n → ℝ) :
    (h₁.sub h₂).evalReal x = h₁.evalReal x - h₂.evalReal x := by
  simp [evalReal_eq_evalGroup]

/-- Real evaluation of `h.oneSub` equals `1 - h.evalReal x`. -/
@[simp, grind =] theorem evalReal_oneSub (h : IntAffineForm n) (x : Fin n → ℝ) :
    h.oneSub.evalReal x = 1 - h.evalReal x := by simp [evalReal_eq_evalGroup]

/-- Real evaluation preserves integer scalar multiples of affine forms. -/
@[simp, grind =] theorem evalReal_zsmul (k : ℤ) (h : IntAffineForm n) (x : Fin n → ℝ) :
    (h.zsmul k).evalReal x = (k : ℝ) * h.evalReal x := by
  simp [evalReal_eq_evalGroup, zsmul_eq_mul]

/-- Real evaluation `evalReal` of any integer affine form is continuous on `Fin n → ℝ`. -/
@[fun_prop] theorem continuous_evalReal (h : IntAffineForm n) : Continuous h.evalReal :=
  continuous_const.add
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply i))

/-- Real evaluation `evalReal` preserves affine combinations `a • x + b • y` when `a + b = 1`. -/
theorem evalReal_affine_combination (h : IntAffineForm n) (x y : Fin n → ℝ)
    {a b : ℝ} (hab : a + b = 1) :
    h.evalReal (a • x + b • y) = a * h.evalReal x + b * h.evalReal y := by
  simp only [evalReal_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : ∑ i : Fin n, (h.coeffs i : ℝ) * (a * x i + b * y i) =
      a * ∑ i : Fin n, (h.coeffs i : ℝ) * x i +
        b * ∑ i : Fin n, (h.coeffs i : ℝ) * y i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; linear_combination -(h.const : ℝ) * hab

/-- Unit-interval truncation $h^\sharp(x) = \max(0, \min(1, h_{\mathbb{R}}(x)))$. -/
def sharp (h : IntAffineForm n) (x : Fin n → ℝ) : ℝ := max 0 (min 1 (h.evalReal x))

/-- Definitional unfolding of `IntAffineForm.sharp`. -/
theorem sharp_def (h : IntAffineForm n) :
    h.sharp = fun x ↦ max 0 (min 1 (h.evalReal x)) := rfl

/-- Evaluation formula for `IntAffineForm.sharp`. -/
@[simp, grind =] theorem sharp_apply (h : IntAffineForm n) (x : Fin n → ℝ) :
    h.sharp x = max 0 (min 1 (h.evalReal x)) := rfl

end IntAffineForm

variable {n : ℕ}

/-- A function `τ : (Fin n → ℝ) → ℝ` is a McNaughton function on `unitCube n` with
constituents in `H` if `τ` is continuous on `unitCube n`, maps `unitCube n` into `[0, 1]`, and
at every point of `unitCube n` agrees with `h.evalReal` for some `h ∈ H`. -/
def IsMcNaughtonWithConstituents (H : Finset (IntAffineForm n))
    (τ : (Fin n → ℝ) → ℝ) : Prop :=
  ContinuousOn τ (unitCube n) ∧
    (∀ x ∈ unitCube n, 0 ≤ τ x ∧ τ x ≤ 1) ∧
    ∀ x ∈ unitCube n, ∃ h ∈ H, τ x = h.evalReal x

/-- Definitional unfolding of `IsMcNaughtonWithConstituents`. -/
@[simp, grind =] theorem isMcNaughtonWithConstituents_iff {H : Finset (IntAffineForm n)}
    {τ : (Fin n → ℝ) → ℝ} :
    IsMcNaughtonWithConstituents H τ ↔
      ContinuousOn τ (unitCube n) ∧
        (∀ x ∈ unitCube n, 0 ≤ τ x ∧ τ x ≤ 1) ∧
        ∀ x ∈ unitCube n, ∃ h ∈ H, τ x = h.evalReal x := Iff.rfl

/-- A function `τ : (Fin n → ℝ) → ℝ` is a McNaughton function on `unitCube n` if it admits a
finite set of integer affine constituents. -/
def IsMcNaughtonFunction (n : ℕ) (τ : (Fin n → ℝ) → ℝ) : Prop :=
  ∃ H : Finset (IntAffineForm n), IsMcNaughtonWithConstituents H τ

/-- Definitional unfolding of `IsMcNaughtonFunction`. -/
@[simp, grind =] theorem isMcNaughtonFunction_iff {τ : (Fin n → ℝ) → ℝ} :
    IsMcNaughtonFunction n τ ↔
      ∃ H : Finset (IntAffineForm n), IsMcNaughtonWithConstituents H τ :=
  Iff.rfl

/-- For every `h : IntAffineForm n`, its unit-interval truncation `h.sharp` is a McNaughton
function with constituents `{0, 1, h}`. -/
theorem IsMcNaughtonWithConstituents.sharp (h : IntAffineForm n) :
    IsMcNaughtonWithConstituents {IntAffineForm.zero, IntAffineForm.one, h} h.sharp := by
  refine ⟨(continuous_const.max (continuous_const.min h.continuous_evalReal)).continuousOn,
    fun x _ ↦ ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩, fun x _ ↦ ?_⟩
  rcases le_total (h.evalReal x) 0 with hr0 | hr0
  · refine ⟨IntAffineForm.zero, by simp, ?_⟩
    simp [min_eq_right (hr0.trans zero_le_one), max_eq_left hr0]
  · rcases le_total (h.evalReal x) 1 with hr1 | hr1
    · refine ⟨h, by simp, ?_⟩
      simp [min_eq_right hr1, max_eq_right hr0]
    · refine ⟨IntAffineForm.one, by simp, ?_⟩
      simp [min_eq_left hr1]

/-- Non-vacuity witness: there exists a McNaughton function on `Fin 1 → ℝ`. -/
theorem exists_isMcNaughtonFunction :
    ∃ (n : ℕ) (τ : (Fin n → ℝ) → ℝ), IsMcNaughtonFunction n τ :=
  ⟨1, (IntAffineForm.varForm 0).sharp,
    ⟨_, IsMcNaughtonWithConstituents.sharp (IntAffineForm.varForm 0)⟩⟩

/-- Non-tautology witness: there exists a function on `Fin 1 → ℝ` that is not a McNaughton
function. -/
theorem exists_not_isMcNaughtonFunction :
    ∃ (n : ℕ) (τ : (Fin n → ℝ) → ℝ), ¬ IsMcNaughtonFunction n τ :=
  ⟨1, fun _ ↦ 2, fun ⟨_, _, hb, _⟩ ↦ by
    linarith [(hb 0 (fun _ ↦ ⟨le_rfl, zero_le_one⟩)).2]⟩

/-- Closure of McNaughton functions under Łukasiewicz negation `x ↦ 1 - τ x`. -/
theorem IsMcNaughtonFunction.neg {τ : (Fin n → ℝ) → ℝ} (hτ : IsMcNaughtonFunction n τ) :
    IsMcNaughtonFunction n (fun x ↦ 1 - τ x) := by
  rcases hτ with ⟨H, hc, hb, he⟩
  refine ⟨H.image IntAffineForm.oneSub, continuousOn_const.sub hc,
    fun x hx ↦ ⟨by linarith [(hb x hx).2], by linarith [(hb x hx).1]⟩, fun x hx ↦ ?_⟩
  rcases he x hx with ⟨h, hh, hxeq⟩
  exact ⟨h.oneSub, Finset.mem_image_of_mem _ hh, by simp [hxeq]⟩

/-- Closure of McNaughton functions under Łukasiewicz truncated addition
`x ↦ min 1 (τ₁ x + τ₂ x)`. -/
theorem IsMcNaughtonFunction.lukAdd {τ₁ τ₂ : (Fin n → ℝ) → ℝ}
    (hτ₁ : IsMcNaughtonFunction n τ₁) (hτ₂ : IsMcNaughtonFunction n τ₂) :
    IsMcNaughtonFunction n (fun x ↦ min 1 (τ₁ x + τ₂ x)) := by
  rcases hτ₁ with ⟨H₁, hc₁, hb₁, he₁⟩
  rcases hτ₂ with ⟨H₂, hc₂, hb₂, he₂⟩
  refine ⟨insert IntAffineForm.one ((H₁ ×ˢ H₂).image (fun p ↦ p.1.add p.2)),
    continuous_min.comp_continuousOn (continuousOn_const.prodMk (hc₁.add hc₂)),
    fun x hx ↦
      ⟨le_min zero_le_one (add_nonneg (hb₁ x hx).1 (hb₂ x hx).1), min_le_left 1 _⟩,
    fun x hx ↦ ?_⟩
  rcases he₁ x hx with ⟨h₁, hh₁, hx₁⟩
  rcases he₂ x hx with ⟨h₂, hh₂, hx₂⟩
  rcases le_total (τ₁ x + τ₂ x) 1 with hle | hle
  · refine ⟨h₁.add h₂, Finset.mem_insert_of_mem
      (Finset.mem_image.mpr
        ⟨(h₁, h₂), Finset.mem_product.mpr ⟨hh₁, hh₂⟩, rfl⟩), ?_⟩
    dsimp only; rw [min_eq_right hle, IntAffineForm.evalReal_add, hx₁, hx₂]
  · refine ⟨IntAffineForm.one, Finset.mem_insert_self _ _, ?_⟩
    dsimp only; rw [min_eq_left hle, IntAffineForm.evalReal_one]

/-- Closure of McNaughton functions under pointwise join `x ↦ max (τ₁ x) (τ₂ x)`. -/
theorem IsMcNaughtonFunction.sup {τ₁ τ₂ : (Fin n → ℝ) → ℝ}
    (hτ₁ : IsMcNaughtonFunction n τ₁) (hτ₂ : IsMcNaughtonFunction n τ₂) :
    IsMcNaughtonFunction n (fun x ↦ max (τ₁ x) (τ₂ x)) := by
  rcases hτ₁ with ⟨H₁, hc₁, hb₁, he₁⟩
  rcases hτ₂ with ⟨H₂, hc₂, hb₂, he₂⟩
  refine ⟨H₁ ∪ H₂, continuous_max.comp_continuousOn (hc₁.prodMk hc₂),
    fun x hx ↦ ⟨(hb₁ x hx).1.trans (le_max_left _ _), max_le (hb₁ x hx).2 (hb₂ x hx).2⟩,
    fun x hx ↦ ?_⟩
  rcases he₁ x hx with ⟨h₁, hh₁, hx₁⟩
  rcases he₂ x hx with ⟨h₂, hh₂, hx₂⟩
  rcases le_total (τ₁ x) (τ₂ x) with hle | hle
  · exact ⟨h₂, Finset.mem_union_right H₁ hh₂, (max_eq_right hle).trans hx₂⟩
  · exact ⟨h₁, Finset.mem_union_left H₂ hh₁, (max_eq_left hle).trans hx₁⟩

/-- Closure of McNaughton functions under pointwise meet `x ↦ min (τ₁ x) (τ₂ x)`. -/
theorem IsMcNaughtonFunction.inf {τ₁ τ₂ : (Fin n → ℝ) → ℝ}
    (hτ₁ : IsMcNaughtonFunction n τ₁) (hτ₂ : IsMcNaughtonFunction n τ₂) :
    IsMcNaughtonFunction n (fun x ↦ min (τ₁ x) (τ₂ x)) := by
  rcases hτ₁ with ⟨H₁, hc₁, hb₁, he₁⟩
  rcases hτ₂ with ⟨H₂, hc₂, hb₂, he₂⟩
  refine ⟨H₁ ∪ H₂, continuous_min.comp_continuousOn (hc₁.prodMk hc₂),
    fun x hx ↦ ⟨le_min (hb₁ x hx).1 (hb₂ x hx).1, (min_le_left _ _).trans (hb₁ x hx).2⟩,
    fun x hx ↦ ?_⟩
  rcases he₁ x hx with ⟨h₁, hh₁, hx₁⟩
  rcases he₂ x hx with ⟨h₂, hh₂, hx₂⟩
  rcases le_total (τ₁ x) (τ₂ x) with hle | hle
  · exact ⟨h₁, Finset.mem_union_left H₂ hh₁, (min_eq_left hle).trans hx₁⟩
  · exact ⟨h₂, Finset.mem_union_right H₁ hh₂, (min_eq_right hle).trans hx₂⟩

end IntAffineForms

/-! ### Part 2: Bundled McNaughton Functions and Their MV-Algebra Structure -/

/-- Bundled McNaughton functions on the $n$-dimensional unit cube `[0, 1]^n`. -/
structure McNaughtonFun (n : ℕ) where
  /-- Underlying truth-table evaluation on `[0, 1]^n`. -/
  toFun : (Fin n → unitInterval) → unitInterval
  /-- Existence of a McNaughton function on `ℝ^n` restricting to `toFun` on `unitCube n`. -/
  isMcNaughton' : ∃ τ : (Fin n → ℝ) → ℝ, IsMcNaughtonFunction n τ ∧
    ∀ x : Fin n → unitInterval, (toFun x : ℝ) = τ (fun i ↦ (x i : ℝ))

namespace McNaughtonFun

variable {n : ℕ}

/-- Function coercion for bundled McNaughton functions on `[0, 1]^n`. -/
instance instFunLike : FunLike (McNaughtonFun n) (Fin n → unitInterval) unitInterval where
  coe := McNaughtonFun.toFun
  coe_injective | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- Underlying function coercion equals `McNaughtonFun.toFun`. -/
@[simp] theorem toFun_eq_coe (f : McNaughtonFun n) : f.toFun = f := rfl

/-- Coercing a constructed `McNaughtonFun n` returns its underlying function. -/
@[simp] theorem coe_mk (f : (Fin n → unitInterval) → unitInterval) (hf) :
    ⇑(⟨f, hf⟩ : McNaughtonFun n) = f := rfl

/-- Extensionality for bundled McNaughton functions on `[0, 1]^n`. -/
@[ext] theorem ext {f g : McNaughtonFun n} (h : ∀ x, f x = g x) : f = g := DFunLike.ext f g h

/-- Bundled McNaughton function induced by the unit-interval truncation `h.sharp` of an integer
affine form `h : IntAffineForm n`. -/
def ofSharp (h : IntAffineForm n) : McNaughtonFun n where
  toFun x :=
    ⟨h.sharp (fun i ↦ (x i : ℝ)), le_max_left 0 _, max_le zero_le_one (min_le_left 1 _)⟩
  isMcNaughton' := ⟨h.sharp, ⟨_, IsMcNaughtonWithConstituents.sharp h⟩, fun _ ↦ rfl⟩

/-- Real value of `ofSharp h` at `x` equals `h.sharp` evaluated at the real coordinates of `x`. -/
@[simp, grind =] theorem coe_ofSharp_apply (h : IntAffineForm n) (x : Fin n → unitInterval) :
    ((ofSharp h x : unitInterval) : ℝ) = h.sharp (fun i ↦ (x i : ℝ)) := rfl

/-- Coordinate projection `π_i(x) = x_i` as a bundled McNaughton function on `[0, 1]^n`. -/
def proj (i : Fin n) : McNaughtonFun n where
  toFun x := x i
  isMcNaughton' := ⟨(IntAffineForm.varForm i).sharp,
    ⟨_, IsMcNaughtonWithConstituents.sharp (IntAffineForm.varForm i)⟩, fun x ↦ by
      rw [IntAffineForm.sharp_apply, IntAffineForm.evalReal_varForm,
        min_eq_right (x i).property.2, max_eq_right (x i).property.1]⟩

/-- Evaluation of the coordinate projection `proj i` at `x` equals `x i`. -/
@[simp, grind =] theorem proj_apply (i : Fin n) (x : Fin n → unitInterval) :
    proj i x = x i := rfl

/-- `McNaughtonFun n` is nontrivial, witnessed by the constant `0` and `1` McNaughton functions. -/
instance instNontrivial : Nontrivial (McNaughtonFun n) :=
  ⟨⟨ofSharp IntAffineForm.zero, ofSharp IntAffineForm.one, fun h ↦ by
    have h0 := congrArg (fun f : McNaughtonFun n ↦ ((f 0 : unitInterval) : ℝ)) h
    simp at h0⟩⟩

/-- Pointwise MV-algebra structure on bundled McNaughton functions `McNaughtonFun n`. -/
instance instMVAlgebra : MVAlgebra (McNaughtonFun n) where
  mvAdd f g :=
    { toFun := fun x ↦ MVAlgebra.mvAdd (f x) (g x)
      isMcNaughton' := by
        rcases f.isMcNaughton' with ⟨τ₁, hτ₁, h₁⟩
        rcases g.isMcNaughton' with ⟨τ₂, hτ₂, h₂⟩
        refine ⟨fun y ↦ min 1 (τ₁ y + τ₂ y), hτ₁.lukAdd hτ₂, fun x ↦ ?_⟩
        rw [toFun_eq_coe] at h₁ h₂
        rw [coe_mvAdd_icc, h₁ x, h₂ x, min_comm] }
  mvNeg f :=
    { toFun := fun x ↦ MVAlgebra.mvNeg (f x)
      isMcNaughton' := by
        rcases f.isMcNaughton' with ⟨τ, hτ, h⟩
        refine ⟨fun y ↦ 1 - τ y, hτ.neg, fun x ↦ ?_⟩
        rw [toFun_eq_coe] at h
        rw [coe_mvNeg_icc, h x] }
  mvZero :=
    { toFun := fun _ ↦ MVAlgebra.mvZero
      isMcNaughton' := ⟨IntAffineForm.zero.sharp,
        ⟨_, IsMcNaughtonWithConstituents.sharp IntAffineForm.zero⟩, fun _ ↦ by simp⟩ }
  mvAdd_assoc f g h := McNaughtonFun.ext fun x ↦ MVAlgebra.mvAdd_assoc (f x) (g x) (h x)
  mvAdd_comm f g := McNaughtonFun.ext fun x ↦ MVAlgebra.mvAdd_comm (f x) (g x)
  mvAdd_zero f := McNaughtonFun.ext fun x ↦ MVAlgebra.mvAdd_zero (f x)
  mvNeg_neg f := McNaughtonFun.ext fun x ↦ MVAlgebra.mvNeg_neg (f x)
  mvAdd_neg_zero f := McNaughtonFun.ext fun x ↦ MVAlgebra.mvAdd_neg_zero (f x)
  lukasiewicz f g := McNaughtonFun.ext fun x ↦ MVAlgebra.lukasiewicz (f x) (g x)

/-- Pointwise evaluation of the MV-algebra zero in `McNaughtonFun n`. -/
@[simp, grind =] theorem mvZero_apply (x : Fin n → unitInterval) :
    (MVAlgebra.mvZero : McNaughtonFun n) x = MVAlgebra.mvZero := rfl

/-- Pointwise evaluation of MV-algebra negation in `McNaughtonFun n`. -/
@[simp, grind =] theorem mvNeg_apply (f : McNaughtonFun n) (x : Fin n → unitInterval) :
    (MVAlgebra.mvNeg f) x = MVAlgebra.mvNeg (f x) := rfl

/-- Pointwise evaluation of MV-algebra addition in `McNaughtonFun n`. -/
@[simp, grind =] theorem mvAdd_apply (f g : McNaughtonFun n) (x : Fin n → unitInterval) :
    (MVAlgebra.mvAdd f g) x = MVAlgebra.mvAdd (f x) (g x) := rfl

/-- Pointwise evaluation of the MV-algebra unit `1` in `McNaughtonFun n`. -/
@[simp, grind =] theorem mvOne_apply (x : Fin n → unitInterval) :
    (MVAlgebra.mvOne : McNaughtonFun n) x = MVAlgebra.mvOne := rfl

/-- Pointwise evaluation of MV-algebra multiplication in `McNaughtonFun n`. -/
@[simp, grind =] theorem mvMul_apply (f g : McNaughtonFun n) (x : Fin n → unitInterval) :
    (MVAlgebra.mvMul f g) x = MVAlgebra.mvMul (f x) (g x) := rfl

/-- Pointwise evaluation of MV-algebra truncated subtraction in `McNaughtonFun n`. -/
@[simp, grind =] theorem mvSub_apply (f g : McNaughtonFun n) (x : Fin n → unitInterval) :
    (MVAlgebra.mvSub f g) x = MVAlgebra.mvSub (f x) (g x) := rfl

/-- Pointwise evaluation of MV-algebra implication in `McNaughtonFun n`. -/
@[simp, grind =] theorem mvImp_apply (f g : McNaughtonFun n) (x : Fin n → unitInterval) :
    (MVAlgebra.mvImp f g) x = MVAlgebra.mvImp (f x) (g x) := rfl

/-- Pointwise evaluation of the MV-algebra join in `McNaughtonFun n`. -/
@[simp, grind =] theorem mvSup_apply (f g : McNaughtonFun n) (x : Fin n → unitInterval) :
    (MVAlgebra.mvSup f g) x = MVAlgebra.mvSup (f x) (g x) := rfl

/-- Pointwise evaluation of the MV-algebra meet in `McNaughtonFun n`. -/
@[simp, grind =] theorem mvInf_apply (f g : McNaughtonFun n) (x : Fin n → unitInterval) :
    (MVAlgebra.mvInf f g) x = MVAlgebra.mvInf (f x) (g x) := rfl

/-- The natural MV-order on `McNaughtonFun n` coincides with pointwise comparison in `[0, 1]`. -/
@[simp, grind =] theorem mvLe_iff {f g : McNaughtonFun n} :
    MVAlgebra.mvLe f g ↔ ∀ x : Fin n → unitInterval, f x ≤ g x := by
  rw [MVAlgebra.mvLe_def, McNaughtonFun.ext_iff]
  simp only [mvAdd_apply, mvNeg_apply, mvOne_apply, ← MVAlgebra.mvLe_def, mvLe_icc_iff]

/-- Point evaluation `f ↦ f x` at `x : Fin n → unitInterval` as a bundled MV-homomorphism
from `McNaughtonFun n` into `unitInterval`. -/
def evalMVHom (x : Fin n → unitInterval) : MVHom (McNaughtonFun n) unitInterval where
  toFun f := f x
  map_mvZero' := rfl
  map_mvNeg' _ := rfl
  map_mvAdd' _ _ := rfl

/-- Applying the point-evaluation MV-homomorphism `evalMVHom x` to `f` yields `f x`. -/
@[simp, grind =] theorem evalMVHom_apply (x : Fin n → unitInterval) (f : McNaughtonFun n) :
    evalMVHom x f = f x := rfl

end McNaughtonFun

/-! ### Part 3: Rational Polyhedra, Linearity Cell Cover, and Zero-Locus Decomposition -/

section PolyhedralCellCover

variable {n : ℕ}

/-- The rational convex polyhedron `{x ∈ unitCube n | ∀ h ∈ S, h.evalReal x ≤ 0}` cut out in
`unitCube n` by a finite set `S` of integer affine linear forms. -/
def PolyhedronOfForms (S : Finset (IntAffineForm n)) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | x ∈ unitCube n ∧ ∀ h ∈ S, h.evalReal x ≤ 0}

/-- Definitional unfolding of `PolyhedronOfForms`. -/
theorem polyhedronOfForms_def (S : Finset (IntAffineForm n)) :
    PolyhedronOfForms S =
      {x : Fin n → ℝ | x ∈ unitCube n ∧ ∀ h ∈ S, h.evalReal x ≤ 0} := rfl

/-- Membership characterization for `PolyhedronOfForms S`. -/
@[simp, grind =] theorem mem_polyhedronOfForms_iff {S : Finset (IntAffineForm n)}
    {x : Fin n → ℝ} :
    x ∈ PolyhedronOfForms S ↔ x ∈ unitCube n ∧ ∀ h ∈ S, h.evalReal x ≤ 0 := Iff.rfl

/-- The zero locus `{x ∈ unitCube n | τ x = 0}` of `τ` inside `unitCube n`. -/
def cubeZeroLocus (n : ℕ) (τ : (Fin n → ℝ) → ℝ) : Set (Fin n → ℝ) :=
  {x : Fin n → ℝ | x ∈ unitCube n ∧ τ x = 0}

/-- Definitional unfolding of `cubeZeroLocus`. -/
theorem cubeZeroLocus_def (n : ℕ) (τ : (Fin n → ℝ) → ℝ) :
    cubeZeroLocus n τ = {x : Fin n → ℝ | x ∈ unitCube n ∧ τ x = 0} := rfl

/-- Membership characterization for `cubeZeroLocus n τ`. -/
@[simp, grind =] theorem mem_cubeZeroLocus_iff {τ : (Fin n → ℝ) → ℝ} {x : Fin n → ℝ} :
    x ∈ cubeZeroLocus n τ ↔ x ∈ unitCube n ∧ τ x = 0 := Iff.rfl

namespace PolyhedronOfForms

/-- Every rational polyhedron `PolyhedronOfForms S` is contained in `unitCube n`. -/
theorem subset_unitCube (S : Finset (IntAffineForm n)) : PolyhedronOfForms S ⊆ unitCube n :=
  fun _ hx ↦ hx.1

/-- Taking the union of two constraint sets intersects the corresponding rational polyhedra. -/
@[simp, grind =] theorem union (S₁ S₂ : Finset (IntAffineForm n)) :
    PolyhedronOfForms (S₁ ∪ S₂) = PolyhedronOfForms S₁ ∩ PolyhedronOfForms S₂ := by
  ext x; simp only [mem_polyhedronOfForms_iff, Finset.mem_union, Set.mem_inter_iff]
  exact ⟨fun ⟨hx, h⟩ ↦
      ⟨⟨hx, fun g hg ↦ h g (Or.inl hg)⟩, ⟨hx, fun g hg ↦ h g (Or.inr hg)⟩⟩,
    fun ⟨⟨hx, h₁⟩, ⟨_, h₂⟩⟩ ↦ ⟨hx, fun g hg ↦ hg.elim (h₁ g) (h₂ g)⟩⟩

/-- Every rational polyhedron `PolyhedronOfForms S` in `unitCube n` is closed. -/
theorem isClosed (S : Finset (IntAffineForm n)) : IsClosed (PolyhedronOfForms S) := by
  have h : PolyhedronOfForms S =
      unitCube n ∩ ⋂ g ∈ S, {x : Fin n → ℝ | g.evalReal x ≤ 0} := by ext x; simp
  rw [h]; exact (isClosed_unitCube n).inter
    (isClosed_biInter fun g _ ↦ isClosed_le g.continuous_evalReal continuous_const)

/-- Every rational polyhedron `PolyhedronOfForms S` in `unitCube n` is compact. -/
theorem isCompact (S : Finset (IntAffineForm n)) : IsCompact (PolyhedronOfForms S) :=
  (isCompact_unitCube n).of_isClosed_subset (isClosed S) (subset_unitCube S)

/-- Every rational polyhedron `PolyhedronOfForms S` in `unitCube n` is convex over `ℝ`. -/
theorem convex (S : Finset (IntAffineForm n)) : Convex ℝ (PolyhedronOfForms S) := by
  intro x hx y hy a b ha hb hab
  refine ⟨convex_unitCube n hx.1 hy.1 ha hb hab, fun g hg ↦ ?_⟩
  rw [g.evalReal_affine_combination x y hab]
  exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (hx.2 g hg))
    (mul_nonpos_of_nonneg_of_nonpos hb (hy.2 g hg))

end PolyhedronOfForms

namespace IsMcNaughtonWithConstituents

/-- Constraint set cutting out the ordering cell associated to a binary comparison choice
`B ⊆ H ×ˢ H`. -/
def orderingCellForms (H : Finset (IntAffineForm n))
    (B : Finset (IntAffineForm n × IntAffineForm n)) : Finset (IntAffineForm n) :=
  B.image (fun p ↦ p.1.sub p.2) ∪ ((H ×ˢ H) \ B).image (fun p ↦ p.2.sub p.1)

/-- Definitional unfolding of `orderingCellForms`. -/
theorem orderingCellForms_def (H : Finset (IntAffineForm n))
    (B : Finset (IntAffineForm n × IntAffineForm n)) :
    orderingCellForms H B =
      B.image (fun p ↦ p.1.sub p.2) ∪ ((H ×ˢ H) \ B).image (fun p ↦ p.2.sub p.1) := rfl

private lemma exists_orderingCellForms_mem (H : Finset (IntAffineForm n)) {x : Fin n → ℝ}
    (hx : x ∈ unitCube n) :
    ∃ B ∈ (H ×ˢ H).powerset, x ∈ PolyhedronOfForms (orderingCellForms H B) := by
  let B := (H ×ˢ H).filter (fun p ↦ (p.1.sub p.2).evalReal x ≤ 0)
  refine ⟨B, Finset.mem_powerset.mpr (Finset.filter_subset _ _), hx, fun g hg ↦ ?_⟩
  rw [orderingCellForms_def, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hg
  rcases hg with ⟨⟨h₁, h₂⟩, hp, rfl⟩ | ⟨⟨h₁, h₂⟩, hp, rfl⟩
  · exact (Finset.mem_filter.mp hp).2
  · rw [Finset.mem_sdiff, Finset.mem_filter, not_and] at hp
    have hnot := hp.2 hp.1; rw [IntAffineForm.evalReal_sub] at hnot ⊢; linarith

private lemma sign_consistent_on_orderingCellForms {H : Finset (IntAffineForm n)}
    {B : Finset (IntAffineForm n × IntAffineForm n)} {h₁ h₂ : IntAffineForm n}
    (hh₁ : h₁ ∈ H) (hh₂ : h₂ ∈ H) :
    (∀ x ∈ PolyhedronOfForms (orderingCellForms H B), h₁.evalReal x ≤ h₂.evalReal x) ∨
    (∀ x ∈ PolyhedronOfForms (orderingCellForms H B), h₂.evalReal x ≤ h₁.evalReal x) := by
  by_cases hmem : (h₁, h₂) ∈ B
  · refine Or.inl fun x hx ↦ sub_nonpos.mp (IntAffineForm.evalReal_sub h₁ h₂ x ▸ hx.2 _ ?_)
    rw [orderingCellForms_def]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(h₁, h₂), hmem, rfl⟩)
  · refine Or.inr fun x hx ↦ sub_nonpos.mp (IntAffineForm.evalReal_sub h₂ h₁ x ▸ hx.2 _ ?_)
    rw [orderingCellForms_def]
    refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(h₁, h₂), ?_, rfl⟩)
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_product.mpr ⟨hh₁, hh₂⟩, hmem⟩

private lemma eq_of_le_on_cell {P : Set (Fin n → ℝ)} {x y : Fin n → ℝ}
    (hx : x ∈ P) (hy : y ∈ P)
    {h₁ h₂ : IntAffineForm n} (hle : ∀ z ∈ P, h₁.evalReal z ≤ h₂.evalReal z)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (heq : a * h₁.evalReal x + b * h₁.evalReal y = a * h₂.evalReal x + b * h₂.evalReal y) :
    h₁.evalReal x = h₂.evalReal x ∧ h₁.evalReal y = h₂.evalReal y := by
  have hxle := hle x hx
  have hyle := hle y hy
  have hax := mul_le_mul_of_nonneg_left hxle ha.le
  have hby := mul_le_mul_of_nonneg_left hyle hb.le
  exact ⟨mul_left_cancel₀ ha.ne' (by linarith), mul_left_cancel₀ hb.ne' (by linarith)⟩

private lemma eq_at_endpoints_of_eq_at_midpoint {H : Finset (IntAffineForm n)}
    {τ : (Fin n → ℝ) → ℝ} (hτ : IsMcNaughtonWithConstituents H τ)
    {B : Finset (IntAffineForm n × IntAffineForm n)}
    {x y : Fin n → ℝ} (hx : x ∈ PolyhedronOfForms (orderingCellForms H B))
    (hy : y ∈ PolyhedronOfForms (orderingCellForms H B)) {h : IntAffineForm n} (hh : h ∈ H)
    (hmid : τ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) =
      h.evalReal ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y)) :
    τ x = h.evalReal x ∧ τ y = h.evalReal y := by
  let cl := Set.projIcc (0 : ℝ) 1 zero_le_one
  let seg (t : ℝ) : Fin n → ℝ := (1 - (cl t : ℝ)) • x + (cl t : ℝ) • y
  have hseg_cont : Continuous seg := by fun_prop
  have hseg_cell (t : ℝ) : seg t ∈ PolyhedronOfForms (orderingCellForms H B) :=
    PolyhedronOfForms.convex _ hx hy (sub_nonneg.mpr (cl t).property.2) (cl t).property.1
      (sub_add_cancel 1 (cl t : ℝ))
  have hseg_eval (g : IntAffineForm n) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      g.evalReal (seg t) = (1 - t) * g.evalReal x + t * g.evalReal y := by
    dsimp only [seg, cl]; rw [Set.projIcc_of_mem zero_le_one ht]
    exact g.evalReal_affine_combination x y (sub_add_cancel 1 t)
  let m := seg (1 / 2)
  have hm_Icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hm_eq : m = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y := by
    dsimp only [m, seg, cl]; rw [Set.projIcc_of_mem zero_le_one hm_Icc]; norm_num
  have h_same_or_disj : ∀ h' ∈ H,
      (h'.evalReal m = h.evalReal m →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, h'.evalReal (seg t) = h.evalReal (seg t)) ∧
      (h'.evalReal m ≠ h.evalReal m →
        ∀ t ∈ Set.Ioo (0 : ℝ) 1, h'.evalReal (seg t) ≠ h.evalReal (seg t)) := by
    intro h' hh'
    have hsign := sign_consistent_on_orderingCellForms hh' hh (B := B)
    refine ⟨fun heq t ht ↦ ?_, fun hne t ht heqt ↦ hne ?_⟩
    · rw [hseg_eval h' hm_Icc, hseg_eval h hm_Icc] at heq; rw [hseg_eval h' ht, hseg_eval h ht]
      rcases hsign with hle | hle
      · obtain ⟨hx_eq, hy_eq⟩ :=
          eq_of_le_on_cell hx hy hle (by norm_num) (by norm_num) heq
        rw [hx_eq, hy_eq]
      · obtain ⟨hx_eq, hy_eq⟩ :=
          eq_of_le_on_cell hx hy hle (by norm_num) (by norm_num) heq.symm
        rw [hx_eq, hy_eq]
    · rw [hseg_eval h' ⟨ht.1.le, ht.2.le⟩, hseg_eval h ⟨ht.1.le, ht.2.le⟩] at heqt
      rw [hseg_eval h' hm_Icc, hseg_eval h hm_Icc]
      rcases hsign with hle | hle
      · obtain ⟨hx_eq, hy_eq⟩ :=
          eq_of_le_on_cell hx hy hle (sub_pos.mpr ht.2) ht.1 heqt
        rw [hx_eq, hy_eq]
      · obtain ⟨hx_eq, hy_eq⟩ :=
          eq_of_le_on_cell hx hy hle (sub_pos.mpr ht.2) ht.1 heqt.symm
        rw [hx_eq, hy_eq]
  have hτ_seg : Continuous (τ ∘ seg) :=
    hτ.1.comp_continuous hseg_cont fun t ↦ (hseg_cell t).1
  let F₁ : Set ℝ := {t : ℝ | τ (seg t) = h.evalReal (seg t)}
  let H_diff := H.filter (fun h' ↦ h'.evalReal m ≠ h.evalReal m)
  let F₂ : Set ℝ := ⋃ h' ∈ H_diff, {t : ℝ | τ (seg t) = h'.evalReal (seg t)}
  have hF₁_cl : IsClosed F₁ := isClosed_eq hτ_seg (h.continuous_evalReal.comp hseg_cont)
  have hF₂_cl : IsClosed F₂ := isClosed_biUnion_finset fun h' _ ↦
    isClosed_eq hτ_seg (h'.continuous_evalReal.comp hseg_cont)
  have h_cov : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∈ F₁ ∨ t ∈ F₂ := fun t ht ↦ by
    rcases hτ.2.2 (seg t) (hseg_cell t).1 with ⟨h', hh', hτ_eq⟩
    by_cases heq : h'.evalReal m = h.evalReal m
    · exact Or.inl (hτ_eq.trans ((h_same_or_disj h' hh').1 heq t ⟨ht.1.le, ht.2.le⟩))
    · exact Or.inr (Set.mem_biUnion (Finset.mem_filter.mpr ⟨hh', heq⟩) hτ_eq)
  have h_disj : ∀ t ∈ Set.Ioo (0 : ℝ) 1, ¬ (t ∈ F₁ ∧ t ∈ F₂) := by
    rintro t ht ⟨ht₁, ht₂⟩; rcases Set.mem_iUnion₂.mp ht₂ with ⟨h', hh'_m, ht₂⟩
    have hh' := Finset.mem_filter.mp hh'_m
    exact (h_same_or_disj h' hh'.1).2 hh'.2 t ht (ht₂.symm.trans ht₁)
  have hm_F₁ : (1 / 2 : ℝ) ∈ F₁ := by
    change τ m = h.evalReal m; rw [hm_eq]; exact hmid
  have hIoo_sub : Set.Ioo (0 : ℝ) 1 ⊆ F₁ := fun t ht ↦ by
    by_contra ht_not
    have h_inter := isPreconnected_Ioo (F₂ᶜ) (F₁ᶜ)
      hF₂_cl.isOpen_compl hF₁_cl.isOpen_compl
      (fun s hs ↦ (h_cov s hs).elim
        (fun hs₁ ↦ Or.inl fun hs₂ ↦ h_disj s hs ⟨hs₁, hs₂⟩)
        (fun hs₂ ↦ Or.inr fun hs₁ ↦ h_disj s hs ⟨hs₁, hs₂⟩))
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, fun h_in ↦
        h_disj (1 / 2) ⟨by norm_num, by norm_num⟩ ⟨hm_F₁, h_in⟩⟩
      ⟨t, ht, ht_not⟩
    rcases h_inter with ⟨s, hs, hs₂, hs₁⟩
    exact (h_cov s hs).elim hs₁ hs₂
  have hIcc_sub : Set.Icc (0 : ℝ) 1 ⊆ F₁ := by
    rw [← closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact hF₁_cl.closure_subset_iff.mpr hIoo_sub
  have h0 : τ (seg 0) = h.evalReal (seg 0) := hIcc_sub ⟨le_refl 0, zero_le_one⟩
  have h1 : τ (seg 1) = h.evalReal (seg 1) := hIcc_sub ⟨zero_le_one, le_refl 1⟩
  have hs0 : seg 0 = x := by dsimp only [seg, cl]; rw [Set.projIcc_left]; simp
  have hs1 : seg 1 = y := by dsimp only [seg, cl]; rw [Set.projIcc_right]; simp
  rw [hs0] at h0; rw [hs1] at h1; exact ⟨h0, h1⟩

/-- Given a McNaughton function `τ` with constituents `H`, there exists a finite family of
rational convex polyhedra `PolyhedronOfForms S` covering `unitCube n` on each of which `τ`
coincides with a single integer affine form `h ∈ H`. -/
theorem exists_polyhedral_cover {H : Finset (IntAffineForm n)} {τ : (Fin n → ℝ) → ℝ}
    (hτ : IsMcNaughtonWithConstituents H τ) :
    ∃ (cells : Finset (Finset (IntAffineForm n))),
      (⋃ S ∈ cells, PolyhedronOfForms S) = unitCube n ∧
      ∀ S ∈ cells, ∃ h ∈ H, ∀ x ∈ PolyhedronOfForms S, τ x = h.evalReal x := by
  classical
  let cells := (H ×ˢ H).powerset.image (orderingCellForms H)
  refine ⟨cells, ?_, fun S hS ↦ ?_⟩
  · ext x; simp only [Set.mem_iUnion]
    refine ⟨fun ⟨S, _, hxS⟩ ↦ hxS.1, fun hx ↦ ?_⟩
    rcases exists_orderingCellForms_mem H hx with ⟨B, hB, hxB⟩
    exact ⟨orderingCellForms H B, Finset.mem_image_of_mem _ hB, hxB⟩
  · rcases Finset.mem_image.mp hS with ⟨B, _, rfl⟩
    set P := PolyhedronOfForms (orderingCellForms H B)
    by_cases hP : P.Nonempty
    · let active (x : Fin n → ℝ) : Finset (IntAffineForm n) :=
        H.filter (fun h ↦ τ x = h.evalReal x)
      rcases hP with ⟨x₀, hx₀⟩
      obtain ⟨x_star, hx_star, hmin⟩ := Finset.exists_min_image
        (H.powerset.filter (fun A ↦ ∃ x ∈ P, active x = A)) Finset.card
        ⟨active x₀, Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), x₀, hx₀, rfl⟩⟩
      obtain ⟨_, x₁, hx₁P, hact₁⟩ := Finset.mem_filter.mp hx_star
      rcases hτ.2.2 x₁ hx₁P.1 with ⟨h_star, hh_star_H, hx₁_eq⟩
      have hh_star_act : h_star ∈ active x₁ := Finset.mem_filter.mpr ⟨hh_star_H, hx₁_eq⟩
      refine ⟨h_star, hh_star_H, fun y hy ↦ ?_⟩
      let m := (1 / 2 : ℝ) • x₁ + (1 / 2 : ℝ) • y
      have hm_P : m ∈ P :=
        PolyhedronOfForms.convex _ hx₁P hy (by norm_num) (by norm_num) (by norm_num)
      have hsub_act : active m ⊆ active x₁ := fun h hh_m ↦ by
        have hh_m' := Finset.mem_filter.mp hh_m
        exact Finset.mem_filter.mpr ⟨hh_m'.1,
          (eq_at_endpoints_of_eq_at_midpoint hτ hx₁P hy hh_m'.1 hh_m'.2).1⟩
      have hcard_le : (active x₁).card ≤ (active m).card := by
        rw [hact₁]; exact hmin (active m) (Finset.mem_filter.mpr
          ⟨Finset.mem_powerset.mpr (Finset.filter_subset _ _), m, hm_P, rfl⟩)
      have heq_act : active m = active x₁ := Finset.eq_of_subset_of_card_le hsub_act hcard_le
      have hh_m : h_star ∈ active m := heq_act.symm ▸ hh_star_act
      exact (eq_at_endpoints_of_eq_at_midpoint hτ hx₁P hy hh_star_H
        (Finset.mem_filter.mp hh_m).2).2
    · rcases hτ.2.2 0 (fun _ ↦ ⟨le_rfl, zero_le_one⟩) with ⟨h, hh, _⟩
      exact ⟨h, hh, fun x hx ↦ False.elim (hP ⟨x, hx⟩)⟩

/-- The zero locus `cubeZeroLocus n τ` of any McNaughton function `τ` with constituents `H` is a
finite union of rational convex polyhedra `PolyhedronOfForms S` in `unitCube n`. -/
theorem exists_polyhedral_cover_of_cubeZeroLocus {H : Finset (IntAffineForm n)}
    {τ : (Fin n → ℝ) → ℝ} (hτ : IsMcNaughtonWithConstituents H τ) :
    ∃ (cells : Finset (Finset (IntAffineForm n))),
      (⋃ S ∈ cells, PolyhedronOfForms S) = cubeZeroLocus n τ := by
  classical
  rcases hτ.exists_polyhedral_cover with ⟨cells₀, hcov, hlin⟩
  let active (S : Finset (IntAffineForm n)) : Finset (IntAffineForm n) :=
    H.filter (fun h ↦ ∀ x ∈ PolyhedronOfForms S, τ x = h.evalReal x)
  refine ⟨cells₀.biUnion (fun S ↦ (active S).image (fun h ↦ insert h S)), ?_⟩
  ext x; simp only [Set.mem_iUnion, mem_cubeZeroLocus_iff, Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨S, hS, h, hh, rfl⟩, hxS⟩
    have hx_sub : x ∈ PolyhedronOfForms S :=
      ⟨hxS.1, fun g hg ↦ hxS.2 g (Finset.mem_insert_of_mem hg)⟩
    have h_eq := (Finset.mem_filter.mp hh).2 x hx_sub
    have h_le : h.evalReal x ≤ 0 := hxS.2 h (Finset.mem_insert_self h S)
    exact ⟨hxS.1, le_antisymm (h_eq.trans_le h_le) (hτ.2.1 x hxS.1).1⟩
  · rintro ⟨hx_cube, hτ0⟩
    have hx_cov : x ∈ ⋃ S ∈ cells₀, PolyhedronOfForms S := hcov.symm ▸ hx_cube
    rcases Set.mem_iUnion₂.mp hx_cov with ⟨S, hS, hxS⟩
    rcases hlin S hS with ⟨h, hhH, h_eq⟩
    refine ⟨insert h S, ⟨S, hS, h, Finset.mem_filter.mpr ⟨hhH, h_eq⟩, rfl⟩, hx_cube,
      fun g hg ↦ ?_⟩
    rcases Finset.mem_insert.mp hg with rfl | hgS
    · linarith [h_eq x hxS]
    · exact hxS.2 g hgS

end IsMcNaughtonWithConstituents

end PolyhedralCellCover

end McNaughton

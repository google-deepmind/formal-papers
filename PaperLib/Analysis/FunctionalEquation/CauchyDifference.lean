module

public import PaperLib.Algebra.Group.OmegaGroup.PolyadditiveMap
public import Mathlib.Analysis.Subadditive
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import TauCeti.Algebra.Module.LocalizedModule.TwoDivisible

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Abel
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Cauchy Differences, Symmetric Two-Cocycles, and Dyadic Functional Inequalities

Foundational theory of the **Cauchy difference** $\mathcal{C}f(x, y) = f(x + y) - f(x) - f(y)$,
symmetric additive two-cocycles (including the converse direction of Jessen–Karpf–Thorup),
biadditive maps, diagonal polarization, uniquely $2$-divisible abelian groups
(`TauCeti.IsUniquelyTwoDivisible.divTwoEquiv`), the Jordan–von Neumann
parallelogram-to-biadditivity polarization theorem, and Fechner's dyadic functional-inequality
characterizations yielding subadditive and additive quadratic remainders.

## Main declarations

- `Function.cauchyDiff`, `Function.cauchyDiffProd`, `Function.cauchyDiff_comm`,
  `Function.IsAddTwoCocycle`, `Function.IsAddTwoCocycleProd`, `Function.isAddTwoCocycle_cauchyDiff`,
  `Function.cauchyDiff_eq_zero_iff_isAdditiveMap`, `Function.cauchyDiff_half_diag_eq`:
  Cauchy differences, Jessen–Karpf–Thorup converse symmetry and two-cocycle identities, additivity
  characterization, and diagonal polarization for symmetric biadditive forms.
- `Function.IsBiadditive`, `Function.IsBiadditiveProd`,
  `Function.isBiadditiveProd_cauchyDiff_of_parallelogram`:
  biadditive maps and Jordan–von Neumann polarization.
- `TauCeti.IsUniquelyTwoDivisible.divTwoEquiv`,
  `TauCeti.IsUniquelyTwoDivisible.divTwoEquiv_symm_apply`,
  `TauCeti.IsUniquelyTwoDivisible.two_nsmul_divTwoEquiv`,
  `TauCeti.IsUniquelyTwoDivisible.divTwoEquiv_two_nsmul`,
  `TauCeti.IsUniquelyTwoDivisible.two_pow_nsmul_iterate_divTwoEquiv`,
  `TauCeti.IsUniquelyTwoDivisible.real_isUniquelyTwoDivisible`,
  `TauCeti.IsUniquelyTwoDivisible.iterate_divTwoEquiv_real`:
  halving automorphism on uniquely $2$-divisible abelian groups and its explicit identification on
  `ℝ`.
- `Function.exists_subadditive_and_biadditive_of_cauchyDiff_ge`:
  Fechner's 2004 theorem decomposing $f$ under $\mathcal{C}f \ge \phi$ and dyadic asymptotic
  hypotheses into $\tfrac{1}{2}\phi(x, x) - A(x)$ with $A$ subadditive and $\phi$ biadditive and
  symmetric.
- `Function.exists_additive_and_biadditive_of_cauchyDiff_ge`,
  `Real.exists_additive_and_biadditive_of_cauchyDiff_ge`:
  Fechner's 2005 theorem over uniquely $2$-divisible abelian groups and over `ℝ` yielding an
  additive remainder $a(x)$.
- `Real.sq_sub_abs_fechner_subadditive_witness`, `Real.sq_sub_abs_fechner_additive_sharpness`:
  positive subadditive benchmark and hypothesis-sharpness counterexample $f(x) = x^2 - |x|$.

## References

* Włodzimierz Fechner, Eszter Gselmann, *General and alien solutions of a functional equation
  and of a functional inequality*, arXiv:1307.0653 (2013) (source licensed under CC BY 3.0).
-/

@[expose] public section

open scoped Topology
open PaperLib

namespace Function

section CauchyDiffDef

variable {X Y : Type*} [Add X] [Sub Y]

/-- The **Cauchy difference** of a map $f \colon X \to Y$, defined by
$\mathcal{C}f(x, y) = f(x + y) - f(x) - f(y)$. -/
def cauchyDiff (f : X → Y) (x y : X) : Y :=
  f (x + y) - f x - f y

/-- Function-level definitional equality for `Function.cauchyDiff`. -/
theorem cauchyDiff_def (f : X → Y) :
    cauchyDiff f = fun x y ↦ f (x + y) - f x - f y :=
  rfl

/-- Pointwise evaluation formula for `Function.cauchyDiff`. -/
@[simp, grind =]
theorem cauchyDiff_apply (f : X → Y) (x y : X) :
    cauchyDiff f x y = f (x + y) - f x - f y :=
  rfl

/-- Uncurried **Cauchy difference** of $f \colon X \to Y$ on $X \times X$. -/
def cauchyDiffProd (f : X → Y) (p : X × X) : Y :=
  cauchyDiff f p.1 p.2

/-- Function-level definitional equality for `Function.cauchyDiffProd`. -/
theorem cauchyDiffProd_def (f : X → Y) :
    cauchyDiffProd f = fun p ↦ cauchyDiff f p.1 p.2 :=
  rfl

/-- Pointwise evaluation formula for `Function.cauchyDiffProd`. -/
@[simp, grind =]
theorem cauchyDiffProd_apply (f : X → Y) (p : X × X) :
    cauchyDiffProd f p = f (p.1 + p.2) - f p.1 - f p.2 :=
  rfl

/-- Identification between `Function.cauchyDiffProd f (x, y)` and `Function.cauchyDiff f x y`. -/
theorem cauchyDiffProd_eq (f : X → Y) (x y : X) :
    cauchyDiffProd f (x, y) = cauchyDiff f x y :=
  rfl

end CauchyDiffDef

section TwoCocycle

variable {X Y : Type*} [Add X] [Add Y]

/-- Predicate asserting that $F \colon X \to X \to Y$ satisfies the additive **two-cocycle
equation** $F(x + y, z) + F(x, y) = F(x, y + z) + F(y, z)$ for all $x, y, z \in X$. -/
def IsAddTwoCocycle (F : X → X → Y) : Prop :=
  ∀ x y z : X, F (x + y) z + F x y = F x (y + z) + F y z

/-- Definitional equality for `Function.IsAddTwoCocycle`. -/
theorem isAddTwoCocycle_def (F : X → X → Y) :
    IsAddTwoCocycle F = ∀ x y z : X, F (x + y) z + F x y = F x (y + z) + F y z :=
  rfl

/-- Logical characterization of `Function.IsAddTwoCocycle`. -/
@[simp, grind =]
theorem isAddTwoCocycle_iff (F : X → X → Y) :
    IsAddTwoCocycle F ↔ ∀ x y z : X, F (x + y) z + F x y = F x (y + z) + F y z :=
  Iff.rfl

/-- Uncurried two-cocycle predicate for $F \colon X \times X \to Y$:
$F(x + y, z) + F(x, y) = F(x, y + z) + F(y, z)$ for all $x, y, z \in X$. -/
def IsAddTwoCocycleProd (F : X × X → Y) : Prop :=
  ∀ x y z : X, F (x + y, z) + F (x, y) = F (x, y + z) + F (y, z)

/-- Definitional equality for `Function.IsAddTwoCocycleProd`. -/
theorem isAddTwoCocycleProd_def (F : X × X → Y) :
    IsAddTwoCocycleProd F = ∀ x y z : X, F (x + y, z) + F (x, y) = F (x, y + z) + F (y, z) :=
  rfl

/-- Logical characterization of `Function.IsAddTwoCocycleProd`. -/
@[simp, grind =]
theorem isAddTwoCocycleProd_iff (F : X × X → Y) :
    IsAddTwoCocycleProd F ↔ ∀ x y z : X, F (x + y, z) + F (x, y) = F (x, y + z) + F (y, z) :=
  Iff.rfl

/-- Equivalence between `Function.IsAddTwoCocycleProd` and curried `Function.IsAddTwoCocycle`. -/
theorem isAddTwoCocycleProd_iff_isAddTwoCocycle (F : X × X → Y) :
    IsAddTwoCocycleProd F ↔ IsAddTwoCocycle (fun x y ↦ F (x, y)) :=
  Iff.rfl

end TwoCocycle

section Biadditive

section Basic

variable {X Y Z : Type*} [Add X] [Add Y] [Add Z]

/-- A curried binary map $\Phi \colon X \to Y \to Z$ between additive magmas is **biadditive**
if it is additive in each argument separately. -/
def IsBiadditive (Φ : X → Y → Z) : Prop :=
  (∀ x₁ x₂ y, Φ (x₁ + x₂) y = Φ x₁ y + Φ x₂ y) ∧
    (∀ x y₁ y₂, Φ x (y₁ + y₂) = Φ x y₁ + Φ x y₂)

/-- Definitional equality for `Function.IsBiadditive`. -/
theorem isBiadditive_def (Φ : X → Y → Z) :
    IsBiadditive Φ =
      ((∀ x₁ x₂ y, Φ (x₁ + x₂) y = Φ x₁ y + Φ x₂ y) ∧
        (∀ x y₁ y₂, Φ x (y₁ + y₂) = Φ x y₁ + Φ x y₂)) :=
  rfl

/-- Logical characterization of `Function.IsBiadditive`. -/
@[simp, grind =]
theorem isBiadditive_iff (Φ : X → Y → Z) :
    IsBiadditive Φ ↔
      (∀ x₁ x₂ y, Φ (x₁ + x₂) y = Φ x₁ y + Φ x₂ y) ∧
        (∀ x y₁ y₂, Φ x (y₁ + y₂) = Φ x y₁ + Φ x y₂) :=
  Iff.rfl

/-- An uncurried binary map $\phi \colon X \times Y \to Z$ between additive magmas is
**biadditive** if it is additive in each coordinate separately. -/
def IsBiadditiveProd (ϕ : X × Y → Z) : Prop :=
  (∀ x₁ x₂ y, ϕ (x₁ + x₂, y) = ϕ (x₁, y) + ϕ (x₂, y)) ∧
    (∀ x y₁ y₂, ϕ (x, y₁ + y₂) = ϕ (x, y₁) + ϕ (x, y₂))

/-- Definitional equality for `Function.IsBiadditiveProd`. -/
theorem isBiadditiveProd_def (ϕ : X × Y → Z) :
    IsBiadditiveProd ϕ =
      ((∀ x₁ x₂ y, ϕ (x₁ + x₂, y) = ϕ (x₁, y) + ϕ (x₂, y)) ∧
        (∀ x y₁ y₂, ϕ (x, y₁ + y₂) = ϕ (x, y₁) + ϕ (x, y₂))) :=
  rfl

/-- Logical characterization of `Function.IsBiadditiveProd`. -/
@[simp, grind =]
theorem isBiadditiveProd_iff (ϕ : X × Y → Z) :
    IsBiadditiveProd ϕ ↔
      (∀ x₁ x₂ y, ϕ (x₁ + x₂, y) = ϕ (x₁, y) + ϕ (x₂, y)) ∧
        (∀ x y₁ y₂, ϕ (x, y₁ + y₂) = ϕ (x, y₁) + ϕ (x, y₂)) :=
  Iff.rfl

/-- Equivalence between uncurried `Function.IsBiadditiveProd` and curried
`Function.IsBiadditive`. -/
theorem isBiadditiveProd_iff_isBiadditive (ϕ : X × Y → Z) :
    IsBiadditiveProd ϕ ↔ IsBiadditive (fun x y ↦ ϕ (x, y)) :=
  Iff.rfl

/-- Left-coordinate additivity projection for `Function.IsBiadditiveProd`. -/
theorem IsBiadditiveProd.map_add_left {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ)
    (x₁ x₂ : X) (y : Y) : ϕ (x₁ + x₂, y) = ϕ (x₁, y) + ϕ (x₂, y) :=
  h.1 x₁ x₂ y

/-- Right-coordinate additivity projection for `Function.IsBiadditiveProd`. -/
theorem IsBiadditiveProd.map_add_right {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ)
    (x : X) (y₁ y₂ : Y) : ϕ (x, y₁ + y₂) = ϕ (x, y₁) + ϕ (x, y₂) :=
  h.2 x y₁ y₂

end Basic

section GroupOps

variable {X Y Z : Type*} [AddGroup X] [AddGroup Y] [AddGroup Z]

/-- A biadditive map sends $(0, y)$ to $0$. -/
theorem IsBiadditiveProd.map_zero_left {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ) (y : Y) :
    ϕ (0, y) = 0 :=
  IsAdditiveMap.map_zero (f := fun x ↦ ϕ (x, y)) (fun x₁ x₂ ↦ h.1 x₁ x₂ y)

/-- A biadditive map sends $(x, 0)$ to $0$. -/
theorem IsBiadditiveProd.map_zero_right {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ) (x : X) :
    ϕ (x, 0) = 0 :=
  IsAdditiveMap.map_zero (f := fun y ↦ ϕ (x, y)) (fun y₁ y₂ ↦ h.2 x y₁ y₂)

/-- A biadditive map commutes with negation in its left coordinate. -/
theorem IsBiadditiveProd.map_neg_left {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ) (x : X) (y : Y) :
    ϕ (-x, y) = -ϕ (x, y) :=
  IsAdditiveMap.map_neg (f := fun t ↦ ϕ (t, y)) (fun x₁ x₂ ↦ h.1 x₁ x₂ y) x

/-- A biadditive map commutes with negation in its right coordinate. -/
theorem IsBiadditiveProd.map_neg_right {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ) (x : X) (y : Y) :
    ϕ (x, -y) = -ϕ (x, y) :=
  IsAdditiveMap.map_neg (f := fun t ↦ ϕ (x, t)) (fun y₁ y₂ ↦ h.2 x y₁ y₂) y

/-- A biadditive map commutes with subtraction in its left coordinate. -/
theorem IsBiadditiveProd.map_sub_left {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ)
    (x₁ x₂ : X) (y : Y) : ϕ (x₁ - x₂, y) = ϕ (x₁, y) - ϕ (x₂, y) :=
  IsAdditiveMap.map_sub (f := fun t ↦ ϕ (t, y)) (fun a b ↦ h.1 a b y) x₁ x₂

/-- A biadditive map commutes with subtraction in its right coordinate. -/
theorem IsBiadditiveProd.map_sub_right {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ)
    (x : X) (y₁ y₂ : Y) : ϕ (x, y₁ - y₂) = ϕ (x, y₁) - ϕ (x, y₂) :=
  IsAdditiveMap.map_sub (f := fun t ↦ ϕ (x, t)) (fun a b ↦ h.2 x a b) y₁ y₂

/-- A biadditive map commutes with `ℕ`-scalar multiplication in its left coordinate. -/
theorem IsBiadditiveProd.map_nsmul_left {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ)
    (n : ℕ) (x : X) (y : Y) : ϕ (n • x, y) = n • ϕ (x, y) :=
  IsAdditiveMap.map_nsmul (f := fun t ↦ ϕ (t, y)) (fun a b ↦ h.1 a b y) n x

/-- A biadditive map commutes with `ℕ`-scalar multiplication in its right coordinate. -/
theorem IsBiadditiveProd.map_nsmul_right {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ)
    (x : X) (n : ℕ) (y : Y) : ϕ (x, n • y) = n • ϕ (x, y) :=
  IsAdditiveMap.map_nsmul (f := fun t ↦ ϕ (x, t)) (fun a b ↦ h.2 x a b) n y

/-- A biadditive map commutes with `ℤ`-scalar multiplication in its left coordinate. -/
theorem IsBiadditiveProd.map_zsmul_left {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ)
    (k : ℤ) (x : X) (y : Y) : ϕ (k • x, y) = k • ϕ (x, y) :=
  IsAdditiveMap.map_zsmul (f := fun t ↦ ϕ (t, y)) (fun a b ↦ h.1 a b y) k x

/-- A biadditive map commutes with `ℤ`-scalar multiplication in its right coordinate. -/
theorem IsBiadditiveProd.map_zsmul_right {ϕ : X × Y → Z} (h : IsBiadditiveProd ϕ)
    (x : X) (k : ℤ) (y : Y) : ϕ (x, k • y) = k • ϕ (x, y) :=
  IsAdditiveMap.map_zsmul (f := fun t ↦ ϕ (x, t)) (fun a b ↦ h.2 x a b) k y

end GroupOps

/-- A map $\phi \colon X \times X \to Z$ is biadditive if and only if the binary tuple map
$v \mapsto \phi(v_0, v_1)$ is polyadditive in the sense of `IsPolyadditiveMap`. -/
theorem IsBiadditiveProd.isPolyadditiveMap_iff {X Z : Type*} [Add X] [Add Z]
    (ϕ : X × X → Z) :
    IsBiadditiveProd ϕ ↔ IsPolyadditiveMap (fun v : Fin 2 → X ↦ ϕ (v 0, v 1)) := by
  constructor
  · intro h i a x y
    fin_cases i
    · simpa [Function.update] using h.1 x y (a 1)
    · simpa [Function.update] using h.2 (a 0) x y
  · intro h
    refine ⟨fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
    · simpa [Function.update] using h 0 (fun j ↦ if j = 0 then x₁ else y) x₁ x₂
    · simpa [Function.update] using h 1 (fun j ↦ if j = 0 then x else y₁) y₁ y₂

end Biadditive

section JKT

/-- Symmetry of the Cauchy difference on an additive commutative magma with values in an
abelian group (converse direction of Jessen–Karpf–Thorup 1968):
$\mathcal{C}f(x, y) = \mathcal{C}f(y, x)$. -/
theorem cauchyDiff_comm {X Y : Type*} [AddCommMagma X] [AddCommGroup Y] (f : X → Y) (x y : X) :
    cauchyDiff f x y = cauchyDiff f y x := by
  simp only [cauchyDiff_apply, add_comm x y, sub_right_comm]

/-- Symmetry of the uncurried Cauchy difference:
$\mathcal{C}f(x, y) = \mathcal{C}f(y, x)$. -/
theorem cauchyDiffProd_comm {X Y : Type*} [AddCommMagma X] [AddCommGroup Y] (f : X → Y)
    (x y : X) : cauchyDiffProd f (x, y) = cauchyDiffProd f (y, x) :=
  cauchyDiff_comm f x y

/-- Every Cauchy difference $\mathcal{C}f$ satisfies the additive two-cocycle equation
$\mathcal{C}f(x + y, z) + \mathcal{C}f(x, y) = \mathcal{C}f(x, y + z) + \mathcal{C}f(y, z)$
(converse direction of Jessen–Karpf–Thorup 1968). -/
theorem isAddTwoCocycle_cauchyDiff {X Y : Type*} [AddSemigroup X] [AddCommGroup Y]
    (f : X → Y) : IsAddTwoCocycle (cauchyDiff f) := by
  intro x y z
  simp only [cauchyDiff_apply, add_assoc]
  abel

/-- Uncurried version of `Function.isAddTwoCocycle_cauchyDiff`: `Function.cauchyDiffProd f`
satisfies `Function.IsAddTwoCocycleProd`. -/
theorem isAddTwoCocycleProd_cauchyDiffProd {X Y : Type*} [AddSemigroup X] [AddCommGroup Y]
    (f : X → Y) : IsAddTwoCocycleProd (cauchyDiffProd f) :=
  isAddTwoCocycle_cauchyDiff f

/-- The Cauchy difference $\mathcal{C}f$ vanishes identically if and only if $f$ is additive. -/
theorem cauchyDiff_eq_zero_iff_isAdditiveMap {X Y : Type*} [Add X] [AddCommGroup Y] (f : X → Y) :
    (∀ x y : X, cauchyDiff f x y = 0) ↔ IsAdditiveMap f := by
  simp only [cauchyDiff_apply, isAdditiveMap_iff]
  constructor
  · intro h x y
    have hxy := sub_eq_zero.mp (h x y)
    rw [sub_eq_iff_eq_add] at hxy
    rw [hxy, add_comm]
  · intro h x y
    rw [h x y]
    abel

/-- Function-level additivity characterization: `cauchyDiff f = 0` iff `IsAdditiveMap f`. -/
theorem cauchyDiff_fun_eq_zero_iff_isAdditiveMap {X Y : Type*} [Add X] [AddCommGroup Y]
    (f : X → Y) : cauchyDiff f = 0 ↔ IsAdditiveMap f := by
  rw [← cauchyDiff_eq_zero_iff_isAdditiveMap f]
  constructor
  · intro h x y
    exact congrFun (congrFun h x) y
  · intro h
    ext x y
    exact h x y

/-- Uncurried additivity characterization: `cauchyDiffProd f = 0` iff `IsAdditiveMap f`. -/
theorem cauchyDiffProd_eq_zero_iff_isAdditiveMap {X Y : Type*} [Add X] [AddCommGroup Y]
    (f : X → Y) : cauchyDiffProd f = 0 ↔ IsAdditiveMap f := by
  rw [← cauchyDiff_eq_zero_iff_isAdditiveMap f]
  constructor
  · intro h x y
    exact congrFun h (x, y)
  · intro h
    ext ⟨x, y⟩
    exact h x y

/-- Additivity of the Cauchy difference operator:
$\mathcal{C}(f + g) = \mathcal{C}f + \mathcal{C}g$. -/
theorem cauchyDiff_add {X Y : Type*} [Add X] [AddCommGroup Y] (f g : X → Y) :
    cauchyDiff (f + g) = cauchyDiff f + cauchyDiff g := by
  ext x y
  simp only [cauchyDiff_apply, Pi.add_apply]
  abel

/-- Pointwise evaluation of `Function.cauchyDiff_add`. -/
theorem cauchyDiff_add_apply {X Y : Type*} [Add X] [AddCommGroup Y] (f g : X → Y) (x y : X) :
    cauchyDiff (f + g) x y = cauchyDiff f x y + cauchyDiff g x y :=
  congrFun (congrFun (cauchyDiff_add f g) x) y

/-- Negation compatibility of the Cauchy difference operator: $\mathcal{C}(-f) = -\mathcal{C}f$. -/
theorem cauchyDiff_neg {X Y : Type*} [Add X] [AddCommGroup Y] (f : X → Y) :
    cauchyDiff (-f) = -cauchyDiff f := by
  ext x y
  simp only [cauchyDiff_apply, Pi.neg_apply]
  abel

/-- Pointwise evaluation of `Function.cauchyDiff_neg`. -/
theorem cauchyDiff_neg_apply {X Y : Type*} [Add X] [AddCommGroup Y] (f : X → Y) (x y : X) :
    cauchyDiff (-f) x y = -cauchyDiff f x y :=
  congrFun (congrFun (cauchyDiff_neg f) x) y

/-- Subtraction compatibility of the Cauchy difference operator:
$\mathcal{C}(f - g) = \mathcal{C}f - \mathcal{C}g$. -/
theorem cauchyDiff_sub {X Y : Type*} [Add X] [AddCommGroup Y] (f g : X → Y) :
    cauchyDiff (f - g) = cauchyDiff f - cauchyDiff g := by
  ext x y
  simp only [cauchyDiff_apply, Pi.sub_apply]
  abel

/-- Diagonal polarization identity: for any symmetric biadditive map
$\phi \colon X \times X \to \mathbb{R}$, the quadratic form $q(x) = \tfrac{1}{2}\phi(x, x)$ has
Cauchy difference $\mathcal{C}q(x, y) = \phi(x, y)$. -/
theorem cauchyDiff_half_diag_eq {X : Type*} [Add X] {ϕ : X × X → ℝ}
    (hbi : IsBiadditiveProd ϕ) (hsym : ∀ x y : X, ϕ (x, y) = ϕ (y, x)) (x y : X) :
    cauchyDiff (fun z ↦ (1 / 2 : ℝ) * ϕ (z, z)) x y = ϕ (x, y) := by
  simp only [cauchyDiff_apply]
  rw [hbi.1 x y (x + y), hbi.2 x x y, hbi.2 y x y, hsym y x]
  ring

/-- Curried diagonal polarization identity: for any symmetric biadditive map
$\Phi \colon X \to X \to \mathbb{R}$, the quadratic form $q(x) = \tfrac{1}{2}\Phi(x, x)$ has
Cauchy difference $\mathcal{C}q(x, y) = \Phi(x, y)$. -/
theorem cauchyDiff_half_diag_eq' {X : Type*} [Add X] {Φ : X → X → ℝ}
    (hbi : IsBiadditive Φ) (hsym : ∀ x y : X, Φ x y = Φ y x) (x y : X) :
    cauchyDiff (fun z ↦ (1 / 2 : ℝ) * Φ z z) x y = Φ x y :=
  cauchyDiff_half_diag_eq (ϕ := fun p ↦ Φ p.1 p.2) hbi hsym x y

end JKT

section Parallelogram

/-- **Jordan–von Neumann polarization for the parallelogram law**: if $Q \colon X \to \mathbb{R}$
on an abelian group satisfies $Q(x + y) + Q(x - y) = 2 Q(x) + 2 Q(y)$ for all $x, y \in X$, then
its uncurried Cauchy difference `cauchyDiffProd Q` is biadditive and symmetric. -/
theorem isBiadditiveProd_cauchyDiff_of_parallelogram {X : Type*} [AddCommGroup X]
    {Q : X → ℝ} (hpar : ∀ x y : X, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y) :
    IsBiadditiveProd (cauchyDiffProd Q) ∧
      (∀ x y : X, cauchyDiffProd Q (x, y) = cauchyDiffProd Q (y, x)) := by
  have hQ0 : Q 0 = 0 := by
    have h0 := hpar 0 0
    simp only [add_zero, sub_zero] at h0
    linarith
  have hQneg : ∀ x : X, Q (-x) = Q x := fun x ↦ by
    have h0 := hpar 0 x
    simp only [zero_add, zero_sub, hQ0, mul_zero] at h0
    linarith
  have hneg_right : ∀ x y : X, cauchyDiffProd Q (x, -y) = -cauchyDiffProd Q (x, y) := fun x y ↦ by
    simp only [cauchyDiffProd_apply, ← sub_eq_add_neg, hQneg]
    linarith [hpar x y]
  have hdiff : ∀ x y : X, 2 * cauchyDiffProd Q (x, y) = Q (x + y) - Q (x - y) := fun x y ↦ by
    have h := hneg_right x y
    simp only [cauchyDiffProd_apply, ← sub_eq_add_neg, hQneg] at h ⊢
    linarith
  have hmid : ∀ x y z : X,
      cauchyDiffProd Q (x + y, z) + cauchyDiffProd Q (x - y, z) = 2 * cauchyDiffProd Q (x, z) := by
    intro x y z
    have h1 := hdiff (x + y) z
    have h2 := hdiff (x - y) z
    have h3 := hdiff x z
    have hp1 := hpar (x + z) y
    have hp2 := hpar (x - z) y
    have e1 : (x + y) + z = (x + z) + y := by abel
    have e2 : (x + y) - z = (x - z) + y := by abel
    have e3 : (x - y) + z = (x + z) - y := by abel
    have e4 : (x - y) - z = (x - z) - y := by abel
    rw [e1, e2] at h1
    rw [e3, e4] at h2
    linarith
  have hzero_left : ∀ z : X, cauchyDiffProd Q (0, z) = 0 := fun z ↦ by
    simp [cauchyDiffProd_apply, hQ0]
  have htwo_left : ∀ y z : X, cauchyDiffProd Q (2 • y, z) = 2 * cauchyDiffProd Q (y, z) := by
    intro y z
    have h := hmid y y z
    rw [sub_self, hzero_left, add_zero, ← two_nsmul] at h
    exact h
  have hadd_left : ∀ u v z : X,
      cauchyDiffProd Q (u + v, z) = cauchyDiffProd Q (u, z) + cauchyDiffProd Q (v, z) := by
    intro u v z
    have h := hmid (u + v) (u - v) z
    have e1 : (u + v) + (u - v) = 2 • u := by rw [two_nsmul]; abel
    have e2 : (u + v) - (u - v) = 2 • v := by rw [two_nsmul]; abel
    rw [e1, e2, htwo_left u z, htwo_left v z] at h
    linarith
  have hsym : ∀ x y : X, cauchyDiffProd Q (x, y) = cauchyDiffProd Q (y, x) :=
    cauchyDiffProd_comm Q
  refine ⟨⟨hadd_left, fun x y₁ y₂ ↦ ?_⟩, hsym⟩
  rw [hsym x (y₁ + y₂), hsym x y₁, hsym x y₂]
  exact hadd_left y₁ y₂ x

/-- Curried **Jordan–von Neumann polarization**: if $Q \colon X \to \mathbb{R}$ satisfies
$Q(x + y) + Q(x - y) = 2 Q(x) + 2 Q(y)$ for all $x, y \in X$, then `cauchyDiff Q` is biadditive
and symmetric. -/
theorem isBiadditive_cauchyDiff_of_parallelogram {X : Type*} [AddCommGroup X]
    {Q : X → ℝ} (hpar : ∀ x y : X, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y) :
    IsBiadditive (cauchyDiff Q) ∧ (∀ x y : X, cauchyDiff Q x y = cauchyDiff Q y x) :=
  isBiadditiveProd_cauchyDiff_of_parallelogram hpar

end Parallelogram

end Function

namespace TauCeti.IsUniquelyTwoDivisible

section DivTwoEquiv

variable {X : Type*} [AddCommGroup X]

/-- The halving additive automorphism $x \mapsto x / 2$ on a uniquely $2$-divisible abelian group
$X$, inverse to $y \mapsto 2 \bullet y$. -/
noncomputable def divTwoEquiv (h2 : IsUniquelyTwoDivisible X) : X ≃+ X :=
  AddEquiv.symm
    { Equiv.ofBijective (fun x : X ↦ (2 : ℤ) • x) ((isUniquelyTwoDivisible_iff X).mp h2) with
      map_add' := fun x y ↦ smul_add (2 : ℤ) x y }

/-- The inverse of `divTwoEquiv` is doubling: `h2.divTwoEquiv.symm x = 2 • x`. -/
@[simp]
theorem divTwoEquiv_symm_apply (h2 : IsUniquelyTwoDivisible X) (x : X) :
    h2.divTwoEquiv.symm x = 2 • x := by
  change (2 : ℤ) • x = 2 • x
  rw [two_zsmul, two_nsmul]

/-- Doubling the halved element recovers $x$: $2 \bullet (x / 2) = x$. -/
@[simp]
theorem two_nsmul_divTwoEquiv (h2 : IsUniquelyTwoDivisible X) (x : X) :
    2 • h2.divTwoEquiv x = x := by
  have h := (h2.divTwoEquiv).symm_apply_apply x
  rwa [divTwoEquiv_symm_apply] at h

/-- Halving the doubled element recovers $x$: $(2 \bullet x) / 2 = x$. -/
@[simp]
theorem divTwoEquiv_two_nsmul (h2 : IsUniquelyTwoDivisible X) (x : X) :
    h2.divTwoEquiv (2 • x) = x := by
  have h := (h2.divTwoEquiv).apply_symm_apply x
  change h2.divTwoEquiv ((2 : ℤ) • x) = x at h
  rw [two_zsmul] at h
  rwa [two_nsmul]

/-- Characterization of `divTwoEquiv`: $x / 2 = y \iff 2 \bullet y = x$. -/
theorem divTwoEquiv_eq_iff (h2 : IsUniquelyTwoDivisible X) (x y : X) :
    h2.divTwoEquiv x = y ↔ 2 • y = x := by
  constructor
  · rintro rfl
    exact two_nsmul_divTwoEquiv h2 x
  · intro h
    rw [← h, divTwoEquiv_two_nsmul]

/-- Scaling $(x / 2^k)$ by $2^k$ recovers $x$: $2^k \bullet (x / 2^k) = x$. -/
@[simp]
theorem two_pow_nsmul_iterate_divTwoEquiv (h2 : IsUniquelyTwoDivisible X) (k : ℕ) (x : X) :
    2 ^ k • (h2.divTwoEquiv^[k]) x = x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_nsmul, two_nsmul_divTwoEquiv, ih]

/-- Iterated halving of $2^k \bullet x$ recovers $x$. -/
theorem iterate_divTwoEquiv_two_pow_nsmul (h2 : IsUniquelyTwoDivisible X) (k : ℕ) (x : X) :
    (h2.divTwoEquiv^[k]) (2 ^ k • x) = x := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', mul_nsmul, ih, divTwoEquiv_two_nsmul]

/-- Single-step relation between consecutive dyadic scales:
$2 \bullet (x / 2^{k + 1}) = x / 2^k$. -/
theorem two_nsmul_iterate_divTwoEquiv_succ (h2 : IsUniquelyTwoDivisible X) (k : ℕ) (x : X) :
    2 • (h2.divTwoEquiv^[k + 1]) x = (h2.divTwoEquiv^[k]) x := by
  rw [Function.iterate_succ_apply', two_nsmul_divTwoEquiv]

/-- Iterated halving preserves $0$. -/
theorem iterate_divTwoEquiv_zero (h2 : IsUniquelyTwoDivisible X) (k : ℕ) :
    (h2.divTwoEquiv^[k]) 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_zero]

/-- Iterated halving commutes with negation: $(-x) / 2^k = -(x / 2^k)$. -/
theorem iterate_divTwoEquiv_neg (h2 : IsUniquelyTwoDivisible X) (k : ℕ) (x : X) :
    (h2.divTwoEquiv^[k]) (-x) = -((h2.divTwoEquiv^[k]) x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, map_neg, Function.iterate_succ_apply']

/-- Iterated halving is additive: $(x + y) / 2^k = x / 2^k + y / 2^k$. -/
theorem iterate_divTwoEquiv_add (h2 : IsUniquelyTwoDivisible X) (k : ℕ) (x y : X) :
    (h2.divTwoEquiv^[k]) (x + y) = (h2.divTwoEquiv^[k]) x + (h2.divTwoEquiv^[k]) y := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_add, Function.iterate_succ_apply',
      Function.iterate_succ_apply']

end DivTwoEquiv

section RealSpecialization

/-- The additive group `ℝ` is uniquely $2$-divisible. -/
theorem real_isUniquelyTwoDivisible : IsUniquelyTwoDivisible ℝ := by
  rw [isUniquelyTwoDivisible_iff]
  refine ⟨fun x y h ↦ ?_, fun y ↦ ⟨y / 2, ?_⟩⟩
  · dsimp only at h
    rw [two_zsmul, two_zsmul] at h
    linarith
  · dsimp only
    rw [two_zsmul]
    ring

/-- On `ℝ`, the halving automorphism `divTwoEquiv` is division by $2$. -/
@[simp]
theorem divTwoEquiv_real (x : ℝ) :
    real_isUniquelyTwoDivisible.divTwoEquiv x = x / 2 := by
  rw [divTwoEquiv_eq_iff, two_nsmul]
  ring

/-- On `ℝ`, iterated halving `(divTwoEquiv^[k]) x` equals $x / 2^k$. -/
@[simp]
theorem iterate_divTwoEquiv_real (k : ℕ) (x : ℝ) :
    (real_isUniquelyTwoDivisible.divTwoEquiv^[k]) x = x / (2 : ℝ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, divTwoEquiv_real, pow_succ]
    ring

end RealSpecialization

end TauCeti.IsUniquelyTwoDivisible

namespace Function

section FechnerSubadditive

private lemma bddAbove_of_monotone_of_ereal_limsup_lt_top {a u : ℕ → ℝ} (ha : Monotone a)
    (hau : ∀ n : ℕ, a n ≤ (1 / 2 : ℝ) * u n)
    (hlim : Filter.limsup (fun n : ℕ ↦ ((u n : ℝ) : EReal)) Filter.atTop < ⊤) :
    BddAbove (Set.range a) := by
  obtain ⟨M, hM, -⟩ := EReal.exists_between_coe_real hlim
  have hev : ∀ᶠ n : ℕ in Filter.atTop, ((u n : ℝ) : EReal) < (M : EReal) :=
    Filter.eventually_lt_of_limsup_lt hM
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨(1 / 2 : ℝ) * M, ?_⟩
  rintro - ⟨n, rfl⟩
  have hk := le_max_right n N
  have hle : a n ≤ a (max n N) := ha (le_max_left n N)
  have huN : u (max n N) < M := EReal.coe_lt_coe_iff.mp (hN (max n N) hk)
  have hbound : a (max n N) ≤ (1 / 2 : ℝ) * M :=
    (hau (max n N)).trans (mul_le_mul_of_nonneg_left huN.le (by norm_num))
  exact hle.trans hbound

private lemma fechner_biadditive_of_quad_cauchyDiff_ge {X : Type*} [AddCommGroup X]
    {Q : X → ℝ} {ϕ : X × X → ℝ}
    (h2 : ∀ x y : X, -ϕ (x, y) ≤ ϕ (x, -y))
    (hQ0 : Q 0 = 0) (hQneg : ∀ x : X, Q (-x) = Q x)
    (hQ_two : ∀ x : X, Q (2 • x) = 4 * Q x)
    (hQ_diff : ∀ x y : X, ϕ (x, y) ≤ Q (x + y) - Q x - Q y) :
    (∀ x : X, Q x = (1 / 2 : ℝ) * ϕ (x, x)) ∧ IsBiadditiveProd ϕ ∧
      (∀ x y : X, ϕ (x, y) = ϕ (y, x)) ∧ ∀ x y : X, ϕ (x, y) = Q (x + y) - Q x - Q y := by
  have hQ_eq_half : ∀ x : X, Q x = (1 / 2 : ℝ) * ϕ (x, x) := by
    intro x
    have h1x := hQ_diff x x
    rw [← two_nsmul, hQ_two x] at h1x
    have h2x := hQ_diff x (-x)
    rw [add_neg_cancel, hQ0, hQneg x] at h2x
    linarith [h2 x x]
  have hQ_par : ∀ x y : X, Q (x + y) + Q (x - y) = 2 * Q x + 2 * Q y := by
    intro x y
    have hsuper : ∀ u v : X, 2 * Q u + 2 * Q v ≤ Q (u + v) + Q (u - v) := by
      intro u v
      have hunv := hQ_diff u (-v)
      rw [hQneg v, ← sub_eq_add_neg] at hunv
      linarith [hQ_diff u v, h2 u v]
    have h1_xy := hsuper x y
    have h2_xy := hsuper (x + y) (x - y)
    have e1 : (x + y) + (x - y) = 2 • x := by rw [two_nsmul]; abel
    have e2 : (x + y) - (x - y) = 2 • y := by rw [two_nsmul]; abel
    rw [e1, e2, hQ_two x, hQ_two y] at h2_xy
    linarith
  have hphi_eq : ∀ x y : X, ϕ (x, y) = cauchyDiffProd Q (x, y) := by
    intro x y
    have hxny := hQ_diff x (-y)
    rw [hQneg y, ← sub_eq_add_neg] at hxny
    have heq : Q (x + y) - Q x - Q y - ϕ (x, y) = 0 := by
      linarith [hQ_diff x y, h2 x y, hQ_par x y]
    simp only [cauchyDiffProd_apply]
    linarith
  obtain ⟨hbi_Q, hsym_Q⟩ := isBiadditiveProd_cauchyDiff_of_parallelogram hQ_par
  have hphi_bi : IsBiadditiveProd ϕ := by
    refine ⟨fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
    · rw [hphi_eq, hphi_eq, hphi_eq]; exact hbi_Q.1 x₁ x₂ y
    · rw [hphi_eq, hphi_eq, hphi_eq]; exact hbi_Q.2 x y₁ y₂
  have hphi_sym : ∀ x y : X, ϕ (x, y) = ϕ (y, x) := fun x y ↦ by
    rw [hphi_eq, hphi_eq]; exact hsym_Q x y
  exact ⟨hQ_eq_half, hphi_bi, hphi_sym, fun x y ↦ by simpa [cauchyDiffProd_apply] using hphi_eq x y⟩

private lemma fechner_subadditive_quad_limit {X : Type*} [AddCommGroup X]
    {f : X → ℝ} {ϕ : X × X → ℝ}
    (h1 : ∀ x y : X, ϕ (x, y) ≤ cauchyDiff f x y)
    (h2 : ∀ x y : X, -ϕ (x, y) ≤ ϕ (x, -y))
    (h3a : ∀ x : X, Filter.limsup
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • x) : ℝ) : EReal))
      Filter.atTop < ⊤)
    (h3b : ∀ x y : X, ((ϕ (x, y) : ℝ) : EReal) ≤ Filter.liminf
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • y) : ℝ) : EReal))
      Filter.atTop)
    (h4 : ∀ x y : X, ϕ (-x, -y) = ϕ (x, y)) :
    ∃ Q : X → ℝ, Q 0 = 0 ∧ (∀ x : X, Q (-x) = Q x) ∧ (∀ x : X, Q (2 • x) = 4 * Q x) ∧
      ∀ x y : X, ϕ (x, y) ≤ Q (x + y) - Q x - Q y := by
  have hphi0 : 0 ≤ ϕ (0, 0) := by
    have h0 := h2 0 0; rw [neg_zero] at h0; linarith
  have hf0 : f 0 ≤ 0 := by
    have h0 := h1 0 0; simp only [cauchyDiff_apply, add_zero] at h0; linarith
  let fe : X → ℝ := fun x ↦ (1 / 2 : ℝ) * (f x + f (-x))
  have hfe_even : ∀ x : X, fe (-x) = fe x := fun x ↦ by simp only [fe, neg_neg, add_comm]
  have hfe0 : fe 0 ≤ 0 := by dsimp only [fe]; rw [neg_zero]; linarith
  have hfe_diff : ∀ x y : X, ϕ (x, y) ≤ fe (x + y) - fe x - fe y := fun x y ↦ by
    have ha := h1 x y
    have hb := h1 (-x) (-y)
    simp only [cauchyDiff_apply] at ha hb
    rw [h4 x y, show -x + -y = -(x + y) by abel] at hb
    dsimp only [fe]; linarith
  have hfe_le_half : ∀ x : X, fe x ≤ (1 / 2 : ℝ) * ϕ (x, x) := fun x ↦ by
    have hxy := hfe_diff x (-x)
    rw [add_neg_cancel, hfe_even x] at hxy
    linarith [h2 x x]
  have hfe_two : ∀ x : X, 4 * fe x ≤ fe (2 • x) := fun x ↦ by
    have hxy := hfe_diff x x
    have hxny := hfe_diff x (-x)
    rw [hfe_even x, add_neg_cancel] at hxny
    rw [← two_nsmul] at hxy
    linarith [h2 x x, hfe0]
  let a : X → ℕ → ℝ := fun x n ↦ (1 / (4 : ℝ) ^ n) * fe ((2 ^ n) • x)
  have ha_mono : ∀ x : X, Monotone (a x) := fun x ↦ monotone_nat_of_le_succ fun n ↦ by
    dsimp only [a]
    have hpow4 : (0 : ℝ) < (4 : ℝ) ^ (n + 1) := by positivity
    have hstep := hfe_two ((2 ^ n) • x)
    rw [← mul_nsmul, ← pow_succ] at hstep
    rw [one_div_mul_eq_div, one_div_mul_eq_div, div_le_div_iff₀ (by positivity) hpow4]
    calc fe ((2 ^ n) • x) * (4 : ℝ) ^ (n + 1)
        = (4 * fe ((2 ^ n) • x)) * (4 : ℝ) ^ n := by rw [pow_succ]; ring
      _ ≤ fe ((2 ^ (n + 1)) • x) * (4 : ℝ) ^ n := mul_le_mul_of_nonneg_right hstep (by positivity)
  have ha_bdd : ∀ x : X, BddAbove (Set.range (a x)) := fun x ↦
    bddAbove_of_monotone_of_ereal_limsup_lt_top (ha_mono x)
      (fun n ↦ by
        dsimp only [a]
        have hmul := mul_le_mul_of_nonneg_left (hfe_le_half ((2 ^ n) • x))
          (by positivity : 0 ≤ 1 / (4 : ℝ) ^ n)
        linarith)
      (h3a x)
  let Q : X → ℝ := fun x ↦ ⨆ n : ℕ, a x n
  have hQ_tend : ∀ x : X, Filter.Tendsto (a x) Filter.atTop (𝓝 (Q x)) :=
    fun x ↦ tendsto_atTop_ciSup (ha_mono x) (ha_bdd x)
  refine ⟨Q, ?_, ?_, ?_, ?_⟩
  · have h0 : Filter.Tendsto (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n) * fe 0) Filter.atTop (𝓝 (0 * fe 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const (fe 0)
    have heq : (fun n : ℕ ↦ ((1 / 4 : ℝ) ^ n) * fe 0) = a 0 := by
      ext n; simp [a, one_div, inv_pow]
    rw [heq, zero_mul] at h0
    exact tendsto_nhds_unique (hQ_tend 0) h0
  · intro x
    have heq : a (-x) = a x := by ext n; simp [a, smul_neg, hfe_even]
    simp [Q, heq]
  · intro x
    have hshift : Filter.Tendsto (fun n : ℕ ↦ 4 * a x (n + 1)) Filter.atTop (𝓝 (4 * Q x)) :=
      ((hQ_tend x).comp (Filter.tendsto_add_atTop_nat 1)).const_mul 4
    have heq : (fun n : ℕ ↦ 4 * a x (n + 1)) = a (2 • x) := by
      ext n; dsimp only [a]; rw [← mul_nsmul, pow_succ, pow_succ]
      have hne : (4 : ℝ) ^ n ≠ 0 := by positivity
      field_simp [hne]; rw [mul_comm 2 (2 ^ n)]
    rw [heq] at hshift
    exact tendsto_nhds_unique (hQ_tend (2 • x)) hshift
  · intro x y
    let w : ℕ → ℝ := fun n ↦ a (x + y) n - a x n - a y n
    have hw_tend : Filter.Tendsto w Filter.atTop (𝓝 (Q (x + y) - Q x - Q y)) :=
      ((hQ_tend (x + y)).sub (hQ_tend x)).sub (hQ_tend y)
    have hle_n : ∀ n : ℕ,
        (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • y) : ℝ) : EReal) ≤ (w n : EReal) := by
      intro n; rw [EReal.coe_le_coe_iff]
      have hd := hfe_diff ((2 ^ n) • x) ((2 ^ n) • y)
      rw [← smul_add] at hd
      have hmul := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 1 / (4 : ℝ) ^ n)
      dsimp only [w, a]; linarith
    have hlim_le : Filter.liminf
        (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • y) : ℝ) : EReal))
        Filter.atTop ≤ ((Q (x + y) - Q x - Q y : ℝ) : EReal) := by
      calc Filter.liminf
            (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • y) : ℝ) : EReal))
            Filter.atTop
          ≤ Filter.liminf (fun n : ℕ ↦ (w n : EReal)) Filter.atTop :=
            Filter.liminf_le_liminf (Filter.Eventually.of_forall hle_n)
        _ = ((Q (x + y) - Q x - Q y : ℝ) : EReal) :=
            (EReal.tendsto_coe.mpr hw_tend).liminf_eq
    exact EReal.coe_le_coe_iff.mp ((h3b x y).trans hlim_le)

/-- **Fechner's subadditive quadratic-remainder theorem** (Fechner 2004, Corollary 1):
let $X$ be an abelian group and suppose $f \colon X \to \mathbb{R}$ and
$\phi \colon X \times X \to \mathbb{R}$ satisfy:
(1) $f(x + y) - f(x) - f(y) \ge \phi(x, y)$ for all $x, y \in X$;
(2) $\phi(x, -y) \ge -\phi(x, y)$ for all $x, y \in X$;
(3a) $\limsup_{n \to \infty} 4^{-n}\phi(2^n x, 2^n x) < +\infty$ in $\overline{\mathbb{R}}$;
(3b) $\liminf_{n \to \infty} 4^{-n}\phi(2^n x, 2^n y) \ge \phi(x, y)$ in $\overline{\mathbb{R}}$;
(4) $\phi(-x, -y) = \phi(x, y)$ for all $x, y \in X$.
Then $\phi$ is biadditive and symmetric, and there exists a subadditive map
$A \colon X \to \mathbb{R}$ such that $f(x) = \tfrac{1}{2}\phi(x, x) - A(x)$ for all $x \in X$. -/
theorem exists_subadditive_and_biadditive_of_cauchyDiff_ge {X : Type*} [AddCommGroup X]
    {f : X → ℝ} {ϕ : X × X → ℝ}
    (h1 : ∀ x y : X, ϕ (x, y) ≤ cauchyDiff f x y)
    (h2 : ∀ x y : X, -ϕ (x, y) ≤ ϕ (x, -y))
    (h3a : ∀ x : X, Filter.limsup
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • x) : ℝ) : EReal))
      Filter.atTop < ⊤)
    (h3b : ∀ x y : X, ((ϕ (x, y) : ℝ) : EReal) ≤ Filter.liminf
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • y) : ℝ) : EReal))
      Filter.atTop)
    (h4 : ∀ x y : X, ϕ (-x, -y) = ϕ (x, y)) :
    IsBiadditiveProd ϕ ∧ (∀ x y : X, ϕ (x, y) = ϕ (y, x)) ∧
      ∃ A : X → ℝ, Subadditive A ∧ ∀ x : X, f x = (1 / 2 : ℝ) * ϕ (x, x) - A x := by
  obtain ⟨Q, hQ0, hQneg, hQ_two, hQ_diff⟩ := fechner_subadditive_quad_limit h1 h2 h3a h3b h4
  obtain ⟨hQ_eq_half, hphi_bi, hphi_sym, hphi_eq⟩ :=
    fechner_biadditive_of_quad_cauchyDiff_ge h2 hQ0 hQneg hQ_two hQ_diff
  refine ⟨hphi_bi, hphi_sym, Q - f, fun x y ↦ ?_, fun x ↦ ?_⟩
  · have hxy := h1 x y
    have hQxy := hphi_eq x y
    simp only [Pi.sub_apply, cauchyDiff_apply] at hxy ⊢
    linarith
  · simp only [Pi.sub_apply, hQ_eq_half x]
    ring

end FechnerSubadditive

section FechnerAdditive

private lemma phi_two_pow_nsmul_le {X : Type*} [AddCommGroup X] {ϕ : X × X → ℝ}
    (h3 : ∀ x : X, ϕ (2 • x, 2 • x) ≤ 4 * ϕ (x, x)) (m : ℕ) (y : X) :
    ϕ (2 ^ m • y, 2 ^ m • y) ≤ (4 : ℝ) ^ m * ϕ (y, y) := by
  induction m generalizing y with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', mul_nsmul, pow_succ']
    calc ϕ (2 ^ m • (2 • y), 2 ^ m • (2 • y))
        ≤ (4 : ℝ) ^ m * ϕ (2 • y, 2 • y) := ih (2 • y)
      _ ≤ (4 : ℝ) ^ m * (4 * ϕ (y, y)) := mul_le_mul_of_nonneg_left (h3 y) (by positivity)
      _ = 4 * (4 : ℝ) ^ m * ϕ (y, y) := by ring

private lemma sum_four_cauchyDiff_eq {X : Type*} [AddCommGroup X] (f : X → ℝ) (x y : X) :
    cauchyDiff f x y + cauchyDiff f (-x) (-y) + cauchyDiff f x (-y) + cauchyDiff f (-x) y =
      ((f (x + y) + f (-(x + y))) + (f (x - y) + f (-(x - y)))) -
        2 * (f x + f (-x)) - 2 * (f y + f (-y)) := by
  simp only [cauchyDiff_apply]
  rw [show -x + -y = -(x + y) by abel, show x + -y = x - y by abel,
    show -x + y = -(x - y) by abel]
  ring

private lemma four_cauchyDiff_eq_of_parallelogram {X : Type*} [AddCommGroup X]
    {f : X → ℝ} {ϕ : X × X → ℝ}
    (h1 : ∀ x y : X, ϕ (x, y) ≤ cauchyDiff f x y)
    (h2phi : ∀ x y : X, -ϕ (x, y) ≤ ϕ (x, -y))
    (hpar : ∀ x y : X, (f (x + y) + f (-(x + y))) + (f (x - y) + f (-(x - y))) =
      2 * (f x + f (-x)) + 2 * (f y + f (-y)))
    (x y : X) :
    ϕ (x, y) = cauchyDiff f x y ∧ ϕ (x, -y) = -ϕ (x, y) := by
  have hsum := sum_four_cauchyDiff_eq f x y
  have hpar' := hpar x y
  have hpp := h1 x y
  have hmm := h1 (-x) (-y)
  have hpm := h1 x (-y)
  have hmp := h1 (-x) y
  have hp := h2phi x y
  have hm := h2phi (-x) y
  exact ⟨by linarith, by linarith⟩

private lemma fechner_additive_even_limit {X : Type*} [AddCommGroup X]
    (h2 : TauCeti.IsUniquelyTwoDivisible X) {f fe : X → ℝ} {ϕ : X × X → ℝ}
    (hfe_def : ∀ z : X, fe z = (1 / 2 : ℝ) * (f z + f (-z)))
    (h1 : ∀ x y : X, ϕ (x, y) ≤ cauchyDiff f x y)
    (h3 : ∀ x : X, ϕ (2 • x, 2 • x) ≤ 4 * ϕ (x, x))
    (h4 : ∀ x : X, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      0 ≤ f ((h2.divTwoEquiv^[k]) x) + f ((h2.divTwoEquiv^[k]) (-x)))
    (hfe_le_phi : ∀ z : X, 2 * fe z ≤ ϕ (z, z))
    (hfe_le_phi_neg : ∀ z : X, 2 * fe z ≤ ϕ (-z, -z))
    (hfe_two : ∀ z : X, 4 * fe z ≤ fe (2 • z)) (x : X) :
    ϕ (x, x) = 2 * fe x ∧ 4 * fe (h2.divTwoEquiv x) = fe x := by
  let b : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m * fe ((h2.divTwoEquiv^[m]) x)
  have hb_anti : Antitone b := antitone_nat_of_succ_le fun m ↦ by
    dsimp only [b]
    have hstep := hfe_two ((h2.divTwoEquiv^[m + 1]) x)
    rw [h2.two_nsmul_iterate_divTwoEquiv_succ] at hstep
    have hmul := mul_le_mul_of_nonneg_left hstep (by positivity : 0 ≤ (4 : ℝ) ^ m)
    rw [pow_succ']
    linarith
  have hb_nonneg : ∀ m : ℕ, 0 ≤ b m := by
    obtain ⟨k₀, hk₀⟩ := h4 x
    intro m
    have hle_k : 0 ≤ b (max m k₀) := by
      have hk := hk₀ (max m k₀) (le_max_right m k₀)
      rw [h2.iterate_divTwoEquiv_neg] at hk
      dsimp only [b]
      rw [hfe_def ((h2.divTwoEquiv^[max m k₀]) x)]
      have hpos : (0 : ℝ) ≤ (4 : ℝ) ^ max m k₀ := by positivity
      nlinarith
    exact hle_k.trans (hb_anti (le_max_left m k₀))
  have hb_bdd : BddBelow (Set.range b) := ⟨0, by rintro - ⟨m, rfl⟩; exact hb_nonneg m⟩
  let L : ℝ := ⨅ m : ℕ, b m
  have hb_tend : Filter.Tendsto b Filter.atTop (𝓝 L) := tendsto_atTop_ciInf hb_anti hb_bdd
  have hL_le : L ≤ fe x := by simpa [b] using ciInf_le hb_bdd 0
  have hb_step_diff : ∀ z : X, ϕ (z, z) + ϕ (-z, -z) ≤ 2 * fe (2 • z) - 4 * fe z := fun z ↦ by
    have hpp := h1 z z
    have hmm := h1 (-z) (-z)
    simp only [cauchyDiff_apply] at hpp hmm
    rw [← two_nsmul] at hpp
    rw [show -z + -z = -(2 • z) by rw [two_nsmul]; abel] at hmm
    rw [hfe_def (2 • z), hfe_def z]
    linarith
  have hbound_k : ∀ k : ℕ, ϕ (x, x) + ϕ (-x, -x) ≤ 8 * b k - 4 * b (k + 1) := by
    intro k
    set z : X := (h2.divTwoEquiv^[k + 1]) x
    have h2z : 2 • z = (h2.divTwoEquiv^[k]) x := h2.two_nsmul_iterate_divTwoEquiv_succ k x
    have hz_diff := hb_step_diff z
    rw [h2z] at hz_diff
    have hmul := mul_le_mul_of_nonneg_left hz_diff (by positivity : 0 ≤ (4 : ℝ) ^ (k + 1))
    have hphi_p : ϕ (x, x) ≤ (4 : ℝ) ^ (k + 1) * ϕ (z, z) := by
      have hp := phi_two_pow_nsmul_le h3 (k + 1) z
      simpa only [z, h2.two_pow_nsmul_iterate_divTwoEquiv] using hp
    have hphi_m : ϕ (-x, -x) ≤ (4 : ℝ) ^ (k + 1) * ϕ (-z, -z) := by
      have hm := phi_two_pow_nsmul_le h3 (k + 1) (-z)
      have hnegz : 2 ^ (k + 1) • (-z) = -x := by
        have hzpow : 2 ^ (k + 1) • z = x := h2.two_pow_nsmul_iterate_divTwoEquiv (k + 1) x
        rw [smul_neg, hzpow]
      rwa [hnegz] at hm
    have hcomb : ϕ (x, x) + ϕ (-x, -x) ≤
        (4 : ℝ) ^ (k + 1) * (2 * fe ((h2.divTwoEquiv^[k]) x) - 4 * fe z) :=
      (add_le_add hphi_p hphi_m).trans (by linarith)
    have hpow : (4 : ℝ) ^ (k + 1) * (2 * fe ((h2.divTwoEquiv^[k]) x) - 4 * fe z) =
        8 * b k - 4 * b (k + 1) := by
      dsimp only [b, z]; rw [pow_succ]; ring
    linarith
  have hlim_rhs :
      Filter.Tendsto (fun k : ℕ ↦ 8 * b k - 4 * b (k + 1)) Filter.atTop (𝓝 (4 * L)) := by
    have heqL : 8 * L - 4 * L = 4 * L := by ring
    rw [← heqL]
    exact (hb_tend.const_mul 8).sub
      ((hb_tend.comp (Filter.tendsto_add_atTop_nat 1)).const_mul 4)
  have hsum_le_L : ϕ (x, x) + ϕ (-x, -x) ≤ 4 * L :=
    ge_of_tendsto hlim_rhs (Filter.Eventually.of_forall hbound_k)
  have hL_eq : L = fe x := by linarith [hfe_le_phi x, hfe_le_phi_neg x, hsum_le_L, hL_le]
  have hb1_eq : b 1 = b 0 := by
    have hb1_ge : L ≤ b 1 := ciInf_le hb_bdd 1
    have hb1_le : b 1 ≤ b 0 := hb_anti (Nat.zero_le 1)
    have hb0 : b 0 = fe x := by simp [b]
    linarith
  exact ⟨by linarith [hfe_le_phi x, hfe_le_phi_neg x, hsum_le_L, hL_eq], by simpa [b] using hb1_eq⟩

/-- **Fechner's additive quadratic-remainder theorem** (Fechner 2005, Corollary 8):
let $X$ be a uniquely $2$-divisible abelian group, and suppose $f \colon X \to \mathbb{R}$ and
$\phi \colon X \times X \to \mathbb{R}$ satisfy:
(1) $f(x + y) - f(x) - f(y) \ge \phi(x, y)$ for all $x, y \in X$;
(2) $\phi(x, -y) \ge -\phi(x, y)$ for all $x, y \in X$;
(3) $\phi(2x, 2x) \le 4\phi(x, x)$ for all $x \in X$;
(4) for every $x \in X$, there exists $k_0 \in \mathbb{N}$ such that
$f(x / 2^k) + f(-x / 2^k) \ge 0$ for all $k \ge k_0$.
Then $\phi$ is biadditive and symmetric, and there exists an additive map
$a \colon X \to \mathbb{R}$
such that $f(x) = \tfrac{1}{2}\phi(x, x) + a(x)$ for all $x \in X$. -/
theorem exists_additive_and_biadditive_of_cauchyDiff_ge {X : Type*} [AddCommGroup X]
    (h2 : TauCeti.IsUniquelyTwoDivisible X) {f : X → ℝ} {ϕ : X × X → ℝ}
    (h1 : ∀ x y : X, ϕ (x, y) ≤ cauchyDiff f x y)
    (h2phi : ∀ x y : X, -ϕ (x, y) ≤ ϕ (x, -y))
    (h3 : ∀ x : X, ϕ (2 • x, 2 • x) ≤ 4 * ϕ (x, x))
    (h4 : ∀ x : X, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      0 ≤ f ((h2.divTwoEquiv^[k]) x) + f ((h2.divTwoEquiv^[k]) (-x))) :
    IsBiadditiveProd ϕ ∧ (∀ x y : X, ϕ (x, y) = ϕ (y, x)) ∧
      ∃ a : X → ℝ, IsAdditiveMap a ∧ ∀ x : X, f x = (1 / 2 : ℝ) * ϕ (x, x) + a x := by
  have hphi0_nonneg : 0 ≤ ϕ (0, 0) := by
    have h0 := h2phi 0 0; rw [neg_zero] at h0; linarith
  have hf0_nonpos : f 0 ≤ 0 := by
    have h0 := h1 0 0; simp only [cauchyDiff_apply, add_zero] at h0; linarith
  have hf0_nonneg : 0 ≤ f 0 := by
    obtain ⟨k₀, hk₀⟩ := h4 0
    have h0 := hk₀ k₀ le_rfl
    rw [neg_zero, h2.iterate_divTwoEquiv_zero k₀] at h0
    linarith
  have hf0 : f 0 = 0 := le_antisymm hf0_nonpos hf0_nonneg
  let fe : X → ℝ := fun x ↦ (1 / 2 : ℝ) * (f x + f (-x))
  have hfe_even : ∀ x : X, fe (-x) = fe x := fun x ↦ by simp only [fe, neg_neg, add_comm]
  have hfe0 : fe 0 = 0 := by simp [fe, neg_zero, hf0]
  have hfe_le_phi : ∀ x : X, 2 * fe x ≤ ϕ (x, x) := fun x ↦ by
    have hxy := h1 x (-x)
    simp only [cauchyDiff_apply, add_neg_cancel, hf0] at hxy
    dsimp only [fe]; linarith [h2phi x x]
  have hfe_le_phi_neg : ∀ x : X, 2 * fe x ≤ ϕ (-x, -x) := fun x ↦ by
    simpa [hfe_even x] using hfe_le_phi (-x)
  have hfe_super : ∀ x y : X, 2 * fe x + 2 * fe y ≤ fe (x + y) + fe (x - y) := fun x y ↦ by
    have hs := sum_four_cauchyDiff_eq f x y
    dsimp only [fe]
    linarith [h1 x y, h1 (-x) (-y), h1 x (-y), h1 (-x) y, h2phi x y, h2phi (-x) y]
  have hfe_two : ∀ x : X, 4 * fe x ≤ fe (2 • x) := fun x ↦ by
    have hxx := hfe_super x x
    rw [sub_self, hfe0, add_zero, ← two_nsmul] at hxx
    rw [two_nsmul] at hxx ⊢
    linarith
  have hfe_div_step : ∀ x : X, ϕ (x, x) = 2 * fe x ∧ 4 * fe (h2.divTwoEquiv x) = fe x :=
    fechner_additive_even_limit h2 (fun _ ↦ rfl) h1 h3 h4 hfe_le_phi hfe_le_phi_neg hfe_two
  have hfe_two_eq : ∀ x : X, fe (2 • x) = 4 * fe x := fun x ↦ by
    have h := (hfe_div_step (2 • x)).2
    rw [h2.divTwoEquiv_two_nsmul] at h
    exact h.symm
  have hfe_par : ∀ x y : X, fe (x + y) + fe (x - y) = 2 * fe x + 2 * fe y := by
    intro x y
    have h1_xy := hfe_super x y
    have h2_xy := hfe_super (x + y) (x - y)
    have e1 : (x + y) + (x - y) = 2 • x := by rw [two_nsmul]; abel
    have e2 : (x + y) - (x - y) = 2 • y := by rw [two_nsmul]; abel
    rw [e1, e2, hfe_two_eq x, hfe_two_eq y] at h2_xy
    linarith
  have hpar_raw : ∀ x y : X, (f (x + y) + f (-(x + y))) + (f (x - y) + f (-(x - y))) =
      2 * (f x + f (-x)) + 2 * (f y + f (-y)) := fun x y ↦ by
    have hp := hfe_par x y
    dsimp only [fe] at hp
    linarith
  have hphi_rel : ∀ x y : X, ϕ (x, y) = cauchyDiff f x y ∧ ϕ (x, -y) = -ϕ (x, y) :=
    fun x y ↦ four_cauchyDiff_eq_of_parallelogram h1 h2phi hpar_raw x y
  have hphi_sym : ∀ x y : X, ϕ (x, y) = ϕ (y, x) := fun x y ↦ by
    rw [(hphi_rel x y).1, (hphi_rel y x).1]
    exact cauchyDiff_comm f x y
  have hphi_eq_fe : ∀ x y : X, ϕ (x, y) = cauchyDiffProd fe (x, y) := by
    intro x y
    have hneg_cancel : ϕ (-x, -y) = ϕ (x, y) := by
      rw [(hphi_rel (-x) y).2, hphi_sym (-x) y, (hphi_rel y x).2, hphi_sym y x]
      ring
    rw [(hphi_rel x y).1, (hphi_rel (-x) (-y)).1] at hneg_cancel
    rw [(hphi_rel x y).1]
    simp only [cauchyDiffProd_apply, cauchyDiff_apply] at hneg_cancel ⊢
    rw [show -x + -y = -(x + y) by abel] at hneg_cancel
    dsimp only [fe]
    linarith
  obtain ⟨hbi_fe, _⟩ := isBiadditiveProd_cauchyDiff_of_parallelogram hfe_par
  have hphi_bi : IsBiadditiveProd ϕ := by
    refine ⟨fun x₁ x₂ y ↦ ?_, fun x y₁ y₂ ↦ ?_⟩
    · rw [hphi_eq_fe, hphi_eq_fe, hphi_eq_fe]
      exact hbi_fe.1 x₁ x₂ y
    · rw [hphi_eq_fe, hphi_eq_fe, hphi_eq_fe]
      exact hbi_fe.2 x y₁ y₂
  refine ⟨hphi_bi, hphi_sym, f - fe, ?_, fun x ↦ ?_⟩
  · rw [← cauchyDiff_eq_zero_iff_isAdditiveMap]
    intro x y
    rw [cauchyDiff_sub, Pi.sub_apply, Pi.sub_apply, ← (hphi_rel x y).1,
      ← cauchyDiffProd_eq fe x y, ← hphi_eq_fe x y, sub_self]
  · simp only [Pi.sub_apply, (hfe_div_step x).1]
    ring

end FechnerAdditive

end Function

namespace Real

section FechnerReal

/-- **Fechner's additive quadratic-remainder theorem on `ℝ`**:
if $f \colon \mathbb{R} \to \mathbb{R}$ and
$\phi \colon \mathbb{R} \times \mathbb{R} \to \mathbb{R}$
satisfy $\mathcal{C}f(x, y) \ge \phi(x, y)$, $\phi(x, -y) \ge -\phi(x, y)$,
$\phi(2x, 2x) \le 4\phi(x, x)$, and for every $x \in \mathbb{R}$ there exists $k_0 \in \mathbb{N}$
with $f(x / 2^k) + f(-x / 2^k) \ge 0$ for all $k \ge k_0$, then $\phi$ is biadditive and symmetric
and $f(x) = \tfrac{1}{2}\phi(x, x) + a(x)$ for some additive map
$a \colon \mathbb{R} \to \mathbb{R}$. -/
theorem exists_additive_and_biadditive_of_cauchyDiff_ge {f : ℝ → ℝ} {ϕ : ℝ × ℝ → ℝ}
    (h1 : ∀ x y : ℝ, ϕ (x, y) ≤ Function.cauchyDiff f x y)
    (h2 : ∀ x y : ℝ, -ϕ (x, y) ≤ ϕ (x, -y))
    (h3 : ∀ x : ℝ, ϕ (2 * x, 2 * x) ≤ 4 * ϕ (x, x))
    (h4 : ∀ x : ℝ, ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      0 ≤ f (x / (2 : ℝ) ^ k) + f ((-x) / (2 : ℝ) ^ k)) :
    Function.IsBiadditiveProd ϕ ∧ (∀ x y : ℝ, ϕ (x, y) = ϕ (y, x)) ∧
      ∃ a : ℝ → ℝ, IsAdditiveMap a ∧ ∀ x : ℝ, f x = (1 / 2 : ℝ) * ϕ (x, x) + a x :=
  Function.exists_additive_and_biadditive_of_cauchyDiff_ge
    TauCeti.IsUniquelyTwoDivisible.real_isUniquelyTwoDivisible h1 h2
    (fun x ↦ by simpa [two_nsmul, two_mul] using h3 x)
    (fun x ↦ by
      obtain ⟨k₀, hk₀⟩ := h4 x
      exact ⟨k₀, fun k hk ↦ by
        simpa [TauCeti.IsUniquelyTwoDivisible.iterate_divTwoEquiv_real, neg_div] using hk₀ k hk⟩)

end FechnerReal

section Benchmarks

private lemma cauchyDiff_sq_sub_abs (x y : ℝ) :
    2 * x * y ≤ Function.cauchyDiff (fun t : ℝ ↦ t ^ 2 - |t|) x y := by
  simp only [Function.cauchyDiff_apply]
  linarith [abs_add_le x y]

/-- **Positive subadditive benchmark**: the function $f(x) = x^2 - |x|$ and $\phi(x, y) = 2xy$ on
$\mathbb{R}$ satisfy every hypothesis of Fechner's subadditive quadratic-remainder theorem, and the
decomposed remainder $A(x) = |x|$ is subadditive, non-additive, and satisfies
$f(x) = \tfrac{1}{2}\phi(x, x) - A(x)$. -/
theorem sq_sub_abs_fechner_subadditive_witness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 - |x|
    let ϕ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 * p.2
    (∀ x y : ℝ, ϕ (x, y) ≤ Function.cauchyDiff f x y) ∧
    (∀ x y : ℝ, -ϕ (x, y) ≤ ϕ (x, -y)) ∧
    (∀ x : ℝ, Filter.limsup
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • x) : ℝ) : EReal))
      Filter.atTop < ⊤) ∧
    (∀ x y : ℝ, ((ϕ (x, y) : ℝ) : EReal) ≤ Filter.liminf
      (fun n : ℕ ↦ (((1 / (4 : ℝ) ^ n) * ϕ ((2 ^ n) • x, (2 ^ n) • y) : ℝ) : EReal))
      Filter.atTop) ∧
    (∀ x y : ℝ, ϕ (-x, -y) = ϕ (x, y)) ∧
    Subadditive (abs : ℝ → ℝ) ∧ ¬ IsAdditiveMap (abs : ℝ → ℝ) ∧
    (∀ x : ℝ, f x = (1 / 2 : ℝ) * ϕ (x, x) - |x|) := by
  refine ⟨cauchyDiff_sq_sub_abs, fun x y ↦ by simp [mul_neg], fun x ↦ ?_, fun x y ↦ ?_,
    fun x y ↦ by ring, abs_add_le, fun had ↦ ?_, fun x ↦ by ring⟩
  · have hconst : (fun n : ℕ ↦
        (((1 / (4 : ℝ) ^ n) * (2 * ((2 ^ n : ℕ) • x) * ((2 ^ n : ℕ) • x)) : ℝ) : EReal)) =
        fun _ ↦ ((2 * x ^ 2 : ℝ) : EReal) := by
      ext n
      congr 1
      rw [nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have hne : (4 : ℝ) ^ n ≠ 0 := by positivity
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      rw [h4] at hne ⊢
      field_simp [hne]
    rw [hconst, Filter.limsup_const]
    exact EReal.coe_lt_top _
  · have hconst : (fun n : ℕ ↦
        (((1 / (4 : ℝ) ^ n) * (2 * ((2 ^ n : ℕ) • x) * ((2 ^ n : ℕ) • y)) : ℝ) : EReal)) =
        fun _ ↦ ((2 * x * y : ℝ) : EReal) := by
      ext n
      congr 1
      rw [nsmul_eq_mul, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      have h4 : (4 : ℝ) ^ n = (2 : ℝ) ^ n * (2 : ℝ) ^ n := by
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]
      have hne : (2 : ℝ) ^ n * (2 : ℝ) ^ n ≠ 0 := by positivity
      rw [h4]
      field_simp [hne]
    rw [hconst, Filter.liminf_const]
  · have h0 := had 1 (-1)
    norm_num at h0

/-- **Sharpness of condition (4) in Fechner's additive theorem**: the function $f(x) = x^2 - |x|$
and $\phi(x, y) = 2xy$ on $\mathbb{R}$ satisfy conditions (1), (2), and (3), fail condition (4),
and admit no additive map $a \colon \mathbb{R} \to \mathbb{R}$ satisfying $f(x) = x^2 + a(x)$
for all $x \in \mathbb{R}$. -/
theorem sq_sub_abs_fechner_additive_sharpness :
    let f : ℝ → ℝ := fun x ↦ x ^ 2 - |x|
    let ϕ : ℝ × ℝ → ℝ := fun p ↦ 2 * p.1 * p.2
    (∀ x y : ℝ, ϕ (x, y) ≤ Function.cauchyDiff f x y) ∧
    (∀ x y : ℝ, -ϕ (x, y) ≤ ϕ (x, -y)) ∧
    (∀ x : ℝ, ϕ (2 * x, 2 * x) ≤ 4 * ϕ (x, x)) ∧
    (∃ x : ℝ, ¬ ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      0 ≤ f (x / (2 : ℝ) ^ k) + f ((-x) / (2 : ℝ) ^ k)) ∧
    (¬ ∃ a : ℝ → ℝ, IsAdditiveMap a ∧ ∀ x : ℝ, f x = x ^ 2 + a x) := by
  refine ⟨cauchyDiff_sq_sub_abs, fun x y ↦ by simp [mul_neg], fun x ↦ by ring_nf; rfl,
    ⟨1, ?_⟩, ?_⟩
  · rintro ⟨k₀, hk₀⟩
    have hval := hk₀ (max k₀ 1) (le_max_left k₀ 1)
    have hk_ge : 1 ≤ max k₀ 1 := le_max_right k₀ 1
    have hpow_ge : (2 : ℝ) ≤ (2 : ℝ) ^ max k₀ 1 := by
      have : (2 : ℕ) ^ 1 ≤ 2 ^ max k₀ 1 := Nat.pow_le_pow_right (by norm_num) hk_ge
      exact_mod_cast this
    have hpos : (0 : ℝ) < (2 : ℝ) ^ max k₀ 1 := by positivity
    have habs1 : |(1 : ℝ) / (2 : ℝ) ^ max k₀ 1| = 1 / (2 : ℝ) ^ max k₀ 1 :=
      abs_of_pos (div_pos zero_lt_one hpos)
    have habs2 : |(-1 : ℝ) / (2 : ℝ) ^ max k₀ 1| = 1 / (2 : ℝ) ^ max k₀ 1 := by
      rw [neg_div, abs_neg, habs1]
    dsimp only at hval
    rw [habs1, habs2] at hval
    have hsq : ((1 : ℝ) / (2 : ℝ) ^ max k₀ 1) ^ 2 < 1 / (2 : ℝ) ^ max k₀ 1 := by
      have hlt : 1 / (2 : ℝ) ^ max k₀ 1 < 1 := (div_lt_one hpos).mpr (by linarith)
      nlinarith [div_pos zero_lt_one hpos]
    have hsq2 : ((-1 : ℝ) / (2 : ℝ) ^ max k₀ 1) ^ 2 = ((1 : ℝ) / (2 : ℝ) ^ max k₀ 1) ^ 2 := by
      ring
    linarith
  · rintro ⟨a, ha, hfa⟩
    have ha_eq : ∀ x : ℝ, a x = -|x| := fun x ↦ by
      have hx := hfa x
      dsimp only at hx
      linarith
    have hadd := ha 1 (-1)
    rw [ha_eq, ha_eq, ha_eq] at hadd
    norm_num at hadd

end Benchmarks

end Real

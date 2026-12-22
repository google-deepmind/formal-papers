module

public import PaperLib.Algebra.LeftBrace.Basic
public import PaperLib.Algebra.LeftBrace.YangBaxter

import Mathlib.GroupTheory.Perm.Fin

/-!
# Skew Left Braces and Guarnieri--Vendramin Solutions of the Yang--Baxter Equation

This module formalizes Guarnieri--Vendramin **skew left braces** $(A, +, \cdot)$—where $(A, +)$
and $(A, \cdot)$ are (not necessarily abelian) groups on the same carrier satisfying
$a \cdot (b + c) = a \cdot b - a + a \cdot c$—together with the additive automorphism action
$\lambda : A \to \mathrm{Aut}(A, +)$, trivial skew left braces on arbitrary additive groups, the
canonical embedding of `LeftBrace` into `SkewLeftBrace`, and the Guarnieri--Vendramin construction
of bijective non-degenerate set-theoretic solutions of the Yang--Baxter equation.

## Main declarations

- `SkewLeftBrace`, `SkewLeftBrace.mul_zero`, `SkewLeftBrace.one_eq_zero`,
  `SkewLeftBrace.zero_mul`, `SkewLeftBrace.mul_neg`, `SkewLeftBrace.mul_sub`: skew left brace
  typeclass and basic identities.
- `SkewLeftBrace.lambdaFun`, `SkewLeftBrace.lambdaAddAut`, `SkewLeftBrace.lambda`,
  `SkewLeftBrace.mul_eq_add_lambdaFun`, `SkewLeftBrace.add_eq_mul_lambdaFun_inv`,
  `SkewLeftBrace.IsTrivial`, `SkewLeftBrace.isTrivial_iff_lambda_eq_one`: the $\lambda$-action
  homomorphism into `Multiplicative (AddAut A)` and triviality characterization.
- `TrivialSkewLeftBrace`, `TrivialSkewLeftBrace.instSkewLeftBrace`,
  `TrivialSkewLeftBrace.isTrivial`, `LeftBrace.toSkewLeftBrace`: trivial skew left braces on
  arbitrary (possibly non-abelian) additive groups and canonical inclusion of left braces.
- `SkewLeftBrace.rhoFun`, `SkewLeftBrace.lambdaFun_mul_rhoFun`,
  `SkewLeftBrace.lambdaFun_mul_right`, `SkewLeftBrace.rhoFun_mul`, `SkewLeftBrace.rhoFun_one`,
  `SkewLeftBrace.rhoFun_inv_rhoFun`, `SkewLeftBrace.rhoFun_rhoFun_inv`: the right map
  $\rho_b(a) = (\lambda_a(b))^{-1} \cdot a \cdot b$ and its anti-action laws.
- `SkewLeftBrace.toBraidSolution`, `SkewLeftBrace.toBraidSolutionInv`,
  `SkewLeftBrace.toBraidSolution_leftInverse`, `SkewLeftBrace.toBraidSolution_rightInverse`,
  `SkewLeftBrace.bijective_toBraidSolution`, `SkewLeftBrace.isYBESolution_toBraidSolution`,
  `SkewLeftBrace.isNondegenerateYBESolution_toBraidSolution`: Guarnieri--Vendramin bijective
  non-degenerate set-theoretic Yang--Baxter solution associated to any skew left brace.
- `SkewLeftBrace.exists_nonabelian_trivial_skewLeftBrace`,
  `SkewLeftBrace.exists_nontrivial_isTrivial`,
  `SkewLeftBrace.exists_nontrivial_not_isTrivial`: concrete non-abelian, positive, and negative
  separation witnesses.

## References

* Nishant, *Extensions and Well's type exact sequence of skew braces*, arXiv:2112.10343 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

section SkewLeftBraceDefs

/-- A **skew left brace** is a type $A$ equipped with a (not necessarily abelian) additive group
structure $(A, +)$ and a multiplicative group structure $(A, \cdot)$ satisfying the skew left
distributivity law $a \cdot (b + c) = a \cdot b - a + a \cdot c$ for all $a, b, c \in A$. -/
class SkewLeftBrace (A : Type*) extends AddGroup A, Group A where
  /-- Skew left distributivity law $a \cdot (b + c) = a \cdot b - a + a \cdot c$. -/
  mul_add : ∀ a b c : A, a * (b + c) = a * b - a + a * c

namespace SkewLeftBrace

variable {A : Type*} [SkewLeftBrace A]

/-- In any skew left brace $A$, $a \cdot 0 = a$ for all $a \in A$. -/
@[simp, grind =]
theorem mul_zero (a : A) : a * 0 = a := by
  have h := mul_add a 0 0
  rw [add_zero, sub_eq_add_neg, add_assoc] at h
  have h' : -a + a * 0 = 0 :=
    (add_left_cancel (a := a * 0) (by rw [add_zero, ← h])).symm
  rw [← add_neg_cancel_left a (a * 0), h', add_zero]

/-- In any skew left brace $A$, the multiplicative identity $1$ equals the additive identity $0$. -/
@[simp, grind =]
theorem one_eq_zero : (1 : A) = 0 := by
  have h := mul_zero (1 : A)
  rw [one_mul] at h
  exact h.symm

/-- In any skew left brace $A$, $0 \cdot a = a$ for all $a \in A$. -/
@[simp, grind =]
theorem zero_mul (a : A) : 0 * a = a := by
  rw [← one_eq_zero, one_mul]

/-- In any skew left brace $A$, $a \cdot (-b) = a - a \cdot b + a$ for all $a, b \in A$. -/
theorem mul_neg (a b : A) : a * (-b) = a - a * b + a := by
  have h := mul_add a b (-b)
  rw [add_neg_cancel, mul_zero] at h
  have h1 : a * b + (-a + a * (-b)) = a := by
    simpa only [sub_eq_add_neg, add_assoc] using h.symm
  have h2 : -a + a * (-b) = -(a * b) + a := eq_neg_add_of_add_eq h1
  rw [← add_neg_cancel_left a (a * (-b)), h2, sub_eq_add_neg, add_assoc]

/-- In any skew left brace $A$, $a \cdot (b - c) = a \cdot b - a \cdot c + a$ for all
$a, b, c \in A$. -/
theorem mul_sub (a b c : A) : a * (b - c) = a * b - a * c + a := by
  rw [sub_eq_add_neg, mul_add, mul_neg]
  simp only [sub_eq_add_neg, add_assoc, neg_add_cancel_left]

/-- For a skew left brace $A$ and $a \in A$, `SkewLeftBrace.lambdaFun` $a$ is the map
$b \mapsto -a + a \cdot b$. -/
def lambdaFun (a b : A) : A := -a + a * b

/-- Definitional equality for `SkewLeftBrace.lambdaFun`. -/
theorem lambdaFun_def (a : A) : lambdaFun a = fun b ↦ -a + a * b := rfl

@[simp, grind =]
theorem lambdaFun_apply (a b : A) : lambdaFun a b = -a + a * b := rfl

/-- In any skew left brace $A$, $a \cdot b = a + \lambda_a(b)$. -/
theorem mul_eq_add_lambdaFun (a b : A) : a * b = a + lambdaFun a b :=
  (add_neg_cancel_left a (a * b)).symm

/-- For each $a \in A$, `SkewLeftBrace.lambdaFun` $a$ is additive:
$\lambda_a(b + c) = \lambda_a(b) + \lambda_a(c)$. -/
@[grind =]
theorem lambdaFun_add (a b c : A) : lambdaFun a (b + c) = lambdaFun a b + lambdaFun a c := by
  simp only [lambdaFun_apply, mul_add, sub_eq_add_neg, add_assoc]

/-- At $0 \in A$, `SkewLeftBrace.lambdaFun` $0$ is the identity map. -/
@[grind =]
theorem lambdaFun_zero (b : A) : lambdaFun 0 b = b := by
  rw [lambdaFun_apply, neg_zero, zero_mul, zero_add]

/-- At $1 \in A$, `SkewLeftBrace.lambdaFun` $1$ is the identity map. -/
@[grind =]
theorem lambdaFun_one (b : A) : lambdaFun 1 b = b := by
  rw [one_eq_zero, lambdaFun_zero]

/-- Composition law for `SkewLeftBrace.lambdaFun`:
$\lambda_{a \cdot b}(c) = \lambda_a(\lambda_b(c))$. -/
@[grind =]
theorem lambdaFun_mul (a b c : A) : lambdaFun (a * b) c = lambdaFun a (lambdaFun b c) := by
  have h1 : a * (b * c) = a * b + lambdaFun a (lambdaFun b c) := by
    calc
      a * (b * c) = a * (b + lambdaFun b c) := by rw [← mul_eq_add_lambdaFun b c]
      _ = a * b - a + a * lambdaFun b c := mul_add a b (lambdaFun b c)
      _ = a * b + (-a + a * lambdaFun b c) := by rw [sub_eq_add_neg, add_assoc]
      _ = a * b + lambdaFun a (lambdaFun b c) := rfl
  rw [lambdaFun_apply, mul_assoc, h1, neg_add_cancel_left]

/-- In any skew left brace $A$, $a + b = a \cdot \lambda_{a^{-1}}(b)$. -/
theorem add_eq_mul_lambdaFun_inv (a b : A) : a + b = a * lambdaFun a⁻¹ b := by
  rw [mul_eq_add_lambdaFun, ← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]

/-- For every element $a$ of a skew left brace $A$, `SkewLeftBrace.lambdaAddAut` $a$ is the
additive group automorphism $b \mapsto -a + a \cdot b$ of $(A, +)$ with inverse
$b \mapsto -a^{-1} + a^{-1} \cdot b$. -/
def lambdaAddAut (a : A) : AddAut A where
  toFun := lambdaFun a
  invFun := lambdaFun a⁻¹
  left_inv b := by rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
  right_inv b := by rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]
  map_add' := lambdaFun_add a

/-- Definitional equality for `SkewLeftBrace.lambdaAddAut`. -/
theorem lambdaAddAut_def (a : A) :
    lambdaAddAut a =
      { toFun := lambdaFun a
        invFun := lambdaFun a⁻¹
        left_inv := fun b ↦ by rw [← lambdaFun_mul, inv_mul_cancel, lambdaFun_one]
        right_inv := fun b ↦ by rw [← lambdaFun_mul, mul_inv_cancel, lambdaFun_one]
        map_add' := lambdaFun_add a } := rfl

@[simp, grind =]
theorem lambdaAddAut_apply (a b : A) : lambdaAddAut a b = -a + a * b := rfl

@[simp, grind =]
theorem lambdaAddAut_symm_apply (a b : A) : (lambdaAddAut a).symm b = -a⁻¹ + a⁻¹ * b := rfl

/-- The group homomorphism `SkewLeftBrace.lambda` sending each $a \in A$ in a skew left brace
$(A, \cdot)$ to the additive automorphism `SkewLeftBrace.lambdaAddAut` $a$ in
`Multiplicative (AddAut A)`. -/
def lambda : A →* Multiplicative (AddAut A) where
  toFun a := Multiplicative.ofAdd (lambdaAddAut a)
  map_one' := by ext b; exact lambdaFun_one b
  map_mul' a b := by ext c; exact lambdaFun_mul a b c

/-- Definitional equality for `SkewLeftBrace.lambda` applied to $a \in A$. -/
theorem lambda_def (a : A) : lambda a = Multiplicative.ofAdd (lambdaAddAut a) := rfl

/-- Extracting the underlying `AddAut` of `SkewLeftBrace.lambda` $a$ yields
`SkewLeftBrace.lambdaAddAut` $a$. -/
@[grind =]
theorem toAdd_lambda (a : A) : (lambda a).toAdd = lambdaAddAut a := rfl

@[simp, grind =]
theorem lambda_apply (a b : A) : (lambda a).toAdd b = -a + a * b := rfl

variable (A) in
/-- A skew left brace $A$ is **trivial** if its multiplicative and additive operations coincide,
i.e., $a \cdot b = a + b$ for all $a, b \in A$. -/
def IsTrivial : Prop := ∀ a b : A, a * b = a + b

variable (A) in
/-- Definitional equality for `SkewLeftBrace.IsTrivial`. -/
theorem isTrivial_def : IsTrivial A = (∀ a b : A, a * b = a + b) := rfl

@[simp, grind =]
theorem isTrivial_iff : IsTrivial A ↔ ∀ a b : A, a * b = a + b := Iff.rfl

/-- A skew left brace $A$ is trivial if and only if `SkewLeftBrace.lambda` is the trivial
homomorphism (`lambda a = 1` for all $a \in A$). -/
theorem isTrivial_iff_lambda_eq_one : IsTrivial A ↔ ∀ a : A, lambda a = 1 := by
  constructor
  · intro h a
    apply Multiplicative.toAdd.injective
    ext b
    rw [toAdd_lambda, lambdaAddAut_apply, h a b, neg_add_cancel_left]
    rfl
  · intro h a b
    have hb : (lambda a).toAdd b = b :=
      congrArg (fun f : Multiplicative (AddAut A) ↦ f.toAdd b) (h a)
    rw [mul_eq_add_lambdaFun, lambdaFun_apply, ← lambda_apply, hb]

end SkewLeftBrace

/-- Type wrapper equipping an arbitrary (not necessarily abelian) additive group $G$ with the
**trivial skew left brace** structure in which $a \cdot b = a + b$ and $1 = 0$. -/
structure TrivialSkewLeftBrace (G : Type*) where
  /-- Wrap an element of $G$ into `TrivialSkewLeftBrace` $G$. -/
  ofAdd ::
  /-- Extract the underlying element of $G$ from `TrivialSkewLeftBrace` $G$. -/
  toAdd : G

namespace TrivialSkewLeftBrace

variable {G : Type*}

@[ext]
theorem ext {x y : TrivialSkewLeftBrace G} (h : x.toAdd = y.toAdd) : x = y := by
  cases x; cases y; cases h; rfl

variable (G) in
/-- Equivalence between `TrivialSkewLeftBrace` $G$ and the underlying type $G$. -/
def equiv : TrivialSkewLeftBrace G ≃ G := ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩

variable (G) in
/-- Definitional equality for `TrivialSkewLeftBrace.equiv`. -/
theorem equiv_def : equiv G = ⟨toAdd, ofAdd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := rfl

@[simp, grind =]
theorem equiv_apply (x : TrivialSkewLeftBrace G) : equiv G x = x.toAdd := rfl

@[simp, grind =]
theorem equiv_symm_apply (g : G) : (equiv G).symm g = ofAdd g := rfl

/-- Additive group structure on `TrivialSkewLeftBrace` $G$ inherited from $G$. -/
instance instAddGroup [AddGroup G] : AddGroup (TrivialSkewLeftBrace G) where
  zero := ofAdd 0
  add x y := ofAdd (x.toAdd + y.toAdd)
  neg x := ofAdd (-x.toAdd)
  sub x y := ofAdd (x.toAdd - y.toAdd)
  nsmul n x := ofAdd (n • x.toAdd)
  zsmul n x := ofAdd (n • x.toAdd)
  add_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  zero_add x := ext (zero_add x.toAdd)
  add_zero x := ext (add_zero x.toAdd)
  neg_add_cancel x := ext (neg_add_cancel x.toAdd)
  sub_eq_add_neg x y := ext (sub_eq_add_neg x.toAdd y.toAdd)
  nsmul_zero x := ext (zero_nsmul x.toAdd)
  nsmul_succ n x := ext (succ_nsmul x.toAdd n)
  zsmul_zero' x := ext (zero_zsmul x.toAdd)
  zsmul_succ' n x := ext (SubNegMonoid.zsmul_succ' n x.toAdd)
  zsmul_neg' n x := ext (SubNegMonoid.zsmul_neg' n x.toAdd)

/-- Multiplicative group structure on `TrivialSkewLeftBrace` $G$ where $x \cdot y = x + y$. -/
instance instGroup [AddGroup G] : Group (TrivialSkewLeftBrace G) where
  one := ofAdd 0
  mul x y := ofAdd (x.toAdd + y.toAdd)
  inv x := ofAdd (-x.toAdd)
  mul_assoc x y z := ext (add_assoc x.toAdd y.toAdd z.toAdd)
  one_mul x := ext (zero_add x.toAdd)
  mul_one x := ext (add_zero x.toAdd)
  inv_mul_cancel x := ext (neg_add_cancel x.toAdd)

@[simp, grind =]
theorem toAdd_zero [AddGroup G] : (0 : TrivialSkewLeftBrace G).toAdd = 0 := rfl

@[grind =]
theorem toAdd_one [AddGroup G] : (1 : TrivialSkewLeftBrace G).toAdd = 0 := rfl

@[simp, grind =]
theorem toAdd_add [AddGroup G] (x y : TrivialSkewLeftBrace G) :
    (x + y).toAdd = x.toAdd + y.toAdd := rfl

@[simp, grind =]
theorem toAdd_neg [AddGroup G] (x : TrivialSkewLeftBrace G) : (-x).toAdd = -x.toAdd := rfl

@[simp, grind =]
theorem toAdd_sub [AddGroup G] (x y : TrivialSkewLeftBrace G) :
    (x - y).toAdd = x.toAdd - y.toAdd := rfl

@[simp, grind =]
theorem toAdd_mul [AddGroup G] (x y : TrivialSkewLeftBrace G) :
    (x * y).toAdd = x.toAdd + y.toAdd := rfl

@[simp, grind =]
theorem toAdd_inv [AddGroup G] (x : TrivialSkewLeftBrace G) : x⁻¹.toAdd = -x.toAdd := rfl

/-- Any (possibly non-abelian) additive group $G$ becomes a trivial skew left brace under
$a \cdot b = a + b$. -/
instance instSkewLeftBrace [AddGroup G] : SkewLeftBrace (TrivialSkewLeftBrace G) where
  mul_add x y z := ext (by
    simp only [toAdd_mul, toAdd_add, toAdd_neg, sub_eq_add_neg, add_assoc, neg_add_cancel_left])

/-- For any additive group $G$, `TrivialSkewLeftBrace` $G$ satisfies
`SkewLeftBrace.IsTrivial`. -/
theorem isTrivial [AddGroup G] : SkewLeftBrace.IsTrivial (TrivialSkewLeftBrace G) :=
  fun _ _ ↦ ext rfl

/-- If $G$ is nontrivial, then `TrivialSkewLeftBrace` $G$ is nontrivial. -/
instance instNontrivial [Nontrivial G] : Nontrivial (TrivialSkewLeftBrace G) :=
  (equiv G).symm.injective.nontrivial

/-- If $G$ carries a `Fintype` structure, then so does `TrivialSkewLeftBrace` $G$. -/
instance instFintype [Fintype G] : Fintype (TrivialSkewLeftBrace G) :=
  Fintype.ofEquiv G (equiv G).symm

/-- If $G$ is finite, then `TrivialSkewLeftBrace` $G$ is finite. -/
instance instFinite [Finite G] : Finite (TrivialSkewLeftBrace G) :=
  Finite.of_equiv G (equiv G).symm

end TrivialSkewLeftBrace

namespace LeftBrace

/-- Every left brace $A$ is canonically a skew left brace with the same additive and
multiplicative group structures. -/
instance (priority := 100) toSkewLeftBrace {A : Type*} [LeftBrace A] : SkewLeftBrace A where
  mul_add a b c := by
    rw [LeftBrace.mul_add, sub_eq_add_neg, sub_eq_add_neg, add_assoc, add_comm (a * c) (-a),
      ← add_assoc]

end LeftBrace

end SkewLeftBraceDefs

section GuarnieriVendraminYBE

namespace SkewLeftBrace

variable {A : Type*} [SkewLeftBrace A]

/-- The right map $\rho_b(a) = (-a + a \cdot b)^{-1} \cdot a \cdot b =
(\lambda_a(b))^{-1} \cdot a \cdot b$ of a skew left brace $A$. -/
def rhoFun (b a : A) : A := (-a + a * b)⁻¹ * a * b

/-- Definitional equality for `SkewLeftBrace.rhoFun`. -/
theorem rhoFun_def (b : A) : rhoFun b = fun a ↦ (-a + a * b)⁻¹ * a * b := rfl

@[grind =]
theorem rhoFun_apply (b a : A) : rhoFun b a = (-a + a * b)⁻¹ * a * b := rfl

/-- Expression of `SkewLeftBrace.rhoFun` in terms of `SkewLeftBrace.lambdaFun`:
$\rho_b(a) = (\lambda_a(b))^{-1} \cdot (a \cdot b)$. -/
theorem rhoFun_eq_lambdaFun_inv_mul (a b : A) : rhoFun b a = (lambdaFun a b)⁻¹ * (a * b) := by
  rw [rhoFun_apply, lambdaFun_apply, mul_assoc]

/-- Fundamental factorization identity $\lambda_a(b) \cdot \rho_b(a) = a \cdot b$ in any skew left
brace $A$. -/
theorem lambdaFun_mul_rhoFun (a b : A) : lambdaFun a b * rhoFun b a = a * b := by
  rw [rhoFun_eq_lambdaFun_inv_mul, mul_inv_cancel_left]

/-- Right-multiplicative interaction of $\lambda$ and $\rho$:
$\lambda_a(b \cdot c) = \lambda_a(b) \cdot \lambda_{\rho_b(a)}(c)$. -/
theorem lambdaFun_mul_right (a b c : A) :
    lambdaFun a (b * c) = lambdaFun a b * lambdaFun (rhoFun b a) c := by
  have h1 : a * (b * c) = a + lambdaFun a b * lambdaFun (rhoFun b a) c := by
    calc
      a * (b * c) = (lambdaFun a b * rhoFun b a) * c := by rw [← mul_assoc, lambdaFun_mul_rhoFun]
      _ = lambdaFun a b * (rhoFun b a + lambdaFun (rhoFun b a) c) := by
        rw [mul_assoc, ← mul_eq_add_lambdaFun]
      _ = lambdaFun a b * rhoFun b a - lambdaFun a b +
          lambdaFun a b * lambdaFun (rhoFun b a) c := mul_add _ _ _
      _ = (a + lambdaFun a b) - lambdaFun a b +
          lambdaFun a b * lambdaFun (rhoFun b a) c := by
        rw [lambdaFun_mul_rhoFun, mul_eq_add_lambdaFun]
      _ = a + lambdaFun a b * lambdaFun (rhoFun b a) c := by rw [add_sub_cancel_right]
  rw [lambdaFun_apply, h1, neg_add_cancel_left]

/-- Anti-action law for `SkewLeftBrace.rhoFun`:
$\rho_{b \cdot c}(a) = \rho_c(\rho_b(a))$ for all $a, b, c \in A$. -/
theorem rhoFun_mul (a b c : A) : rhoFun (b * c) a = rhoFun c (rhoFun b a) := by
  apply mul_left_cancel (a := lambdaFun a (b * c))
  calc
    lambdaFun a (b * c) * rhoFun (b * c) a = (a * b) * c := by
      rw [lambdaFun_mul_rhoFun, mul_assoc]
    _ = lambdaFun a b * (rhoFun b a * c) := by rw [← lambdaFun_mul_rhoFun a b, mul_assoc]
    _ = (lambdaFun a b * lambdaFun (rhoFun b a) c) * rhoFun c (rhoFun b a) := by
      rw [← lambdaFun_mul_rhoFun (rhoFun b a) c, mul_assoc]
    _ = lambdaFun a (b * c) * rhoFun c (rhoFun b a) := by rw [← lambdaFun_mul_right]

/-- Action of $0$ under `SkewLeftBrace.rhoFun`: $\rho_0(a) = a$. -/
@[simp, grind =]
theorem rhoFun_zero (a : A) : rhoFun 0 a = a := by
  rw [rhoFun_eq_lambdaFun_inv_mul, mul_zero, lambdaFun_apply, mul_zero, neg_add_cancel,
    ← one_eq_zero, inv_one, one_mul]

/-- Action of $1$ under `SkewLeftBrace.rhoFun`: $\rho_1(a) = a$. -/
@[grind =]
theorem rhoFun_one (a : A) : rhoFun 1 a = a := by
  rw [one_eq_zero, rhoFun_zero]

/-- Left inverse cancellation for `SkewLeftBrace.rhoFun`: $\rho_{b^{-1}}(\rho_b(a)) = a$. -/
@[simp, grind =]
theorem rhoFun_inv_rhoFun (a b : A) : rhoFun b⁻¹ (rhoFun b a) = a := by
  rw [← rhoFun_mul, mul_inv_cancel, rhoFun_one]

/-- Right inverse cancellation for `SkewLeftBrace.rhoFun`: $\rho_b(\rho_{b^{-1}}(a)) = a$. -/
@[simp, grind =]
theorem rhoFun_rhoFun_inv (a b : A) : rhoFun b (rhoFun b⁻¹ a) = a := by
  rw [← rhoFun_mul, inv_mul_cancel, rhoFun_one]

variable (A) in
/-- The Guarnieri--Vendramin braid map $r_A(a, b) = (\lambda_a(b), \rho_b(a))$ associated to a
skew left brace $A$. -/
def toBraidSolution : A × A → A × A :=
  fun p ↦ (lambdaFun p.1 p.2, rhoFun p.2 p.1)

variable (A) in
/-- Definitional equality for `SkewLeftBrace.toBraidSolution`. -/
theorem toBraidSolution_def :
    toBraidSolution A = fun p ↦ (lambdaFun p.1 p.2, rhoFun p.2 p.1) := rfl

@[simp, grind =]
theorem toBraidSolution_apply (a b : A) :
    toBraidSolution A (a, b) = (lambdaFun a b, rhoFun b a) := rfl

/-- Left component map of `SkewLeftBrace.toBraidSolution` $A$. -/
@[grind =]
theorem ybeLeft_toBraidSolution (a : A) :
    YangBaxter.ybeLeft (toBraidSolution A) a = lambdaFun a := rfl

/-- Right component map of `SkewLeftBrace.toBraidSolution` $A$. -/
@[grind =]
theorem ybeRight_toBraidSolution (b : A) :
    YangBaxter.ybeRight (toBraidSolution A) b = rhoFun b := rfl

variable (A) in
/-- Explicit two-sided inverse
$r_A^{-1}(x, y) = (x \cdot y - x,\; (x \cdot y - x)^{-1} \cdot (x \cdot y))$ of the
Guarnieri--Vendramin braid solution `SkewLeftBrace.toBraidSolution` $A$. -/
def toBraidSolutionInv : A × A → A × A :=
  fun p ↦ (p.1 * p.2 - p.1, (p.1 * p.2 - p.1)⁻¹ * (p.1 * p.2))

variable (A) in
/-- Definitional equality for `SkewLeftBrace.toBraidSolutionInv`. -/
theorem toBraidSolutionInv_def :
    toBraidSolutionInv A =
      fun p ↦ (p.1 * p.2 - p.1, (p.1 * p.2 - p.1)⁻¹ * (p.1 * p.2)) := rfl

@[simp, grind =]
theorem toBraidSolutionInv_apply (x y : A) :
    toBraidSolutionInv A (x, y) = (x * y - x, (x * y - x)⁻¹ * (x * y)) := rfl

/-- `SkewLeftBrace.toBraidSolutionInv` $A$ is a left inverse to
`SkewLeftBrace.toBraidSolution` $A$. -/
theorem toBraidSolution_leftInverse :
    Function.LeftInverse (toBraidSolutionInv A) (toBraidSolution A) := by
  intro ⟨a, b⟩
  have h1 : lambdaFun a b * rhoFun b a - lambdaFun a b = a := by
    rw [lambdaFun_mul_rhoFun, mul_eq_add_lambdaFun, add_sub_cancel_right]
  refine Prod.ext h1 ?_
  dsimp only [toBraidSolution_apply, toBraidSolutionInv_apply]
  rw [h1, lambdaFun_mul_rhoFun, inv_mul_cancel_left]

/-- `SkewLeftBrace.toBraidSolutionInv` $A$ is a right inverse to
`SkewLeftBrace.toBraidSolution` $A$. -/
theorem toBraidSolution_rightInverse :
    Function.RightInverse (toBraidSolutionInv A) (toBraidSolution A) := by
  intro ⟨x, y⟩
  have hmul : (x * y - x) * ((x * y - x)⁻¹ * (x * y)) = x * y := mul_inv_cancel_left _ _
  have h1 : lambdaFun (x * y - x) ((x * y - x)⁻¹ * (x * y)) = x := by
    rw [lambdaFun_apply, hmul, neg_sub, sub_add_cancel]
  refine Prod.ext h1 ?_
  dsimp only [toBraidSolutionInv_apply, toBraidSolution_apply]
  rw [rhoFun_eq_lambdaFun_inv_mul, h1, hmul, inv_mul_cancel_left]

/-- For every skew left brace $A$, the Guarnieri--Vendramin braid map
`SkewLeftBrace.toBraidSolution` $A$ is bijective on $A \times A$. -/
theorem bijective_toBraidSolution : Function.Bijective (toBraidSolution A) :=
  ⟨toBraidSolution_leftInverse.injective, toBraidSolution_rightInverse.surjective⟩

/-- For every skew left brace $A$, `SkewLeftBrace.toBraidSolution` $A$ satisfies the set-theoretic
Yang--Baxter (braid) equation. -/
theorem isYBESolution_toBraidSolution : YangBaxter.IsYBESolution (toBraidSolution A) := by
  rw [YangBaxter.isYBESolution_iff_forall]
  intro a b c
  simp only [YangBaxter.map12_apply, YangBaxter.map23_apply, toBraidSolution_apply]
  have h1 : lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) =
      lambdaFun a (lambdaFun b c) := by
    rw [← lambdaFun_mul, lambdaFun_mul_rhoFun, lambdaFun_mul]
  have h3 : rhoFun c (rhoFun b a) =
      rhoFun (rhoFun c b) (rhoFun (lambdaFun b c) a) := by
    rw [← rhoFun_mul, ← lambdaFun_mul_rhoFun b c, rhoFun_mul]
  have hprod :
      lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) *
        rhoFun (lambdaFun (rhoFun b a) c) (lambdaFun a b) *
        rhoFun c (rhoFun b a) =
      lambdaFun a (lambdaFun b c) *
        lambdaFun (rhoFun (lambdaFun b c) a) (rhoFun c b) *
        rhoFun (rhoFun c b) (rhoFun (lambdaFun b c) a) := by
    calc
      lambdaFun (lambdaFun a b) (lambdaFun (rhoFun b a) c) *
          rhoFun (lambdaFun (rhoFun b a) c) (lambdaFun a b) *
          rhoFun c (rhoFun b a)
        = (lambdaFun a b * lambdaFun (rhoFun b a) c) * rhoFun c (rhoFun b a) := by
          rw [lambdaFun_mul_rhoFun]
      _ = lambdaFun a (b * c) * rhoFun (b * c) a := by
          rw [← lambdaFun_mul_right, ← rhoFun_mul]
      _ = a * (lambdaFun b c * rhoFun c b) := by
          rw [lambdaFun_mul_rhoFun, lambdaFun_mul_rhoFun]
      _ = lambdaFun a (lambdaFun b c) * (rhoFun (lambdaFun b c) a * rhoFun c b) := by
          rw [← mul_assoc, ← lambdaFun_mul_rhoFun a (lambdaFun b c), mul_assoc]
      _ = lambdaFun a (lambdaFun b c) *
          lambdaFun (rhoFun (lambdaFun b c) a) (rhoFun c b) *
          rhoFun (rhoFun c b) (rhoFun (lambdaFun b c) a) := by
          rw [← lambdaFun_mul_rhoFun (rhoFun (lambdaFun b c) a) (rhoFun c b), mul_assoc]
  have h2 : rhoFun (lambdaFun (rhoFun b a) c) (lambdaFun a b) =
      lambdaFun (rhoFun (lambdaFun b c) a) (rhoFun c b) := by
    rw [h1, h3] at hprod
    exact mul_left_cancel (mul_right_cancel hprod)
  exact Prod.ext h1 (Prod.ext h2 h3)

/-- For every skew left brace $A$, `SkewLeftBrace.toBraidSolution` $A$ is a non-degenerate
set-theoretic solution of the Yang--Baxter equation. -/
theorem isNondegenerateYBESolution_toBraidSolution :
    YangBaxter.IsNondegenerateYBESolution (toBraidSolution A) :=
  ⟨isYBESolution_toBraidSolution,
    fun a ↦ (lambdaAddAut a).bijective,
    fun b ↦ ⟨Function.LeftInverse.injective (fun a ↦ rhoFun_inv_rhoFun a b),
      Function.RightInverse.surjective (fun a ↦ rhoFun_rhoFun_inv a b)⟩⟩

end SkewLeftBrace

end GuarnieriVendraminYBE

section SkewLeftBraceWitnesses

namespace SkewLeftBrace

/-- Concrete witness of a trivial skew left brace whose underlying additive group is non-abelian,
built on `TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3)))`. -/
theorem exists_nonabelian_trivial_skewLeftBrace :
    ∃ (A : Type) (inst : SkewLeftBrace A),
      Nontrivial A ∧ @IsTrivial A inst ∧ ∃ x y : A, x + y ≠ y + x := by
  refine ⟨TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))), inferInstance, inferInstance,
    TrivialSkewLeftBrace.isTrivial, ?_⟩
  let s1 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  let s2 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  refine ⟨TrivialSkewLeftBrace.ofAdd (Additive.ofMul s1),
    TrivialSkewLeftBrace.ofAdd (Additive.ofMul s2), ?_⟩
  intro h
  have h0 : (s1 * s2) 0 = (s2 * s1) 0 :=
    congrArg (fun σ : Equiv.Perm (Fin 3) ↦ σ 0)
      (Additive.ofMul.injective (congrArg TrivialSkewLeftBrace.toAdd h))
  revert h0
  decide

/-- Positive non-vacuity witness: there exists a nontrivial skew left brace satisfying
`SkewLeftBrace.IsTrivial`. -/
theorem exists_nontrivial_isTrivial :
    ∃ (A : Type) (inst : SkewLeftBrace A), Nontrivial A ∧ @IsTrivial A inst :=
  ⟨TrivialSkewLeftBrace (Additive (Equiv.Perm (Fin 3))), inferInstance, inferInstance,
    TrivialSkewLeftBrace.isTrivial⟩

/-- Negative separation witness: there exists a nontrivial skew left brace not satisfying
`SkewLeftBrace.IsTrivial`, given by `ZMod4LeftBrace`. -/
theorem exists_nontrivial_not_isTrivial :
    ∃ (A : Type) (inst : SkewLeftBrace A), Nontrivial A ∧ ¬ @IsTrivial A inst :=
  ⟨ZMod4LeftBrace, inferInstance, inferInstance, ZMod4LeftBrace.not_isTrivial⟩

end SkewLeftBrace

end SkewLeftBraceWitnesses

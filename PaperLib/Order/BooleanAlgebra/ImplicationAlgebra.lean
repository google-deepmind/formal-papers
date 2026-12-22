module

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Implication Algebras and Principal-Filter Boolean Algebras

This module develops J. C. Abbott's equational theory of implication algebras (also called
Boolean implication algebras), their constant-free partial order and join-semilattice calculus,
principal-filter Boolean algebras, the `Nonempty`-guarded greatest constant, and the bridge
from `BooleanAlgebra`.

An *implication algebra* is a type `A` equipped with a binary operation `imp` ($x \cdot y$)
satisfying contraction $(x \cdot y) \cdot x = x$, quasi-commutativity
$(x \cdot y) \cdot y = (y \cdot x) \cdot x$, and exchange
$x \cdot (y \cdot z) = y \cdot (x \cdot z)$. Deliberately, `ImplicationAlgebra` does **not**
extend `LE`, `Max`, `Top`, or `Bot`, and the conversions `ImplicationAlgebra.toPartialOrder`,
`ImplicationAlgebra.toSemilatticeSup`, `ImplicationAlgebra.toOrderTop`,
`ImplicationAlgebra.iciBooleanAlgebra`, and `BooleanAlgebra.toImplicationAlgebra` are
`@[instance_reducible] def`s rather than global instances so that `BooleanAlgebra` and
`ImplicationAlgebra` coexist on the same carrier without typeclass diamonds.

Because `Empty` admits a vacuous `ImplicationAlgebra` structure (`Empty.instImplicationAlgebra`),
the universal equational calculus and the principal-filter Boolean algebra
`ImplicationAlgebra.iciBooleanAlgebra z` on `↑z` are developed completely without any
`Nonempty A` hypothesis. Only `ImplicationAlgebra.topElem` and `ImplicationAlgebra.toOrderTop`
require `[Nonempty A]`.

## Main declarations

- `ImplicationAlgebra`, `ImplicationAlgebra.ext`: Equational typeclass and extensionality.
- Constant-free calculus: `ImplicationAlgebra.imp_imp_self_left`,
  `ImplicationAlgebra.imp_self_eq_imp_imp`, `ImplicationAlgebra.imp_self_eq`,
  `ImplicationAlgebra.imp_self_imp`, `ImplicationAlgebra.imp_imp_self_right`,
  `ImplicationAlgebra.imp_eq_imp_imp_of_imp_eq_self`.
- Induced order and join: `ImplicationAlgebra.impLe`, `ImplicationAlgebra.impSup`,
  `ImplicationAlgebra.toPartialOrder`, `ImplicationAlgebra.toSemilatticeSup`.
- Relative complement, relative meet, currying/residuation, De Morgan, and distributivity:
  `ImplicationAlgebra.impCompl`, `ImplicationAlgebra.impInf`,
  `ImplicationAlgebra.imp_impInf_eq_imp_imp`, `ImplicationAlgebra.impInf_impLe_iff`,
  `ImplicationAlgebra.impCompl_impSup`, `ImplicationAlgebra.impCompl_impInf`,
  `ImplicationAlgebra.impInf_impSup_left`, `ImplicationAlgebra.impSup_impInf_left`,
  `ImplicationAlgebra.le_impSup_impInf`, `ImplicationAlgebra.imp_eq_impSup_impCompl`.
- Principal-filter Boolean algebra: `ImplicationAlgebra.iciBooleanAlgebra` with `@[simp]`
  coercion and order lemmas.
- `Nonempty`-guarded greatest element: `ImplicationAlgebra.topElem`,
  `ImplicationAlgebra.imp_self`, `ImplicationAlgebra.imp_topElem`,
  `ImplicationAlgebra.topElem_imp`, `ImplicationAlgebra.existsUnique_topElem`,
  `ImplicationAlgebra.toOrderTop`, `ImplicationAlgebra.imp_eq_imp_imp_of_imp_eq_topElem`.
- Bridge from Boolean algebras: `BooleanAlgebra.toImplicationAlgebra` and evaluation lemmas.
- Empty instance and nontrivial separation witnesses: `Empty.instImplicationAlgebra`,
  `Empty.not_exists_implicationAlgebra_topElem`,
  `ImplicationAlgebra.exists_nontrivial_implicationAlgebra`,
  `ImplicationAlgebra.exists_nontrivial_not_contraction_binop`.

## References

* Ivan Chajda, Helmut Länger, *Join-semilattices whose principal filters are pseudocomplemented
  lattices*, arXiv:2105.07276 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Definition and extensionality -/

/-- An **implication algebra** (in the sense of Abbott) is a type `A` equipped with a binary
implication operation `imp` ($x \cdot y$) satisfying contraction, quasi-commutativity, and
exchange. It deliberately does not extend `LE`, `Max`, `Top`, or `Bot` so that
`BooleanAlgebra` and `ImplicationAlgebra` can coexist on the same carrier without typeclass
diamonds. -/
class ImplicationAlgebra (A : Type*) where
  /-- The binary implication operation $x \cdot y$. -/
  imp : A → A → A
  /-- Contraction axiom: $(x \cdot y) \cdot x = x$. -/
  imp_contraction : ∀ x y : A, imp (imp x y) x = x
  /-- Quasi-commutativity axiom: $(x \cdot y) \cdot y = (y \cdot x) \cdot x$. -/
  imp_quasi_comm : ∀ x y : A, imp (imp x y) y = imp (imp y x) x
  /-- Exchange axiom: $x \cdot (y \cdot z) = y \cdot (x \cdot z)$. -/
  imp_exchange : ∀ x y z : A, imp x (imp y z) = imp y (imp x z)

namespace ImplicationAlgebra

attribute [simp, grind =] imp_contraction

/-- Two implication algebra structures on `A` coincide whenever their binary implication
operations agree pointwise. -/
@[ext] theorem ext {A : Type*} {I₁ I₂ : ImplicationAlgebra A}
    (h : ∀ x y : A, @imp A I₁ x y = @imp A I₂ x y) : I₁ = I₂ := by
  cases I₁ with | mk f₁ _ _ _ =>
  cases I₂ with | mk f₂ _ _ _ =>
  have hf : f₁ = f₂ := funext fun x ↦ funext fun y ↦ h x y
  subst hf
  rfl

/-! ### Constant-free universal equational calculus -/

section ConstantFree

variable {A : Type*} [ImplicationAlgebra A]

/-- Left self-absorption of implication: $x \cdot (x \cdot y) = x \cdot y$. -/
@[simp, grind =] theorem imp_imp_self_left (x y : A) : imp x (imp x y) = imp x y :=
  (congrArg (imp · (imp x y)) (imp_contraction x y).symm).trans (imp_contraction (imp x y) x)

/-- Diagonal invariance under right implication: $x \cdot x = (x \cdot y) \cdot (x \cdot y)$. -/
theorem imp_self_eq_imp_imp (x y : A) : imp x x = imp (imp x y) (imp x y) :=
  calc imp x x = imp (imp (imp x y) x) x := congrArg (imp · x) (imp_contraction x y).symm
    _ = imp (imp x (imp x y)) (imp x y) := imp_quasi_comm (imp x y) x
    _ = imp (imp x y) (imp x y) := by rw [imp_imp_self_left]

/-- All diagonal elements $x \cdot x$ coincide across the algebra: $x \cdot x = y \cdot y$. -/
theorem imp_self_eq (x y : A) : imp x x = imp y y :=
  calc imp x x = imp (imp x y) (imp x y) := imp_self_eq_imp_imp x y
    _ = imp (imp (imp x y) y) (imp (imp x y) y) := imp_self_eq_imp_imp (imp x y) y
    _ = imp (imp (imp y x) x) (imp (imp y x) x) := by rw [imp_quasi_comm x y]
    _ = imp (imp y x) (imp y x) := (imp_self_eq_imp_imp (imp y x) x).symm
    _ = imp y y := (imp_self_eq_imp_imp y x).symm

/-- Every diagonal element is a left identity for implication: $(y \cdot y) \cdot x = x$. -/
@[simp, grind =] theorem imp_self_imp (y x : A) : imp (imp y y) x = x := by
  rw [imp_self_eq y x]; exact imp_contraction x x

/-- Every diagonal element is a right absorbing element: $x \cdot (y \cdot y) = y \cdot y$. -/
@[simp, grind =] theorem imp_imp_self_right (x y : A) : imp x (imp y y) = imp y y := by
  rw [imp_self_eq y x, imp_imp_self_left, imp_self_eq x y]

/-! ### Induced partial order `impLe` and join `impSup` -/

/-- The canonical partial order on an implication algebra: $x \preceq y$ iff
$x \cdot y = y \cdot y$ (equivalently $x \cdot y = z \cdot z$ for any $z$). -/
def impLe (x y : A) : Prop := imp x y = imp y y

/-- Definitional equality for `ImplicationAlgebra.impLe`. -/
theorem impLe_def (x y : A) : impLe x y = (imp x y = imp y y) := rfl

@[simp, grind =] theorem impLe_iff (x y : A) : impLe x y ↔ imp x y = imp y y := Iff.rfl

/-- Reflexivity of `ImplicationAlgebra.impLe`: $x \preceq x$. -/
theorem impLe_refl (x : A) : impLe x x := rfl

/-- If $x \cdot y = z \cdot z$ for some $z$, then $x \preceq y$. -/
theorem impLe_of_imp_eq_self {x y z : A} (h : imp x y = imp z z) : impLe x y :=
  h.trans (imp_self_eq z y)

/-- If $x \preceq y$, then $x \cdot y$ equals any diagonal $z \cdot z$. -/
theorem imp_eq_self_of_impLe {x y : A} (h : impLe x y) (z : A) : imp x y = imp z z :=
  h.trans (imp_self_eq y z)

/-- Every element lies below every diagonal element: $x \preceq y \cdot y$. -/
theorem impLe_imp_self (x y : A) : impLe x (imp y y) :=
  impLe_of_imp_eq_self (imp_imp_self_right x y)

/-- A diagonal element $y \cdot y$ lies below $x$ if and only if $x = y \cdot y$. -/
theorem imp_self_impLe (y x : A) : impLe (imp y y) x ↔ x = imp y y := by
  rw [impLe_iff, imp_self_imp, imp_self_eq x y]

/-- Antisymmetry of `ImplicationAlgebra.impLe`: if $x \preceq y$ and $y \preceq x$, then $x = y$. -/
theorem impLe_antisymm {x y : A} (hxy : impLe x y) (hyx : impLe y x) : x = y :=
  calc x = imp (imp x x) x := (imp_self_imp x x).symm
    _ = imp (imp y x) x := by rw [(impLe_iff y x).mp hyx]
    _ = imp (imp x y) y := imp_quasi_comm y x
    _ = imp (imp y y) y := by rw [(impLe_iff x y).mp hxy]
    _ = y := imp_self_imp y y

/-- The derived join operation on an implication algebra: $x \oplus y := (x \cdot y) \cdot y$. -/
def impSup (x y : A) : A := imp (imp x y) y

/-- Definitional formula for `ImplicationAlgebra.impSup`: $x \oplus y = (x \cdot y) \cdot y$. -/
theorem impSup_def (x y : A) : impSup x y = imp (imp x y) y := rfl

/-- Commutativity of `ImplicationAlgebra.impSup`: $x \oplus y = y \oplus x$. -/
theorem impSup_comm (x y : A) : impSup x y = impSup y x := imp_quasi_comm x y

/-- Idempotence of `ImplicationAlgebra.impSup`: $x \oplus x = x$. -/
@[simp, grind =] theorem impSup_idem (x : A) : impSup x x = x := imp_self_imp x x

/-- If $x \preceq y$, then $x \oplus y = y$. -/
theorem impSup_eq_right_of_impLe {x y : A} (hxy : impLe x y) : impSup x y = y := by
  rw [impSup_def, (impLe_iff x y).mp hxy, imp_self_imp]

/-- If $y \preceq x$, then $x \oplus y = x$. -/
theorem impSup_eq_left_of_impLe {x y : A} (hyx : impLe y x) : impSup x y = x := by
  rw [impSup_comm, impSup_eq_right_of_impLe hyx]

/-- Transitivity of `ImplicationAlgebra.impLe`: $x \preceq y$ and $y \preceq z$ imply
$x \preceq z$. -/
theorem impLe_trans {x y z : A} (hxy : impLe x y) (hyz : impLe y z) : impLe x z := by
  have hz : z = imp (imp z y) y := (impSup_eq_left_of_impLe hyz).symm
  refine impLe_of_imp_eq_self (z := y) ?_
  calc imp x z = imp x (imp (imp z y) y) := by rw [← hz]
    _ = imp (imp z y) (imp x y) := imp_exchange x (imp z y) y
    _ = imp (imp z y) (imp y y) := by rw [(impLe_iff x y).mp hxy]
    _ = imp y y := imp_imp_self_right (imp z y) y

/-- Weakening law: $y \preceq x \cdot y$ for all $x, y \in A$. -/
theorem impLe_imp (x y : A) : impLe y (imp x y) :=
  impLe_of_imp_eq_self (z := y) (by rw [imp_exchange, imp_imp_self_right])

/-- Antitonicity of implication in its first argument: $x \preceq y$ implies
$y \cdot z \preceq x \cdot z$. -/
theorem imp_anti_left {x y : A} (hxy : impLe x y) (z : A) : impLe (imp y z) (imp x z) := by
  refine impLe_of_imp_eq_self (z := y) ?_
  calc imp (imp y z) (imp x z) = imp x (imp (imp y z) z) := imp_exchange (imp y z) x z
    _ = imp x (imp (imp z y) y) := by rw [imp_quasi_comm y z]
    _ = imp (imp z y) (imp x y) := imp_exchange x (imp z y) y
    _ = imp (imp z y) (imp y y) := by rw [(impLe_iff x y).mp hxy]
    _ = imp y y := imp_imp_self_right (imp z y) y

/-- Monotonicity of implication in its second argument: $y \preceq z$ implies
$x \cdot y \preceq x \cdot z$. -/
theorem imp_mono_right (x : A) {y z : A} (hyz : impLe y z) : impLe (imp x y) (imp x z) := by
  have hz : z = imp (imp z y) y := (impSup_eq_left_of_impLe hyz).symm
  have hxz : imp x z = imp (imp z y) (imp x y) := by
    conv_lhs => rw [hz]
    exact imp_exchange x (imp z y) y
  rw [hxz]; exact impLe_imp (imp z y) (imp x y)

/-- Generalized contraction above an element: if $x \preceq w$, then $(x \cdot y) \cdot w = w$. -/
theorem imp_imp_eq_of_impLe {x w : A} (hxw : impLe x w) (y : A) : imp (imp x y) w = w := by
  have hw : w = imp (imp w x) x := (impSup_eq_left_of_impLe hxw).symm
  calc imp (imp x y) w = imp (imp x y) (imp (imp w x) x) := by rw [← hw]
    _ = imp (imp w x) (imp (imp x y) x) := imp_exchange (imp x y) (imp w x) x
    _ = imp (imp w x) x := by rw [imp_contraction]
    _ = w := hw.symm

/-- Left upper bound law for `impSup`: $x \preceq x \oplus y$. -/
theorem impLe_impSup_left (x y : A) : impLe x (impSup x y) :=
  impLe_of_imp_eq_self (imp_exchange x (imp x y) y)

/-- Right upper bound law for `impSup`: $y \preceq x \oplus y$. -/
theorem impLe_impSup_right (x y : A) : impLe y (impSup x y) := impLe_imp (imp x y) y

/-- Least upper bound property for `impSup`: $x \preceq w$ and $y \preceq w$ imply
$x \oplus y \preceq w$. -/
theorem impSup_impLe {x y w : A} (hxw : impLe x w) (hyw : impLe y w) : impLe (impSup x y) w := by
  have h : impLe (imp (imp x y) y) (imp (imp x y) w) := imp_mono_right (imp x y) hyw
  rwa [imp_imp_eq_of_impLe hxw y] at h

/-- Universal property of `impSup`: $x \oplus y \preceq w$ iff $x \preceq w$ and $y \preceq w$. -/
theorem impSup_impLe_iff (x y w : A) : impLe (impSup x y) w ↔ impLe x w ∧ impLe y w :=
  ⟨fun h ↦ ⟨impLe_trans (impLe_impSup_left x y) h, impLe_trans (impLe_impSup_right x y) h⟩,
   fun ⟨hx, hy⟩ ↦ impSup_impLe hx hy⟩

/-- Order characterization via `impSup`: $x \preceq y$ iff $x \oplus y = y$. -/
theorem impLe_impSup_iff (x y : A) : impLe x y ↔ impSup x y = y :=
  ⟨impSup_eq_right_of_impLe, fun h ↦ h ▸ impLe_impSup_left x y⟩

/-- Associativity of `ImplicationAlgebra.impSup`:
$(x \oplus y) \oplus z = x \oplus (y \oplus z)$. -/
theorem impSup_assoc (x y z : A) : impSup (impSup x y) z = impSup x (impSup y z) := by
  apply impLe_antisymm
  · exact impSup_impLe
      (impSup_impLe (impLe_impSup_left x _)
        (impLe_trans (impLe_impSup_left y z) (impLe_impSup_right x _)))
      (impLe_trans (impLe_impSup_right y z) (impLe_impSup_right x _))
  · exact impSup_impLe
      (impLe_trans (impLe_impSup_left x y) (impLe_impSup_left _ z))
      (impSup_impLe (impLe_trans (impLe_impSup_right x y) (impLe_impSup_left _ z))
        (impLe_impSup_right _ z))

/-- Monotonicity of `impSup` in both arguments. -/
theorem impSup_mono {x₁ x₂ y₁ y₂ : A} (hx : impLe x₁ x₂) (hy : impLe y₁ y₂) :
    impLe (impSup x₁ y₁) (impSup x₂ y₂) :=
  impSup_impLe (impLe_trans hx (impLe_impSup_left x₂ y₂))
    (impLe_trans hy (impLe_impSup_right x₂ y₂))

/-- Right absorption by a diagonal element: $x \oplus (y \cdot y) = y \cdot y$. -/
@[simp, grind =] theorem impSup_imp_self_right (x y : A) : impSup x (imp y y) = imp y y :=
  impSup_eq_right_of_impLe (impLe_imp_self x y)

/-- Left absorption by a diagonal element: $(y \cdot y) \oplus x = y \cdot y$. -/
@[simp, grind =] theorem impSup_imp_self_left (x y : A) : impSup (imp y y) x = imp y y := by
  rw [impSup_comm, impSup_imp_self_right]

/-! ### Constant-free iterated implication identity -/

/-- Unconditional inequality $x \cdot y \preceq (x \cdot z) \oplus y$. -/
theorem impLe_imp_impSup (x y z : A) : impLe (imp x y) (impSup (imp x z) y) := by
  have h1 : imp (imp x z) (impSup x y) = impSup x y :=
    imp_imp_eq_of_impLe (impLe_impSup_left x y) z
  have h2 : impLe (imp (imp x z) y) (impSup x y) := by
    have h := imp_mono_right (imp x z) (impLe_impSup_right x y)
    rwa [h1] at h
  exact impLe_of_imp_eq_self (z := impSup x y)
    ((imp_exchange (imp x y) (imp (imp x z) y) y).trans h2)

/-- Constant-free material implication decomposition: if $z \preceq y$, then
$x \cdot y = (x \cdot z) \oplus y$. -/
theorem imp_eq_impSup_imp_of_impLe {y z : A} (hzy : impLe z y) (x : A) :
    imp x y = impSup (imp x z) y :=
  impLe_antisymm (impLe_imp_impSup x y z)
    (impSup_impLe (imp_mono_right x hzy) (impLe_imp x y))

/-- Constant-free iterated-implication identity: if $z \cdot y = y \cdot y$, then
$x \cdot y = ((x \cdot z) \cdot y) \cdot y$. -/
theorem imp_eq_imp_imp_of_imp_eq_self {y z : A} (hzy : imp z y = imp y y) (x : A) :
    imp x y = imp (imp (imp x z) y) y :=
  imp_eq_impSup_imp_of_impLe hzy x

/-! ### Relative complement `impCompl` and relative meet `impInf` -/

/-- Relative complement in the principal filter above $z$: $-_z x := x \cdot z$. -/
def impCompl (z x : A) : A := imp x z

/-- Definitional formula for `ImplicationAlgebra.impCompl`: $-_z x = x \cdot z$. -/
theorem impCompl_def (z x : A) : impCompl z x = imp x z := rfl

/-- Relative complement of the base point $z$: $-_z z = z \cdot z$. -/
theorem impCompl_self (z : A) : impCompl z z = imp z z := rfl

/-- Relative complement of any diagonal element $y \cdot y$ in $\uparrow z$ is $z$. -/
@[simp, grind =] theorem impCompl_imp_self (z y : A) : impCompl z (imp y y) = z := imp_self_imp y z

/-- Every relative complement $-_z x$ lies in the principal filter $\uparrow z$. -/
theorem impLe_impCompl_self (z x : A) : impLe z (impCompl z x) := impLe_imp x z

/-- Double relative complement equals join with $z$: $-_z (-_z x) = x \oplus z$. -/
theorem impCompl_impCompl_eq_impSup (z x : A) : impCompl z (impCompl z x) = impSup x z := rfl

/-- Involution of relative complement on $\uparrow z$: if $z \preceq x$, then $-_z (-_z x) = x$. -/
theorem impCompl_impCompl_of_impLe {z x : A} (hzx : impLe z x) :
    impCompl z (impCompl z x) = x := impSup_eq_left_of_impLe hzx

/-- Joining with $z$ does not change the relative complement at $z$: $-_z (x \oplus z) = -_z x$. -/
@[simp, grind =] theorem impCompl_impSup_self (z x : A) :
    impCompl z (impSup x z) = impCompl z x :=
  impSup_eq_left_of_impLe (impLe_impCompl_self z x)

/-- Antitonicity of relative complement: if $x \preceq y$, then $-_z y \preceq -_z x$. -/
theorem impCompl_anti_of_impLe {z x y : A} (hxy : impLe x y) :
    impLe (impCompl z y) (impCompl z x) := imp_anti_left hxy z

/-- On $\uparrow z$, relative complement reverses the order strictly as an equivalence:
$-_z y \preceq -_z x$ iff $x \preceq y$. -/
theorem impCompl_impLe_impCompl_iff {z x y : A} (hzx : impLe z x) (hzy : impLe z y) :
    impLe (impCompl z y) (impCompl z x) ↔ impLe x y :=
  ⟨fun h ↦ by
    have h' := impCompl_anti_of_impLe (z := z) h
    rwa [impCompl_impCompl_of_impLe hzx, impCompl_impCompl_of_impLe hzy] at h',
   impCompl_anti_of_impLe⟩

/-- Excluded middle for relative complement: $x \oplus (-_z x) = z \cdot z$ unconditionally. -/
theorem impSup_impCompl (z x : A) : impSup x (impCompl z x) = imp z z :=
  calc impSup x (impCompl z x) = imp (imp x (imp x z)) (imp x z) := rfl
    _ = imp (imp x z) (imp x z) := by rw [imp_imp_self_left]
    _ = imp z z := imp_self_eq (imp x z) z

/-- Commuted excluded middle for relative complement: $(- _z x) \oplus x = z \cdot z$. -/
theorem impCompl_sup_self (z x : A) : impSup (impCompl z x) x = imp z z := by
  rw [impSup_comm, impSup_impCompl]

/-- Relative material implication identity: if $z \preceq y$, then
$x \cdot y = (-_z x) \oplus y$. -/
theorem imp_eq_impSup_impCompl {z y : A} (hzy : impLe z y) (x : A) :
    imp x y = impSup (impCompl z x) y := imp_eq_impSup_imp_of_impLe hzy x

/-- Relative meet in the principal filter above $z$:
$x \odot_z y := (x \cdot (y \cdot z)) \cdot z$. -/
def impInf (z x y : A) : A := imp (imp x (imp y z)) z

/-- Definitional formula for `ImplicationAlgebra.impInf`:
$x \odot_z y = (x \cdot (y \cdot z)) \cdot z$. -/
theorem impInf_def (z x y : A) : impInf z x y = imp (imp x (imp y z)) z := rfl

/-- Every relative meet $x \odot_z y$ lies in the principal filter $\uparrow z$. -/
theorem impLe_impInf_self (z x y : A) : impLe z (impInf z x y) := impLe_imp (imp x (imp y z)) z

/-- Commutativity of relative meet: $x \odot_z y = y \odot_z x$. -/
theorem impInf_comm (z x y : A) : impInf z x y = impInf z y x := by
  rw [impInf_def, impInf_def, imp_exchange x y z]

/-- De Morgan expression of relative meet: $x \odot_z y = -_z ((-_z x) \oplus (-_z y))$. -/
theorem impInf_eq_impCompl_impSup_impCompl (z x y : A) :
    impInf z x y = impCompl z (impSup (impCompl z x) (impCompl z y)) :=
  congrArg (imp · z) (imp_eq_impSup_impCompl (impLe_impCompl_self z y) x)

/-- De Morgan law for relative complement over relative meet:
$-_z (x \odot_z y) = (-_z x) \oplus (-_z y)$. -/
@[simp, grind =] theorem impCompl_impInf (z x y : A) :
    impCompl z (impInf z x y) = impSup (impCompl z x) (impCompl z y) := by
  rw [impInf_eq_impCompl_impSup_impCompl]
  exact impCompl_impCompl_of_impLe
    (impLe_trans (impLe_impCompl_self z x) (impLe_impSup_left _ _))

/-- De Morgan law for relative complement over `impSup`:
$-_z (x \oplus y) = (-_z x) \odot_z (-_z y)$. -/
theorem impCompl_impSup (z x y : A) :
    impCompl z (impSup x y) = impInf z (impCompl z x) (impCompl z y) := by
  rw [impInf_eq_impCompl_impSup_impCompl, impCompl_impCompl_eq_impSup,
    impCompl_impCompl_eq_impSup]
  have h : impSup (impSup x z) (impSup y z) = impSup (impSup x y) z :=
    calc impSup (impSup x z) (impSup y z)
        = impSup x (impSup z (impSup y z)) := impSup_assoc x z (impSup y z)
      _ = impSup x (impSup (impSup y z) z) := by rw [← impSup_assoc z y z, impSup_comm z y]
      _ = impSup x (impSup y z) := by rw [impSup_assoc y z z, impSup_idem]
      _ = impSup (impSup x y) z := (impSup_assoc x y z).symm
  rw [h, impCompl_impSup_self]

/-- Associativity of relative meet: $(x \odot_z y) \odot_z w = x \odot_z (y \odot_z w)$. -/
theorem impInf_assoc (z x y w : A) :
    impInf z (impInf z x y) w = impInf z x (impInf z y w) := by
  rw [impInf_eq_impCompl_impSup_impCompl z (impInf z x y) w, impCompl_impInf, impSup_assoc,
    ← impCompl_impInf z y w, ← impInf_eq_impCompl_impSup_impCompl]

/-- Self-meet relative to $z$ evaluates to $x \oplus z$: $x \odot_z x = x \oplus z$. -/
theorem impInf_self (z x : A) : impInf z x x = impSup x z := by
  rw [impInf_eq_impCompl_impSup_impCompl, impSup_idem, impCompl_impCompl_eq_impSup]

/-- Idempotence of relative meet on $\uparrow z$: if $z \preceq x$, then $x \odot_z x = x$. -/
theorem impInf_idem_of_impLe {z x : A} (hzx : impLe z x) : impInf z x x = x := by
  rw [impInf_self, impSup_eq_left_of_impLe hzx]

/-- Left absorption by the base point $z$: $z \odot_z x = z$. -/
@[simp, grind =] theorem impInf_left_self (z x : A) : impInf z z x = z := by
  rw [impInf_def, imp_eq_self_of_impLe (impLe_imp x z) z, imp_self_imp]

/-- Right absorption by the base point $z$: $x \odot_z z = z$. -/
@[simp, grind =] theorem impInf_right_self (z x : A) : impInf z x z = z := by
  rw [impInf_comm, impInf_left_self]

/-- Left lower bound for relative meet on $\uparrow z$: $z \preceq x$ implies
$x \odot_z y \preceq x$. -/
theorem impInf_le_left {z x : A} (hzx : impLe z x) (y : A) : impLe (impInf z x y) x := by
  rw [impInf_eq_impCompl_impSup_impCompl]
  have h := impCompl_anti_of_impLe (z := z) (impLe_impSup_left (impCompl z x) (impCompl z y))
  rwa [impCompl_impCompl_of_impLe hzx] at h

/-- Right lower bound for relative meet on $\uparrow z$: $z \preceq y$ implies
$x \odot_z y \preceq y$. -/
theorem impInf_le_right {z y : A} (x : A) (hzy : impLe z y) : impLe (impInf z x y) y := by
  rw [impInf_comm]; exact impInf_le_left hzy x

/-- Greatest lower bound property for relative meet: $w \preceq x$ and $w \preceq y$ imply
$w \preceq x \odot_z y$. -/
theorem le_impInf {z w x y : A} (hwx : impLe w x) (hwy : impLe w y) :
    impLe w (impInf z x y) := by
  rw [impInf_eq_impCompl_impSup_impCompl]
  have h1 : impLe (impSup (impCompl z x) (impCompl z y)) (impCompl z w) :=
    impSup_impLe (impCompl_anti_of_impLe hwx) (impCompl_anti_of_impLe hwy)
  exact impLe_trans (impLe_impSup_left w z) (impCompl_anti_of_impLe (z := z) h1)

/-- Monotonicity of relative meet in both arguments. -/
theorem impInf_mono {z x₁ x₂ y₁ y₂ : A} (hx : impLe x₁ x₂) (hy : impLe y₁ y₂) :
    impLe (impInf z x₁ y₁) (impInf z x₂ y₂) := by
  rw [impInf_eq_impCompl_impSup_impCompl, impInf_eq_impCompl_impSup_impCompl]
  exact impCompl_anti_of_impLe (impSup_mono (impCompl_anti_of_impLe hx) (impCompl_anti_of_impLe hy))

/-- Non-contradiction for relative complement: $x \odot_z (-_z x) = z$ unconditionally. -/
@[simp, grind =] theorem impInf_impCompl (z x : A) : impInf z x (impCompl z x) = z :=
  calc impInf z x (impCompl z x) = imp (imp (imp x z) (imp x z)) z := by
        rw [impInf_def, impCompl_def, imp_exchange x (imp x z) z]
    _ = imp (imp z z) z := by rw [imp_self_eq (imp x z) z]
    _ = z := imp_self_imp z z

/-- Commuted non-contradiction for relative complement: $(- _z x) \odot_z x = z$. -/
@[simp, grind =] theorem impCompl_inf_self (z x : A) : impInf z (impCompl z x) x = z := by
  rw [impInf_comm, impInf_impCompl]

/-! ### Currying, residuation, and distributivity -/

/-- Exact currying identity on $\uparrow z$: if $z \preceq c$, then
$(a \odot_z b) \cdot c = a \cdot (b \cdot c)$. -/
theorem imp_impInf_eq_imp_imp {z c : A} (hzc : impLe z c) (a b : A) :
    imp (impInf z a b) c = imp a (imp b c) :=
  calc imp (impInf z a b) c = impSup (impCompl z (impInf z a b)) c :=
        imp_eq_impSup_impCompl hzc (impInf z a b)
    _ = impSup (impSup (impCompl z a) (impCompl z b)) c := by rw [impCompl_impInf]
    _ = impSup (impCompl z a) (impSup (impCompl z b) c) := impSup_assoc _ _ _
    _ = impSup (impCompl z a) (imp b c) := by rw [← imp_eq_impSup_impCompl hzc b]
    _ = imp a (imp b c) := (imp_eq_impSup_impCompl (impLe_trans hzc (impLe_imp b c)) a).symm

/-- Residuation (Galois connection) between relative meet and implication on $\uparrow z$:
if $z \preceq c$, then $a \odot_z b \preceq c$ iff $a \preceq b \cdot c$. -/
theorem impInf_impLe_iff {z c : A} (hzc : impLe z c) (a b : A) :
    impLe (impInf z a b) c ↔ impLe a (imp b c) := by
  rw [impLe_iff, impLe_iff, imp_impInf_eq_imp_imp hzc a b, imp_self_eq c (imp b c)]

/-- Left distributivity of relative meet over join:
$x \odot_z (y \oplus w) = (x \odot_z y) \oplus (x \odot_z w)$. -/
theorem impInf_impSup_left (z x y w : A) :
    impInf z x (impSup y w) = impSup (impInf z x y) (impInf z x w) := by
  apply impLe_antisymm
  · have hzc : impLe z (impSup (impInf z x y) (impInf z x w)) :=
      impLe_trans (impLe_impInf_self z x y) (impLe_impSup_left _ _)
    rw [impInf_comm z x (impSup y w), impInf_impLe_iff hzc, impSup_impLe_iff,
      ← impInf_impLe_iff hzc, ← impInf_impLe_iff hzc, impInf_comm z y x, impInf_comm z w x]
    exact ⟨impLe_impSup_left _ _, impLe_impSup_right _ _⟩
  · exact impSup_impLe
      (impInf_mono (impLe_refl x) (impLe_impSup_left y w))
      (impInf_mono (impLe_refl x) (impLe_impSup_right y w))

/-- Right distributivity of relative meet over join:
$(x \oplus y) \odot_z w = (x \odot_z w) \oplus (y \odot_z w)$. -/
theorem impInf_impSup_right (z x y w : A) :
    impInf z (impSup x y) w = impSup (impInf z x w) (impInf z y w) := by
  rw [impInf_comm, impInf_impSup_left, impInf_comm z w x, impInf_comm z w y]

/-- Left distributivity of join over relative meet:
$x \oplus (y \odot_z w) = (x \oplus y) \odot_z (x \oplus w)$. -/
theorem impSup_impInf_left (z x y w : A) :
    impSup x (impInf z y w) = impInf z (impSup x y) (impSup x w) := by
  have hCompl :
      impCompl z (impSup x (impInf z y w)) =
        impCompl z (impInf z (impSup x y) (impSup x w)) :=
    calc impCompl z (impSup x (impInf z y w))
        = impInf z (impCompl z x) (impSup (impCompl z y) (impCompl z w)) := by
          rw [impCompl_impSup, impCompl_impInf]
      _ = impSup (impInf z (impCompl z x) (impCompl z y))
            (impInf z (impCompl z x) (impCompl z w)) := impInf_impSup_left z _ _ _
      _ = impCompl z (impInf z (impSup x y) (impSup x w)) := by
          rw [← impCompl_impSup z x y, ← impCompl_impSup z x w, ← impCompl_impInf z]
  have h1 : impLe z (impSup x (impInf z y w)) :=
    impLe_trans (impLe_impInf_self z y w) (impLe_impSup_right x _)
  calc impSup x (impInf z y w) = impCompl z (impCompl z (impSup x (impInf z y w))) :=
        (impCompl_impCompl_of_impLe h1).symm
    _ = impCompl z (impCompl z (impInf z (impSup x y) (impSup x w))) := by rw [hCompl]
    _ = impInf z (impSup x y) (impSup x w) := impCompl_impCompl_of_impLe (impLe_impInf_self z _ _)

/-- Right distributivity of join over relative meet:
$(x \odot_z y) \oplus w = (x \oplus w) \odot_z (y \oplus w)$. -/
theorem impSup_impInf_right (z x y w : A) :
    impSup (impInf z x y) w = impInf z (impSup x w) (impSup y w) := by
  rw [impSup_comm, impSup_impInf_left, impSup_comm w x, impSup_comm w y]

/-- Distributive inequality matching `DistribLattice.le_sup_inf`:
$(x \oplus y) \odot_z (x \oplus w) \preceq x \oplus (y \odot_z w)$. -/
theorem le_impSup_impInf (z x y w : A) :
    impLe (impInf z (impSup x y) (impSup x w)) (impSup x (impInf z y w)) := by
  rw [impSup_impInf_left]; exact impLe_refl _

/-! ### Order structures and principal-filter Boolean algebras -/

/-- The partial order on an implication algebra induced by `ImplicationAlgebra.impLe`.
Registered as an `@[instance_reducible] def` (not a global instance) to avoid typeclass
diamonds with `BooleanAlgebra`. -/
@[instance_reducible]
def toPartialOrder : PartialOrder A where
  le := impLe
  le_refl := impLe_refl
  le_trans _ _ _ := impLe_trans
  le_antisymm _ _ := impLe_antisymm

/-- The order relation of `ImplicationAlgebra.toPartialOrder` coincides with `impLe`. -/
@[grind =] theorem toPartialOrder_le_iff (x y : A) :
    @LE.le A toPartialOrder.toLE x y ↔ impLe x y := Iff.rfl

/-- The join-semilattice on an implication algebra induced by `ImplicationAlgebra.impLe` and
`ImplicationAlgebra.impSup`. Registered as an `@[instance_reducible] def` (not a global
instance) to avoid typeclass diamonds with `BooleanAlgebra`. -/
@[instance_reducible]
def toSemilatticeSup : SemilatticeSup A where
  __ := toPartialOrder
  sup := impSup
  le_sup_left := impLe_impSup_left
  le_sup_right := impLe_impSup_right
  sup_le _ _ _ := impSup_impLe

/-- The binary join of `ImplicationAlgebra.toSemilatticeSup` evaluates to `impSup`. -/
@[simp, grind =] theorem toSemilatticeSup_sup (x y : A) :
    @Max.max A toSemilatticeSup.toMax x y = impSup x y := rfl

/-- `ImplicationAlgebra.toSemilatticeSup` extends `ImplicationAlgebra.toPartialOrder`
definitionally. -/
theorem toSemilatticeSup_toPartialOrder :
    (toSemilatticeSup (A := A)).toPartialOrder = toPartialOrder := rfl

/-- Every principal filter `↑z = Set.Ici z` in an implication algebra carries a canonical
`BooleanAlgebra` structure (without requiring `[Nonempty A]`, since `z` itself witnesses
nonemptiness), sharing the subtype partial order from `toPartialOrder` with join `impSup`,
meet `impInf z`, complement `impCompl z`, bottom `z`, top `imp z z`, difference
`impInf z x (impCompl z y)`, and Heyting implication `imp`. -/
@[instance_reducible]
def iciBooleanAlgebra (z : A) : BooleanAlgebra (@Set.Ici A toPartialOrder.toPreorder z) where
  __ := @Subtype.partialOrder A toPartialOrder (· ∈ @Set.Ici A toPartialOrder.toPreorder z)
  sup x y := ⟨impSup x.val y.val, impLe_trans x.property (impLe_impSup_left x.val y.val)⟩
  le_sup_left x y := impLe_impSup_left x.val y.val
  le_sup_right x y := impLe_impSup_right x.val y.val
  sup_le _ _ _ := impSup_impLe
  inf x y := ⟨impInf z x.val y.val, impLe_impInf_self z x.val y.val⟩
  inf_le_left x y := impInf_le_left x.property y.val
  inf_le_right x y := impInf_le_right x.val y.property
  le_inf _ _ _ := le_impInf
  le_sup_inf x y w := le_impSup_impInf z x.val y.val w.val
  compl x := ⟨impCompl z x.val, impLe_impCompl_self z x.val⟩
  bot := ⟨z, impLe_refl z⟩
  bot_le x := x.property
  top := ⟨imp z z, impLe_imp_self z z⟩
  le_top x := impLe_imp_self x.val z
  sdiff x y := ⟨impInf z x.val (impCompl z y.val), impLe_impInf_self z x.val (impCompl z y.val)⟩
  himp x y := ⟨imp x.val y.val, impLe_trans y.property (impLe_imp x.val y.val)⟩
  inf_compl_le_bot x := by
    change impLe (impInf z x.val (impCompl z x.val)) z; rw [impInf_impCompl]; exact impLe_refl z
  top_le_sup_compl x := by
    change impLe (imp z z) (impSup x.val (impCompl z x.val))
    rw [impSup_impCompl]; exact impLe_refl (imp z z)
  sdiff_eq _ _ := rfl
  himp_eq x y := Subtype.ext <| by
    change imp x.val y.val = impSup y.val (impCompl z x.val)
    rw [imp_eq_impSup_impCompl y.property x.val, impSup_comm]

/-- `iciBooleanAlgebra z` agrees definitionally with `Subtype.partialOrder`. -/
theorem iciBooleanAlgebra_toPartialOrder (z : A) :
    (iciBooleanAlgebra z).toPartialOrder =
      @Subtype.partialOrder A toPartialOrder (· ∈ @Set.Ici A toPartialOrder.toPreorder z) := rfl

/-- Order characterization on `iciBooleanAlgebra z`: `x ≤ y` iff `x.1 · y.1 = y.1 · y.1`. -/
@[simp, grind =] theorem iciBooleanAlgebra_le_iff {z : A}
    (x y : @Set.Ici A toPartialOrder.toPreorder z) :
    @LE.le _ (iciBooleanAlgebra z).toLE x y ↔ imp x.val y.val = imp y.val y.val := Iff.rfl

/-- Order characterization on `iciBooleanAlgebra z` in terms of `impLe`. -/
theorem iciBooleanAlgebra_le_iff_impLe {z : A}
    (x y : @Set.Ici A toPartialOrder.toPreorder z) :
    @LE.le _ (iciBooleanAlgebra z).toLE x y ↔ impLe x.val y.val := Iff.rfl

/-- Underlying element of binary join in `iciBooleanAlgebra z`. -/
@[simp, grind =] theorem iciBooleanAlgebra_coe_sup {z : A}
    (x y : @Set.Ici A toPartialOrder.toPreorder z) :
    (@Max.max _ (iciBooleanAlgebra z).toMax x y).val = impSup x.val y.val := rfl

/-- Underlying element of binary meet in `iciBooleanAlgebra z`. -/
@[simp, grind =] theorem iciBooleanAlgebra_coe_inf {z : A}
    (x y : @Set.Ici A toPartialOrder.toPreorder z) :
    (@Min.min _ (iciBooleanAlgebra z).toMin x y).val = impInf z x.val y.val := rfl

/-- Underlying element of relative complement in `iciBooleanAlgebra z`. -/
@[simp, grind =] theorem iciBooleanAlgebra_coe_compl {z : A}
    (x : @Set.Ici A toPartialOrder.toPreorder z) :
    (@Compl.compl _ (iciBooleanAlgebra z).toCompl x).val = impCompl z x.val := rfl

/-- Underlying element of bottom in `iciBooleanAlgebra z`. -/
@[simp] theorem iciBooleanAlgebra_coe_bot (z : A) :
    (@Bot.bot _ (iciBooleanAlgebra z).toBot).val = z := rfl

/-- Underlying element of top in `iciBooleanAlgebra z`. -/
@[simp] theorem iciBooleanAlgebra_coe_top (z : A) :
    (@Top.top _ (iciBooleanAlgebra z).toTop).val = imp z z := rfl

/-- Underlying element of relative difference in `iciBooleanAlgebra z`. -/
@[simp, grind =] theorem iciBooleanAlgebra_coe_sdiff {z : A}
    (x y : @Set.Ici A toPartialOrder.toPreorder z) :
    (@SDiff.sdiff _ (iciBooleanAlgebra z).toSDiff x y).val = impInf z x.val (impCompl z y.val) :=
      rfl

/-- Underlying element of Heyting implication in `iciBooleanAlgebra z`. -/
@[simp, grind =] theorem iciBooleanAlgebra_coe_himp {z : A}
    (x y : @Set.Ici A toPartialOrder.toPreorder z) :
    (@HImp.himp _ (iciBooleanAlgebra z).toHImp x y).val = imp x.val y.val := rfl

end ConstantFree

/-! ### `Nonempty`-guarded greatest constant `topElem` -/

section TopElem

variable (A : Type*) [ImplicationAlgebra A] [Nonempty A] in
/-- The unique greatest constant $c_1 = x \cdot x$ of a nonempty implication algebra `A`. -/
noncomputable def topElem : A :=
  imp (Classical.arbitrary A) (Classical.arbitrary A)

variable {A : Type*} [ImplicationAlgebra A] [Nonempty A]

/-- Every diagonal element $x \cdot x$ equals `topElem A` in a nonempty implication algebra. -/
@[simp, grind =] theorem imp_self (x : A) : imp x x = topElem A :=
  imp_self_eq x (Classical.arbitrary A)

/-- Right absorption by `topElem A`: $x \cdot c_1 = c_1$. -/
@[simp, grind =] theorem imp_topElem (x : A) : imp x (topElem A) = topElem A :=
  imp_imp_self_right x (Classical.arbitrary A)

/-- Left identity law for `topElem A`: $c_1 \cdot x = x$. -/
@[simp, grind =] theorem topElem_imp (x : A) : imp (topElem A) x = x :=
  imp_self_imp (Classical.arbitrary A) x

/-- Every nonempty implication algebra admits a unique constant $c_1 \in A$ satisfying
$x \cdot x = c_1$, $x \cdot c_1 = c_1$, and $c_1 \cdot x = x$ for all $x \in A$. -/
theorem existsUnique_topElem :
    ∃! c₁ : A, ∀ x : A, imp x x = c₁ ∧ imp x c₁ = c₁ ∧ imp c₁ x = x := by
  refine ⟨topElem A, fun x ↦ ⟨imp_self x, imp_topElem x, topElem_imp x⟩, fun c₁ hc₁ ↦ ?_⟩
  obtain ⟨a⟩ := ‹Nonempty A›
  exact (hc₁ a).1.symm.trans (imp_self a)

/-- Characterization of `impLe` via `topElem A`: $x \preceq y$ iff $x \cdot y = c_1$. -/
@[grind =] theorem impLe_iff_eq_topElem (x y : A) : impLe x y ↔ imp x y = topElem A := by
  rw [impLe_iff, imp_self]

/-- Every element lies below `topElem A`: $x \preceq c_1$. -/
theorem impLe_topElem (x : A) : impLe x (topElem A) := by
  rw [impLe_iff_eq_topElem, imp_topElem]

/-- `topElem A` lies below $x$ if and only if $x = c_1$. -/
theorem topElem_impLe_iff (x : A) : impLe (topElem A) x ↔ x = topElem A := by
  rw [impLe_iff_eq_topElem, topElem_imp]

/-- Right absorption of `impSup` by `topElem A`: $x \oplus c_1 = c_1$. -/
@[simp, grind =] theorem impSup_topElem (x : A) : impSup x (topElem A) = topElem A :=
  impSup_eq_right_of_impLe (impLe_topElem x)

/-- Left absorption of `impSup` by `topElem A`: $c_1 \oplus x = c_1$. -/
@[simp, grind =] theorem topElem_impSup (x : A) : impSup (topElem A) x = topElem A := by
  rw [impSup_comm, impSup_topElem]

/-- Relative complement of `topElem A` at $z$ equals $z$. -/
@[simp, grind =] theorem impCompl_topElem (z : A) : impCompl z (topElem A) = z := topElem_imp z

/-- Relative meet with `topElem A` on the left evaluates to $x \oplus z$. -/
@[simp, grind =] theorem impInf_topElem_left (z x : A) : impInf z (topElem A) x = impSup x z := by
  rw [impInf_def, topElem_imp, impSup_def]

/-- Relative meet with `topElem A` on the right evaluates to $x \oplus z$. -/
@[simp, grind =] theorem impInf_topElem_right (z x : A) : impInf z x (topElem A) = impSup x z := by
  rw [impInf_comm, impInf_topElem_left]

/-- Every nonempty implication algebra carries an `OrderTop` structure over `toPartialOrder`
with top element `topElem A`. Registered as an `@[instance_reducible] def` (not a global
instance) to avoid typeclass diamonds with `BooleanAlgebra`. -/
@[instance_reducible]
noncomputable def toOrderTop : @OrderTop A toPartialOrder.toLE :=
  @OrderTop.mk A toPartialOrder.toLE ⟨topElem A⟩ impLe_topElem

/-- The top element of `ImplicationAlgebra.toOrderTop` equals `topElem A`. -/
@[simp, grind =] theorem toOrderTop_top : @Top.top A toOrderTop.toTop = topElem A := rfl

/-- Iterated-implication identity using `topElem A`: if $z \cdot y = c_1$, then
$x \cdot y = ((x \cdot z) \cdot y) \cdot y$. -/
theorem imp_eq_imp_imp_of_imp_eq_topElem {y z : A} (hzy : imp z y = topElem A) (x : A) :
    imp x y = imp (imp (imp x z) y) y :=
  imp_eq_impSup_imp_of_impLe ((impLe_iff_eq_topElem z y).mpr hzy) x

end TopElem

end ImplicationAlgebra

/-! ### Bridge from `BooleanAlgebra` -/

namespace BooleanAlgebra

variable {B : Type*} [BooleanAlgebra B]

/-- Every `BooleanAlgebra` induces an `ImplicationAlgebra` structure under material implication
$x \cdot y := x^{\mathrm{c}} \sqcup y$. Registered as an `@[instance_reducible] def` (not a
global instance) to avoid typeclass diamonds. -/
@[instance_reducible]
def toImplicationAlgebra : ImplicationAlgebra B where
  imp x y := xᶜ ⊔ y
  imp_contraction x y := by rw [compl_sup, compl_compl, sup_comm, sup_inf_self]
  imp_quasi_comm x y := by
    have h (a b : B) : (aᶜ ⊔ b)ᶜ ⊔ b = a ⊔ b := by
      rw [compl_sup, compl_compl, sup_inf_right, compl_sup_eq_top, inf_top_eq]
    rw [h x y, h y x, sup_comm]
  imp_exchange x y z := by rw [sup_left_comm]

/-- Evaluation of `ImplicationAlgebra.imp` on `BooleanAlgebra.toImplicationAlgebra`. -/
@[simp, grind =] theorem toImplicationAlgebra_imp (x y : B) :
    @ImplicationAlgebra.imp B toImplicationAlgebra x y = xᶜ ⊔ y := rfl

/-- Left implication from $\bot$ on `BooleanAlgebra.toImplicationAlgebra` evaluates to $\top$. -/
theorem toImplicationAlgebra_bot_imp (x : B) :
    @ImplicationAlgebra.imp B toImplicationAlgebra ⊥ x = ⊤ := by
  change (⊥ : B)ᶜ ⊔ x = ⊤; rw [compl_bot, top_sup_eq]

/-- On `BooleanAlgebra.toImplicationAlgebra`, `ImplicationAlgebra.impLe` coincides with the
Boolean algebra partial order $\le$. (Tagged `@[grind =]` rather than `@[simp]` so that `simpNF`
stays clean alongside `@[simp] ImplicationAlgebra.impLe_iff`.) -/
@[grind =] theorem toImplicationAlgebra_impLe_iff (x y : B) :
    @ImplicationAlgebra.impLe B toImplicationAlgebra x y ↔ x ≤ y := by
  change xᶜ ⊔ y = yᶜ ⊔ y ↔ x ≤ y
  rw [compl_sup_eq_top, sup_comm, ← himp_eq, himp_eq_top_iff]

/-- On `BooleanAlgebra.toImplicationAlgebra`, `impSup` coincides with Boolean join $\sqcup$. -/
@[simp, grind =] theorem toImplicationAlgebra_impSup (x y : B) :
    @ImplicationAlgebra.impSup B toImplicationAlgebra x y = x ⊔ y := by
  change (xᶜ ⊔ y)ᶜ ⊔ y = x ⊔ y
  rw [compl_sup, compl_compl, sup_inf_right, compl_sup_eq_top, inf_top_eq]

/-- On `BooleanAlgebra.toImplicationAlgebra`, `impCompl` evaluates to $x^{\mathrm{c}} \sqcup z$. -/
@[simp, grind =] theorem toImplicationAlgebra_impCompl (z x : B) :
    @ImplicationAlgebra.impCompl B toImplicationAlgebra z x = xᶜ ⊔ z := rfl

/-- On `BooleanAlgebra.toImplicationAlgebra`, `impInf` evaluates to $(x \sqcap y) \sqcup z$. -/
@[simp, grind =] theorem toImplicationAlgebra_impInf (z x y : B) :
    @ImplicationAlgebra.impInf B toImplicationAlgebra z x y = (x ⊓ y) ⊔ z := by
  change (xᶜ ⊔ (yᶜ ⊔ z))ᶜ ⊔ z = (x ⊓ y) ⊔ z
  rw [compl_sup, compl_sup, compl_compl, compl_compl, ← inf_assoc, sup_inf_right,
    compl_sup_eq_top, inf_top_eq]

/-- On `BooleanAlgebra.toImplicationAlgebra`, `ImplicationAlgebra.topElem` equals $\top$. -/
@[simp, grind =] theorem toImplicationAlgebra_topElem :
    @ImplicationAlgebra.topElem B toImplicationAlgebra ⟨⊥⟩ = ⊤ := by
  have h := @ImplicationAlgebra.imp_self B toImplicationAlgebra ⟨⊥⟩ ⊥
  rw [toImplicationAlgebra_imp, compl_bot, top_sup_eq] at h
  exact h.symm

end BooleanAlgebra

/-! ### Empty counterexample instance and nontrivial separation witnesses -/

namespace Empty

/-- The empty type carries a vacuous `ImplicationAlgebra` structure, demonstrating that an
equational implication algebra need not contain a top constant without a `Nonempty` hypothesis. -/
instance instImplicationAlgebra : ImplicationAlgebra Empty where
  imp x _ := x.elim
  imp_contraction x := x.elim
  imp_quasi_comm x := x.elim
  imp_exchange x := x.elim

/-- No constant $c_1 \in \mathrm{Empty}$ exists satisfying the diagonal top equation. -/
theorem not_exists_implicationAlgebra_topElem :
    ¬ ∃ c₁ : Empty, ∀ x : Empty, ImplicationAlgebra.imp x x = c₁ :=
  fun ⟨c₁, _⟩ ↦ c₁.elim

end Empty

namespace ImplicationAlgebra

/-- Positive nontrivial witness: `Bool` carries an `ImplicationAlgebra` structure whose
implication operation is non-constant (`imp true false ≠ imp false false`). -/
theorem exists_nontrivial_implicationAlgebra :
    ∃ I : ImplicationAlgebra Bool,
      Nontrivial Bool ∧ ∃ x₁ y₁ x₂ y₂ : Bool, @imp Bool I x₁ y₁ ≠ @imp Bool I x₂ y₂ :=
  ⟨BooleanAlgebra.toImplicationAlgebra, inferInstance, true, false, false, false, by decide⟩

/-- Negative nontrivial witness: Boolean NOR `fun x y ↦ !(x || y)` on `Bool` violates both
contraction and quasi-commutativity, and therefore does not define an `ImplicationAlgebra`. -/
theorem exists_nontrivial_not_contraction_binop :
    ∃ op : Bool → Bool → Bool,
      Nontrivial Bool ∧
      (∃ x y : Bool, op (op x y) x ≠ x) ∧
      (∃ x y : Bool, op (op x y) y ≠ op (op y x) x) ∧
      (¬ ∃ I : ImplicationAlgebra Bool, ∀ x y : Bool, @imp Bool I x y = op x y) := by
  refine ⟨fun x y ↦ !(x || y), inferInstance, ⟨true, true, by decide⟩,
    ⟨true, false, by decide⟩, ?_⟩
  rintro ⟨I, hI⟩
  have h1 := I.imp_contraction true true
  rw [hI, hI] at h1
  exact absurd h1 (by decide)

end ImplicationAlgebra

module

public import PaperLib.Order.Lattice.InvolutionLattice
public import PaperLib.Order.Lattice.ResiduatedLattice

/-!
# Involutive Residuated Lattices, Fully Distributive Laws, and CNF Normal Form

This module develops the algebraic theory of cyclic involutive residuated lattices and fully
distributive involutive residuated lattices:

1. **Cyclic and dualizing elements of residuated lattices**:
   - `ResiduatedLattice.IsCyclic` ($f / a = a \backslash f$) and `ResiduatedLattice.IsDualizing`
     ($f / (a \backslash f) = a$ and $(f / a) \backslash f = a$).
   - `PointedResiduatedLattice`: residuated lattices equipped with a distinguished constant
     `zeroPt`.
2. **Involutive residuated lattices (`InvolutiveResiduatedLattice`) and term-equivalence**:
   - An involution lattice and monoid satisfying the involutive residuation laws
     $a \cdot b \le c \iff b \le (c' \cdot a)' \iff a \le (b \cdot c')'$.
   - Canonical `ResiduatedLattice` instance `InvolutiveResiduatedLattice.toResiduatedLattice`
     with $a \backslash b = (b' \cdot a)'$ and $b / a = (a \cdot b')'$, showing that $1'$ is
     cyclic and dualizing (`isCyclic_inv_one`, `isDualizing_inv_one`) with $a \backslash 1' = a'$.
   - Inverse construction `InvolutiveResiduatedLattice.ofCyclicDualizing` recovering an involutive
     residuated lattice from any cyclic dualizing element $f$ of a residuated lattice, with
     $a' = a \backslash f$ and $1' = f$.
3. **Fully distributive involutive residuated lattices**
   (`FullyDistribInvolutiveResiduatedLattice`):
   - Distributive involutive residuated lattices in which multiplication also distributes over
     binary meets on both sides, together with two-sided distribution lemmas `mul_inf_mul` and
     `mul_sup_mul`.
4. **Term algebra and conjunctive normal form (CNF)**:
   - General terms `IRLTerm α`, meet/join-free basic terms `BasicIRLTerm α`, evaluation
     (`IRLTerm.eval`, `BasicIRLTerm.eval`), equational/inequational validity
     (`IRLTerm.SatisfiesEq`, `IRLTerm.SatisfiesLe`), and reductions between equations and
     $1 \le t$ inequalities (`satisfiesLe_iff_satisfiesEq_inf`,
     `satisfiesEq_iff_satisfiesLe_one_ldiv`).
   - Computable CNF transformation `IRLTerm.toCNF` producing a nonempty list of nonempty clauses
     of `BasicIRLTerm α` such that every term evaluates identically to its CNF in any fully
     distributive involutive residuated lattice (`eval_cnfTerm_toCNF`, `satisfiesEq_toCNF`,
     `satisfiesLe_one_iff_forall_toCNF`).
5. **Concrete model**:
   - `ResiduatedLattice.IntRL` carries a canonical `FullyDistribInvolutiveResiduatedLattice`
     structure with $x' = -x$, providing a nontrivial non-vacuity witness.

## Main declarations

- `ResiduatedLattice.IsCyclic`, `ResiduatedLattice.IsDualizing`, `PointedResiduatedLattice`:
  cyclic and dualizing constants in residuated lattices and pointed residuated lattices.
- `InvolutiveResiduatedLattice`, `InvolutiveResiduatedLattice.toResiduatedLattice`,
  `InvolutiveResiduatedLattice.ofCyclicDualizing`, `InvolutiveResiduatedLattice.isCyclic_inv_one`,
  `InvolutiveResiduatedLattice.isDualizing_inv_one`: involutive residuated lattices and their
  term-equivalence with cyclic-dualizing pointed residuated lattices.
- `FullyDistribInvolutiveResiduatedLattice`,
  `FullyDistribInvolutiveResiduatedLattice.mul_inf_mul`,
  `FullyDistribInvolutiveResiduatedLattice.mul_sup_mul`: fully distributive involutive residuated
  lattices.
- `IRLTerm`, `BasicIRLTerm`, `IRLTerm.eval`, `IRLTerm.SatisfiesEq`, `IRLTerm.SatisfiesLe`,
  `IRLTerm.toCNF`, `IRLTerm.eval_cnfTerm_toCNF`, `IRLTerm.satisfiesEq_toCNF`,
  `IRLTerm.satisfiesLe_one_iff_forall_toCNF`: term language, semantics, and CNF normal form.
- `ResiduatedLattice.IntRL.instFullyDistribInvolutiveResiduatedLattice`,
  `FullyDistribInvolutiveResiduatedLattice.exists_nontrivial`: concrete nontrivial integer model.

## References

* Sam van Gool, Adrien Guatto, George Metcalfe, Simon Santschi, *Deciding Equations in the Time
  Warp Algebra*, arXiv:2302.04668 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

section CyclicDualizingAndPointed

namespace ResiduatedLattice

variable {L : Type*} [ResiduatedLattice L]

/-- An element $f$ of a residuated lattice is **cyclic** if $f / a = a \backslash f$ for all
$a \in L$. -/
@[expose]
def IsCyclic (f : L) : Prop :=
  ∀ a : L, rdiv f a = ldiv a f

/-- Definitional unfolding of `PaperLib.ResiduatedLattice.IsCyclic`. -/
@[grind =]
lemma isCyclic_iff {f : L} : IsCyclic f ↔ ∀ a : L, rdiv f a = ldiv a f := Iff.rfl

/-- An element $f$ of a residuated lattice is **dualizing** if $f / (a \backslash f) = a$ and
$(f / a) \backslash f = a$ for all $a \in L$. -/
@[expose]
def IsDualizing (f : L) : Prop :=
  ∀ a : L, rdiv f (ldiv a f) = a ∧ ldiv (rdiv f a) f = a

/-- Definitional unfolding of `PaperLib.ResiduatedLattice.IsDualizing`. -/
@[grind =]
lemma isDualizing_iff {f : L} :
    IsDualizing f ↔ ∀ a : L, rdiv f (ldiv a f) = a ∧ ldiv (rdiv f a) f = a := Iff.rfl

/-- Left dualizing identity $f / (a \backslash f) = a$ from
`PaperLib.ResiduatedLattice.IsDualizing`. -/
lemma IsDualizing.rdiv_ldiv {f : L} (hf : IsDualizing f) (a : L) :
    rdiv f (ldiv a f) = a := (hf a).1

/-- Right dualizing identity $(f / a) \backslash f = a$ from
`PaperLib.ResiduatedLattice.IsDualizing`. -/
lemma IsDualizing.ldiv_rdiv {f : L} (hf : IsDualizing f) (a : L) :
    ldiv (rdiv f a) f = a := (hf a).2

end ResiduatedLattice

/-- A **pointed residuated lattice** is a residuated lattice equipped with a distinguished
constant `zeroPt` (often denoted $0$ or $f$ in the literature). -/
class PointedResiduatedLattice (L : Type*) extends ResiduatedLattice L where
  /-- The distinguished constant of a pointed residuated lattice. -/
  zeroPt : L

end CyclicDualizingAndPointed

section InvolutiveResiduatedLatticeClass

/-- A (cyclic) **involutive residuated lattice** is an algebra
$\langle L; \sqcap, \sqcup, \cdot, 1, \cdot' \rangle$ that is simultaneously an involution lattice
and a monoid satisfying the involutive residuation laws
$a \cdot b \le c \iff b \le (c' \cdot a)'$ and $a \cdot b \le c \iff a \le (b \cdot c')'$. -/
class InvolutiveResiduatedLattice (L : Type*) extends InvolutionLattice L where
  /-- Underlying monoid structure of the involutive residuated lattice. -/
  toMonoid : Monoid L := by infer_instance
  /-- Left involutive residuation law: $a \cdot b \le c \iff b \le (c' \cdot a)'$. -/
  mul_le_iff_le_inv_mul :
    let _ : Monoid L := toMonoid
    ∀ a b c : L, a * b ≤ c ↔ b ≤ InvolutionLattice.inv (InvolutionLattice.inv c * a)
  /-- Right involutive residuation law: $a \cdot b \le c \iff a \le (b \cdot c')'$. -/
  mul_le_iff_le_mul_inv :
    let _ : Monoid L := toMonoid
    ∀ a b c : L, a * b ≤ c ↔ a ≤ InvolutionLattice.inv (b * InvolutionLattice.inv c)

namespace InvolutiveResiduatedLattice

variable {L : Type*} [InvolutiveResiduatedLattice L]

/-- Every `InvolutiveResiduatedLattice` is canonically a `ResiduatedLattice` with residuals
$a \backslash b = (b' \cdot a)'$ and $b / a = (a \cdot b')'$. -/
instance toResiduatedLattice : ResiduatedLattice L :=
  let _ : Monoid L := InvolutiveResiduatedLattice.toMonoid (L := L)
  { toLattice := inferInstance
    toMonoid := InvolutiveResiduatedLattice.toMonoid
    ldiv := fun a b ↦ InvolutionLattice.inv (InvolutionLattice.inv b * a)
    rdiv := fun b a ↦ InvolutionLattice.inv (a * InvolutionLattice.inv b)
    mul_le_iff_le_rdiv := fun a b c ↦ mul_le_iff_le_mul_inv a b c
    mul_le_iff_le_ldiv := fun a b c ↦ mul_le_iff_le_inv_mul a b c }

/-- Definitional formula for left division in an involutive residuated lattice:
$a \backslash b = (b' \cdot a)'$. -/
lemma ldiv_eq_inv_mul (a b : L) :
    ldiv a b = InvolutionLattice.inv (InvolutionLattice.inv b * a) := rfl

/-- Definitional formula for right division in an involutive residuated lattice:
$b / a = (a \cdot b')'$. -/
lemma rdiv_eq_mul_inv (b a : L) :
    rdiv b a = InvolutionLattice.inv (a * InvolutionLattice.inv b) := rfl

/-- Left division by $1'$ recovers the involution: $a \backslash 1' = a'$. -/
@[simp, grind =]
lemma ldiv_inv_one (a : L) :
    ldiv a (InvolutionLattice.inv (1 : L)) = InvolutionLattice.inv a := by
  rw [ldiv_eq_inv_mul, InvolutionLattice.inv_inv, one_mul]

/-- Right division of $1'$ recovers the involution: $1' / a = a'$. -/
@[simp, grind =]
lemma rdiv_inv_one (a : L) :
    rdiv (InvolutionLattice.inv (1 : L)) a = InvolutionLattice.inv a := by
  rw [rdiv_eq_mul_inv, InvolutionLattice.inv_inv, mul_one]

/-- In any involutive residuated lattice, $1'$ is a cyclic element: $1' / a = a \backslash 1'$. -/
theorem isCyclic_inv_one : ResiduatedLattice.IsCyclic (InvolutionLattice.inv (1 : L)) := by
  intro a
  rw [rdiv_inv_one, ldiv_inv_one]

/-- In any involutive residuated lattice, $1'$ is a dualizing element. -/
theorem isDualizing_inv_one : ResiduatedLattice.IsDualizing (InvolutionLattice.inv (1 : L)) := by
  intro a
  simp only [ldiv_inv_one, rdiv_inv_one, InvolutionLattice.inv_inv, and_self]

/-- Multiplication distributes over binary joins on the left in an involutive residuated
lattice. -/
theorem mul_sup (a b c : L) : a * (b ⊔ c) = a * b ⊔ a * c :=
  _root_.ResiduatedLattice.mul_sup a b c

/-- Multiplication distributes over binary joins on the right in an involutive residuated
lattice. -/
theorem sup_mul (a b c : L) : (a ⊔ b) * c = a * c ⊔ b * c :=
  _root_.ResiduatedLattice.sup_mul a b c

/-- Every involutive residuated lattice gives a pointed residuated lattice with distinguished
constant $1'$. -/
@[expose, instance_reducible]
def toPointedResiduatedLattice : PointedResiduatedLattice L where
  zeroPt := InvolutionLattice.inv (1 : L)

/-- The distinguished constant of `toPointedResiduatedLattice` is $1'$. -/
@[simp, grind =]
lemma zeroPt_toPointedResiduatedLattice :
    @PointedResiduatedLattice.zeroPt L toPointedResiduatedLattice =
      InvolutionLattice.inv (1 : L) := rfl

end InvolutiveResiduatedLattice

section OfCyclicDualizing

namespace InvolutiveResiduatedLattice

variable {L : Type*} [ResiduatedLattice L]

/-- Construct an `InvolutiveResiduatedLattice` from a `ResiduatedLattice` equipped with a cyclic
dualizing element $f$, defining the involution by $a' = a \backslash f$ ($= f / a$). -/
@[expose, instance_reducible]
def ofCyclicDualizing (f : L) (hcyc : ResiduatedLattice.IsCyclic f)
    (hdual : ResiduatedLattice.IsDualizing f) : InvolutiveResiduatedLattice L where
  inv a := ldiv a f
  inv_antitone _ _ hab := ResiduatedLattice.ldiv_anti_left hab f
  inv_inv a := by
    rw [← hcyc a]
    exact hdual.ldiv_rdiv a
  mul_le_iff_le_inv_mul a b c := by
    have hinv : ldiv (ldiv c f * a) f = ldiv a c := by
      rw [← ResiduatedLattice.ldiv_ldiv, ← hcyc (ldiv c f), hdual.rdiv_ldiv c]
    rw [hinv]
    exact ResiduatedLattice.mul_le_iff_le_ldiv a b c
  mul_le_iff_le_mul_inv a b c := by
    have hinv : ldiv (b * ldiv c f) f = rdiv c b := by
      rw [← hcyc (b * ldiv c f), ← ResiduatedLattice.rdiv_rdiv, hdual.rdiv_ldiv c]
    rw [hinv]
    exact ResiduatedLattice.mul_le_iff_le_rdiv a b c

/-- The involution of `ofCyclicDualizing f` is $a \mapsto a \backslash f$. -/
@[simp]
lemma inv_ofCyclicDualizing (f : L) (hcyc : ResiduatedLattice.IsCyclic f)
    (hdual : ResiduatedLattice.IsDualizing f) (a : L) :
    @InvolutionLattice.inv L (ofCyclicDualizing f hcyc hdual).toInvolutionLattice a = ldiv a f :=
  rfl

/-- Under `ofCyclicDualizing f`, the constant $1'$ recovers $f$. -/
theorem inv_one_ofCyclicDualizing (f : L) (hcyc : ResiduatedLattice.IsCyclic f)
    (hdual : ResiduatedLattice.IsDualizing f) :
    @InvolutionLattice.inv L (ofCyclicDualizing f hcyc hdual).toInvolutionLattice 1 = f :=
  ResiduatedLattice.ldiv_one_left f

/-- Under `ofCyclicDualizing f`, left division $a \backslash b$ equals $(b' \cdot a)'$. -/
theorem ldiv_eq_ofCyclicDualizing (f : L) (hcyc : ResiduatedLattice.IsCyclic f)
    (hdual : ResiduatedLattice.IsDualizing f) (a b : L) :
    ldiv a b =
      @InvolutionLattice.inv L (ofCyclicDualizing f hcyc hdual).toInvolutionLattice
        (@InvolutionLattice.inv L (ofCyclicDualizing f hcyc hdual).toInvolutionLattice b * a) := by
  simp only [inv_ofCyclicDualizing]
  rw [← ResiduatedLattice.ldiv_ldiv, ← hcyc (ldiv b f), hdual.rdiv_ldiv b]

/-- Under `ofCyclicDualizing f`, right division $b / a$ equals $(a \cdot b')'$. -/
theorem rdiv_eq_ofCyclicDualizing (f : L) (hcyc : ResiduatedLattice.IsCyclic f)
    (hdual : ResiduatedLattice.IsDualizing f) (b a : L) :
    rdiv b a =
      @InvolutionLattice.inv L (ofCyclicDualizing f hcyc hdual).toInvolutionLattice
        (a * @InvolutionLattice.inv L (ofCyclicDualizing f hcyc hdual).toInvolutionLattice b) := by
  simp only [inv_ofCyclicDualizing]
  rw [← hcyc (a * ldiv b f), ← ResiduatedLattice.rdiv_rdiv, hdual.rdiv_ldiv b]

end InvolutiveResiduatedLattice

end OfCyclicDualizing

end InvolutiveResiduatedLatticeClass

section FullyDistribInvolutiveResiduatedLatticeClass

/-- A **fully distributive involutive residuated lattice** is a distributive involutive residuated
lattice in which multiplication distributes over binary meets (as well as binary joins) on both
sides. -/
class FullyDistribInvolutiveResiduatedLattice (L : Type*) extends
    InvolutiveResiduatedLattice L where
  /-- Lattice distributivity: $(x \sqcup y) \sqcap (x \sqcup z) \le x \sqcup (y \sqcap z)$. -/
  le_sup_inf : ∀ x y z : L, (x ⊔ y) ⊓ (x ⊔ z) ≤ x ⊔ y ⊓ z := by
    intro x y z; exact _root_.le_sup_inf
  /-- Multiplication distributes over binary meets on the left:
  $a \cdot (b \sqcap c) = a \cdot b \sqcap a \cdot c$. -/
  mul_inf : ∀ a b c : L, a * (b ⊓ c) = a * b ⊓ a * c
  /-- Multiplication distributes over binary meets on the right:
  $(a \sqcap b) \cdot c = a \cdot c \sqcap b \cdot c$. -/
  inf_mul : ∀ a b c : L, (a ⊓ b) * c = a * c ⊓ b * c

namespace FullyDistribInvolutiveResiduatedLattice

variable {L : Type*} [FullyDistribInvolutiveResiduatedLattice L]

/-- Underlying `DistribLattice` structure of a fully distributive involutive residuated lattice. -/
@[expose, instance_reducible]
def toDistribLattice : DistribLattice L where
  le_sup_inf := le_sup_inf

/-- Scoped `DistribLattice` instance for a fully distributive involutive residuated lattice. -/
scoped instance instDistribLattice : DistribLattice L := toDistribLattice

/-- Two-sided distribution of multiplication over binary meets:
$a \cdot (b_1 \sqcap b_2) \cdot c = a \cdot b_1 \cdot c \sqcap a \cdot b_2 \cdot c$. -/
@[simp, grind =]
theorem mul_inf_mul (a b₁ b₂ c : L) :
    a * (b₁ ⊓ b₂) * c = a * b₁ * c ⊓ a * b₂ * c := by
  rw [mul_inf, inf_mul]

/-- Two-sided distribution of multiplication over binary joins:
$a \cdot (b_1 \sqcup b_2) \cdot c = a \cdot b_1 \cdot c \sqcup a \cdot b_2 \cdot c$. -/
theorem mul_sup_mul (a b₁ b₂ c : L) :
    a * (b₁ ⊔ b₂) * c = a * b₁ * c ⊔ a * b₂ * c := by
  rw [InvolutiveResiduatedLattice.mul_sup, InvolutiveResiduatedLattice.sup_mul]

end FullyDistribInvolutiveResiduatedLattice

end FullyDistribInvolutiveResiduatedLatticeClass

section TermAlgebraAndCNF

open scoped FullyDistribInvolutiveResiduatedLattice

/-- Terms in the signature $\langle \cdot, 1, \cdot', \sqcap, \sqcup \rangle$ of involutive
residuated lattices over a type `α` of variables. -/
inductive IRLTerm (α : Type*) : Type _
  /-- A variable $x \in \alpha$. -/
  | var : α → IRLTerm α
  /-- The monoidal unit constant $1$. -/
  | one : IRLTerm α
  /-- Product term $s \cdot t$. -/
  | mul : IRLTerm α → IRLTerm α → IRLTerm α
  /-- Involution term $t'$. -/
  | inv : IRLTerm α → IRLTerm α
  /-- Meet term $s \sqcap t$. -/
  | inf : IRLTerm α → IRLTerm α → IRLTerm α
  /-- Join term $s \sqcup t$. -/
  | sup : IRLTerm α → IRLTerm α → IRLTerm α
  deriving DecidableEq

/-- Basic (lattice-operation-free) terms in the signature $\langle \cdot, 1, \cdot' \rangle$ over
variables `α`. -/
inductive BasicIRLTerm (α : Type*) : Type _
  /-- A variable $x \in \alpha$. -/
  | var : α → BasicIRLTerm α
  /-- The monoidal unit constant $1$. -/
  | one : BasicIRLTerm α
  /-- Product of basic terms $s \cdot t$. -/
  | mul : BasicIRLTerm α → BasicIRLTerm α → BasicIRLTerm α
  /-- Involution of a basic term $t'$. -/
  | inv : BasicIRLTerm α → BasicIRLTerm α
  deriving DecidableEq

namespace BasicIRLTerm

variable {α : Type*}

/-- Embed a lattice-free `BasicIRLTerm α` into `IRLTerm α`. -/
@[expose]
def toIRLTerm : BasicIRLTerm α → IRLTerm α
  | .var a => .var a
  | .one => .one
  | .mul s t => .mul s.toIRLTerm t.toIRLTerm
  | .inv t => .inv t.toIRLTerm

/-- Evaluate a `BasicIRLTerm α` in an involutive residuated lattice `L` under valuation `v`. -/
@[expose]
def eval {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L) : BasicIRLTerm α → L
  | .var a => v a
  | .one => 1
  | .mul s t => s.eval v * t.eval v
  | .inv t => InvolutionLattice.inv (t.eval v)

@[simp, grind =] lemma toIRLTerm_var (a : α) : (var a).toIRLTerm = .var a := rfl

@[simp, grind =] lemma toIRLTerm_one : (one : BasicIRLTerm α).toIRLTerm = .one := rfl

@[simp, grind =] lemma toIRLTerm_mul (s t : BasicIRLTerm α) :
    (mul s t).toIRLTerm = .mul s.toIRLTerm t.toIRLTerm := rfl

@[simp, grind =] lemma toIRLTerm_inv (t : BasicIRLTerm α) :
    (inv t).toIRLTerm = .inv t.toIRLTerm := rfl

@[simp, grind =] lemma eval_var {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L) (a : α) :
    (var a).eval v = v a := rfl

@[simp, grind =] lemma eval_one {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L) :
    (one : BasicIRLTerm α).eval v = 1 := rfl

@[simp, grind =] lemma eval_mul {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    (s t : BasicIRLTerm α) : (mul s t).eval v = s.eval v * t.eval v := rfl

@[simp, grind =] lemma eval_inv {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    (t : BasicIRLTerm α) : (inv t).eval v = InvolutionLattice.inv (t.eval v) := rfl

/-- Form the finite join term $\bigsqcup_{t \in c} t$ of a clause `c : List (BasicIRLTerm α)`
(defaulting to `1` on the empty list). -/
@[expose]
def joinTerm : List (BasicIRLTerm α) → IRLTerm α
  | [] => .one
  | [t] => t.toIRLTerm
  | t :: ts => .sup t.toIRLTerm (joinTerm ts)

/-- Form the CNF term $\bigsqcap_{c \in \varphi} \bigsqcup_{t \in c} t$ of a list of clauses
(defaulting to `1` on the empty list). -/
@[expose]
def cnfTerm : List (List (BasicIRLTerm α)) → IRLTerm α
  | [] => .one
  | [c] => joinTerm c
  | c :: cs => .inf (joinTerm c) (cnfTerm cs)

@[simp, grind =] lemma joinTerm_nil : joinTerm ([] : List (BasicIRLTerm α)) = .one := rfl

@[simp, grind =] lemma joinTerm_singleton (t : BasicIRLTerm α) :
    joinTerm [t] = t.toIRLTerm := rfl

@[simp, grind =] lemma joinTerm_cons_cons (t₁ t₂ : BasicIRLTerm α) (ts : List (BasicIRLTerm α)) :
    joinTerm (t₁ :: t₂ :: ts) = .sup t₁.toIRLTerm (joinTerm (t₂ :: ts)) := rfl

@[simp, grind =] lemma cnfTerm_nil : cnfTerm ([] : List (List (BasicIRLTerm α))) = .one := rfl

@[simp, grind =] lemma cnfTerm_singleton (c : List (BasicIRLTerm α)) :
    cnfTerm [c] = joinTerm c := rfl

@[simp, grind =] lemma cnfTerm_cons_cons (c₁ c₂ : List (BasicIRLTerm α))
    (cs : List (List (BasicIRLTerm α))) :
    cnfTerm (c₁ :: c₂ :: cs) = .inf (joinTerm c₁) (cnfTerm (c₂ :: cs)) := rfl

end BasicIRLTerm

namespace IRLTerm

variable {α : Type*}

/-- Derived left-division term $s \backslash t := (t' \cdot s)'$. -/
@[expose]
def ldivTerm (s t : IRLTerm α) : IRLTerm α :=
  .inv (.mul (.inv t) s)

/-- Derived right-division term $t / s := (s \cdot t')'$. -/
@[expose]
def rdivTerm (t s : IRLTerm α) : IRLTerm α :=
  .inv (.mul s (.inv t))

/-- Definitional expansion of `IRLTerm.ldivTerm`. -/
lemma ldivTerm_def (s t : IRLTerm α) : s.ldivTerm t = .inv (.mul (.inv t) s) := rfl

/-- Definitional expansion of `IRLTerm.rdivTerm`. -/
lemma rdivTerm_def (t s : IRLTerm α) : t.rdivTerm s = .inv (.mul s (.inv t)) := rfl

/-- Evaluate an `IRLTerm α` in an involutive residuated lattice `L` under valuation `v`. -/
@[expose]
def eval {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L) : IRLTerm α → L
  | .var a => v a
  | .one => 1
  | .mul s t => s.eval v * t.eval v
  | .inv t => InvolutionLattice.inv (t.eval v)
  | .inf s t => s.eval v ⊓ t.eval v
  | .sup s t => s.eval v ⊔ t.eval v

@[simp, grind =] lemma eval_var {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L) (a : α) :
    (var a).eval v = v a := rfl

@[simp, grind =] lemma eval_one {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L) :
    (one : IRLTerm α).eval v = 1 := rfl

@[simp, grind =] lemma eval_mul {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    (s t : IRLTerm α) : (mul s t).eval v = s.eval v * t.eval v := rfl

@[simp, grind =] lemma eval_inv {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    (t : IRLTerm α) : (inv t).eval v = InvolutionLattice.inv (t.eval v) := rfl

@[simp, grind =] lemma eval_inf {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    (s t : IRLTerm α) : (inf s t).eval v = s.eval v ⊓ t.eval v := rfl

@[simp, grind =] lemma eval_sup {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    (s t : IRLTerm α) : (sup s t).eval v = s.eval v ⊔ t.eval v := rfl

/-- Evaluating `ldivTerm s t` agrees with left division `ldiv (s.eval v) (t.eval v)`. -/
@[simp, grind =]
lemma eval_ldivTerm {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L) (s t : IRLTerm α) :
    (s.ldivTerm t).eval v = ldiv (s.eval v) (t.eval v) := rfl

/-- Evaluating `rdivTerm t s` agrees with right division `rdiv (t.eval v) (s.eval v)`. -/
@[simp, grind =]
lemma eval_rdivTerm {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L) (t s : IRLTerm α) :
    (t.rdivTerm s).eval v = rdiv (t.eval v) (s.eval v) := rfl

/-- Evaluation of an embedded `BasicIRLTerm` agrees with `BasicIRLTerm.eval`. -/
@[simp, grind =]
lemma eval_toIRLTerm {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    (t : BasicIRLTerm α) : t.toIRLTerm.eval v = t.eval v := by
  induction t with
  | var a => rfl
  | one => rfl
  | mul s t ihs iht => simp only [BasicIRLTerm.toIRLTerm_mul, eval_mul, BasicIRLTerm.eval_mul, ihs,
      iht]
  | inv t iht => simp only [BasicIRLTerm.toIRLTerm_inv, eval_inv, BasicIRLTerm.eval_inv, iht]

/-- Equational validity: `L` satisfies the equation `s = t` if `s.eval v = t.eval v` for every
valuation `v : α → L`. -/
@[expose]
def SatisfiesEq (L : Type*) [InvolutiveResiduatedLattice L] (s t : IRLTerm α) : Prop :=
  ∀ v : α → L, s.eval v = t.eval v

/-- Inequational validity: `L` satisfies the inequality `s ≤ t` if `s.eval v ≤ t.eval v` for every
valuation `v : α → L`. -/
@[expose]
def SatisfiesLe (L : Type*) [InvolutiveResiduatedLattice L] (s t : IRLTerm α) : Prop :=
  ∀ v : α → L, s.eval v ≤ t.eval v

/-- Definitional unfolding of `IRLTerm.SatisfiesEq`. -/
@[grind =]
lemma satisfiesEq_iff (L : Type*) [InvolutiveResiduatedLattice L] (s t : IRLTerm α) :
    SatisfiesEq L s t ↔ ∀ v : α → L, s.eval v = t.eval v := Iff.rfl

/-- Definitional unfolding of `IRLTerm.SatisfiesLe`. -/
@[grind =]
lemma satisfiesLe_iff (L : Type*) [InvolutiveResiduatedLattice L] (s t : IRLTerm α) :
    SatisfiesLe L s t ↔ ∀ v : α → L, s.eval v ≤ t.eval v := Iff.rfl

/-- Reduction of an inequality $s \le t$ to the lattice equation $s = s \sqcap t$. -/
theorem satisfiesLe_iff_satisfiesEq_inf (L : Type*) [InvolutiveResiduatedLattice L]
    (s t : IRLTerm α) : SatisfiesLe L s t ↔ SatisfiesEq L s (.inf s t) := by
  simp only [satisfiesLe_iff, satisfiesEq_iff, eval_inf, left_eq_inf]

/-- Reduction of an equation $s = t$ to a single inequality of the form
$1 \le (s \backslash t) \sqcap (t \backslash s)$. -/
theorem satisfiesEq_iff_satisfiesLe_one_ldiv (L : Type*) [InvolutiveResiduatedLattice L]
    (s t : IRLTerm α) :
    SatisfiesEq L s t ↔ SatisfiesLe L .one (.inf (s.ldivTerm t) (t.ldivTerm s)) := by
  simp only [satisfiesEq_iff, satisfiesLe_iff, eval_one, eval_inf, eval_ldivTerm, le_inf_iff,
    _root_.ResiduatedLattice.one_le_ldiv_iff, le_antisymm_iff]

/-- Conjunction (meet) of two CNFs is list concatenation of their clause lists. -/
@[expose]
def cnfInf (c₁ c₂ : List (List (BasicIRLTerm α))) : List (List (BasicIRLTerm α)) :=
  c₁ ++ c₂

/-- Disjunction (join) of two CNFs distributes `⊔` over `⊓` across all pairs of clauses. -/
@[expose]
def cnfSup (c₁ c₂ : List (List (BasicIRLTerm α))) : List (List (BasicIRLTerm α)) :=
  c₁.flatMap fun cl₁ ↦ c₂.map fun cl₂ ↦ cl₁ ++ cl₂

/-- Multiplication of two CNFs distributes `*` over both `⊓` and `⊔` on both sides. -/
@[expose]
def cnfMul (c₁ c₂ : List (List (BasicIRLTerm α))) : List (List (BasicIRLTerm α)) :=
  c₁.flatMap fun cl₁ ↦ c₂.map fun cl₂ ↦
    cl₁.flatMap fun t₁ ↦ cl₂.map fun t₂ ↦ .mul t₁ t₂

/-- Involution of a single clause $(t_1 \sqcup \dots \sqcup t_k)' = t_1' \sqcap \dots \sqcap t_k'$,
represented as a CNF of singleton clauses. -/
@[expose]
def cnfInvClause (cl : List (BasicIRLTerm α)) : List (List (BasicIRLTerm α)) :=
  cl.map fun t ↦ [.inv t]

/-- Involution of a CNF $(\bigsqcap_i C_i)' = \bigsqcup_i C_i'$, computed by joining the inverted
clauses via `cnfSup`. -/
@[expose]
def cnfInv : List (List (BasicIRLTerm α)) → List (List (BasicIRLTerm α))
  | [] => [[.one]]
  | [cl] => cnfInvClause cl
  | cl :: cls => cnfSup (cnfInvClause cl) (cnfInv cls)

/-- Computable conversion of an `IRLTerm α` into a CNF (list of clauses of `BasicIRLTerm α`). -/
@[expose]
def toCNF : IRLTerm α → List (List (BasicIRLTerm α))
  | .var a => [[.var a]]
  | .one => [[.one]]
  | .inf s t => cnfInf s.toCNF t.toCNF
  | .sup s t => cnfSup s.toCNF t.toCNF
  | .mul s t => cnfMul s.toCNF t.toCNF
  | .inv t => cnfInv t.toCNF

private lemma joinTerm_append_eval {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    {cl₁ cl₂ : List (BasicIRLTerm α)} (h₁ : cl₁ ≠ []) (h₂ : cl₂ ≠ []) :
    (BasicIRLTerm.joinTerm (cl₁ ++ cl₂)).eval v =
      (BasicIRLTerm.joinTerm cl₁).eval v ⊔ (BasicIRLTerm.joinTerm cl₂).eval v := by
  induction cl₁ with
  | nil => exact absurd rfl h₁
  | cons t ts ih =>
    cases ts with
    | nil =>
      cases cl₂ with
      | nil => exact absurd rfl h₂
      | cons u us =>
        simp only [List.singleton_append, BasicIRLTerm.joinTerm_cons_cons,
          BasicIRLTerm.joinTerm_singleton, eval_sup]
    | cons t₂ ts' =>
      change (BasicIRLTerm.joinTerm (t :: ((t₂ :: ts') ++ cl₂))).eval v = _
      have hne : (t₂ :: ts') ++ cl₂ ≠ [] := List.cons_ne_nil _ _
      cases hcl : (t₂ :: ts') ++ cl₂ with
      | nil => exact absurd hcl hne
      | cons u us =>
        simp only [BasicIRLTerm.joinTerm_cons_cons, eval_sup]
        rw [← hcl, ih (List.cons_ne_nil t₂ ts'), sup_assoc]

private lemma cnfTerm_append_eval {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    {c₁ c₂ : List (List (BasicIRLTerm α))} (h₁ : c₁ ≠ []) (h₂ : c₂ ≠ []) :
    (BasicIRLTerm.cnfTerm (c₁ ++ c₂)).eval v =
      (BasicIRLTerm.cnfTerm c₁).eval v ⊓ (BasicIRLTerm.cnfTerm c₂).eval v := by
  induction c₁ with
  | nil => exact absurd rfl h₁
  | cons cl cls ih =>
    cases cls with
    | nil =>
      cases c₂ with
      | nil => exact absurd rfl h₂
      | cons d ds =>
        simp only [List.singleton_append, BasicIRLTerm.cnfTerm_cons_cons,
          BasicIRLTerm.cnfTerm_singleton, eval_inf]
    | cons cl₂ cls' =>
      change (BasicIRLTerm.cnfTerm (cl :: ((cl₂ :: cls') ++ c₂))).eval v = _
      have hne : (cl₂ :: cls') ++ c₂ ≠ [] := List.cons_ne_nil _ _
      cases hcl : (cl₂ :: cls') ++ c₂ with
      | nil => exact absurd hcl hne
      | cons u us =>
        simp only [BasicIRLTerm.cnfTerm_cons_cons, eval_inf]
        rw [← hcl, ih (List.cons_ne_nil cl₂ cls'), inf_assoc]

private lemma cnfInf_nonempty {c₁ c₂ : List (List (BasicIRLTerm α))}
    (h₁ : c₁ ≠ [] ∧ ∀ cl ∈ c₁, cl ≠ []) (h₂ : c₂ ≠ [] ∧ ∀ cl ∈ c₂, cl ≠ []) :
    cnfInf c₁ c₂ ≠ [] ∧ ∀ cl ∈ cnfInf c₁ c₂, cl ≠ [] := by
  refine ⟨by simp [cnfInf, h₁.1], fun cl hcl ↦ ?_⟩
  simp only [cnfInf, List.mem_append] at hcl
  exact hcl.elim (h₁.2 cl) (h₂.2 cl)

private lemma cnfSup_nonempty {c₁ c₂ : List (List (BasicIRLTerm α))}
    (h₁ : c₁ ≠ [] ∧ ∀ cl ∈ c₁, cl ≠ []) (h₂ : c₂ ≠ [] ∧ ∀ cl ∈ c₂, cl ≠ []) :
    cnfSup c₁ c₂ ≠ [] ∧ ∀ cl ∈ cnfSup c₁ c₂, cl ≠ [] := by
  refine ⟨?_, fun cl hcl ↦ ?_⟩
  · cases hc₁ : c₁ with
    | nil => exact absurd hc₁ h₁.1
    | cons cl₁ cls₁ =>
      cases hc₂ : c₂ with
      | nil => exact absurd hc₂ h₂.1
      | cons cl₂ cls₂ => simp [cnfSup]
  · simp only [cnfSup, List.mem_flatMap, List.mem_map] at hcl
    rcases hcl with ⟨cl₁, hcl₁, cl₂, _, rfl⟩
    simp [h₁.2 cl₁ hcl₁]

private lemma cnfMul_nonempty {c₁ c₂ : List (List (BasicIRLTerm α))}
    (h₁ : c₁ ≠ [] ∧ ∀ cl ∈ c₁, cl ≠ []) (h₂ : c₂ ≠ [] ∧ ∀ cl ∈ c₂, cl ≠ []) :
    cnfMul c₁ c₂ ≠ [] ∧ ∀ cl ∈ cnfMul c₁ c₂, cl ≠ [] := by
  refine ⟨?_, fun cl hcl ↦ ?_⟩
  · cases hc₁ : c₁ with
    | nil => exact absurd hc₁ h₁.1
    | cons cl₁ cls₁ =>
      cases hc₂ : c₂ with
      | nil => exact absurd hc₂ h₂.1
      | cons cl₂ cls₂ => simp [cnfMul]
  · simp only [cnfMul, List.mem_flatMap, List.mem_map] at hcl
    rcases hcl with ⟨cl₁, hcl₁, cl₂, hcl₂, rfl⟩
    have hne₁ := h₁.2 cl₁ hcl₁
    have hne₂ := h₂.2 cl₂ hcl₂
    cases cl₁ with
    | nil => exact absurd rfl hne₁
    | cons t₁ ts₁ =>
      cases cl₂ with
      | nil => exact absurd rfl hne₂
      | cons t₂ ts₂ => simp

private lemma cnfInvClause_nonempty {cl : List (BasicIRLTerm α)} (hcl : cl ≠ []) :
    cnfInvClause cl ≠ [] ∧ ∀ d ∈ cnfInvClause cl, d ≠ [] := by
  refine ⟨by simp [cnfInvClause, hcl], fun d hd ↦ ?_⟩
  simp only [cnfInvClause, List.mem_map] at hd
  rcases hd with ⟨t, _, rfl⟩
  simp

private lemma cnfInv_nonempty {c : List (List (BasicIRLTerm α))}
    (hc : c ≠ [] ∧ ∀ cl ∈ c, cl ≠ []) :
    cnfInv c ≠ [] ∧ ∀ cl ∈ cnfInv c, cl ≠ [] := by
  induction c with
  | nil => exact absurd rfl hc.1
  | cons cl cls ih =>
    have hcl : cl ≠ [] := hc.2 cl (List.mem_cons_self ..)
    cases cls with
    | nil => exact cnfInvClause_nonempty hcl
    | cons cl₂ cls' =>
      have hrest : (cl₂ :: cls') ≠ [] ∧ ∀ d ∈ (cl₂ :: cls'), d ≠ [] :=
        ⟨List.cons_ne_nil _ _, fun d hd ↦ hc.2 d (List.mem_cons_of_mem _ hd)⟩
      exact cnfSup_nonempty (cnfInvClause_nonempty hcl) (ih hrest)

private lemma toCNF_nonempty (t : IRLTerm α) :
    t.toCNF ≠ [] ∧ ∀ cl ∈ t.toCNF, cl ≠ [] := by
  induction t with
  | var a => exact ⟨by simp [toCNF], fun cl hcl ↦ by simp [toCNF] at hcl; simp [hcl]⟩
  | one => exact ⟨by simp [toCNF], fun cl hcl ↦ by simp [toCNF] at hcl; simp [hcl]⟩
  | inf s t ihs iht => exact cnfInf_nonempty ihs iht
  | sup s t ihs iht => exact cnfSup_nonempty ihs iht
  | mul s t ihs iht => exact cnfMul_nonempty ihs iht
  | inv t iht => exact cnfInv_nonempty iht

/-- Every term's CNF is a nonempty list of clauses. -/
theorem toCNF_ne_nil (t : IRLTerm α) : t.toCNF ≠ [] :=
  (toCNF_nonempty t).1

/-- Every clause in a term's CNF is nonempty. -/
theorem mem_toCNF_ne_nil {t : IRLTerm α} {c : List (BasicIRLTerm α)} (hc : c ∈ t.toCNF) :
    c ≠ [] :=
  (toCNF_nonempty t).2 c hc

private lemma eval_cnfTerm_map_append {L : Type*} [FullyDistribInvolutiveResiduatedLattice L]
    (v : α → L) {cl₁ : List (BasicIRLTerm α)} (hcl₁ : cl₁ ≠ [])
    {c₂ : List (List (BasicIRLTerm α))} (hc₂ : c₂ ≠ [] ∧ ∀ cl ∈ c₂, cl ≠ []) :
    (BasicIRLTerm.cnfTerm (c₂.map fun cl₂ ↦ cl₁ ++ cl₂)).eval v =
      (BasicIRLTerm.joinTerm cl₁).eval v ⊔ (BasicIRLTerm.cnfTerm c₂).eval v := by
  induction c₂ with
  | nil => exact absurd rfl hc₂.1
  | cons cl₂ cls₂ ih =>
    have hcl₂ : cl₂ ≠ [] := hc₂.2 cl₂ (List.mem_cons_self ..)
    cases cls₂ with
    | nil =>
      simp only [List.map_cons, List.map_nil, BasicIRLTerm.cnfTerm_singleton]
      exact joinTerm_append_eval v hcl₁ hcl₂
    | cons cl₃ cls₃ =>
      have hrest : (cl₃ :: cls₃) ≠ [] ∧ ∀ cl ∈ (cl₃ :: cls₃), cl ≠ [] :=
        ⟨List.cons_ne_nil _ _, fun cl hcl ↦ hc₂.2 cl (List.mem_cons_of_mem _ hcl)⟩
      change (BasicIRLTerm.cnfTerm
        ((cl₁ ++ cl₂) :: (cl₃ :: cls₃).map fun cl₂ ↦ cl₁ ++ cl₂)).eval v = _
      rw [List.map_cons, BasicIRLTerm.cnfTerm_cons_cons, eval_inf, ← List.map_cons,
        joinTerm_append_eval v hcl₁ hcl₂, ih hrest, ← sup_inf_left]
      simp only [BasicIRLTerm.cnfTerm_cons_cons, eval_inf]

private lemma eval_cnfSup {L : Type*} [FullyDistribInvolutiveResiduatedLattice L] (v : α → L)
    {c₁ c₂ : List (List (BasicIRLTerm α))}
    (h₁ : c₁ ≠ [] ∧ ∀ cl ∈ c₁, cl ≠ []) (h₂ : c₂ ≠ [] ∧ ∀ cl ∈ c₂, cl ≠ []) :
    (BasicIRLTerm.cnfTerm (cnfSup c₁ c₂)).eval v =
      (BasicIRLTerm.cnfTerm c₁).eval v ⊔ (BasicIRLTerm.cnfTerm c₂).eval v := by
  induction c₁ with
  | nil => exact absurd rfl h₁.1
  | cons cl₁ cls₁ ih =>
    have hcl₁ : cl₁ ≠ [] := h₁.2 cl₁ (List.mem_cons_self ..)
    cases cls₁ with
    | nil =>
      simp only [cnfSup, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        BasicIRLTerm.cnfTerm_singleton]
      exact eval_cnfTerm_map_append v hcl₁ h₂
    | cons cl₂ cls₂ =>
      have hrest : (cl₂ :: cls₂) ≠ [] ∧ ∀ cl ∈ (cl₂ :: cls₂), cl ≠ [] :=
        ⟨List.cons_ne_nil _ _, fun cl hcl ↦ h₁.2 cl (List.mem_cons_of_mem _ hcl)⟩
      have hmap_ne : (c₂.map fun d ↦ cl₁ ++ d) ≠ [] := by simp [h₂.1]
      have hsup_ne : cnfSup (cl₂ :: cls₂) c₂ ≠ [] := (cnfSup_nonempty hrest h₂).1
      change (BasicIRLTerm.cnfTerm ((c₂.map fun d ↦ cl₁ ++ d) ++ cnfSup (cl₂ :: cls₂) c₂)).eval v =
        _
      rw [cnfTerm_append_eval v hmap_ne hsup_ne, eval_cnfTerm_map_append v hcl₁ h₂, ih hrest]
      simp only [BasicIRLTerm.cnfTerm_cons_cons, eval_inf, sup_inf_right]

private lemma eval_joinTerm_map_mul {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    (t₁ : BasicIRLTerm α) {cl₂ : List (BasicIRLTerm α)} (hcl₂ : cl₂ ≠ []) :
    (BasicIRLTerm.joinTerm (cl₂.map fun t₂ ↦ BasicIRLTerm.mul t₁ t₂)).eval v =
      t₁.eval v * (BasicIRLTerm.joinTerm cl₂).eval v := by
  induction cl₂ with
  | nil => exact absurd rfl hcl₂
  | cons t₂ ts₂ ih =>
    cases ts₂ with
    | nil =>
      simp only [List.map_cons, List.map_nil, BasicIRLTerm.joinTerm_singleton, eval_toIRLTerm,
        BasicIRLTerm.eval_mul]
    | cons t₃ ts₃ =>
      change (BasicIRLTerm.joinTerm
        (BasicIRLTerm.mul t₁ t₂ :: (t₃ :: ts₃).map fun t₂ ↦ BasicIRLTerm.mul t₁ t₂)).eval v = _
      rw [List.map_cons, BasicIRLTerm.joinTerm_cons_cons, eval_sup, ← List.map_cons,
        eval_toIRLTerm, BasicIRLTerm.eval_mul, ih (List.cons_ne_nil _ _)]
      simp only [BasicIRLTerm.joinTerm_cons_cons, eval_sup, eval_toIRLTerm,
        InvolutiveResiduatedLattice.mul_sup]

private lemma eval_joinTerm_flatMap_mul {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    {cl₁ cl₂ : List (BasicIRLTerm α)} (h₁ : cl₁ ≠ []) (h₂ : cl₂ ≠ []) :
    (BasicIRLTerm.joinTerm (cl₁.flatMap fun t₁ ↦ cl₂.map fun t₂ ↦ BasicIRLTerm.mul t₁ t₂)).eval v =
      (BasicIRLTerm.joinTerm cl₁).eval v * (BasicIRLTerm.joinTerm cl₂).eval v := by
  induction cl₁ with
  | nil => exact absurd rfl h₁
  | cons t₁ ts₁ ih =>
    cases ts₁ with
    | nil =>
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        BasicIRLTerm.joinTerm_singleton, eval_toIRLTerm]
      exact eval_joinTerm_map_mul v t₁ h₂
    | cons t₂ ts₂ =>
      have hmap_ne : (cl₂.map fun u ↦ BasicIRLTerm.mul t₁ u) ≠ [] := by simp [h₂]
      have hfm_ne : ((t₂ :: ts₂).flatMap fun u₁ ↦ cl₂.map fun u₂ ↦ BasicIRLTerm.mul u₁ u₂) ≠ [] :=
        by
          cases cl₂ with
          | nil => exact absurd rfl h₂
          | cons u us => simp
      change (BasicIRLTerm.joinTerm ((cl₂.map fun u ↦ BasicIRLTerm.mul t₁ u) ++
        ((t₂ :: ts₂).flatMap fun u₁ ↦ cl₂.map fun u₂ ↦ BasicIRLTerm.mul u₁ u₂))).eval v = _
      rw [joinTerm_append_eval v hmap_ne hfm_ne, eval_joinTerm_map_mul v t₁ h₂,
        ih (List.cons_ne_nil _ _)]
      simp only [BasicIRLTerm.joinTerm_cons_cons, eval_sup, eval_toIRLTerm,
        InvolutiveResiduatedLattice.sup_mul]

private lemma eval_cnfTerm_map_mul {L : Type*} [FullyDistribInvolutiveResiduatedLattice L]
    (v : α → L) {cl₁ : List (BasicIRLTerm α)} (hcl₁ : cl₁ ≠ [])
    {c₂ : List (List (BasicIRLTerm α))} (hc₂ : c₂ ≠ [] ∧ ∀ cl ∈ c₂, cl ≠ []) :
    (BasicIRLTerm.cnfTerm
      (c₂.map fun cl₂ ↦ cl₁.flatMap fun t₁ ↦ cl₂.map fun t₂ ↦ BasicIRLTerm.mul t₁ t₂)).eval v =
      (BasicIRLTerm.joinTerm cl₁).eval v * (BasicIRLTerm.cnfTerm c₂).eval v := by
  induction c₂ with
  | nil => exact absurd rfl hc₂.1
  | cons cl₂ cls₂ ih =>
    have hcl₂ : cl₂ ≠ [] := hc₂.2 cl₂ (List.mem_cons_self ..)
    cases cls₂ with
    | nil =>
      simp only [List.map_cons, List.map_nil, BasicIRLTerm.cnfTerm_singleton]
      exact eval_joinTerm_flatMap_mul v hcl₁ hcl₂
    | cons cl₃ cls₃ =>
      have hrest : (cl₃ :: cls₃) ≠ [] ∧ ∀ cl ∈ (cl₃ :: cls₃), cl ≠ [] :=
        ⟨List.cons_ne_nil _ _, fun cl hcl ↦ hc₂.2 cl (List.mem_cons_of_mem _ hcl)⟩
      let f : List (BasicIRLTerm α) → List (BasicIRLTerm α) :=
        fun d ↦ cl₁.flatMap fun t₁ ↦ d.map fun t₂ ↦ BasicIRLTerm.mul t₁ t₂
      change (BasicIRLTerm.cnfTerm (f cl₂ :: f cl₃ :: cls₃.map f)).eval v = _
      rw [BasicIRLTerm.cnfTerm_cons_cons, eval_inf, eval_joinTerm_flatMap_mul v hcl₁ hcl₂]
      have hih : (BasicIRLTerm.cnfTerm (f cl₃ :: cls₃.map f)).eval v =
          (BasicIRLTerm.joinTerm cl₁).eval v * (BasicIRLTerm.cnfTerm (cl₃ :: cls₃)).eval v :=
        ih hrest
      rw [hih]
      simp only [BasicIRLTerm.cnfTerm_cons_cons, eval_inf,
        FullyDistribInvolutiveResiduatedLattice.mul_inf]

private lemma eval_cnfMul {L : Type*} [FullyDistribInvolutiveResiduatedLattice L] (v : α → L)
    {c₁ c₂ : List (List (BasicIRLTerm α))}
    (h₁ : c₁ ≠ [] ∧ ∀ cl ∈ c₁, cl ≠ []) (h₂ : c₂ ≠ [] ∧ ∀ cl ∈ c₂, cl ≠ []) :
    (BasicIRLTerm.cnfTerm (cnfMul c₁ c₂)).eval v =
      (BasicIRLTerm.cnfTerm c₁).eval v * (BasicIRLTerm.cnfTerm c₂).eval v := by
  induction c₁ with
  | nil => exact absurd rfl h₁.1
  | cons cl₁ cls₁ ih =>
    have hcl₁ : cl₁ ≠ [] := h₁.2 cl₁ (List.mem_cons_self ..)
    cases cls₁ with
    | nil =>
      simp only [cnfMul, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        BasicIRLTerm.cnfTerm_singleton]
      exact eval_cnfTerm_map_mul v hcl₁ h₂
    | cons cl₂ cls₂ =>
      have hrest : (cl₂ :: cls₂) ≠ [] ∧ ∀ cl ∈ (cl₂ :: cls₂), cl ≠ [] :=
        ⟨List.cons_ne_nil _ _, fun cl hcl ↦ h₁.2 cl (List.mem_cons_of_mem _ hcl)⟩
      have hmap_ne :
          (c₂.map fun d ↦ cl₁.flatMap fun t₁ ↦ d.map fun t₂ ↦ BasicIRLTerm.mul t₁ t₂) ≠ [] := by
        simp [h₂.1]
      have hmul_ne : cnfMul (cl₂ :: cls₂) c₂ ≠ [] := (cnfMul_nonempty hrest h₂).1
      change (BasicIRLTerm.cnfTerm
        ((c₂.map fun d ↦ cl₁.flatMap fun t₁ ↦ d.map fun t₂ ↦ BasicIRLTerm.mul t₁ t₂) ++
          cnfMul (cl₂ :: cls₂) c₂)).eval v = _
      rw [cnfTerm_append_eval v hmap_ne hmul_ne, eval_cnfTerm_map_mul v hcl₁ h₂, ih hrest]
      simp only [BasicIRLTerm.cnfTerm_cons_cons, eval_inf,
        FullyDistribInvolutiveResiduatedLattice.inf_mul]

private lemma eval_cnfInvClause {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    {cl : List (BasicIRLTerm α)} (hcl : cl ≠ []) :
    (BasicIRLTerm.cnfTerm (cnfInvClause cl)).eval v =
      InvolutionLattice.inv ((BasicIRLTerm.joinTerm cl).eval v) := by
  induction cl with
  | nil => exact absurd rfl hcl
  | cons t ts ih =>
    cases ts with
    | nil =>
      simp only [cnfInvClause, List.map_cons, List.map_nil, BasicIRLTerm.cnfTerm_singleton,
        BasicIRLTerm.joinTerm_singleton, eval_toIRLTerm, BasicIRLTerm.eval_inv]
    | cons t₂ ts' =>
      change (BasicIRLTerm.cnfTerm ([.inv t] :: cnfInvClause (t₂ :: ts'))).eval v = _
      have hne : cnfInvClause (t₂ :: ts') ≠ [] := (cnfInvClause_nonempty (List.cons_ne_nil _ _)).1
      cases hcl' : cnfInvClause (t₂ :: ts') with
      | nil => exact absurd hcl' hne
      | cons d ds =>
        simp only [BasicIRLTerm.cnfTerm_cons_cons, BasicIRLTerm.joinTerm_singleton,
          BasicIRLTerm.joinTerm_cons_cons, eval_inf, eval_sup, eval_toIRLTerm,
          BasicIRLTerm.eval_inv, InvolutionLattice.inv_sup]
        rw [← hcl', ih (List.cons_ne_nil _ _)]

private lemma eval_cnfInv {L : Type*} [FullyDistribInvolutiveResiduatedLattice L] (v : α → L)
    {c : List (List (BasicIRLTerm α))} (hc : c ≠ [] ∧ ∀ cl ∈ c, cl ≠ []) :
    (BasicIRLTerm.cnfTerm (cnfInv c)).eval v =
      InvolutionLattice.inv ((BasicIRLTerm.cnfTerm c).eval v) := by
  induction c with
  | nil => exact absurd rfl hc.1
  | cons cl cls ih =>
    have hcl : cl ≠ [] := hc.2 cl (List.mem_cons_self ..)
    cases cls with
    | nil =>
      simp only [cnfInv, BasicIRLTerm.cnfTerm_singleton]
      exact eval_cnfInvClause v hcl
    | cons cl₂ cls' =>
      have hrest : (cl₂ :: cls') ≠ [] ∧ ∀ d ∈ (cl₂ :: cls'), d ≠ [] :=
        ⟨List.cons_ne_nil _ _, fun d hd ↦ hc.2 d (List.mem_cons_of_mem _ hd)⟩
      simp only [cnfInv, BasicIRLTerm.cnfTerm_cons_cons, eval_inf, InvolutionLattice.inv_inf]
      rw [eval_cnfSup v (cnfInvClause_nonempty hcl) (cnfInv_nonempty hrest),
        eval_cnfInvClause v hcl, ih hrest]

/-- Every term `t` evaluates identically to its CNF `BasicIRLTerm.cnfTerm t.toCNF` in any
fully distributive involutive residuated lattice. -/
theorem eval_cnfTerm_toCNF {L : Type*} [FullyDistribInvolutiveResiduatedLattice L] (v : α → L)
    (t : IRLTerm α) : (BasicIRLTerm.cnfTerm t.toCNF).eval v = t.eval v := by
  induction t with
  | var a => rfl
  | one => rfl
  | inf s t ihs iht =>
    simp only [toCNF, cnfInf, eval_inf]
    rw [cnfTerm_append_eval v (toCNF_ne_nil s) (toCNF_ne_nil t), ihs, iht]
  | sup s t ihs iht =>
    simp only [toCNF, eval_sup]
    rw [eval_cnfSup v (toCNF_nonempty s) (toCNF_nonempty t), ihs, iht]
  | mul s t ihs iht =>
    simp only [toCNF, eval_mul]
    rw [eval_cnfMul v (toCNF_nonempty s) (toCNF_nonempty t), ihs, iht]
  | inv t iht =>
    simp only [toCNF, eval_inv]
    rw [eval_cnfInv v (toCNF_nonempty t), iht]

/-- Every fully distributive involutive residuated lattice satisfies the equation
`t = BasicIRLTerm.cnfTerm t.toCNF`. -/
theorem satisfiesEq_toCNF {L : Type*} [FullyDistribInvolutiveResiduatedLattice L] (t : IRLTerm α) :
    SatisfiesEq L t (BasicIRLTerm.cnfTerm t.toCNF) :=
  fun v ↦ (eval_cnfTerm_toCNF v t).symm

private lemma le_eval_cnfTerm_iff {L : Type*} [InvolutiveResiduatedLattice L] (v : α → L)
    (x : L) {cs : List (List (BasicIRLTerm α))} (hcs : cs ≠ []) :
    x ≤ (BasicIRLTerm.cnfTerm cs).eval v ↔
      ∀ c ∈ cs, x ≤ (BasicIRLTerm.joinTerm c).eval v := by
  induction cs with
  | nil => exact absurd rfl hcs
  | cons c cs' ih =>
    cases cs' with
    | nil =>
      simp only [BasicIRLTerm.cnfTerm_singleton, List.mem_singleton, forall_eq]
    | cons c₂ cs'' =>
      rw [BasicIRLTerm.cnfTerm_cons_cons, eval_inf, le_inf_iff, ih (List.cons_ne_nil _ _)]
      simp only [List.mem_cons, forall_eq_or_imp]

/-- Normal-form reduction of inequalities $1 \le t$ in a fully distributive involutive residuated
lattice: $L \models 1 \le t$ if and only if $L \models 1 \le \bigsqcup c$ for every clause
$c \in t.\mathrm{toCNF}$. -/
theorem satisfiesLe_one_iff_forall_toCNF {L : Type*} [FullyDistribInvolutiveResiduatedLattice L]
    (t : IRLTerm α) :
    SatisfiesLe L .one t ↔
      ∀ c ∈ t.toCNF, SatisfiesLe L .one (BasicIRLTerm.joinTerm c) := by
  simp only [satisfiesLe_iff, eval_one]
  constructor
  · intro h c hc v
    have hv : (1 : L) ≤ (BasicIRLTerm.cnfTerm t.toCNF).eval v := by
      rw [eval_cnfTerm_toCNF]
      exact h v
    exact (le_eval_cnfTerm_iff v 1 (toCNF_ne_nil t)).mp hv c hc
  · intro h v
    rw [← eval_cnfTerm_toCNF v t]
    exact (le_eval_cnfTerm_iff v 1 (toCNF_ne_nil t)).mpr fun c hc ↦ h c hc v

end IRLTerm

end TermAlgebraAndCNF

section ConcreteIntModel

namespace ResiduatedLattice.IntRL

/-- The additive integers `_root_.ResiduatedLattice.IntRL` form a distributive lattice under the
linear order of $\mathbb{Z}$. -/
instance instDistribLattice : DistribLattice _root_.ResiduatedLattice.IntRL where
  le_sup_inf x y z :=
    show (x.val ⊔ y.val) ⊓ (x.val ⊔ z.val) ≤ x.val ⊔ y.val ⊓ z.val from
      le_sup_inf (x := x.val) (y := y.val) (z := z.val)

/-- The additive integers `_root_.ResiduatedLattice.IntRL` form a fully distributive involutive
residuated lattice with involution $x' = -x$. -/
instance instFullyDistribInvolutiveResiduatedLattice :
    FullyDistribInvolutiveResiduatedLattice _root_.ResiduatedLattice.IntRL where
  inv x := ⟨-x.val⟩
  inv_antitone x y h := Int.neg_le_neg h
  inv_inv x := _root_.ResiduatedLattice.IntRL.ext (Int.neg_neg x.val)
  mul_le_iff_le_inv_mul x y z :=
    ⟨fun h : x.val + y.val ≤ z.val ↦ show y.val ≤ -(-z.val + x.val) by omega,
     fun h : y.val ≤ -(-z.val + x.val) ↦ show x.val + y.val ≤ z.val by omega⟩
  mul_le_iff_le_mul_inv x y z :=
    ⟨fun h : x.val + y.val ≤ z.val ↦ show x.val ≤ -(y.val + -z.val) by omega,
     fun h : x.val ≤ -(y.val + -z.val) ↦ show x.val + y.val ≤ z.val by omega⟩
  mul_inf x y z := _root_.ResiduatedLattice.IntRL.ext (by
    change x.val + min y.val z.val = min (x.val + y.val) (x.val + z.val)
    omega)
  inf_mul x y z := _root_.ResiduatedLattice.IntRL.ext (by
    change min x.val y.val + z.val = min (x.val + z.val) (y.val + z.val)
    omega)

/-- Underlying integer of the involution in `_root_.ResiduatedLattice.IntRL`. -/
@[simp, grind =]
lemma val_inv (x : _root_.ResiduatedLattice.IntRL) : (InvolutionLattice.inv x).val = -x.val := rfl

end ResiduatedLattice.IntRL

/-- Non-vacuity witness: there exists a nontrivial fully distributive involutive residuated
lattice (namely the additive integers `_root_.ResiduatedLattice.IntRL`). -/
theorem FullyDistribInvolutiveResiduatedLattice.exists_nontrivial :
    ∃ (L : Type) (_ : FullyDistribInvolutiveResiduatedLattice L), Nontrivial L :=
  ⟨_root_.ResiduatedLattice.IntRL, inferInstance, inferInstance⟩

end ConcreteIntModel

end PaperLib

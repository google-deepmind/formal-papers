module

public import PaperLib.Logic.NonClassical.ResiduatedLattice
public import PaperLib.Order.Lattice.ResiduatedCongruence
public import PaperLib.Order.Lattice.ResiduatedNucleus
public import PaperLib.Order.Lattice.ResiduatedLattice
public import Mathlib.Order.Heyting.Basic

/-!
# Residuated Lattice-Ordered Semigroups, Weak Conuclei, and Double-Division Localization

This module develops the order-algebraic foundations of residuated twist structures on top of
`ResiduatedSemigroup` (`PaperLib.Order.Lattice.ResiduatedLattice`):

1. **Residuated lattice-ordered semigroups (`Order.ResiduatedLatticeSemigroup`)**: non-unital
   residuated lattice-ordered semigroups $\langle S; \sqcap, \sqcup, \cdot, \backslash, / \rangle$
   extending `Lattice S` and `ResiduatedSemigroup S`, the forgetful instance
   `ResiduatedLattice.toResiduatedLatticeSemigroup`, join distributivity of multiplication and
   meet/join residual identities (inheriting the poset Galois-connection and currying/exchange
   calculus from `ResiduatedSemigroup`), and the lattice enrichment on the strictly negative integer
   model $\mathbb{Z}_{< 0}$ (`ResiduatedSemigroup.NegIntRS`).
2. **Lower-bounded residuated structures and Brouwerian algebras**: zero annihilation and the
   definable top element $\top = \bot \backslash \bot = \bot / \bot$ on lower-bounded residuated
   lattice-ordered semigroups, together with the mutual term equivalence between
   `GeneralizedHeytingAlgebra` (Brouwerian algebras) and residuated lattices satisfying
   $x \cdot y = x \sqcap y$.
3. **Weak conuclei, unital conuclei, and Galatos–Jipsen double-division localization**: weak
   conuclei and their absorption identities `(C6)` and `(C7)`, unital conuclei
   (`ResiduatedLattice.IsWeakUnitalConucleus`) and their fixed-point residuated lattices
   $A_\delta$ with unit $\delta(1)$, positive elements and positive idempotents $p \in S$, and the
   double-division weak conucleus $\delta_p(x) = (p \backslash x) / p = p \backslash (x / p)$ whose
   image $p \backslash S / p = \{a \in S \mid a \cdot p = a \wedge p \cdot a = a\}$ forms a unital
   residuated lattice with unit $p$ and operations inherited directly from $S$.
4. **Join-irreducibility of $1$ in negative cones**: the Hart–Rafter–Tsinakis filter-congruence
   argument proving that in any commutative residuated lattice whose bottom congruence is
   meet-irreducible, $a, b \le 1$ and $a \sqcup b = 1$ imply $a = 1$ or $b = 1$.

## Main declarations

- `Order.ResiduatedLatticeSemigroup`, `ResiduatedLattice.toResiduatedLatticeSemigroup`,
  `ResiduatedSemigroup.NegIntRS.instResiduatedLatticeSemigroup`.
- `Order.ResiduatedLatticeSemigroup.orderTopOfOrderBot`, `ResiduatedLattice.ldiv_bot_bot_eq_top`,
  `GeneralizedHeytingAlgebra.toCommResiduatedLattice`,
  `ResiduatedLattice.toGeneralizedHeytingAlgebra`,
  `ResiduatedLattice.mul_eq_inf_iff_isIntegral_and_mul_self`,
  `ResiduatedLattice.generalizedHeytingAlgebraEquivIdempotentIntegralRL`.
- `Order.ResiduatedLatticeSemigroup.IsWeakConucleus`, `ResiduatedLattice.IsWeakUnitalConucleus`,
  `ResiduatedLattice.ConucleusImage.instResiduatedLatticeSemigroupOfWeak`,
  `ResiduatedLattice.ConucleusImage.instResiduatedLatticeOfWeakUnital`.
- `Order.ResiduatedLatticeSemigroup.IsPositiveElement`,
  `Order.ResiduatedLatticeSemigroup.IsPositiveIdempotent`,
  `Order.ResiduatedLatticeSemigroup.doubleDiv`, `Order.ResiduatedLatticeSemigroup.DoubleDivImage`,
  `Order.ResiduatedLatticeSemigroup.DoubleDivImage.instResiduatedLattice`.
- `ResiduatedLattice.RLFilter.ofLeOne`, `ResiduatedLattice.NormalRLFilter.ofLeOne`,
  `ResiduatedLattice.mem_cTheta_one_iff_of_le_one`,
  `ResiduatedLattice.eq_one_or_eq_one_of_sup_eq_one_of_bot_meetIrred`.

## References

* Manuela Busaniche, Nikolaos Galatos, Miguel Andrés Marcos, *Twist structures and Nelson
  conuclei*, arXiv:2107.14198 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

section Order.SemigroupClass

/-- A residuated lattice-ordered semigroup is an algebra
$\langle S; \sqcap, \sqcup, \cdot, \backslash, / \rangle$ whose lattice reduct
$\langle S; \sqcap, \sqcup \rangle$ and partially ordered residuated semigroup reduct
$\langle S; \le, \cdot, \backslash, / \rangle$ share the same partial order, satisfying
$x \cdot y \le z \iff x \le z / y \iff y \le x \backslash z$ for all $x, y, z \in S$. -/
@[ext]
class Order.ResiduatedLatticeSemigroup (S : Type*) extends ResiduatedSemigroup S, Lattice S

/-- Every unital `ResiduatedLattice` is an `Order.ResiduatedLatticeSemigroup` by forgetting the
monoid unit `1`. -/
instance (priority := 100) ResiduatedLattice.toResiduatedLatticeSemigroup {A : Type*}
    [ResiduatedLattice A] : Order.ResiduatedLatticeSemigroup A where

end Order.SemigroupClass

section ResiduatedSemigroupCalculus

namespace Order.ResiduatedLatticeSemigroup

variable {S : Type*} [Order.ResiduatedLatticeSemigroup S]

/-- Left multiplication in a residuated lattice-ordered semigroup is order-preserving. -/
instance instMulLeftMono : MulLeftMono S :=
  ⟨fun z _ _ h ↦ ResiduatedSemigroup.mul_le_mul_left h z⟩

/-- Right multiplication in a residuated lattice-ordered semigroup is order-preserving. -/
instance instMulRightMono : MulRightMono S :=
  ⟨fun z _ _ h ↦ ResiduatedSemigroup.mul_le_mul_right h z⟩

/-- Multiplication distributes over binary joins on the right:
$(x \sqcup y) \cdot z = x \cdot z \sqcup y \cdot z$. -/
@[simp, grind =] theorem sup_mul (x y z : S) : (x ⊔ y) * z = x * z ⊔ y * z :=
  (ResiduatedSemigroup.galoisConnection_mul_right z).l_sup

/-- Multiplication distributes over binary joins on the left:
$x \cdot (y \sqcup z) = x \cdot y \sqcup x \cdot z$. -/
@[simp, grind =] theorem mul_sup (x y z : S) : x * (y ⊔ z) = x * y ⊔ x * z :=
  (ResiduatedSemigroup.galoisConnection_mul_left x).l_sup

/-- Left division preserves binary meets in its second argument. -/
@[grind =] theorem ldiv_inf (x y z : S) :
    ResiduatedSemigroup.ldiv x (y ⊓ z) =
      ResiduatedSemigroup.ldiv x y ⊓ ResiduatedSemigroup.ldiv x z :=
  (ResiduatedSemigroup.galoisConnection_mul_left x).u_inf

/-- Right division preserves binary meets in its first argument. -/
@[grind =] theorem rdiv_inf (x y z : S) :
    ResiduatedSemigroup.rdiv (x ⊓ y) z =
      ResiduatedSemigroup.rdiv x z ⊓ ResiduatedSemigroup.rdiv y z :=
  (ResiduatedSemigroup.galoisConnection_mul_right z).u_inf

/-- Left division converts binary joins in its first argument into meets. -/
@[grind =] theorem sup_ldiv (x y z : S) :
    ResiduatedSemigroup.ldiv (x ⊔ y) z =
      ResiduatedSemigroup.ldiv x z ⊓ ResiduatedSemigroup.ldiv y z := by
  refine le_antisymm
    (le_inf (ResiduatedSemigroup.ldiv_anti_left le_sup_left z)
      (ResiduatedSemigroup.ldiv_anti_left le_sup_right z)) ?_
  rw [ResiduatedSemigroup.le_ldiv_iff, sup_mul]
  exact sup_le
    ((ResiduatedSemigroup.mul_le_mul_left inf_le_left x).trans
      (ResiduatedSemigroup.mul_ldiv_le x z))
    ((ResiduatedSemigroup.mul_le_mul_left inf_le_right y).trans
      (ResiduatedSemigroup.mul_ldiv_le y z))

/-- Right division converts binary joins in its second argument into meets. -/
@[grind =] theorem rdiv_sup (x y z : S) :
    ResiduatedSemigroup.rdiv x (y ⊔ z) =
      ResiduatedSemigroup.rdiv x y ⊓ ResiduatedSemigroup.rdiv x z := by
  refine le_antisymm
    (le_inf (ResiduatedSemigroup.rdiv_anti_right x le_sup_left)
      (ResiduatedSemigroup.rdiv_anti_right x le_sup_right)) ?_
  rw [ResiduatedSemigroup.le_rdiv_iff, mul_sup]
  exact sup_le
    ((ResiduatedSemigroup.mul_le_mul_right inf_le_left y).trans
      (ResiduatedSemigroup.rdiv_mul_le y x))
    ((ResiduatedSemigroup.mul_le_mul_right inf_le_right z).trans
      (ResiduatedSemigroup.rdiv_mul_le z x))

end Order.ResiduatedLatticeSemigroup

namespace ResiduatedSemigroup.NegIntRS

/-- Residuated lattice-ordered semigroup enrichment on `ResiduatedSemigroup.NegIntRS`
($\mathbb{Z}_{< 0}$) under `max` and `min`. -/
instance instResiduatedLatticeSemigroup : Order.ResiduatedLatticeSemigroup NegIntRS :=
  { instResiduatedSemigroup with
    sup x y := ⟨x.val ⊔ y.val, max_lt x.neg y.neg⟩
    le_sup_left x y := le_max_left x.val y.val
    le_sup_right x y := le_max_right x.val y.val
    sup_le _ _ _ h₁ h₂ := le_iff_val_le.mpr (max_le (le_iff_val_le.mp h₁) (le_iff_val_le.mp h₂))
    inf x y := ⟨x.val ⊓ y.val, lt_of_le_of_lt (min_le_left x.val y.val) x.neg⟩
    inf_le_left x y := le_iff_val_le.mpr (min_le_left x.val y.val)
    inf_le_right x y := le_iff_val_le.mpr (min_le_right x.val y.val)
    le_inf _ _ _ h₁ h₂ := le_iff_val_le.mpr (le_min (le_iff_val_le.mp h₁) (le_iff_val_le.mp h₂)) }

lemma val_sup (x y : NegIntRS) : (x ⊔ y).val = x.val ⊔ y.val := rfl

lemma val_inf (x y : NegIntRS) : (x ⊓ y).val = x.val ⊓ y.val := rfl

/-- Meet distributes over join on `ResiduatedSemigroup.NegIntRS` ($\mathbb{Z}_{< 0}$). -/
theorem inf_sup_left (x y z : NegIntRS) : x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) :=
  NegIntRS.ext (_root_.inf_sup_left x.val y.val z.val)

/-- Join distributes over meet on `ResiduatedSemigroup.NegIntRS` ($\mathbb{Z}_{< 0}$). -/
theorem sup_inf_left (x y z : NegIntRS) : x ⊔ (y ⊓ z) = (x ⊔ y) ⊓ (x ⊔ z) :=
  NegIntRS.ext (_root_.sup_inf_left x.val y.val z.val)

/-- `ResiduatedSemigroup.NegIntRS` admits no right multiplicative identity, complementing
`ResiduatedSemigroup.NegIntRS.not_exists_unit`. -/
theorem not_exists_right_unit : ¬ ∃ e : NegIntRS, ∀ x : NegIntRS, x * e = x := by
  rintro ⟨e, he⟩
  exact not_exists_unit ⟨e, fun x ↦ (isComm e x).trans (he x)⟩

end ResiduatedSemigroup.NegIntRS

end ResiduatedSemigroupCalculus

section BoundedAndBrouwerianBridge

namespace Order.ResiduatedLatticeSemigroup

variable {S : Type*} [Order.ResiduatedLatticeSemigroup S] [OrderBot S]

@[simp, grind =] theorem bot_mul (x : S) : ⊥ * x = ⊥ :=
  le_bot_iff.mp ((ResiduatedSemigroup.mul_le_iff_le_rdiv ⊥ x ⊥).mpr bot_le)

@[simp, grind =] theorem mul_bot (x : S) : x * ⊥ = ⊥ :=
  le_bot_iff.mp ((ResiduatedSemigroup.mul_le_iff_le_ldiv x ⊥ ⊥).mpr bot_le)

/-- Every element of a lower-bounded residuated lattice-ordered semigroup lies below
$\bot \backslash \bot$. -/
theorem le_ldiv_bot_bot (x : S) : x ≤ ResiduatedSemigroup.ldiv ⊥ ⊥ :=
  ResiduatedSemigroup.le_ldiv_iff.mpr (bot_mul x).le

/-- Every element of a lower-bounded residuated lattice-ordered semigroup lies below
$\bot / \bot$. -/
theorem le_rdiv_bot_bot (x : S) : x ≤ ResiduatedSemigroup.rdiv ⊥ ⊥ :=
  ResiduatedSemigroup.le_rdiv_iff.mpr (mul_bot x).le

/-- In any lower-bounded residuated lattice-ordered semigroup,
$\bot \backslash \bot = \bot / \bot$. -/
theorem ldiv_bot_bot_eq_rdiv_bot_bot :
    ResiduatedSemigroup.ldiv (⊥ : S) ⊥ = ResiduatedSemigroup.rdiv ⊥ ⊥ :=
  le_antisymm (le_rdiv_bot_bot _) (le_ldiv_bot_bot _)

/-- Every lower-bounded residuated lattice-ordered semigroup has a definable greatest element
$\top = \bot \backslash \bot$. -/
@[instance_reducible]
def orderTopOfOrderBot : OrderTop S where
  top := ResiduatedSemigroup.ldiv ⊥ ⊥
  le_top := le_ldiv_bot_bot

lemma orderTopOfOrderBot_top :
    @Top.top S orderTopOfOrderBot.toTop = ResiduatedSemigroup.ldiv ⊥ ⊥ := rfl
end Order.ResiduatedLatticeSemigroup

namespace ResiduatedLattice
/-- In a bounded residuated lattice, $\bot \backslash \bot = \top$. -/
@[simp, grind =] theorem ldiv_bot_bot_eq_top {A : Type*} [ResiduatedLattice A] [BoundedOrder A] :
    ldiv (⊥ : A) ⊥ = ⊤ :=
  eq_top_iff.mpr (by
    rw [← ResiduatedSemigroup.ldiv_of_residuatedLattice]
    exact Order.ResiduatedLatticeSemigroup.le_ldiv_bot_bot ⊤)

/-- In a bounded residuated lattice, $\bot / \bot = \top$. -/
@[simp, grind =] theorem rdiv_bot_bot_eq_top {A : Type*} [ResiduatedLattice A] [BoundedOrder A] :
    rdiv (⊥ : A) ⊥ = ⊤ :=
  eq_top_iff.mpr (by
    rw [← ResiduatedSemigroup.rdiv_of_residuatedLattice]
    exact Order.ResiduatedLatticeSemigroup.le_rdiv_bot_bot ⊤)
end ResiduatedLattice

namespace GeneralizedHeytingAlgebra

variable {H : Type*} [GeneralizedHeytingAlgebra H]

/-- Every Brouwerian algebra (`GeneralizedHeytingAlgebra`) forms a commutative residuated lattice
with lattice meet `⊓` as multiplication, `⊤` as monoidal unit, and Heyting implication `⇨` as
residual. -/
@[instance_reducible]
def toCommResiduatedLattice : CommResiduatedLattice H where
  mul := (· ⊓ ·)
  mul_assoc := inf_assoc
  one := ⊤
  one_mul := top_inf_eq
  mul_one := inf_top_eq
  mul_comm := inf_comm
  mul_le_iff_le_himp := le_himp_iff'.symm

lemma toCommResiduatedLattice_mul_def : @Mul.mul H toCommResiduatedLattice.toMul = (· ⊓ ·) := rfl

section LocalInstance

attribute [local instance] toCommResiduatedLattice

@[grind =] lemma toCommResiduatedLattice_mul (x y : H) : x * y = x ⊓ y := rfl

@[grind =] lemma toCommResiduatedLattice_one : (1 : H) = ⊤ := rfl

/-- The commutative residuated lattice induced by a `GeneralizedHeytingAlgebra` is integral. -/
theorem toCommResiduatedLattice_isIntegral : ResiduatedLattice.IsIntegral H := fun _ ↦ le_top

/-- The commutative residuated lattice induced by a `GeneralizedHeytingAlgebra` is commutative. -/
theorem toCommResiduatedLattice_isComm : ResiduatedLattice.IsComm H := fun x y ↦ inf_comm x y
end LocalInstance
end GeneralizedHeytingAlgebra

namespace ResiduatedLattice
/-- Any residuated lattice satisfying $x \cdot y = x \sqcap y$ is automatically integral. -/
theorem isIntegral_of_mul_eq_inf {A : Type*} [ResiduatedLattice A]
    (hmul : ∀ x y : A, x * y = x ⊓ y) : IsIntegral A :=
  fun x ↦ (mul_one x).symm.le.trans ((hmul x 1).le.trans inf_le_right)

/-- Any residuated lattice satisfying $x \cdot y = x \sqcap y$ is automatically commutative. -/
theorem isComm_of_mul_eq_inf {A : Type*} [ResiduatedLattice A]
    (hmul : ∀ x y : A, x * y = x ⊓ y) : IsComm A :=
  fun x y ↦ by rw [hmul, hmul, inf_comm]

/-- Construct a `GeneralizedHeytingAlgebra` (Brouwerian algebra) from a `ResiduatedLattice`
satisfying $x \cdot y = x \sqcap y$, with top element `1` and implication `x ⇨ y = ldiv x y`. -/
@[instance_reducible]
def toGeneralizedHeytingAlgebra {A : Type*} [ResiduatedLattice A]
    (hmul : ∀ x y : A, x * y = x ⊓ y) : GeneralizedHeytingAlgebra A where
  top := 1
  le_top a := isIntegral_of_mul_eq_inf hmul a
  himp := ldiv
  le_himp_iff a b c := by rw [le_ldiv_iff, hmul, inf_comm]

lemma toGeneralizedHeytingAlgebra_top {A : Type*} [ResiduatedLattice A]
    {hmul : ∀ x y : A, x * y = x ⊓ y} :
    @Top.top A (toGeneralizedHeytingAlgebra hmul).toTop = 1 := rfl

@[grind =] lemma toGeneralizedHeytingAlgebra_himp {A : Type*} [ResiduatedLattice A]
    {hmul : ∀ x y : A, x * y = x ⊓ y} (x y : A) :
    @HImp.himp A (toGeneralizedHeytingAlgebra hmul).toHImp x y = ldiv x y := rfl

lemma toGeneralizedHeytingAlgebra_himp_eq_rdiv {A : Type*} [ResiduatedLattice A]
    (hmul : ∀ x y : A, x * y = x ⊓ y) (x y : A) :
    @HImp.himp A (toGeneralizedHeytingAlgebra hmul).toHImp x y = rdiv y x :=
  (isComm_of_mul_eq_inf hmul).ldiv_eq_rdiv x y

/-- In a residuated lattice $A$, multiplication coincides with lattice meet ($x \cdot y = x \sqcap
y$ for all $x, y \in A$) if and only if $A$ is integral ($x \le 1$) and idempotent
($x \cdot x = x$). -/
theorem mul_eq_inf_iff_isIntegral_and_mul_self {A : Type*} [ResiduatedLattice A] :
    (∀ x y : A, x * y = x ⊓ y) ↔ IsIntegral A ∧ ∀ x : A, x * x = x := by
  refine ⟨fun hmul ↦ ⟨isIntegral_of_mul_eq_inf hmul, fun x ↦ (hmul x x).trans (inf_idem x)⟩,
    fun ⟨hInt, hidem⟩ x y ↦ le_antisymm ?_ ?_⟩
  · exact le_inf ((mul_le_mul_left (hInt y) x).trans_eq (mul_one x))
      ((mul_le_mul_right (hInt x) y).trans_eq (one_mul y))
  · exact (hidem (x ⊓ y)).symm.le.trans (ResiduatedLattice.mul_le_mul inf_le_left inf_le_right)

/-- Any residuated lattice satisfying $x \cdot y = x \sqcap y$ satisfies meet-over-join
distributivity $x \sqcap (y \sqcup z) = (x \sqcap y) \sqcup (x \sqcap z)$. -/
theorem inf_sup_left_of_mul_eq_inf {A : Type*} [ResiduatedLattice A]
    (hmul : ∀ x y : A, x * y = x ⊓ y) (x y z : A) :
    x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  rw [← hmul, mul_sup, hmul, hmul]

/-- Construct a `DistribLattice` from a `ResiduatedLattice` satisfying $x \cdot y = x \sqcap y$. -/
@[instance_reducible]
def distribLatticeOfMulEqInf {A : Type*} [ResiduatedLattice A]
    (hmul : ∀ x y : A, x * y = x ⊓ y) : DistribLattice A :=
  @GeneralizedHeytingAlgebra.toDistribLattice A (toGeneralizedHeytingAlgebra hmul)

end ResiduatedLattice

namespace GeneralizedHeytingAlgebra

/-- Passing from a `GeneralizedHeytingAlgebra` to `CommResiduatedLattice` and back via
`ResiduatedLattice.toGeneralizedHeytingAlgebra` recovers the original `GeneralizedHeytingAlgebra`
structure identically. -/
theorem toGeneralizedHeytingAlgebra_toCommResiduatedLattice
    {H : Type*} (inst : GeneralizedHeytingAlgebra H) :
    @ResiduatedLattice.toGeneralizedHeytingAlgebra H
      (@CommResiduatedLattice.toResiduatedLattice H
        (@GeneralizedHeytingAlgebra.toCommResiduatedLattice H inst))
      (fun _ _ ↦ rfl) = inst := by
  cases inst; rfl

end GeneralizedHeytingAlgebra

namespace ResiduatedLattice

private lemma npow_eq_of_one_eq_of_mul_eq {A : Type*} (m₁ m₂ : Monoid A)
    (hone : m₁.one = m₂.one) (hmul : m₁.mul = m₂.mul) : m₁.npow = m₂.npow := by
  funext n x
  induction n with
  | zero => exact (m₁.npow_zero x).trans (hone.trans (m₂.npow_zero x).symm)
  | succ n ih =>
    exact (m₁.npow_succ n x).trans
      ((congrFun (congrFun hmul (m₁.npow n x)) x).trans
        ((congrArg (fun z ↦ m₂.mul z x) ih).trans (m₂.npow_succ n x).symm))

/-- Passing from a `ResiduatedLattice` satisfying $x \cdot y = x \sqcap y$ to
`GeneralizedHeytingAlgebra` and back via `GeneralizedHeytingAlgebra.toCommResiduatedLattice`
recovers the original `ResiduatedLattice` structure identically. -/
theorem toCommResiduatedLattice_toGeneralizedHeytingAlgebra {A : Type*}
    (inst : ResiduatedLattice A)
    (hmul : ∀ x y : A,
      @HMul.hMul A A A (@instHMul A inst.toMul) x y = @Min.min A inst.toMin x y) :
    @CommResiduatedLattice.toResiduatedLattice A
      (@GeneralizedHeytingAlgebra.toCommResiduatedLattice A
        (@toGeneralizedHeytingAlgebra A inst hmul)) = inst := by
  let gha := @toGeneralizedHeytingAlgebra A inst hmul
  let crl := @GeneralizedHeytingAlgebra.toCommResiduatedLattice A gha
  let rl := @CommResiduatedLattice.toResiduatedLattice A crl
  have hmul_fn : rl.mul = inst.mul := funext fun x ↦ funext fun y ↦ (hmul x y).symm
  have hrdiv_fn : rl.rdiv = inst.rdiv :=
    funext fun z ↦ funext fun y ↦
      @IsComm.ldiv_eq_rdiv A inst (@isComm_of_mul_eq_inf A inst hmul) y z
  exact @ResiduatedLattice.ext A rl inst rfl rfl rfl rfl rfl hmul_fn
    (npow_eq_of_one_eq_of_mul_eq rl.toMonoid inst.toMonoid rfl hmul_fn) rfl hrdiv_fn

/-- Exact term equivalence between Brouwerian algebras (`GeneralizedHeytingAlgebra A`) and
idempotent integral residuated lattices on `A`. -/
def generalizedHeytingAlgebraEquivIdempotentIntegralRL (A : Type*) :
    GeneralizedHeytingAlgebra A ≃
      {inst : ResiduatedLattice A //
        @IsIntegral A inst.toResiduatedLatticeOps ∧
          ∀ x : A, @HMul.hMul A A A (@instHMul A inst.toMul) x x = x} where
  toFun inst :=
    ⟨@CommResiduatedLattice.toResiduatedLattice A
      (@GeneralizedHeytingAlgebra.toCommResiduatedLattice A inst),
     (@mul_eq_inf_iff_isIntegral_and_mul_self A
      (@CommResiduatedLattice.toResiduatedLattice A
        (@GeneralizedHeytingAlgebra.toCommResiduatedLattice A inst))).mp (fun _ _ ↦ rfl)⟩
  invFun s :=
    @toGeneralizedHeytingAlgebra A s.val
      ((@mul_eq_inf_iff_isIntegral_and_mul_self A s.val).mpr s.property)
  left_inv inst :=
    GeneralizedHeytingAlgebra.toGeneralizedHeytingAlgebra_toCommResiduatedLattice inst
  right_inv s := Subtype.ext (toCommResiduatedLattice_toGeneralizedHeytingAlgebra s.val
    ((@mul_eq_inf_iff_isIntegral_and_mul_self A s.val).mpr s.property))

end ResiduatedLattice

end BoundedAndBrouwerianBridge

section WeakAndDoubleDivisionConuclei

namespace Order.ResiduatedLatticeSemigroup

/-- A unary map $\delta : S \to S$ on a residuated lattice-ordered semigroup $S$ is a weak
conucleus if it is an interior operator satisfying $\delta(x) \cdot \delta(y) \le \delta(x \cdot
y)$ for all $x, y \in S$. -/
def IsWeakConucleus {S : Type*} [Order.ResiduatedLatticeSemigroup S] (δ : S → S) : Prop :=
  ResiduatedLattice.IsInteriorOperator δ ∧ ∀ x y : S, δ x * δ y ≤ δ (x * y)

lemma isWeakConucleus_def {S : Type*} [Order.ResiduatedLatticeSemigroup S] (δ : S → S) :
    IsWeakConucleus δ =
      (ResiduatedLattice.IsInteriorOperator δ ∧ ∀ x y : S, δ x * δ y ≤ δ (x * y)) := rfl

@[simp, grind =]
lemma isWeakConucleus_iff {S : Type*} [Order.ResiduatedLatticeSemigroup S] {δ : S → S} :
    IsWeakConucleus δ ↔
      ResiduatedLattice.IsInteriorOperator δ ∧ ∀ x y : S, δ x * δ y ≤ δ (x * y) := Iff.rfl

lemma isWeakConucleus_id {S : Type*} [Order.ResiduatedLatticeSemigroup S] :
    IsWeakConucleus (id : S → S) :=
  ⟨ResiduatedLattice.isInteriorOperator_id, fun _ _ ↦ le_rfl⟩

namespace IsWeakConucleus

variable {S : Type*} [Order.ResiduatedLatticeSemigroup S] {δ : S → S}

lemma isInteriorOperator (hδ : IsWeakConucleus δ) : ResiduatedLattice.IsInteriorOperator δ := hδ.1

lemma le_self (hδ : IsWeakConucleus δ) (x : S) : δ x ≤ x := hδ.1.le_self x

lemma idempotent (hδ : IsWeakConucleus δ) (x : S) : δ (δ x) = δ x := hδ.1.idempotent x

lemma monotone (hδ : IsWeakConucleus δ) : Monotone δ := hδ.1.monotone

lemma mul_le (hδ : IsWeakConucleus δ) (x y : S) : δ x * δ y ≤ δ (x * y) := hδ.2 x y

lemma map_sup_of_fixed (hδ : IsWeakConucleus δ) {x y : S} (hx : δ x = x) (hy : δ y = y) :
    δ (x ⊔ y) = x ⊔ y :=
  le_antisymm (hδ.le_self (x ⊔ y))
    (sup_le (hx.symm.le.trans (hδ.monotone le_sup_left))
      (hy.symm.le.trans (hδ.monotone le_sup_right)))

/-- Join absorption on images of a weak conucleus:
$\delta(\delta(x) \sqcup \delta(y)) = \delta(x) \sqcup \delta(y)$. -/
theorem sup_fixed_eq (hδ : IsWeakConucleus δ) (x y : S) : δ (δ x ⊔ δ y) = δ x ⊔ δ y :=
  hδ.map_sup_of_fixed (hδ.idempotent x) (hδ.idempotent y)

lemma map_mul_of_fixed (hδ : IsWeakConucleus δ) {x y : S} (hx : δ x = x) (hy : δ y = y) :
    δ (x * y) = x * y :=
  le_antisymm (hδ.le_self (x * y)) (by simpa only [hx, hy] using hδ.mul_le x y)

/-- Product absorption on images of a weak conucleus:
$\delta(\delta(x) \cdot \delta(y)) = \delta(x) \cdot \delta(y)$. -/
theorem mul_fixed_eq (hδ : IsWeakConucleus δ) (x y : S) : δ (δ x * δ y) = δ x * δ y :=
  hδ.map_mul_of_fixed (hδ.idempotent x) (hδ.idempotent y)

/-- Meet absorption identity `(C6)` for a weak conucleus:
$\delta(x \sqcap y) = \delta(\delta(x) \sqcap \delta(y))$. -/
theorem map_inf_apply (hδ : IsWeakConucleus δ) (x y : S) : δ (x ⊓ y) = δ (δ x ⊓ δ y) :=
  le_antisymm
    ((hδ.idempotent (x ⊓ y)).symm.le.trans
      (hδ.monotone (le_inf (hδ.monotone inf_le_left) (hδ.monotone inf_le_right))))
    (hδ.monotone (inf_le_inf (hδ.le_self x) (hδ.le_self y)))

/-- Left residual absorption identity `(C7)` for a weak conucleus:
$\delta(\delta(x) \backslash y) = \delta(\delta(x) \backslash \delta(y))$. -/
theorem map_ldiv_apply_left (hδ : IsWeakConucleus δ) (x y : S) :
    δ (ResiduatedSemigroup.ldiv (δ x) y) = δ (ResiduatedSemigroup.ldiv (δ x) (δ y)) := by
  refine le_antisymm ?_ (hδ.monotone (ResiduatedSemigroup.ldiv_mono_right (δ x) (hδ.le_self y)))
  refine (hδ.1.le_iff_le_apply (hδ.idempotent (ResiduatedSemigroup.ldiv (δ x) y))).mp
    (ResiduatedSemigroup.le_ldiv_iff.mpr ?_)
  calc δ x * δ (ResiduatedSemigroup.ldiv (δ x) y)
      = δ (δ x) * δ (ResiduatedSemigroup.ldiv (δ x) y) := by rw [hδ.idempotent x]
    _ ≤ δ (δ x * ResiduatedSemigroup.ldiv (δ x) y) :=
      hδ.mul_le (δ x) (ResiduatedSemigroup.ldiv (δ x) y)
    _ ≤ δ y := hδ.monotone (ResiduatedSemigroup.mul_ldiv_le (δ x) y)

/-- Right residual absorption identity `(C7)` for a weak conucleus:
$\delta(y / \delta(x)) = \delta(\delta(y) / \delta(x))$. -/
theorem map_rdiv_apply_right (hδ : IsWeakConucleus δ) (y x : S) :
    δ (ResiduatedSemigroup.rdiv y (δ x)) = δ (ResiduatedSemigroup.rdiv (δ y) (δ x)) := by
  refine le_antisymm ?_ (hδ.monotone (ResiduatedSemigroup.rdiv_mono_left (hδ.le_self y) (δ x)))
  refine (hδ.1.le_iff_le_apply (hδ.idempotent (ResiduatedSemigroup.rdiv y (δ x)))).mp
    (ResiduatedSemigroup.le_rdiv_iff.mpr ?_)
  calc δ (ResiduatedSemigroup.rdiv y (δ x)) * δ x
      = δ (ResiduatedSemigroup.rdiv y (δ x)) * δ (δ x) := by rw [hδ.idempotent x]
    _ ≤ δ (ResiduatedSemigroup.rdiv y (δ x) * δ x) :=
      hδ.mul_le (ResiduatedSemigroup.rdiv y (δ x)) (δ x)
    _ ≤ δ y := hδ.monotone (ResiduatedSemigroup.rdiv_mul_le (δ x) y)

/-- Unital `ResiduatedLattice` specialization of `map_ldiv_apply_left`. -/
theorem map_ldiv_left {A : Type*} [ResiduatedLattice A] {δ : A → A} (hδ : IsWeakConucleus δ)
    (x y : A) :
    δ (ResiduatedLatticeOps.ldiv (δ x) y) = δ (ResiduatedLatticeOps.ldiv (δ x) (δ y)) :=
  hδ.map_ldiv_apply_left x y

/-- Unital `ResiduatedLattice` specialization of `map_rdiv_apply_right`. -/
theorem map_rdiv_right {A : Type*} [ResiduatedLattice A] {δ : A → A} (hδ : IsWeakConucleus δ)
    (y x : A) :
    δ (ResiduatedLatticeOps.rdiv y (δ x)) = δ (ResiduatedLatticeOps.rdiv (δ y) (δ x)) :=
  hδ.map_rdiv_apply_right y x
end IsWeakConucleus
end Order.ResiduatedLatticeSemigroup

namespace ResiduatedLattice

/-- A weak unital conucleus on a residuated lattice $A$ is a weak conucleus $\delta : A \to A$
whose image has $\delta(1)$ as a two-sided multiplicative unit:
$\delta(1) \cdot \delta(x) = \delta(x) = \delta(x) \cdot \delta(1)$ for all $x \in A$. -/
def IsWeakUnitalConucleus {A : Type*} [ResiduatedLattice A] (δ : A → A) : Prop :=
  Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ ∧ ∀ x : A, δ 1 * δ x = δ x ∧ δ x * δ 1 = δ x

lemma isWeakUnitalConucleus_def {A : Type*} [ResiduatedLattice A] (δ : A → A) :
    IsWeakUnitalConucleus δ =
      (Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ ∧
        ∀ x : A, δ 1 * δ x = δ x ∧ δ x * δ 1 = δ x) := rfl

@[simp, grind =] lemma isWeakUnitalConucleus_iff {A : Type*} [ResiduatedLattice A] {δ : A → A} :
    IsWeakUnitalConucleus δ ↔
      Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ ∧
        ∀ x : A, δ 1 * δ x = δ x ∧ δ x * δ 1 = δ x :=
  Iff.rfl

namespace IsWeakUnitalConucleus

variable {A : Type*} [ResiduatedLattice A] {δ : A → A}

lemma isWeakConucleus (hδ : IsWeakUnitalConucleus δ) :
    Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ :=
  hδ.1

lemma isInteriorOperator (hδ : IsWeakUnitalConucleus δ) : IsInteriorOperator δ := hδ.1.1

lemma le_self (hδ : IsWeakUnitalConucleus δ) (x : A) : δ x ≤ x := hδ.1.le_self x

lemma idempotent (hδ : IsWeakUnitalConucleus δ) (x : A) : δ (δ x) = δ x := hδ.1.idempotent x

lemma monotone (hδ : IsWeakUnitalConucleus δ) : Monotone δ := hδ.1.monotone

lemma mul_le (hδ : IsWeakUnitalConucleus δ) (x y : A) : δ x * δ y ≤ δ (x * y) := hδ.1.mul_le x y

lemma map_one_mul_apply (hδ : IsWeakUnitalConucleus δ) (x : A) : δ 1 * δ x = δ x :=
  (hδ.2 x).1

lemma mul_map_one_apply (hδ : IsWeakUnitalConucleus δ) (x : A) : δ x * δ 1 = δ x :=
  (hδ.2 x).2

/-- Meet absorption identity `(C6)` for a weak unital conucleus. -/
theorem map_inf_apply (hδ : IsWeakUnitalConucleus δ) (x y : A) : δ (x ⊓ y) = δ (δ x ⊓ δ y) :=
  hδ.1.map_inf_apply x y

/-- Left residual absorption identity `(C7)` for a weak unital conucleus. -/
theorem map_ldiv_apply_left (hδ : IsWeakUnitalConucleus δ) (x y : A) :
    δ (ldiv (δ x) y) = δ (ldiv (δ x) (δ y)) := hδ.1.map_ldiv_left x y

/-- Right residual absorption identity `(C7)` for a weak unital conucleus. -/
theorem map_rdiv_apply_right (hδ : IsWeakUnitalConucleus δ) (y x : A) :
    δ (rdiv y (δ x)) = δ (rdiv (δ y) (δ x)) := hδ.1.map_rdiv_right y x
end IsWeakUnitalConucleus

/-- A strict unit-fixing conucleus (`IsConucleus`) is equivalently a weak unital conucleus
(`IsWeakUnitalConucleus`) satisfying $\delta(1) = 1$. -/
theorem isConucleus_iff_isWeakUnitalConucleus_and_map_one {A : Type*} [ResiduatedLattice A]
    {δ : A → A} : IsConucleus δ ↔ IsWeakUnitalConucleus δ ∧ δ 1 = 1 := by
  rw [isConucleus_iff, isWeakUnitalConucleus_iff,
    Order.ResiduatedLatticeSemigroup.isWeakConucleus_iff]
  refine ⟨fun ⟨hint, hmul, h1⟩ ↦ ⟨⟨⟨hint, hmul⟩, fun x ↦ ?_⟩, h1⟩,
    fun ⟨⟨⟨hint, hmul⟩, _⟩, h1⟩ ↦ ⟨hint, hmul, h1⟩⟩
  rw [h1, one_mul, mul_one]; exact ⟨rfl, rfl⟩

lemma IsConucleus.isWeakUnitalConucleus {A : Type*} [ResiduatedLattice A] {δ : A → A}
    (hδ : IsConucleus δ) : IsWeakUnitalConucleus δ :=
  (isConucleus_iff_isWeakUnitalConucleus_and_map_one.mp hδ).1

namespace ConucleusImage

section WeakSemigroup

variable {S : Type*} [Order.ResiduatedLatticeSemigroup S] {δ : S → S}

/-- Residuated lattice-ordered semigroup structure on `ConucleusImage δ` for a weak conucleus
$\delta : S \to S$, with joins and products inherited from $S$, meets
$x \sqcap_\delta y = \delta(x \sqcap y)$, and residuals
$x \backslash_\delta z = \delta(x \backslash z)$ and $z /_\delta y = \delta(z / y)$. -/
@[instance_reducible]
def instResiduatedLatticeSemigroupOfWeak
    (hδ : Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ) :
    Order.ResiduatedLatticeSemigroup (ConucleusImage δ) :=
  { (Subtype.partialOrder _) with
    sup x y := ⟨x.val ⊔ y.val, hδ.map_sup_of_fixed x.property y.property⟩
    le_sup_left _ _ := le_sup_left
    le_sup_right _ _ := le_sup_right
    sup_le _ _ _ := sup_le
    inf x y := ⟨δ (x.val ⊓ y.val), hδ.idempotent (x.val ⊓ y.val)⟩
    inf_le_left x y := (hδ.le_self (x.val ⊓ y.val)).trans inf_le_left
    inf_le_right x y := (hδ.le_self (x.val ⊓ y.val)).trans inf_le_right
    le_inf x _ _ hxy hxz := (hδ.1.le_iff_le_apply x.property).mp (le_inf hxy hxz)
    mul x y := ⟨x.val * y.val, hδ.map_mul_of_fixed x.property y.property⟩
    mul_assoc x y z := ext (mul_assoc x.val y.val z.val)
    ldiv x z := ⟨δ (ResiduatedSemigroup.ldiv x.val z.val),
      hδ.idempotent (ResiduatedSemigroup.ldiv x.val z.val)⟩
    rdiv z y := ⟨δ (ResiduatedSemigroup.rdiv z.val y.val),
      hδ.idempotent (ResiduatedSemigroup.rdiv z.val y.val)⟩
    mul_le_iff_le_rdiv x y z :=
      (ResiduatedSemigroup.mul_le_iff_le_rdiv x.val y.val z.val).trans
          (hδ.1.le_iff_le_apply x.property)
    mul_le_iff_le_ldiv x y z :=
      (ResiduatedSemigroup.mul_le_iff_le_ldiv x.val y.val z.val).trans
          (hδ.1.le_iff_le_apply y.property) }

@[simp, grind =] lemma val_sup_ofWeak {hδ : Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ}
    (x y : ConucleusImage δ) :
    (@Max.max _ (instResiduatedLatticeSemigroupOfWeak hδ).toMax x y).val = x.val ⊔ y.val := rfl

@[simp, grind =] lemma val_inf_ofWeak {hδ : Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ}
    (x y : ConucleusImage δ) :
    (@Min.min _ (instResiduatedLatticeSemigroupOfWeak hδ).toMin x y).val = δ (x.val ⊓ y.val) := rfl

@[simp, grind =] lemma val_mul_ofWeak {hδ : Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ}
    (x y : ConucleusImage δ) :
    (@HMul.hMul _ _ _ (@instHMul _ (instResiduatedLatticeSemigroupOfWeak hδ).toMul) x y).val =
      x.val * y.val := rfl

@[simp, grind =] lemma val_ldiv_ofWeak {hδ : Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ}
    (x z : ConucleusImage δ) :
    (@ResiduatedSemigroup.ldiv _
      (instResiduatedLatticeSemigroupOfWeak hδ).toResiduatedSemigroup x z).val =
      δ (ResiduatedSemigroup.ldiv x.val z.val) := rfl

@[simp, grind =] lemma val_rdiv_ofWeak {hδ : Order.ResiduatedLatticeSemigroup.IsWeakConucleus δ}
    (z y : ConucleusImage δ) :
    (@ResiduatedSemigroup.rdiv _
      (instResiduatedLatticeSemigroupOfWeak hδ).toResiduatedSemigroup z y).val =
      δ (ResiduatedSemigroup.rdiv z.val y.val) := rfl

end WeakSemigroup

variable {A : Type*} [ResiduatedLattice A] {δ : A → A}

/-- Residuated lattice structure on `ConucleusImage δ` for a weak unital conucleus $\delta$, with
unit $1_\delta = \delta(1)$, meets $x \sqcap_\delta y = \delta(x \sqcap y)$, and residuals
$x \backslash_\delta z = \delta(x \backslash z)$ and $z /_\delta y = \delta(z / y)$. -/
@[instance_reducible]
def instResiduatedLatticeOfWeakUnital (hδ : IsWeakUnitalConucleus δ) :
    ResiduatedLattice (ConucleusImage δ) :=
  { (Subtype.partialOrder _) with
    sup x y := ⟨x.val ⊔ y.val, hδ.1.map_sup_of_fixed x.property y.property⟩
    le_sup_left _ _ := le_sup_left
    le_sup_right _ _ := le_sup_right
    sup_le _ _ _ := sup_le
    inf x y := ⟨δ (x.val ⊓ y.val), hδ.idempotent (x.val ⊓ y.val)⟩
    inf_le_left x y := (hδ.le_self (x.val ⊓ y.val)).trans inf_le_left
    inf_le_right x y := (hδ.le_self (x.val ⊓ y.val)).trans inf_le_right
    le_inf x _ _ hxy hxz := (hδ.1.1.le_iff_le_apply x.property).mp (le_inf hxy hxz)
    mul x y := ⟨x.val * y.val, hδ.1.map_mul_of_fixed x.property y.property⟩
    one := ⟨δ 1, hδ.idempotent 1⟩
    mul_assoc x y z := ext (mul_assoc x.val y.val z.val)
    one_mul x := ext ((congrArg (δ 1 * ·) x.property.symm).trans
        ((hδ.map_one_mul_apply x.val).trans x.property))
    mul_one x := ext ((congrArg (· * δ 1) x.property.symm).trans
        ((hδ.mul_map_one_apply x.val).trans x.property))
    ldiv x z := ⟨δ (ldiv x.val z.val), hδ.idempotent (ldiv x.val z.val)⟩
    rdiv z y := ⟨δ (rdiv z.val y.val), hδ.idempotent (rdiv z.val y.val)⟩
    mul_le_iff_le_rdiv x y z :=
      (ResiduatedLattice.mul_le_iff_le_rdiv x.val y.val z.val).trans
          (hδ.1.1.le_iff_le_apply x.property)
    mul_le_iff_le_ldiv x y z :=
      (ResiduatedLattice.mul_le_iff_le_ldiv x.val y.val z.val).trans
          (hδ.1.1.le_iff_le_apply y.property) }

@[simp] lemma val_one_ofWeakUnital {hδ : IsWeakUnitalConucleus δ} :
    (@OfNat.ofNat (ConucleusImage δ) 1
      (@One.toOfNat1 (ConucleusImage δ) (instResiduatedLatticeOfWeakUnital hδ).toOne)).val = δ 1 :=
  rfl

@[simp, grind =] lemma val_sup_ofWeakUnital {hδ : IsWeakUnitalConucleus δ}
    (x y : ConucleusImage δ) :
    (@Max.max _ (instResiduatedLatticeOfWeakUnital hδ).toMax x y).val = x.val ⊔ y.val := rfl

@[simp, grind =] lemma val_inf_ofWeakUnital {hδ : IsWeakUnitalConucleus δ}
    (x y : ConucleusImage δ) :
    (@Min.min _ (instResiduatedLatticeOfWeakUnital hδ).toMin x y).val = δ (x.val ⊓ y.val) := rfl

@[simp, grind =] lemma val_mul_ofWeakUnital {hδ : IsWeakUnitalConucleus δ}
    (x y : ConucleusImage δ) :
    (@HMul.hMul _ _ _ (@instHMul _ (instResiduatedLatticeOfWeakUnital hδ).toMul) x y).val =
      x.val * y.val := rfl

@[simp, grind =] lemma val_ldiv_ofWeakUnital {hδ : IsWeakUnitalConucleus δ}
    (x z : ConucleusImage δ) :
    (@ResiduatedLatticeOps.ldiv _
      (instResiduatedLatticeOfWeakUnital hδ).toResiduatedLatticeOps x z).val =
          δ (ldiv x.val z.val) := rfl

@[simp, grind =] lemma val_rdiv_ofWeakUnital {hδ : IsWeakUnitalConucleus δ}
    (z y : ConucleusImage δ) :
    (@ResiduatedLatticeOps.rdiv _
      (instResiduatedLatticeOfWeakUnital hδ).toResiduatedLatticeOps z y).val =
          δ (rdiv z.val y.val) := rfl

end ConucleusImage

end ResiduatedLattice

namespace Order.ResiduatedLatticeSemigroup

/-- An element $p$ of a residuated lattice-ordered semigroup $S$ is positive if
$p \backslash x \le x$, $x / p \le x$, $x \le p \cdot x$, and $x \le x \cdot p$ hold for all
$x \in S$. -/
def IsPositiveElement {S : Type*} [Order.ResiduatedLatticeSemigroup S] (p : S) : Prop :=
  ∀ x : S, ResiduatedSemigroup.ldiv p x ≤ x ∧ ResiduatedSemigroup.rdiv x p ≤ x ∧
    x ≤ p * x ∧ x ≤ x * p

lemma isPositiveElement_def {S : Type*} [Order.ResiduatedLatticeSemigroup S] (p : S) :
    IsPositiveElement p =
      (∀ x : S, ResiduatedSemigroup.ldiv p x ≤ x ∧ ResiduatedSemigroup.rdiv x p ≤ x ∧
        x ≤ p * x ∧ x ≤ x * p) := rfl

@[simp, grind =]
lemma isPositiveElement_iff {S : Type*} [Order.ResiduatedLatticeSemigroup S] {p : S} :
    IsPositiveElement p ↔
      ∀ x : S, ResiduatedSemigroup.ldiv p x ≤ x ∧ ResiduatedSemigroup.rdiv x p ≤ x ∧
        x ≤ p * x ∧ x ≤ x * p := Iff.rfl

/-- In any residuated lattice-ordered semigroup $S$, an element $p \in S$ is positive if and only
if $x \le p \cdot x$ and $x \le x \cdot p$ hold for all $x \in S$. -/
theorem isPositiveElement_iff_le_mul {S : Type*} [Order.ResiduatedLatticeSemigroup S] {p : S} :
    IsPositiveElement p ↔ ∀ x : S, x ≤ p * x ∧ x ≤ x * p :=
  ⟨fun hp x ↦ ⟨(hp x).2.2.1, (hp x).2.2.2⟩,
   fun h x ↦
     ⟨(h (ResiduatedSemigroup.ldiv p x)).1.trans (ResiduatedSemigroup.mul_ldiv_le p x),
      (h (ResiduatedSemigroup.rdiv x p)).2.trans (ResiduatedSemigroup.rdiv_mul_le p x),
      (h x).1, (h x).2⟩⟩

/-- In any residuated lattice-ordered semigroup $S$, an element $p \in S$ is positive if and only
if $p \backslash x \le x$ and $x / p \le x$ hold for all $x \in S$. -/
theorem isPositiveElement_iff_div_le {S : Type*} [Order.ResiduatedLatticeSemigroup S] {p : S} :
    IsPositiveElement p ↔
      ∀ x : S, ResiduatedSemigroup.ldiv p x ≤ x ∧ ResiduatedSemigroup.rdiv x p ≤ x :=
  ⟨fun hp x ↦ ⟨(hp x).1, (hp x).2.1⟩,
   fun h x ↦
     ⟨(h x).1, (h x).2,
      (ResiduatedSemigroup.le_ldiv_iff.mpr le_rfl).trans (h (p * x)).1,
      (ResiduatedSemigroup.le_rdiv_iff.mpr le_rfl).trans (h (x * p)).2⟩⟩

/-- In a unital `ResiduatedLattice`, `IsPositiveElement p` holds if and only if $1 \le p$. -/
theorem isPositiveElement_iff_one_le {A : Type*} [ResiduatedLattice A] {p : A} :
    IsPositiveElement p ↔ 1 ≤ p := by
  refine ⟨fun hp ↦ ?_, fun hp x ↦ ?_⟩
  · have h := (hp 1).2.2.2; rwa [one_mul] at h
  · exact ⟨(ResiduatedSemigroup.ldiv_anti_left hp x).trans_eq (by simp),
      (ResiduatedSemigroup.rdiv_anti_right x hp).trans_eq (by simp),
      (one_mul x).symm.le.trans (ResiduatedSemigroup.mul_le_mul_right hp x),
      (mul_one x).symm.le.trans (ResiduatedSemigroup.mul_le_mul_left hp x)⟩

lemma isPositiveElement_one {A : Type*} [ResiduatedLattice A] : IsPositiveElement (1 : A) :=
  isPositiveElement_iff_one_le.mpr le_rfl

/-- An element $p$ of a residuated lattice-ordered semigroup $S$ is a positive idempotent if
$p \cdot p = p$ and $p$ is positive (`IsPositiveElement p`). -/
def IsPositiveIdempotent {S : Type*} [Order.ResiduatedLatticeSemigroup S] (p : S) : Prop :=
  p * p = p ∧ IsPositiveElement p

lemma isPositiveIdempotent_def {S : Type*} [Order.ResiduatedLatticeSemigroup S] (p : S) :
    IsPositiveIdempotent p = (p * p = p ∧ IsPositiveElement p) := rfl

@[simp, grind =]
lemma isPositiveIdempotent_iff {S : Type*} [Order.ResiduatedLatticeSemigroup S] {p : S} :
    IsPositiveIdempotent p ↔ p * p = p ∧ IsPositiveElement p := Iff.rfl

lemma isPositiveIdempotent_one {A : Type*} [ResiduatedLattice A] : IsPositiveIdempotent (1 : A) :=
  ⟨mul_one 1, isPositiveElement_one⟩

/-- The Galatos–Jipsen double-division operator $\delta_p(x) = (p \backslash x) / p$. -/
def doubleDiv {S : Type*} [Order.ResiduatedLatticeSemigroup S] (p x : S) : S :=
  ResiduatedSemigroup.rdiv (ResiduatedSemigroup.ldiv p x) p

lemma doubleDiv_def {S : Type*} [Order.ResiduatedLatticeSemigroup S] (p x : S) :
    doubleDiv p x = ResiduatedSemigroup.rdiv (ResiduatedSemigroup.ldiv p x) p := rfl

/-- Associativity/symmetry of double division: $(p \backslash x) / p = p \backslash (x / p)$. -/
theorem doubleDiv_eq_ldiv_rdiv {S : Type*} [Order.ResiduatedLatticeSemigroup S] (p x : S) :
    doubleDiv p x = ResiduatedSemigroup.ldiv p (ResiduatedSemigroup.rdiv x p) :=
  ResiduatedSemigroup.rdiv_ldiv_comm p p x

lemma doubleDiv_mono {S : Type*} [Order.ResiduatedLatticeSemigroup S] (p : S) :
    Monotone (doubleDiv p) :=
  fun _ _ h ↦ ResiduatedSemigroup.rdiv_mono_left (ResiduatedSemigroup.ldiv_mono_right p h) p

namespace IsPositiveElement

variable {S : Type*} [Order.ResiduatedLatticeSemigroup S] {p : S}

lemma ldiv_le (hp : IsPositiveElement p) (x : S) : ResiduatedSemigroup.ldiv p x ≤ x := (hp x).1

lemma rdiv_le (hp : IsPositiveElement p) (x : S) : ResiduatedSemigroup.rdiv x p ≤ x := (hp x).2.1

lemma le_mul_left (hp : IsPositiveElement p) (x : S) : x ≤ p * x := (hp x).2.2.1

lemma le_mul_right (hp : IsPositiveElement p) (x : S) : x ≤ x * p := (hp x).2.2.2

lemma doubleDiv_le (hp : IsPositiveElement p) (x : S) : doubleDiv p x ≤ x :=
  (hp.rdiv_le (ResiduatedSemigroup.ldiv p x)).trans (hp.ldiv_le x)

/-- For positive $p$, $p \cdot a = a \iff p \backslash a = a$. -/
theorem mul_left_eq_self_iff_ldiv_eq_self (hp : IsPositiveElement p) {a : S} :
    p * a = a ↔ ResiduatedSemigroup.ldiv p a = a :=
  ⟨fun h ↦ le_antisymm (hp.ldiv_le a) (ResiduatedSemigroup.le_ldiv_iff.mpr h.le),
   fun h ↦ le_antisymm ((congrArg (p * ·) h.symm).le.trans
     (ResiduatedSemigroup.mul_ldiv_le p a)) (hp.le_mul_left a)⟩

/-- For positive $p$, $a \cdot p = a \iff a / p = a$. -/
theorem mul_right_eq_self_iff_rdiv_eq_self (hp : IsPositiveElement p) {a : S} :
    a * p = a ↔ ResiduatedSemigroup.rdiv a p = a :=
  ⟨fun h ↦ le_antisymm (hp.rdiv_le a) (ResiduatedSemigroup.le_rdiv_iff.mpr h.le),
   fun h ↦ le_antisymm ((congrArg (· * p) h.symm).le.trans
     (ResiduatedSemigroup.rdiv_mul_le p a)) (hp.le_mul_right a)⟩

/-- For positive $p$, $\delta_p(a) = a \iff a \cdot p = a \wedge p \cdot a = a$. -/
theorem doubleDiv_eq_self_iff (hp : IsPositiveElement p) {a : S} :
    doubleDiv p a = a ↔ a * p = a ∧ p * a = a := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hr, hl⟩ ↦ ?_⟩
  · refine le_antisymm ?_ (hp.le_mul_right a)
    calc a * p = ResiduatedSemigroup.rdiv (ResiduatedSemigroup.ldiv p a) p * p := by
          rw [← doubleDiv_def, h]
      _ ≤ ResiduatedSemigroup.ldiv p a :=
          ResiduatedSemigroup.rdiv_mul_le p (ResiduatedSemigroup.ldiv p a)
      _ ≤ a := hp.ldiv_le a
  · refine le_antisymm ?_ (hp.le_mul_left a)
    calc p * a = p * ResiduatedSemigroup.ldiv p (ResiduatedSemigroup.rdiv a p) := by
          rw [← doubleDiv_eq_ldiv_rdiv, h]
      _ ≤ ResiduatedSemigroup.rdiv a p :=
          ResiduatedSemigroup.mul_ldiv_le p (ResiduatedSemigroup.rdiv a p)
      _ ≤ a := hp.rdiv_le a
  · rw [doubleDiv_def, hp.mul_left_eq_self_iff_ldiv_eq_self.mp hl,
      hp.mul_right_eq_self_iff_rdiv_eq_self.mp hr]
end IsPositiveElement

namespace IsPositiveIdempotent
variable {S : Type*} [Order.ResiduatedLatticeSemigroup S] {p : S}

lemma mul_self (hp : IsPositiveIdempotent p) : p * p = p := hp.1

lemma isPositiveElement (hp : IsPositiveIdempotent p) : IsPositiveElement p := hp.2

/-- For a positive idempotent $p$, the double-division map $\delta_p(x) = (p \backslash x) / p$ is
a weak conucleus on $S$. -/
theorem isWeakConucleus_doubleDiv (hp : IsPositiveIdempotent p) :
    IsWeakConucleus (doubleDiv p) := by
  refine ⟨⟨doubleDiv_mono p, fun x ↦ ?_, hp.2.doubleDiv_le⟩, fun x y ↦ ?_⟩
  · rw [doubleDiv_def, doubleDiv_def, ← ResiduatedSemigroup.rdiv_ldiv_comm,
      ResiduatedSemigroup.ldiv_ldiv, ResiduatedSemigroup.rdiv_rdiv, hp.mul_self]
  · rw [doubleDiv_def p (x * y)]
    refine ResiduatedSemigroup.le_rdiv_iff.mpr (ResiduatedSemigroup.le_ldiv_iff.mpr ?_)
    have hmul_eq : p * (doubleDiv p x * doubleDiv p y * p) =
        (p * doubleDiv p x) * (doubleDiv p y * p) := by simp only [mul_assoc]
    rw [hmul_eq]
    have hx : p * doubleDiv p x ≤ x :=
      (ResiduatedSemigroup.mul_le_mul_left (hp.2.rdiv_le (ResiduatedSemigroup.ldiv p x)) p).trans
        (ResiduatedSemigroup.mul_ldiv_le p x)
    have hy : doubleDiv p y * p ≤ y := by
      rw [doubleDiv_eq_ldiv_rdiv]
      exact (ResiduatedSemigroup.mul_le_mul_right
        (hp.2.ldiv_le (ResiduatedSemigroup.rdiv y p)) p).trans
        (ResiduatedSemigroup.rdiv_mul_le p y)
    exact ResiduatedSemigroup.mul_le_mul hx hy

/-- For a positive idempotent $p$, $p \cdot a = a \iff p \backslash a = a$. -/
theorem mul_left_eq_self_iff_ldiv_eq_self (hp : IsPositiveIdempotent p) {a : S} :
    p * a = a ↔ ResiduatedSemigroup.ldiv p a = a := hp.2.mul_left_eq_self_iff_ldiv_eq_self

/-- For a positive idempotent $p$, $a \cdot p = a \iff a / p = a$. -/
theorem mul_right_eq_self_iff_rdiv_eq_self (hp : IsPositiveIdempotent p) {a : S} :
    a * p = a ↔ ResiduatedSemigroup.rdiv a p = a := hp.2.mul_right_eq_self_iff_rdiv_eq_self

/-- For a positive idempotent $p$, $\delta_p(a) = a \iff a \cdot p = a \wedge p \cdot a = a$. -/
theorem doubleDiv_eq_self_iff (hp : IsPositiveIdempotent p) {a : S} :
    doubleDiv p a = a ↔ a * p = a ∧ p * a = a := hp.2.doubleDiv_eq_self_iff

lemma doubleDiv_self (hp : IsPositiveIdempotent p) : doubleDiv p p = p :=
  hp.doubleDiv_eq_self_iff.mpr ⟨hp.mul_self, hp.mul_self⟩
end IsPositiveIdempotent

/-- The double-division image $p \backslash S / p = \{a \in S \mid a \cdot p = a \wedge p \cdot a =
a\}$ of an element $p$ in a multiplicative structure $S$. -/
def DoubleDivImage {S : Type*} [Mul S] (p : S) : Type _ := {a : S // a * p = a ∧ p * a = a}

namespace DoubleDivImage
lemma doubleDivImage_def {S : Type*} [Mul S] (p : S) :
    DoubleDivImage p = {a : S // a * p = a ∧ p * a = a} := rfl

@[ext] lemma ext {S : Type*} [Mul S] {p : S} {x y : DoubleDivImage p} (h : x.val = y.val) : x = y :=
  Subtype.ext h

@[simp, grind =] lemma val_mul_self_right {S : Type*} [Mul S] {p : S} (x : DoubleDivImage p) :
    x.val * p = x.val := x.property.1

@[simp, grind =] lemma self_mul_val_left {S : Type*} [Mul S] {p : S} (x : DoubleDivImage p) :
    p * x.val = x.val := x.property.2

section Closure
variable {S : Type*} [Order.ResiduatedLatticeSemigroup S] {p : S}

/-- `DoubleDivImage p` is closed under binary joins `⊔`. -/
theorem sup_mem {a b : S} (ha : a * p = a ∧ p * a = a) (hb : b * p = b ∧ p * b = b) :
    (a ⊔ b) * p = a ⊔ b ∧ p * (a ⊔ b) = a ⊔ b :=
  ⟨by rw [sup_mul, ha.1, hb.1], by rw [mul_sup, ha.2, hb.2]⟩

/-- For positive `p`, `DoubleDivImage p` is closed under binary meets `⊓`. -/
theorem inf_mem (hp : IsPositiveElement p) {a b : S}
    (ha : a * p = a ∧ p * a = a) (hb : b * p = b ∧ p * b = b) :
    (a ⊓ b) * p = a ⊓ b ∧ p * (a ⊓ b) = a ⊓ b :=
  ⟨le_antisymm (le_inf ((ResiduatedSemigroup.mul_le_mul_right inf_le_left p).trans_eq ha.1)
      ((ResiduatedSemigroup.mul_le_mul_right inf_le_right p).trans_eq hb.1))
      (hp.le_mul_right (a ⊓ b)),
   le_antisymm (le_inf ((ResiduatedSemigroup.mul_le_mul_left inf_le_left p).trans_eq ha.2)
      ((ResiduatedSemigroup.mul_le_mul_left inf_le_right p).trans_eq hb.2))
      (hp.le_mul_left (a ⊓ b))⟩

/-- `DoubleDivImage p` is closed under semigroup multiplication `*`. -/
theorem mul_mem {a b : S} (ha : a * p = a ∧ p * a = a) (hb : b * p = b ∧ p * b = b) :
    (a * b) * p = a * b ∧ p * (a * b) = a * b :=
  ⟨by rw [mul_assoc, hb.1], by rw [← mul_assoc, ha.2]⟩

/-- For positive `p`, `DoubleDivImage p` is closed under left division `ldiv`. -/
theorem ldiv_mem (hp : IsPositiveElement p) {a b : S}
    (ha : a * p = a ∧ p * a = a) (hb : b * p = b ∧ p * b = b) :
    ResiduatedSemigroup.ldiv a b * p = ResiduatedSemigroup.ldiv a b ∧
      p * ResiduatedSemigroup.ldiv a b = ResiduatedSemigroup.ldiv a b :=
  ⟨hp.mul_right_eq_self_iff_rdiv_eq_self.mpr
      (by rw [ResiduatedSemigroup.rdiv_ldiv_comm, hp.mul_right_eq_self_iff_rdiv_eq_self.mp hb.1]),
   hp.mul_left_eq_self_iff_ldiv_eq_self.mpr (by rw [ResiduatedSemigroup.ldiv_ldiv, ha.1])⟩

/-- For positive `p`, `DoubleDivImage p` is closed under right division `rdiv`. -/
theorem rdiv_mem (hp : IsPositiveElement p) {a b : S}
    (ha : a * p = a ∧ p * a = a) (hb : b * p = b ∧ p * b = b) :
    ResiduatedSemigroup.rdiv b a * p = ResiduatedSemigroup.rdiv b a ∧
      p * ResiduatedSemigroup.rdiv b a = ResiduatedSemigroup.rdiv b a :=
  ⟨hp.mul_right_eq_self_iff_rdiv_eq_self.mpr (by rw [ResiduatedSemigroup.rdiv_rdiv, ha.2]),
   hp.mul_left_eq_self_iff_ldiv_eq_self.mpr
      (by rw [← ResiduatedSemigroup.rdiv_ldiv_comm, hp.mul_left_eq_self_iff_ldiv_eq_self.mp hb.2])⟩

/-- For a positive idempotent `p`, every `doubleDiv p x` lies in `DoubleDivImage p`. -/
theorem doubleDiv_mem (hp : IsPositiveIdempotent p) (x : S) :
    doubleDiv p x * p = doubleDiv p x ∧ p * doubleDiv p x = doubleDiv p x :=
  hp.doubleDiv_eq_self_iff.mp (hp.isWeakConucleus_doubleDiv.idempotent x)

/-- Galatos–Jipsen localization theorem: for a positive idempotent $p \in S$ in a residuated
lattice-ordered semigroup $S$, `DoubleDivImage p` is a unital `ResiduatedLattice` with unit `p`
and with all five binary operations (`⊔`, `⊓`, `*`, `ldiv`, `rdiv`) inherited directly from `S`. -/
@[instance_reducible]
def instResiduatedLattice (hp : IsPositiveIdempotent p) :
    ResiduatedLattice (DoubleDivImage p) :=
  { (Subtype.partialOrder _) with
    sup x y := ⟨x.val ⊔ y.val, sup_mem x.property y.property⟩
    le_sup_left _ _ := le_sup_left
    le_sup_right _ _ := le_sup_right
    sup_le _ _ _ := sup_le
    inf x y := ⟨x.val ⊓ y.val, inf_mem hp.2 x.property y.property⟩
    inf_le_left _ _ := inf_le_left
    inf_le_right _ _ := inf_le_right
    le_inf _ _ _ := le_inf
    mul x y := ⟨x.val * y.val, mul_mem x.property y.property⟩
    one := ⟨p, hp.1, hp.1⟩
    mul_assoc x y z := ext (mul_assoc x.val y.val z.val)
    one_mul x := ext x.property.2
    mul_one x := ext x.property.1
    ldiv x z := ⟨ResiduatedSemigroup.ldiv x.val z.val, ldiv_mem hp.2 x.property z.property⟩
    rdiv z y := ⟨ResiduatedSemigroup.rdiv z.val y.val, rdiv_mem hp.2 y.property z.property⟩
    mul_le_iff_le_rdiv x y z := ResiduatedSemigroup.mul_le_iff_le_rdiv x.val y.val z.val
    mul_le_iff_le_ldiv x y z := ResiduatedSemigroup.mul_le_iff_le_ldiv x.val y.val z.val }

@[simp, grind =] lemma val_sup {hp : IsPositiveIdempotent p} (x y : DoubleDivImage p) :
    (@Max.max _ (instResiduatedLattice hp).toMax x y).val = x.val ⊔ y.val := rfl

@[simp, grind =] lemma val_inf {hp : IsPositiveIdempotent p} (x y : DoubleDivImage p) :
    (@Min.min _ (instResiduatedLattice hp).toMin x y).val = x.val ⊓ y.val := rfl

@[simp, grind =] lemma val_mul {hp : IsPositiveIdempotent p} (x y : DoubleDivImage p) :
    (@HMul.hMul _ _ _ (@instHMul _ (instResiduatedLattice hp).toMul) x y).val = x.val * y.val := rfl

@[simp] lemma val_one {hp : IsPositiveIdempotent p} :
    (@OfNat.ofNat (DoubleDivImage p) 1
      (@One.toOfNat1 (DoubleDivImage p) (instResiduatedLattice hp).toOne)).val = p := rfl

@[simp, grind =] lemma val_ldiv {hp : IsPositiveIdempotent p} (x z : DoubleDivImage p) :
    (@ResiduatedLatticeOps.ldiv _ (instResiduatedLattice hp).toResiduatedLatticeOps x z).val =
      ResiduatedSemigroup.ldiv x.val z.val := rfl

@[simp, grind =] lemma val_rdiv {hp : IsPositiveIdempotent p} (z y : DoubleDivImage p) :
    (@ResiduatedLatticeOps.rdiv _ (instResiduatedLattice hp).toResiduatedLatticeOps z y).val =
      ResiduatedSemigroup.rdiv z.val y.val := rfl

end Closure

end DoubleDivImage

end Order.ResiduatedLatticeSemigroup

end WeakAndDoubleDivisionConuclei

section NegativeConeJoinIrreducibility

namespace ResiduatedLattice

variable {A : Type*} [ResiduatedLattice A]

lemma pow_le_one_of_le_one {a : A} (ha : a ≤ 1) : ∀ n : ℕ, a ^ n ≤ 1
  | 0 => (pow_zero a).le
  | n + 1 => by
    rw [pow_succ]
    exact (ResiduatedLattice.mul_le_mul (pow_le_one_of_le_one ha n) ha).trans_eq (mul_one 1)

lemma pow_le_pow_of_le_one {a : A} (ha : a ≤ 1) {m n : ℕ} (hmn : m ≤ n) : a ^ n ≤ a ^ m := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [pow_add]
  exact (mul_le_mul_left (pow_le_one_of_le_one ha k) (a ^ m)).trans_eq (mul_one (a ^ m))

private lemma pow_sup_eq_one_of_le_one {x y : A} (hx : x ≤ 1) (hy : y ≤ 1) (hxy : x ⊔ y = 1) :
    ∀ m : ℕ, x ^ m ⊔ y = 1
  | 0 => by rw [pow_zero, sup_eq_left.mpr hy]
  | m + 1 => by
    have ih := pow_sup_eq_one_of_le_one hx hy hxy m
    refine le_antisymm (sup_le (pow_le_one_of_le_one hx (m + 1)) hy) ?_
    have hx_le : x ≤ x ^ (m + 1) ⊔ y := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * (x ^ m ⊔ y) := by rw [ih]
        _ = x * x ^ m ⊔ x * y := mul_sup x (x ^ m) y
        _ = x ^ (m + 1) ⊔ x * y := by rw [pow_succ']
        _ ≤ x ^ (m + 1) ⊔ y :=
          sup_le_sup_left ((mul_le_mul_right hx y).trans_eq (one_mul y)) _
    calc (1 : A) = x ⊔ y := hxy.symm
      _ ≤ (x ^ (m + 1) ⊔ y) ⊔ y := sup_le_sup_right hx_le y
      _ = x ^ (m + 1) ⊔ y := by rw [sup_assoc, sup_idem]

/-- In any residuated lattice, if $a \le 1$, $b \le 1$, and $a \sqcup b = 1$, then
$a^m \sqcup b^n = 1$ for all $m, n \in \mathbb{N}$. -/
theorem pow_sup_pow_eq_one_of_le_one {a b : A} (ha : a ≤ 1) (hb : b ≤ 1) (hab : a ⊔ b = 1)
    (m n : ℕ) : a ^ m ⊔ b ^ n = 1 := by
  have hm : b ⊔ a ^ m = 1 := by rw [sup_comm]; exact pow_sup_eq_one_of_le_one ha hb hab m
  rw [sup_comm]
  exact pow_sup_eq_one_of_le_one hb (pow_le_one_of_le_one ha m) hm n

namespace RLFilter

/-- The principal multiplicative $1$-filter $\{z \in A \mid \exists n \in \mathbb{N},\; a^n \le
z\}$ generated by a negative-cone element $a \le 1$ in a residuated lattice. -/
def ofLeOne {a : A} (ha : a ≤ 1) : RLFilter A where
  val := {z : A | ∃ n : ℕ, a ^ n ≤ z}
  property :=
    ⟨⟨0, (pow_zero a).le⟩,
     fun _ _ ⟨n, hn⟩ hxy ↦ ⟨n, hn.trans hxy⟩,
     fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ ↦
       ⟨m + n, le_inf
         ((pow_le_pow_of_le_one ha (Nat.le_add_right m n)).trans hm)
         ((pow_le_pow_of_le_one ha (Nat.le_add_left n m)).trans hn)⟩,
     fun _ _ ⟨m, hm⟩ ⟨n, hn⟩ ↦
       ⟨m + n, (pow_add a m n).le.trans (ResiduatedLattice.mul_le_mul hm hn)⟩⟩

lemma ofLeOne_def {a : A} (ha : a ≤ 1) : (ofLeOne ha : Set A) = {z : A | ∃ n : ℕ, a ^ n ≤ z} := rfl

@[simp, grind =] lemma mem_ofLeOne_iff {a : A} {ha : a ≤ 1} {z : A} :
    z ∈ ofLeOne ha ↔ ∃ n : ℕ, a ^ n ≤ z := Iff.rfl

lemma self_mem_ofLeOne {a : A} (ha : a ≤ 1) : a ∈ ofLeOne ha :=
  mem_ofLeOne_iff.mpr ⟨1, (pow_one a).le⟩

@[simp, grind =] lemma mem_bot_iff {z : A} : z ∈ (⊥ : RLFilter A) ↔ 1 ≤ z := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ (⊥ : RLFilter A).mem_of_le (⊥ : RLFilter A).one_mem hz⟩
  have hbot : (⊥ : RLFilter A) ≤ ofLeOne (le_rfl : (1 : A) ≤ 1) := bot_le
  obtain ⟨n, hn⟩ := mem_ofLeOne_iff.mp (hbot hz); rwa [one_pow] at hn

/-- For $a \le 1$, `RLFilter.ofLeOne ha = ⊥` if and only if $a = 1$. -/
@[simp, grind =] theorem ofLeOne_eq_bot_iff {a : A} (ha : a ≤ 1) : ofLeOne ha = ⊥ ↔ a = 1 := by
  refine ⟨fun h ↦ le_antisymm ha (mem_bot_iff.mp (h ▸ self_mem_ofLeOne ha)),
    fun h ↦ eq_bot_iff.mpr fun z hz ↦ ?_⟩
  obtain ⟨n, hn⟩ := mem_ofLeOne_iff.mp hz; rw [h, one_pow] at hn; exact mem_bot_iff.mpr hn

/-- If $a \le 1$, $b \le 1$, and $a \sqcup b = 1$, then `RLFilter.ofLeOne ha ⊓ RLFilter.ofLeOne hb
= ⊥`. -/
theorem ofLeOne_inf_ofLeOne_eq_bot {a b : A} (ha : a ≤ 1) (hb : b ≤ 1) (hab : a ⊔ b = 1) :
    ofLeOne ha ⊓ ofLeOne hb = ⊥ := by
  refine eq_bot_iff.mpr fun z hz ↦ ?_
  obtain ⟨m, hm⟩ := mem_ofLeOne_iff.mp ((inf_le_left : ofLeOne ha ⊓ ofLeOne hb ≤ ofLeOne ha) hz)
  obtain ⟨n, hn⟩ := mem_ofLeOne_iff.mp ((inf_le_right : ofLeOne ha ⊓ ofLeOne hb ≤ ofLeOne hb) hz)
  refine mem_bot_iff.mpr ?_
  rw [← pow_sup_pow_eq_one_of_le_one ha hb hab m n]; exact sup_le hm hn
end RLFilter

namespace NormalRLFilter
/-- On a commutative residuated lattice, `{z : A | ∃ n : ℕ, a ^ n ≤ z}` for $a \le 1$ is a normal
multiplicative $1$-filter (`NormalRLFilter A`). -/
def ofLeOne (hcomm : IsComm A) {a : A} (ha : a ≤ 1) : NormalRLFilter A where
  val := RLFilter.ofLeOne ha
  property := hcomm.isNormalRLFilter_of_isMultiplicativeOneFilter (RLFilter.ofLeOne ha).property

lemma ofLeOne_def (hcomm : IsComm A) {a : A} (ha : a ≤ 1) :
    (ofLeOne hcomm ha : Set A) = {z : A | ∃ n : ℕ, a ^ n ≤ z} := rfl

@[simp, grind =] lemma mem_ofLeOne_iff {hcomm : IsComm A} {a : A} {ha : a ≤ 1} {z : A} :
    z ∈ ofLeOne hcomm ha ↔ ∃ n : ℕ, a ^ n ≤ z := Iff.rfl

private lemma toRLFilter_bot (hcomm : IsComm A) :
    (⊥ : NormalRLFilter A).toRLFilter = (⊥ : RLFilter A) := by
  ext z
  rw [mem_toRLFilter, mem_bot_iff, RLFilter.mem_bot_iff]
  exact ⟨fun h ↦ by
      obtain ⟨n, hn⟩ := mem_ofLeOne_iff.mp (h (ofLeOne hcomm (le_rfl : (1 : A) ≤ 1)))
      rwa [one_pow] at hn,
    fun h F ↦ F.toRLFilter.mem_of_le F.toRLFilter.one_mem h⟩

/-- For $a \le 1$ in a commutative residuated lattice, `NormalRLFilter.ofLeOne hcomm ha = ⊥` iff
$a = 1$. -/
@[simp, grind =] theorem ofLeOne_eq_bot_iff (hcomm : IsComm A) {a : A} (ha : a ≤ 1) :
    ofLeOne hcomm ha = ⊥ ↔ a = 1 := by
  rw [← RLFilter.ofLeOne_eq_bot_iff ha, ← toRLFilter_bot hcomm]
  exact ⟨congrArg toRLFilter, fun h ↦ ext fun z ↦ by simpa using RLFilter.ext_iff.mp h z⟩

/-- In a commutative residuated lattice, if $a \le 1$, $b \le 1$, and $a \sqcup b = 1$, then
`NormalRLFilter.ofLeOne hcomm ha ⊓ NormalRLFilter.ofLeOne hcomm hb = ⊥`. -/
theorem ofLeOne_inf_ofLeOne_eq_bot (hcomm : IsComm A) {a b : A} (ha : a ≤ 1) (hb : b ≤ 1)
    (hab : a ⊔ b = 1) : ofLeOne hcomm ha ⊓ ofLeOne hcomm hb = ⊥ := by
  have hRL := RLFilter.ofLeOne_inf_ofLeOne_eq_bot ha hb hab
  rw [← toRLFilter_bot hcomm] at hRL
  exact ext fun z ↦ RLFilter.ext_iff.mp hRL z
end NormalRLFilter

/-- For any normal multiplicative $1$-filter $F$ on a residuated lattice $A$ and any negative-cone
element $x \le 1$, $(x, 1) \in \Theta(F)$ if and only if $x \in F$. -/
theorem mem_cTheta_one_iff_of_le_one {F : NormalRLFilter A} {x : A} (hx : x ≤ 1) :
    (x, 1) ∈ cTheta F ↔ x ∈ F := by
  rw [mem_cTheta_iff, ldiv_one_left]
  exact ⟨fun h ↦ h.2, fun h ↦
    ⟨F.toRLFilter.mem_of_le F.toRLFilter.one_mem (le_ldiv_iff.mpr ((mul_one x).trans_le hx)), h⟩⟩

/-- Specialization of `mem_cTheta_one_iff_of_le_one` to `NormalRLFilter.ofLeOne`: for $a, x \le 1$
in a commutative residuated lattice, $(x, 1) \in \Theta(F(a))$ iff $\exists n \in \mathbb{N},\;
a^n \le x$. -/
theorem NormalRLFilter.mem_cTheta_ofLeOne_one_iff (hcomm : IsComm A) {a x : A} (ha : a ≤ 1)
    (hx : x ≤ 1) :
    (x, 1) ∈ cTheta (NormalRLFilter.ofLeOne hcomm ha) ↔ x ∈ NormalRLFilter.ofLeOne hcomm ha :=
  mem_cTheta_one_iff_of_le_one hx

/-- Join-irreducibility of $1$ in the negative cone: if $A$ is a commutative residuated lattice
whose bottom congruence $\bot \in \mathrm{Con}\,\mathbf{A}$ is meet-irreducible, then for all
$a, b \le 1$ with $a \sqcup b = 1$, either $a = 1$ or $b = 1$. -/
theorem eq_one_or_eq_one_of_sup_eq_one_of_bot_meetIrred (hcomm : IsComm A)
    (hmI : ∀ c₁ c₂ : RLCon A, c₁ ⊓ c₂ = ⊥ → c₁ = ⊥ ∨ c₂ = ⊥)
    {a b : A} (ha : a ≤ 1) (hb : b ≤ 1) (hab : a ⊔ b = 1) :
    a = 1 ∨ b = 1 := by
  let F₁ := NormalRLFilter.ofLeOne hcomm ha
  let F₂ := NormalRLFilter.ofLeOne hcomm hb
  have hF_inf : F₁ ⊓ F₂ = ⊥ := NormalRLFilter.ofLeOne_inf_ofLeOne_eq_bot hcomm ha hb hab
  have hc_bot : cThetaOrderIso (⊥ : NormalRLFilter A) = ⊥ :=
    eq_bot_iff.mpr (cThetaOrderIso.le_symm_apply.mp bot_le)
  have hc_inf : cThetaOrderIso F₁ ⊓ cThetaOrderIso F₂ = ⊥ := by
    refine eq_bot_iff.mpr ?_
    rw [← hc_bot, ← hF_inf]
    exact cThetaOrderIso.symm_apply_le.mp
      (le_inf (cThetaOrderIso.symm_apply_le.mpr inf_le_left)
        (cThetaOrderIso.symm_apply_le.mpr inf_le_right))
  rcases hmI (cThetaOrderIso F₁) (cThetaOrderIso F₂) hc_inf with h₁ | h₂
  · left; rw [← hc_bot] at h₁
    exact (NormalRLFilter.ofLeOne_eq_bot_iff hcomm ha).mp (cThetaOrderIso.injective h₁)
  · right; rw [← hc_bot] at h₂
    exact (NormalRLFilter.ofLeOne_eq_bot_iff hcomm hb).mp (cThetaOrderIso.injective h₂)

end ResiduatedLattice

end NegativeConeJoinIrreducibility

module

public import PaperLib.Logic.QuantumAlgebra.BEAlgebra

/-!
# BCK Algebras and Quantum B-Algebras

This module formalizes BCK algebras (via Grzaślewicz's minimal axiomatization), bounded BCK
algebras, Iorgulescu's characterization of BCK algebras among BE algebras, Walendziak's theorem on
join-commutative BE algebras (`BEAlgebra.IsSupComm`), self-distributive BE algebras
(`BEAlgebra.IsSelfDistributive`) and their involutive commutativity laws, Rump–Yang quantum
B-algebras (`QuantumBAlgebra`) and integral quantum B-algebras (`IntegralQuantumBAlgebra`), the
equivalence between BCK algebras and commutative integral quantum B-algebras, and concrete positive
and negative finite benchmark models (`Bool` and the three-element Gödel chain
`ThreeElemGodelBCK`).

## Main declarations

- `BCKAlgebra`, `BoundedBCKAlgebra`: BCK algebras $(X, \to, 1)$ axiomatized by prefixing, left
  unit, right top absorption, and implication antisymmetry, together with bounded BCK algebras
  carrying a bottom element $0$.
- `BCKAlgebra.bckImp_self`, `BCKAlgebra.toPartialOrder`, `BCKAlgebra.bckImp_anti_left`,
  `BCKAlgebra.le_bckImp`, `BCKAlgebra.bckImp_bckImp_self`, `BCKAlgebra.le_bckImp_bckImp`,
  `BCKAlgebra.bckImp_left_comm`, `BCKAlgebra.bckImp_mono_right`,
  `BCKAlgebra.bckImp_bckImp_bckImp`, `BCKAlgebra.le_bckImp_comm`, `BCKAlgebra.toBEAlgebra`:
  fundamental calculus of BCK algebras and their canonical BE algebra structure.
- `BEAlgebra.toBCKAlgebra`, `BCKAlgebra.equivBEAlgebraSubtype`: Iorgulescu's characterization of
  BCK algebras as BE algebras satisfying prefixing and order antisymmetry.
- `BEAlgebra.IsSupComm`, `BEAlgebra.IsSelfDistributive`, `BEAlgebra.toBCKAlgebraOfIsSupComm`,
  `BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm`,
  `InvolutiveBEAlgebra.cup_comm_of_isSelfDistributive`,
  `InvolutiveBEAlgebra.cap_comm_of_isSelfDistributive`,
  `InvolutiveBEAlgebra.isSupComm_of_isSelfDistributive`: join commutativity, self-distributivity,
  Walendziak's theorem, involutivity of bounded join-commutative BE algebras, and commutativity of
  derived lattice-like operations in self-distributive involutive BE algebras.
- `QuantumBAlgebra`, `QuantumBAlgebra.IsUnitElem`, `QuantumBAlgebra.IsUnital`,
  `QuantumBAlgebra.unit_unique`, `QuantumBAlgebra.IsCommutative`, `IntegralQuantumBAlgebra`:
  Rump–Yang quantum B-algebras with two residuated implications, uniqueness of units, and integral
  quantum B-algebras.
- `BCKAlgebra.toIntegralQuantumBAlgebra`, `BCKAlgebra.isCommutative_toIntegralQuantumBAlgebra`,
  `IntegralQuantumBAlgebra.toBCKAlgebraOfIsCommutative`,
  `BCKAlgebra.equivCommIntegralQuantumBAlgebra`: equivalence between BCK algebras and commutative
  integral quantum B-algebras on the same carrier.
- `Bool.instBCKAlgebra`, `Bool.instBoundedBCKAlgebra`, `Bool.instIntegralQuantumBAlgebra`,
  `Bool.isSupComm`, `Bool.isSelfDistributive`, `ThreeElemGodelBCK`,
  `not_isSupComm_threeElemGodelBCK`: concrete positive and negative benchmark models.

## References

* Lavinia Corina Ciungu (2023), "Quantum-Wajsberg algebras", arXiv:2303.16481 — originating
  paper for QuantumWajsbergAlgebra, m-BE equivalences, and Wajsberg/QMV structural bridges;
  completely uncited in PaperLib and annotations.
* Roberto Giuntini (1995/1996) & Stanley Gudder — classical literature for quantum-MV (QMV)
  algebras and supplement (S-)algebras named in QuantumMVAlgebra.lean docstrings with empty
  annotation metadata.
* Afrodita Iorgulescu (2008), Andrzej Walendziak (2008), & Wolfgang Rump / Y. C. Yang (2014) —
  classical sources for BE/BCK characterizations, join-commutative BE algebras, and quantum
  B-algebras named in BCKAlgebra.lean without annotation citations.
-/

@[expose] public section

section BCKAlgebraTheory

/-- A *BCK algebra* $(X, \to, 1)$ with partial order $x \le y \iff x \to y = 1$, axiomatized via
Grzaślewicz's minimal system: prefixing $(x \to y) \to ((y \to z) \to (x \to z)) = 1$, left unit
$1 \to x = x$, right top absorption $x \to 1 = 1$, and antisymmetry of implication. -/
class BCKAlgebra (X : Type*) extends One X, LE X where
  /-- Implication operation $\to$ of the BCK algebra. -/
  bckImp : X → X → X
  /-- Prefixing (syllogism) law: $(x \to y) \to ((y \to z) \to (x \to z)) = 1$. -/
  bckImp_trans (x y z : X) : bckImp (bckImp x y) (bckImp (bckImp y z) (bckImp x z)) = 1
  /-- Left unit law: $1 \to x = x$. -/
  one_bckImp (x : X) : bckImp 1 x = x
  /-- Right absorption of top: $x \to 1 = 1$. -/
  bckImp_one (x : X) : bckImp x 1 = 1
  /-- Antisymmetry of implication: if $x \to y = 1$ and $y \to x = 1$, then $x = y$. -/
  bckImp_antisymm {x y : X} : bckImp x y = 1 → bckImp y x = 1 → x = y
  /-- Order characterization: $x \le y \iff x \to y = 1$. -/
  le_iff_bckImp_eq_one (x y : X) : x ≤ y ↔ bckImp x y = 1

attribute [simp, grind =]
  BCKAlgebra.bckImp_trans
  BCKAlgebra.one_bckImp
  BCKAlgebra.bckImp_one

namespace BCKAlgebra

/-- Extensionality for `BCKAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : BCKAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (himp : ∀ x y : X, @bckImp X A x y = @bckImp X B x y) : A = B := by
  cases A
  cases B
  dsimp only at h1 himp
  rename_i oA leA impA _ _ _ _ lhA oB leB impB _ _ _ _ lhB
  have ho : oA = oB := by cases oA; cases oB; exact congrArg One.mk h1
  subst ho
  have himpf : impA = impB := funext₂ himp
  subst himpf
  have hle : leA = leB := by
    cases leA; cases leB
    congr 1
    funext x y
    exact propext ((lhA x y).trans (lhB x y).symm)
  subst hle
  rfl

section BasicCalculus

variable {X : Type*} [BCKAlgebra X]

/-- Reflexivity of implication $x \to x = 1$, derived from prefixing at $(1, 1, x)$ and
$1 \to x = x$. -/
@[simp, grind =]
theorem bckImp_self (x : X) : bckImp x x = 1 := by
  simpa only [one_bckImp] using bckImp_trans (1 : X) 1 x

/-- Reflexivity of the BCK order: $x \le x$. -/
theorem le_refl (x : X) : x ≤ x :=
  (le_iff_bckImp_eq_one x x).2 (bckImp_self x)

/-- Transitivity of the BCK order: $x \le y$ and $y \le z$ imply $x \le z$. -/
theorem le_trans {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rw [le_iff_bckImp_eq_one] at hxy hyz ⊢
  have h := bckImp_trans x y z
  simpa only [hxy, hyz, one_bckImp] using h

/-- Antisymmetry of the BCK order: $x \le y$ and $y \le x$ imply $x = y$. -/
theorem le_antisymm {x y : X} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  bckImp_antisymm ((le_iff_bckImp_eq_one x y).1 hxy) ((le_iff_bckImp_eq_one y x).1 hyx)

/-- Top element law for the BCK order: $x \le 1$. -/
theorem le_one (x : X) : x ≤ 1 :=
  (le_iff_bckImp_eq_one x 1).2 (bckImp_one x)

/-- If $1 \le x$ in a BCK algebra, then $x = 1$. -/
theorem eq_one_of_one_le {x : X} (hx : (1 : X) ≤ x) : x = 1 :=
  le_antisymm (le_one x) hx

/-- Characterization $1 \le x \iff x = 1$ in a BCK algebra. -/
theorem one_le_iff {x : X} : (1 : X) ≤ x ↔ x = 1 :=
  ⟨eq_one_of_one_le, fun h ↦ h ▸ BCKAlgebra.le_refl (1 : X)⟩

/-- Implication is antitone in its first argument: $x \le y$ implies $y \to z \le x \to z$. -/
theorem bckImp_anti_left {x y : X} (h : x ≤ y) (z : X) : bckImp y z ≤ bckImp x z := by
  rw [le_iff_bckImp_eq_one] at h ⊢
  have ht := bckImp_trans x y z
  simpa only [h, one_bckImp] using ht

/-- Lower bound $x \le y \to x$ in any BCK algebra. -/
theorem le_bckImp (x y : X) : x ≤ bckImp y x := by
  simpa only [one_bckImp] using bckImp_anti_left (le_one y) x

/-- Identity $x \to (y \to x) = 1$ in any BCK algebra. -/
@[simp, grind =]
theorem bckImp_bckImp_self (x y : X) : bckImp x (bckImp y x) = 1 :=
  (le_iff_bckImp_eq_one x (bckImp y x)).1 (le_bckImp x y)

/-- Double-implication bound $x \le (x \to y) \to y$ in any BCK algebra. -/
theorem le_bckImp_bckImp (x y : X) : x ≤ bckImp (bckImp x y) y := by
  rw [le_iff_bckImp_eq_one]
  simpa only [one_bckImp] using bckImp_trans (1 : X) x y

/-- Exchange law $x \to (y \to z) = y \to (x \to z)$ in any BCK algebra. -/
theorem bckImp_left_comm (x y z : X) : bckImp x (bckImp y z) = bckImp y (bckImp x z) := by
  have hle : ∀ a b c : X, bckImp a (bckImp b c) ≤ bckImp b (bckImp a c) := fun a b c ↦
    le_trans
      ((le_iff_bckImp_eq_one _ _).2 (bckImp_trans a (bckImp b c) c))
      (bckImp_anti_left (le_bckImp_bckImp b c) (bckImp a c))
  exact le_antisymm (hle x y z) (hle y x z)

/-- Implication is monotone in its second argument: $x \le y$ implies $z \to x \le z \to y$. -/
theorem bckImp_mono_right {x y : X} (h : x ≤ y) (z : X) : bckImp z x ≤ bckImp z y := by
  rw [le_iff_bckImp_eq_one] at h ⊢
  have ht := bckImp_trans z x y
  rw [bckImp_left_comm, h, one_bckImp] at ht
  exact ht

/-- Triple-implication reduction $((y \to x) \to x) \to x = y \to x$ in any BCK algebra. -/
@[simp, grind =]
theorem bckImp_bckImp_bckImp (x y : X) : bckImp (bckImp (bckImp y x) x) x = bckImp y x :=
  le_antisymm
    (bckImp_anti_left (le_bckImp_bckImp y x) x)
    (le_bckImp_bckImp (bckImp y x) x)

/-- Galois-like symmetry $z \le y \to x \iff y \le z \to x$ in any BCK algebra. -/
theorem le_bckImp_comm (x y z : X) : z ≤ bckImp y x ↔ y ≤ bckImp z x := by
  rw [le_iff_bckImp_eq_one, le_iff_bckImp_eq_one, bckImp_left_comm]

end BasicCalculus

/-- Canonical `PartialOrder` induced by a `BCKAlgebra` structure, sharing `LE` definitionally. -/
@[instance_reducible]
def toPartialOrder (X : Type*) [A : BCKAlgebra X] : PartialOrder X where
  toLE := A.toLE
  le_refl := BCKAlgebra.le_refl
  le_trans _ _ _ := BCKAlgebra.le_trans
  le_antisymm _ _ := BCKAlgebra.le_antisymm

/-- Every BCK algebra is canonically a BE algebra, sharing `1`, `≤`, and implication
definitionally. -/
instance (priority := 100) toBEAlgebra {X : Type*} [A : BCKAlgebra X] : BEAlgebra X where
  toOne := A.toOne
  toLE := A.toLE
  imp := bckImp
  imp_self := bckImp_self
  imp_one := bckImp_one
  one_imp := one_bckImp
  imp_left_comm := bckImp_left_comm
  le_iff_imp_eq_one := le_iff_bckImp_eq_one

@[simp]
theorem imp_eq_bckImp {X : Type*} [BCKAlgebra X] (x y : X) :
    BEAlgebra.imp x y = bckImp x y :=
  rfl

end BCKAlgebra

namespace BEAlgebra

/-- Iorgulescu's converse characterization: a BE algebra satisfying prefixing and order
antisymmetry is a BCK algebra. -/
@[instance_reducible]
def toBCKAlgebra {X : Type*} [A : BEAlgebra X]
    (hTrans : ∀ x y z : X, imp (imp x y) (imp (imp y z) (imp x z)) = 1)
    (hAnti : ∀ ⦃x y : X⦄, x ≤ y → y ≤ x → x = y) : BCKAlgebra X where
  toOne := A.toOne
  toLE := A.toLE
  bckImp := imp
  bckImp_trans := hTrans
  one_bckImp := one_imp
  bckImp_one := imp_one
  bckImp_antisymm {x y} hxy hyx :=
    hAnti ((le_iff_imp_eq_one x y).2 hxy) ((le_iff_imp_eq_one y x).2 hyx)
  le_iff_bckImp_eq_one := le_iff_imp_eq_one

/-- The top element of `BEAlgebra.toBCKAlgebra hTrans hAnti` is definitionally `1`. -/
theorem toBCKAlgebra_one {X : Type*} [BEAlgebra X]
    (hTrans : ∀ x y z : X, imp (imp x y) (imp (imp y z) (imp x z)) = 1)
    (hAnti : ∀ ⦃x y : X⦄, x ≤ y → y ≤ x → x = y) :
    @One.one X (toBCKAlgebra hTrans hAnti).toOne = 1 :=
  rfl

/-- Implication in `BEAlgebra.toBCKAlgebra hTrans hAnti` is definitionally `BEAlgebra.imp`. -/
theorem toBCKAlgebra_bckImp {X : Type*} [BEAlgebra X]
    (hTrans : ∀ x y z : X, imp (imp x y) (imp (imp y z) (imp x z)) = 1)
    (hAnti : ∀ ⦃x y : X⦄, x ≤ y → y ≤ x → x = y) (x y : X) :
    @BCKAlgebra.bckImp X (toBCKAlgebra hTrans hAnti) x y = imp x y :=
  rfl

/-- Round-trip identity: converting `BEAlgebra.toBCKAlgebra` back to `BEAlgebra` recovers the
original BE algebra structure. -/
@[simp]
theorem toBCKAlgebra_toBEAlgebra {X : Type*} [A : BEAlgebra X]
    (hTrans : ∀ x y z : X, imp (imp x y) (imp (imp y z) (imp x z)) = 1)
    (hAnti : ∀ ⦃x y : X⦄, x ≤ y → y ≤ x → x = y) :
    @BCKAlgebra.toBEAlgebra X (toBCKAlgebra hTrans hAnti) = A :=
  BEAlgebra.ext rfl (fun _ _ ↦ rfl)

end BEAlgebra

namespace BCKAlgebra

/-- Round-trip identity: rebuilding a BCK algebra from its underlying BE algebra recovers the
original BCK algebra structure. -/
@[simp]
theorem toBEAlgebra_toBCKAlgebra {X : Type*} (A : BCKAlgebra X)
    (hTrans : ∀ x y z : X,
      @BEAlgebra.imp X A.toBEAlgebra (@BEAlgebra.imp X A.toBEAlgebra x y)
        (@BEAlgebra.imp X A.toBEAlgebra (@BEAlgebra.imp X A.toBEAlgebra y z)
          (@BEAlgebra.imp X A.toBEAlgebra x z)) = @One.one X A.toOne)
    (hAnti : ∀ ⦃x y : X⦄, @LE.le X A.toLE x y → @LE.le X A.toLE y x → x = y) :
    @BEAlgebra.toBCKAlgebra X A.toBEAlgebra hTrans hAnti = A :=
  BCKAlgebra.ext rfl (fun _ _ ↦ rfl)

/-- Bundled equivalence between `BCKAlgebra` structures on `X` and `BEAlgebra` structures on `X`
satisfying prefixing and order antisymmetry. -/
def equivBEAlgebraSubtype (X : Type*) :
    BCKAlgebra X ≃
      { A : BEAlgebra X //
        (∀ x y z : X,
          @BEAlgebra.imp X A (@BEAlgebra.imp X A x y)
            (@BEAlgebra.imp X A (@BEAlgebra.imp X A y z) (@BEAlgebra.imp X A x z)) =
            @One.one X A.toOne) ∧
          ∀ ⦃x y : X⦄, @LE.le X A.toLE x y → @LE.le X A.toLE y x → x = y } where
  toFun A := ⟨@BCKAlgebra.toBEAlgebra X A, @bckImp_trans X A, @BCKAlgebra.le_antisymm X A⟩
  invFun A := @BEAlgebra.toBCKAlgebra X A.val A.property.1 A.property.2
  left_inv A := toBEAlgebra_toBCKAlgebra A (@bckImp_trans X A) (@BCKAlgebra.le_antisymm X A)
  right_inv A := Subtype.ext (@BEAlgebra.toBCKAlgebra_toBEAlgebra X A.val A.property.1 A.property.2)

@[simp]
theorem equivBEAlgebraSubtype_apply {X : Type*} (A : BCKAlgebra X) :
    equivBEAlgebraSubtype X A =
      ⟨@BCKAlgebra.toBEAlgebra X A, @bckImp_trans X A, @BCKAlgebra.le_antisymm X A⟩ :=
  rfl

@[simp]
theorem equivBEAlgebraSubtype_symm_apply {X : Type*}
    (A : { A : BEAlgebra X //
      (∀ x y z : X,
        @BEAlgebra.imp X A (@BEAlgebra.imp X A x y)
          (@BEAlgebra.imp X A (@BEAlgebra.imp X A y z) (@BEAlgebra.imp X A x z)) =
          @One.one X A.toOne) ∧
        ∀ ⦃x y : X⦄, @LE.le X A.toLE x y → @LE.le X A.toLE y x → x = y }) :
    (equivBEAlgebraSubtype X).symm A = @BEAlgebra.toBCKAlgebra X A.val A.property.1 A.property.2 :=
  rfl

end BCKAlgebra

/-- A *bounded BCK algebra* $(X, \to, 0, 1)$ is a BCK algebra with a least element $0 \le x$. -/
class BoundedBCKAlgebra (X : Type*) extends BCKAlgebra X, Zero X where
  /-- Bottom element axiom: $0 \le x$ for all $x \in X$. -/
  zero_le (x : X) : (0 : X) ≤ x

namespace BoundedBCKAlgebra

open BCKAlgebra

/-- Extensionality for `BoundedBCKAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : BoundedBCKAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @bckImp X A.toBCKAlgebra x y = @bckImp X B.toBCKAlgebra x y) :
    A = B := by
  cases A
  cases B
  rename_i baseA zA _ baseB zB _
  have hbase : baseA = baseB := BCKAlgebra.ext h1 himp
  subst hbase
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  subst hz
  rfl

/-- Every bounded BCK algebra is canonically a bounded BE algebra, sharing `0` and `toBEAlgebra`
definitionally. -/
instance (priority := 100) toBoundedBEAlgebra {X : Type*} [A : BoundedBCKAlgebra X] :
    BoundedBEAlgebra X where
  toBEAlgebra := BCKAlgebra.toBEAlgebra
  toZero := A.toZero
  zero_le := A.zero_le

/-- Evaluation $0 \to x = 1$ in a bounded BCK algebra. -/
@[simp, grind =]
theorem zero_bckImp {X : Type*} [BoundedBCKAlgebra X] (x : X) : bckImp (0 : X) x = 1 :=
  (le_iff_bckImp_eq_one 0 x).1 (zero_le x)

end BoundedBCKAlgebra

end BCKAlgebraTheory

section SupCommAndSelfDistributive

namespace BEAlgebra

/-- A BE algebra is *join-commutative* (or *commutative* in the BCK/BE sense) if its derived join
$x \sqcup_{\mathrm{BE}} y = (x \to y) \to y$ is commutative: $x \sqcup_{\mathrm{BE}} y =
y \sqcup_{\mathrm{BE}} x$ for all $x, y$. -/
def IsSupComm (X : Type*) [BEAlgebra X] : Prop :=
  ∀ x y : X, cup x y = cup y x

/-- Definitional unfolding of `IsSupComm`. -/
theorem isSupComm_def (X : Type*) [BEAlgebra X] :
    IsSupComm X = ∀ x y : X, cup x y = cup y x :=
  rfl

@[simp, grind =]
theorem isSupComm_iff {X : Type*} [BEAlgebra X] :
    IsSupComm X ↔ ∀ x y : X, cup x y = cup y x :=
  Iff.rfl

/-- A BE algebra is *self-distributive* if $x \to (y \to z) = (x \to y) \to (x \to z)$ for all
$x, y, z$. -/
def IsSelfDistributive (X : Type*) [BEAlgebra X] : Prop :=
  ∀ x y z : X, imp x (imp y z) = imp (imp x y) (imp x z)

/-- Definitional unfolding of `IsSelfDistributive`. -/
theorem isSelfDistributive_def (X : Type*) [BEAlgebra X] :
    IsSelfDistributive X = ∀ x y z : X, imp x (imp y z) = imp (imp x y) (imp x z) :=
  rfl

@[simp, grind =]
theorem isSelfDistributive_iff {X : Type*} [BEAlgebra X] :
    IsSelfDistributive X ↔ ∀ x y z : X, imp x (imp y z) = imp (imp x y) (imp x z) :=
  Iff.rfl

/-- Walendziak's theorem: every join-commutative BE algebra is a BCK algebra. -/
@[instance_reducible]
def toBCKAlgebraOfIsSupComm {X : Type*} [BEAlgebra X] (h : IsSupComm X) : BCKAlgebra X :=
  toBCKAlgebra
    (fun x y z ↦ by
      have hmono : ∀ {u v : X}, u ≤ v → ∀ w : X, imp w u ≤ imp w v := by
        intro u v huv w
        have hv : v = imp (imp v u) u := by
          rw [← cup_def, ← h u v, cup_eq_right_of_le huv]
        rw [le_iff_imp_eq_one, hv, imp_left_comm w (imp v u) u, imp_imp_self]
      have hstep : imp x y ≤ imp x (cup y z) := hmono (le_cup y z) x
      rw [le_iff_imp_eq_one, cup_def, imp_left_comm x (imp y z) z] at hstep
      exact hstep)
    (fun x y hxy hyx ↦
      (cup_eq_right_of_le hyx).symm.trans ((h y x).trans (cup_eq_right_of_le hxy)))

/-- Implication in `BEAlgebra.toBCKAlgebraOfIsSupComm h` is definitionally `BEAlgebra.imp`. -/
theorem toBCKAlgebraOfIsSupComm_bckImp {X : Type*} [BEAlgebra X] (h : IsSupComm X) (x y : X) :
    @BCKAlgebra.bckImp X (toBCKAlgebraOfIsSupComm h) x y = imp x y :=
  rfl

/-- Converting `BEAlgebra.toBCKAlgebraOfIsSupComm h` back to `BEAlgebra` recovers the original BE
algebra structure. -/
theorem toBCKAlgebraOfIsSupComm_toBEAlgebra {X : Type*} [A : BEAlgebra X] (h : IsSupComm X) :
    @BCKAlgebra.toBEAlgebra X (toBCKAlgebraOfIsSupComm h) = A :=
  BEAlgebra.ext rfl (fun _ _ ↦ rfl)

end BEAlgebra

namespace BoundedBEAlgebra

/-- Every join-commutative bounded BE algebra is involutive ($x^{**} = x$), since
$x^{**} = x \sqcup_{\mathrm{BE}} 0 = 0 \sqcup_{\mathrm{BE}} x = x$. -/
@[instance_reducible]
def toInvolutiveBEAlgebraOfIsSupComm {X : Type*} [A : BoundedBEAlgebra X]
    (h : BEAlgebra.IsSupComm X) : InvolutiveBEAlgebra X where
  toBoundedBEAlgebra := A
  bCompl_bCompl x := by
    rw [← BoundedBEAlgebra.cup_zero, (BEAlgebra.isSupComm_iff.mp h) x 0,
      BoundedBEAlgebra.zero_cup]

/-- Converting `BoundedBEAlgebra.toInvolutiveBEAlgebraOfIsSupComm h` back to `BoundedBEAlgebra`
definitionally recovers the ambient bounded BE algebra structure. -/
theorem toInvolutiveBEAlgebraOfIsSupComm_toBoundedBEAlgebra {X : Type*} [A : BoundedBEAlgebra X]
    (h : BEAlgebra.IsSupComm X) :
    (toInvolutiveBEAlgebraOfIsSupComm h).toBoundedBEAlgebra = A :=
  rfl

end BoundedBEAlgebra

namespace InvolutiveBEAlgebra

open BEAlgebra BoundedBEAlgebra

/-- In a self-distributive involutive BE algebra, the derived join $\sqcup_{\mathrm{BE}}$ is
commutative. -/
theorem cup_comm_of_isSelfDistributive {X : Type*} [InvolutiveBEAlgebra X]
    (h : BEAlgebra.IsSelfDistributive X) (x y : X) : cup x y = cup y x := by
  have hTrans : ∀ a b c : X, imp (imp a b) (imp (imp b c) (imp a c)) = 1 := by
    intro a b c
    rw [imp_left_comm, ← h a b c, imp_imp_self]
  have hAnti : ∀ ⦃a b : X⦄, a ≤ b → b ≤ a → a = b := by
    intro a b hab hba
    rw [le_iff_imp_eq_one] at hab hba
    have h1 : imp a (bCompl b) = bCompl a := by
      rw [bCompl_def, h a b 0, hab, one_imp, ← bCompl_def]
    have h2 : imp b (bCompl a) = bCompl b := by
      rw [bCompl_def, h b a 0, hba, one_imp, ← bCompl_def]
    exact bCompl_injective (h1.symm.trans ((imp_bCompl_comm a b).trans h2))
  let B : BCKAlgebra X := BEAlgebra.toBCKAlgebra hTrans hAnti
  have hclav : ∀ u : X, imp (bCompl u) u = u := by
    intro u
    have hu : imp (bCompl u) (bCompl (bCompl u)) = bCompl (bCompl u) := by
      rw [bCompl_def (bCompl u), h (bCompl u) (bCompl u) 0, BEAlgebra.imp_self, one_imp]
    simpa only [bCompl_bCompl] using hu
  have hcup_eq : ∀ a b : X, cup a b = imp (bCompl a) b := by
    intro a b
    have hle1 : cup a b ≤ imp (bCompl a) b := by
      have h3 : imp (imp (imp a b) b) b = imp a b :=
        @BCKAlgebra.bckImp_bckImp_bckImp X B b a
      rw [le_iff_imp_eq_one, cup_def, imp_left_comm, h3, imp_left_comm, bCompl_imp_comm,
        imp_imp_self]
    have hle2 : imp (bCompl a) b ≤ cup a b := by
      have ha : bCompl (cup a b) ≤ bCompl a := by
        rw [le_iff_imp_eq_one, bCompl_imp_bCompl, ← le_iff_imp_eq_one]
        exact le_cup_left a b
      have hs1 : imp (bCompl a) b ≤ imp (bCompl (cup a b)) b :=
        @BCKAlgebra.bckImp_anti_left X B _ _ ha b
      have hs2 : imp (bCompl (cup a b)) b ≤ imp (bCompl (cup a b)) (cup a b) :=
        @BCKAlgebra.bckImp_mono_right X B _ _ (le_cup_right a b) (bCompl (cup a b))
      rw [hclav (cup a b)] at hs2
      exact @BCKAlgebra.le_trans X B _ _ _ hs1 hs2
    exact hAnti hle1 hle2
  rw [hcup_eq x y, bCompl_imp_comm, ← hcup_eq y x]

/-- Every self-distributive involutive BE algebra is join-commutative (`BEAlgebra.IsSupComm`). -/
theorem isSupComm_of_isSelfDistributive {X : Type*} [InvolutiveBEAlgebra X]
    (h : BEAlgebra.IsSelfDistributive X) : BEAlgebra.IsSupComm X :=
  cup_comm_of_isSelfDistributive h

/-- In a self-distributive involutive BE algebra, the derived meet $\sqcap_{\mathrm{BE}}$ is
commutative. -/
theorem cap_comm_of_isSelfDistributive {X : Type*} [InvolutiveBEAlgebra X]
    (h : BEAlgebra.IsSelfDistributive X) (x y : X) : cap x y = cap y x := by
  rw [cap_eq_bCompl_cup_bCompl, cup_comm_of_isSelfDistributive h, ← cap_eq_bCompl_cup_bCompl]

end InvolutiveBEAlgebra

end SupCommAndSelfDistributive

section QuantumBAlgebras

/-- A *quantum B-algebra* (in the sense of Rump and Yang) is a partially ordered set $(X, \le)$
equipped with two binary implication operations $\to$ (`qbImp`) and $\leadsto$ (`qbRImp`)
satisfying prefixing inequalities for both implications, right monotonicity of $\to$, and the
residuation-like Galois correspondence $x \le y \to z \iff y \le x \leadsto z$. -/
class QuantumBAlgebra (X : Type*) extends PartialOrder X where
  /-- Left implication operation $\to$ of the quantum B-algebra. -/
  qbImp : X → X → X
  /-- Right implication operation $\leadsto$ of the quantum B-algebra. -/
  qbRImp : X → X → X
  /-- Prefixing inequality for $\to$: $y \to z \le (x \to y) \to (x \to z)$. -/
  qbImp_le_qbImp (x y z : X) : qbImp y z ≤ qbImp (qbImp x y) (qbImp x z)
  /-- Prefixing inequality for $\leadsto$:
  $y \leadsto z \le (x \leadsto y) \leadsto (x \leadsto z)$. -/
  qbRImp_le_qbRImp (x y z : X) : qbRImp y z ≤ qbRImp (qbRImp x y) (qbRImp x z)
  /-- Right monotonicity of $\to$: if $y \le z$, then $x \to y \le x \to z$. -/
  qbImp_mono_right {y z : X} : y ≤ z → ∀ x : X, qbImp x y ≤ qbImp x z
  /-- Galois correspondence between $\to$ and $\leadsto$:
  $x \le y \to z \iff y \le x \leadsto z$. -/
  le_qbImp_iff (x y z : X) : x ≤ qbImp y z ↔ y ≤ qbRImp x z

namespace QuantumBAlgebra

/-- Extensionality for `QuantumBAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : QuantumBAlgebra X}
    (hle : ∀ x y : X, @LE.le X A.toLE x y ↔ @LE.le X B.toLE x y)
    (hImp : ∀ x y : X, @qbImp X A x y = @qbImp X B x y)
    (hRImp : ∀ x y : X, @qbRImp X A x y = @qbRImp X B x y) : A = B := by
  cases A
  cases B
  rename_i poA impA rimpA _ _ _ _ poB impB rimpB _ _ _ _
  have hpo : poA = poB := PartialOrder.ext hle
  subst hpo
  have himpf : impA = impB := funext₂ hImp
  subst himpf
  have hrimpf : rimpA = rimpB := funext₂ hRImp
  subst hrimpf
  rfl

section ElementProperties

variable {X : Type*} [QuantumBAlgebra X]

/-- Right monotonicity of $\leadsto$: if $y \le z$, then $x \leadsto y \le x \leadsto z$. -/
theorem qbRImp_mono_right {y z : X} (h : y ≤ z) (x : X) : qbRImp x y ≤ qbRImp x z :=
  (le_qbImp_iff x (qbRImp x y) z).1 <|
    ((le_qbImp_iff x (qbRImp x y) y).2 le_rfl).trans (qbImp_mono_right h (qbRImp x y))

/-- Antitonicity of $\to$ in its first argument: if $x \le y$, then $y \to z \le x \to z$. -/
theorem qbImp_anti_left {x y : X} (h : x ≤ y) (z : X) : qbImp y z ≤ qbImp x z :=
  (le_qbImp_iff (qbImp y z) x z).2 (h.trans ((le_qbImp_iff (qbImp y z) y z).1 le_rfl))

/-- Antitonicity of $\leadsto$ in its first argument: if $x \le y$, then
$y \leadsto z \le x \leadsto z$. -/
theorem qbRImp_anti_left {x y : X} (h : x ≤ y) (z : X) : qbRImp y z ≤ qbRImp x z :=
  (le_qbImp_iff x (qbRImp y z) z).1 (h.trans ((le_qbImp_iff y (qbRImp y z) z).2 le_rfl))

/-- An element $u \in X$ is a *unit element* of a quantum B-algebra if it acts as a left unit for
both implications: $u \to x = x$ and $u \leadsto x = x$ for all $x \in X$. -/
def IsUnitElem (u : X) : Prop :=
  ∀ x : X, qbImp u x = x ∧ qbRImp u x = x

/-- Definitional unfolding of `IsUnitElem`. -/
theorem isUnitElem_def (u : X) : IsUnitElem u = ∀ x : X, qbImp u x = x ∧ qbRImp u x = x := rfl

@[simp, grind =]
theorem isUnitElem_iff {u : X} : IsUnitElem u ↔ ∀ x : X, qbImp u x = x ∧ qbRImp u x = x :=
  Iff.rfl

/-- Uniqueness of the unit element in any quantum B-algebra. -/
theorem unit_unique {u₁ u₂ : X} (h₁ : IsUnitElem u₁) (h₂ : IsUnitElem u₂) : u₁ = u₂ := by
  have hle : ∀ {a b : X}, IsUnitElem a → IsUnitElem b → b ≤ a := by
    intro a b ha hb
    have hba : a ≤ qbImp b a := by rw [(hb a).1]
    have hab : b ≤ qbRImp a a := (le_qbImp_iff a b a).1 hba
    rwa [(ha a).2] at hab
  exact le_antisymm (hle h₂ h₁) (hle h₁ h₂)

end ElementProperties

/-- A quantum B-algebra is *unital* if it admits a unit element. -/
def IsUnital (X : Type*) [QuantumBAlgebra X] : Prop := ∃ u : X, IsUnitElem u

/-- Definitional unfolding of `IsUnital`. -/
theorem isUnital_def (X : Type*) [QuantumBAlgebra X] : IsUnital X = ∃ u : X, IsUnitElem u := rfl

@[simp, grind =]
theorem isUnital_iff {X : Type*} [QuantumBAlgebra X] : IsUnital X ↔ ∃ u : X, IsUnitElem u :=
  Iff.rfl

/-- A quantum B-algebra is *commutative* (or *abelian*) if its two implications coincide:
$x \to y = x \leadsto y$ for all $x, y \in X$. -/
def IsCommutative (X : Type*) [QuantumBAlgebra X] : Prop := ∀ x y : X, qbImp x y = qbRImp x y

/-- Definitional unfolding of `IsCommutative`. -/
theorem isCommutative_def (X : Type*) [QuantumBAlgebra X] :
    IsCommutative X = ∀ x y : X, qbImp x y = qbRImp x y := rfl

@[simp, grind =]
theorem isCommutative_iff {X : Type*} [QuantumBAlgebra X] :
    IsCommutative X ↔ ∀ x y : X, qbImp x y = qbRImp x y := Iff.rfl

end QuantumBAlgebra

/-- An *integral quantum B-algebra* is a quantum B-algebra equipped with a top element $1$ that is
simultaneously a left unit for both implications $\to$ and $\leadsto$. -/
class IntegralQuantumBAlgebra (X : Type*) extends QuantumBAlgebra X, One X where
  /-- Left unit law for $\to$: $1 \to x = x$. -/
  one_qbImp (x : X) : qbImp 1 x = x
  /-- Left unit law for $\leadsto$: $1 \leadsto x = x$. -/
  one_qbRImp (x : X) : qbRImp 1 x = x
  /-- Top element axiom: $x \le 1$ for all $x \in X$. -/
  le_one (x : X) : x ≤ 1

attribute [simp, grind =]
  IntegralQuantumBAlgebra.one_qbImp
  IntegralQuantumBAlgebra.one_qbRImp

namespace IntegralQuantumBAlgebra

open QuantumBAlgebra

section BasicProperties

variable {X : Type*} [IntegralQuantumBAlgebra X]

/-- The top element $1$ of an integral quantum B-algebra is a unit element. -/
theorem isUnitElem_one : IsUnitElem (1 : X) :=
  fun x ↦ ⟨one_qbImp x, one_qbRImp x⟩

/-- Every integral quantum B-algebra is unital. -/
theorem isUnital : IsUnital X :=
  ⟨1, isUnitElem_one⟩

/-- Order characterization via $\to$ in an integral quantum B-algebra:
$x \le y \iff x \to y = 1$. -/
theorem le_iff_qbImp_eq_one (x y : X) : x ≤ y ↔ qbImp x y = 1 := by
  constructor
  · intro hxy
    refine le_antisymm (le_one _) ?_
    rw [le_qbImp_iff, one_qbRImp]
    exact hxy
  · intro h
    have h1 : (1 : X) ≤ qbImp x y := by rw [h]
    rw [le_qbImp_iff, one_qbRImp] at h1
    exact h1

/-- Order characterization via $\leadsto$ in an integral quantum B-algebra:
$x \le y \iff x \leadsto y = 1$. -/
theorem le_iff_qbRImp_eq_one (x y : X) : x ≤ y ↔ qbRImp x y = 1 := by
  constructor
  · intro hxy
    refine le_antisymm (le_one _) ?_
    rw [← le_qbImp_iff, one_qbImp]
    exact hxy
  · intro h
    have h1 : (1 : X) ≤ qbRImp x y := by rw [h]
    rw [← le_qbImp_iff, one_qbImp] at h1
    exact h1

/-- Right top absorption $x \to 1 = 1$ in an integral quantum B-algebra. -/
@[simp, grind =]
theorem qbImp_one (x : X) : qbImp x 1 = 1 :=
  (le_iff_qbImp_eq_one x 1).1 (le_one x)

/-- Right top absorption $x \leadsto 1 = 1$ in an integral quantum B-algebra. -/
@[simp, grind =]
theorem qbRImp_one (x : X) : qbRImp x 1 = 1 :=
  (le_iff_qbRImp_eq_one x 1).1 (le_one x)

/-- Reflexivity $x \to x = 1$ in an integral quantum B-algebra. -/
@[simp, grind =]
theorem qbImp_self (x : X) : qbImp x x = 1 :=
  (le_iff_qbImp_eq_one x x).1 le_rfl

/-- Reflexivity $x \leadsto x = 1$ in an integral quantum B-algebra. -/
@[simp, grind =]
theorem qbRImp_self (x : X) : qbRImp x x = 1 :=
  (le_iff_qbRImp_eq_one x x).1 le_rfl

end BasicProperties

/-- Extensionality for `IntegralQuantumBAlgebra` instances on the same carrier `X`: two structures
with the same implications $\to$ and $\leadsto$ necessarily share the same unit $1$ and order
$\le$, and hence are equal. -/
@[ext]
theorem ext {X : Type*} {A B : IntegralQuantumBAlgebra X}
    (hImp : ∀ x y : X, @qbImp X A.toQuantumBAlgebra x y = @qbImp X B.toQuantumBAlgebra x y)
    (hRImp : ∀ x y : X, @qbRImp X A.toQuantumBAlgebra x y = @qbRImp X B.toQuantumBAlgebra x y) :
    A = B := by
  have h1 : @One.one X A.toOne = @One.one X B.toOne := by
    refine @QuantumBAlgebra.unit_unique X B.toQuantumBAlgebra _ _ (fun x ↦ ?_)
      (@isUnitElem_one X B)
    rw [← hImp, ← hRImp]
    exact @isUnitElem_one X A x
  cases A
  cases B
  rename_i qbA oA u1A u2A le1A qbB oB u1B u2B le1B
  have ho : oA = oB := by cases oA; cases oB; exact congrArg One.mk h1
  subst ho
  have hle : ∀ x y : X, @LE.le X qbA.toLE x y ↔ @LE.le X qbB.toLE x y := by
    intro x y
    rw [@le_iff_qbImp_eq_one X (@IntegralQuantumBAlgebra.mk X qbA oA u1A u2A le1A),
      @le_iff_qbImp_eq_one X (@IntegralQuantumBAlgebra.mk X qbB oA u1B u2B le1B), hImp]
  have hqb : qbA = qbB := QuantumBAlgebra.ext hle hImp hRImp
  subst hqb
  rfl

/-- Every commutative integral quantum B-algebra is a BCK algebra with implication `qbImp`. -/
@[instance_reducible]
def toBCKAlgebraOfIsCommutative {X : Type*} [A : IntegralQuantumBAlgebra X]
    (h : QuantumBAlgebra.IsCommutative X) : BCKAlgebra X where
  toOne := A.toOne
  toLE := A.toLE
  bckImp := qbImp
  bckImp_trans x y z := by
    rw [← le_iff_qbImp_eq_one, le_qbImp_iff, ← h]
    exact qbImp_le_qbImp x y z
  one_bckImp := one_qbImp
  bckImp_one := qbImp_one
  bckImp_antisymm {x y} hxy hyx :=
    le_antisymm ((le_iff_qbImp_eq_one x y).2 hxy) ((le_iff_qbImp_eq_one y x).2 hyx)
  le_iff_bckImp_eq_one := le_iff_qbImp_eq_one

/-- The top element of `IntegralQuantumBAlgebra.toBCKAlgebraOfIsCommutative h` is definitionally
`1`. -/
theorem toBCKAlgebraOfIsCommutative_one {X : Type*} [IntegralQuantumBAlgebra X]
    (h : QuantumBAlgebra.IsCommutative X) :
    @One.one X (toBCKAlgebraOfIsCommutative h).toOne = 1 :=
  rfl

/-- Implication in `IntegralQuantumBAlgebra.toBCKAlgebraOfIsCommutative h` is definitionally
`QuantumBAlgebra.qbImp`. -/
theorem toBCKAlgebraOfIsCommutative_bckImp {X : Type*} [IntegralQuantumBAlgebra X]
    (h : QuantumBAlgebra.IsCommutative X) (x y : X) :
    @BCKAlgebra.bckImp X (toBCKAlgebraOfIsCommutative h) x y = qbImp x y :=
  rfl

end IntegralQuantumBAlgebra

namespace BCKAlgebra

/-- Every BCK algebra induces a commutative integral quantum B-algebra with both implications
equal to `bckImp` and partial order `BCKAlgebra.toPartialOrder X`. -/
@[instance_reducible]
def toIntegralQuantumBAlgebra (X : Type*) [A : BCKAlgebra X] : IntegralQuantumBAlgebra X where
  toPartialOrder := BCKAlgebra.toPartialOrder X
  toOne := A.toOne
  qbImp := bckImp
  qbRImp := bckImp
  qbImp_le_qbImp x y z := by
    rw [le_iff_bckImp_eq_one, bckImp_left_comm, bckImp_trans]
  qbRImp_le_qbRImp x y z := by
    rw [le_iff_bckImp_eq_one, bckImp_left_comm, bckImp_trans]
  qbImp_mono_right h x := bckImp_mono_right h x
  le_qbImp_iff x y z := le_bckImp_comm z y x
  one_qbImp := one_bckImp
  one_qbRImp := one_bckImp
  le_one := BCKAlgebra.le_one

/-- The unit of `BCKAlgebra.toIntegralQuantumBAlgebra X` is definitionally `1`. -/
theorem toIntegralQuantumBAlgebra_one (X : Type*) [BCKAlgebra X] :
    @One.one X (toIntegralQuantumBAlgebra X).toOne = 1 :=
  rfl

/-- Left implication in `BCKAlgebra.toIntegralQuantumBAlgebra X` is definitionally `bckImp`. -/
theorem toIntegralQuantumBAlgebra_qbImp (X : Type*) [BCKAlgebra X] (x y : X) :
    @QuantumBAlgebra.qbImp X (toIntegralQuantumBAlgebra X).toQuantumBAlgebra x y = bckImp x y :=
  rfl

/-- Right implication in `BCKAlgebra.toIntegralQuantumBAlgebra X` is definitionally `bckImp`. -/
theorem toIntegralQuantumBAlgebra_qbRImp (X : Type*) [BCKAlgebra X] (x y : X) :
    @QuantumBAlgebra.qbRImp X (toIntegralQuantumBAlgebra X).toQuantumBAlgebra x y = bckImp x y :=
  rfl

/-- The integral quantum B-algebra induced by a BCK algebra is commutative. -/
theorem isCommutative_toIntegralQuantumBAlgebra (X : Type*) [BCKAlgebra X] :
    @QuantumBAlgebra.IsCommutative X (toIntegralQuantumBAlgebra X).toQuantumBAlgebra :=
  fun _ _ ↦ rfl

/-- Round-trip identity: converting `BCKAlgebra.toIntegralQuantumBAlgebra` back to `BCKAlgebra`
recovers the original BCK algebra structure. -/
@[simp]
theorem toIntegralQuantumBAlgebra_toBCKAlgebraOfIsCommutative {X : Type*} (A : BCKAlgebra X)
    (h : @QuantumBAlgebra.IsCommutative X (@toIntegralQuantumBAlgebra X A).toQuantumBAlgebra) :
    @IntegralQuantumBAlgebra.toBCKAlgebraOfIsCommutative X (@toIntegralQuantumBAlgebra X A) h = A :=
  BCKAlgebra.ext rfl (fun _ _ ↦ rfl)

end BCKAlgebra

namespace IntegralQuantumBAlgebra

/-- Round-trip identity: converting a commutative `IntegralQuantumBAlgebra` to `BCKAlgebra` and
back recovers the original integral quantum B-algebra structure. -/
@[simp]
theorem toBCKAlgebraOfIsCommutative_toIntegralQuantumBAlgebra {X : Type*}
    [A : IntegralQuantumBAlgebra X] (h : QuantumBAlgebra.IsCommutative X) :
    @BCKAlgebra.toIntegralQuantumBAlgebra X (toBCKAlgebraOfIsCommutative h) = A :=
  IntegralQuantumBAlgebra.ext (fun _ _ ↦ rfl) (fun x y ↦ h x y)

end IntegralQuantumBAlgebra

namespace BCKAlgebra

/-- Bundled equivalence between BCK algebra structures and commutative integral quantum B-algebra
structures on a carrier `X`. -/
def equivCommIntegralQuantumBAlgebra (X : Type*) :
    BCKAlgebra X ≃
      { A : IntegralQuantumBAlgebra X //
        @QuantumBAlgebra.IsCommutative X A.toQuantumBAlgebra } where
  toFun A :=
    ⟨@toIntegralQuantumBAlgebra X A, @isCommutative_toIntegralQuantumBAlgebra X A⟩
  invFun A := @IntegralQuantumBAlgebra.toBCKAlgebraOfIsCommutative X A.val A.property
  left_inv A := toIntegralQuantumBAlgebra_toBCKAlgebraOfIsCommutative A
    (@isCommutative_toIntegralQuantumBAlgebra X A)
  right_inv A := Subtype.ext
    (@IntegralQuantumBAlgebra.toBCKAlgebraOfIsCommutative_toIntegralQuantumBAlgebra X A.val
      A.property)

@[simp]
theorem equivCommIntegralQuantumBAlgebra_apply {X : Type*} (A : BCKAlgebra X) :
    equivCommIntegralQuantumBAlgebra X A =
      ⟨@toIntegralQuantumBAlgebra X A, @isCommutative_toIntegralQuantumBAlgebra X A⟩ :=
  rfl

@[simp]
theorem equivCommIntegralQuantumBAlgebra_symm_apply {X : Type*}
    (A : { A : IntegralQuantumBAlgebra X //
      @QuantumBAlgebra.IsCommutative X A.toQuantumBAlgebra }) :
    (equivCommIntegralQuantumBAlgebra X).symm A =
      @IntegralQuantumBAlgebra.toBCKAlgebraOfIsCommutative X A.val A.property :=
  rfl

end BCKAlgebra

end QuantumBAlgebras

section ConcreteBenchmarks

namespace Bool

/-- Canonical BCK algebra structure on `Bool` with Boolean implication $a \to b = \neg a \lor b$. -/
instance instBCKAlgebra : BCKAlgebra Bool where
  bckImp a b := !a || b
  bckImp_trans a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_bckImp a := by cases a <;> rfl
  bckImp_one a := by cases a <;> rfl
  bckImp_antisymm {a b} := by cases a <;> cases b <;> decide
  le_iff_bckImp_eq_one a b := by cases a <;> cases b <;> decide

/-- Canonical bounded BCK algebra structure on `Bool`. -/
instance instBoundedBCKAlgebra : BoundedBCKAlgebra Bool where
  zero_le a := by cases a <;> decide

/-- Canonical integral quantum B-algebra structure on `Bool`, sharing Mathlib's `PartialOrder Bool`
and `One Bool`. -/
instance instIntegralQuantumBAlgebra : IntegralQuantumBAlgebra Bool where
  qbImp a b := !a || b
  qbRImp a b := !a || b
  qbImp_le_qbImp a b c := by cases a <;> cases b <;> cases c <;> decide
  qbRImp_le_qbRImp a b c := by cases a <;> cases b <;> cases c <;> decide
  qbImp_mono_right {b c} h a := by cases b <;> cases c <;> cases a <;> simp_all
  le_qbImp_iff a b c := by cases a <;> cases b <;> cases c <;> decide
  one_qbImp a := by cases a <;> rfl
  one_qbRImp a := by cases a <;> rfl
  le_one a := by cases a <;> decide

@[simp]
theorem bckImp_eq (a b : Bool) : BCKAlgebra.bckImp a b = (!a || b) := rfl

@[simp]
theorem qbImp_eq (a b : Bool) : QuantumBAlgebra.qbImp a b = (!a || b) := rfl

@[simp]
theorem qbRImp_eq (a b : Bool) : QuantumBAlgebra.qbRImp a b = (!a || b) := rfl

/-- `Bool` is join-commutative as a BE algebra. -/
theorem isSupComm : BEAlgebra.IsSupComm Bool := by
  intro a b
  simp only [Bool.cup_eq]
  cases a <;> cases b <;> rfl

/-- `Bool` is self-distributive as a BE algebra. -/
theorem isSelfDistributive : BEAlgebra.IsSelfDistributive Bool := by
  intro a b c
  cases a <;> cases b <;> cases c <;> rfl

/-- `Bool` is commutative as a quantum B-algebra. -/
theorem isCommutative_quantumBAlgebra : QuantumBAlgebra.IsCommutative Bool := fun _ _ ↦ rfl

end Bool

/-- The three-element Gödel chain $0 < \mathrm{mid} < 1$ equipped with Gödel (Heyting) implication:
a self-distributive bounded BCK algebra that fails both join-commutativity (`BEAlgebra.IsSupComm`)
and involutivity ($x^{**} = x$). -/
inductive ThreeElemGodelBCK : Type
  | zero : ThreeElemGodelBCK
  | mid : ThreeElemGodelBCK
  | one : ThreeElemGodelBCK
  deriving DecidableEq, Repr

namespace ThreeElemGodelBCK

/-- Finite enumeration of the three elements of `ThreeElemGodelBCK`. -/
instance instFintype : Fintype ThreeElemGodelBCK where
  elems := {.zero, .mid, .one}
  complete x := by cases x <;> simp

/-- `ThreeElemGodelBCK` is nontrivial ($0 \neq 1$). -/
instance instNontrivial : Nontrivial ThreeElemGodelBCK := ⟨⟨.zero, .one, by decide⟩⟩

/-- Top element `1` of `ThreeElemGodelBCK`. -/
instance instOne : One ThreeElemGodelBCK := ⟨.one⟩

/-- Bottom element `0` of `ThreeElemGodelBCK`. -/
instance instZero : Zero ThreeElemGodelBCK := ⟨.zero⟩

/-- Gödel implication table on the chain `zero < mid < one`. -/
def impTable : ThreeElemGodelBCK → ThreeElemGodelBCK → ThreeElemGodelBCK
  | .zero, _ => .one
  | .mid, .zero => .zero
  | .mid, .mid => .one
  | .mid, .one => .one
  | .one, y => y

/-- Order relation $x \le y \iff x \to y = 1$ on `ThreeElemGodelBCK`. -/
instance instLE : LE ThreeElemGodelBCK :=
  ⟨fun x y ↦ impTable x y = .one⟩

/-- Decidability of `≤` on `ThreeElemGodelBCK`. -/
instance instDecidableLE (x y : ThreeElemGodelBCK) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

/-- `ThreeElemGodelBCK` is a BCK algebra. -/
instance instBCKAlgebra : BCKAlgebra ThreeElemGodelBCK where
  bckImp := impTable
  bckImp_trans x y z := by cases x <;> cases y <;> cases z <;> rfl
  one_bckImp x := by cases x <;> rfl
  bckImp_one x := by cases x <;> rfl
  bckImp_antisymm {x y} := by cases x <;> cases y <;> decide
  le_iff_bckImp_eq_one _ _ := Iff.rfl

/-- `ThreeElemGodelBCK` is a bounded BCK algebra. -/
instance instBoundedBCKAlgebra : BoundedBCKAlgebra ThreeElemGodelBCK where
  zero_le x := by cases x <;> rfl

/-- `ThreeElemGodelBCK` is an integral quantum B-algebra via its BCK structure. -/
instance instIntegralQuantumBAlgebra : IntegralQuantumBAlgebra ThreeElemGodelBCK :=
  BCKAlgebra.toIntegralQuantumBAlgebra ThreeElemGodelBCK

@[simp]
theorem bckImp_eq (x y : ThreeElemGodelBCK) : BCKAlgebra.bckImp x y = impTable x y :=
  rfl

/-- `ThreeElemGodelBCK` satisfies self-distributivity (`BEAlgebra.IsSelfDistributive`). -/
theorem isSelfDistributive : BEAlgebra.IsSelfDistributive ThreeElemGodelBCK := by
  intro x y z
  cases x <;> cases y <;> cases z <;> rfl

/-- Explicit failure of join-commutativity on `ThreeElemGodelBCK`:
$\mathrm{mid} \sqcup_{\mathrm{BE}} 0 = 1 \neq \mathrm{mid} =
0 \sqcup_{\mathrm{BE}} \mathrm{mid}$. -/
theorem cup_mid_zero_ne_cup_zero_mid :
    BEAlgebra.cup ThreeElemGodelBCK.mid .zero ≠ BEAlgebra.cup .zero .mid := by
  simp only [BEAlgebra.cup_def, BCKAlgebra.imp_eq_bckImp, bckImp_eq]
  decide

/-- Failure of involutivity on `ThreeElemGodelBCK`: $\mathrm{mid}^{**} = 1 \neq \mathrm{mid}$,
showing that the involutivity hypothesis in
`InvolutiveBEAlgebra.isSupComm_of_isSelfDistributive` cannot be dropped. -/
theorem bCompl_bCompl_mid_ne_mid :
    BoundedBEAlgebra.bCompl (BoundedBEAlgebra.bCompl ThreeElemGodelBCK.mid) ≠ .mid := by
  simp only [BoundedBEAlgebra.bCompl_def, BCKAlgebra.imp_eq_bckImp, bckImp_eq]
  decide

end ThreeElemGodelBCK

/-- Sharpness witness: the three-element Gödel chain `ThreeElemGodelBCK` is a self-distributive
bounded BCK algebra that fails `BEAlgebra.IsSupComm`. -/
theorem not_isSupComm_threeElemGodelBCK : ¬ BEAlgebra.IsSupComm ThreeElemGodelBCK :=
  fun h ↦ ThreeElemGodelBCK.cup_mid_zero_ne_cup_zero_mid (h .mid .zero)

end ConcreteBenchmarks

end

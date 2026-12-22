module

public import PaperLib.Algebra.MVAlgebra.Defs.Basic
public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Logic.QuantumAlgebra.BCKAlgebra
public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg

/-!
# Supplement Algebras, Left/Right MV-Algebras, and Quantum-MV Algebras

This module formalizes Gudder's supplement algebras (`SupplementAlgebra`), right- and left-MV
algebras (`RightMVAlgebra`, `LeftMVAlgebra`), and Giuntini's right- and left-quantum-MV algebras
(`RightQuantumMVAlgebra`, `LeftQuantumMVAlgebra`), establishing their definitional equivalences
with involutive m-BE algebras, Chang's MV-algebras, and quantum-Wajsberg algebras, together with
the canonical quantum-MV and quantum-Wajsberg algebras induced by any orthomodular lattice and an
infinite Hilbert-space separation witness on `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`
failing both MV-commutativity and BE join-commutativity.

## Main declarations

- `SupplementAlgebra`, `SupplementAlgebra.sOdot`, `SupplementAlgebra.sCap`,
  `SupplementAlgebra.sCup`, `SupplementAlgebra.leS`,
  `SupplementAlgebra.equivInvolutiveRightMBEAlgebra`: Gudder's supplement algebras (S-algebras),
  their derived operations and De Morgan identities, and equivalence with involutive right-m-BE
  algebras.
- `InvolutiveLeftMBEAlgebra.mCap`, `InvolutiveLeftMBEAlgebra.mCup`,
  `InvolutiveLeftMBEAlgebra.leMM`, `InvolutiveLeftMBEAlgebra.leM`: derived lattice-like operations
  and relations on involutive left-m-BE algebras, with `@[simp]` bridges across
  `InvolutiveBEAlgebra` and `SupplementAlgebra`.
- `RightMVAlgebra`, `RightMVAlgebra.toMVAlgebra`, `MVAlgebra.toRightMVAlgebra`,
  `RightMVAlgebra.equivMVAlgebra`, `LeftMVAlgebra`, `LeftMVAlgebra.toRightMVAlgebra`,
  `RightMVAlgebra.toLeftMVAlgebra`, `LeftMVAlgebra.equivRightMVAlgebra`,
  `LeftMVAlgebra.equivMVAlgebra`: right- and left-MV algebras and their equivalences and `@[simp]`
  operation bridges with Chang's `MVAlgebra`.
- `RightQuantumMVAlgebra`, `LeftQuantumMVAlgebra`,
  `LeftQuantumMVAlgebra.equivRightQuantumMVAlgebra`,
  `QuantumWajsbergAlgebra.equivLeftQuantumMVAlgebra`,
  `LeftMVAlgebra.toLeftQuantumMVAlgebra`, `RightMVAlgebra.toRightQuantumMVAlgebra`: right- and
  left-quantum-MV algebras, their De Morgan and implicative equivalences, and embeddings of MV
  algebras into quantum-MV algebras.
- `ComplOrthomodularLattice.toLeftQuantumMVAlgebra`,
  `ComplOrthomodularLattice.toRightQuantumMVAlgebra`,
  `ComplOrthomodularLattice.toQuantumWajsbergAlgebra`,
  `ComplOrthomodularLattice.mCap_comm_iff_inf_sup_eq`,
  `ClosedSubmodule.instInfiniteEuclideanFin2`,
  `ClosedSubmodule.not_mCap_comm_closedSubmodule_euclideanFin2`,
  `ClosedSubmodule.exists_non_leftMVAlgebra_euclideanFin2`,
  `ClosedSubmodule.not_isSupComm_closedSubmodule_euclideanFin2`,
  `ClosedSubmodule.exists_infinite_quantumMV_and_quantumWajsberg_not_mv`: canonical quantum-MV and
  quantum-Wajsberg structures on orthomodular lattices (with `@[simp]` operation formulas) and an
  infinite Hilbert-space witness on closed subspaces of $\mathbb{R}^2$.
- `Bool.instSupplementAlgebra`, `Bool.instRightMVAlgebra`, `Bool.instLeftMVAlgebra`,
  `Bool.instRightQuantumMVAlgebra`, `Bool.instLeftQuantumMVAlgebra`: canonical two-element Boolean
  instances.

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

/-! ### Gudder's Supplement Algebras (S-Algebras) -/

section SupplementAlgebras

/-- A *supplement algebra* (S-algebra) $(X, \oplus, ^*, 0, 1)$ in the sense of Gudder, consisting of
a commutative associative binary addition $\oplus$ with neutral element $0$, absorbing element $1$,
and involutive complementation $^*$ satisfying $0^* = 1$ and $x \oplus x^* = 1$. -/
class SupplementAlgebra (X : Type*) extends Zero X, One X where
  /-- Truncated orthosum $x \oplus y$ of the supplement algebra. -/
  sOplus : X → X → X
  /-- Involutive supplement (complementation) $x^*$ of the supplement algebra. -/
  sCompl : X → X
  /-- Commutativity of $\oplus$: $x \oplus y = y \oplus x$. -/
  sOplus_comm (x y : X) : sOplus x y = sOplus y x
  /-- Associativity of $\oplus$: $(x \oplus y) \oplus z = x \oplus (y \oplus z)$. -/
  sOplus_assoc (x y z : X) : sOplus (sOplus x y) z = sOplus x (sOplus y z)
  /-- Supplement law: $x \oplus x^* = 1$. -/
  sOplus_sCompl_self (x : X) : sOplus x (sCompl x) = 1
  /-- Right neutral element law: $x \oplus 0 = x$. -/
  sOplus_zero (x : X) : sOplus x 0 = x
  /-- Double complementation involution: $x^{**} = x$. -/
  sCompl_sCompl (x : X) : sCompl (sCompl x) = x
  /-- Supplement of zero: $0^* = 1$. -/
  sCompl_zero : sCompl (0 : X) = 1
  /-- Right absorption of one: $x \oplus 1 = 1$. -/
  sOplus_one (x : X) : sOplus x 1 = 1

attribute [simp, grind =]
  SupplementAlgebra.sOplus_sCompl_self SupplementAlgebra.sOplus_zero
  SupplementAlgebra.sCompl_sCompl SupplementAlgebra.sCompl_zero SupplementAlgebra.sOplus_one

namespace SupplementAlgebra

/-- Extensionality for `SupplementAlgebra` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : SupplementAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hp : ∀ x y : X, @sOplus X A x y = @sOplus X B x y)
    (hc : ∀ x : X, @sCompl X A x = @sCompl X B x) : A = B := by
  cases A with | @mk zA oA pA cA _ _ _ _ _ _ _ =>
  cases B with | @mk zB oB pB cB _ _ _ _ _ _ _ =>
  dsimp only at h0 h1 hp hc
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  have ho : oA = oB := by cases oA; cases oB; exact congrArg One.mk h1
  have hp' : pA = pB := funext₂ hp
  have hc' : cA = cB := funext hc
  subst hz ho hp' hc'; rfl

variable {X : Type*} [SupplementAlgebra X]

/-- Left neutral element law $0 \oplus x = x$ in a supplement algebra. -/
@[simp, grind =] lemma zero_sOplus (x : X) : sOplus 0 x = x := by rw [sOplus_comm, sOplus_zero]

/-- Left absorption law $1 \oplus x = 1$ in a supplement algebra. -/
@[simp, grind =] lemma one_sOplus (x : X) : sOplus 1 x = 1 := by rw [sOplus_comm, sOplus_one]

/-- The supplement of $1$ equals $0$ in a supplement algebra. -/
@[simp, grind =] lemma sCompl_one : sCompl (1 : X) = 0 := by rw [← sCompl_zero, sCompl_sCompl]

/-- Symmetric supplement law $x^* \oplus x = 1$ in a supplement algebra. -/
@[simp, grind =] lemma sCompl_sOplus_self (x : X) : sOplus (sCompl x) x = 1 := by
  rw [sOplus_comm, sOplus_sCompl_self]

/-- Complementation $^*$ is injective in a supplement algebra. -/
lemma sCompl_injective : Function.Injective (sCompl (X := X)) :=
  Function.LeftInverse.injective sCompl_sCompl

/-- Injectivity equivalence $x^* = y^* \iff x = y$ in a supplement algebra. -/
@[simp, grind =] lemma sCompl_inj {x y : X} : sCompl x = sCompl y ↔ x = y :=
  sCompl_injective.eq_iff

/-- Derived De Morgan conjunction $x \odot y := (x^* \oplus y^*)^*$ in a supplement algebra. -/
def sOdot (x y : X) : X := sCompl (sOplus (sCompl x) (sCompl y))

lemma sOdot_def (x y : X) : sOdot x y = sCompl (sOplus (sCompl x) (sCompl y)) := rfl

/-- Commutativity of the derived conjunction $\odot$ in a supplement algebra. -/
lemma sOdot_comm (x y : X) : sOdot x y = sOdot y x := by rw [sOdot_def, sOplus_comm, ← sOdot_def]

/-- Associativity of the derived conjunction $\odot$ in a supplement algebra. -/
lemma sOdot_assoc (x y z : X) : sOdot (sOdot x y) z = sOdot x (sOdot y z) := by
  simp only [sOdot_def, sCompl_sCompl, sOplus_assoc]

/-- De Morgan law $(x \odot y)^* = x^* \oplus y^*$ in a supplement algebra. -/
lemma sCompl_sOdot (x y : X) : sCompl (sOdot x y) = sOplus (sCompl x) (sCompl y) := by
  rw [sOdot_def, sCompl_sCompl]

/-- De Morgan law $(x \oplus y)^* = x^* \odot y^*$ in a supplement algebra. -/
lemma sCompl_sOplus (x y : X) : sCompl (sOplus x y) = sOdot (sCompl x) (sCompl y) := by
  rw [sOdot_def, sCompl_sCompl, sCompl_sCompl]

@[simp, grind =] lemma one_sOdot (x : X) : sOdot 1 x = x := by
  simp only [sOdot_def, sCompl_one, zero_sOplus, sCompl_sCompl]

@[simp, grind =] lemma sOdot_one (x : X) : sOdot x 1 = x := by rw [sOdot_comm, one_sOdot]

@[simp, grind =] lemma sOdot_zero (x : X) : sOdot x 0 = 0 := by
  simp only [sOdot_def, sCompl_zero, sOplus_one, sCompl_one]

@[simp, grind =] lemma zero_sOdot (x : X) : sOdot 0 x = 0 := by rw [sOdot_comm, sOdot_zero]

@[simp, grind =] lemma sOdot_sCompl_self (x : X) : sOdot x (sCompl x) = 0 := by
  simp only [sOdot_def, sCompl_sCompl, sCompl_sOplus_self, sCompl_one]

@[simp, grind =] lemma sCompl_sOdot_self (x : X) : sOdot (sCompl x) x = 0 := by
  rw [sOdot_comm, sOdot_sCompl_self]

/-- Derived meet-like operation $x \sqcap_S y := (x \oplus y^*) \odot y$ in a supplement algebra. -/
def sCap (x y : X) : X := sOdot (sOplus x (sCompl y)) y

lemma sCap_def (x y : X) : sCap x y = sOdot (sOplus x (sCompl y)) y := rfl

/-- Derived join-like operation $x \sqcup_S y := (x \odot y^*) \oplus y$ in a supplement algebra. -/
def sCup (x y : X) : X := sOplus (sOdot x (sCompl y)) y

lemma sCup_def (x y : X) : sCup x y = sOplus (sOdot x (sCompl y)) y := rfl

/-- Natural supplement relation $x \le_S y \iff x = x \sqcap_S y$ in a supplement algebra. -/
def leS (x y : X) : Prop := x = sCap x y

lemma leS_def (x y : X) : leS x y = (x = sCap x y) := rfl

@[simp, grind =] lemma leS_iff {x y : X} : leS x y ↔ x = sCap x y := Iff.rfl

/-- De Morgan law $(x \sqcup_S y)^* = x^* \sqcap_S y^*$ in a supplement algebra. -/
lemma sCompl_sCup (x y : X) : sCompl (sCup x y) = sCap (sCompl x) (sCompl y) := by
  rw [sCup_def, sCompl_sOplus, sCompl_sOdot, sCompl_sCompl, sCap_def, sCompl_sCompl]

/-- De Morgan law $(x \sqcap_S y)^* = x^* \sqcup_S y^*$ in a supplement algebra. -/
lemma sCompl_sCap (x y : X) : sCompl (sCap x y) = sCup (sCompl x) (sCompl y) := by
  rw [sCap_def, sCompl_sOdot, sCompl_sOplus, sCompl_sCompl, sCup_def, sCompl_sCompl]

/-- Reinterpret a supplement algebra as an involutive right-m-BE algebra with the same operations
and bounds. -/
@[instance_reducible] def toInvolutiveRightMBEAlgebra {X : Type*} (A : SupplementAlgebra X) :
    InvolutiveRightMBEAlgebra X :=
  { toZero := A.toZero, toOne := A.toOne, rOplus := @sOplus X A, rCompl := @sCompl X A,
    zero_rOplus := @zero_sOplus X A, rOplus_comm := A.sOplus_comm, rOplus_assoc := A.sOplus_assoc,
    rOplus_one := A.sOplus_one, rOplus_rCompl_self := A.sOplus_sCompl_self,
    one_eq_rCompl_zero := A.sCompl_zero.symm, rCompl_rCompl := A.sCompl_sCompl }

end SupplementAlgebra

/-- Reinterpret an involutive right-m-BE algebra as a supplement algebra with the same operations
and bounds. -/
@[instance_reducible] def InvolutiveRightMBEAlgebra.toSupplementAlgebra {X : Type*}
    (A : InvolutiveRightMBEAlgebra X) : SupplementAlgebra X :=
  { toZero := A.toZero, toOne := A.toOne,
    sOplus := @RightMBEAlgebra.rOplus X A.toRightMBEAlgebra,
    sCompl := @RightMBEAlgebra.rCompl X A.toRightMBEAlgebra,
    sOplus_comm := A.rOplus_comm, sOplus_assoc := A.rOplus_assoc,
    sOplus_sCompl_self := A.rOplus_rCompl_self,
    sOplus_zero := @RightMBEAlgebra.rOplus_zero X A.toRightMBEAlgebra,
    sCompl_sCompl := A.rCompl_rCompl,
    sCompl_zero := @RightMBEAlgebra.rCompl_zero X A.toRightMBEAlgebra,
    sOplus_one := A.rOplus_one }

namespace SupplementAlgebra

/-- Canonical equivalence between supplement algebra structures and involutive right-m-BE algebra
structures on the same carrier `X`. -/
def equivInvolutiveRightMBEAlgebra (X : Type*) :
    SupplementAlgebra X ≃ InvolutiveRightMBEAlgebra X where
  toFun := toInvolutiveRightMBEAlgebra
  invFun := InvolutiveRightMBEAlgebra.toSupplementAlgebra
  left_inv _ := ext rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := InvolutiveRightMBEAlgebra.ext rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)

@[simp] lemma equivInvolutiveRightMBEAlgebra_apply {X : Type*} (A : SupplementAlgebra X) :
    equivInvolutiveRightMBEAlgebra X A = A.toInvolutiveRightMBEAlgebra := rfl

@[simp] lemma equivInvolutiveRightMBEAlgebra_symm_apply {X : Type*}
    (A : InvolutiveRightMBEAlgebra X) :
    (equivInvolutiveRightMBEAlgebra X).symm A = A.toSupplementAlgebra := rfl

end SupplementAlgebra
end SupplementAlgebras

/-! ### Derived Operations and Bridges on `InvolutiveLeftMBEAlgebra` -/

section InvolutiveLeftMBEBridges

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra RightMBEAlgebra InvolutiveRightMBEAlgebra
open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

namespace InvolutiveLeftMBEAlgebra

section DerivedOps

variable {X : Type*} [InvolutiveLeftMBEAlgebra X]

/-- Derived meet-like operation $x \sqcap_m y := (x^* \odot y)^* \odot y$ in an involutive
left-m-BE algebra. -/
def mCap (x y : X) : X := mOdot (mCompl (mOdot (mCompl x) y)) y

lemma mCap_def (x y : X) : mCap x y = mOdot (mCompl (mOdot (mCompl x) y)) y := rfl

/-- Symmetric factorization $x \sqcap_m y = y \odot (y \odot x^*)^*$ in an involutive left-m-BE
algebra. -/
lemma mCap_eq_mOdot_mCompl (x y : X) : mCap x y = mOdot y (mCompl (mOdot y (mCompl x))) := by
  rw [mCap_def, mOdot_comm _ y, mOdot_comm (mCompl x) y]

/-- Derived join-like operation $x \sqcup_m y := (x^* \sqcap_m y^*)^*$ in an involutive left-m-BE
algebra. -/
def mCup (x y : X) : X := mCompl (mCap (mCompl x) (mCompl y))

lemma mCup_def (x y : X) : mCup x y = mCompl (mCap (mCompl x) (mCompl y)) := rfl

/-- Explicit disjunction formula $x \sqcup_m y = (x \odot y^*) \oplus y$ in an involutive
left-m-BE algebra. -/
lemma mCup_eq_mOplus_mOdot (x y : X) : mCup x y = mOplus (mOdot x (mCompl y)) y := by
  rw [mCup_def, mCap_def, mCompl_mCompl, mOplus_def]

/-- De Morgan law $(x \sqcap_m y)^* = x^* \sqcup_m y^*$ in an involutive left-m-BE algebra. -/
lemma mCompl_mCap (x y : X) : mCompl (mCap x y) = mCup (mCompl x) (mCompl y) := by
  rw [mCup_def, mCompl_mCompl, mCompl_mCompl]

/-- De Morgan law $(x \sqcup_m y)^* = x^* \sqcap_m y^*$ in an involutive left-m-BE algebra. -/
lemma mCompl_mCup (x y : X) : mCompl (mCup x y) = mCap (mCompl x) (mCompl y) := by
  rw [mCup_def, mCompl_mCompl]

/-- The quantum relation $x \le_{mm} y \iff x = x \sqcap_m y$ in an involutive left-m-BE algebra. -/
def leMM (x y : X) : Prop := x = mCap x y

lemma leMM_def (x y : X) : leMM x y = (x = mCap x y) := rfl

@[simp, grind =] lemma leMM_iff {x y : X} : leMM x y ↔ x = mCap x y := Iff.rfl

/-- The multiplicative preorder relation $x \le_m y \iff x \odot y^* = 0$ in an involutive
left-m-BE algebra. -/
def leM (x y : X) : Prop := mOdot x (mCompl y) = 0

lemma leM_def (x y : X) : leM x y = (mOdot x (mCompl y) = 0) := rfl

@[simp, grind =] lemma leM_iff {x y : X} : leM x y ↔ mOdot x (mCompl y) = 0 := Iff.rfl

end DerivedOps

end InvolutiveLeftMBEAlgebra

namespace InvolutiveBEAlgebra

@[simp] lemma toInvolutiveLeftMBEAlgebra_mCap {X : Type*} (A : InvolutiveBEAlgebra X) (x y : X) :
    @mCap X A.toInvolutiveLeftMBEAlgebra x y = @cap X A x y := by
  rw [@mCap_def X A.toInvolutiveLeftMBEAlgebra]
  simp only [toInvolutiveLeftMBEAlgebra_mOdot, toInvolutiveLeftMBEAlgebra_mCompl]
  rw [@odot_def X A, @odot_def X A, @bCompl_bCompl X A, ← @cap_def X A]

@[simp] lemma toInvolutiveLeftMBEAlgebra_mCup {X : Type*} (A : InvolutiveBEAlgebra X) (x y : X) :
    @mCup X A.toInvolutiveLeftMBEAlgebra x y = @cup X A.toBEAlgebra x y := by
  rw [@mCup_def X A.toInvolutiveLeftMBEAlgebra, toInvolutiveLeftMBEAlgebra_mCompl,
    toInvolutiveLeftMBEAlgebra_mCap, toInvolutiveLeftMBEAlgebra_mCompl,
    toInvolutiveLeftMBEAlgebra_mCompl, ← @cup_eq_bCompl_cap_bCompl X A]

/-- Equivalence between `leMM` on `A.toInvolutiveLeftMBEAlgebra` and `leQ` on `A`. -/
lemma toInvolutiveLeftMBEAlgebra_leMM_iff {X : Type*} (A : InvolutiveBEAlgebra X)
    (x y : X) : @leMM X A.toInvolutiveLeftMBEAlgebra x y ↔ @leQ X A x y := by
  rw [@leMM_iff X A.toInvolutiveLeftMBEAlgebra, toInvolutiveLeftMBEAlgebra_mCap, ← @leQ_iff X A]

/-- Equivalence between `leM` on `A.toInvolutiveLeftMBEAlgebra` and `≤` on `A`. -/
lemma toInvolutiveLeftMBEAlgebra_leM_iff {X : Type*} (A : InvolutiveBEAlgebra X)
    (x y : X) : @leM X A.toInvolutiveLeftMBEAlgebra x y ↔ @LE.le X A.toLE x y := by
  have hz : @OfNat.ofNat X 0 A.toInvolutiveLeftMBEAlgebra.toZero.toOfNat0 =
      @OfNat.ofNat X 0 A.toZero.toOfNat0 := by
    have h0 := toInvolutiveLeftMBEAlgebra_zero A
    cases hL : A.toInvolutiveLeftMBEAlgebra.toZero; cases hR : A.toZero; rw [hL, hR] at h0
    exact congrArg (fun z ↦ @OfNat.ofNat X 0 (Zero.mk z).toOfNat0) h0
  rw [@leM_iff X A.toInvolutiveLeftMBEAlgebra, toInvolutiveLeftMBEAlgebra_mOdot,
    toInvolutiveLeftMBEAlgebra_mCompl, hz, @odot_def X A, @bCompl_bCompl X A,
    ← @bCompl_one X A.toBoundedBEAlgebra, @bCompl_inj X A, @le_iff_imp_eq_one X A.toBEAlgebra]

end InvolutiveBEAlgebra

namespace InvolutiveLeftMBEAlgebra

@[simp] lemma toInvolutiveBEAlgebra_cap {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @cap X A.toInvolutiveBEAlgebra x y = @mCap X A x y := by
  rw [← @InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCap X A.toInvolutiveBEAlgebra,
    toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra]

@[simp] lemma toInvolutiveBEAlgebra_cup {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @cup X A.toInvolutiveBEAlgebra.toBEAlgebra x y = @mCup X A x y := by
  rw [← @InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCup X A.toInvolutiveBEAlgebra,
    toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra]

@[simp] lemma toInvolutiveBEAlgebra_leQ_iff {X : Type*} (A : InvolutiveLeftMBEAlgebra X)
    (x y : X) : @leQ X A.toInvolutiveBEAlgebra x y ↔ @leMM X A x y := by
  rw [← @InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_leMM_iff X A.toInvolutiveBEAlgebra,
    toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra]

@[simp] lemma toInvolutiveBEAlgebra_le_iff {X : Type*} (A : InvolutiveLeftMBEAlgebra X)
    (x y : X) : @LE.le X A.toInvolutiveBEAlgebra.toLE x y ↔ @leM X A x y := by
  rw [← @InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_leM_iff X A.toInvolutiveBEAlgebra,
    toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra]

end InvolutiveLeftMBEAlgebra

namespace SupplementAlgebra

@[simp] lemma toInvolutiveRightMBE_mCompl {X : Type*} (A : SupplementAlgebra X) (x : X) :
    @mCompl X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x =
      @sCompl X A x := rfl

@[simp] lemma toInvolutiveRightMBE_mOdot {X : Type*} (A : SupplementAlgebra X) (x y : X) :
    @mOdot X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x y =
      @sOdot X A x y := rfl

@[simp] lemma toInvolutiveRightMBE_mOplus {X : Type*} (A : SupplementAlgebra X) (x y : X) :
    @mOplus X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra x y =
      @sOplus X A x y := by
  rw [@mOplus_def X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra.toLeftMBEAlgebra,
    toInvolutiveRightMBE_mCompl, toInvolutiveRightMBE_mOdot,
    toInvolutiveRightMBE_mCompl, toInvolutiveRightMBE_mCompl]
  let : SupplementAlgebra X := A
  rw [sCompl_sOdot, sCompl_sCompl, sCompl_sCompl]

@[simp] lemma toInvolutiveRightMBE_mCap {X : Type*} (A : SupplementAlgebra X) (x y : X) :
    @mCap X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra x y = @sCap X A x y := by
  rw [@mCap_def X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra,
    toInvolutiveRightMBE_mOdot, toInvolutiveRightMBE_mCompl,
    toInvolutiveRightMBE_mOdot, toInvolutiveRightMBE_mCompl]
  let : SupplementAlgebra X := A
  rw [sCompl_sOdot, sCompl_sCompl, sCap_def]

@[simp] lemma toInvolutiveRightMBE_mCup {X : Type*} (A : SupplementAlgebra X) (x y : X) :
    @mCup X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra x y = @sCup X A x y := by
  rw [@mCup_def X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra,
    toInvolutiveRightMBE_mCompl, toInvolutiveRightMBE_mCap,
    toInvolutiveRightMBE_mCompl, toInvolutiveRightMBE_mCompl]
  let : SupplementAlgebra X := A
  rw [sCompl_sCap, sCompl_sCompl, sCompl_sCompl]

/-- Equivalence between `leMM` on the dual involutive left-m-BE algebra and `leS` on `A`. -/
lemma toInvolutiveRightMBE_leMM_iff {X : Type*} (A : SupplementAlgebra X) (x y : X) :
    @leMM X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra x y ↔ @leS X A x y := by
  rw [@leMM_iff X A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra,
    toInvolutiveRightMBE_mCap, ← @leS_iff X A]

/-- Round-trip identity recovering a supplement algebra from its dual involutive left-m-BE
algebra. -/
lemma toInvolutiveLeftMBEAlgebra_toSupplementAlgebra {X : Type*} (A : SupplementAlgebra X) :
    (A.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra
      ).toInvolutiveRightMBEAlgebra.toSupplementAlgebra = A :=
  SupplementAlgebra.ext rfl rfl (toInvolutiveRightMBE_mOplus A) (fun _ ↦ rfl)

end SupplementAlgebra

namespace InvolutiveLeftMBEAlgebra

open SupplementAlgebra

/-- Round-trip identity recovering an involutive left-m-BE algebra from its dual supplement
algebra. -/
lemma toSupplementAlgebra_toInvolutiveLeftMBEAlgebra {X : Type*}
    (A : InvolutiveLeftMBEAlgebra X) :
    (A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra
      ).toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra = A := by
  have h : A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra.toInvolutiveRightMBEAlgebra =
      A.toInvolutiveRightMBEAlgebra :=
    InvolutiveRightMBEAlgebra.ext rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  rw [h]; exact (equivInvolutiveRightMBEAlgebra X).left_inv A

@[simp] lemma toSupplementAlgebra_sCompl {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x : X) :
    @sCompl X A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra x =
      @mCompl X A.toLeftMBEAlgebra x := rfl

@[simp] lemma toSupplementAlgebra_sOplus {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @sOplus X A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra x y =
      @mOplus X A.toLeftMBEAlgebra x y := rfl

@[simp] lemma toSupplementAlgebra_sOdot {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @sOdot X A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra x y =
      @mOdot X A.toLeftMBEAlgebra x y := by
  rw [@sOdot_def X A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra,
    toSupplementAlgebra_sCompl, toSupplementAlgebra_sOplus,
    toSupplementAlgebra_sCompl, toSupplementAlgebra_sCompl]
  let : InvolutiveLeftMBEAlgebra X := A
  simp only [mOplus_def, mCompl_mCompl]

@[simp] lemma toSupplementAlgebra_sCap {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @sCap X A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra x y = @mCap X A x y := by
  rw [← SupplementAlgebra.toInvolutiveRightMBE_mCap
    A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra,
    toSupplementAlgebra_toInvolutiveLeftMBEAlgebra]

@[simp] lemma toSupplementAlgebra_sCup {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @sCup X A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra x y = @mCup X A x y := by
  rw [← SupplementAlgebra.toInvolutiveRightMBE_mCup
    A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra,
    toSupplementAlgebra_toInvolutiveLeftMBEAlgebra]

/-- Equivalence between `leS` on the dual supplement algebra and `leMM` on `A`. -/
lemma toSupplementAlgebra_leS_iff {X : Type*} (A : InvolutiveLeftMBEAlgebra X) (x y : X) :
    @leS X A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra x y ↔ @leMM X A x y := by
  rw [← SupplementAlgebra.toInvolutiveRightMBE_leMM_iff
    A.toInvolutiveRightMBEAlgebra.toSupplementAlgebra,
    toSupplementAlgebra_toInvolutiveLeftMBEAlgebra]

end InvolutiveLeftMBEAlgebra
end InvolutiveLeftMBEBridges

/-! ### Right/Left MV-Algebras and Right/Left Quantum-MV Algebras -/

section MVAndQuantumMVAlgebras

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra RightMBEAlgebra InvolutiveRightMBEAlgebra
open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra SupplementAlgebra

/-- A *right-MV algebra* is a supplement algebra $(X, \oplus, ^*, 0, 1)$ satisfying the Łukasiewicz
join-symmetry identity $(x^* \oplus y)^* \oplus y = (x \oplus y^*)^* \oplus x$. -/
class RightMVAlgebra (X : Type*) extends SupplementAlgebra X where
  /-- Łukasiewicz axiom: $(x^* \oplus y)^* \oplus y = (x \oplus y^*)^* \oplus x$. -/
  sOplus_lukasiewicz (x y : X) :
    sOplus (sCompl (sOplus (sCompl x) y)) y = sOplus (sCompl (sOplus x (sCompl y))) x

namespace RightMVAlgebra

/-- Extensionality for `RightMVAlgebra` instances on the same carrier `X`. -/
@[ext] theorem ext {X : Type*} {A B : RightMVAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hp : ∀ x y : X, @sOplus X A.toSupplementAlgebra x y = @sOplus X B.toSupplementAlgebra x y)
    (hc : ∀ x : X, @sCompl X A.toSupplementAlgebra x = @sCompl X B.toSupplementAlgebra x) :
    A = B := by
  cases A; cases B; congr; exact SupplementAlgebra.ext h0 h1 hp hc

end RightMVAlgebra

namespace SupplementAlgebra

section CommutativityCharacterizations

variable {X : Type*} [SupplementAlgebra X]

/-- In any supplement algebra, commutativity of $\sqcap_S$ is equivalent to commutativity of
$\sqcup_S$. -/
theorem sCap_comm_iff_sCup_comm :
    (∀ x y : X, sCap x y = sCap y x) ↔ (∀ x y : X, sCup x y = sCup y x) := by
  refine ⟨fun h x y ↦ sCompl_injective ?_, fun h x y ↦ sCompl_injective ?_⟩
  · rw [sCompl_sCup, sCompl_sCup]; exact h (sCompl x) (sCompl y)
  · rw [sCompl_sCap, sCompl_sCap]; exact h (sCompl x) (sCompl y)

/-- In any supplement algebra, the Łukasiewicz identity
$(x^* \oplus y)^* \oplus y = (x \oplus y^*)^* \oplus x$ holds if and only if $\sqcap_S$ is
commutative. -/
theorem lukasiewicz_iff_sCap_comm :
    (∀ x y : X,
      sOplus (sCompl (sOplus (sCompl x) y)) y = sOplus (sCompl (sOplus x (sCompl y))) x) ↔
      (∀ x y : X, sCap x y = sCap y x) := by
  rw [sCap_comm_iff_sCup_comm]
  have hcup (a b : X) : sCup a b = sOplus (sCompl (sOplus (sCompl a) b)) b := by
    rw [sCup_def, sOdot_def, sCompl_sCompl]
  refine ⟨fun hl x y ↦ ?_, fun hc x y ↦ ?_⟩
  · rw [hcup x y, hcup y x, sOplus_comm (sCompl y) x]; exact hl x y
  · have hxy := hc x y; rwa [hcup x y, hcup y x, sOplus_comm (sCompl y) x] at hxy

end CommutativityCharacterizations

end SupplementAlgebra

/-- Every right-MV algebra induces a Chang `MVAlgebra` on the same carrier with `mvAdd := sOplus`,
`mvNeg := sCompl`, and `mvZero := 0`. -/
@[instance_reducible] def RightMVAlgebra.toMVAlgebra {X : Type*} (A : RightMVAlgebra X) :
    MVAlgebra X :=
  let : RightMVAlgebra X := A
  { mvAdd := sOplus, mvNeg := sCompl, mvZero := 0,
    mvAdd_assoc := A.sOplus_assoc, mvAdd_comm := A.sOplus_comm,
    mvAdd_zero := A.sOplus_zero, mvNeg_neg := A.sCompl_sCompl,
    mvAdd_neg_zero := fun x ↦ by rw [sCompl_zero, sOplus_one]
    lukasiewicz := fun x y ↦ by rw [sOplus_comm (sCompl y) x]; exact A.sOplus_lukasiewicz x y }

namespace RightMVAlgebra

@[simp] lemma toMVAlgebra_mvAdd {X : Type*} (A : RightMVAlgebra X) (x y : X) :
    @MVAlgebra.mvAdd X A.toMVAlgebra x y = @sOplus X A.toSupplementAlgebra x y := rfl

@[simp] lemma toMVAlgebra_mvNeg {X : Type*} (A : RightMVAlgebra X) (x : X) :
    @MVAlgebra.mvNeg X A.toMVAlgebra x = @sCompl X A.toSupplementAlgebra x := rfl

@[simp] lemma toMVAlgebra_mvZero {X : Type*} (A : RightMVAlgebra X) :
    @MVAlgebra.mvZero X A.toMVAlgebra = @Zero.zero X A.toZero := rfl

@[simp] lemma toMVAlgebra_mvOne {X : Type*} (A : RightMVAlgebra X) :
    @MVAlgebra.mvOne X A.toMVAlgebra = @One.one X A.toOne := by
  rw [@MVAlgebra.mvOne_def X A.toMVAlgebra, toMVAlgebra_mvNeg, toMVAlgebra_mvZero]
  exact @sCompl_zero X A.toSupplementAlgebra

@[simp] lemma toMVAlgebra_mvMul {X : Type*} (A : RightMVAlgebra X) (x y : X) :
    @MVAlgebra.mvMul X A.toMVAlgebra x y = @sOdot X A.toSupplementAlgebra x y := by
  rw [@MVAlgebra.mvMul_def X A.toMVAlgebra, toMVAlgebra_mvNeg, toMVAlgebra_mvAdd,
    toMVAlgebra_mvNeg, toMVAlgebra_mvNeg, ← @sOdot_def X A.toSupplementAlgebra]

end RightMVAlgebra

/-- Every Chang `MVAlgebra` induces a right-MV algebra with `0 := mvZero`, `1 := mvOne`,
`sOplus := mvAdd`, and `sCompl := mvNeg`. -/
@[instance_reducible] def MVAlgebra.toRightMVAlgebra {X : Type*} (M : MVAlgebra X) :
    RightMVAlgebra X :=
  { toZero := ⟨@MVAlgebra.mvZero X M⟩, toOne := ⟨@MVAlgebra.mvOne X M⟩,
    sOplus := @MVAlgebra.mvAdd X M, sCompl := @MVAlgebra.mvNeg X M,
    sOplus_comm := M.mvAdd_comm, sOplus_assoc := M.mvAdd_assoc,
    sOplus_sCompl_self := @MVAlgebra.mvAdd_mvNeg_self X M, sOplus_zero := M.mvAdd_zero,
    sCompl_sCompl := M.mvNeg_neg, sCompl_zero := rfl, sOplus_one := M.mvAdd_neg_zero,
    sOplus_lukasiewicz := fun x y ↦ by
      let : MVAlgebra X := M
      rw [MVAlgebra.mvAdd_comm x (MVAlgebra.mvNeg y)]; exact M.lukasiewicz x y }

namespace MVAlgebra

@[simp] lemma toRightMVAlgebra_zero {X : Type*} (M : MVAlgebra X) :
    @Zero.zero X M.toRightMVAlgebra.toZero = @MVAlgebra.mvZero X M := rfl

@[simp] lemma toRightMVAlgebra_ofNat_zero {X : Type*} (M : MVAlgebra X) :
    @OfNat.ofNat X 0 (@Zero.toOfNat0 X M.toRightMVAlgebra.toZero) = @MVAlgebra.mvZero X M := rfl

@[simp] lemma toRightMVAlgebra_one {X : Type*} (M : MVAlgebra X) :
    @One.one X M.toRightMVAlgebra.toOne = @MVAlgebra.mvOne X M := rfl

@[simp] lemma toRightMVAlgebra_ofNat_one {X : Type*} (M : MVAlgebra X) :
    @OfNat.ofNat X 1 (@One.toOfNat1 X M.toRightMVAlgebra.toOne) = @MVAlgebra.mvOne X M := rfl

@[simp] lemma toRightMVAlgebra_sOplus {X : Type*} (M : MVAlgebra X) (x y : X) :
    @sOplus X M.toRightMVAlgebra.toSupplementAlgebra x y = @MVAlgebra.mvAdd X M x y := rfl

@[simp] lemma toRightMVAlgebra_sCompl {X : Type*} (M : MVAlgebra X) (x : X) :
    @sCompl X M.toRightMVAlgebra.toSupplementAlgebra x = @MVAlgebra.mvNeg X M x := rfl

@[simp] lemma toRightMVAlgebra_sOdot {X : Type*} (M : MVAlgebra X) (x y : X) :
    @sOdot X M.toRightMVAlgebra.toSupplementAlgebra x y = @MVAlgebra.mvMul X M x y := by
  rw [@sOdot_def X M.toRightMVAlgebra.toSupplementAlgebra, toRightMVAlgebra_sCompl,
    toRightMVAlgebra_sOplus, toRightMVAlgebra_sCompl, toRightMVAlgebra_sCompl,
    ← @MVAlgebra.mvMul_def X M]

end MVAlgebra

namespace RightMVAlgebra

/-- Canonical equivalence between right-MV algebra structures and Chang `MVAlgebra` structures on
the same carrier `X`. -/
def equivMVAlgebra (X : Type*) : RightMVAlgebra X ≃ MVAlgebra X where
  toFun := toMVAlgebra
  invFun := MVAlgebra.toRightMVAlgebra
  left_inv A := ext rfl A.sCompl_zero (fun _ _ ↦ rfl) (fun _ ↦ rfl)
  right_inv _ := MVAlgebra.ext_inst (fun _ _ ↦ rfl) (fun _ ↦ rfl) rfl

@[simp] lemma equivMVAlgebra_apply {X : Type*} (A : RightMVAlgebra X) :
    equivMVAlgebra X A = A.toMVAlgebra := rfl

@[simp] lemma equivMVAlgebra_symm_apply {X : Type*} (M : MVAlgebra X) :
    (equivMVAlgebra X).symm M = M.toRightMVAlgebra := rfl

end RightMVAlgebra

/-- A *left-MV algebra* is an involutive left-m-BE algebra $(X, \odot, ^*, 1, 0)$ whose derived
meet-like operation $(x^* \odot y)^* \odot y$ is commutative. -/
class LeftMVAlgebra (X : Type*) extends InvolutiveLeftMBEAlgebra X where
  /-- Commutativity of `mCap`: $(x^* \odot y)^* \odot y = (y^* \odot x)^* \odot x$. -/
  mCap_comm (x y : X) :
    mOdot (mCompl (mOdot (mCompl x) y)) y = mOdot (mCompl (mOdot (mCompl y) x)) x

/-- Extensionality for `LeftMVAlgebra` instances on the same carrier `X`. -/
@[ext] theorem LeftMVAlgebra.ext {X : Type*} {A B : LeftMVAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hm : ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x y = @mOdot X B.toLeftMBEAlgebra x y)
    (hc : ∀ x : X, @mCompl X A.toLeftMBEAlgebra x = @mCompl X B.toLeftMBEAlgebra x) : A = B := by
  cases A; cases B; congr; exact InvolutiveLeftMBEAlgebra.ext h1 h0 hm hc

/-- De Morgan passage from a left-MV algebra to a right-MV algebra. -/
@[instance_reducible] def LeftMVAlgebra.toRightMVAlgebra {X : Type*} (A : LeftMVAlgebra X) :
    RightMVAlgebra X where
  toSupplementAlgebra :=
    A.toInvolutiveLeftMBEAlgebra.toInvolutiveRightMBEAlgebra.toSupplementAlgebra
  sOplus_lukasiewicz :=
    (@lukasiewicz_iff_sCap_comm X
      A.toInvolutiveLeftMBEAlgebra.toInvolutiveRightMBEAlgebra.toSupplementAlgebra).mpr
      fun x y ↦ by rw [toSupplementAlgebra_sCap, toSupplementAlgebra_sCap]; exact A.mCap_comm x y

namespace LeftMVAlgebra

@[simp] lemma toRightMVAlgebra_zero {X : Type*} (A : LeftMVAlgebra X) :
    @Zero.zero X A.toRightMVAlgebra.toZero = @Zero.zero X A.toZero := rfl

@[simp] lemma toRightMVAlgebra_ofNat_zero {X : Type*} (A : LeftMVAlgebra X) :
    @OfNat.ofNat X 0 (@Zero.toOfNat0 X A.toRightMVAlgebra.toZero) =
      @OfNat.ofNat X 0 (@Zero.toOfNat0 X A.toZero) := rfl

@[simp] lemma toRightMVAlgebra_one {X : Type*} (A : LeftMVAlgebra X) :
    @One.one X A.toRightMVAlgebra.toOne = @One.one X A.toOne := rfl

@[simp] lemma toRightMVAlgebra_ofNat_one {X : Type*} (A : LeftMVAlgebra X) :
    @OfNat.ofNat X 1 (@One.toOfNat1 X A.toRightMVAlgebra.toOne) =
      @OfNat.ofNat X 1 (@One.toOfNat1 X A.toOne) := rfl

@[simp] lemma toRightMVAlgebra_sOplus {X : Type*} (A : LeftMVAlgebra X) (x y : X) :
    @sOplus X A.toRightMVAlgebra.toSupplementAlgebra x y = @mOplus X A.toLeftMBEAlgebra x y := rfl

@[simp] lemma toRightMVAlgebra_sCompl {X : Type*} (A : LeftMVAlgebra X) (x : X) :
    @sCompl X A.toRightMVAlgebra.toSupplementAlgebra x = @mCompl X A.toLeftMBEAlgebra x := rfl

@[simp high] lemma toRightMVAlgebra_sOdot {X : Type*} (A : LeftMVAlgebra X) (x y : X) :
    @sOdot X A.toRightMVAlgebra.toSupplementAlgebra x y = @mOdot X A.toLeftMBEAlgebra x y :=
  toSupplementAlgebra_sOdot A.toInvolutiveLeftMBEAlgebra x y

end LeftMVAlgebra

/-- De Morgan passage from a right-MV algebra to a left-MV algebra. -/
@[instance_reducible] def RightMVAlgebra.toLeftMVAlgebra {X : Type*} (A : RightMVAlgebra X) :
    LeftMVAlgebra X where
  toInvolutiveLeftMBEAlgebra :=
    A.toSupplementAlgebra.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra
  mCap_comm x y := by
    have hcomm := (@lukasiewicz_iff_sCap_comm X A.toSupplementAlgebra).mp A.sOplus_lukasiewicz x y
    exact (toInvolutiveRightMBE_mCap A.toSupplementAlgebra x y).trans
      (hcomm.trans (toInvolutiveRightMBE_mCap A.toSupplementAlgebra y x).symm)

namespace RightMVAlgebra

@[simp] lemma toLeftMVAlgebra_one {X : Type*} (A : RightMVAlgebra X) :
    @One.one X A.toLeftMVAlgebra.toOne = @One.one X A.toOne := rfl

@[simp] lemma toLeftMVAlgebra_ofNat_one {X : Type*} (A : RightMVAlgebra X) :
    @OfNat.ofNat X 1 (@One.toOfNat1 X A.toLeftMVAlgebra.toOne) =
      @OfNat.ofNat X 1 (@One.toOfNat1 X A.toOne) := rfl

@[simp] lemma toLeftMVAlgebra_zero {X : Type*} (A : RightMVAlgebra X) :
    @Zero.zero X A.toLeftMVAlgebra.toZero = @Zero.zero X A.toZero := rfl

@[simp] lemma toLeftMVAlgebra_ofNat_zero {X : Type*} (A : RightMVAlgebra X) :
    @OfNat.ofNat X 0 (@Zero.toOfNat0 X A.toLeftMVAlgebra.toZero) =
      @OfNat.ofNat X 0 (@Zero.toOfNat0 X A.toZero) := rfl

@[simp] lemma toLeftMVAlgebra_mOdot {X : Type*} (A : RightMVAlgebra X) (x y : X) :
    @mOdot X A.toLeftMVAlgebra.toLeftMBEAlgebra x y = @sOdot X A.toSupplementAlgebra x y := rfl

@[simp] lemma toLeftMVAlgebra_mCompl {X : Type*} (A : RightMVAlgebra X) (x : X) :
    @mCompl X A.toLeftMVAlgebra.toLeftMBEAlgebra x = @sCompl X A.toSupplementAlgebra x := rfl

@[simp high] lemma toLeftMVAlgebra_mOplus {X : Type*} (A : RightMVAlgebra X) (x y : X) :
    @mOplus X A.toLeftMVAlgebra.toLeftMBEAlgebra x y = @sOplus X A.toSupplementAlgebra x y :=
  toInvolutiveRightMBE_mOplus A.toSupplementAlgebra x y

end RightMVAlgebra

namespace LeftMVAlgebra

/-- Canonical De Morgan equivalence between left-MV algebra and right-MV algebra structures on
`X`. -/
def equivRightMVAlgebra (X : Type*) : LeftMVAlgebra X ≃ RightMVAlgebra X where
  toFun := toRightMVAlgebra
  invFun := RightMVAlgebra.toLeftMVAlgebra
  left_inv A := by
    have h := toSupplementAlgebra_toInvolutiveLeftMBEAlgebra A.toInvolutiveLeftMBEAlgebra
    exact ext rfl rfl
      (fun x y ↦ congrFun₂ (congrArg (fun I ↦ @mOdot X I.toLeftMBEAlgebra) h) x y) (fun _ ↦ rfl)
  right_inv A := by
    have h := toInvolutiveLeftMBEAlgebra_toSupplementAlgebra A.toSupplementAlgebra
    exact RightMVAlgebra.ext rfl rfl
      (fun x y ↦ congrFun₂ (congrArg (fun I ↦ @sOplus X I) h) x y) (fun _ ↦ rfl)

@[simp] lemma equivRightMVAlgebra_apply {X : Type*} (A : LeftMVAlgebra X) :
    equivRightMVAlgebra X A = A.toRightMVAlgebra := rfl

@[simp] lemma equivRightMVAlgebra_symm_apply {X : Type*} (A : RightMVAlgebra X) :
    (equivRightMVAlgebra X).symm A = A.toLeftMVAlgebra := rfl

/-- Canonical equivalence between left-MV algebra structures and Chang `MVAlgebra` structures on
`X`. -/
def equivMVAlgebra (X : Type*) : LeftMVAlgebra X ≃ MVAlgebra X :=
  (equivRightMVAlgebra X).trans (RightMVAlgebra.equivMVAlgebra X)

@[simp] lemma equivMVAlgebra_apply {X : Type*} (A : LeftMVAlgebra X) :
    equivMVAlgebra X A = A.toRightMVAlgebra.toMVAlgebra := rfl

@[simp] lemma equivMVAlgebra_symm_apply {X : Type*} (M : MVAlgebra X) :
    (equivMVAlgebra X).symm M = M.toRightMVAlgebra.toLeftMVAlgebra := rfl

@[simp] lemma equivMVAlgebra_symm_one {X : Type*} (M : MVAlgebra X) :
    @One.one X ((equivMVAlgebra X).symm M).toOne = @MVAlgebra.mvOne X M := rfl

@[simp] lemma equivMVAlgebra_symm_ofNat_one {X : Type*} (M : MVAlgebra X) :
    @OfNat.ofNat X 1 (@One.toOfNat1 X ((equivMVAlgebra X).symm M).toOne) =
      @MVAlgebra.mvOne X M := rfl

@[simp] lemma equivMVAlgebra_symm_zero {X : Type*} (M : MVAlgebra X) :
    @Zero.zero X ((equivMVAlgebra X).symm M).toZero = @MVAlgebra.mvZero X M := rfl

@[simp] lemma equivMVAlgebra_symm_ofNat_zero {X : Type*} (M : MVAlgebra X) :
    @OfNat.ofNat X 0 (@Zero.toOfNat0 X ((equivMVAlgebra X).symm M).toZero) =
      @MVAlgebra.mvZero X M := rfl

@[simp] lemma equivMVAlgebra_symm_mCompl {X : Type*} (M : MVAlgebra X) (x : X) :
    @mCompl X ((equivMVAlgebra X).symm M).toLeftMBEAlgebra x = @MVAlgebra.mvNeg X M x := rfl

@[simp] lemma equivMVAlgebra_symm_mOdot {X : Type*} (M : MVAlgebra X) (x y : X) :
    @mOdot X ((equivMVAlgebra X).symm M).toLeftMBEAlgebra x y = @MVAlgebra.mvMul X M x y := by
  rw [equivMVAlgebra_symm_apply, RightMVAlgebra.toLeftMVAlgebra_mOdot,
    MVAlgebra.toRightMVAlgebra_sOdot]

@[simp] lemma equivMVAlgebra_symm_mOplus {X : Type*} (M : MVAlgebra X) (x y : X) :
    @mOplus X ((equivMVAlgebra X).symm M).toLeftMBEAlgebra x y = @MVAlgebra.mvAdd X M x y := by
  rw [equivMVAlgebra_symm_apply, RightMVAlgebra.toLeftMVAlgebra_mOplus,
    MVAlgebra.toRightMVAlgebra_sOplus]

end LeftMVAlgebra

/-- A *right-quantum-MV algebra* (right-QMV algebra) in the sense of Giuntini is a supplement
algebra satisfying $x \oplus ((x^* \sqcap_S y) \sqcap_S (z \sqcap_S x^*)) =
(x \oplus y) \sqcap_S (x \oplus z)$ for all $x, y, z$. -/
class RightQuantumMVAlgebra (X : Type*) extends SupplementAlgebra X where
  /-- Giuntini's quantum-MV distributivity axiom:
  $x \oplus ((x^* \sqcap_S y) \sqcap_S (z \sqcap_S x^*)) = (x \oplus y) \sqcap_S (x \oplus z)$. -/
  sOplus_sCap_sCap (x y z : X) :
    sOplus x (sCap (sCap (sCompl x) y) (sCap z (sCompl x))) =
      sCap (sOplus x y) (sOplus x z)

/-- Extensionality for `RightQuantumMVAlgebra` instances on the same carrier `X`. -/
@[ext] theorem RightQuantumMVAlgebra.ext {X : Type*} {A B : RightQuantumMVAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hp : ∀ x y : X, @sOplus X A.toSupplementAlgebra x y = @sOplus X B.toSupplementAlgebra x y)
    (hc : ∀ x : X, @sCompl X A.toSupplementAlgebra x = @sCompl X B.toSupplementAlgebra x) :
    A = B := by
  cases A; cases B; congr; exact SupplementAlgebra.ext h0 h1 hp hc

/-- A *left-quantum-MV algebra* (left-QMV algebra) is an involutive left-m-BE algebra satisfying
$x \odot ((x^* \sqcup_m y) \sqcup_m (z \sqcup_m x^*)) = (x \odot y) \sqcup_m (x \odot z)$ for all
$x, y, z$. -/
class LeftQuantumMVAlgebra (X : Type*) extends InvolutiveLeftMBEAlgebra X where
  /-- Multiplicative quantum-MV distributivity axiom:
  $x \odot ((x^* \sqcup_m y) \sqcup_m (z \sqcup_m x^*)) = (x \odot y) \sqcup_m (x \odot z)$. -/
  mOdot_mCup_mCup (x y z : X) :
    mOdot x (mCup (mCup (mCompl x) y) (mCup z (mCompl x))) =
      mCup (mOdot x y) (mOdot x z)

/-- Extensionality for `LeftQuantumMVAlgebra` instances on the same carrier `X`. -/
@[ext] theorem LeftQuantumMVAlgebra.ext {X : Type*} {A B : LeftQuantumMVAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hm : ∀ x y : X, @mOdot X A.toLeftMBEAlgebra x y = @mOdot X B.toLeftMBEAlgebra x y)
    (hc : ∀ x : X, @mCompl X A.toLeftMBEAlgebra x = @mCompl X B.toLeftMBEAlgebra x) : A = B := by
  cases A; cases B; congr; exact InvolutiveLeftMBEAlgebra.ext h1 h0 hm hc

/-- In any involutive left-m-BE algebra, the multiplicative quantum-MV identity
$x \odot ((x^* \sqcup_m y) \sqcup_m (z \sqcup_m x^*)) = (x \odot y) \sqcup_m (x \odot z)$ is
equivalent to its De Morgan dual
$x \oplus ((x^* \sqcap_m y) \sqcap_m (z \sqcap_m x^*)) = (x \oplus y) \sqcap_m (x \oplus z)$. -/
theorem InvolutiveLeftMBEAlgebra.pqmv_iff_sqmv {X : Type*} [InvolutiveLeftMBEAlgebra X] :
    (∀ x y z : X,
      mOdot x (mCup (mCup (mCompl x) y) (mCup z (mCompl x))) =
        mCup (mOdot x y) (mOdot x z)) ↔
      (∀ x y z : X,
        mOplus x (mCap (mCap (mCompl x) y) (mCap z (mCompl x))) =
          mCap (mOplus x y) (mOplus x z)) := by
  have hmOdot (a b : X) : mCompl (mOdot a b) = mOplus (mCompl a) (mCompl b) := by
    simp only [mOplus_def, mCompl_mCompl]
  have hmOplus (a b : X) : mCompl (mOplus a b) = mOdot (mCompl a) (mCompl b) := by
    rw [mOplus_def, mCompl_mCompl]
  refine ⟨fun hp x y z ↦ ?_, fun hs x y z ↦ ?_⟩
  · simpa only [hmOdot, mCompl_mCup, mCompl_mCompl] using
      congrArg mCompl (hp (mCompl x) (mCompl y) (mCompl z))
  · simpa only [hmOplus, mCompl_mCap, mCompl_mCompl] using
      congrArg mCompl (hs (mCompl x) (mCompl y) (mCompl z))

/-- De Morgan dualization of a left-quantum-MV algebra into a right-quantum-MV algebra. -/
@[instance_reducible] def LeftQuantumMVAlgebra.toRightQuantumMVAlgebra {X : Type*}
    (A : LeftQuantumMVAlgebra X) : RightQuantumMVAlgebra X where
  toSupplementAlgebra :=
    A.toInvolutiveLeftMBEAlgebra.toInvolutiveRightMBEAlgebra.toSupplementAlgebra
  sOplus_sCap_sCap x y z := by
    have hs := (@pqmv_iff_sqmv X A.toInvolutiveLeftMBEAlgebra).mp A.mOdot_mCup_mCup x y z
    simpa only [toSupplementAlgebra_sOplus, toSupplementAlgebra_sCap,
      toSupplementAlgebra_sCompl] using hs

/-- De Morgan dualization of a right-quantum-MV algebra into a left-quantum-MV algebra. -/
@[instance_reducible] def RightQuantumMVAlgebra.toLeftQuantumMVAlgebra {X : Type*}
    (A : RightQuantumMVAlgebra X) : LeftQuantumMVAlgebra X where
  toInvolutiveLeftMBEAlgebra :=
    A.toSupplementAlgebra.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra
  mOdot_mCup_mCup :=
    (@pqmv_iff_sqmv X
      A.toSupplementAlgebra.toInvolutiveRightMBEAlgebra.toInvolutiveLeftMBEAlgebra).mpr
      fun x y z ↦ by
        rw [toInvolutiveRightMBE_mOplus, toInvolutiveRightMBE_mOplus, toInvolutiveRightMBE_mOplus,
          toInvolutiveRightMBE_mCap, toInvolutiveRightMBE_mCap, toInvolutiveRightMBE_mCap,
          toInvolutiveRightMBE_mCap, toInvolutiveRightMBE_mCompl]
        exact A.sOplus_sCap_sCap x y z

namespace LeftQuantumMVAlgebra

/-- Canonical De Morgan equivalence between left-quantum-MV algebra structures and
right-quantum-MV algebra structures on `X`. -/
def equivRightQuantumMVAlgebra (X : Type*) :
    LeftQuantumMVAlgebra X ≃ RightQuantumMVAlgebra X where
  toFun := toRightQuantumMVAlgebra
  invFun := RightQuantumMVAlgebra.toLeftQuantumMVAlgebra
  left_inv A := by
    have h := toSupplementAlgebra_toInvolutiveLeftMBEAlgebra A.toInvolutiveLeftMBEAlgebra
    exact ext rfl rfl
      (fun x y ↦ congrFun₂ (congrArg (fun I ↦ @mOdot X I.toLeftMBEAlgebra) h) x y) (fun _ ↦ rfl)
  right_inv A := by
    have h := toInvolutiveLeftMBEAlgebra_toSupplementAlgebra A.toSupplementAlgebra
    exact RightQuantumMVAlgebra.ext rfl rfl
      (fun x y ↦ congrFun₂ (congrArg (fun I ↦ @sOplus X I) h) x y) (fun _ ↦ rfl)

@[simp] lemma equivRightQuantumMVAlgebra_apply {X : Type*} (A : LeftQuantumMVAlgebra X) :
    equivRightQuantumMVAlgebra X A = A.toRightQuantumMVAlgebra := rfl

@[simp] lemma equivRightQuantumMVAlgebra_symm_apply {X : Type*} (A : RightQuantumMVAlgebra X) :
    (equivRightQuantumMVAlgebra X).symm A = A.toLeftQuantumMVAlgebra := rfl

end LeftQuantumMVAlgebra

/-- In any involutive BE algebra, the quantum-Wajsberg identity
$x \to ((x \Cap y) \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$ is equivalent to the
multiplicative quantum-MV identity
$x \odot ((x^* \Cup y) \Cup (z \Cup x^*)) = (x \odot y) \Cup (x \odot z)$. -/
theorem InvolutiveBEAlgebra.qw_iff_pqmv {X : Type*} [InvolutiveBEAlgebra X] :
    (∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ↔
      (∀ x y z : X, odot x (cup (cup (bCompl x) y) (cup z (bCompl x))) =
        cup (odot x y) (odot x z)) := by
  have hbCompl_imp (a b : X) : bCompl (imp a b) = odot a (bCompl b) := by
    rw [odot_def, bCompl_bCompl]
  refine ⟨fun hqw x y z ↦ ?_, fun hp x y z ↦ bCompl_injective ?_⟩
  · simpa only [hbCompl_imp, bCompl_cap, bCompl_bCompl] using
      congrArg bCompl (hqw x (bCompl y) (bCompl z))
  · simpa only [hbCompl_imp, bCompl_cap, bCompl_bCompl] using hp x (bCompl y) (bCompl z)

/-- Passage from a quantum-Wajsberg algebra to a left-quantum-MV algebra via
`InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra`. -/
@[instance_reducible] def QuantumWajsbergAlgebra.toLeftQuantumMVAlgebra {X : Type*}
    (A : QuantumWajsbergAlgebra X) : LeftQuantumMVAlgebra X where
  toInvolutiveLeftMBEAlgebra := A.toInvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra
  mOdot_mCup_mCup x y z := by
    rw [InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOdot,
      InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOdot,
      InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOdot,
      InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCup,
      InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCup,
      InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCup,
      InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCup,
      InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCompl]
    exact (@qw_iff_pqmv X A.toInvolutiveBEAlgebra).mp A.imp_cap_cap x y z

/-- Passage from a left-quantum-MV algebra to a quantum-Wajsberg algebra via
`InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra`. -/
@[instance_reducible] def LeftQuantumMVAlgebra.toQuantumWajsbergAlgebra {X : Type*}
    (A : LeftQuantumMVAlgebra X) : QuantumWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra
  imp_cap_cap :=
    (@qw_iff_pqmv X A.toInvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra).mpr fun x y z ↦ by
      rw [toInvolutiveBEAlgebra_odot, toInvolutiveBEAlgebra_odot, toInvolutiveBEAlgebra_odot,
        toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_cup,
        toInvolutiveBEAlgebra_cup, toInvolutiveBEAlgebra_bCompl]
      exact A.mOdot_mCup_mCup x y z

namespace QuantumWajsbergAlgebra

/-- Definitional equivalence between quantum-Wajsberg algebra structures and left-quantum-MV
algebra structures on `X`. -/
def equivLeftQuantumMVAlgebra (X : Type*) :
    QuantumWajsbergAlgebra X ≃ LeftQuantumMVAlgebra X where
  toFun := toLeftQuantumMVAlgebra
  invFun := LeftQuantumMVAlgebra.toQuantumWajsbergAlgebra
  left_inv A := by
    have h := toInvolutiveLeftMBEAlgebra_toInvolutiveBEAlgebra A.toInvolutiveBEAlgebra
    exact ext
      (congrArg (fun I ↦ @One.one X I.toOne) h)
      (congrArg (fun I ↦ @Zero.zero X I.toZero) h)
      (fun x y ↦ congrFun₂ (congrArg (fun I ↦ @imp X I.toBEAlgebra) h) x y)
  right_inv A := by
    have h := toInvolutiveBEAlgebra_toInvolutiveLeftMBEAlgebra A.toInvolutiveLeftMBEAlgebra
    exact LeftQuantumMVAlgebra.ext
      (congrArg (fun I ↦ @One.one X I.toOne) h)
      (congrArg (fun I ↦ @Zero.zero X I.toZero) h)
      (fun x y ↦ congrFun₂ (congrArg (fun I ↦ @mOdot X I.toLeftMBEAlgebra) h) x y)
      (fun x ↦ congrFun (congrArg (fun I ↦ @mCompl X I.toLeftMBEAlgebra) h) x)

@[simp] lemma equivLeftQuantumMVAlgebra_apply {X : Type*} (A : QuantumWajsbergAlgebra X) :
    equivLeftQuantumMVAlgebra X A = A.toLeftQuantumMVAlgebra := rfl

@[simp] lemma equivLeftQuantumMVAlgebra_symm_apply {X : Type*} (A : LeftQuantumMVAlgebra X) :
    (equivLeftQuantumMVAlgebra X).symm A = A.toQuantumWajsbergAlgebra := rfl

/-- Definitional equivalence between quantum-Wajsberg algebra structures and right-quantum-MV
algebra structures on `X`. -/
def equivRightQuantumMVAlgebra (X : Type*) :
    QuantumWajsbergAlgebra X ≃ RightQuantumMVAlgebra X :=
  (equivLeftQuantumMVAlgebra X).trans (LeftQuantumMVAlgebra.equivRightQuantumMVAlgebra X)

@[simp] lemma equivRightQuantumMVAlgebra_apply {X : Type*} (A : QuantumWajsbergAlgebra X) :
    equivRightQuantumMVAlgebra X A = A.toLeftQuantumMVAlgebra.toRightQuantumMVAlgebra := rfl

@[simp] lemma equivRightQuantumMVAlgebra_symm_apply {X : Type*} (A : RightQuantumMVAlgebra X) :
    (equivRightQuantumMVAlgebra X).symm A = A.toLeftQuantumMVAlgebra.toQuantumWajsbergAlgebra :=
  rfl

end QuantumWajsbergAlgebra

/-- Every left-MV algebra is a left-quantum-MV algebra. -/
instance (priority := 100) LeftMVAlgebra.toLeftQuantumMVAlgebra {X : Type*}
    [A : LeftMVAlgebra X] : LeftQuantumMVAlgebra X where
  toInvolutiveLeftMBEAlgebra := A.toInvolutiveLeftMBEAlgebra
  mOdot_mCup_mCup x y z := by
    let M : MVAlgebra X := A.toRightMVAlgebra.toMVAlgebra
    have hmOdot (a b : X) : mOdot a b = @MVAlgebra.mvMul X M a b := by
      rw [@MVAlgebra.mvMul_def X M, RightMVAlgebra.toMVAlgebra_mvNeg,
        RightMVAlgebra.toMVAlgebra_mvAdd, RightMVAlgebra.toMVAlgebra_mvNeg,
        RightMVAlgebra.toMVAlgebra_mvNeg, LeftMVAlgebra.toRightMVAlgebra_sCompl,
        LeftMVAlgebra.toRightMVAlgebra_sOplus, LeftMVAlgebra.toRightMVAlgebra_sCompl,
        LeftMVAlgebra.toRightMVAlgebra_sCompl]
      simp only [mOplus_def, mCompl_mCompl]
    have hmCup (a b : X) : mCup a b = @MVAlgebra.mvSup X M a b := by
      rw [mCup_eq_mOplus_mOdot, hmOdot, @MVAlgebra.mvSup_eq_mvSub_mvAdd X M,
        @MVAlgebra.mvSub_def X M, RightMVAlgebra.toMVAlgebra_mvAdd,
        RightMVAlgebra.toMVAlgebra_mvNeg, LeftMVAlgebra.toRightMVAlgebra_sOplus,
        LeftMVAlgebra.toRightMVAlgebra_sCompl]
    have hmCompl (a : X) : mCompl a = @MVAlgebra.mvNeg X M a := by
      rw [RightMVAlgebra.toMVAlgebra_mvNeg, LeftMVAlgebra.toRightMVAlgebra_sCompl]
    simp only [hmOdot, hmCup, hmCompl]
    let : MVAlgebra X := M
    rw [MVAlgebra.mvMul_mvSup, MVAlgebra.mvMul_mvSup, MVAlgebra.mvMul_mvSup,
      MVAlgebra.mvMul_mvNeg_self, MVAlgebra.mvSup_eq_right_of_mvLe (MVAlgebra.zero_mvLe _),
      MVAlgebra.mvSup_comm (MVAlgebra.mvMul x z) MVAlgebra.mvZero,
      MVAlgebra.mvSup_eq_right_of_mvLe (MVAlgebra.zero_mvLe _)]

/-- Every right-MV algebra is a right-quantum-MV algebra. -/
instance (priority := 100) RightMVAlgebra.toRightQuantumMVAlgebra {X : Type*}
    [A : RightMVAlgebra X] : RightQuantumMVAlgebra X where
  toSupplementAlgebra := A.toSupplementAlgebra
  sOplus_sCap_sCap x y z := by
    let L : LeftMVAlgebra X := A.toLeftMVAlgebra
    let Q : RightQuantumMVAlgebra X :=
      (@LeftMVAlgebra.toLeftQuantumMVAlgebra X L).toRightQuantumMVAlgebra
    have hS : Q.toSupplementAlgebra = A.toSupplementAlgebra :=
      toInvolutiveLeftMBEAlgebra_toSupplementAlgebra A.toSupplementAlgebra
    have h := Q.sOplus_sCap_sCap x y z
    rwa [hS] at h

end MVAndQuantumMVAlgebras

/-! ### Orthomodular Lattice Construction and Concrete Hilbert-Space Non-MV Witness -/

section OrthomodularLatticeToQuantumMV

open LeftMBEAlgebra InvolutiveLeftMBEAlgebra

namespace ComplOrthomodularLattice

/-- Canonical left-quantum-MV algebra structure on any orthomodular lattice `L`, with `1 := ⊤`,
`0 := ⊥`, `mOdot := (· ⊓ ·)`, and `mCompl := Compl.compl`. -/
@[instance_reducible] def toLeftQuantumMVAlgebra (L : Type*) [ComplOrthomodularLattice L] :
    LeftQuantumMVAlgebra L :=
  let I : InvolutiveLeftMBEAlgebra L :=
    { toOne := ⟨⊤⟩, toZero := ⟨⊥⟩, mOdot := (· ⊓ ·), mCompl := Compl.compl,
      one_mOdot := top_inf_eq, mOdot_comm := inf_comm, mOdot_assoc := inf_assoc,
      mOdot_zero := inf_bot_eq, mOdot_mCompl_self := Ortholattice.inf_compl_eq_bot,
      zero_eq_mCompl_one := Ortholattice.compl_top.symm, mCompl_mCompl := Ortholattice.compl_compl }
  { toInvolutiveLeftMBEAlgebra := I,
    mOdot_mCup_mCup := fun x y z ↦ by
      have hmOdot (a b : L) : @mOdot L I.toLeftMBEAlgebra a b = a ⊓ b := rfl
      have hmCompl (a : L) : @mCompl L I.toLeftMBEAlgebra a = aᶜ := rfl
      have hcup (a b : L) : @mCup L I a b = (a ⊓ bᶜ) ⊔ b := by
        rw [@mCup_def L I, @mCap_def L I]
        simp only [hmOdot, hmCompl, Ortholattice.compl_inf, Ortholattice.compl_sup,
          Ortholattice.compl_compl]
      rw [hmOdot, hmCompl, hcup xᶜ y, hcup z xᶜ, hcup ((xᶜ ⊓ yᶜ) ⊔ y) ((z ⊓ xᶜᶜ) ⊔ xᶜ),
        hmOdot x y, hmOdot x z, hcup (x ⊓ y) (x ⊓ z), Ortholattice.compl_compl]
      let u : L := (xᶜ ⊓ yᶜ) ⊔ y
      let w : L := (z ⊓ x) ⊔ xᶜ
      have hwx : Ortholattice.Commutes w x :=
        ((Ortholattice.Commutes.of_le (inf_le_right : z ⊓ x ≤ x)).symm.sup_right
          (Ortholattice.Commutes.refl x).compl_right).symm
      have hwu : Ortholattice.Commutes w (u ⊓ wᶜ) :=
        Ortholattice.commutes_compl_left_iff.mp
          (Ortholattice.Commutes.of_le (inf_le_right : u ⊓ wᶜ ≤ wᶜ)).symm
      have hfh1 : x ⊓ ((u ⊓ wᶜ) ⊔ w) = (x ⊓ (u ⊓ wᶜ)) ⊔ (x ⊓ w) := by
        rw [sup_comm (u ⊓ wᶜ) w, Ortholattice.inf_sup_eq_of_commutes_left hwx hwu, sup_comm]
      have hxw : x ⊓ w = x ⊓ z := by
        dsimp only [w]
        rw [← ComplOrthomodularLattice.orthomodular_dual (inf_le_right : z ⊓ x ≤ x), inf_comm]
      have hxwc : x ⊓ wᶜ = x ⊓ (x ⊓ z)ᶜ := by
        have hwc : wᶜ = (x ⊓ z)ᶜ ⊓ x := by
          dsimp only [w]
          rw [Ortholattice.compl_sup, Ortholattice.compl_compl, inf_comm z x]
        rw [hwc, ← inf_assoc, inf_comm x (x ⊓ z)ᶜ, inf_assoc, inf_idem, inf_comm]
      let p : L := x ⊓ (x ⊓ z)ᶜ
      have hxp : x ⊓ (u ⊓ wᶜ) = p ⊓ u := by
        calc x ⊓ (u ⊓ wᶜ) = (x ⊓ wᶜ) ⊓ u := by ac_rfl
          _ = p ⊓ u := by rw [hxwc]
      have hcp : Ortholattice.Commutes (xᶜ ⊓ yᶜ) p :=
        Ortholattice.commutes_compl_right_iff.mp
          (Ortholattice.Commutes.of_le
            ((inf_le_left : xᶜ ⊓ yᶜ ≤ xᶜ).trans (Ortholattice.compl_anti (inf_le_left : p ≤ x))))
      have hcy : Ortholattice.Commutes (xᶜ ⊓ yᶜ) y :=
        Ortholattice.commutes_compl_right_iff.mp
          (Ortholattice.Commutes.of_le (inf_le_right : xᶜ ⊓ yᶜ ≤ yᶜ))
      have hpbot : p ⊓ (xᶜ ⊓ yᶜ) = ⊥ :=
        le_bot_iff.mp ((inf_le_inf (inf_le_left : p ≤ x) inf_le_left).trans
          (Ortholattice.inf_compl_eq_bot x).le)
      have hpu : p ⊓ u = (x ⊓ y) ⊓ (x ⊓ z)ᶜ := by
        dsimp only [u]
        rw [Ortholattice.inf_sup_eq_of_commutes_left hcp hcy, hpbot, bot_sup_eq]
        dsimp only [p]; ac_rfl
      dsimp only [u, w] at hfh1 hxp hpu hxw ⊢
      rw [hfh1, hxp, hpu, hxw] }

@[simp] lemma toLeftQuantumMVAlgebra_one (L : Type*) [ComplOrthomodularLattice L] :
    @One.one L (toLeftQuantumMVAlgebra L).toOne = ⊤ := rfl

@[simp] lemma toLeftQuantumMVAlgebra_ofNat_one (L : Type*) [ComplOrthomodularLattice L] :
    @OfNat.ofNat L 1 (@One.toOfNat1 L (toLeftQuantumMVAlgebra L).toOne) = ⊤ := rfl

@[simp] lemma toLeftQuantumMVAlgebra_zero (L : Type*) [ComplOrthomodularLattice L] :
    @Zero.zero L (toLeftQuantumMVAlgebra L).toZero = ⊥ := rfl

@[simp] lemma toLeftQuantumMVAlgebra_ofNat_zero (L : Type*) [ComplOrthomodularLattice L] :
    @OfNat.ofNat L 0 (@Zero.toOfNat0 L (toLeftQuantumMVAlgebra L).toZero) = ⊥ := rfl

@[simp] lemma toLeftQuantumMVAlgebra_mOdot (L : Type*) [ComplOrthomodularLattice L] (x y : L) :
    @mOdot L (toLeftQuantumMVAlgebra L).toLeftMBEAlgebra x y = x ⊓ y := rfl

@[simp] lemma toLeftQuantumMVAlgebra_mCompl (L : Type*) [ComplOrthomodularLattice L] (x : L) :
    @mCompl L (toLeftQuantumMVAlgebra L).toLeftMBEAlgebra x = xᶜ := rfl

@[simp] lemma toLeftQuantumMVAlgebra_mOplus (L : Type*) [ComplOrthomodularLattice L] (x y : L) :
    @mOplus L (toLeftQuantumMVAlgebra L).toLeftMBEAlgebra x y = x ⊔ y := by
  rw [@mOplus_def L (toLeftQuantumMVAlgebra L).toLeftMBEAlgebra,
    toLeftQuantumMVAlgebra_mCompl, toLeftQuantumMVAlgebra_mOdot,
    toLeftQuantumMVAlgebra_mCompl, toLeftQuantumMVAlgebra_mCompl,
    Ortholattice.compl_inf, Ortholattice.compl_compl, Ortholattice.compl_compl]

@[simp] lemma toLeftQuantumMVAlgebra_mCap (L : Type*) [ComplOrthomodularLattice L] (x y : L) :
    @mCap L (toLeftQuantumMVAlgebra L).toInvolutiveLeftMBEAlgebra x y = (x ⊔ yᶜ) ⊓ y := by
  rw [@mCap_def L (toLeftQuantumMVAlgebra L).toInvolutiveLeftMBEAlgebra,
    toLeftQuantumMVAlgebra_mOdot, toLeftQuantumMVAlgebra_mCompl,
    toLeftQuantumMVAlgebra_mOdot, toLeftQuantumMVAlgebra_mCompl,
    Ortholattice.compl_inf, Ortholattice.compl_compl]

@[simp] lemma toLeftQuantumMVAlgebra_mCup (L : Type*) [ComplOrthomodularLattice L] (x y : L) :
    @mCup L (toLeftQuantumMVAlgebra L).toInvolutiveLeftMBEAlgebra x y = (x ⊓ yᶜ) ⊔ y := by
  rw [@mCup_def L (toLeftQuantumMVAlgebra L).toInvolutiveLeftMBEAlgebra,
    toLeftQuantumMVAlgebra_mCompl, toLeftQuantumMVAlgebra_mCap,
    toLeftQuantumMVAlgebra_mCompl, toLeftQuantumMVAlgebra_mCompl,
    Ortholattice.compl_compl, Ortholattice.compl_inf, Ortholattice.compl_sup,
    Ortholattice.compl_compl, Ortholattice.compl_compl]

/-- Canonical right-quantum-MV algebra structure on any orthomodular lattice `L`, with `0 = ⊥`,
`1 = ⊤`, `sOplus x y = x ⊔ y`, and `sCompl x = xᶜ`. -/
@[instance_reducible] def toRightQuantumMVAlgebra (L : Type*) [ComplOrthomodularLattice L] :
    RightQuantumMVAlgebra L := (toLeftQuantumMVAlgebra L).toRightQuantumMVAlgebra

@[simp] lemma toRightQuantumMVAlgebra_zero (L : Type*) [ComplOrthomodularLattice L] :
    @Zero.zero L (toRightQuantumMVAlgebra L).toZero = ⊥ := rfl

@[simp] lemma toRightQuantumMVAlgebra_ofNat_zero (L : Type*) [ComplOrthomodularLattice L] :
    @OfNat.ofNat L 0 (@Zero.toOfNat0 L (toRightQuantumMVAlgebra L).toZero) = ⊥ := rfl

@[simp] lemma toRightQuantumMVAlgebra_one (L : Type*) [ComplOrthomodularLattice L] :
    @One.one L (toRightQuantumMVAlgebra L).toOne = ⊤ := rfl

@[simp] lemma toRightQuantumMVAlgebra_ofNat_one (L : Type*) [ComplOrthomodularLattice L] :
    @OfNat.ofNat L 1 (@One.toOfNat1 L (toRightQuantumMVAlgebra L).toOne) = ⊤ := rfl

@[simp] lemma toRightQuantumMVAlgebra_sCompl (L : Type*) [ComplOrthomodularLattice L] (x : L) :
    @SupplementAlgebra.sCompl L (toRightQuantumMVAlgebra L).toSupplementAlgebra x = xᶜ := rfl

@[simp high] lemma toRightQuantumMVAlgebra_sOplus (L : Type*) [ComplOrthomodularLattice L]
    (x y : L) :
    @SupplementAlgebra.sOplus L (toRightQuantumMVAlgebra L).toSupplementAlgebra x y = x ⊔ y := by
  rw [InvolutiveLeftMBEAlgebra.toSupplementAlgebra_sOplus, toLeftQuantumMVAlgebra_mOplus]

@[simp high] lemma toRightQuantumMVAlgebra_sOdot (L : Type*) [ComplOrthomodularLattice L]
    (x y : L) :
    @SupplementAlgebra.sOdot L (toRightQuantumMVAlgebra L).toSupplementAlgebra x y = x ⊓ y := by
  rw [InvolutiveLeftMBEAlgebra.toSupplementAlgebra_sOdot, toLeftQuantumMVAlgebra_mOdot]

@[simp high] lemma toRightQuantumMVAlgebra_sCap (L : Type*) [ComplOrthomodularLattice L]
    (x y : L) :
    @SupplementAlgebra.sCap L (toRightQuantumMVAlgebra L).toSupplementAlgebra x y =
      (x ⊔ yᶜ) ⊓ y := by
  rw [InvolutiveLeftMBEAlgebra.toSupplementAlgebra_sCap, toLeftQuantumMVAlgebra_mCap]

@[simp high] lemma toRightQuantumMVAlgebra_sCup (L : Type*) [ComplOrthomodularLattice L]
    (x y : L) :
    @SupplementAlgebra.sCup L (toRightQuantumMVAlgebra L).toSupplementAlgebra x y =
      (x ⊓ yᶜ) ⊔ y := by
  rw [InvolutiveLeftMBEAlgebra.toSupplementAlgebra_sCup, toLeftQuantumMVAlgebra_mCup]

/-- Canonical quantum-Wajsberg algebra structure on any orthomodular lattice `L`, with `0 = ⊥`,
`1 = ⊤`, `imp x y = xᶜ ⊔ y`, and `bCompl x = xᶜ`. -/
@[instance_reducible] def toQuantumWajsbergAlgebra (L : Type*) [ComplOrthomodularLattice L] :
    QuantumWajsbergAlgebra L := (toLeftQuantumMVAlgebra L).toQuantumWajsbergAlgebra

@[simp high] lemma toQuantumWajsbergAlgebra_zero (L : Type*) [ComplOrthomodularLattice L] :
    @Zero.zero L (toQuantumWajsbergAlgebra L).toZero = ⊥ := by
  rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_zero, toLeftQuantumMVAlgebra_zero]

@[simp] lemma toQuantumWajsbergAlgebra_ofNat_zero (L : Type*) [ComplOrthomodularLattice L] :
    @OfNat.ofNat L 0 (@Zero.toOfNat0 L (toQuantumWajsbergAlgebra L).toZero) = ⊥ := by
  have hz : (toQuantumWajsbergAlgebra L).toZero = ⟨⊥⟩ := by
    have h0 := toQuantumWajsbergAlgebra_zero L
    cases hZ : (toQuantumWajsbergAlgebra L).toZero
    rw [hZ] at h0
    exact congrArg Zero.mk h0
  exact congrArg (fun z : Zero L ↦ @OfNat.ofNat L 0 z.toOfNat0) hz

@[simp high] lemma toQuantumWajsbergAlgebra_one (L : Type*) [ComplOrthomodularLattice L] :
    @One.one L (toQuantumWajsbergAlgebra L).toOne = ⊤ := by
  rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_one, toLeftQuantumMVAlgebra_one]

@[simp] lemma toQuantumWajsbergAlgebra_ofNat_one (L : Type*) [ComplOrthomodularLattice L] :
    @OfNat.ofNat L 1 (@One.toOfNat1 L (toQuantumWajsbergAlgebra L).toOne) = ⊤ := by
  have ho : (toQuantumWajsbergAlgebra L).toOne = ⟨⊤⟩ := by
    have h1 := toQuantumWajsbergAlgebra_one L
    cases hO : (toQuantumWajsbergAlgebra L).toOne
    rw [hO] at h1
    exact congrArg One.mk h1
  exact congrArg (fun o : One L ↦ @OfNat.ofNat L 1 o.toOfNat1) ho

@[simp high] lemma toQuantumWajsbergAlgebra_imp (L : Type*) [ComplOrthomodularLattice L]
    (x y : L) :
    @BEAlgebra.imp L (toQuantumWajsbergAlgebra L).toBEAlgebra x y = xᶜ ⊔ y := by
  rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_imp, toLeftQuantumMVAlgebra_mCompl,
    toLeftQuantumMVAlgebra_mOdot, toLeftQuantumMVAlgebra_mCompl,
    Ortholattice.compl_inf, Ortholattice.compl_compl]

@[simp high] lemma toQuantumWajsbergAlgebra_bCompl (L : Type*) [ComplOrthomodularLattice L]
    (x : L) :
    @BoundedBEAlgebra.bCompl L (toQuantumWajsbergAlgebra L).toBoundedBEAlgebra x = xᶜ := by
  rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_bCompl, toLeftQuantumMVAlgebra_mCompl]

@[simp high] lemma toQuantumWajsbergAlgebra_cap (L : Type*) [ComplOrthomodularLattice L]
    (x y : L) :
    @InvolutiveBEAlgebra.cap L (toQuantumWajsbergAlgebra L).toInvolutiveBEAlgebra x y =
      (x ⊔ yᶜ) ⊓ y := by
  rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_cap, toLeftQuantumMVAlgebra_mCap]

@[simp high] lemma toQuantumWajsbergAlgebra_cup (L : Type*) [ComplOrthomodularLattice L]
    (x y : L) :
    @BEAlgebra.cup L (toQuantumWajsbergAlgebra L).toBEAlgebra x y = (x ⊓ yᶜ) ⊔ y := by
  rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_cup, toLeftQuantumMVAlgebra_mCup]

/-- On any orthomodular lattice `L`, the operation `mCap` of
`ComplOrthomodularLattice.toLeftQuantumMVAlgebra L` is commutative if and only if `L` satisfies
the lattice distributive law `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem mCap_comm_iff_inf_sup_eq (L : Type*) [ComplOrthomodularLattice L] :
    (∀ x y : L,
      @mCap L (toLeftQuantumMVAlgebra L).toInvolutiveLeftMBEAlgebra x y =
        @mCap L (toLeftQuantumMVAlgebra L).toInvolutiveLeftMBEAlgebra y x) ↔
      (∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)) := by
  have hsas (a b : L) :
      @mCap L (toLeftQuantumMVAlgebra L).toInvolutiveLeftMBEAlgebra a b =
        Ortholattice.sasakiProj b a := by
    rw [toLeftQuantumMVAlgebra_mCap, inf_comm, sup_comm, Ortholattice.sasakiProj_def]
  refine ⟨fun hcomm x y z ↦ ?_, fun hdist x y ↦ ?_⟩
  · have hc_all (a b : L) : Ortholattice.Commutes a b := by
      rw [Ortholattice.commutes_iff_sasakiProj_eq_inf]
      refine le_antisymm (le_inf (Ortholattice.sasakiProj_le a b) ?_)
        (Ortholattice.inf_le_sasakiProj a b)
      have heq : Ortholattice.sasakiProj a b = Ortholattice.sasakiProj b a := by
        rw [← hsas b a, ← hsas a b]; exact hcomm b a
      exact heq ▸ Ortholattice.sasakiProj_le b a
    exact Ortholattice.inf_sup_eq_of_commutes (hc_all x y) (hc_all x z)
  · have heval (a b : L) : Ortholattice.sasakiProj b a = b ⊓ a := by
      rw [Ortholattice.sasakiProj_def, hdist, Ortholattice.inf_compl_eq_bot, bot_sup_eq]
    rw [hsas x y, hsas y x, heval, heval, inf_comm]

end ComplOrthomodularLattice

namespace ClosedSubmodule

/-- The lattice `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` of closed linear subspaces of the
Euclidean plane is infinite, witnessed by the injective family of lines $\mathbb{R} \cdot (1, t)$
for $t \in \mathbb{R}$. -/
instance instInfiniteEuclideanFin2 :
    Infinite (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))) := by
  refine Infinite.of_injective
    (fun t : ℝ ↦
      (⟨ℝ ∙ !₂[(1 : ℝ), t], (ℝ ∙ !₂[(1 : ℝ), t]).isClosed_of_finiteDimensional⟩ :
        ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))))
    fun t₁ t₂ h ↦ ?_
  have hmem : (!₂[(1 : ℝ), t₁] : EuclideanSpace ℝ (Fin 2)) ∈
      (ℝ ∙ (!₂[(1 : ℝ), t₂] : EuclideanSpace ℝ (Fin 2))) := by
    have hsub : (ℝ ∙ (!₂[(1 : ℝ), t₁] : EuclideanSpace ℝ (Fin 2))) =
        (ℝ ∙ (!₂[(1 : ℝ), t₂] : EuclideanSpace ℝ (Fin 2))) :=
      congrArg ClosedSubmodule.toSubmodule h
    rw [← hsub]
    exact Submodule.mem_span_singleton_self _
  rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
  have h0 : c = 1 := by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hc
    simpa using this
  have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hc
  rw [h0] at h1
  simpa using h1.symm

/-- On the real Hilbert plane `EuclideanSpace ℝ (Fin 2)`, the orthomodular left-quantum-MV
algebra `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` fails commutativity of `mCap` and is
therefore not a left-MV algebra. -/
theorem not_mCap_comm_closedSubmodule_euclideanFin2 :
    ¬ ∀ U V : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)),
      @mCap _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _).toInvolutiveLeftMBEAlgebra U V =
        @mCap _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _).toInvolutiveLeftMBEAlgebra
          V U := by
  intro hcomm
  obtain ⟨X, Y, Z, hne⟩ := not_distrib_closedSubmodule_euclideanFin2
  exact hne ((ComplOrthomodularLattice.mCap_comm_iff_inf_sup_eq _).mp hcomm X Y Z)

/-- Concrete Hilbert-space witness of two closed subspaces of `EuclideanSpace ℝ (Fin 2)` for
which `mCap U V ≠ mCap V U` in the induced left-quantum-MV algebra. -/
theorem exists_non_leftMVAlgebra_euclideanFin2 :
    ∃ U V : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)),
      @mCap _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _).toInvolutiveLeftMBEAlgebra U V ≠
        @mCap _ (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _).toInvolutiveLeftMBEAlgebra
          V U := by
  by_contra! h; exact not_mCap_comm_closedSubmodule_euclideanFin2 h

/-- On the real Hilbert plane `EuclideanSpace ℝ (Fin 2)`, the orthomodular quantum-Wajsberg
algebra `ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))` fails BE join-commutativity
(`BEAlgebra.IsSupComm`). -/
theorem not_isSupComm_closedSubmodule_euclideanFin2 :
    ¬ @BEAlgebra.IsSupComm (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
      (ComplOrthomodularLattice.toQuantumWajsbergAlgebra _).toBEAlgebra := by
  intro hsup
  refine not_mCap_comm_closedSubmodule_euclideanFin2 fun U V ↦ ?_
  let Q := ComplOrthomodularLattice.toQuantumWajsbergAlgebra
    (ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)))
  have hcap : @InvolutiveBEAlgebra.cap _ Q.toInvolutiveBEAlgebra U V =
      @InvolutiveBEAlgebra.cap _ Q.toInvolutiveBEAlgebra V U := by
    rw [@InvolutiveBEAlgebra.cap_eq_bCompl_cup_bCompl _ Q.toInvolutiveBEAlgebra,
      (@BEAlgebra.isSupComm_iff _ Q.toBEAlgebra).mp hsup,
      ← @InvolutiveBEAlgebra.cap_eq_bCompl_cup_bCompl _ Q.toInvolutiveBEAlgebra]
  simpa only [ComplOrthomodularLattice.toQuantumWajsbergAlgebra_cap,
    ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mCap] using hcap

/-- There exists an infinite carrier (`ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2))`) carrying
compatible orthomodular right-quantum-MV, left-quantum-MV, and quantum-Wajsberg algebra structures
that are neither right-MV nor left-MV algebras and fail BE join-commutativity. -/
theorem exists_infinite_quantumMV_and_quantumWajsberg_not_mv :
    ∃ (X : Type) (_ : Infinite X) (R : RightQuantumMVAlgebra X) (L : LeftQuantumMVAlgebra X)
      (Q : QuantumWajsbergAlgebra X),
      R = L.toRightQuantumMVAlgebra ∧
      Q = L.toQuantumWajsbergAlgebra ∧
      (¬ ∃ M : RightMVAlgebra X, M.toSupplementAlgebra = R.toSupplementAlgebra) ∧
      (¬ ∃ M : LeftMVAlgebra X,
        M.toInvolutiveLeftMBEAlgebra = L.toInvolutiveLeftMBEAlgebra) ∧
      ¬ @BEAlgebra.IsSupComm X Q.toBEAlgebra := by
  refine ⟨ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)), inferInstance,
    ComplOrthomodularLattice.toRightQuantumMVAlgebra _,
    ComplOrthomodularLattice.toLeftQuantumMVAlgebra _,
    ComplOrthomodularLattice.toQuantumWajsbergAlgebra _,
    rfl, rfl, ?_, ?_, not_isSupComm_closedSubmodule_euclideanFin2⟩
  · rintro ⟨M, hM⟩
    have hs := (@SupplementAlgebra.lukasiewicz_iff_sCap_comm _ M.toSupplementAlgebra).mp
      M.sOplus_lukasiewicz
    rw [hM] at hs
    refine not_mCap_comm_closedSubmodule_euclideanFin2 fun U V ↦ ?_
    simpa only [ComplOrthomodularLattice.toRightQuantumMVAlgebra_sCap,
      ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mCap] using hs U V
  · rintro ⟨M, hM⟩
    have hm : ∀ U V,
        @mCap _ M.toInvolutiveLeftMBEAlgebra U V = @mCap _ M.toInvolutiveLeftMBEAlgebra V U :=
      M.mCap_comm
    rw [hM] at hm
    exact not_mCap_comm_closedSubmodule_euclideanFin2 hm

end ClosedSubmodule
end OrthomodularLatticeToQuantumMV

/-! ### Canonical Two-Element Boolean Instances -/

section BoolInstances
namespace Bool

/-- Canonical two-element Boolean supplement algebra structure on `Bool` with disjunction `||`
and negation `!`, reusing Mathlib's `Zero Bool` (`false`) and `One Bool` (`true`). -/
instance instSupplementAlgebra : SupplementAlgebra Bool :=
  { sOplus := (· || ·), sCompl := (!·),
    sOplus_comm := fun a b ↦ by cases a <;> cases b <;> rfl,
    sOplus_assoc := fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl,
    sOplus_sCompl_self := fun a ↦ by cases a <;> rfl,
    sOplus_zero := fun a ↦ by cases a <;> rfl,
    sCompl_sCompl := fun a ↦ by cases a <;> rfl,
    sCompl_zero := rfl, sOplus_one := fun a ↦ by cases a <;> rfl }

/-- Canonical right-MV algebra structure on `Bool`. -/
instance instRightMVAlgebra : RightMVAlgebra Bool :=
  { sOplus_lukasiewicz := fun a b ↦ by cases a <;> cases b <;> rfl }

/-- Canonical left-MV algebra structure on `Bool`. -/
instance instLeftMVAlgebra : LeftMVAlgebra Bool :=
  { mCap_comm := fun a b ↦ by cases a <;> cases b <;> rfl }

/-- Canonical right-quantum-MV algebra structure on `Bool`. -/
instance instRightQuantumMVAlgebra : RightQuantumMVAlgebra Bool :=
  { sOplus_sCap_sCap := fun a b c ↦ by cases a <;> cases b <;> cases c <;> decide }

/-- Canonical left-quantum-MV algebra structure on `Bool`. -/
instance instLeftQuantumMVAlgebra : LeftQuantumMVAlgebra Bool :=
  { mOdot_mCup_mCup := fun a b c ↦ by cases a <;> cases b <;> cases c <;> decide }

end Bool
end BoolInstances

end

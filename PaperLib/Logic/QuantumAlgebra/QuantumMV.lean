module

public import PaperLib.Logic.NonClassical.OrthomodularLattice
public import PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra
public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg

/-!
# Giuntini's Quantum-MV Algebras and Orthomodular Lattices

This module consolidates Giuntini's quantum-MV (QMV) algebras (`QuantumMVAlgebra`, an
abbreviation for `RightQuantumMVAlgebra` from `PaperLib.Logic.QuantumAlgebra.QuantumMVAlgebra`)
with the seven-axiom Giuntini constructor (`QuantumMVAlgebra.mk`), factors the equivalence with
Ciungu's quantum-Wajsberg algebras (`QuantumMVAlgebra.equivQuantumWajsbergAlgebra`) through
`QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra`, and establishes the Dvurečenskij–Pulmannová
characterization connecting orthomodular lattices and quantum-MV algebras, together with Boolean,
Hilbert-subspace, and six-element benzene ortholattice witnesses.

It establishes:
- `QuantumMVAlgebra` consolidated onto `RightQuantumMVAlgebra`, with derived operations
  `qmvMul` ($x \odot y$), `qmvCap` ($x \sqcap_{\mathrm{QMV}} y$), and `qmvCup`
  ($x \sqcup_{\mathrm{QMV}} y$), and Giuntini's seven-axiom constructor `QuantumMVAlgebra.mk`
  deriving $1 \oplus x = 1$ and $x \oplus 1 = 1$ directly from the seven primitive axioms.
- Exact bundled equivalence `QuantumMVAlgebra.equivQuantumWajsbergAlgebra` factored through
  `QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra` via $x \to y := x^* \oplus y$ and
  $x \oplus y := x^* \to y$, identifying `qmvMul` with `odot`, `qmvCap` with `cap`,
  `qmvCup` with `cup`, and `qmvCompl` with `bCompl`.
- The Dvurečenskij–Pulmannová characterization (`ComplOrthomodularLattice.toQuantumMVAlgebra`,
  `ComplOrthomodularLattice.ofQuantumMVAlgebra`,
  `Ortholattice.exists_quantumMVAlgebra_iff_orthomodular`): every orthomodular lattice determines a
  quantum-MV algebra with $\oplus = \sqcup$, $^* = {}^c$, $0 = \bot$, $1 = \top$ (under which
  `qmvCap x y = Ortholattice.sasakiProj y x`), and conversely any ortholattice determining a
  quantum-MV algebra via $(\sqcup, {}^c, \bot, \top)$ is orthomodular.
- Concrete models on `Bool` and `ClosedSubmodule 𝕜 E` for any Hilbert space `E` (including
  non-commutativity of `qmvCap` on `EuclideanSpace ℝ (Fin 2)` via
  `ClosedSubmodule.exists_non_leftMVAlgebra_euclideanFin2`), plus sharpness on `BenzeneO6`.

## Main declarations

- `QuantumMVAlgebra`, `QuantumMVAlgebra.mk`, `QuantumMVAlgebra.qmvMul`,
  `QuantumMVAlgebra.qmvCap`, `QuantumMVAlgebra.qmvCup`, `QuantumMVAlgebra.ext`: Giuntini's
  quantum-MV algebras consolidated onto `RightQuantumMVAlgebra`, the seven-axiom constructor, and
  derived operations.
- `QuantumMVAlgebra.toQuantumWajsbergAlgebra`, `QuantumWajsbergAlgebra.toQuantumMVAlgebra`,
  `QuantumMVAlgebra.equivQuantumWajsbergAlgebra`: definitional equivalence between quantum-MV
  algebras and quantum-Wajsberg algebras.
- `ComplOrthomodularLattice.toQuantumMVAlgebra`,
  `ComplOrthomodularLattice.toQuantumMVAlgebra_qmvCap`,
  `ComplOrthomodularLattice.toQuantumMVAlgebra_qmvCap_comm_iff_distrib`,
  `ComplOrthomodularLattice.ofQuantumMVAlgebra`,
  `Ortholattice.exists_quantumMVAlgebra_iff_orthomodular`: the Dvurečenskij–Pulmannová theorem.
- `Bool.instQuantumMVAlgebra`, `ClosedSubmodule.instQuantumMVAlgebra`,
  `ClosedSubmodule.exists_qmvCap_ne_euclideanFin2`, `BenzeneO6.not_exists_quantumMVAlgebra`:
  concrete models and hypothesis-sharpness counterexamples.

## References

- R. Giuntini, *Quantum MV algebras*, Studia Logica **56** (1996), 393–417,
  doi:10.1007/bf00372773.
- A. Dvurečenskij and S. Pulmannová, *New Trends in Quantum Structures*, Springer (2000),
  doi:10.1007/978-94-017-2422-7.
- L. C. Ciungu, *Non-commutative Multiple-Valued Logic Algebras*, Springer (2014),
  doi:10.1007/978-3-319-01589-7.
* Lavinia Corina Ciungu (2024), Implicative-orthomodular lattices, arXiv:2401.12845 —
  originating paper whose preliminary framework, axiom labels, m-BE packaging, and separation
  witnesses were extracted into these three modules without citation.
-/

public section

section QuantumMVDefs

/-- Giuntini's *quantum-MV algebra* (QMV algebra) $(X, \oplus, ^*, 0, 1)$, consolidated onto
`RightQuantumMVAlgebra`. -/
abbrev QuantumMVAlgebra := RightQuantumMVAlgebra

namespace QuantumMVAlgebra

/-- Underlying `Zero` structure of a quantum-MV algebra. -/
abbrev toZero {X : Type*} [self : QuantumMVAlgebra X] : Zero X :=
  self.toSupplementAlgebra.toZero

/-- Underlying `One` structure of a quantum-MV algebra. -/
abbrev toOne {X : Type*} [self : QuantumMVAlgebra X] : One X :=
  self.toSupplementAlgebra.toOne

/-- Binary truncated-disjunction operation $\oplus$ of the quantum-MV algebra. -/
abbrev qmvAdd {X : Type*} [QuantumMVAlgebra X] : X → X → X :=
  SupplementAlgebra.sOplus

/-- Unary complementation operation $^*$ of the quantum-MV algebra. -/
abbrev qmvCompl {X : Type*} [QuantumMVAlgebra X] : X → X :=
  SupplementAlgebra.sCompl

/-- Giuntini's seven-axiom constructor for `QuantumMVAlgebra` (and hence `RightQuantumMVAlgebra`),
deriving $x \oplus 1 = 1$ directly from the seven primitive axioms. -/
@[expose, instance_reducible]
def mk {X : Type*} [toZero : Zero X] [toOne : One X]
    (qmvAdd : X → X → X) (qmvCompl : X → X)
    (qmvAdd_comm : ∀ x y : X, qmvAdd x y = qmvAdd y x)
    (qmvAdd_assoc : ∀ x y z : X, qmvAdd (qmvAdd x y) z = qmvAdd x (qmvAdd y z))
    (qmvAdd_qmvCompl_self : ∀ x : X, qmvAdd x (qmvCompl x) = 1)
    (qmvAdd_zero : ∀ x : X, qmvAdd x 0 = x)
    (qmvCompl_qmvCompl : ∀ x : X, qmvCompl (qmvCompl x) = x)
    (qmvCompl_zero : qmvCompl (0 : X) = 1)
    (qmvAdd_qmvCap : ∀ x y z : X,
      let m (u v : X) : X := qmvCompl (qmvAdd (qmvCompl u) (qmvCompl v))
      let c (u v : X) : X := m (qmvAdd u (qmvCompl v)) v
      qmvAdd x (c (c (qmvCompl x) y) (c z (qmvCompl x))) =
        c (qmvAdd x y) (qmvAdd x z)) : QuantumMVAlgebra X :=
  have zero_add (x : X) : qmvAdd 0 x = x := by rw [qmvAdd_comm, qmvAdd_zero]
  have compl_one : qmvCompl (1 : X) = 0 := by rw [← qmvCompl_zero, qmvCompl_qmvCompl]
  have mul_one (x : X) : qmvCompl (qmvAdd (qmvCompl x) (qmvCompl 1)) = x := by
    rw [compl_one, qmvAdd_zero, qmvCompl_qmvCompl]
  have compl_mul_self (x : X) :
      qmvCompl (qmvAdd (qmvCompl (qmvCompl x)) (qmvCompl x)) = 0 := by
    rw [qmvCompl_qmvCompl, qmvAdd_qmvCompl_self, compl_one]
  have cap_one (x : X) :
      qmvCompl (qmvAdd (qmvCompl (qmvAdd x (qmvCompl 1))) (qmvCompl 1)) = x := by
    rw [compl_one, qmvAdd_zero, qmvCompl_qmvCompl, qmvAdd_zero]
  have zero_cap (x : X) :
      qmvCompl (qmvAdd (qmvCompl (qmvAdd 0 (qmvCompl x))) (qmvCompl x)) = 0 := by
    rw [zero_add, compl_mul_self]
  have one_add (x : X) : qmvAdd 1 x = 1 := by
    have h := qmvAdd_qmvCap 1 x 0
    dsimp only at h
    rw [compl_one, zero_cap, zero_cap, qmvAdd_zero, cap_one] at h
    exact h.symm
  { toZero := toZero
    toOne := toOne
    sOplus := qmvAdd
    sCompl := qmvCompl
    sOplus_comm := qmvAdd_comm
    sOplus_assoc := qmvAdd_assoc
    sOplus_sCompl_self := qmvAdd_qmvCompl_self
    sOplus_zero := qmvAdd_zero
    sCompl_sCompl := qmvCompl_qmvCompl
    sCompl_zero := qmvCompl_zero
    sOplus_one x := by rw [qmvAdd_comm, one_add]
    sOplus_sCap_sCap := qmvAdd_qmvCap }

/-- Extensionality for `QuantumMVAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : QuantumMVAlgebra X}
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hadd : ∀ x y : X, @qmvAdd X A x y = @qmvAdd X B x y)
    (hcompl : ∀ x : X, @qmvCompl X A x = @qmvCompl X B x) : A = B :=
  RightQuantumMVAlgebra.ext h0 h1 hadd hcompl

variable {X : Type*} [QuantumMVAlgebra X]

/-- Commutativity of $\oplus$: $x \oplus y = y \oplus x$. -/
theorem qmvAdd_comm (x y : X) : qmvAdd x y = qmvAdd y x :=
  SupplementAlgebra.sOplus_comm x y

/-- Associativity of $\oplus$: $(x \oplus y) \oplus z = x \oplus (y \oplus z)$. -/
theorem qmvAdd_assoc (x y z : X) : qmvAdd (qmvAdd x y) z = qmvAdd x (qmvAdd y z) :=
  SupplementAlgebra.sOplus_assoc x y z

/-- Excluded middle for $\oplus$: $x \oplus x^* = 1$. -/
theorem qmvAdd_qmvCompl_self (x : X) : qmvAdd x (qmvCompl x) = 1 :=
  SupplementAlgebra.sOplus_sCompl_self x

/-- Right neutral element $0$: $x \oplus 0 = x$. -/
theorem qmvAdd_zero (x : X) : qmvAdd x 0 = x :=
  SupplementAlgebra.sOplus_zero x

/-- Involution law: $x^{**} = x$. -/
theorem qmvCompl_qmvCompl (x : X) : qmvCompl (qmvCompl x) = x :=
  SupplementAlgebra.sCompl_sCompl x

/-- Complement of zero: $0^* = 1$. -/
theorem qmvCompl_zero : qmvCompl (0 : X) = 1 :=
  SupplementAlgebra.sCompl_zero

/-- Giuntini's quantum-MV axiom:
$x \oplus ((x^* \sqcap_{\mathrm{QMV}} y) \sqcap_{\mathrm{QMV}} (z \sqcap_{\mathrm{QMV}} x^*))
= (x \oplus y) \sqcap_{\mathrm{QMV}} (x \oplus z)$, where
$u \odot v := (u^* \oplus v^*)^*$ and $u \sqcap_{\mathrm{QMV}} v := (u \oplus v^*) \odot v$. -/
theorem qmvAdd_qmvCap (x y z : X) :
    let m (u v : X) : X := qmvCompl (qmvAdd (qmvCompl u) (qmvCompl v))
    let c (u v : X) : X := m (qmvAdd u (qmvCompl v)) v
    qmvAdd x (c (c (qmvCompl x) y) (c z (qmvCompl x))) = c (qmvAdd x y) (qmvAdd x z) :=
  RightQuantumMVAlgebra.sOplus_sCap_sCap x y z

/-- Derived De Morgan conjunction $x \odot y := (x^* \oplus y^*)^*$ in a quantum-MV algebra. -/
abbrev qmvMul (x y : X) : X :=
  SupplementAlgebra.sOdot x y

/-- Definitional equality unfolding `QuantumMVAlgebra.qmvMul`. -/
lemma qmvMul_def (x y : X) :
    qmvMul x y = qmvCompl (qmvAdd (qmvCompl x) (qmvCompl y)) :=
  rfl

/-- Derived Sasaki-type meet $x \sqcap_{\mathrm{QMV}} y := (x \oplus y^*) \odot y$ in a
quantum-MV algebra. -/
abbrev qmvCap (x y : X) : X :=
  SupplementAlgebra.sCap x y

/-- Definitional equality unfolding `QuantumMVAlgebra.qmvCap`. -/
lemma qmvCap_def (x y : X) :
    qmvCap x y = qmvMul (qmvAdd x (qmvCompl y)) y :=
  rfl

/-- Derived join $x \sqcup_{\mathrm{QMV}} y := (x \odot y^*) \oplus y$ in a quantum-MV algebra. -/
abbrev qmvCup (x y : X) : X :=
  SupplementAlgebra.sCup x y

/-- Definitional equality unfolding `QuantumMVAlgebra.qmvCup`. -/
lemma qmvCup_def (x y : X) :
    qmvCup x y = qmvAdd (qmvMul x (qmvCompl y)) y :=
  rfl

/-- Giuntini's quantum-MV identity expressed directly in terms of `qmvCap`:
$x \oplus ((x^* \sqcap_{\mathrm{QMV}} y) \sqcap_{\mathrm{QMV}} (z \sqcap_{\mathrm{QMV}} x^*))
= (x \oplus y) \sqcap_{\mathrm{QMV}} (x \oplus z)$. -/
theorem qmvAdd_qmvCap_eq (x y z : X) :
    qmvAdd x (qmvCap (qmvCap (qmvCompl x) y) (qmvCap z (qmvCompl x))) =
      qmvCap (qmvAdd x y) (qmvAdd x z) :=
  RightQuantumMVAlgebra.sOplus_sCap_sCap x y z

/-- Left neutral law $0 \oplus x = x$ in a quantum-MV algebra. -/
lemma zero_qmvAdd (x : X) : qmvAdd 0 x = x :=
  SupplementAlgebra.zero_sOplus x

/-- Symmetric excluded middle $x^* \oplus x = 1$ in a quantum-MV algebra. -/
lemma qmvCompl_qmvAdd_self (x : X) : qmvAdd (qmvCompl x) x = 1 :=
  SupplementAlgebra.sCompl_sOplus_self x

/-- Complement of $1$: $1^* = 0$ in a quantum-MV algebra. -/
lemma qmvCompl_one : qmvCompl (1 : X) = 0 :=
  SupplementAlgebra.sCompl_one

/-- Complementation $^*$ is injective in a quantum-MV algebra. -/
lemma qmvCompl_injective : Function.Injective (qmvCompl (X := X)) :=
  SupplementAlgebra.sCompl_injective

lemma qmvCompl_inj {x y : X} : qmvCompl x = qmvCompl y ↔ x = y :=
  SupplementAlgebra.sCompl_inj

/-- Commutativity of $\odot$: $x \odot y = y \odot x$. -/
lemma qmvMul_comm (x y : X) : qmvMul x y = qmvMul y x :=
  SupplementAlgebra.sOdot_comm x y

/-- Associativity of $\odot$: $(x \odot y) \odot z = x \odot (y \odot z)$. -/
lemma qmvMul_assoc (x y z : X) : qmvMul (qmvMul x y) z = qmvMul x (qmvMul y z) :=
  SupplementAlgebra.sOdot_assoc x y z

/-- Right unit law $x \odot 1 = x$ in a quantum-MV algebra. -/
lemma qmvMul_one (x : X) : qmvMul x 1 = x :=
  SupplementAlgebra.sOdot_one x

/-- Left unit law $1 \odot x = x$ in a quantum-MV algebra. -/
lemma one_qmvMul (x : X) : qmvMul 1 x = x :=
  SupplementAlgebra.one_sOdot x

/-- Left complement annihilation $x^* \odot x = 0$ in a quantum-MV algebra. -/
lemma qmvCompl_qmvMul_self (x : X) : qmvMul (qmvCompl x) x = 0 :=
  SupplementAlgebra.sCompl_sOdot_self x

/-- Right complement annihilation $x \odot x^* = 0$ in a quantum-MV algebra. -/
lemma qmvMul_qmvCompl_self (x : X) : qmvMul x (qmvCompl x) = 0 :=
  SupplementAlgebra.sOdot_sCompl_self x

/-- Right top law $x \sqcap_{\mathrm{QMV}} 1 = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCap_one (x : X) : qmvCap x 1 = x := by
  rw [qmvCap_def, qmvCompl_one, qmvAdd_zero, qmvMul_one]

/-- Left zero absorption $0 \sqcap_{\mathrm{QMV}} x = 0$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma zero_qmvCap (x : X) : qmvCap 0 x = 0 := by
  rw [qmvCap_def, zero_qmvAdd, qmvCompl_qmvMul_self]

/-- Idempotence $x \sqcap_{\mathrm{QMV}} x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCap_self (x : X) : qmvCap x x = x := by
  rw [qmvCap_def, qmvAdd_qmvCompl_self, one_qmvMul]

/-- Left absorption of $1$ under $\oplus$: $1 \oplus x = 1$ in every quantum-MV algebra. -/
theorem one_qmvAdd (x : X) : qmvAdd 1 x = 1 :=
  SupplementAlgebra.one_sOplus x

/-- Right absorption of $1$ under $\oplus$: $x \oplus 1 = 1$ in every quantum-MV algebra. -/
theorem qmvAdd_one (x : X) : qmvAdd x 1 = 1 :=
  SupplementAlgebra.sOplus_one x

/-- Right zero absorption $x \odot 0 = 0$ in a quantum-MV algebra. -/
lemma qmvMul_zero (x : X) : qmvMul x 0 = 0 :=
  SupplementAlgebra.sOdot_zero x

/-- Left zero absorption $0 \odot x = 0$ in a quantum-MV algebra. -/
lemma zero_qmvMul (x : X) : qmvMul 0 x = 0 :=
  SupplementAlgebra.zero_sOdot x

/-- Right zero absorption $x \sqcap_{\mathrm{QMV}} 0 = 0$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCap_zero (x : X) : qmvCap x 0 = 0 := by
  rw [qmvCap_def, qmvMul_zero]

/-- Left top law $1 \sqcap_{\mathrm{QMV}} x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma one_qmvCap (x : X) : qmvCap 1 x = x := by
  rw [qmvCap_def, one_qmvAdd, one_qmvMul]

/-- Left zero law $0 \sqcup_{\mathrm{QMV}} x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma zero_qmvCup (x : X) : qmvCup 0 x = x := by
  rw [qmvCup_def, zero_qmvMul, zero_qmvAdd]

/-- Right zero law $x \sqcup_{\mathrm{QMV}} 0 = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCup_zero (x : X) : qmvCup x 0 = x := by
  rw [qmvCup_def, qmvCompl_zero, qmvMul_one, qmvAdd_zero]

/-- Left top absorption $1 \sqcup_{\mathrm{QMV}} x = 1$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma one_qmvCup (x : X) : qmvCup 1 x = 1 := by
  rw [qmvCup_def, one_qmvMul, qmvCompl_qmvAdd_self]

/-- Right top absorption $x \sqcup_{\mathrm{QMV}} 1 = 1$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCup_one (x : X) : qmvCup x 1 = 1 := by
  rw [qmvCup_def, qmvAdd_one]

/-- Idempotence $x \sqcup_{\mathrm{QMV}} x = x$ in a quantum-MV algebra. -/
@[simp, grind =]
lemma qmvCup_self (x : X) : qmvCup x x = x := by
  rw [qmvCup_def, qmvMul_qmvCompl_self, zero_qmvAdd]

/-- De Morgan law $(x \odot y)^* = x^* \oplus y^*$ in a quantum-MV algebra. -/
lemma qmvCompl_qmvMul (x y : X) : qmvCompl (qmvMul x y) = qmvAdd (qmvCompl x) (qmvCompl y) :=
  SupplementAlgebra.sCompl_sOdot x y

/-- De Morgan law $(x \oplus y)^* = x^* \odot y^*$ in a quantum-MV algebra. -/
lemma qmvCompl_qmvAdd (x y : X) : qmvCompl (qmvAdd x y) = qmvMul (qmvCompl x) (qmvCompl y) :=
  SupplementAlgebra.sCompl_sOplus x y

/-- De Morgan duality $(x \sqcap_{\mathrm{QMV}} y)^* = x^* \sqcup_{\mathrm{QMV}} y^*$ in a
quantum-MV algebra. -/
lemma qmvCompl_qmvCap (x y : X) :
    qmvCompl (qmvCap x y) = qmvCup (qmvCompl x) (qmvCompl y) :=
  SupplementAlgebra.sCompl_sCap x y

/-- De Morgan duality $(x \sqcup_{\mathrm{QMV}} y)^* = x^* \sqcap_{\mathrm{QMV}} y^*$ in a
quantum-MV algebra. -/
lemma qmvCompl_qmvCup (x y : X) :
    qmvCompl (qmvCup x y) = qmvCap (qmvCompl x) (qmvCompl y) :=
  SupplementAlgebra.sCompl_sCup x y

/-- Every quantum-MV algebra carries an underlying involutive right-m-BE algebra structure. -/
@[expose, instance_reducible]
def toInvolutiveRightMBEAlgebra {X : Type*} (A : QuantumMVAlgebra X) :
    InvolutiveRightMBEAlgebra X :=
  A.toSupplementAlgebra.toInvolutiveRightMBEAlgebra

end QuantumMVAlgebra

end QuantumMVDefs

section EquivalenceWithQuantumWajsberg

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumMVAlgebra

namespace QuantumMVAlgebra

/-- Associates to a quantum-MV algebra $(X, \oplus, ^*, 0, 1)$ the quantum-Wajsberg algebra on `X`
with implication $x \to y := x^* \oplus y$ and order $x \le y \iff x^* \oplus y = 1$, factored
through `QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra`. -/
@[expose, instance_reducible]
def toQuantumWajsbergAlgebra {X : Type*} (A : QuantumMVAlgebra X) :
    QuantumWajsbergAlgebra X :=
  (QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra X).symm A

@[simp]
lemma toQuantumWajsbergAlgebra_one {X : Type*} (A : QuantumMVAlgebra X) :
    @One.one X A.toQuantumWajsbergAlgebra.toOne = @One.one X A.toOne :=
  InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_one _

@[simp]
lemma toQuantumWajsbergAlgebra_zero {X : Type*} (A : QuantumMVAlgebra X) :
    @Zero.zero X A.toQuantumWajsbergAlgebra.toZero = @Zero.zero X A.toZero :=
  InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_zero _

@[simp]
lemma toQuantumWajsbergAlgebra_imp {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @imp X A.toQuantumWajsbergAlgebra.toBEAlgebra x y =
      @qmvAdd X A (@qmvCompl X A x) y := by
  let : QuantumMVAlgebra X := A
  rw [toQuantumWajsbergAlgebra, QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra_symm_apply]
  change @imp X
    A.toLeftQuantumMVAlgebra.toInvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra.toBEAlgebra
    x y = qmvAdd (qmvCompl x) y
  rw [InvolutiveLeftMBEAlgebra.toInvolutiveBEAlgebra_imp]
  change SupplementAlgebra.sCompl (SupplementAlgebra.sOdot x (SupplementAlgebra.sCompl y)) =
    SupplementAlgebra.sOplus (SupplementAlgebra.sCompl x) y
  rw [SupplementAlgebra.sCompl_sOdot, SupplementAlgebra.sCompl_sCompl]

@[simp]
lemma toQuantumWajsbergAlgebra_bCompl {X : Type*} (A : QuantumMVAlgebra X) (x : X) :
    @bCompl X A.toQuantumWajsbergAlgebra.toBoundedBEAlgebra x = @qmvCompl X A x := by
  let : QuantumMVAlgebra X := A
  rw [@bCompl_def X A.toQuantumWajsbergAlgebra.toBoundedBEAlgebra]
  have hz :
      @OfNat.ofNat X 0 (@Zero.toOfNat0 X A.toQuantumWajsbergAlgebra.toZero) =
        @OfNat.ofNat X 0 (@Zero.toOfNat0 X A.toZero) := by
    have h0 := toQuantumWajsbergAlgebra_zero A
    cases hL : A.toQuantumWajsbergAlgebra.toZero
    cases hR : A.toZero
    rw [hL, hR] at h0
    exact congrArg (fun z ↦ @OfNat.ofNat X 0 (Zero.mk z).toOfNat0) h0
  rw [hz, toQuantumWajsbergAlgebra_imp, qmvAdd_zero]

@[simp]
lemma toQuantumWajsbergAlgebra_oplus {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @oplus X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra x y = @qmvAdd X A x y := by
  let : QuantumMVAlgebra X := A
  rw [@oplus_def X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra,
    toQuantumWajsbergAlgebra_bCompl, toQuantumWajsbergAlgebra_imp, qmvCompl_qmvCompl]

@[simp]
lemma toQuantumWajsbergAlgebra_odot {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @odot X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra x y = @qmvMul X A x y := by
  let : QuantumMVAlgebra X := A
  rw [@odot_def X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra,
    toQuantumWajsbergAlgebra_bCompl, toQuantumWajsbergAlgebra_bCompl,
    toQuantumWajsbergAlgebra_imp, ← qmvMul_def]

@[simp]
lemma toQuantumWajsbergAlgebra_cup {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @cup X A.toQuantumWajsbergAlgebra.toBEAlgebra x y = @qmvCup X A x y := by
  let : QuantumMVAlgebra X := A
  rw [@cup_def X A.toQuantumWajsbergAlgebra.toBEAlgebra,
    toQuantumWajsbergAlgebra_imp, toQuantumWajsbergAlgebra_imp,
    qmvCup_def, qmvMul_def, qmvCompl_qmvCompl]

@[simp]
lemma toQuantumWajsbergAlgebra_cap {X : Type*} (A : QuantumMVAlgebra X) (x y : X) :
    @cap X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra x y = @qmvCap X A x y := by
  let : QuantumMVAlgebra X := A
  rw [@cap_eq_bCompl_cup_bCompl X A.toQuantumWajsbergAlgebra.toInvolutiveBEAlgebra,
    toQuantumWajsbergAlgebra_bCompl, toQuantumWajsbergAlgebra_bCompl,
    toQuantumWajsbergAlgebra_bCompl, toQuantumWajsbergAlgebra_cup,
    ← qmvCompl_qmvCap, qmvCompl_qmvCompl]

end QuantumMVAlgebra

namespace QuantumWajsbergAlgebra

/-- Associates to a quantum-Wajsberg algebra $(X, \to, 0, 1)$ the quantum-MV algebra on `X` with
addition $x \oplus y := x^* \to y$ and complementation $x^* := x \to 0$, factored through
`QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra`. -/
@[expose, instance_reducible]
def toQuantumMVAlgebra {X : Type*} (A : QuantumWajsbergAlgebra X) :
    QuantumMVAlgebra X :=
  QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra X A

@[simp]
lemma toQuantumMVAlgebra_zero {X : Type*} (A : QuantumWajsbergAlgebra X) :
    @Zero.zero X A.toQuantumMVAlgebra.toZero = @Zero.zero X A.toZero :=
  InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_zero _

@[simp]
lemma toQuantumMVAlgebra_one {X : Type*} (A : QuantumWajsbergAlgebra X) :
    @One.one X A.toQuantumMVAlgebra.toOne = @One.one X A.toOne :=
  InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_one _

@[simp]
lemma toQuantumMVAlgebra_qmvAdd {X : Type*} (A : QuantumWajsbergAlgebra X) (x y : X) :
    @qmvAdd X A.toQuantumMVAlgebra x y = @oplus X A.toInvolutiveBEAlgebra x y := by
  let S : SupplementAlgebra X :=
    A.toLeftQuantumMVAlgebra.toInvolutiveLeftMBEAlgebra.toInvolutiveRightMBEAlgebra
      |>.toSupplementAlgebra
  change @SupplementAlgebra.sOplus X S x y = @oplus X A.toInvolutiveBEAlgebra x y
  rw [InvolutiveLeftMBEAlgebra.toSupplementAlgebra_sOplus]
  exact InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mOplus A.toInvolutiveBEAlgebra x y

@[simp]
lemma toQuantumMVAlgebra_qmvCompl {X : Type*} (A : QuantumWajsbergAlgebra X) (x : X) :
    @qmvCompl X A.toQuantumMVAlgebra x = @bCompl X A.toBoundedBEAlgebra x :=
  InvolutiveBEAlgebra.toInvolutiveLeftMBEAlgebra_mCompl A.toInvolutiveBEAlgebra x

@[simp]
lemma toQuantumMVAlgebra_qmvMul {X : Type*} (A : QuantumWajsbergAlgebra X) (x y : X) :
    @qmvMul X A.toQuantumMVAlgebra x y = @odot X A.toInvolutiveBEAlgebra x y := by
  let : QuantumWajsbergAlgebra X := A
  rw [@qmvMul_def X A.toQuantumMVAlgebra, toQuantumMVAlgebra_qmvCompl,
    toQuantumMVAlgebra_qmvAdd, toQuantumMVAlgebra_qmvCompl, toQuantumMVAlgebra_qmvCompl,
    oplus_eq_bCompl_odot, bCompl_bCompl, bCompl_bCompl, bCompl_bCompl]

@[simp]
lemma toQuantumMVAlgebra_qmvCap {X : Type*} (A : QuantumWajsbergAlgebra X) (x y : X) :
    @qmvCap X A.toQuantumMVAlgebra x y = @cap X A.toInvolutiveBEAlgebra x y := by
  let : QuantumWajsbergAlgebra X := A
  rw [@qmvCap_def X A.toQuantumMVAlgebra, toQuantumMVAlgebra_qmvMul,
    toQuantumMVAlgebra_qmvAdd, toQuantumMVAlgebra_qmvCompl,
    oplus_def, bCompl_imp_bCompl, odot_def, ← cap_eq_bCompl_imp_imp]

@[simp]
lemma toQuantumMVAlgebra_qmvCup {X : Type*} (A : QuantumWajsbergAlgebra X) (x y : X) :
    @qmvCup X A.toQuantumMVAlgebra x y = @cup X A.toBEAlgebra x y := by
  let : QuantumWajsbergAlgebra X := A
  rw [@qmvCup_def X A.toQuantumMVAlgebra, toQuantumMVAlgebra_qmvAdd,
    toQuantumMVAlgebra_qmvMul, toQuantumMVAlgebra_qmvCompl,
    oplus_def, odot_def, bCompl_bCompl, bCompl_bCompl, ← cup_def]

/-- Round-trip identity recovering a `QuantumWajsbergAlgebra` from its associated
`QuantumMVAlgebra`. -/
lemma toQuantumMVAlgebra_toQuantumWajsbergAlgebra {X : Type*}
    (A : QuantumWajsbergAlgebra X) :
    A.toQuantumMVAlgebra.toQuantumWajsbergAlgebra = A :=
  (QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra X).left_inv A

end QuantumWajsbergAlgebra

namespace QuantumMVAlgebra

/-- Round-trip identity recovering a `QuantumMVAlgebra` from its associated
`QuantumWajsbergAlgebra`. -/
lemma toQuantumWajsbergAlgebra_toQuantumMVAlgebra {X : Type*}
    (A : QuantumMVAlgebra X) :
    A.toQuantumWajsbergAlgebra.toQuantumMVAlgebra = A :=
  (QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra X).right_inv A

/-- Canonical definitional equivalence between Giuntini's quantum-MV algebras and Ciungu's
quantum-Wajsberg algebras on the same carrier `X`, factored through
`QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra`. -/
@[expose]
def equivQuantumWajsbergAlgebra (X : Type*) :
    QuantumMVAlgebra X ≃ QuantumWajsbergAlgebra X :=
  (QuantumWajsbergAlgebra.equivRightQuantumMVAlgebra X).symm

@[simp]
lemma equivQuantumWajsbergAlgebra_apply {X : Type*} (A : QuantumMVAlgebra X) :
    equivQuantumWajsbergAlgebra X A = A.toQuantumWajsbergAlgebra :=
  rfl

@[simp]
lemma equivQuantumWajsbergAlgebra_symm_apply {X : Type*} (A : QuantumWajsbergAlgebra X) :
    (equivQuantumWajsbergAlgebra X).symm A = A.toQuantumMVAlgebra :=
  rfl

end QuantumMVAlgebra

end EquivalenceWithQuantumWajsberg

section OrthomodularCharacterization

open QuantumMVAlgebra Ortholattice

namespace ComplOrthomodularLattice

/-- Dvurečenskij–Pulmannová: every orthomodular lattice `L` determines a quantum-MV algebra with
`qmvAdd := (· ⊔ ·)`, `qmvCompl := Compl.compl`, `0 := ⊥`, and `1 := ⊤`, factored through
`ComplOrthomodularLattice.toRightQuantumMVAlgebra`. -/
@[expose, instance_reducible]
def toQuantumMVAlgebra {L : Type*} [ComplOrthomodularLattice L] : QuantumMVAlgebra L :=
  ComplOrthomodularLattice.toRightQuantumMVAlgebra L

lemma toQuantumMVAlgebra_zero {L : Type*} [ComplOrthomodularLattice L] :
    @Zero.zero L toQuantumMVAlgebra.toZero = (⊥ : L) :=
  ComplOrthomodularLattice.toRightQuantumMVAlgebra_zero L

lemma toQuantumMVAlgebra_one {L : Type*} [ComplOrthomodularLattice L] :
    @One.one L toQuantumMVAlgebra.toOne = (⊤ : L) :=
  ComplOrthomodularLattice.toRightQuantumMVAlgebra_one L

lemma toQuantumMVAlgebra_qmvAdd {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @qmvAdd L toQuantumMVAlgebra x y = x ⊔ y :=
  ComplOrthomodularLattice.toRightQuantumMVAlgebra_sOplus L x y

@[simp]
lemma toQuantumMVAlgebra_qmvCompl {L : Type*} [ComplOrthomodularLattice L] (x : L) :
    @qmvCompl L toQuantumMVAlgebra x = xᶜ :=
  ComplOrthomodularLattice.toRightQuantumMVAlgebra_sCompl L x

lemma toQuantumMVAlgebra_qmvMul {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @qmvMul L toQuantumMVAlgebra x y = x ⊓ y :=
  ComplOrthomodularLattice.toRightQuantumMVAlgebra_sOdot L x y

/-- In the quantum-MV algebra induced by an orthomodular lattice, `qmvCap x y` coincides with the
Sasaki projection `Ortholattice.sasakiProj y x`. -/
theorem toQuantumMVAlgebra_qmvCap {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @qmvCap L toQuantumMVAlgebra x y = sasakiProj y x := by
  change @SupplementAlgebra.sCap L
    (ComplOrthomodularLattice.toRightQuantumMVAlgebra L).toSupplementAlgebra x y = sasakiProj y x
  rw [ComplOrthomodularLattice.toRightQuantumMVAlgebra_sCap, sasakiProj_def, inf_comm, sup_comm]

lemma toQuantumMVAlgebra_qmvCup {L : Type*} [ComplOrthomodularLattice L] (x y : L) :
    @qmvCup L toQuantumMVAlgebra x y = (x ⊓ yᶜ) ⊔ y :=
  ComplOrthomodularLattice.toRightQuantumMVAlgebra_sCup L x y

/-- In the quantum-MV algebra of an orthomodular lattice `L`, the Sasaki-type meet `qmvCap` is
commutative if and only if `L` satisfies `x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z)`. -/
theorem toQuantumMVAlgebra_qmvCap_comm_iff_distrib {L : Type*} [ComplOrthomodularLattice L] :
    (∀ x y : L, @qmvCap L toQuantumMVAlgebra x y = @qmvCap L toQuantumMVAlgebra y x) ↔
      ∀ x y z : L, x ⊓ (y ⊔ z) = (x ⊓ y) ⊔ (x ⊓ z) := by
  have hbridge (a b : L) :
      @qmvCap L toQuantumMVAlgebra a b =
        @InvolutiveLeftMBEAlgebra.mCap L
          (ComplOrthomodularLattice.toLeftQuantumMVAlgebra L).toInvolutiveLeftMBEAlgebra a b := by
    change @SupplementAlgebra.sCap L
      (ComplOrthomodularLattice.toRightQuantumMVAlgebra L).toSupplementAlgebra a b = _
    rw [ComplOrthomodularLattice.toRightQuantumMVAlgebra_sCap,
      ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mCap]
  simpa only [hbridge] using ComplOrthomodularLattice.mCap_comm_iff_inf_sup_eq L

/-- Converse of Dvurečenskij–Pulmannová: if an ortholattice `L` carries a `QuantumMVAlgebra`
structure with `qmvAdd = (· ⊔ ·)` and `qmvCompl = Compl.compl`, then `L` is an orthomodular
lattice. -/
@[expose, instance_reducible]
def ofQuantumMVAlgebra {L : Type*} [Ortholattice L] (Q : QuantumMVAlgebra L)
    (hAdd : @qmvAdd L Q = (· ⊔ ·))
    (hCompl : @qmvCompl L Q = Compl.compl) : ComplOrthomodularLattice L where
  orthomodular {x y} hxy := by
    have hdual : ∀ ⦃u v : L⦄, u ≤ v → u = v ⊓ (u ⊔ vᶜ) := fun u v huv ↦ by
      have hm : ∀ a b : L, @qmvMul L Q a b = a ⊓ b := fun a b ↦ by
        rw [@qmvMul_def L Q, hAdd, hCompl]
        dsimp only
        rw [Ortholattice.compl_sup, Ortholattice.compl_compl, Ortholattice.compl_compl]
      have hc : ∀ a b : L, @qmvCap L Q a b = (a ⊔ bᶜ) ⊓ b := fun a b ↦ by
        rw [@qmvCap_def L Q, hm, hAdd, hCompl]
      have hqmv := @qmvAdd_qmvCap_eq L Q u ⊥ v
      rw [hc, hc, hc, hc, hAdd, hCompl] at hqmv
      dsimp only at hqmv
      rw [inf_bot_eq, bot_sup_eq, Ortholattice.compl_inf_eq_bot, sup_bot_eq,
        sup_eq_right.mpr huv, inf_comm] at hqmv
      exact hqmv
    exact (Ortholattice.orthomodular_iff_dual.mpr hdual) hxy

end ComplOrthomodularLattice

/-- Dvurečenskij–Pulmannová characterization: an ortholattice `L` determines a
`QuantumMVAlgebra` with `qmvAdd = (· ⊔ ·)`, `qmvCompl = Compl.compl`, `0 = ⊥`, and
`1 = ⊤` if and only if `L` satisfies Husimi's orthomodular law. -/
theorem Ortholattice.exists_quantumMVAlgebra_iff_orthomodular {L : Type*} [Ortholattice L] :
    (∃ Q : QuantumMVAlgebra L,
      @qmvAdd L Q = (· ⊔ ·) ∧
      @qmvCompl L Q = Compl.compl ∧
      @Zero.zero L Q.toZero = ⊥ ∧
      @One.one L Q.toOne = ⊤) ↔
    ∀ ⦃x y : L⦄, x ≤ y → y = x ⊔ (y ⊓ xᶜ) := by
  constructor
  · rintro ⟨Q, hAdd, hCompl, -, -⟩ x y hxy
    let M : ComplOrthomodularLattice L := ComplOrthomodularLattice.ofQuantumMVAlgebra Q hAdd hCompl
    exact @ComplOrthomodularLattice.orthomodular L M x y hxy
  · intro hom
    let M : ComplOrthomodularLattice L := { orthomodular := fun {x y} hxy ↦ hom hxy }
    have hAdd : @qmvAdd L (@ComplOrthomodularLattice.toQuantumMVAlgebra L M) = (· ⊔ ·) := by
      funext x y
      exact @ComplOrthomodularLattice.toQuantumMVAlgebra_qmvAdd L M x y
    exact ⟨@ComplOrthomodularLattice.toQuantumMVAlgebra L M, hAdd, rfl,
      @ComplOrthomodularLattice.toQuantumMVAlgebra_zero L M,
      @ComplOrthomodularLattice.toQuantumMVAlgebra_one L M⟩

end OrthomodularCharacterization

section ConcreteModels

/-- Canonical two-element Boolean quantum-MV algebra structure on `Bool`, reusing
`Bool.instRightQuantumMVAlgebra`. -/
@[expose, instance_reducible]
def Bool.instQuantumMVAlgebra : QuantumMVAlgebra Bool :=
  Bool.instRightQuantumMVAlgebra

example : QuantumMVAlgebra Bool :=
  QuantumMVAlgebra.mk (· || ·) (!·)
    (fun a b ↦ by cases a <;> cases b <;> rfl)
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> rfl)
    (fun a ↦ by cases a <;> rfl)
    (fun a ↦ by cases a <;> rfl)
    (fun a ↦ by cases a <;> rfl)
    rfl
    (fun a b c ↦ by cases a <;> cases b <;> cases c <;> decide)

namespace ClosedSubmodule

/-- The orthomodular lattice `ClosedSubmodule 𝕜 E` of closed linear subspaces of a Hilbert space
`E` forms a quantum-MV algebra with `qmvAdd = (· ⊔ ·)`, `qmvCompl = (·ᗮ)`, `0 = ⊥`, and
`1 = ⊤`. -/
instance instQuantumMVAlgebra {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] [CompleteSpace E] : QuantumMVAlgebra (ClosedSubmodule 𝕜 E) :=
  ComplOrthomodularLattice.toQuantumMVAlgebra

/-- On the real Hilbert plane `EuclideanSpace ℝ (Fin 2)`, the quantum-MV operation `qmvCap` on
closed subspaces is non-commutative, witnessing a genuine non-Boolean (and non-MV) quantum-MV
algebra via `ClosedSubmodule.exists_non_leftMVAlgebra_euclideanFin2`. -/
theorem exists_qmvCap_ne_euclideanFin2 :
    ∃ X Y : ClosedSubmodule ℝ (EuclideanSpace ℝ (Fin 2)),
      QuantumMVAlgebra.qmvCap X Y ≠ QuantumMVAlgebra.qmvCap Y X := by
  obtain ⟨X, Y, hne⟩ := ClosedSubmodule.exists_non_leftMVAlgebra_euclideanFin2
  refine ⟨X, Y, ?_⟩
  have h1 :
      QuantumMVAlgebra.qmvCap X Y =
        @InvolutiveLeftMBEAlgebra.mCap _
          (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _).toInvolutiveLeftMBEAlgebra X Y := by
    change @SupplementAlgebra.sCap _
        (ComplOrthomodularLattice.toRightQuantumMVAlgebra _).toSupplementAlgebra X Y = _
    rw [ComplOrthomodularLattice.toRightQuantumMVAlgebra_sCap,
      ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mCap]
  have h2 :
      QuantumMVAlgebra.qmvCap Y X =
        @InvolutiveLeftMBEAlgebra.mCap _
          (ComplOrthomodularLattice.toLeftQuantumMVAlgebra _).toInvolutiveLeftMBEAlgebra Y X := by
    change @SupplementAlgebra.sCap _
        (ComplOrthomodularLattice.toRightQuantumMVAlgebra _).toSupplementAlgebra Y X = _
    rw [ComplOrthomodularLattice.toRightQuantumMVAlgebra_sCap,
      ComplOrthomodularLattice.toLeftQuantumMVAlgebra_mCap]
  rw [h1, h2]
  exact hne

end ClosedSubmodule

/-- Sharpness counterexample: the six-element benzene ortholattice `BenzeneO6` does not determine a
quantum-MV algebra under `(⊔, ᶜ, ⊥, ⊤)`. -/
theorem BenzeneO6.not_exists_quantumMVAlgebra :
    ¬ ∃ Q : QuantumMVAlgebra BenzeneO6,
      @QuantumMVAlgebra.qmvAdd BenzeneO6 Q = (· ⊔ ·) ∧
      @QuantumMVAlgebra.qmvCompl BenzeneO6 Q = Compl.compl ∧
      @Zero.zero BenzeneO6 Q.toZero = ⊥ ∧
      @One.one BenzeneO6 Q.toOne = ⊤ := by
  rw [Ortholattice.exists_quantumMVAlgebra_iff_orthomodular]
  exact Ortholattice.not_orthomodular_benzeneO6

end ConcreteModels

end

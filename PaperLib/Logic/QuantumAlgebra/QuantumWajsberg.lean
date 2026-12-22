module

public import PaperLib.Logic.QuantumAlgebra.BEAlgebra
public import Mathlib.Order.Defs.PartialOrder

/-!
# Quantum-Wajsberg Algebras

This module formalizes quantum-Wajsberg (QW) algebras over involutive BE algebras, the
characterization of `(QW)` by `(QW1)` and `(QW2)`, and the complete suite of arithmetic, order,
and residuation properties of quantum-Wajsberg algebras, together with nontrivial witnesses and
counterexamples.

## Main declarations

- `InvolutiveBEAlgebra.SatisfiesQW1`, `InvolutiveBEAlgebra.SatisfiesQW2`: the two axioms
  equivalent to `(QW)`.
- `QuantumWajsbergAlgebra`: involutive BE algebras satisfying
  $x \to ((x \Cap y) \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$.
- `QuantumWajsbergAlgebra.ofQW1QW2`,
  `InvolutiveBEAlgebra.qw_iff_satisfiesQW1_and_satisfiesQW2`: equivalence between `(QW)` and
  `(QW1) ∧ (QW2)`.
- `QuantumWajsbergAlgebra.imp_cap_right`, `QuantumWajsbergAlgebra.imp_imp_cap`,
  `QuantumWajsbergAlgebra.leQ_bCompl_imp`, `QuantumWajsbergAlgebra.leQ_imp`,
  `QuantumWajsbergAlgebra.imp_eq_zero_iff`, `QuantumWajsbergAlgebra.bCompl_imp_cap_left`,
  `QuantumWajsbergAlgebra.cap_cap_self`, `QuantumWajsbergAlgebra.cup_cup_self`,
  `QuantumWajsbergAlgebra.cup_cap_left`, `QuantumWajsbergAlgebra.cap_cup_left`,
  `QuantumWajsbergAlgebra.cap_leQ_right`, `QuantumWajsbergAlgebra.right_leQ_cup`,
  `QuantumWajsbergAlgebra.cup_imp_left`, `QuantumWajsbergAlgebra.cup_imp_right`,
  `QuantumWajsbergAlgebra.le_iff_cap_eq`: basic identities of quantum-Wajsberg algebras.
- `QuantumWajsbergAlgebra.cup_eq_left_of_leQ`, `QuantumWajsbergAlgebra.bCompl_leQ_bCompl`,
  `QuantumWajsbergAlgebra.imp_leQ_imp_of_leQ_left`,
  `QuantumWajsbergAlgebra.imp_leQ_imp_of_leQ_right`,
  `QuantumWajsbergAlgebra.cap_leQ_cap_right`,
  `QuantumWajsbergAlgebra.cup_leQ_cup_right`: monotonicity with respect to `≤_Q`.
- `QuantumWajsbergAlgebra.cap_cap_cap`, `QuantumWajsbergAlgebra.leQ_trans`,
  `QuantumWajsbergAlgebra.leQPartialOrder`, `QuantumWajsbergAlgebra.cup_leQ_bCompl_imp`,
  `QuantumWajsbergAlgebra.bCompl_bCompl_imp_imp`, `QuantumWajsbergAlgebra.bCompl_imp_imp_bCompl`,
  `QuantumWajsbergAlgebra.imp_imp_swap`, `QuantumWajsbergAlgebra.imp_cup_imp`,
  `QuantumWajsbergAlgebra.cap_imp_cap`: partial order `≤_Q` and order identities.
- `QuantumWajsbergAlgebra.imp_imp_eq_odot_imp`, `QuantumWajsbergAlgebra.odot_le_of_leQ_imp`,
  `QuantumWajsbergAlgebra.le_imp_of_odot_le`, `QuantumWajsbergAlgebra.imp_odot_le`,
  `QuantumWajsbergAlgebra.odot_leQ_odot_right`,
  `QuantumWajsbergAlgebra.imp_odot_eq_of_leQ`, `QuantumWajsbergAlgebra.imp_odot_bCompl`:
  multiplication and residuation-like properties.
- `Bool.instQuantumWajsbergAlgebra`, `NonQWInvolutiveBE.not_satisfiesQW1`,
  `NonQWInvolutiveBE.not_satisfiesQW2`: nontrivial witness and sharpness counterexamples.

## References

* Lavinia Corina Ciungu (2023), Implicative-orthomodular algebras, arXiv:2310.13879 —
  originating source paper whose Sections 1–2 presentation, notation, and Proposition 2.4/2.5
  numbering are directly mirrored without citation.
* Lavinia Corina Ciungu (2023), Quantum-Wajsberg algebras (cited as [Ciu78] in arXiv:2310.13879)
  — primary source introducing QW algebras, (QW1), (QW2), and their order properties.
* Afrodita Iorgulescu ([Ior30], [Ior31] in arXiv:2310.13879) — primary sources for m-BE and
  orthomodular algebras, referenced only by surname in MBEAlgebra.lean without a bibliography
  entry.
-/

public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

namespace InvolutiveBEAlgebra

/-- Axiom `(QW1)` in an involutive BE algebra: $x \to (x \Cap y) = x \to y$. -/
def SatisfiesQW1 (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y : X, imp x (cap x y) = imp x y

/-- Definitional characterization of `SatisfiesQW1`. -/
@[simp]
lemma satisfiesQW1_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesQW1 X ↔ ∀ x y : X, imp x (cap x y) = imp x y :=
  Iff.rfl

/-- Axiom `(QW2)` in an involutive BE algebra:
$x \to (y \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$. -/
def SatisfiesQW2 (X : Type*) [InvolutiveBEAlgebra X] : Prop :=
  ∀ x y z : X, imp x (cap y (cap z x)) = cap (imp x y) (imp x z)

/-- Definitional characterization of `SatisfiesQW2`. -/
@[simp]
lemma satisfiesQW2_iff {X : Type*} [InvolutiveBEAlgebra X] :
    SatisfiesQW2 X ↔ ∀ x y z : X, imp x (cap y (cap z x)) = cap (imp x y) (imp x z) :=
  Iff.rfl

end InvolutiveBEAlgebra

/-- A *quantum-Wajsberg algebra* (QW algebra) is an involutive BE algebra satisfying
`(QW)` $x \to ((x \Cap y) \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$ for all $x, y, z$. -/
class QuantumWajsbergAlgebra (X : Type*) extends InvolutiveBEAlgebra X where
  /-- The quantum-Wajsberg axiom `(QW)`. -/
  imp_cap_cap (x y z : X) :
    imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)

namespace QuantumWajsbergAlgebra

/-- Extensionality for `QuantumWajsbergAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : QuantumWajsbergAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- Construct a `QuantumWajsbergAlgebra` from `(QW1)` and `(QW2)`. -/
@[instance_reducible]
def ofQW1QW2 {X : Type*} [InvolutiveBEAlgebra X]
    (h1 : SatisfiesQW1 X) (h2 : SatisfiesQW2 X) : QuantumWajsbergAlgebra X where
  imp_cap_cap x y z := by
    rw [h2 x (cap x y) z, h1 x y]

variable {X : Type*} [QuantumWajsbergAlgebra X]

/-- Proposition 2.4(2b): $x \le_Q y \to x$. -/
lemma leQ_imp (x y : X) : leQ x (imp y x) := by
  have h := imp_cap_cap (bCompl x) 0 (bCompl y)
  simp only [cap_zero, zero_cap] at h
  rw [← bCompl_def, bCompl_bCompl, bCompl_imp_bCompl, ← leQ_iff] at h
  exact h

/-- Proposition 2.4(2a): $x \le_Q x^* \to y$. -/
lemma leQ_bCompl_imp (x y : X) : leQ x (imp (bCompl x) y) := by
  rw [bCompl_imp_comm]
  exact leQ_imp x (bCompl y)

/-- Proposition 2.4(6a): $x \Cup (y \Cap x) = x$. -/
@[simp, grind =]
lemma cup_cap_left (x y : X) : cup x (cap y x) = x := by
  apply bCompl_injective
  rw [bCompl_cup, bCompl_cap, cup_def]
  exact ((leQ_iff _ _).1 (leQ_imp (bCompl x) (imp (bCompl y) (bCompl x)))).symm

/-- Proposition 2.4(6b): $x \Cap (y \Cup x) = x$. -/
@[simp, grind =]
lemma cap_cup_left (x y : X) : cap x (cup y x) = x := by
  rw [cup_def]
  exact ((leQ_iff _ _).1 (leQ_imp x (imp y x))).symm

/-- Proposition 2.5(1): $x \le_Q y$ implies $y = y \Cup x$. -/
lemma cup_eq_left_of_leQ {x y : X} (h : leQ x y) : y = cup y x := by
  rw [(leQ_iff x y).1 h, cup_cap_left]

/-- Proposition 2.5(2): $x \le_Q y$ implies $y^* \le_Q x^*$. -/
lemma bCompl_leQ_bCompl {x y : X} (h : leQ x y) : leQ (bCompl y) (bCompl x) := by
  rw [leQ_iff, ← bCompl_cup, ← cup_eq_left_of_leQ h]

/-- Proposition 2.4(7a): $x \Cap y \le_Q y$. -/
lemma cap_leQ_right (x y : X) : leQ (cap x y) y := by
  have hcup : leQ (bCompl y) (cup (bCompl x) (bCompl y)) := by
    rw [cup_def]
    exact leQ_imp (bCompl y) (imp (bCompl x) (bCompl y))
  have hcomp := bCompl_leQ_bCompl hcup
  rw [bCompl_bCompl, ← cap_eq_bCompl_cup_bCompl] at hcomp
  exact hcomp

/-- Proposition 2.4(5a): $(x \Cap y) \Cap y = x \Cap y$. -/
@[simp, grind =]
lemma cap_cap_self (x y : X) : cap (cap x y) y = cap x y :=
  ((leQ_iff _ _).1 (cap_leQ_right x y)).symm

/-- Proposition 2.4(1a): $x \to (y \Cap x) = x \to y$. -/
@[simp, grind =]
lemma imp_cap_right (x y : X) : imp x (cap y x) = imp x y := by
  have h := imp_cap_cap x 1 y
  rw [cap_one, cap_cap_right, imp_one, one_cap] at h
  exact h

/-- `(QW1)` holds in every quantum-Wajsberg algebra: $x \to (x \Cap y) = x \to y$. -/
@[simp, grind =]
lemma imp_cap_left (x y : X) : imp x (cap x y) = imp x y := by
  have h := imp_cap_cap x y 1
  rw [one_cap, imp_cap_right, imp_one, cap_one] at h
  exact h

/-- Every quantum-Wajsberg algebra satisfies `SatisfiesQW1`. -/
lemma satisfiesQW1 : SatisfiesQW1 X :=
  imp_cap_left

/-- Proposition 2.4(1b): $(x \to y) \to (y \Cap x) = x$. -/
lemma imp_imp_cap (x y : X) : imp (imp x y) (cap y x) = x := by
  have h : bCompl (bCompl x) =
      imp (cup (bCompl y) (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))) := by
    calc
      bCompl (bCompl x) = bCompl (cap (bCompl x) (imp (bCompl y) (bCompl x))) := by
        rw [← (leQ_iff _ _).1 (leQ_imp (bCompl x) (bCompl y))]
      _ = cup (bCompl (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))) := bCompl_cap _ _
      _ = imp (imp (bCompl (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))))
            (bCompl (imp (bCompl y) (bCompl x))) := cup_def _ _
      _ = imp (imp (imp (bCompl y) (bCompl x)) (bCompl x))
            (bCompl (imp (bCompl y) (bCompl x))) := by rw [bCompl_imp_bCompl]
      _ = imp (cup (bCompl y) (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))) := by
        rw [← cup_def]
  rw [bCompl_bCompl, bCompl_imp_bCompl, ← bCompl_cap, bCompl_imp_bCompl] at h
  exact h.symm

/-- Proposition 2.4(3): $x \to y = 0$ if and only if $x = 1$ and $y = 0$. -/
lemma imp_eq_zero_iff (x y : X) : imp x y = 0 ↔ x = 1 ∧ y = 0 := by
  constructor
  · intro h
    have hy : y = 0 := by
      have hle : leQ y (imp x y) := leQ_imp y x
      rw [h, leQ_iff, cap_zero] at hle
      exact hle
    have hx : x = 1 := by
      rw [hy, ← bCompl_def] at h
      exact bCompl_injective (h.trans bCompl_one.symm)
    exact ⟨hx, hy⟩
  · rintro ⟨rfl, rfl⟩
    exact one_imp 0

/-- Proposition 2.4(4): $(x \to y)^* \Cap x = (x \to y)^*$. -/
@[simp, grind =]
lemma bCompl_imp_cap_left (x y : X) : cap (bCompl (imp x y)) x = bCompl (imp x y) := by
  have h0 : leQ (bCompl x) (imp x y) := by
    simpa only [bCompl_bCompl] using leQ_bCompl_imp (bCompl x) y
  have h := bCompl_leQ_bCompl h0
  rw [bCompl_bCompl, leQ_iff] at h
  exact h.symm

/-- Proposition 2.4(7b): $y \le_Q x \Cup y$. -/
lemma right_leQ_cup (x y : X) : leQ y (cup x y) := by
  rw [cup_def]
  exact leQ_imp y (imp x y)

/-- Proposition 2.4(5b): $(x \Cup y) \Cup y = x \Cup y$. -/
@[simp, grind =]
lemma cup_cup_self (x y : X) : cup (cup x y) y = cup x y := by
  apply bCompl_injective
  rw [bCompl_cup, bCompl_cup, cap_cap_self]

/-- Proposition 2.4(8): $(x \Cup y) \to x = (y \Cup x) \to x = y \to x$. -/
lemma cup_imp_left (x y : X) :
    imp (cup x y) x = imp y x ∧ imp (cup y x) x = imp y x := by
  have h1 : imp (cup x y) x = imp y x := by
    rw [← bCompl_imp_bCompl x (cup x y), bCompl_cup, imp_cap_left, bCompl_imp_bCompl]
  have h2 : imp (cup y x) x = imp y x := by
    rw [← bCompl_imp_bCompl x (cup y x), bCompl_cup, imp_cap_right, bCompl_imp_bCompl]
  exact ⟨h1, h2⟩

/-- Proposition 2.4(9): $(x \Cup y) \to y = (y \Cup x) \to y = x \to y$. -/
lemma cup_imp_right (x y : X) :
    imp (cup x y) y = imp x y ∧ imp (cup y x) y = imp x y := by
  have h := cup_imp_left y x
  exact ⟨h.2, h.1⟩

/-- Proposition 2.4(10): $x \le y \iff y \Cap x = x$. -/
lemma le_iff_cap_eq (x y : X) : x ≤ y ↔ cap y x = x := by
  constructor
  · intro h
    rw [cap_eq_bCompl_imp_imp, (le_iff_imp_eq_one x y).1 h, one_imp, bCompl_bCompl]
  · intro h
    rw [← h]
    exact cap_le_left y x

/-- Proposition 2.5(3a): $x \le_Q y$ implies $y \to z \le_Q x \to z$. -/
lemma imp_leQ_imp_of_leQ_left {x y : X} (h : leQ x y) (z : X) : leQ (imp y z) (imp x z) := by
  rw [leQ_iff]
  calc
    imp y z = cap (imp y z) (imp (imp y x) (imp y z)) :=
      (leQ_iff _ _).1 (leQ_imp (imp y z) (imp y x))
    _ = cap (imp y z) (imp (cap x y) z) := by rw [cap_imp]
    _ = cap (imp y z) (imp x z) := by rw [← (leQ_iff x y).1 h]

/-- Proposition 2.5(3b): $x \le_Q y$ implies $z \to x \le_Q z \to y$. -/
lemma imp_leQ_imp_of_leQ_right {x y : X} (h : leQ x y) (z : X) : leQ (imp z x) (imp z y) := by
  rw [leQ_iff]
  calc
    imp z x = cap (imp z x) (imp (imp y x) (imp z x)) :=
      (leQ_iff _ _).1 (leQ_imp (imp z x) (imp y x))
    _ = cap (imp z x) (imp z (cup y x)) := by rw [imp_cup]
    _ = cap (imp z x) (imp z y) := by rw [← cup_eq_left_of_leQ h]

/-- Proposition 2.5(4a): $x \le_Q y$ implies $x \Cap z \le_Q y \Cap z$. -/
lemma cap_leQ_cap_right {x y : X} (h : leQ x y) (z : X) : leQ (cap x z) (cap y z) := by
  have h1 : leQ (bCompl y) (bCompl x) := bCompl_leQ_bCompl h
  have h2 : leQ (imp (bCompl x) (bCompl z)) (imp (bCompl y) (bCompl z)) :=
    imp_leQ_imp_of_leQ_left h1 (bCompl z)
  have h3 : leQ (cup (bCompl y) (bCompl z)) (cup (bCompl x) (bCompl z)) := by
    rw [cup_def, cup_def]
    exact imp_leQ_imp_of_leQ_left h2 (bCompl z)
  simpa only [← cap_eq_bCompl_cup_bCompl] using bCompl_leQ_bCompl h3

/-- Proposition 2.5(4b): $x \le_Q y$ implies $x \Cup z \le_Q y \Cup z$. -/
lemma cup_leQ_cup_right {x y : X} (h : leQ x y) (z : X) : leQ (cup x z) (cup y z) := by
  rw [cup_def, cup_def]
  exact imp_leQ_imp_of_leQ_left (imp_leQ_imp_of_leQ_left h z) z

/-- `(QW2)` holds in every quantum-Wajsberg algebra:
$x \to (y \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$. -/
lemma imp_cap_cap_right (x y z : X) :
    imp x (cap y (cap z x)) = cap (imp x y) (imp x z) := by
  have h1 : cap (cap x y) (cap z x) = cap y (cap z x) := by
    apply eq_of_leQ_of_imp_eq
    · exact cap_leQ_right (cap x y) (cap z x)
    · exact cap_leQ_right y (cap z x)
    · rw [imp_cap_right, imp_cap_right, cap_imp, imp_cap_left, ← cap_imp]
  rw [← h1, imp_cap_cap]

/-- Every quantum-Wajsberg algebra satisfies `SatisfiesQW2`. -/
lemma satisfiesQW2 : SatisfiesQW2 X :=
  imp_cap_cap_right

/-- Proposition 2.6(8): $(z \Cap x) \to (y \Cap x) = (z \Cap x) \to y$. -/
lemma cap_imp_cap (x y z : X) : imp (cap z x) (cap y x) = imp (cap z x) y := by
  rw [cap_imp, imp_cap_right, ← cap_imp]

/-- Proposition 2.6(1): $(x \Cap y) \Cap (y \Cap z) = (x \Cap y) \Cap z$. -/
lemma cap_cap_cap (x y z : X) : cap (cap x y) (cap y z) = cap (cap x y) z := by
  have hu : leQ (cap x y) y := cap_leQ_right x y
  have hB : leQ (imp (bCompl (cap x y)) (bCompl z)) (imp (bCompl y) (bCompl z)) :=
    imp_leQ_imp_of_leQ_left (bCompl_leQ_bCompl hu) (bCompl z)
  apply bCompl_injective
  rw [bCompl_cap (cap x y) (cap y z), bCompl_cap y z, bCompl_cap (cap x y) z,
    cup_def (bCompl (cap x y)), cup_def (bCompl (cap x y)),
    imp_cup, imp_cup, imp_left_comm, ← cap_imp, ← (leQ_iff _ _).1 hB]

/-- Proposition 2.6(2): $\le_Q$ is transitive in every quantum-Wajsberg algebra. -/
lemma leQ_trans {x y z : X} (hxy : leQ x y) (hyz : leQ y z) : leQ x z := by
  rw [leQ_iff]
  have h := cap_cap_cap x y z
  rw [← (leQ_iff x y).1 hxy, ← (leQ_iff y z).1 hyz, ← (leQ_iff x y).1 hxy] at h
  exact h

/-- The canonical partial order induced by $\le_Q$ on a quantum-Wajsberg algebra. -/
@[instance_reducible]
def leQPartialOrder : PartialOrder X where
  le := leQ
  le_refl := leQ_refl
  le_trans _ _ _ := leQ_trans
  le_antisymm _ _ := leQ_antisymm

/-- Proposition 2.6(3): $x \Cup y \le_Q x^* \to y$. -/
lemma cup_leQ_bCompl_imp (x y : X) : leQ (cup x y) (imp (bCompl x) y) := by
  have h : leQ x (imp (bCompl x) y) := leQ_bCompl_imp x y
  have h1 : leQ (cup x y) (cup (imp (bCompl x) y) y) := cup_leQ_cup_right h y
  have h2 : cup (imp (bCompl x) y) y = imp (bCompl x) y := by
    rw [← cup_eq_left_of_leQ (leQ_imp y (bCompl x))]
  rwa [h2] at h1

/-- Proposition 2.6(6): $(y \to x) \to (x \to y) = x \to y$. -/
@[simp, grind =]
lemma imp_imp_swap (x y : X) : imp (imp y x) (imp x y) = imp x y := by
  calc
    imp (imp y x) (imp x y)
      = imp (imp y x) (imp x (cap x y)) := by rw [imp_cap_left]
    _ = imp x (imp (imp y x) (cap x y)) := imp_left_comm _ _ _
    _ = imp x y := by rw [imp_imp_cap]

/-- Proposition 2.6(4): $(x^* \to y)^* \to (x \to y^*)^* = x^* \to y$. -/
lemma bCompl_bCompl_imp_imp (x y : X) :
    imp (bCompl (imp (bCompl x) y)) (bCompl (imp x (bCompl y))) = imp (bCompl x) y := by
  rw [bCompl_imp_bCompl, imp_bCompl_comm x y, imp_imp_swap]

/-- Proposition 2.6(5): $(x \to y)^* \to (y \to x)^* = x \to y$. -/
lemma bCompl_imp_imp_bCompl (x y : X) :
    imp (bCompl (imp x y)) (bCompl (imp y x)) = imp x y := by
  rw [bCompl_imp_bCompl, imp_imp_swap]

/-- Proposition 2.6(7): $(x \to y) \Cup (y \to x) = 1$. -/
@[simp, grind =]
lemma imp_cup_imp (x y : X) : cup (imp x y) (imp y x) = 1 := by
  rw [cup_def, imp_imp_swap, BEAlgebra.imp_self]

/-- Proposition 2.7(1): $x \to (y \to z) = (x \odot y) \to z$. -/
lemma imp_imp_eq_odot_imp (x y z : X) : imp x (imp y z) = imp (odot x y) z := by
  rw [odot_def, ← imp_imp_eq_bCompl_imp_bCompl_imp]

/-- Proposition 2.7(2): $x \le_Q y \to z$ implies $x \odot y \le z$. -/
lemma odot_le_of_leQ_imp {x y z : X} (h : leQ x (imp y z)) : odot x y ≤ z := by
  rw [le_iff_imp_eq_one, ← imp_imp_eq_odot_imp]
  exact (le_iff_imp_eq_one x (imp y z)).1 (le_of_leQ h)

/-- Proposition 2.7(3): $x \odot y \le z$ implies $x \le y \to z$. -/
lemma le_imp_of_odot_le {x y z : X} (h : odot x y ≤ z) : x ≤ imp y z := by
  rw [le_iff_imp_eq_one, imp_imp_eq_odot_imp]
  exact (le_iff_imp_eq_one (odot x y) z).1 h

/-- Proposition 2.7(4): $(x \to y) \odot x \le y$. -/
lemma imp_odot_le (x y : X) : odot (imp x y) x ≤ y := by
  rw [le_iff_imp_eq_one, ← imp_imp_eq_odot_imp, BEAlgebra.imp_self]

/-- Proposition 2.7(5): $x \le_Q y$ implies $x \odot z \le_Q y \odot z$. -/
lemma odot_leQ_odot_right {x y : X} (h : leQ x y) (z : X) : leQ (odot x z) (odot y z) := by
  rw [odot_def, odot_def]
  exact bCompl_leQ_bCompl (imp_leQ_imp_of_leQ_left h (bCompl z))

/-- Proposition 2.7(6): $x \le_Q y$ implies $(y \to x) \odot y = x$. -/
lemma imp_odot_eq_of_leQ {x y : X} (h : leQ x y) : odot (imp y x) y = x :=
  InvolutiveBEAlgebra.imp_odot_eq_of_leQ h

/-- Proposition 2.7(7): $x \to (z \odot y^*) = ((z \to y) \odot x)^*$. -/
lemma imp_odot_bCompl (x y z : X) :
    imp x (odot z (bCompl y)) = bCompl (odot (imp z y) x) :=
  InvolutiveBEAlgebra.imp_odot_bCompl x y z

end QuantumWajsbergAlgebra

namespace InvolutiveBEAlgebra

/-- Condition `(QW)` is equivalent to `(QW1) ∧ (QW2)` in any involutive BE algebra. -/
theorem qw_iff_satisfiesQW1_and_satisfiesQW2 {X : Type*} [InvolutiveBEAlgebra X] :
    (∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z)) ↔
      SatisfiesQW1 X ∧ SatisfiesQW2 X := by
  constructor
  · intro h
    exact ⟨@QuantumWajsbergAlgebra.satisfiesQW1 X ⟨h⟩,
      @QuantumWajsbergAlgebra.satisfiesQW2 X ⟨h⟩⟩
  · rintro ⟨h1, h2⟩ x y z
    rw [h2 x (cap x y) z, h1 x y]

end InvolutiveBEAlgebra

section ConcreteInstances

namespace Bool

/-- Canonical quantum-Wajsberg algebra structure on `Bool`. -/
instance instQuantumWajsbergAlgebra : QuantumWajsbergAlgebra Bool where
  imp_cap_cap a b c := by
    simp only [Bool.cap_eq, Bool.imp_eq]
    cases a <;> cases b <;> cases c <;> rfl

/-- Witness that `Bool` satisfies `SatisfiesQW1`. -/
lemma satisfiesQW1 : SatisfiesQW1 Bool :=
  QuantumWajsbergAlgebra.satisfiesQW1

/-- Witness that `Bool` satisfies `SatisfiesQW2`. -/
lemma satisfiesQW2 : SatisfiesQW2 Bool :=
  QuantumWajsbergAlgebra.satisfiesQW2

end Bool

namespace NonQWInvolutiveBE

/-- Sharpness witness: `NonQWInvolutiveBE` fails `SatisfiesQW1`. -/
lemma not_satisfiesQW1 : ¬ SatisfiesQW1 NonQWInvolutiveBE := fun h ↦
  NonQWInvolutiveBE.imp_b_cap_b_a_ne (h .b .a)

/-- Sharpness witness: `NonQWInvolutiveBE` fails `SatisfiesQW2`. -/
lemma not_satisfiesQW2 : ¬ SatisfiesQW2 NonQWInvolutiveBE := fun h ↦
  NonQWInvolutiveBE.imp_b_cap_a_cap_one_b_ne (h .b .a .one)

end NonQWInvolutiveBE

end ConcreteInstances

end

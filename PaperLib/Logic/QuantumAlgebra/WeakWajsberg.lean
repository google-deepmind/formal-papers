module

public import PaperLib.Logic.QuantumAlgebra.QuantumWajsberg

/-!
# Pre-Wajsberg, Implicative-Orthomodular, and Meta-Wajsberg Algebras

This module extends the theory of involutive BE algebras and quantum-Wajsberg algebras
(`QuantumWajsberg`) with the three principal generalizations introduced by Ciungu: pre-Wajsberg
algebras (`PreWajsbergAlgebra`, satisfying `(QW₁)`), implicative-orthomodular algebras
(`ImplicativeOrthomodularAlgebra`, satisfying `(QW₂)`), and meta-Wajsberg algebras
(`MetaWajsbergAlgebra`, satisfying `(QW₃)`).

It establishes:
- Remaining general identities of involutive BE algebras (`bCompl_imp_bCompl_imp_self`,
  `bCompl_cap_cap`, `bCompl_cap_imp_bCompl_imp`).
- Equivalence of `(QW₃)` with `(QW₃')` (`InvolutiveBEAlgebra.isMetaWajsberg_iff_cup`) and the
  inclusion of pre-Wajsberg algebras (and quantum-Wajsberg algebras) in meta-Wajsberg algebras.
- The equivalence of `(IOM)`, `(IOM')`, `(IOM'')`, and `(QW₂)` on arbitrary involutive BE algebras,
  together with order-monotonicity and absorption consequences under `(IOM)`.
- The intersection characterizations $\mathbf{QW} = \mathbf{preW} \cap \mathbf{IOM} =
  \mathbf{metaW} \cap \mathbf{IOM}$ and $\mathbf{preW} \subseteq \mathbf{metaW}$, plus
  nontrivial witnesses on `Bool` and separation witnesses.

## Main declarations

- `InvolutiveBEAlgebra.bCompl_imp_bCompl_imp_self`, `InvolutiveBEAlgebra.bCompl_cap_cap`,
  `InvolutiveBEAlgebra.bCompl_cap_imp_bCompl_imp`: further identities in involutive BE algebras.
- `InvolutiveBEAlgebra.IsMetaWajsberg`, `InvolutiveBEAlgebra.IsIOM`,
  `InvolutiveBEAlgebra.IsIOM'`, `InvolutiveBEAlgebra.IsIOM''`: axiom predicates on involutive BE
  algebras.
- `PreWajsbergAlgebra`, `ImplicativeOrthomodularAlgebra`, `MetaWajsbergAlgebra`: bundled
  typeclasses for `(QW₁)`, `(QW₂)`, and `(QW₃)` algebras with `@[ext]` lemmas.
- `InvolutiveBEAlgebra.isIOM_tfae`, `InvolutiveBEAlgebra.satisfiesQW2_iff_isIOM`,
  `InvolutiveBEAlgebra.satisfiesQW1_of_isMetaWajsberg_of_satisfiesQW2`,
  `QuantumWajsbergAlgebra.ofMetaWajsbergOfQW2`,
  `QuantumWajsbergAlgebra.ofMetaWajsbergOfIOM`, `InvolutiveBEAlgebra.qw_tfae_weak`: structural
  characterizations and class intersections.
- `Bool.instPreWajsbergAlgebra`, `Bool.instImplicativeOrthomodularAlgebra`,
  `Bool.instMetaWajsbergAlgebra`, `IOMNotPreW`, `MetaWNotPreW`: canonical two-element Boolean
  witnesses and finite separation models.

## References

* Lavinia Corina Ciungu (2024), Implicative-orthomodular lattices, arXiv:2401.12845 —
  originating paper whose preliminary framework, axiom labels, m-BE packaging, and separation
  witnesses were extracted into these three modules without citation.
-/

@[expose] public section

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra

section InvolutiveBEIdentities

namespace InvolutiveBEAlgebra

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- $(x \to (x \to y)^*)^* = y \Cap x$ in any involutive BE algebra. -/
lemma bCompl_imp_bCompl_imp_self (x y : X) :
    bCompl (imp x (bCompl (imp x y))) = cap y x := by
  rw [imp_bCompl_comm x (imp x y), ← cap_eq_bCompl_imp_imp]

/-- $(x \Cap (y \Cap z))^* = ((z \to x) \Cap (z \to y)) \to z^*$ in any involutive BE algebra. -/
lemma bCompl_cap_cap (x y z : X) :
    bCompl (cap x (cap y z)) = imp (cap (imp z x) (imp z y)) (bCompl z) := by
  rw [cap_imp]
  have h1 : imp (imp z y) (bCompl z) = bCompl (cap y z) := by
    rw [← bCompl_imp_bCompl y z, ← cup_def (bCompl y) (bCompl z), ← bCompl_cap]
  have h2 : imp (imp z y) (imp z x) = imp (bCompl x) (bCompl (cap y z)) := by
    rw [← bCompl_imp_bCompl y z, ← bCompl_imp_bCompl x z,
      imp_left_comm (imp (bCompl y) (bCompl z)),
      ← cup_def (bCompl y) (bCompl z), ← bCompl_cap]
  rw [h1, h2, ← cup_def (bCompl x) (bCompl (cap y z)), ← bCompl_cap]

/-- $(x \Cap y)^* \to (y \to x)^* = y \Cup (y \to x)^*$ in any involutive BE algebra. -/
lemma bCompl_cap_imp_bCompl_imp (x y : X) :
    imp (bCompl (cap x y)) (bCompl (imp y x)) = cup y (bCompl (imp y x)) := by
  rw [cap_eq_bCompl_imp_imp, bCompl_bCompl, ← imp_bCompl_comm y (imp y x), cup_def]

end InvolutiveBEAlgebra

end InvolutiveBEIdentities

section AxiomPredicates

namespace InvolutiveBEAlgebra

variable (X : Type*) [InvolutiveBEAlgebra X]

/-- Axiom `(QW₃)` in an involutive BE algebra: $(x \Cap y) \to (y \Cap x) = 1$. -/
def IsMetaWajsberg : Prop :=
  ∀ x y : X, imp (cap x y) (cap y x) = 1

/-- Axiom `(IOM)` in an involutive BE algebra: $x \Cap (y \to x) = x$. -/
def IsIOM : Prop :=
  ∀ x y : X, cap x (imp y x) = x

/-- Axiom `(IOM')` in an involutive BE algebra: $x \Cap (x^* \to y) = x$. -/
def IsIOM' : Prop :=
  ∀ x y : X, cap x (imp (bCompl x) y) = x

/-- Axiom `(IOM'')` in an involutive BE algebra: $x \Cup (x \to y)^* = x$. -/
def IsIOM'' : Prop :=
  ∀ x y : X, cup x (bCompl (imp x y)) = x

variable {X}

/-- Definitional equality unfolding `InvolutiveBEAlgebra.IsMetaWajsberg`. -/
lemma isMetaWajsberg_def :
    IsMetaWajsberg X = ∀ x y : X, imp (cap x y) (cap y x) = 1 :=
  rfl

lemma isMetaWajsberg_iff :
    IsMetaWajsberg X ↔ ∀ x y : X, imp (cap x y) (cap y x) = 1 :=
  Iff.rfl

/-- Definitional equality unfolding `InvolutiveBEAlgebra.IsIOM`. -/
lemma isIOM_def : IsIOM X = ∀ x y : X, cap x (imp y x) = x :=
  rfl

lemma isIOM_iff : IsIOM X ↔ ∀ x y : X, cap x (imp y x) = x :=
  Iff.rfl

/-- Definitional equality unfolding `InvolutiveBEAlgebra.IsIOM'`. -/
lemma isIOM'_def : IsIOM' X = ∀ x y : X, cap x (imp (bCompl x) y) = x :=
  rfl

lemma isIOM'_iff : IsIOM' X ↔ ∀ x y : X, cap x (imp (bCompl x) y) = x :=
  Iff.rfl

/-- Definitional equality unfolding `InvolutiveBEAlgebra.IsIOM''`. -/
lemma isIOM''_def : IsIOM'' X = ∀ x y : X, cup x (bCompl (imp x y)) = x :=
  rfl

lemma isIOM''_iff : IsIOM'' X ↔ ∀ x y : X, cup x (bCompl (imp x y)) = x :=
  Iff.rfl

/-- `(QW₃)` is equivalent to `(QW₃')`: $(x \Cup y) \to (y \Cup x) = 1$. -/
theorem isMetaWajsberg_iff_cup :
    IsMetaWajsberg X ↔ ∀ x y : X, imp (cup x y) (cup y x) = 1 := by
  constructor
  · intro h x y
    rw [← bCompl_imp_bCompl (cup y x) (cup x y), bCompl_cup, bCompl_cup]
    exact h (bCompl y) (bCompl x)
  · intro h x y
    rw [← bCompl_imp_bCompl (cap y x) (cap x y), bCompl_cap, bCompl_cap]
    exact h (bCompl y) (bCompl x)

/-- Every `(QW₁)` (pre-Wajsberg) algebra satisfies `(QW₃)` (is meta-Wajsberg). -/
theorem isMetaWajsberg_of_satisfiesQW1 (h : SatisfiesQW1 X) : IsMetaWajsberg X := by
  have hqw := satisfiesQW1_iff.1 h
  intro x y
  rw [cap_imp, hqw y x, BEAlgebra.imp_self]

/-- Equivalence of `(IOM)` and `(IOM')` in any involutive BE algebra. -/
theorem isIOM_iff_isIOM' : IsIOM X ↔ IsIOM' X := by
  constructor
  · intro h x y
    rw [bCompl_imp_comm]
    exact h x (bCompl y)
  · intro h x y
    have h' := isIOM'_iff.1 h
    rw [← bCompl_bCompl y, bCompl_imp_comm]
    exact h' x (bCompl y)

/-- Equivalence of `(IOM')` and `(IOM'')` in any involutive BE algebra. -/
theorem isIOM'_iff_isIOM'' : IsIOM' X ↔ IsIOM'' X := by
  constructor
  · intro h x y
    have hx := congrArg bCompl (h (bCompl x) y)
    simpa only [bCompl_cap, bCompl_bCompl] using hx
  · intro h x y
    have hx := congrArg bCompl (h (bCompl x) y)
    simpa only [bCompl_cup, bCompl_bCompl] using hx

/-- Equivalence of `(IOM)` and `(IOM'')` in any involutive BE algebra. -/
theorem isIOM_iff_isIOM'' : IsIOM X ↔ IsIOM'' X :=
  isIOM_iff_isIOM'.trans isIOM'_iff_isIOM''

/-- The three axioms `(IOM)`, `(IOM')`, and `(IOM'')` are equivalent in every involutive BE
algebra. -/
theorem isIOM_tfae : List.TFAE [IsIOM X, IsIOM' X, IsIOM'' X] := by
  tfae_have 1 ↔ 2 := isIOM_iff_isIOM'
  tfae_have 2 ↔ 3 := isIOM'_iff_isIOM''
  tfae_finish

end InvolutiveBEAlgebra

end AxiomPredicates

section IOMCalculus

namespace InvolutiveBEAlgebra

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- Under `(IOM)`, $x \Cap (y \Cup x) = x$. -/
lemma cap_cup_left_of_isIOM (h : IsIOM X) (x y : X) : cap x (cup y x) = x := by
  rw [cup_def]
  exact h x (imp y x)

/-- Under `(IOM)`, $x \Cup (y \Cap x) = x$. -/
lemma cup_cap_left_of_isIOM (h : IsIOM X) (x y : X) : cup x (cap y x) = x := by
  apply bCompl_injective
  rw [bCompl_cup, bCompl_cap]
  exact cap_cup_left_of_isIOM h (bCompl x) (bCompl y)

/-- Under `(IOM)`, $x \le_Q y$ implies $y \Cup x = y$ and $y^* \le_Q x^*$. -/
lemma cup_eq_and_bCompl_leQ_of_leQ_of_isIOM (h : IsIOM X) {x y : X} (hxy : leQ x y) :
    y = cup y x ∧ leQ (bCompl y) (bCompl x) := by
  have hy : y = cup y x := by
    rw [(leQ_iff x y).1 hxy, cup_cap_left_of_isIOM h]
  refine ⟨hy, ?_⟩
  rw [leQ_iff, ← bCompl_cup, ← hy]

/-- Under `(IOM)`, $x \le_Q y$ implies $y \to z \le_Q x \to z$ and $z \to x \le_Q z \to y$. -/
lemma imp_leQ_imp_of_leQ_of_isIOM (h : IsIOM X) {x y : X} (hxy : leQ x y) (z : X) :
    leQ (imp y z) (imp x z) ∧ leQ (imp z x) (imp z y) := by
  have h' : IsIOM' X := isIOM_iff_isIOM'.1 h
  refine ⟨?_, ?_⟩
  · rw [leQ_iff]
    calc
      imp y z = cap (imp y z) (imp (bCompl (imp y z)) (bCompl (imp y x))) :=
        (h' (imp y z) (bCompl (imp y x))).symm
      _ = cap (imp y z) (imp (imp y x) (imp y z)) := by rw [bCompl_imp_bCompl]
      _ = cap (imp y z) (imp (cap x y) z) := by rw [cap_imp]
      _ = cap (imp y z) (imp x z) := by rw [← (leQ_iff x y).1 hxy]
  · have hy : y = cup y x := (cup_eq_and_bCompl_leQ_of_leQ_of_isIOM h hxy).1
    rw [leQ_iff]
    calc
      imp z x = cap (imp z x) (imp (bCompl (imp z x)) (bCompl (imp y x))) :=
        (h' (imp z x) (bCompl (imp y x))).symm
      _ = cap (imp z x) (imp (imp y x) (imp z x)) := by rw [bCompl_imp_bCompl]
      _ = cap (imp z x) (imp z (cup y x)) := by rw [imp_cup]
      _ = cap (imp z x) (imp z y) := by rw [← hy]

/-- Under `(IOM)`, $x \le_Q y$ implies $x \Cap z \le_Q y \Cap z$ and $x \Cup z \le_Q y \Cup z$. -/
lemma cap_and_cup_leQ_of_leQ_of_isIOM (h : IsIOM X) {x y : X} (hxy : leQ x y) (z : X) :
    leQ (cap x z) (cap y z) ∧ leQ (cup x z) (cup y z) := by
  have hcomp : leQ (bCompl y) (bCompl x) := (cup_eq_and_bCompl_leQ_of_leQ_of_isIOM h hxy).2
  have himp1 : leQ (imp (bCompl x) (bCompl z)) (imp (bCompl y) (bCompl z)) :=
    (imp_leQ_imp_of_leQ_of_isIOM h hcomp (bCompl z)).1
  have himp2 : leQ (imp (imp (bCompl y) (bCompl z)) (bCompl z))
      (imp (imp (bCompl x) (bCompl z)) (bCompl z)) :=
    (imp_leQ_imp_of_leQ_of_isIOM h himp1 (bCompl z)).1
  have hcap : leQ (cap x z) (cap y z) := by
    have hc := (cup_eq_and_bCompl_leQ_of_leQ_of_isIOM h himp2).2
    simpa only [← cup_def, ← cap_eq_bCompl_cup_bCompl] using hc
  have himp3 : leQ (imp y z) (imp x z) := (imp_leQ_imp_of_leQ_of_isIOM h hxy z).1
  have hcup : leQ (cup x z) (cup y z) := by
    rw [cup_def, cup_def]
    exact (imp_leQ_imp_of_leQ_of_isIOM h himp3 z).1
  exact ⟨hcap, hcup⟩

/-- Under `(IOM)`, $(x \Cup y) \to (x \to y)^* = y^*$. -/
lemma cup_imp_bCompl_imp_of_isIOM (h : IsIOM X) (x y : X) :
    imp (cup x y) (bCompl (imp x y)) = bCompl y := by
  have hy := congrArg bCompl (h y x)
  rw [cap_def, bCompl_bCompl, bCompl_imp_bCompl, ← cup_def] at hy
  exact hy

/-- Under `(IOM)`, $x \Cap ((y \to x) \Cap (z \to x)) = x$. -/
lemma cap_cap_imp_of_isIOM (h : IsIOM X) (x y z : X) :
    cap x (cap (imp y x) (imp z x)) = x := by
  have hxy : leQ x (imp y x) := (leQ_iff _ _).2 (h x y).symm
  have hxz : leQ x (imp z x) := (leQ_iff _ _).2 (h x z).symm
  have hle : leQ (cap x (imp z x)) (cap (imp y x) (imp z x)) :=
    (cap_and_cup_leQ_of_leQ_of_isIOM h hxy (imp z x)).1
  rw [← (leQ_iff x (imp z x)).1 hxz] at hle
  exact ((leQ_iff _ _).1 hle).symm

/-- Under `(IOM)`, $x \Cup ((y^* \to x^*)^* \Cup (z^* \to x^*)^*) = x$. -/
lemma cup_cup_bCompl_imp_of_isIOM (h : IsIOM X) (x y z : X) :
    cup x (cup (bCompl (imp (bCompl y) (bCompl x))) (bCompl (imp (bCompl z) (bCompl x)))) = x := by
  have h3 := congrArg bCompl (cap_cap_imp_of_isIOM h (bCompl x) (bCompl y) (bCompl z))
  simpa only [bCompl_cap, bCompl_bCompl] using h3

/-- Under `(IOM)`, $(x \to y) \to (y \Cap x) = x$. -/
lemma imp_imp_cap_of_isIOM (h : IsIOM X) (x y : X) :
    imp (imp x y) (cap y x) = x := by
  have hx : bCompl (bCompl x) =
      imp (imp (bCompl (bCompl x)) (bCompl (bCompl y)))
        (cap (bCompl (bCompl y)) (bCompl (bCompl x))) := by
    calc
      bCompl (bCompl x) = bCompl (cap (bCompl x) (imp (bCompl y) (bCompl x))) := by
        rw [h (bCompl x) (bCompl y)]
      _ = imp (imp (bCompl (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))))
            (bCompl (imp (bCompl y) (bCompl x))) := by
        rw [cap_def, bCompl_bCompl]
      _ = imp (imp (imp (bCompl y) (bCompl x)) (bCompl x))
            (bCompl (imp (bCompl y) (bCompl x))) := by
        rw [bCompl_imp_bCompl]
      _ = imp (cup (bCompl y) (bCompl x)) (bCompl (imp (bCompl y) (bCompl x))) := by
        rw [← cup_def]
      _ = imp (imp (bCompl y) (bCompl x)) (bCompl (cup (bCompl y) (bCompl x))) :=
        imp_bCompl_comm _ _
      _ = imp (imp (bCompl (bCompl x)) (bCompl (bCompl y)))
            (cap (bCompl (bCompl y)) (bCompl (bCompl x))) := by
        rw [bCompl_cup, bCompl_bCompl, bCompl_bCompl, bCompl_imp_bCompl]
  simpa only [bCompl_bCompl] using hx.symm

/-- `(IOM)` implies `(QW₂)` in any involutive BE algebra. -/
theorem satisfiesQW2_of_isIOM (h : IsIOM X) : SatisfiesQW2 X := by
  rw [satisfiesQW2_iff]
  intro x y z
  let W : X := cup (bCompl (imp (bCompl y) (bCompl x))) (bCompl (imp (bCompl z) (bCompl x)))
  have hW : cup x W = x := cup_cup_bCompl_imp_of_isIOM h x y z
  have haux : cap y (cap z x) = bCompl (imp x W) := by
    calc
      cap y (cap z x) = bCompl (cup (bCompl y) (cup (bCompl z) (bCompl x))) := by
        rw [cap_eq_bCompl_cup_bCompl, bCompl_cap]
      _ = bCompl (cup (bCompl y) (imp x (bCompl (imp (bCompl z) (bCompl x))))) := by
        rw [cup_def (bCompl z) (bCompl x), imp_bCompl_comm _ x]
      _ = bCompl (imp x W) := by
        rw [← imp_odot_cup]
  calc
    imp x (cap y (cap z x)) = imp x (bCompl (imp x W)) := by rw [haux]
    _ = imp (cup x W) (bCompl (imp x W)) := by rw [hW]
    _ = bCompl W := cup_imp_bCompl_imp_of_isIOM h x W
    _ = cap (imp x y) (imp x z) := by
      simp only [W]
      rw [← cap_eq_bCompl_cup_bCompl, bCompl_imp_bCompl, bCompl_imp_bCompl]

/-- `(QW₂)` implies `(IOM')` in any involutive BE algebra. -/
theorem isIOM'_of_satisfiesQW2 (h : SatisfiesQW2 X) : IsIOM' X := by
  have h2 := satisfiesQW2_iff.1 h
  intro x y
  have hx := h2 (bCompl x) 0 y
  simp only [zero_cap] at hx
  rw [← bCompl_def, bCompl_bCompl] at hx
  exact hx.symm

/-- Axiom `(QW₂)` is equivalent to `(IOM)` in every involutive BE algebra. -/
theorem satisfiesQW2_iff_isIOM : SatisfiesQW2 X ↔ IsIOM X :=
  ⟨fun h ↦ isIOM_iff_isIOM'.2 (isIOM'_of_satisfiesQW2 h), satisfiesQW2_of_isIOM⟩

/-- Under `(QW₂)`, $x \to (y \Cap x) = x \to y$. -/
lemma imp_cap_right_of_satisfiesQW2 (h : SatisfiesQW2 X) (x y : X) :
    imp x (cap y x) = imp x y := by
  have h2 := satisfiesQW2_iff.1 h
  have hx := h2 x 1 y
  simp only [one_cap, imp_one] at hx
  exact hx

/-- Under `(QW₂)`, $x \Cap y \le_Q y$. -/
lemma cap_leQ_right_of_satisfiesQW2 (h : SatisfiesQW2 X) (x y : X) : leQ (cap x y) y := by
  have hiom : IsIOM X := satisfiesQW2_iff_isIOM.1 h
  have hcup : leQ (bCompl y) (cup (bCompl x) (bCompl y)) := by
    rw [cup_def]
    exact (leQ_iff _ _).2 (hiom (bCompl y) (imp (bCompl x) (bCompl y))).symm
  have hcomp := (cup_eq_and_bCompl_leQ_of_leQ_of_isIOM hiom hcup).2
  rw [bCompl_bCompl, ← cap_eq_bCompl_cup_bCompl] at hcomp
  exact hcomp

/-- `(QW₂)` and `(QW₃)` together imply `(QW₁)` in any involutive BE algebra. -/
theorem satisfiesQW1_of_isMetaWajsberg_of_satisfiesQW2
    (hm : IsMetaWajsberg X) (h2 : SatisfiesQW2 X) : SatisfiesQW1 X := by
  rw [satisfiesQW1_iff]
  intro x y
  have hiom : IsIOM X := satisfiesQW2_iff_isIOM.1 h2
  have hm' := isMetaWajsberg_iff.1 hm
  have hle : leQ (cap x y) y := cap_leQ_right_of_satisfiesQW2 h2 x y
  have hleImp : leQ (imp x (cap x y)) (imp x y) :=
    (imp_leQ_imp_of_leQ_of_isIOM hiom hle x).2
  have hcap : cap (cap x y) (cap y x) = cap y x := by
    rw [cap_eq_bCompl_imp_imp, hm' y x, one_imp, bCompl_bCompl]
  have hqw := (satisfiesQW2_iff.1 h2) x (cap x y) y
  rw [hcap, imp_cap_right_of_satisfiesQW2 h2] at hqw
  exact ((leQ_iff _ _).1 hleImp).trans hqw.symm

end InvolutiveBEAlgebra

end IOMCalculus

section WeakClasses

/-- A *pre-Wajsberg algebra* (`preW` algebra) is an involutive BE algebra satisfying
`(QW₁)`: $x \to (x \Cap y) = x \to y$. -/
class PreWajsbergAlgebra (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Axiom `(QW₁)`: $x \to (x \Cap y) = x \to y$. -/
  imp_cap_left (x y : X) : imp x (cap x y) = imp x y

/-- An *implicative-orthomodular algebra* (`IOM` algebra) is an involutive BE algebra satisfying
`(QW₂)`: $x \to (y \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$. -/
class ImplicativeOrthomodularAlgebra (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Axiom `(QW₂)`: $x \to (y \Cap (z \Cap x)) = (x \to y) \Cap (x \to z)$. -/
  imp_cap_cap_right (x y z : X) : imp x (cap y (cap z x)) = cap (imp x y) (imp x z)

/-- A *meta-Wajsberg algebra* (`metaW` algebra) is an involutive BE algebra satisfying
`(QW₃)`: $(x \Cap y) \to (y \Cap x) = 1$. -/
class MetaWajsbergAlgebra (X : Type*) extends InvolutiveBEAlgebra X where
  /-- Axiom `(QW₃)`: $(x \Cap y) \to (y \Cap x) = 1$. -/
  cap_imp_cap_eq_one (x y : X) : imp (cap x y) (cap y x) = 1

namespace PreWajsbergAlgebra

/-- Extensionality for `PreWajsbergAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : PreWajsbergAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- Every `PreWajsbergAlgebra` satisfies `SatisfiesQW1`. -/
lemma satisfiesQW1 {X : Type*} [PreWajsbergAlgebra X] : SatisfiesQW1 X :=
  satisfiesQW1_iff.2 imp_cap_left

/-- Every pre-Wajsberg algebra is a meta-Wajsberg algebra. -/
@[instance_reducible]
def toMetaWajsbergAlgebra {X : Type*} (A : PreWajsbergAlgebra X) : MetaWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  cap_imp_cap_eq_one :=
    @isMetaWajsberg_of_satisfiesQW1 X A.toInvolutiveBEAlgebra
      ((@satisfiesQW1_iff X A.toInvolutiveBEAlgebra).2 A.imp_cap_left)

end PreWajsbergAlgebra

namespace ImplicativeOrthomodularAlgebra

/-- Extensionality for `ImplicativeOrthomodularAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : ImplicativeOrthomodularAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- Every `ImplicativeOrthomodularAlgebra` satisfies `SatisfiesQW2`. -/
lemma satisfiesQW2 {X : Type*} [ImplicativeOrthomodularAlgebra X] : SatisfiesQW2 X :=
  satisfiesQW2_iff.2 imp_cap_cap_right

/-- Every `ImplicativeOrthomodularAlgebra` satisfies `(IOM)`. -/
lemma isIOM {X : Type*} [ImplicativeOrthomodularAlgebra X] : IsIOM X :=
  satisfiesQW2_iff_isIOM.1 satisfiesQW2

/-- Every `ImplicativeOrthomodularAlgebra` satisfies `(IOM')`. -/
lemma isIOM' {X : Type*} [ImplicativeOrthomodularAlgebra X] : IsIOM' X :=
  isIOM_iff_isIOM'.1 isIOM

/-- Every `ImplicativeOrthomodularAlgebra` satisfies `(IOM'')`. -/
lemma isIOM'' {X : Type*} [ImplicativeOrthomodularAlgebra X] : IsIOM'' X :=
  isIOM_iff_isIOM''.1 isIOM

end ImplicativeOrthomodularAlgebra

namespace MetaWajsbergAlgebra

/-- Extensionality for `MetaWajsbergAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : MetaWajsbergAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (himp : ∀ x y : X, @imp X A.toBEAlgebra x y = @imp X B.toBEAlgebra x y) : A = B := by
  cases A; cases B; congr; exact InvolutiveBEAlgebra.ext h1 h0 himp

/-- Every `MetaWajsbergAlgebra` satisfies `IsMetaWajsberg`. -/
lemma isMetaWajsberg {X : Type*} [MetaWajsbergAlgebra X] : IsMetaWajsberg X :=
  cap_imp_cap_eq_one

end MetaWajsbergAlgebra

namespace QuantumWajsbergAlgebra

/-- Every quantum-Wajsberg algebra is a pre-Wajsberg algebra. -/
@[instance_reducible]
def toPreWajsbergAlgebra {X : Type*} (A : QuantumWajsbergAlgebra X) : PreWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  imp_cap_left := (@satisfiesQW1_iff X A.toInvolutiveBEAlgebra).1 (@satisfiesQW1 X A)

/-- Every quantum-Wajsberg algebra is an implicative-orthomodular algebra. -/
@[instance_reducible]
def toImplicativeOrthomodularAlgebra {X : Type*} (A : QuantumWajsbergAlgebra X) :
    ImplicativeOrthomodularAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  imp_cap_cap_right := (@satisfiesQW2_iff X A.toInvolutiveBEAlgebra).1 (@satisfiesQW2 X A)

/-- Every quantum-Wajsberg algebra satisfies `(QW₃)` (`IsMetaWajsberg`). -/
theorem isMetaWajsberg {X : Type*} [QuantumWajsbergAlgebra X] : IsMetaWajsberg X :=
  isMetaWajsberg_of_satisfiesQW1 satisfiesQW1

/-- Every quantum-Wajsberg algebra is a meta-Wajsberg algebra. -/
@[instance_reducible]
def toMetaWajsbergAlgebra {X : Type*} (A : QuantumWajsbergAlgebra X) : MetaWajsbergAlgebra X where
  toInvolutiveBEAlgebra := A.toInvolutiveBEAlgebra
  cap_imp_cap_eq_one := @isMetaWajsberg X A

/-- A meta-Wajsberg algebra satisfying `(QW₂)` is a quantum-Wajsberg algebra. -/
@[instance_reducible]
def ofMetaWajsbergOfQW2 {X : Type*} (A : MetaWajsbergAlgebra X)
    (h2 : @SatisfiesQW2 X A.toInvolutiveBEAlgebra) : QuantumWajsbergAlgebra X :=
  @ofQW1QW2 X A.toInvolutiveBEAlgebra
    (@satisfiesQW1_of_isMetaWajsberg_of_satisfiesQW2 X A.toInvolutiveBEAlgebra
      A.cap_imp_cap_eq_one h2) h2

/-- A meta-Wajsberg algebra satisfying `(IOM)` is a quantum-Wajsberg algebra. -/
@[instance_reducible]
def ofMetaWajsbergOfIOM {X : Type*} (A : MetaWajsbergAlgebra X)
    (hiom : @IsIOM X A.toInvolutiveBEAlgebra) : QuantumWajsbergAlgebra X :=
  ofMetaWajsbergOfQW2 A (@satisfiesQW2_of_isIOM X A.toInvolutiveBEAlgebra hiom)

end QuantumWajsbergAlgebra

namespace InvolutiveBEAlgebra

/-- Characterization $\mathbf{QW} = \mathbf{preW} \cap \mathbf{IOM} = \mathbf{metaW} \cap
\mathbf{IOM}$ in any involutive BE algebra. -/
theorem qw_tfae_weak (X : Type*) [InvolutiveBEAlgebra X] :
    List.TFAE
      [∀ x y z : X, imp x (cap (cap x y) (cap z x)) = cap (imp x y) (imp x z),
       SatisfiesQW1 X ∧ SatisfiesQW2 X,
       IsMetaWajsberg X ∧ SatisfiesQW2 X] := by
  tfae_have 1 ↔ 2 := qw_iff_satisfiesQW1_and_satisfiesQW2
  tfae_have 2 → 3 := fun ⟨h1, h2⟩ ↦ ⟨isMetaWajsberg_of_satisfiesQW1 h1, h2⟩
  tfae_have 3 → 2 := fun ⟨hm, h2⟩ ↦ ⟨satisfiesQW1_of_isMetaWajsberg_of_satisfiesQW2 hm h2, h2⟩
  tfae_finish

end InvolutiveBEAlgebra

end WeakClasses

section ConcreteInstances

namespace Bool

/-- Canonical pre-Wajsberg algebra structure on `Bool`. -/
instance instPreWajsbergAlgebra : PreWajsbergAlgebra Bool :=
  QuantumWajsbergAlgebra.toPreWajsbergAlgebra inferInstance

/-- Canonical implicative-orthomodular algebra structure on `Bool`. -/
instance instImplicativeOrthomodularAlgebra : ImplicativeOrthomodularAlgebra Bool :=
  QuantumWajsbergAlgebra.toImplicativeOrthomodularAlgebra inferInstance

/-- Canonical meta-Wajsberg algebra structure on `Bool`. -/
instance instMetaWajsbergAlgebra : MetaWajsbergAlgebra Bool :=
  QuantumWajsbergAlgebra.toMetaWajsbergAlgebra inferInstance

end Bool

namespace NonQWInvolutiveBE

/-- Sharpness witness: `NonQWInvolutiveBE` is not an `(IOM)` algebra. -/
lemma not_isIOM : ¬ IsIOM NonQWInvolutiveBE := by
  intro h
  exact not_satisfiesQW2 (satisfiesQW2_iff_isIOM.2 h)

end NonQWInvolutiveBE

/-- A 4-element involutive BE algebra satisfying `(QW₂)` (`ImplicativeOrthomodularAlgebra`)
but failing `(QW₁)` (`PreWajsbergAlgebra`) and `(QW₃)` (`MetaWajsbergAlgebra`), witnessing
$\mathbf{IOM} \not\subseteq \mathbf{preW}$ and $\mathbf{IOM} \not\subseteq \mathbf{metaW}$. -/
inductive IOMNotPreW : Type
  | zero | a | b | one
  deriving DecidableEq, Repr

namespace IOMNotPreW

instance instFintype : Fintype IOMNotPreW where
  elems := {.zero, .a, .b, .one}
  complete x := by cases x <;> simp

instance instNontrivial : Nontrivial IOMNotPreW := ⟨⟨.zero, .one, by decide⟩⟩

instance instZero : Zero IOMNotPreW := ⟨.zero⟩

instance instOne : One IOMNotPreW := ⟨.one⟩

/-- Implication table of `IOMNotPreW`. -/
def impTable : IOMNotPreW → IOMNotPreW → IOMNotPreW
  | .zero, _ => .one
  | .a, .zero => .b
  | .a, .a => .one
  | .a, .b => .b
  | .a, .one => .one
  | .b, .zero => .a
  | .b, _ => .one
  | .one, y => y

instance instLE : LE IOMNotPreW := ⟨fun x y ↦ impTable x y = .one⟩

instance instDecidableLE (x y : IOMNotPreW) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

instance instBEAlgebra : BEAlgebra IOMNotPreW where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

instance instBoundedBEAlgebra : BoundedBEAlgebra IOMNotPreW where
  zero_le x := by cases x <;> rfl

instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra IOMNotPreW where
  bCompl_bCompl x := by
    rw [bCompl_def, bCompl_def]
    cases x <;> rfl

@[simp] lemma imp_eq (x y : IOMNotPreW) : imp x y = impTable x y := rfl

@[simp] lemma bCompl_eq (x : IOMNotPreW) : bCompl x = impTable x .zero := by rw [bCompl_def]; rfl

instance instImplicativeOrthomodularAlgebra : ImplicativeOrthomodularAlgebra IOMNotPreW where
  imp_cap_cap_right x y z := by
    simp only [cap_def, bCompl_eq, imp_eq]
    cases x <;> cases y <;> cases z <;> rfl

/-- Witness that `IOMNotPreW` fails `(QW₁)` (`SatisfiesQW1`). -/
lemma not_satisfiesQW1 : ¬ SatisfiesQW1 IOMNotPreW := by
  intro h
  have h1 := (satisfiesQW1_iff.1 h) .b .a
  simp only [cap_def, bCompl_eq, imp_eq] at h1
  exact absurd h1 (by decide)

/-- Witness that `IOMNotPreW` fails `(QW₃)` (`IsMetaWajsberg`). -/
lemma not_isMetaWajsberg : ¬ IsMetaWajsberg IOMNotPreW := by
  intro h
  have h1 := (isMetaWajsberg_iff.1 h) .a .b
  have hone : (1 : IOMNotPreW) = .one := rfl
  simp only [cap_def, bCompl_eq, imp_eq, hone] at h1
  exact absurd h1 (by decide)

end IOMNotPreW

/-- A 5-element involutive BE algebra satisfying `(QW₃)` (`MetaWajsbergAlgebra`)
but failing `(QW₁)` (`PreWajsbergAlgebra`) and `(QW₂)` (`ImplicativeOrthomodularAlgebra`),
witnessing $\mathbf{preW} \subsetneq \mathbf{metaW}$. -/
inductive MetaWNotPreW : Type
  | zero | a | b | c | one
  deriving DecidableEq, Repr

namespace MetaWNotPreW

instance instFintype : Fintype MetaWNotPreW where
  elems := {.zero, .a, .b, .c, .one}
  complete x := by cases x <;> simp

instance instNontrivial : Nontrivial MetaWNotPreW := ⟨⟨.zero, .one, by decide⟩⟩

instance instZero : Zero MetaWNotPreW := ⟨.zero⟩

instance instOne : One MetaWNotPreW := ⟨.one⟩

/-- Implication table of `MetaWNotPreW`. -/
def impTable : MetaWNotPreW → MetaWNotPreW → MetaWNotPreW
  | .zero, _ => .one
  | .a, .zero => .b
  | .a, .a => .one
  | .a, .b => .b
  | .a, .c => .one
  | .a, .one => .one
  | .b, .zero => .a
  | .b, .a => .c
  | .b, .b => .one
  | .b, .c => .one
  | .b, .one => .one
  | .c, .zero => .c
  | .c, _ => .one
  | .one, y => y

instance instLE : LE MetaWNotPreW := ⟨fun x y ↦ impTable x y = .one⟩

instance instDecidableLE (x y : MetaWNotPreW) : Decidable (x ≤ y) :=
  inferInstanceAs (Decidable (impTable x y = .one))

instance instBEAlgebra : BEAlgebra MetaWNotPreW where
  imp := impTable
  imp_self x := by cases x <;> rfl
  imp_one x := by cases x <;> rfl
  one_imp x := by cases x <;> rfl
  imp_left_comm x y z := by cases x <;> cases y <;> cases z <;> rfl
  le_iff_imp_eq_one _ _ := Iff.rfl

instance instBoundedBEAlgebra : BoundedBEAlgebra MetaWNotPreW where
  zero_le x := by cases x <;> rfl

instance instInvolutiveBEAlgebra : InvolutiveBEAlgebra MetaWNotPreW where
  bCompl_bCompl x := by
    rw [bCompl_def, bCompl_def]
    cases x <;> rfl

@[simp] lemma imp_eq (x y : MetaWNotPreW) : imp x y = impTable x y := rfl

@[simp] lemma bCompl_eq (x : MetaWNotPreW) : bCompl x = impTable x .zero := by rw [bCompl_def]; rfl

instance instMetaWajsbergAlgebra : MetaWajsbergAlgebra MetaWNotPreW where
  cap_imp_cap_eq_one x y := by
    have hone : (1 : MetaWNotPreW) = .one := rfl
    simp only [cap_def, bCompl_eq, imp_eq, hone]
    cases x <;> cases y <;> rfl

/-- Witness that `MetaWNotPreW` fails `(QW₁)` (`SatisfiesQW1`). -/
lemma not_satisfiesQW1 : ¬ SatisfiesQW1 MetaWNotPreW := by
  intro h
  have h1 := (satisfiesQW1_iff.1 h) .b .a
  simp only [cap_def, bCompl_eq, imp_eq] at h1
  exact absurd h1 (by decide)

/-- Witness that `MetaWNotPreW` fails `(QW₂)` (`SatisfiesQW2`). -/
lemma not_satisfiesQW2 : ¬ SatisfiesQW2 MetaWNotPreW := by
  intro h
  have h1 := (satisfiesQW2_iff.1 h) .b .a .one
  simp only [cap_def, bCompl_eq, imp_eq] at h1
  exact absurd h1 (by decide)

end MetaWNotPreW

end ConcreteInstances

end

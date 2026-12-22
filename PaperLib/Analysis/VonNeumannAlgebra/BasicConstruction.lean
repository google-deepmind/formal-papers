module

public import Mathlib.Analysis.Matrix.Order
public import TauCeti.Analysis.CStarAlgebra.ConditionalExpectation.Basic

/-!
# Jones Basic Construction, Trace-Preserving Expectations, and Pull-Down Uniqueness

This module develops tracial states and trace-preserving $C^*$-conditional expectations along
unital $*$-algebra inclusions, proves the GNS Pythagorean identity together with strict
faithfulness and uniqueness of trace-preserving expectations under faithful traces, defines
algebraic $*$-preserving conditional expectations, V. F. R. Jones's basic construction, Markov
traces, and Markov pull-down expectations, proves the fundamental $*$-subalgebra, commutant, corner
isomorphism, and pull-down uniqueness theorems, and constructs explicit matrix witnesses on
$M_n(\mathbb{C})$ and $M_2(\mathbb{C})$.

## Main declarations

* `PositiveLinearMap.IsTracialState`, `PositiveLinearMap.IsFaithful`: tracial states and faithful
  positive linear functionals, with positive and negative witnesses on $M_2(\mathbb{C})$.
* `TauCeti.CStarConditionalExpectation.IsTracePreserving`,
  `TauCeti.CStarConditionalExpectation.IsTracePreserving.map_star_inclusion_mul_eq`,
  `TauCeti.CStarConditionalExpectation.IsTracePreserving.map_star_mul_inclusion_eq`,
  `TauCeti.CStarConditionalExpectation.IsTracePreserving.map_star_inclusion_mul`,
  `TauCeti.CStarConditionalExpectation.IsTracePreserving.map_star_mul_self_eq_add_sub`,
  `TauCeti.CStarConditionalExpectation.IsTracePreserving.eq_zero_of_map_star_mul_self`,
  `TauCeti.CStarConditionalExpectation.IsTracePreserving.eq_of_isFaithful`: trace-preserving
  $C^*$-conditional expectations, adjoint symmetry, GNS Pythagorean identity, strict faithfulness,
  and uniqueness.
* `StarSubalgebra.IsConditionalExpectation`, `StarSubalgebra.IsBasicConstruction`,
  `StarSubalgebra.basicConstructionSpan`,
  `StarSubalgebra.IsBasicConstruction.basicConstructionNonUnitalStarSubalgebra`,
  `StarSubalgebra.IsBasicConstruction.eq_inf_centralizer`,
  `StarSubalgebra.IsBasicConstruction.mulProjCornerEquiv`: algebraic conditional expectations,
  Jones basic construction, $\mathrm{span}_{\mathbb{C}}(M e_1 M)$ non-unital $*$-subalgebra,
  $N = M \cap \{e_1\}'$, and corner isomorphism $N \simeq_{\star} e_1 M e_1$.
* `StarSubalgebra.IsMarkovTrace`, `StarSubalgebra.IsMarkovTrace.map_proj`,
  `StarSubalgebra.IsMarkovTrace.map_expectation_eq`, `StarSubalgebra.IsMarkovPullDown`,
  `StarSubalgebra.IsMarkovPullDown.pullDownElem`,
  `StarSubalgebra.IsMarkovPullDown.existsUnique_mul_proj_eq`: Markov traces, Markov pull-down
  expectations, and the explicit pull-down uniqueness theorem.
* `Matrix.normalizedTrace`, `Matrix.scalarExpectation`, `Matrix.diagZeroPositiveLinearMap`,
  `Matrix.diagonalStarSubalgebra`, `Matrix.diagonalScalarExpectation`,
  `Matrix.jonesProjectionFinTwo`, `Matrix.diagonalPinching`,
  `Matrix.isBasicConstruction_bot_diagonalStarSubalgebra`,
  `Matrix.isMarkovPullDown_diagonalPinching_and_isMarkovTrace_finTwo`: normalized matrix traces and
  scalar expectations on $M_n(\mathbb{C})$ together with tracial/faithful witnesses and the
  index-$2$ basic construction on $M_2(\mathbb{C})$.

## References

* Mikaël Pichot, Erik Séguin, *Positive definite maps on amenable groups*, arXiv:2202.00597
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ComplexOrder MatrixOrder

/-! ### Tracial states, faithful functionals, and trace-preserving $C^*$-expectations -/

namespace PositiveLinearMap

section TracialState

variable {A : Type*} [Semiring A] [PartialOrder A] [Module ℂ A]

/-- A positive $\mathbb{C}$-linear functional $\tau : A \to \mathbb{C}$ is a *tracial state* if
$\tau(1) = 1$ and $\tau(x y) = \tau(y x)$ for all $x, y \in A$. -/
def IsTracialState (τ : A →ₚ[ℂ] ℂ) : Prop :=
  τ 1 = 1 ∧ ∀ x y : A, τ (x * y) = τ (y * x)

/-- Definitional unfolding of `PositiveLinearMap.IsTracialState`. -/
lemma isTracialState_def (τ : A →ₚ[ℂ] ℂ) :
    τ.IsTracialState = (τ 1 = 1 ∧ ∀ x y : A, τ (x * y) = τ (y * x)) := (rfl)

/-- A positive linear functional `τ` is a tracial state iff `τ 1 = 1` and `τ (x * y) = τ (y * x)`
for all `x, y`. -/
@[simp, grind =]
lemma isTracialState_iff (τ : A →ₚ[ℂ] ℂ) :
    τ.IsTracialState ↔ τ 1 = 1 ∧ ∀ x y : A, τ (x * y) = τ (y * x) := Iff.rfl

/-- Unitality $\tau(1) = 1$ of a tracial state $\tau$. -/
lemma IsTracialState.map_one {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) : τ 1 = 1 := hτ.1

/-- Traciality $\tau(x y) = \tau(y x)$ of a tracial state $\tau$. -/
lemma IsTracialState.map_mul_comm {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsTracialState) (x y : A) :
    τ (x * y) = τ (y * x) := hτ.2 x y

end TracialState

section Faithful

variable {A : Type*} [NonUnitalSemiring A] [Star A] [PartialOrder A] [Module ℂ A]

/-- A positive $\mathbb{C}$-linear functional $\tau : A \to \mathbb{C}$ is *faithful* if
$\tau(x^* x) = 0$ implies $x = 0$ for every $x \in A$. -/
def IsFaithful (τ : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ x : A, τ (star x * x) = 0 → x = 0

/-- Definitional unfolding of `PositiveLinearMap.IsFaithful`. -/
lemma isFaithful_def (τ : A →ₚ[ℂ] ℂ) :
    τ.IsFaithful = ∀ x : A, τ (star x * x) = 0 → x = 0 := (rfl)

/-- A positive linear functional `τ` is faithful iff `τ (star x * x) = 0` implies `x = 0`. -/
@[simp, grind =]
lemma isFaithful_iff (τ : A →ₚ[ℂ] ℂ) :
    τ.IsFaithful ↔ ∀ x : A, τ (star x * x) = 0 → x = 0 := Iff.rfl

/-- Under a faithful positive functional $\tau$, $\tau(x^* x) = 0$ iff $x = 0$. -/
lemma IsFaithful.map_star_mul_self_eq_zero_iff {τ : A →ₚ[ℂ] ℂ} (hτ : τ.IsFaithful) (x : A) :
    τ (star x * x) = 0 ↔ x = 0 :=
  ⟨fun hx ↦ hτ x hx, fun hx ↦ by rw [hx, mul_zero, map_zero]⟩

end Faithful

/-- For a faithful tracial state $\tau$, $\tau(x x^*) = 0$ also forces $x = 0$. -/
theorem IsFaithful.eq_zero_of_map_mul_star_self {A : Type*} [Semiring A] [Star A]
    [PartialOrder A] [Module ℂ A] {τ : A →ₚ[ℂ] ℂ}
    (htr : τ.IsTracialState) (hτ : τ.IsFaithful) {x : A} (hx : τ (x * star x) = 0) :
    x = 0 :=
  hτ x ((htr.map_mul_comm (star x) x).trans hx)

end PositiveLinearMap

namespace TauCeti.CStarConditionalExpectation

variable {A B : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B] {ι : B →⋆ₐ[ℂ] A}

/-- A $C^*$-conditional expectation $E : A \to B$ along $\iota : B \to A$ is *$\tau$-preserving*
with respect to $\tau : A \to \mathbb{C}$ if $\tau(\iota(E(x))) = \tau(x)$ for all $x \in A$. -/
def IsTracePreserving (E : CStarConditionalExpectation ι) (τ : A →ₚ[ℂ] ℂ) : Prop :=
  ∀ x : A, τ (ι (E x)) = τ x

/-- Definitional unfolding of `CStarConditionalExpectation.IsTracePreserving`. -/
lemma isTracePreserving_def (E : CStarConditionalExpectation ι) (τ : A →ₚ[ℂ] ℂ) :
    E.IsTracePreserving τ = ∀ x : A, τ (ι (E x)) = τ x := (rfl)

/-- A $C^*$-conditional expectation `E` preserves `τ` iff `τ (ι (E x)) = τ x` for all `x`. -/
@[simp, grind =]
lemma isTracePreserving_iff (E : CStarConditionalExpectation ι) (τ : A →ₚ[ℂ] ℂ) :
    E.IsTracePreserving τ ↔ ∀ x : A, τ (ι (E x)) = τ x := Iff.rfl

namespace IsTracePreserving

variable {E F : CStarConditionalExpectation ι} {τ : A →ₚ[ℂ] ℂ}

/-- Left adjoint projection identity $\tau(\iota(E(x))^* y) = \tau(\iota(E(x))^* \iota(E(y)))$. -/
theorem map_star_inclusion_mul_eq (hE : E.IsTracePreserving τ) (x y : A) :
    τ (star (ι (E x)) * y) = τ (star (ι (E x)) * ι (E y)) := by
  calc
    τ (star (ι (E x)) * y) = τ (ι (E (ι (star (E x)) * y))) := by rw [← map_star ι, hE]
    _ = τ (star (ι (E x)) * ι (E y)) := by rw [E.map_mul_left, map_mul, map_star ι]

/-- Right adjoint projection identity $\tau(x^* \iota(E(y))) = \tau(\iota(E(x))^* \iota(E(y)))$. -/
theorem map_star_mul_inclusion_eq (hE : E.IsTracePreserving τ) (x y : A) :
    τ (star x * ι (E y)) = τ (star (ι (E x)) * ι (E y)) := by
  calc
    τ (star x * ι (E y)) = τ (ι (E (star x) * E y)) := by rw [← E.map_mul_right, hE]
    _ = τ (star (ι (E x)) * ι (E y)) := by rw [map_star E, map_mul, map_star ι]

/-- Adjoint symmetry $\tau(\iota(E(x))^* y) = \tau(x^* \iota(E(y)))$. -/
theorem map_star_inclusion_mul (hE : E.IsTracePreserving τ) (x y : A) :
    τ (star (ι (E x)) * y) = τ (star x * ι (E y)) :=
  (hE.map_star_inclusion_mul_eq x y).trans (hE.map_star_mul_inclusion_eq x y).symm

/-- GNS Pythagorean identity for a $\tau$-preserving $C^*$-conditional expectation:
$\tau(x^* x) = \tau(\iota(E(x))^* \iota(E(x))) + \tau((x - \iota(E(x)))^* (x - \iota(E(x))))$. -/
theorem map_star_mul_self_eq_add_sub (hE : E.IsTracePreserving τ) (x : A) :
    τ (star x * x) =
      τ (star (ι (E x)) * ι (E x)) + τ (star (x - ι (E x)) * (x - ι (E x))) := by
  calc
    τ (star x * x) =
        τ (star (ι (E x)) * ι (E x)) + (τ (ι (E (star x * x))) - τ (ι (star (E x) * E x))) := by
      rw [hE (star x * x), map_mul ι, map_star ι, add_sub_cancel]
    _ = τ (star (ι (E x)) * ι (E x)) + τ (star (x - ι (E x)) * (x - ι (E x))) := by
      rw [← map_sub, ← map_sub, ← E.map_star_sub_mul_sub, hE]

/-- Strict faithfulness of a $\tau$-preserving $C^*$-conditional expectation when $\tau$ is
faithful: $E(x^* x) = 0$ implies $x = 0$. -/
theorem eq_zero_of_map_star_mul_self (hE : E.IsTracePreserving τ) (hτ : τ.IsFaithful) {x : A}
    (hx : E (star x * x) = 0) : x = 0 := by
  apply hτ x
  rw [← hE (star x * x), hx, map_zero, map_zero]

/-- Under a $\tau$-preserving expectation with faithful $\tau$, $E(x^* x) = 0$ iff $x = 0$. -/
lemma map_star_mul_self_eq_zero_iff (hE : E.IsTracePreserving τ) (hτ : τ.IsFaithful) (x : A) :
    E (star x * x) = 0 ↔ x = 0 :=
  ⟨fun hx ↦ hE.eq_zero_of_map_star_mul_self hτ hx, fun hx ↦ by rw [hx, mul_zero, map_zero]⟩

/-- Uniqueness of $\tau$-preserving $C^*$-conditional expectations along $\iota$ when $\tau$ is
faithful. -/
theorem eq_of_isFaithful (hτ : τ.IsFaithful) (hE : E.IsTracePreserving τ)
    (hF : F.IsTracePreserving τ) : E = F := by
  ext x
  let d : B := E x - F x
  have hd_zero : τ (star (ι d) * ι d) = 0 := by
    have hE_pair : τ (ι (star d) * ι (E x)) = τ (ι (star d) * x) := by
      rw [← map_mul ι, ← E.map_mul_left, hE]
    have hF_pair : τ (ι (star d) * ι (F x)) = τ (ι (star d) * x) := by
      rw [← map_mul ι, ← F.map_mul_left, hF]
    rw [← map_star ι, show ι d = ι (E x) - ι (F x) from map_sub ι _ _, mul_sub, map_sub,
      hE_pair, hF_pair, sub_self]
  exact sub_eq_zero.mp (E.inclusion_injective ((hτ (ι d) hd_zero).trans (map_zero ι).symm))

end IsTracePreserving

end TauCeti.CStarConditionalExpectation

/-! ### Algebraic conditional expectations, Jones basic construction, and pull-down formula -/

namespace StarSubalgebra

section ConditionalExpectation

variable {M : Type*} [Semiring M] [StarRing M] [Algebra ℂ M] [StarModule ℂ M]

/-- An algebraic $*$-preserving conditional expectation onto $N \le M$ is a unital
$\mathbb{C}$-linear map $E : M \to M$ with range in $N$ that commutes with $*$ and is
$N$-bimodular. -/
def IsConditionalExpectation (N : StarSubalgebra ℂ M) (E : M →ₗ[ℂ] M) : Prop :=
  E 1 = 1 ∧ (∀ x : M, E x ∈ N) ∧ (∀ x : M, E (star x) = star (E x)) ∧
    ∀ a ∈ N, ∀ x : M, ∀ b ∈ N, E (a * x * b) = a * E x * b

/-- Definitional unfolding of `StarSubalgebra.IsConditionalExpectation`. -/
lemma isConditionalExpectation_def (N : StarSubalgebra ℂ M) (E : M →ₗ[ℂ] M) :
    N.IsConditionalExpectation E =
      (E 1 = 1 ∧ (∀ x : M, E x ∈ N) ∧ (∀ x : M, E (star x) = star (E x)) ∧
        ∀ a ∈ N, ∀ x : M, ∀ b ∈ N, E (a * x * b) = a * E x * b) := (rfl)

/-- Equivalence characterizing `StarSubalgebra.IsConditionalExpectation`. -/
@[simp, grind =]
lemma isConditionalExpectation_iff (N : StarSubalgebra ℂ M) (E : M →ₗ[ℂ] M) :
    N.IsConditionalExpectation E ↔
      E 1 = 1 ∧ (∀ x : M, E x ∈ N) ∧ (∀ x : M, E (star x) = star (E x)) ∧
        ∀ a ∈ N, ∀ x : M, ∀ b ∈ N, E (a * x * b) = a * E x * b := Iff.rfl

namespace IsConditionalExpectation

variable {N : StarSubalgebra ℂ M} {E : M →ₗ[ℂ] M}

/-- Unitality $E(1) = 1$ of an algebraic conditional expectation. -/
lemma map_one (hE : N.IsConditionalExpectation E) : E 1 = 1 := hE.1

/-- Range inclusion $E(x) \in N$ of an algebraic conditional expectation. -/
lemma map_mem (hE : N.IsConditionalExpectation E) (x : M) : E x ∈ N := hE.2.1 x

/-- Adjoint preservation $E(x^*) = E(x)^*$ of an algebraic conditional expectation. -/
lemma map_star (hE : N.IsConditionalExpectation E) (x : M) : E (star x) = star (E x) := hE.2.2.1 x

/-- $N$-bimodularity $E(a x b) = a E(x) b$ for $a, b \in N$. -/
lemma map_mul_mul (hE : N.IsConditionalExpectation E) {a : M} (ha : a ∈ N) (x : M) {b : M}
    (hb : b ∈ N) : E (a * x * b) = a * E x * b := hE.2.2.2 a ha x b hb

/-- Left $N$-linearity $E(a x) = a E(x)$ for $a \in N$. -/
lemma map_mul_left (hE : N.IsConditionalExpectation E) {a : M} (ha : a ∈ N) (x : M) :
    E (a * x) = a * E x := by simpa using hE.map_mul_mul ha x N.one_mem

/-- Right $N$-linearity $E(x b) = E(x) b$ for $b \in N$. -/
lemma map_mul_right (hE : N.IsConditionalExpectation E) (x : M) {b : M} (hb : b ∈ N) :
    E (x * b) = E x * b := by simpa using hE.map_mul_mul N.one_mem x hb

/-- Retraction property $E(a) = a$ for every $a \in N$. -/
lemma map_eq_self (hE : N.IsConditionalExpectation E) {a : M} (ha : a ∈ N) : E a = a := by
  simpa [hE.map_one] using hE.map_mul_left ha 1

end IsConditionalExpectation

/-- On any nontrivial unital $*$-algebra, the zero map is not a conditional expectation. -/
theorem not_isConditionalExpectation_zero [Nontrivial M] (N : StarSubalgebra ℂ M) :
    ¬ N.IsConditionalExpectation (0 : M →ₗ[ℂ] M) := fun h ↦ zero_ne_one h.map_one

end ConditionalExpectation

end StarSubalgebra

namespace TauCeti.CStarConditionalExpectation

/-- Every $C^*$-conditional expectation along $\iota : B \to A$ induces an algebraic conditional
expectation onto $\iota(B) \le A$. -/
theorem isConditionalExpectation_range {A B : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {ι : B →⋆ₐ[ℂ] A} (E : CStarConditionalExpectation ι) :
    ι.range.IsConditionalExpectation (ι.toLinearMap.comp E.toLinearMap) := by
  refine ⟨by simp, fun x ↦ ⟨E x, rfl⟩, fun x ↦ by simp [map_star E, map_star ι], ?_⟩
  rintro _ ⟨a, rfl⟩ x _ ⟨b, rfl⟩
  simp [mul_assoc, E.map_mul_left, E.map_mul_right]

/-- Every $C^*$-conditional expectation onto a closed $*$-subalgebra $N \le A$ along `N.subtype`
induces an algebraic conditional expectation `N.IsConditionalExpectation`. -/
theorem isConditionalExpectation_subtype {A : Type*} [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] (N : StarSubalgebra ℂ A) [IsClosed (N : Set A)] [PartialOrder N]
    [StarOrderedRing N] (E : CStarConditionalExpectation N.subtype) :
    N.IsConditionalExpectation (N.subtype.toLinearMap.comp E.toLinearMap) := by
  have hr : N.subtype.range = N := by
    ext x
    exact ⟨fun ⟨y, hy⟩ ↦ hy ▸ y.property, fun hx ↦ ⟨⟨x, hx⟩, rfl⟩⟩
  nth_rw 1 [← hr]
  exact E.isConditionalExpectation_range

end TauCeti.CStarConditionalExpectation

namespace StarSubalgebra

section BasicConstruction

variable {M₁ : Type*} [Ring M₁] [StarRing M₁] [Algebra ℂ M₁] [StarModule ℂ M₁]

/-- $(N, M, E, e_1)$ satisfies the *Jones basic construction axioms* in $M_1$ if $N \le M$, $E$ is
a $*$-preserving conditional expectation onto $N$, $e_1$ is a $*$-projection commuting with $N$,
$e_1 x e_1 = E(x) e_1$ for all $x \in M$, and $x e_1 = 0 \implies x = 0$ for all $x \in M$. -/
def IsBasicConstruction (N M : StarSubalgebra ℂ M₁) (E : M →ₗ[ℂ] M) (e₁ : M₁) : Prop :=
  N ≤ M ∧ (N.comap M.subtype).IsConditionalExpectation E ∧ IsStarProjection e₁ ∧
    (∀ a ∈ N, e₁ * a = a * e₁) ∧ (∀ x : M, e₁ * (x : M₁) * e₁ = (E x : M₁) * e₁) ∧
    ∀ x : M, (x : M₁) * e₁ = 0 → x = 0

/-- Definitional unfolding of `StarSubalgebra.IsBasicConstruction`. -/
lemma isBasicConstruction_def (N M : StarSubalgebra ℂ M₁) (E : M →ₗ[ℂ] M) (e₁ : M₁) :
    N.IsBasicConstruction M E e₁ =
      (N ≤ M ∧ (N.comap M.subtype).IsConditionalExpectation E ∧ IsStarProjection e₁ ∧
        (∀ a ∈ N, e₁ * a = a * e₁) ∧ (∀ x : M, e₁ * (x : M₁) * e₁ = (E x : M₁) * e₁) ∧
        ∀ x : M, (x : M₁) * e₁ = 0 → x = 0) := (rfl)

/-- Equivalence characterizing `StarSubalgebra.IsBasicConstruction`. -/
@[simp, grind =]
lemma isBasicConstruction_iff (N M : StarSubalgebra ℂ M₁) (E : M →ₗ[ℂ] M) (e₁ : M₁) :
    N.IsBasicConstruction M E e₁ ↔
      N ≤ M ∧ (N.comap M.subtype).IsConditionalExpectation E ∧ IsStarProjection e₁ ∧
        (∀ a ∈ N, e₁ * a = a * e₁) ∧ (∀ x : M, e₁ * (x : M₁) * e₁ = (E x : M₁) * e₁) ∧
        ∀ x : M, (x : M₁) * e₁ = 0 → x = 0 := Iff.rfl

/-- Generator set $\{x e_1 y : x, y \in M\}$ of the basic construction in $M_1$. -/
def basicConstructionGenerators (M : StarSubalgebra ℂ M₁) (e₁ : M₁) : Set M₁ :=
  {a : M₁ | ∃ x y : M, (x : M₁) * e₁ * (y : M₁) = a}

/-- Definitional unfolding of `StarSubalgebra.basicConstructionGenerators`. -/
lemma basicConstructionGenerators_def (M : StarSubalgebra ℂ M₁) (e₁ : M₁) :
    M.basicConstructionGenerators e₁ = {a : M₁ | ∃ x y : M, (x : M₁) * e₁ * (y : M₁) = a} := (rfl)

/-- An element `a : M₁` belongs to `M.basicConstructionGenerators e₁` iff `a = x * e₁ * y` for
some `x, y : M`. -/
@[simp, grind =]
lemma mem_basicConstructionGenerators_iff {M : StarSubalgebra ℂ M₁} {e₁ a : M₁} :
    a ∈ M.basicConstructionGenerators e₁ ↔ ∃ x y : M, (x : M₁) * e₁ * (y : M₁) = a := Iff.rfl

/-- The $\mathbb{C}$-linear span $\mathrm{span}_{\mathbb{C}}(M e_1 M)$ inside $M_1$. -/
def basicConstructionSpan (M : StarSubalgebra ℂ M₁) (e₁ : M₁) : Submodule ℂ M₁ :=
  Submodule.span ℂ (M.basicConstructionGenerators e₁)

/-- Definitional unfolding of `StarSubalgebra.basicConstructionSpan`. -/
lemma basicConstructionSpan_def (M : StarSubalgebra ℂ M₁) (e₁ : M₁) :
    M.basicConstructionSpan e₁ = Submodule.span ℂ (M.basicConstructionGenerators e₁) := (rfl)

/-- Every elementary product $x e_1 y$ ($x, y \in M$) lies in `basicConstructionSpan M e₁`. -/
lemma mul_proj_mul_mem_basicConstructionSpan {M : StarSubalgebra ℂ M₁} {e₁ : M₁} (x y : M) :
    (x : M₁) * e₁ * (y : M₁) ∈ M.basicConstructionSpan e₁ :=
  Submodule.subset_span ⟨x, y, rfl⟩

/-- The corner set $e_1 M e_1 = \{e_1 x e_1 : x \in M\}$ inside $M_1$. -/
def cornerSet (M : StarSubalgebra ℂ M₁) (e₁ : M₁) : Set M₁ :=
  {u : M₁ | ∃ x : M, e₁ * (x : M₁) * e₁ = u}

/-- Definitional unfolding of `StarSubalgebra.cornerSet`. -/
lemma cornerSet_def (M : StarSubalgebra ℂ M₁) (e₁ : M₁) :
    M.cornerSet e₁ = {u : M₁ | ∃ x : M, e₁ * (x : M₁) * e₁ = u} := (rfl)

/-- An element `u : M₁` belongs to `M.cornerSet e₁` iff `u = e₁ * x * e₁` for some `x : M`. -/
@[simp, grind =]
lemma mem_cornerSet_iff {M : StarSubalgebra ℂ M₁} {e₁ u : M₁} :
    u ∈ M.cornerSet e₁ ↔ ∃ x : M, e₁ * (x : M₁) * e₁ = u := Iff.rfl

namespace IsBasicConstruction

variable {N M : StarSubalgebra ℂ M₁} {E : M →ₗ[ℂ] M} {e₁ : M₁}

/-- Subalgebra inclusion $N \le M$ of a basic construction. -/
lemma le (h : N.IsBasicConstruction M E e₁) : N ≤ M := h.1

/-- Algebraic conditional expectation axiom for $E$ onto $N$ inside $M$. -/
lemma isConditionalExpectation (h : N.IsBasicConstruction M E e₁) :
    (N.comap M.subtype).IsConditionalExpectation E := h.2.1

/-- Projection property $e_1^2 = e_1 = e_1^*$ of the Jones projection $e_1$. -/
lemma isStarProjection (h : N.IsBasicConstruction M E e₁) : IsStarProjection e₁ := h.2.2.1

/-- Commutation $e_1 a = a e_1$ for every $a \in N$. -/
lemma commute_subalgebra (h : N.IsBasicConstruction M E e₁) {a : M₁} (ha : a ∈ N) :
    e₁ * a = a * e₁ := h.2.2.2.1 a ha

/-- Left covariance relation $e_1 x e_1 = E(x) e_1$ for $x \in M$. -/
lemma covariance_left (h : N.IsBasicConstruction M E e₁) (x : M) :
    e₁ * (x : M₁) * e₁ = (E x : M₁) * e₁ := h.2.2.2.2.1 x

/-- Right faithfulness $(x : M_1) e_1 = 0 \implies x = 0$ on $M$. -/
lemma eq_zero_of_mul_eq_zero (h : N.IsBasicConstruction M E e₁) (x : M)
    (hx : (x : M₁) * e₁ = 0) : x = 0 := h.2.2.2.2.2 x hx

/-- Idempotence $e_1 e_1 = e_1$ of the Jones projection. -/
lemma mul_proj_self (h : N.IsBasicConstruction M E e₁) : e₁ * e₁ = e₁ :=
  h.isStarProjection.isIdempotentElem

/-- Self-adjointness $e_1^* = e_1$ of the Jones projection. -/
lemma star_proj (h : N.IsBasicConstruction M E e₁) : star e₁ = e₁ :=
  h.isStarProjection.isSelfAdjoint

/-- Commutation $E(x) e_1 = e_1 E(x)$ for every $x \in M$. -/
lemma covariance_right (h : N.IsBasicConstruction M E e₁) (x : M) :
    (E x : M₁) * e₁ = e₁ * (E x : M₁) :=
  (h.commute_subalgebra (h.isConditionalExpectation.map_mem x)).symm

/-- Multiplication law $(x e_1 y)(z e_1 w) = (x E(y z)) e_1 w$ for $x, y, z, w \in M$. -/
theorem mul_proj_mul_mul_mul_proj_mul (h : N.IsBasicConstruction M E e₁) (x y z w : M) :
    ((x : M₁) * e₁ * (y : M₁)) * ((z : M₁) * e₁ * (w : M₁)) =
      ((x * E (y * z) : M) : M₁) * e₁ * (w : M₁) := by
  calc
    ((x : M₁) * e₁ * (y : M₁)) * ((z : M₁) * e₁ * (w : M₁)) =
        (x : M₁) * (e₁ * ((y * z : M) : M₁) * e₁) * (w : M₁) := by
      simp only [MulMemClass.coe_mul, mul_assoc]
    _ = ((x * E (y * z) : M) : M₁) * e₁ * (w : M₁) := by
      rw [h.covariance_left (y * z)]
      simp only [MulMemClass.coe_mul, mul_assoc]

/-- Adjoint law $(x e_1 y)^* = y^* e_1 x^*$ for $x, y \in M$. -/
theorem star_mul_proj_mul (h : N.IsBasicConstruction M E e₁) (x y : M) :
    star ((x : M₁) * e₁ * (y : M₁)) = ((star y : M) : M₁) * e₁ * ((star x : M) : M₁) := by
  rw [star_mul, star_mul, h.star_proj, mul_assoc]
  rfl

/-- Closure of $\mathrm{span}_{\mathbb{C}}(M e_1 M)$ under multiplication. -/
theorem mul_mem_basicConstructionSpan (h : N.IsBasicConstruction M E e₁) {a b : M₁}
    (ha : a ∈ M.basicConstructionSpan e₁) (hb : b ∈ M.basicConstructionSpan e₁) :
    a * b ∈ M.basicConstructionSpan e₁ := by
  induction ha using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨x, y, rfl⟩
    induction hb using Submodule.span_induction with
    | mem v hv =>
      rcases hv with ⟨z, w, rfl⟩
      rw [h.mul_proj_mul_mul_mul_proj_mul x y z w]
      exact mul_proj_mul_mem_basicConstructionSpan (x * E (y * z)) w
    | zero => rw [mul_zero]; exact Submodule.zero_mem _
    | add _ _ _ _ ih₁ ih₂ => rw [mul_add]; exact Submodule.add_mem _ ih₁ ih₂
    | smul c _ _ ih => rw [mul_smul_comm]; exact Submodule.smul_mem _ c ih
  | zero => rw [zero_mul]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [add_mul]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c ih

/-- Closure of $\mathrm{span}_{\mathbb{C}}(M e_1 M)$ under $*$. -/
theorem star_mem_basicConstructionSpan (h : N.IsBasicConstruction M E e₁) {a : M₁}
    (ha : a ∈ M.basicConstructionSpan e₁) :
    star a ∈ M.basicConstructionSpan e₁ := by
  induction ha using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨x, y, rfl⟩
    rw [h.star_mul_proj_mul x y]
    exact mul_proj_mul_mem_basicConstructionSpan (star y) (star x)
  | zero => rw [star_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ ih₁ ih₂ => rw [star_add]; exact Submodule.add_mem _ ih₁ ih₂
  | smul c _ _ ih => rw [star_smul]; exact Submodule.smul_mem _ (star c) ih

/-- The basic construction span $\mathrm{span}_{\mathbb{C}}(M e_1 M)$ bundled as a non-unital
$*$-subalgebra of $M_1$. -/
def basicConstructionNonUnitalStarSubalgebra (h : N.IsBasicConstruction M E e₁) :
    NonUnitalStarSubalgebra ℂ M₁ where
  toSubmodule := M.basicConstructionSpan e₁
  mul_mem' ha hb := h.mul_mem_basicConstructionSpan ha hb
  star_mem' ha := h.star_mem_basicConstructionSpan ha

/-- The underlying submodule of `basicConstructionNonUnitalStarSubalgebra` is
`M.basicConstructionSpan e₁`. -/
@[simp, grind =]
lemma toSubmodule_basicConstructionNonUnitalStarSubalgebra (h : N.IsBasicConstruction M E e₁) :
    h.basicConstructionNonUnitalStarSubalgebra.toSubmodule = M.basicConstructionSpan e₁ := (rfl)

/-- Membership in `basicConstructionNonUnitalStarSubalgebra` coincides with membership in
`M.basicConstructionSpan e₁`. -/
@[simp, grind =]
lemma mem_basicConstructionNonUnitalStarSubalgebra_iff (h : N.IsBasicConstruction M E e₁)
    {a : M₁} :
    a ∈ h.basicConstructionNonUnitalStarSubalgebra ↔ a ∈ M.basicConstructionSpan e₁ := Iff.rfl

/-- Commutant characterization of $N$ inside $M$: for $x \in M$, $x \in N$ iff `Commute x e₁`. -/
theorem mem_iff_commute (h : N.IsBasicConstruction M E e₁) (x : M) :
    (x : M₁) ∈ N ↔ Commute (x : M₁) e₁ := by
  rw [commute_iff_eq]
  refine ⟨fun hx ↦ (h.commute_subalgebra hx).symm, fun hcomm ↦ ?_⟩
  have hmul : ((x - E x : M) : M₁) * e₁ = 0 := by
    rw [AddSubgroupClass.coe_sub, sub_mul, ← h.covariance_left x, ← hcomm,
      mul_assoc (x : M₁) e₁ e₁, h.mul_proj_self, sub_self]
  rw [sub_eq_zero.mp (h.eq_zero_of_mul_eq_zero (x - E x) hmul)]
  exact h.isConditionalExpectation.map_mem x

/-- Unital $*$-subalgebra equality $N = M \cap \{e_1\}'$. -/
theorem eq_inf_centralizer (h : N.IsBasicConstruction M E e₁) :
    N = M ⊓ StarSubalgebra.centralizer ℂ ({e₁} : Set M₁) := by
  ext a
  rw [StarSubalgebra.mem_inf, StarSubalgebra.mem_centralizer_iff]
  simp only [Set.mem_singleton_iff, forall_eq, h.star_proj, and_self]
  exact ⟨fun ha ↦ ⟨h.le ha, h.commute_subalgebra ha⟩,
    fun ⟨haM, hcomm⟩ ↦ (h.mem_iff_commute ⟨a, haM⟩).mpr hcomm.symm⟩

/-- The non-unital $*$-algebra homomorphism $a \mapsto a e_1$ from $N$ into $M_1$. -/
def mulProjHom (h : N.IsBasicConstruction M E e₁) : N →⋆ₙₐ[ℂ] M₁ where
  toFun a := (a : M₁) * e₁
  map_smul' c a := smul_mul_assoc c (a : M₁) e₁
  map_zero' := zero_mul e₁
  map_add' a₁ a₂ := add_mul (a₁ : M₁) (a₂ : M₁) e₁
  map_mul' a₁ a₂ := by
    rw [MulMemClass.coe_mul, mul_assoc (a₁ : M₁) e₁ ((a₂ : M₁) * e₁),
      ← mul_assoc e₁ (a₂ : M₁) e₁, h.commute_subalgebra a₂.property, mul_assoc (a₂ : M₁) e₁ e₁,
      h.mul_proj_self, ← mul_assoc]
  map_star' a := by
    rw [star_mul, h.star_proj, StarMemClass.coe_star, h.commute_subalgebra (star_mem a.property)]

/-- Definitional unfolding of `IsBasicConstruction.mulProjHom`. -/
lemma mulProjHom_def (h : N.IsBasicConstruction M E e₁) :
    (h.mulProjHom : N → M₁) = fun a : N ↦ (a : M₁) * e₁ := (rfl)

/-- Evaluation of `mulProjHom` on $a \in N$. -/
@[simp, grind =]
lemma mulProjHom_apply (h : N.IsBasicConstruction M E e₁) (a : N) :
    h.mulProjHom a = (a : M₁) * e₁ := (rfl)

/-- Equality $e_1 M e_1 = N e_1$ identifying `cornerSet M e₁` with the range of `mulProjHom`. -/
theorem cornerSet_eq_range_mulProjHom (h : N.IsBasicConstruction M E e₁) :
    M.cornerSet e₁ = (h.mulProjHom.range : Set M₁) := by
  ext u
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨⟨(E x : M₁), h.isConditionalExpectation.map_mem x⟩,
    (h.covariance_left x).symm.trans hx⟩, fun ⟨a, ha⟩ ↦ ?_⟩
  let x : M := StarSubalgebra.inclusion h.le a
  exact ⟨x, (h.covariance_left x).trans
    ((congrArg (fun z : M ↦ (z : M₁) * e₁)
      (h.isConditionalExpectation.map_eq_self a.property)).trans ha)⟩

/-- The corner $e_1 M e_1 = N e_1$ bundled as a non-unital $*$-subalgebra of $M_1$. -/
def cornerStarSubalgebra (h : N.IsBasicConstruction M E e₁) : NonUnitalStarSubalgebra ℂ M₁ :=
  h.mulProjHom.range.copy (M.cornerSet e₁) h.cornerSet_eq_range_mulProjHom

/-- Definitional unfolding of the carrier of `cornerStarSubalgebra`. -/
lemma cornerStarSubalgebra_def (h : N.IsBasicConstruction M E e₁) :
    (h.cornerStarSubalgebra : Set M₁) = M.cornerSet e₁ := (rfl)

/-- Membership in `cornerStarSubalgebra` coincides with membership in `M.cornerSet e₁`. -/
@[simp, grind =]
lemma mem_cornerStarSubalgebra_iff (h : N.IsBasicConstruction M E e₁) {u : M₁} :
    u ∈ h.cornerStarSubalgebra ↔ u ∈ M.cornerSet e₁ := Iff.rfl

/-- For every $a \in N$, $(a : M_1) e_1$ belongs to `cornerStarSubalgebra`. -/
lemma mul_proj_mem_cornerStarSubalgebra (h : N.IsBasicConstruction M E e₁) (a : N) :
    (a : M₁) * e₁ ∈ h.cornerStarSubalgebra := by
  rw [mem_cornerStarSubalgebra_iff, h.cornerSet_eq_range_mulProjHom]
  exact ⟨a, rfl⟩

/-- The $*$-algebra isomorphism $a \mapsto a e_1$ from $N$ onto the corner $e_1 M e_1 = N e_1$. -/
noncomputable def mulProjCornerEquiv (h : N.IsBasicConstruction M E e₁) :
    N ≃⋆ₐ[ℂ] h.cornerStarSubalgebra :=
  StarAlgEquiv.ofBijective
    (h.mulProjHom.codRestrict h.cornerStarSubalgebra h.mul_proj_mem_cornerStarSubalgebra)
    ⟨(NonUnitalStarAlgHom.injective_codRestrict h.mulProjHom h.cornerStarSubalgebra
        h.mul_proj_mem_cornerStarSubalgebra).mpr fun a₁ a₂ ha ↦ by
        have hsub : ((StarSubalgebra.inclusion h.le (a₁ - a₂) : M) : M₁) * e₁ = 0 := by
          change ((a₁ : M₁) - (a₂ : M₁)) * e₁ = 0
          rwa [sub_mul, sub_eq_zero]
        exact sub_eq_zero.mp (StarSubalgebra.inclusion_injective h.le
          ((h.eq_zero_of_mul_eq_zero _ hsub).trans
            (map_zero (StarSubalgebra.inclusion h.le)).symm)),
      fun ⟨u, hu⟩ ↦ by
        rw [mem_cornerStarSubalgebra_iff, h.cornerSet_eq_range_mulProjHom] at hu
        rcases hu with ⟨a, rfl⟩
        exact ⟨a, rfl⟩⟩

/-- Definitional unfolding of `IsBasicConstruction.mulProjCornerEquiv`. -/
lemma mulProjCornerEquiv_def (h : N.IsBasicConstruction M E e₁) :
    (h.mulProjCornerEquiv : N → h.cornerStarSubalgebra) =
      fun a : N ↦ Subtype.mk ((a : M₁) * e₁) (h.mul_proj_mem_cornerStarSubalgebra a) := (rfl)

/-- Coercion of `mulProjCornerEquiv a` to $M_1$ equals $(a : M_1) e_1$. -/
@[simp, grind =]
lemma coe_mulProjCornerEquiv_apply (h : N.IsBasicConstruction M E e₁) (a : N) :
    (h.mulProjCornerEquiv a : M₁) = (a : M₁) * e₁ := (rfl)

/-- Left inverse action of `mulProjCornerEquiv.symm` on $a e_1$. -/
@[simp, grind =]
lemma mulProjCornerEquiv_symm_mul_proj (h : N.IsBasicConstruction M E e₁) (a : N) :
    h.mulProjCornerEquiv.symm
      (Subtype.mk ((a : M₁) * e₁) (h.mul_proj_mem_cornerStarSubalgebra a)) = a :=
  h.mulProjCornerEquiv.symm_apply_apply a

/-- Action of `mulProjCornerEquiv.symm` on a corner element $e_1 x e_1$ recovers $E(x)$. -/
@[simp, grind =]
lemma coe_mulProjCornerEquiv_symm_proj_mul_proj (h : N.IsBasicConstruction M E e₁) (x : M) :
    (h.mulProjCornerEquiv.symm
      (Subtype.mk (e₁ * (x : M₁) * e₁) (mem_cornerStarSubalgebra_iff h |>.mpr ⟨x, rfl⟩)) : M₁) =
      (E x : M₁) := by
  let a : N := ⟨(E x : M₁), h.isConditionalExpectation.map_mem x⟩
  have heq :
      Subtype.mk (e₁ * (x : M₁) * e₁) (mem_cornerStarSubalgebra_iff h |>.mpr ⟨x, rfl⟩) =
        Subtype.mk ((a : M₁) * e₁) (h.mul_proj_mem_cornerStarSubalgebra a) :=
    Subtype.ext (h.covariance_left x)
  rw [heq, mulProjCornerEquiv_symm_mul_proj]

end IsBasicConstruction

/-- On any nontrivial unital $*$-algebra $M_1$, $e_1 = 0$ never satisfies `IsBasicConstruction`. -/
theorem not_isBasicConstruction_zero [Nontrivial M₁] (N M : StarSubalgebra ℂ M₁)
    (E : M →ₗ[ℂ] M) : ¬ N.IsBasicConstruction M E (0 : M₁) :=
  fun h ↦ one_ne_zero (congrArg Subtype.val (h.eq_zero_of_mul_eq_zero 1 (mul_zero 1)))

/-! ### Markov traces, Markov pull-down expectations, and the pull-down theorem -/

/-- A $\mathbb{C}$-linear functional $\tau_1 : M_1 \to \mathbb{C}$ is a *Markov trace of index
parameter $\beta > 0$* on $(M, e_1)$ if $\tau_1(1) = 1$, $\tau_1$ is tracial on $M_1$, and
$\tau_1(x e_1) = \beta^{-1} \tau_1(x)$ for all $x \in M$. -/
def IsMarkovTrace (M : StarSubalgebra ℂ M₁) (e₁ : M₁) (β : ℝ) (τ₁ : M₁ →ₗ[ℂ] ℂ) : Prop :=
  0 < β ∧ τ₁ 1 = 1 ∧ (∀ u v : M₁, τ₁ (u * v) = τ₁ (v * u)) ∧
    ∀ x ∈ M, τ₁ (x * e₁) = (β : ℂ)⁻¹ * τ₁ x

/-- Definitional unfolding of `StarSubalgebra.IsMarkovTrace`. -/
lemma isMarkovTrace_def (M : StarSubalgebra ℂ M₁) (e₁ : M₁) (β : ℝ) (τ₁ : M₁ →ₗ[ℂ] ℂ) :
    M.IsMarkovTrace e₁ β τ₁ =
      (0 < β ∧ τ₁ 1 = 1 ∧ (∀ u v : M₁, τ₁ (u * v) = τ₁ (v * u)) ∧
        ∀ x ∈ M, τ₁ (x * e₁) = (β : ℂ)⁻¹ * τ₁ x) := (rfl)

/-- Equivalence characterizing `StarSubalgebra.IsMarkovTrace`. -/
@[simp, grind =]
lemma isMarkovTrace_iff (M : StarSubalgebra ℂ M₁) (e₁ : M₁) (β : ℝ) (τ₁ : M₁ →ₗ[ℂ] ℂ) :
    M.IsMarkovTrace e₁ β τ₁ ↔
      0 < β ∧ τ₁ 1 = 1 ∧ (∀ u v : M₁, τ₁ (u * v) = τ₁ (v * u)) ∧
        ∀ x ∈ M, τ₁ (x * e₁) = (β : ℂ)⁻¹ * τ₁ x := Iff.rfl

namespace IsMarkovTrace

variable {N M : StarSubalgebra ℂ M₁} {E : M →ₗ[ℂ] M} {e₁ : M₁} {β : ℝ} {τ₁ : M₁ →ₗ[ℂ] ℂ}

/-- Positivity $0 < \beta$ of the index parameter of a Markov trace. -/
lemma pos (htr : M.IsMarkovTrace e₁ β τ₁) : 0 < β := htr.1

/-- Normalization $\tau_1(1) = 1$ of a Markov trace. -/
lemma map_one (htr : M.IsMarkovTrace e₁ β τ₁) : τ₁ 1 = 1 := htr.2.1

/-- Traciality $\tau_1(u v) = \tau_1(v u)$ of a Markov trace on $M_1$. -/
lemma map_mul_comm (htr : M.IsMarkovTrace e₁ β τ₁) (u v : M₁) : τ₁ (u * v) = τ₁ (v * u) :=
  htr.2.2.1 u v

/-- Markov identity $\tau_1(x e_1) = \beta^{-1} \tau_1(x)$ for $x \in M$. -/
lemma map_mul_proj (htr : M.IsMarkovTrace e₁ β τ₁) {x : M₁} (hx : x ∈ M) :
    τ₁ (x * e₁) = (β : ℂ)⁻¹ * τ₁ x := htr.2.2.2 x hx

/-- A Markov trace of parameter $\beta$ evaluates on $e_1$ as $\tau_1(e_1) = \beta^{-1}$. -/
theorem map_proj (htr : M.IsMarkovTrace e₁ β τ₁) : τ₁ e₁ = (β : ℂ)⁻¹ := by
  simpa [htr.map_one] using htr.map_mul_proj M.one_mem

/-- Under a Markov trace on $(M, e_1)$ in a basic construction, $E$ preserves $\tau_1|_M$. -/
theorem map_expectation_eq (htr : M.IsMarkovTrace e₁ β τ₁)
    (hbc : N.IsBasicConstruction M E e₁) (x : M) :
    τ₁ (E x : M₁) = τ₁ (x : M₁) := by
  apply mul_left_cancel₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr htr.pos.ne'))
  calc
    (β : ℂ)⁻¹ * τ₁ (E x : M₁) = τ₁ (e₁ * ((x : M₁) * e₁)) := by
      rw [← htr.map_mul_proj (E x).property, ← hbc.covariance_left x, mul_assoc]
    _ = (β : ℂ)⁻¹ * τ₁ (x : M₁) := by
      rw [htr.map_mul_comm e₁, mul_assoc, hbc.mul_proj_self, htr.map_mul_proj x.property]

end IsMarkovTrace

/-- The zero functional on $M_1$ is never a Markov trace. -/
theorem not_isMarkovTrace_zero (M : StarSubalgebra ℂ M₁) (e₁ : M₁) (β : ℝ) :
    ¬ M.IsMarkovTrace e₁ β (0 : M₁ →ₗ[ℂ] ℂ) := fun h ↦ zero_ne_one h.map_one

/-- An algebraic conditional expectation $E_M : M_1 \to M_1$ onto $M$ is a *Markov pull-down
expectation of parameter $\beta > 0$* for $e_1$ if $E_M(e_1) = \beta^{-1} 1$. -/
def IsMarkovPullDown (M : StarSubalgebra ℂ M₁) (e₁ : M₁) (β : ℝ) (E_M : M₁ →ₗ[ℂ] M₁) : Prop :=
  0 < β ∧ M.IsConditionalExpectation E_M ∧ E_M e₁ = (β : ℂ)⁻¹ • (1 : M₁)

/-- Definitional unfolding of `StarSubalgebra.IsMarkovPullDown`. -/
lemma isMarkovPullDown_def (M : StarSubalgebra ℂ M₁) (e₁ : M₁) (β : ℝ) (E_M : M₁ →ₗ[ℂ] M₁) :
    M.IsMarkovPullDown e₁ β E_M =
      (0 < β ∧ M.IsConditionalExpectation E_M ∧ E_M e₁ = (β : ℂ)⁻¹ • (1 : M₁)) := (rfl)

/-- Equivalence characterizing `StarSubalgebra.IsMarkovPullDown`. -/
@[simp, grind =]
lemma isMarkovPullDown_iff (M : StarSubalgebra ℂ M₁) (e₁ : M₁) (β : ℝ) (E_M : M₁ →ₗ[ℂ] M₁) :
    M.IsMarkovPullDown e₁ β E_M ↔
      0 < β ∧ M.IsConditionalExpectation E_M ∧ E_M e₁ = (β : ℂ)⁻¹ • (1 : M₁) := Iff.rfl

namespace IsMarkovPullDown

variable {N M : StarSubalgebra ℂ M₁} {E : M →ₗ[ℂ] M} {e₁ : M₁} {β : ℝ} {E_M : M₁ →ₗ[ℂ] M₁}

/-- Positivity $0 < \beta$ of the index parameter of a Markov pull-down expectation. -/
lemma pos (hEM : M.IsMarkovPullDown e₁ β E_M) : 0 < β := hEM.1

/-- Underlying algebraic conditional expectation onto $M$. -/
lemma isConditionalExpectation (hEM : M.IsMarkovPullDown e₁ β E_M) :
    M.IsConditionalExpectation E_M := hEM.2.1

/-- Evaluation $E_M(e_1) = \beta^{-1} 1$ of a Markov pull-down expectation on $e_1$. -/
lemma map_proj (hEM : M.IsMarkovPullDown e₁ β E_M) : E_M e₁ = (β : ℂ)⁻¹ • (1 : M₁) := hEM.2.2

/-- Bimodule pull-down formula $E_M(x e_1 y) = \beta^{-1} x y$ for $x, y \in M$. -/
theorem map_mul_proj_mul (hEM : M.IsMarkovPullDown e₁ β E_M) {x y : M₁} (hx : x ∈ M)
    (hy : y ∈ M) : E_M (x * e₁ * y) = (β : ℂ)⁻¹ • (x * y) := by
  rw [hEM.isConditionalExpectation.map_mul_mul hx e₁ hy, hEM.map_proj, mul_smul_comm, mul_one,
    smul_mul_assoc]

/-- Explicit pull-down element $\beta E_M(z e_1) \in M$ associated to $z \in M_1$. -/
def pullDownElem (hEM : M.IsMarkovPullDown e₁ β E_M) (z : M₁) : M :=
  ⟨E_M ((β : ℂ) • (z * e₁)), hEM.isConditionalExpectation.map_mem _⟩

/-- Definitional unfolding of `IsMarkovPullDown.pullDownElem`. -/
lemma pullDownElem_def (hEM : M.IsMarkovPullDown e₁ β E_M) (z : M₁) :
    hEM.pullDownElem z =
      ⟨E_M ((β : ℂ) • (z * e₁)), hEM.isConditionalExpectation.map_mem _⟩ := (rfl)

/-- Coercion of `pullDownElem z` to $M_1$ equals $E_M(\beta (z e_1))$. -/
@[simp, grind =]
lemma coe_pullDownElem_apply (hEM : M.IsMarkovPullDown e₁ β E_M) (z : M₁) :
    (hEM.pullDownElem z : M₁) = E_M ((β : ℂ) • (z * e₁)) := (rfl)

/-- Any $x \in M$ satisfying $z e_1 = x e_1$ must equal `hEM.pullDownElem z`. -/
theorem eq_pullDownElem_of_mul_proj_eq (hEM : M.IsMarkovPullDown e₁ β E_M) {z : M₁} {x : M}
    (hx : z * e₁ = (x : M₁) * e₁) : x = hEM.pullDownElem z := by
  apply Subtype.ext
  rw [coe_pullDownElem_apply, hx, map_smul,
    hEM.isConditionalExpectation.map_mul_left x.property e₁, hEM.map_proj, mul_smul_comm, mul_one,
    smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hEM.pos.ne'), one_smul]

/-- For every $z \in \mathrm{span}_{\mathbb{C}}(M e_1 M)$, $z e_1 = \beta E_M(z e_1) e_1$. -/
theorem mul_proj_eq_pullDownElem_mul_proj (hEM : M.IsMarkovPullDown e₁ β E_M)
    (hbc : N.IsBasicConstruction M E e₁) {z : M₁} (hz : z ∈ M.basicConstructionSpan e₁) :
    z * e₁ = (hEM.pullDownElem z : M₁) * e₁ := by
  have hex : ∃ x : M, z * e₁ = (x : M₁) * e₁ := by
    induction hz using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨a, b, rfl⟩
      refine ⟨a * E b, ?_⟩
      calc
        ((a : M₁) * e₁ * (b : M₁)) * e₁ = (a : M₁) * (e₁ * (b : M₁) * e₁) := by
          simp only [mul_assoc]
        _ = ((a * E b : M) : M₁) * e₁ := by
          rw [hbc.covariance_left b, MulMemClass.coe_mul, mul_assoc]
    | zero => exact ⟨0, by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨x₁, hx₁⟩; rcases ih₂ with ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, by rw [add_mul, hx₁, hx₂, AddMemClass.coe_add, add_mul]⟩
    | smul c _ _ ih =>
      rcases ih with ⟨x, hx⟩
      exact ⟨c • x, by rw [smul_mul_assoc, hx, SetLike.val_smul, smul_mul_assoc]⟩
  rcases hex with ⟨x, hx⟩
  rwa [← hEM.eq_pullDownElem_of_mul_proj_eq hx]

/-- **Pull-Down Theorem**: for every $z \in \mathrm{span}_{\mathbb{C}}(M e_1 M)$, there exists a
unique $x \in M$ satisfying $z e_1 = x e_1$, namely `hEM.pullDownElem z` ($\beta E_M(z e_1)$). -/
theorem existsUnique_mul_proj_eq (hEM : M.IsMarkovPullDown e₁ β E_M)
    (hbc : N.IsBasicConstruction M E e₁) {z : M₁} (hz : z ∈ M.basicConstructionSpan e₁) :
    ∃! x : M, z * e₁ = (x : M₁) * e₁ :=
  ⟨hEM.pullDownElem z, hEM.mul_proj_eq_pullDownElem_mul_proj hbc hz,
    fun _ hx ↦ hEM.eq_pullDownElem_of_mul_proj_eq hx⟩

end IsMarkovPullDown

/-- On any nontrivial unital $*$-algebra $M_1$, the zero map is never a Markov pull-down. -/
theorem not_isMarkovPullDown_zero [Nontrivial M₁] (M : StarSubalgebra ℂ M₁) (e₁ : M₁) (β : ℝ) :
    ¬ M.IsMarkovPullDown e₁ β (0 : M₁ →ₗ[ℂ] M₁) :=
  fun h ↦ not_isConditionalExpectation_zero M h.isConditionalExpectation

end BasicConstruction

end StarSubalgebra

/-! ### Normalized matrix traces, scalar expectations, and index-$2$ basic construction -/

namespace Matrix

section GeneralMatrixExpectation

/-- Normalized matrix trace $\tau_n(X) = n^{-1}\mathrm{tr}(X)$ as a positive linear map on
$M_n(\mathbb{C})$. -/
noncomputable def normalizedTrace (n : ℕ) : Matrix (Fin n) (Fin n) ℂ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀ (((n : ℂ)⁻¹) • Matrix.traceLinearMap (Fin n) ℂ ℂ) fun X hX ↦ by
    simp only [LinearMap.smul_apply, Matrix.traceLinearMap_apply, smul_eq_mul]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv]
    exact mul_nonneg (Complex.zero_le_real.mpr (by positivity))
      ((Matrix.tracePositiveLinearMap (Fin n) ℂ ℂ).map_nonneg hX)

/-- Definitional unfolding of `Matrix.normalizedTrace`. -/
lemma normalizedTrace_def (n : ℕ) :
    (normalizedTrace n).toLinearMap = ((n : ℂ)⁻¹) • Matrix.traceLinearMap (Fin n) ℂ ℂ := (rfl)

/-- Evaluation of `Matrix.normalizedTrace n` on a matrix $X$. -/
@[simp, grind =]
lemma normalizedTrace_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    normalizedTrace n X = (n : ℂ)⁻¹ * Matrix.trace X := (rfl)

/-- For every $n \ge 1$, `normalizedTrace n` is a tracial state on $M_n(\mathbb{C})$. -/
theorem isTracialState_normalizedTrace (n : ℕ) [NeZero n] :
    (normalizedTrace n).IsTracialState := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  exact ⟨by simp [Matrix.trace_one, inv_mul_cancel₀ hn],
    fun X Y ↦ by rw [normalizedTrace_apply, normalizedTrace_apply, Matrix.trace_mul_comm X Y]⟩

/-- For every $n \ge 1$, `normalizedTrace n` is faithful on $M_n(\mathbb{C})$. -/
theorem isFaithful_normalizedTrace (n : ℕ) [NeZero n] :
    (normalizedTrace n).IsFaithful := by
  have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  intro X hX
  rw [normalizedTrace_apply, mul_eq_zero, Matrix.star_eq_conjTranspose] at hX
  exact Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp (hX.resolve_left (inv_ne_zero hn))

/-- Normalized scalar conditional expectation $E_n(X) = n^{-1}\mathrm{tr}(X) I_n$ on
$M_n(\mathbb{C})$. -/
noncomputable def scalarExpectation (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ :=
  (Algebra.linearMap ℂ (Matrix (Fin n) (Fin n) ℂ)).comp (normalizedTrace n).toLinearMap

/-- Definitional unfolding of `Matrix.scalarExpectation`. -/
lemma scalarExpectation_def (n : ℕ) :
    scalarExpectation n =
      (Algebra.linearMap ℂ (Matrix (Fin n) (Fin n) ℂ)).comp (normalizedTrace n).toLinearMap := (rfl)

/-- Evaluation of `Matrix.scalarExpectation n` on a matrix $X$. -/
@[simp, grind =]
lemma scalarExpectation_apply (n : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    scalarExpectation n X = normalizedTrace n X • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  simp [scalarExpectation, Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]

/-- `scalarExpectation n` is a $*$-preserving conditional expectation onto $\mathbb{C} I_n$. -/
theorem isConditionalExpectation_bot_scalarExpectation (n : ℕ) [NeZero n] :
    (⊥ : StarSubalgebra ℂ (Matrix (Fin n) (Fin n) ℂ)).IsConditionalExpectation
      (scalarExpectation n) := by
  refine ⟨by rw [scalarExpectation_apply, (isTracialState_normalizedTrace n).map_one, one_smul],
    fun X ↦ StarSubalgebra.mem_bot.mpr ⟨normalizedTrace n X,
      by simp [Algebra.algebraMap_eq_smul_one]⟩, ?_, ?_⟩
  · intro X
    have htr : Matrix.trace (star X) = star (Matrix.trace X) := by
      rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, RCLike.star_def]
    rw [scalarExpectation_apply, scalarExpectation_apply, star_smul, star_one,
      normalizedTrace_apply, normalizedTrace_apply, htr, star_mul', star_inv₀]
    simp
  · intro a ha X b hb
    rcases StarSubalgebra.mem_bot.mp ha with ⟨c₁, rfl⟩
    rcases StarSubalgebra.mem_bot.mp hb with ⟨c₂, rfl⟩
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, mul_smul_comm, mul_one,
      map_smul, scalarExpectation_apply, smul_smul]
    exact congrArg (· • (1 : Matrix (Fin n) (Fin n) ℂ)) (by ring)

end GeneralMatrixExpectation

section FinTwoWitnesses

/-- The $(0, 0)$-entry vector state $X \mapsto X_{0,0}$ as a positive linear map on
$M_2(\mathbb{C})$. -/
noncomputable def diagZeroPositiveLinearMap : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ :=
  PositiveLinearMap.mk₀
    { toFun := fun X ↦ X 0 0
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    fun _ hX ↦ (Matrix.nonneg_iff_posSemidef.mp hX).diag_nonneg

/-- Definitional unfolding of `Matrix.diagZeroPositiveLinearMap`. -/
lemma diagZeroPositiveLinearMap_def :
    (diagZeroPositiveLinearMap : Matrix (Fin 2) (Fin 2) ℂ → ℂ) = fun X ↦ X 0 0 := (rfl)

/-- Evaluation of `Matrix.diagZeroPositiveLinearMap` on a $2 \times 2$ matrix $X$. -/
@[simp, grind =]
lemma diagZeroPositiveLinearMap_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    diagZeroPositiveLinearMap X = X 0 0 := (rfl)

/-- Positive and negative witnesses for `IsTracialState` on $M_2(\mathbb{C})$. -/
theorem exists_isTracialState_and_not_isTracialState_finTwo :
    (∃ τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ, τ.IsTracialState) ∧
      ∃ φ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ, ¬ φ.IsTracialState := by
  refine ⟨⟨normalizedTrace 2, isTracialState_normalizedTrace 2⟩, ⟨diagZeroPositiveLinearMap, ?_⟩⟩
  intro htr
  have hcomm := htr.map_mul_comm (Matrix.single 0 1 1) (Matrix.single 1 0 1)
  simp [Matrix.single_mul_single_same] at hcomm

/-- Positive and negative witnesses for `IsFaithful` on $M_2(\mathbb{C})$. -/
theorem exists_isFaithful_and_not_isFaithful_finTwo :
    (∃ τ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ, τ.IsFaithful) ∧
      ∃ φ : Matrix (Fin 2) (Fin 2) ℂ →ₚ[ℂ] ℂ, ¬ φ.IsFaithful := by
  refine ⟨⟨normalizedTrace 2, isFaithful_normalizedTrace 2⟩, ⟨diagZeroPositiveLinearMap, ?_⟩⟩
  intro hf
  have hzero : diagZeroPositiveLinearMap
      (star (Matrix.single 1 1 (1 : ℂ)) * Matrix.single 1 1 (1 : ℂ)) = 0 := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, Matrix.single_mul_single_same]
  have heq := congrFun (congrFun (hf _ hzero) 1) 1
  simp at heq

/-- The unital $*$-subalgebra of diagonal matrices inside $M_2(\mathbb{C})$. -/
def diagonalStarSubalgebra : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) where
  carrier := {X : Matrix (Fin 2) (Fin 2) ℂ | X 0 1 = 0 ∧ X 1 0 = 0}
  mul_mem' {X Y} hX hY := by
    refine ⟨?_, ?_⟩ <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hX.1, hX.2, hY.1, hY.2]
  one_mem' := ⟨rfl, rfl⟩
  add_mem' {X Y} hX hY := ⟨by simp [hX.1, hY.1], by simp [hX.2, hY.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  algebraMap_mem' c := ⟨by simp [Algebra.algebraMap_eq_smul_one],
    by simp [Algebra.algebraMap_eq_smul_one]⟩
  star_mem' {X} hX := ⟨by simp [Matrix.star_apply, hX.2], by simp [Matrix.star_apply, hX.1]⟩

/-- Definitional unfolding of the carrier of `Matrix.diagonalStarSubalgebra`. -/
lemma diagonalStarSubalgebra_def :
    (diagonalStarSubalgebra : Set (Matrix (Fin 2) (Fin 2) ℂ)) =
      {X : Matrix (Fin 2) (Fin 2) ℂ | X 0 1 = 0 ∧ X 1 0 = 0} := (rfl)

/-- A $2 \times 2$ matrix belongs to `diagonalStarSubalgebra` iff its off-diagonal entries
vanish. -/
@[simp, grind =]
lemma mem_diagonalStarSubalgebra_iff (X : Matrix (Fin 2) (Fin 2) ℂ) :
    X ∈ diagonalStarSubalgebra ↔ X 0 1 = 0 ∧ X 1 0 = 0 := Iff.rfl

/-- Restricted scalar conditional expectation on the diagonal $*$-subalgebra of $M_2(\mathbb{C})$.
-/
noncomputable def diagonalScalarExpectation :
    diagonalStarSubalgebra →ₗ[ℂ] diagonalStarSubalgebra :=
  ((scalarExpectation 2).comp diagonalStarSubalgebra.subtype.toLinearMap).codRestrict
    diagonalStarSubalgebra.toSubmodule fun x ↦
      ⟨by simp [scalarExpectation_apply], by simp [scalarExpectation_apply]⟩

/-- Coercion of `diagonalScalarExpectation x` to $M_2(\mathbb{C})$ equals `scalarExpectation 2 x`.
-/
@[simp, grind =]
lemma coe_diagonalScalarExpectation_apply (x : diagonalStarSubalgebra) :
    (diagonalScalarExpectation x : Matrix (Fin 2) (Fin 2) ℂ) = scalarExpectation 2 x := (rfl)

/-- The rank-one Jones projection $e_1 = \frac{1}{2}\begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$
in $M_2(\mathbb{C})$. -/
noncomputable def jonesProjectionFinTwo : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹

/-- Definitional unfolding of `Matrix.jonesProjectionFinTwo`. -/
lemma jonesProjectionFinTwo_def : jonesProjectionFinTwo = Matrix.of fun _ _ ↦ (2 : ℂ)⁻¹ := (rfl)

/-- Entrywise evaluation of `Matrix.jonesProjectionFinTwo`. -/
@[simp, grind =]
lemma jonesProjectionFinTwo_apply (i j : Fin 2) : jonesProjectionFinTwo i j = (2 : ℂ)⁻¹ := (rfl)

/-- Diagonal pinching conditional expectation $X \mapsto \mathrm{diag}(X_{0,0}, X_{1,1})$ on
$M_2(\mathbb{C})$. -/
def diagonalPinching : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := Matrix.diagonal (Matrix.diag X)
  map_add' X Y := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c X := by ext i j; by_cases h : i = j <;> simp [h]

/-- Evaluation of `Matrix.diagonalPinching` on a $2 \times 2$ matrix $X$. -/
@[simp, grind =]
lemma diagonalPinching_apply (X : Matrix (Fin 2) (Fin 2) ℂ) :
    diagonalPinching X = Matrix.diagonal (Matrix.diag X) := (rfl)

/-- Concrete index-$2$ Jones basic construction in $M_2(\mathbb{C})$:
$(\mathbb{C} I_2, D_2(\mathbb{C}), E_{\mathrm{diag}}, e_1)$ satisfies `IsBasicConstruction`. -/
theorem isBasicConstruction_bot_diagonalStarSubalgebra :
    (⊥ : StarSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ)).IsBasicConstruction
      diagonalStarSubalgebra diagonalScalarExpectation jonesProjectionFinTwo := by
  have hbot := isConditionalExpectation_bot_scalarExpectation 2
  have he₁ : IsStarProjection jonesProjectionFinTwo :=
    ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply],
      by ext i j; simp [Matrix.star_apply]⟩
  refine ⟨bot_le, ⟨Subtype.ext hbot.map_one, fun x ↦ hbot.map_mem (x : Matrix (Fin 2) (Fin 2) ℂ),
    fun x ↦ Subtype.ext (hbot.map_star _),
    fun a ha x b hb ↦ Subtype.ext (hbot.map_mul_mul ha _ hb)⟩,
    he₁, ?_, ?_, ?_⟩
  · rintro _ ⟨c, rfl⟩; exact (Algebra.commutes c jonesProjectionFinTwo).symm
  · rintro ⟨X, hX⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.trace, hX.1, hX.2]
        ring
  · rintro ⟨X, hX⟩ hmul
    apply Subtype.ext
    have h00 : X 0 0 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hX.1] using congrFun (congrFun hmul 0) 0
    have h11 : X 1 1 = 0 := by
      simpa [Matrix.mul_apply, Fin.sum_univ_two, hX.2] using congrFun (congrFun hmul 1) 0
    ext i j
    fin_cases i <;> fin_cases j <;> first | exact h00 | exact hX.1 | exact hX.2 | exact h11

/-- `diagonalPinching` is a Markov pull-down expectation of parameter $\beta = 2$ on
$(D_2(\mathbb{C}), e_1)$, and `normalizedTrace 2` is a Markov trace of parameter $\beta = 2$. -/
theorem isMarkovPullDown_diagonalPinching_and_isMarkovTrace_finTwo :
    diagonalStarSubalgebra.IsMarkovPullDown jonesProjectionFinTwo 2 diagonalPinching ∧
      diagonalStarSubalgebra.IsMarkovTrace jonesProjectionFinTwo 2
        (normalizedTrace 2).toLinearMap := by
  refine ⟨⟨two_pos, ⟨?_, fun X ↦ by simp, ?_, ?_⟩, ?_⟩, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · intro X; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.star_apply]
  · intro A hA X B hB
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, hA.1, hA.2, hB.1, hB.2]
  · ext i j; fin_cases i <;> fin_cases j <;> simp
  · have htr := isTracialState_normalizedTrace 2
    refine ⟨two_pos, htr.map_one, htr.map_mul_comm, fun X hX ↦ ?_⟩
    simp only [PositiveLinearMap.coe_toLinearMap, normalizedTrace_apply, Matrix.trace,
      Fin.sum_univ_two, Matrix.diag_apply, Matrix.mul_apply, jonesProjectionFinTwo_apply,
      hX.1, hX.2]
    norm_num
    ring

end FinTwoWitnesses

end Matrix

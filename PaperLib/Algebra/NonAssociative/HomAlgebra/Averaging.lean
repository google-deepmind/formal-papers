module

public import PaperLib.Algebra.NonAssociative.HomAlgebra.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Projection

/-!
# Averaging Operators on Hom-Algebras

This module develops the coordinate-free theory of averaging operators and idempotent operators on
Hom-algebras `(A, B, α)` over arbitrary commutative rings `R`. An averaging operator is an
`R`-linear endomorphism `P : Module.End R A` commuting with the twisting map `α` and satisfying both
left and right averaging identities `B (P x) (P y) = P (B (P x) y) = P (B x (P y))`.

We establish the single-axiom characterization on skew-symmetric Hom-algebras, the Hom-subalgebra
structure on `LinearMap.range P` and ideal-like absorption properties of `LinearMap.ker P`
(yielding a two-sided Hom-ideal when `P` is surjective), the induced Hom-Leibniz bracket
`averagingBracket B P` (`{x, y}_P = B (P x) y`) and its Hom-Lie criteria, algebraic closure
properties under linear combinations, commuting compositions, unit scalar multiples, univariate
polynomials with zero constant term (`Polynomial.aeval`), and linear equivalences, the direct-sum
characterization of idempotent averaging operators via `Submodule.projection` and `IsCompl`, and
explicit counterexample and sharpness witnesses on `R × R`.

## Main declarations

- `HomBracket.IsAveragingOp`, `HomBracket.isAveragingOp_iff`,
  `HomBracket.isAveragingOp_iff_of_isSkewSymmetric`, `HomBracket.IsIdempotentOp`,
  `HomBracket.IsIdempotentOp.sub_id`, `HomBracket.IsIdempotentOp.isCompl_range_ker`,
  `HomBracket.idempotentOpEquivIsCompl`: averaging and idempotent operators on `(A, B, α)`.
- `HomBracket.IsAveragingOp.isHomSubalgebra_range`,
  `HomBracket.IsAveragingOp.bracket_range_ker_mem_ker`,
  `HomBracket.IsAveragingOp.bracket_ker_range_mem_ker`,
  `HomBracket.IsAveragingOp.isTwoSidedHomIdeal_ker_of_surjective`: image Hom-subalgebra and kernel
  absorption/ideal properties.
- `HomBracket.averagingBracket`, `HomBracket.IsAveragingOp.isHomLeibniz_averagingBracket`,
  `HomBracket.IsAveragingOp.isMultiplicative_averagingBracket`,
  `HomBracket.IsAveragingOp.toHomFromAveragingBracket`,
  `HomBracket.IsAveragingOp.averagingBracket_self`,
  `HomBracket.IsAveragingOp.isHomLie_averagingBracket_iff`,
  `HomBracket.IsAveragingOp.isHomLie_averagingBracket_of_surjective`: induced Hom-Leibniz bracket.
- `HomBracket.isAveragingOp_sum_iff`, `HomBracket.isAveragingOp_add_iff_of_isSkewSymmetric`,
  `HomBracket.IsAveragingOp.comp`, `HomBracket.IsAveragingOp.listProd`,
  `HomBracket.IsAveragingOp.pow`, `HomBracket.IsAveragingOp.smul`,
  `HomBracket.isAveragingOp_smul_iff_of_isUnit`, `HomBracket.IsAveragingOp.pow_bracket_pow`,
  `HomBracket.IsAveragingOp.aeval_of_coeff_zero`, `HomBracket.IsAveragingOp.symm`: algebraic
  closure properties.
- `HomBracket.IsIdempotentOp.isAveragingOp_iff`,
  `HomBracket.IsIdempotentOp.isAveragingOp_iff_of_isSkewSymmetric`,
  `HomBracket.IsIdempotentOp.isAveragingOp_of_map_bracket`: direct-sum characterization of
  idempotent averaging operators and idempotent endomorphisms.
- `HomBracket.affineBracket`, `HomBracket.affineTwist`, `HomBracket.fstProjOp`,
  `HomBracket.not_isAveragingOp_affineBracket_fstProjOp_add_id`,
  `HomBracket.commuting_averagingOp_add_not_isAveragingOp`,
  `HomBracket.averagingBracket_affineBracket_fstProjOp`,
  `HomBracket.not_isHomLie_averagingBracket_affineBracket_fstProjOp`: witnesses on `R × R`.

## References

* Ismail Laraiedh, Sergei Silvestrov, *Averaging operators on $q$-deformed Witt and $q$-deformed
  $W(2,2)$ algebras*, arXiv:2304.00662 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v

namespace HomBracket

/-! ### Averaging operators and idempotent operators on Hom-algebras -/

section AveragingAndIdempotentDefs

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- An averaging operator on a Hom-algebra `(A, B, α)` is an `R`-linear endomorphism
`P : Module.End R A` commuting with `α` and satisfying both the left and right averaging identities
`B (P x) (P y) = P (B (P x) y)` and `B (P x) (P y) = P (B x (P y))`. -/
class IsAveragingOp (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) (P : Module.End R A) : Prop where
  /-- Commutation with the twisting endomorphism: `α ∘ₗ P = P ∘ₗ α`. -/
  comm_twist : α.comp P = P.comp α
  /-- Left averaging identity `B (P x) (P y) = P (B (P x) y)`. -/
  map_bracket_left : ∀ x y : A, B (P x) (P y) = P (B (P x) y)
  /-- Right averaging identity `B (P x) (P y) = P (B x (P y))`. -/
  map_bracket_right : ∀ x y : A, B (P x) (P y) = P (B x (P y))

/-- Characterization of `HomBracket.IsAveragingOp`. -/
theorem isAveragingOp_iff {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A} :
    IsAveragingOp B α P ↔
      α.comp P = P.comp α ∧
        (∀ x y : A, B (P x) (P y) = P (B (P x) y)) ∧ ∀ x y : A, B (P x) (P y) = P (B x (P y)) :=
  ⟨fun h ↦ ⟨h.comm_twist, h.map_bracket_left, h.map_bracket_right⟩,
    fun ⟨hc, hl, hr⟩ ↦ ⟨hc, hl, hr⟩⟩

/-- Propositional equality unfolding `HomBracket.IsAveragingOp`. -/
theorem isAveragingOp_def (B : A →ₗ[R] A →ₗ[R] A) (α P : Module.End R A) :
    IsAveragingOp B α P =
      (α.comp P = P.comp α ∧
        (∀ x y : A, B (P x) (P y) = P (B (P x) y)) ∧ ∀ x y : A, B (P x) (P y) = P (B x (P y))) :=
  propext isAveragingOp_iff

/-- Pointwise commutation `α (P x) = P (α x)` for an averaging operator `P`. -/
theorem IsAveragingOp.comm_twist_apply {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (x : A) : α (P x) = P (α x) :=
  LinearMap.congr_fun hP.comm_twist x

/-- Equating the left and right averaging expressions `P (B (P x) y) = P (B x (P y))`. -/
theorem IsAveragingOp.map_bracket_left_eq_right {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (x y : A) : P (B (P x) y) = P (B x (P y)) :=
  (hP.map_bracket_left x y).symm.trans (hP.map_bracket_right x y)

/-- The zero endomorphism is an averaging operator on every Hom-algebra `(A, B, α)`. -/
theorem isAveragingOp_zero (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsAveragingOp B α (0 : Module.End R A) := ⟨by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
attribute [instance] isAveragingOp_zero

/-- The identity endomorphism `LinearMap.id` is an averaging operator on every Hom-algebra
`(A, B, α)`. -/
theorem isAveragingOp_id (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsAveragingOp B α (LinearMap.id : Module.End R A) := ⟨rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
attribute [instance] isAveragingOp_id

/-- The multiplicative identity `1 : Module.End R A` is an averaging operator on every Hom-algebra
`(A, B, α)`. -/
theorem isAveragingOp_one (B : A →ₗ[R] A →ₗ[R] A) (α : Module.End R A) :
    IsAveragingOp B α (1 : Module.End R A) := isAveragingOp_id B α
attribute [instance] isAveragingOp_one

/-- On a skew-symmetric Hom-algebra, commutation with `α` and the left averaging identity suffice
to construct an averaging operator. -/
theorem IsAveragingOp.of_isSkewSymmetric {B : A →ₗ[R] A →ₗ[R] A} [IsSkewSymmetric B]
    {α P : Module.End R A} (hcomm : α.comp P = P.comp α)
    (hleft : ∀ x y : A, B (P x) (P y) = P (B (P x) y)) : IsAveragingOp B α P where
  comm_twist := hcomm
  map_bracket_left := hleft
  map_bracket_right x y := by
    rw [IsSkewSymmetric.skew_apply (B := B) x (P y), map_neg, ← hleft y x,
      IsSkewSymmetric.skew_apply (B := B) (P x) (P y)]

/-- Single-axiom simplification on skew-symmetric Hom-algebras: `P` is an averaging operator if and
only if `α ∘ₗ P = P ∘ₗ α` and `B (P x) (P y) = P (B (P x) y)` for all `x, y : A`. -/
theorem isAveragingOp_iff_of_isSkewSymmetric {B : A →ₗ[R] A →ₗ[R] A} [IsSkewSymmetric B]
    {α P : Module.End R A} :
    IsAveragingOp B α P ↔ α.comp P = P.comp α ∧ ∀ x y : A, B (P x) (P y) = P (B (P x) y) :=
  ⟨fun h ↦ ⟨h.comm_twist, h.map_bracket_left⟩,
    fun ⟨hc, hl⟩ ↦ IsAveragingOp.of_isSkewSymmetric hc hl⟩

/-- An idempotent operator with respect to a twisting map `α : Module.End R A` is an `R`-linear
endomorphism `P : Module.End R A` satisfying `α ∘ₗ P = P ∘ₗ α` and `P ∘ₗ P = P`. -/
class IsIdempotentOp (α : Module.End R A) (P : Module.End R A) : Prop where
  /-- Commutation with the twisting endomorphism: `α ∘ₗ P = P ∘ₗ α`. -/
  comm_twist : α.comp P = P.comp α
  /-- Idempotence `P ∘ₗ P = P`. -/
  idem : P.comp P = P

/-- Characterization of `HomBracket.IsIdempotentOp`. -/
theorem isIdempotentOp_iff {α P : Module.End R A} :
    IsIdempotentOp α P ↔ α.comp P = P.comp α ∧ P.comp P = P :=
  ⟨fun h ↦ ⟨h.comm_twist, h.idem⟩, fun ⟨hc, hi⟩ ↦ ⟨hc, hi⟩⟩

/-- Propositional equality unfolding `HomBracket.IsIdempotentOp`. -/
theorem isIdempotentOp_def (α P : Module.End R A) :
    IsIdempotentOp α P = (α.comp P = P.comp α ∧ P.comp P = P) := propext isIdempotentOp_iff

/-- Pointwise commutation `α (P x) = P (α x)` for an idempotent operator `P`. -/
theorem IsIdempotentOp.comm_twist_apply {α P : Module.End R A} (hP : IsIdempotentOp α P) (x : A) :
    α (P x) = P (α x) := LinearMap.congr_fun hP.comm_twist x

/-- Pointwise idempotence `P (P x) = P x` for an idempotent operator `P`. -/
theorem IsIdempotentOp.idem_apply {α P : Module.End R A} (hP : IsIdempotentOp α P) (x : A) :
    P (P x) = P x := LinearMap.congr_fun hP.idem x

/-- Every `IsIdempotentOp α P` is an idempotent element of `Module.End R A`. -/
theorem IsIdempotentOp.isIdempotentElem {α P : Module.End R A} (hP : IsIdempotentOp α P) :
    IsIdempotentElem P := hP.idem

/-- The zero endomorphism is an idempotent operator for any twisting map `α`. -/
theorem isIdempotentOp_zero (α : Module.End R A) : IsIdempotentOp α (0 : Module.End R A) :=
  ⟨by simp, by simp⟩
attribute [instance] isIdempotentOp_zero
/-- The identity endomorphism `LinearMap.id` is an idempotent operator for any twisting map `α`. -/
theorem isIdempotentOp_id (α : Module.End R A) :
    IsIdempotentOp α (LinearMap.id : Module.End R A) := ⟨rfl, rfl⟩
attribute [instance] isIdempotentOp_id

/-- For an idempotent operator `P`, `LinearMap.range P` coincides with `{x : A | P x = x}`. -/
theorem IsIdempotentOp.mem_range_iff {α P : Module.End R A} (hP : IsIdempotentOp α P) {x : A} :
    x ∈ LinearMap.range P ↔ P x = x :=
  ⟨by rintro ⟨y, rfl⟩; exact hP.idem_apply y, fun hx ↦ ⟨x, hx⟩⟩

/-- Any element in the image of an idempotent operator `P` is fixed by `P`. -/
theorem IsIdempotentOp.apply_eq_self_of_mem_range {α P : Module.End R A} (hP : IsIdempotentOp α P)
    {x : A} (hx : x ∈ LinearMap.range P) : P x = x := hP.mem_range_iff.mp hx

/-- For an idempotent operator `P`, `x - P x` lies in `LinearMap.ker P` for every `x : A`. -/
theorem IsIdempotentOp.sub_mem_ker {α P : Module.End R A} (hP : IsIdempotentOp α P) (x : A) :
    x - P x ∈ LinearMap.ker P := by rw [LinearMap.mem_ker, map_sub, hP.idem_apply, sub_self]

/-- If `P` is an idempotent operator commuting with `α`, then the complementary operator
`LinearMap.id - P` is also an idempotent operator commuting with `α`. -/
theorem IsIdempotentOp.sub_id {α P : Module.End R A} (hP : IsIdempotentOp α P) :
    IsIdempotentOp α (LinearMap.id - P) where
  comm_twist := by ext x; simp [hP.comm_twist_apply]
  idem := by ext x; simp [hP.idem_apply]

/-- For an idempotent operator `P`, the image of `LinearMap.id - P` equals `LinearMap.ker P`. -/
theorem IsIdempotentOp.range_id_sub {α P : Module.End R A} (hP : IsIdempotentOp α P) :
    LinearMap.range (LinearMap.id - P) = LinearMap.ker P := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.sub_apply, LinearMap.id_apply, LinearMap.mem_ker]
  exact ⟨by rintro ⟨y, rfl⟩; rw [map_sub, hP.idem_apply, sub_self],
    fun hx ↦ ⟨x, by rw [hx, sub_zero]⟩⟩

/-- For an idempotent operator `P`, the kernel of `LinearMap.id - P` equals `LinearMap.range P`. -/
theorem IsIdempotentOp.ker_id_sub {α P : Module.End R A} (hP : IsIdempotentOp α P) :
    LinearMap.ker (LinearMap.id - P) = LinearMap.range P := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero, eq_comm,
    hP.mem_range_iff]

/-- Every idempotent operator `P` induces an internal direct-sum decomposition
`A = LinearMap.range P ⊕ LinearMap.ker P` (`IsCompl (LinearMap.range P) (LinearMap.ker P)`). -/
theorem IsIdempotentOp.isCompl_range_ker {α P : Module.End R A} (hP : IsIdempotentOp α P) :
    IsCompl (LinearMap.range P) (LinearMap.ker P) := by
  constructor
  · rw [disjoint_iff_inf_le]; rintro x ⟨hr, hk⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker] at hk
    rw [← hP.apply_eq_self_of_mem_range hr, hk]; exact Submodule.zero_mem ⊥
  · rw [codisjoint_iff_le_sup]; intro x _; rw [Submodule.mem_sup]
    exact ⟨P x, LinearMap.mem_range_self P x, x - P x, hP.sub_mem_ker x, add_sub_cancel (P x) x⟩

/-- The image `LinearMap.range P` of an idempotent operator `P` is `α`-invariant. -/
theorem IsIdempotentOp.twist_mem_range {α P : Module.End R A} (hP : IsIdempotentOp α P) :
    ∀ x ∈ LinearMap.range P, α x ∈ LinearMap.range P := by
  rintro _ ⟨x, rfl⟩; exact ⟨α x, (hP.comm_twist_apply x).symm⟩

/-- The kernel `LinearMap.ker P` of an idempotent operator `P` is `α`-invariant. -/
theorem IsIdempotentOp.twist_mem_ker {α P : Module.End R A} (hP : IsIdempotentOp α P) :
    ∀ x ∈ LinearMap.ker P, α x ∈ LinearMap.ker P := by
  intro x hx; rw [LinearMap.mem_ker] at hx ⊢; rw [← hP.comm_twist_apply, hx, map_zero]

end AveragingAndIdempotentDefs

/-! ### Image Hom-subalgebra and kernel absorption properties -/

section SubalgebraAndIdeal

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- The image `LinearMap.range P` of an averaging operator `P` is a Hom-subalgebra of `(A, B, α)`.
Consequently, `restrictBracket B α (LinearMap.range P)` and `restrictTwist B α (LinearMap.range P)`
automatically inherit `IsSkewSymmetric`, `IsHomLie`, `IsHomLeibniz`, and `IsMultiplicative` via
their subalgebra instances. -/
theorem IsAveragingOp.isHomSubalgebra_range {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    [hP : IsAveragingOp B α P] : IsHomSubalgebra B α (LinearMap.range P) where
  bracket_mem := by rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩; exact ⟨B (P x) y, (hP.map_bracket_left x y).symm⟩
  twist_mem := by rintro _ ⟨x, rfl⟩; exact ⟨α x, (hP.comm_twist_apply x).symm⟩
attribute [instance] IsAveragingOp.isHomSubalgebra_range

/-- Alternatingness `∀ x, B x x = 0` restricts from `(A, B, α)` to the image Hom-subalgebra
`LinearMap.range P` of any averaging operator `P`. -/
theorem IsAveragingOp.restrict_range_self_eq_zero {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    [IsAveragingOp B α P] (halt : ∀ x : A, B x x = 0) (x : LinearMap.range P) :
    restrictBracket B α (LinearMap.range P) x x = 0 := Subtype.ext (halt x.val)

/-- The kernel `LinearMap.ker P` of an averaging operator `P` is invariant under `α`. -/
theorem IsAveragingOp.twist_mem_ker {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) {x : A} (hx : x ∈ LinearMap.ker P) : α x ∈ LinearMap.ker P := by
  rw [LinearMap.mem_ker] at hx ⊢
  rw [← hP.comm_twist_apply, hx, map_zero]

/-- Left multiplication of `LinearMap.ker P` by `LinearMap.range P` lands in `LinearMap.ker P`:
`B (P(A), ker P) ⊆ ker P`. -/
theorem IsAveragingOp.bracket_range_ker_mem_ker {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) {u z : A} (hu : u ∈ LinearMap.range P)
    (hz : z ∈ LinearMap.ker P) : B u z ∈ LinearMap.ker P := by
  rcases hu with ⟨x, rfl⟩
  rw [LinearMap.mem_ker] at hz ⊢
  rw [← hP.map_bracket_left, hz, map_zero]

/-- Right multiplication of `LinearMap.ker P` by `LinearMap.range P` lands in `LinearMap.ker P`:
`B (ker P, P(A)) ⊆ ker P`. -/
theorem IsAveragingOp.bracket_ker_range_mem_ker {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) {z u : A} (hz : z ∈ LinearMap.ker P)
    (hu : u ∈ LinearMap.range P) : B z u ∈ LinearMap.ker P := by
  rcases hu with ⟨x, rfl⟩
  rw [LinearMap.mem_ker] at hz ⊢
  rw [← hP.map_bracket_right, hz, map_zero, LinearMap.zero_apply]

/-- When an averaging operator `P` is surjective, `LinearMap.ker P` is a two-sided Hom-ideal of
`(A, B, α)`. -/
theorem IsAveragingOp.isTwoSidedHomIdeal_ker_of_surjective {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} (hP : IsAveragingOp B α P) (hsurj : Function.Surjective P) :
    IsTwoSidedHomIdeal B α (LinearMap.ker P) where
  bracket_mem_left x _ hz := hP.bracket_range_ker_mem_ker (hsurj x) hz
  bracket_mem_right _ hz y := hP.bracket_ker_range_mem_ker hz (hsurj y)
  twist_mem _ hz := hP.twist_mem_ker hz

/-- When an averaging operator `P` is surjective, `B (P x) y = P (B x y)` for all `x, y : A`. -/
theorem IsAveragingOp.bracket_left_eq_map_of_surjective {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} (hP : IsAveragingOp B α P) (hsurj : Function.Surjective P) (x y : A) :
    B (P x) y = P (B x y) := by
  rcases hsurj y with ⟨y', rfl⟩
  exact hP.map_bracket_right x y'

/-- When an averaging operator `P` is surjective, `B x (P y) = P (B x y)` for all `x, y : A`. -/
theorem IsAveragingOp.bracket_right_eq_map_of_surjective {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} (hP : IsAveragingOp B α P) (hsurj : Function.Surjective P) (x y : A) :
    B x (P y) = P (B x y) := by
  rcases hsurj x with ⟨x', rfl⟩
  exact hP.map_bracket_left x' y

/-- When an averaging operator `P` is surjective, `B (P x) y = B x (P y)` for all `x, y : A`
(making `P` a centroid element of `(A, B)`). -/
theorem IsAveragingOp.bracket_left_eq_bracket_right_of_surjective {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} (hP : IsAveragingOp B α P) (hsurj : Function.Surjective P) (x y : A) :
    B (P x) y = B x (P y) :=
  (hP.bracket_left_eq_map_of_surjective hsurj x y).trans
    (hP.bracket_right_eq_map_of_surjective hsurj x y).symm

end SubalgebraAndIdeal

/-! ### Averaging-induced Hom-Leibniz bracket and Hom-Lie criteria -/

section InducedLeibnizBracket

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- The `R`-bilinear bracket `{x, y}_P = B (P x) y` induced on `A` by an endomorphism
`P : Module.End R A`. -/
@[expose]
def averagingBracket (B : A →ₗ[R] A →ₗ[R] A) (P : Module.End R A) : A →ₗ[R] A →ₗ[R] A := B.comp P

/-- Unfolding `HomBracket.averagingBracket` as `B.comp P`. -/
theorem averagingBracket_def (B : A →ₗ[R] A →ₗ[R] A) (P : Module.End R A) :
    averagingBracket B P = B.comp P := rfl

@[simp, grind =] theorem averagingBracket_apply (B : A →ₗ[R] A →ₗ[R] A) (P : Module.End R A)
    (x y : A) : averagingBracket B P x y = B (P x) y := rfl

/-- If `(A, B, α)` is a Hom-Leibniz algebra and `P` is an averaging operator on `(A, B, α)`, then
`(A, averagingBracket B P, α)` is a Hom-Leibniz algebra. -/
theorem IsAveragingOp.isHomLeibniz_averagingBracket {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} [hL : IsHomLeibniz B α] [hP : IsAveragingOp B α P] :
    IsHomLeibniz (averagingBracket B P) α where
  hom_leibniz x y z := by
    simp only [averagingBracket_apply, ← hP.comm_twist_apply, ← hP.map_bracket_left]
    exact hL.hom_leibniz (P x) (P y) z
attribute [instance] IsAveragingOp.isHomLeibniz_averagingBracket

/-- If `(A, B, α)` is multiplicative and `P` is an averaging operator on `(A, B, α)`, then
`(A, averagingBracket B P, α)` is also multiplicative. -/
theorem IsAveragingOp.isMultiplicative_averagingBracket {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} [hM : IsMultiplicative B α] [hP : IsAveragingOp B α P] :
    IsMultiplicative (averagingBracket B P) α where
  map_bracket x y := by
    simp only [averagingBracket_apply]
    rw [hM.map_bracket (P x) y, hP.comm_twist_apply]
attribute [instance] IsAveragingOp.isMultiplicative_averagingBracket

/-- Any averaging operator `P` on `(A, B, α)` defines a bundled Hom-algebra homomorphism from
`(A, averagingBracket B P, α)` to `(A, B, α)`. -/
@[expose]
def IsAveragingOp.toHomFromAveragingBracket (B : A →ₗ[R] A →ₗ[R] A) (α P : Module.End R A)
    [hP : IsAveragingOp B α P] : Hom (averagingBracket B P) α B α where
  toLinearMap := P
  map_bracket' x y := (hP.map_bracket_left x y).symm
  comm_twist' x := (hP.comm_twist_apply x).symm

@[simp, grind =] theorem IsAveragingOp.toHomFromAveragingBracket_apply (B : A →ₗ[R] A →ₗ[R] A)
    (α P : Module.End R A) [IsAveragingOp B α P] (x : A) :
    IsAveragingOp.toHomFromAveragingBracket B α P x = P x := rfl

@[simp] theorem IsAveragingOp.toLinearMap_toHomFromAveragingBracket (B : A →ₗ[R] A →ₗ[R] A)
    (α P : Module.End R A) [IsAveragingOp B α P] :
    (IsAveragingOp.toHomFromAveragingBracket B α P : A →ₗ[R] A) = P := rfl

/-- Any averaging operator `P` on `(A, B, α)` remains an averaging operator on the induced
Hom-algebra `(A, averagingBracket B P, α)`. -/
theorem IsAveragingOp.averagingBracket_self {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    [hP : IsAveragingOp B α P] : IsAveragingOp (averagingBracket B P) α P where
  comm_twist := hP.comm_twist
  map_bracket_left x y := hP.map_bracket_left (P x) y
  map_bracket_right x y := hP.map_bracket_right (P x) y
attribute [instance] IsAveragingOp.averagingBracket_self

/-- For an averaging operator `P` on a Hom-Leibniz algebra `(A, B, α)`, the induced Hom-Leibniz
algebra `(A, averagingBracket B P, α)` is a Hom-Lie algebra if and only if
`B (P x) y = -B (P y) x` for all `x, y : A`. -/
theorem IsAveragingOp.isHomLie_averagingBracket_iff {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} [IsHomLeibniz B α] [IsAveragingOp B α P] :
    IsHomLie (averagingBracket B P) α ↔ ∀ x y : A, B (P x) y = -B (P y) x := by
  rw [isHomLie_iff_isSkewSymmetric_and_isHomLeibniz, isSkewSymmetric_iff]
  exact ⟨fun ⟨hs, _⟩ x y ↦ hs x y,
    fun hs ↦ ⟨hs, IsAveragingOp.isHomLeibniz_averagingBracket⟩⟩

/-- For an averaging operator `P` on a Hom-Leibniz algebra `(A, B, α)`, the induced Hom-Leibniz
algebra `(A, averagingBracket B P, α)` is an alternating Hom-Lie algebra if and only if
`B (P x) x = 0` for all `x : A`. -/
theorem IsAveragingOp.isHomLie_and_self_eq_zero_averagingBracket_iff {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} [IsHomLeibniz B α] [IsAveragingOp B α P] :
    (IsHomLie (averagingBracket B P) α ∧ ∀ x : A, averagingBracket B P x x = 0) ↔
      ∀ x : A, B (P x) x = 0 := by
  rw [IsAveragingOp.isHomLie_averagingBracket_iff]
  refine ⟨fun ⟨_, halt⟩ x ↦ halt x, fun halt ↦ ⟨fun x y ↦ ?_, halt⟩⟩
  have hsum : B (P (x + y)) (x + y) = 0 := halt (x + y)
  rw [map_add P x y, map_add B (P x) (P y), LinearMap.add_apply,
    map_add (B (P x)) x y, map_add (B (P y)) x y, halt x, halt y, zero_add, add_zero] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- If `(A, B, α)` is a Hom-Lie algebra and `P` is a surjective averaging operator on `(A, B, α)`,
then `(A, averagingBracket B P, α)` is a Hom-Lie algebra. -/
theorem IsAveragingOp.isHomLie_averagingBracket_of_surjective {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} [IsHomLie B α] (hP : IsAveragingOp B α P)
    (hsurj : Function.Surjective P) : IsHomLie (averagingBracket B P) α := by
  rw [IsAveragingOp.isHomLie_averagingBracket_iff]
  intro x y
  rw [hP.bracket_left_eq_map_of_surjective hsurj x y,
    hP.bracket_left_eq_map_of_surjective hsurj y x,
    IsSkewSymmetric.skew_apply (B := B) x y, map_neg]

/-- If `P` is a surjective averaging operator on an alternating Hom-algebra `(A, B, α)`, then the
induced bracket `averagingBracket B P` is also alternating. -/
theorem IsAveragingOp.averagingBracket_self_eq_zero_of_surjective {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} (hP : IsAveragingOp B α P) (hsurj : Function.Surjective P)
    (halt : ∀ x : A, B x x = 0) (x : A) : averagingBracket B P x x = 0 := by
  rw [averagingBracket_apply, hP.bracket_left_eq_map_of_surjective hsurj x x, halt x, map_zero]

end InducedLeibnizBracket

/-! ### Algebraic closure properties of averaging operators -/

section AlgebraicClosure

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

private lemma sum_smul_comm_twist {ι : Type*} (s : Finset ι) (c : ι → R)
    (P : ι → Module.End R A) {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (hP : ∀ j ∈ s, IsAveragingOp B α (P j)) :
    α.comp (∑ j ∈ s, c j • P j) = (∑ j ∈ s, c j • P j).comp α := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [(hP j hj).comm_twist_apply]

private lemma sum_smul_expand_left {ι : Type*} (s : Finset ι) (c : ι → R)
    (P : ι → Module.End R A) (B : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    (∑ j ∈ s, c j • P j) (B ((∑ k ∈ s, c k • P k) x) y) =
      (∑ j ∈ s, (c j * c j) • P j (B (P j x) y)) +
        ∑ p ∈ s.offDiag, (c p.1 * c p.2) • P p.1 (B (P p.2 x) y) := by
  classical
  have hprod : (∑ j ∈ s, c j • P j) (B ((∑ k ∈ s, c k • P k) x) y) =
      ∑ p ∈ s ×ˢ s, (c p.1 * c p.2) • P p.1 (B (P p.2 x) y) := by
    rw [Finset.sum_product, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_sum, LinearMap.sum_apply, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul, smul_smul]
  rw [hprod, ← s.diag_union_offDiag, Finset.sum_union s.disjoint_diag_offDiag]
  congr 1; simp [Finset.diag]

private lemma sum_smul_expand_mid {ι : Type*} (s : Finset ι) (c : ι → R)
    (P : ι → Module.End R A) (B : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    B ((∑ j ∈ s, c j • P j) x) ((∑ k ∈ s, c k • P k) y) =
      (∑ j ∈ s, (c j * c j) • B (P j x) (P j y)) +
        ∑ p ∈ s.offDiag, (c p.1 * c p.2) • B (P p.1 x) (P p.2 y) := by
  classical
  have hprod : B ((∑ j ∈ s, c j • P j) x) ((∑ k ∈ s, c k • P k) y) =
      ∑ p ∈ s ×ˢ s, (c p.1 * c p.2) • B (P p.1 x) (P p.2 y) := by
    rw [Finset.sum_product, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, map_smul, LinearMap.smul_apply, LinearMap.sum_apply, map_sum,
      Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, map_smul, smul_smul]
  rw [hprod, ← s.diag_union_offDiag, Finset.sum_union s.disjoint_diag_offDiag]
  congr 1; simp [Finset.diag]

private lemma sum_smul_expand_right {ι : Type*} (s : Finset ι) (c : ι → R)
    (P : ι → Module.End R A) (B : A →ₗ[R] A →ₗ[R] A) (x y : A) :
    (∑ j ∈ s, c j • P j) (B x ((∑ k ∈ s, c k • P k) y)) =
      (∑ j ∈ s, (c j * c j) • P j (B x (P j y))) +
        ∑ p ∈ s.offDiag, (c p.1 * c p.2) • P p.1 (B x (P p.2 y)) := by
  classical
  have hprod : (∑ j ∈ s, c j • P j) (B x ((∑ k ∈ s, c k • P k) y)) =
      ∑ p ∈ s ×ˢ s, (c p.1 * c p.2) • P p.1 (B x (P p.2 y)) := by
    rw [Finset.sum_product, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.smul_apply, LinearMap.sum_apply, map_sum, map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.smul_apply, map_smul, map_smul, smul_smul]
  rw [hprod, ← s.diag_union_offDiag, Finset.sum_union s.disjoint_diag_offDiag]
  congr 1; simp [Finset.diag]

/-- Cross-term characterization of linear combinations of averaging operators: for averaging
operators `P j` (`j ∈ s`) and scalars `c j : R`, the linear combination `∑ j ∈ s, c j • P j` is an
averaging operator on `(A, B, α)` if and only if the three off-diagonal cross-term sums coincide
for all `x, y : A`. -/
theorem isAveragingOp_sum_iff {ι : Type*} {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (s : Finset ι) (c : ι → R) (P : ι → Module.End R A)
    (hP : ∀ j ∈ s, IsAveragingOp B α (P j)) :
    IsAveragingOp B α (∑ j ∈ s, c j • P j) ↔
      (∀ x y : A,
        ∑ p ∈ s.offDiag, (c p.1 * c p.2) • P p.1 (B (P p.2 x) y) =
          ∑ p ∈ s.offDiag, (c p.1 * c p.2) • B (P p.1 x) (P p.2 y)) ∧
      (∀ x y : A,
        ∑ p ∈ s.offDiag, (c p.1 * c p.2) • P p.1 (B x (P p.2 y)) =
          ∑ p ∈ s.offDiag, (c p.1 * c p.2) • B (P p.1 x) (P p.2 y)) := by
  rw [isAveragingOp_iff]
  have hcomm := sum_smul_comm_twist s c P hP
  have hdiagL : ∀ x y : A,
      ∑ j ∈ s, (c j * c j) • B (P j x) (P j y) =
        ∑ j ∈ s, (c j * c j) • P j (B (P j x) y) := fun x y ↦
    Finset.sum_congr rfl fun j hj ↦ by rw [(hP j hj).map_bracket_left]
  have hdiagR : ∀ x y : A,
      ∑ j ∈ s, (c j * c j) • B (P j x) (P j y) =
        ∑ j ∈ s, (c j * c j) • P j (B x (P j y)) := fun x y ↦
    Finset.sum_congr rfl fun j hj ↦ by rw [(hP j hj).map_bracket_right]
  refine ⟨fun ⟨_, hl, hr⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hl, hr⟩ ↦ ⟨hcomm, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · have h := (hl x y).symm
    rw [sum_smul_expand_left, sum_smul_expand_mid, hdiagL] at h
    exact add_left_cancel h
  · have h := (hr x y).symm
    rw [sum_smul_expand_right, sum_smul_expand_mid, hdiagR] at h
    exact add_left_cancel h
  · rw [sum_smul_expand_mid, sum_smul_expand_left, hdiagL, hl x y]
  · rw [sum_smul_expand_mid, sum_smul_expand_right, hdiagR, hr x y]

/-- Single-equation cross-term criterion for linear combinations of averaging operators on a
skew-symmetric Hom-algebra. -/
theorem isAveragingOp_sum_iff_of_isSkewSymmetric {ι : Type*} {B : A →ₗ[R] A →ₗ[R] A}
    [IsSkewSymmetric B] {α : Module.End R A} (s : Finset ι) (c : ι → R)
    (P : ι → Module.End R A) (hP : ∀ j ∈ s, IsAveragingOp B α (P j)) :
    IsAveragingOp B α (∑ j ∈ s, c j • P j) ↔
      ∀ x y : A,
        ∑ p ∈ s.offDiag, (c p.1 * c p.2) • P p.1 (B (P p.2 x) y) =
          ∑ p ∈ s.offDiag, (c p.1 * c p.2) • B (P p.1 x) (P p.2 y) := by
  rw [isAveragingOp_iff_of_isSkewSymmetric]
  have hcomm := sum_smul_comm_twist s c P hP
  have hdiagL : ∀ x y : A,
      ∑ j ∈ s, (c j * c j) • B (P j x) (P j y) =
        ∑ j ∈ s, (c j * c j) • P j (B (P j x) y) := fun x y ↦
    Finset.sum_congr rfl fun j hj ↦ by rw [(hP j hj).map_bracket_left]
  refine ⟨fun ⟨_, hl⟩ x y ↦ ?_, fun hl ↦ ⟨hcomm, fun x y ↦ ?_⟩⟩
  · have h := (hl x y).symm
    rw [sum_smul_expand_left, sum_smul_expand_mid, hdiagL] at h
    exact add_left_cancel h
  · rw [sum_smul_expand_mid, sum_smul_expand_left, hdiagL, hl x y]

/-- Binary sum specialization (`n = 2`, `λ₁ = λ₂ = 1`): the sum `P + Q` of two averaging operators
is an averaging operator if and only if both symmetric cross-compatibility identities hold. -/
theorem isAveragingOp_add_iff {B : A →ₗ[R] A →ₗ[R] A} {α P Q : Module.End R A}
    (hP : IsAveragingOp B α P) (hQ : IsAveragingOp B α Q) :
    IsAveragingOp B α (P + Q) ↔
      (∀ x y : A, P (B (Q x) y) + Q (B (P x) y) = B (P x) (Q y) + B (Q x) (P y)) ∧
        ∀ x y : A, P (B x (Q y)) + Q (B x (P y)) = B (P x) (Q y) + B (Q x) (P y) := by
  rw [isAveragingOp_iff]
  have hcomm : α.comp (P + Q) = (P + Q).comp α := by
    ext x; simp [hP.comm_twist_apply, hQ.comm_twist_apply]
  have hexpL : ∀ x y : A, (P + Q) (B ((P + Q) x) y) =
      (B (P x) (P y) + B (Q x) (Q y)) + (P (B (Q x) y) + Q (B (P x) y)) := fun x y ↦ by
    simp only [LinearMap.add_apply, map_add, ← hP.map_bracket_left, ← hQ.map_bracket_left]; abel
  have hexpM : ∀ x y : A, B ((P + Q) x) ((P + Q) y) =
      (B (P x) (P y) + B (Q x) (Q y)) + (B (P x) (Q y) + B (Q x) (P y)) := fun x y ↦ by
    simp only [LinearMap.add_apply, map_add]; abel
  have hexpR : ∀ x y : A, (P + Q) (B x ((P + Q) y)) =
      (B (P x) (P y) + B (Q x) (Q y)) + (P (B x (Q y)) + Q (B x (P y))) := fun x y ↦ by
    simp only [LinearMap.add_apply, map_add, ← hP.map_bracket_right, ← hQ.map_bracket_right]; abel
  refine ⟨fun ⟨_, hl, hr⟩ ↦ ⟨fun x y ↦ ?_, fun x y ↦ ?_⟩,
    fun ⟨hl, hr⟩ ↦ ⟨hcomm, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · exact add_left_cancel ((hexpL x y).symm.trans ((hl x y).symm.trans (hexpM x y)))
  · exact add_left_cancel ((hexpR x y).symm.trans ((hr x y).symm.trans (hexpM x y)))
  · rw [hexpM, hexpL, hl x y]
  · rw [hexpM, hexpR, hr x y]

/-- Binary sum specialization on skew-symmetric Hom-algebras: `P + Q` is an averaging operator if
and only if `P (B (Q x) y) + Q (B (P x) y) = B (P x) (Q y) + B (Q x) (P y)` for all `x, y : A`. -/
theorem isAveragingOp_add_iff_of_isSkewSymmetric {B : A →ₗ[R] A →ₗ[R] A} [IsSkewSymmetric B]
    {α P Q : Module.End R A} (hP : IsAveragingOp B α P) (hQ : IsAveragingOp B α Q) :
    IsAveragingOp B α (P + Q) ↔
      ∀ x y : A, P (B (Q x) y) + Q (B (P x) y) = B (P x) (Q y) + B (Q x) (P y) := by
  rw [isAveragingOp_add_iff hP hQ]
  refine ⟨fun h ↦ h.1, fun hl ↦ ⟨hl, fun x y ↦ ?_⟩⟩
  have h := congrArg Neg.neg (hl y x)
  simp only [IsSkewSymmetric.skew_apply (B := B) (Q y) x,
    IsSkewSymmetric.skew_apply (B := B) (P y) x, IsSkewSymmetric.skew_apply (B := B) (P y) (Q x),
    IsSkewSymmetric.skew_apply (B := B) (Q y) (P x), map_neg, neg_add_rev, neg_neg] at h
  exact (add_comm _ _).trans h

/-- The composition `P.comp Q` of two commuting averaging operators (`P ∘ₗ Q = Q ∘ₗ P`) is an
averaging operator. -/
theorem IsAveragingOp.comp {B : A →ₗ[R] A →ₗ[R] A} {α P Q : Module.End R A}
    (hP : IsAveragingOp B α P) (hQ : IsAveragingOp B α Q) (hPQ : P.comp Q = Q.comp P) :
    IsAveragingOp B α (P.comp Q) where
  comm_twist := by ext x; simp [hP.comm_twist_apply, hQ.comm_twist_apply]
  map_bracket_left x y := by
    have hcomm_x : Q (P x) = P (Q x) := (LinearMap.congr_fun hPQ x).symm
    calc B (P (Q x)) (P (Q y))
        = P (B (P (Q x)) (Q y)) := hP.map_bracket_left (Q x) (Q y)
      _ = P (B (Q (P x)) (Q y)) := by rw [hcomm_x]
      _ = P (Q (B (Q (P x)) y)) := by rw [hQ.map_bracket_left (P x) y]
      _ = P (Q (B (P (Q x)) y)) := by rw [hcomm_x]
  map_bracket_right x y := by
    have hcomm_y : Q (P y) = P (Q y) := (LinearMap.congr_fun hPQ y).symm
    calc B (P (Q x)) (P (Q y))
        = P (B (Q x) (P (Q y))) := hP.map_bracket_right (Q x) (Q y)
      _ = P (B (Q x) (Q (P y))) := by rw [hcomm_y]
      _ = P (Q (B x (Q (P y)))) := by rw [hQ.map_bracket_right x (P y)]
      _ = P (Q (B x (P (Q y)))) := by rw [hcomm_y]

/-- Ring-multiplication form of `IsAveragingOp.comp` in `Module.End R A`. -/
theorem IsAveragingOp.mul {B : A →ₗ[R] A →ₗ[R] A} {α P Q : Module.End R A}
    (hP : IsAveragingOp B α P) (hQ : IsAveragingOp B α Q) (hPQ : Commute P Q) :
    IsAveragingOp B α (P * Q) := hP.comp hQ hPQ

/-- The product (iterated composition) `l.prod` of any list of pairwise commuting averaging
operators on `(A, B, α)` is an averaging operator on `(A, B, α)`. -/
theorem IsAveragingOp.listProd {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (l : List (Module.End R A)) (hP : ∀ P ∈ l, IsAveragingOp B α P)
    (hcomm : ∀ P ∈ l, ∀ Q ∈ l, P.comp Q = Q.comp P) : IsAveragingOp B α l.prod := by
  induction l with
  | nil => rw [List.prod_nil]; exact isAveragingOp_one B α
  | cons hd tl ih =>
    rw [List.prod_cons]
    have hhd : IsAveragingOp B α hd := hP hd List.mem_cons_self
    have htl : IsAveragingOp B α tl.prod :=
      ih (fun Q hQ ↦ hP Q (List.mem_cons_of_mem hd hQ))
        (fun P₁ hP₁ P₂ hP₂ ↦
          hcomm P₁ (List.mem_cons_of_mem hd hP₁) P₂ (List.mem_cons_of_mem hd hP₂))
    have hcomm_prod : Commute hd tl.prod :=
      Commute.list_prod_right tl hd fun Q hQ ↦
        hcomm hd List.mem_cons_self Q (List.mem_cons_of_mem hd hQ)
    exact hhd.mul htl hcomm_prod

/-- Every natural-number power `P ^ n` (`n : ℕ`) of an averaging operator `P` on `(A, B, α)` is an
averaging operator on `(A, B, α)`. -/
theorem IsAveragingOp.pow {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (n : ℕ) : IsAveragingOp B α (P ^ n) := by
  induction n with
  | zero => rw [pow_zero]; exact isAveragingOp_one B α
  | succ k ih => rw [pow_succ]; exact ih.mul hP (Commute.pow_left rfl k)

/-- Scalar multiples `c • P` of an averaging operator `P` are averaging operators. -/
theorem IsAveragingOp.smul {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (c : R) : IsAveragingOp B α (c • P) where
  comm_twist := by ext x; simp [hP.comm_twist_apply]
  map_bracket_left x y := by
    simp only [LinearMap.smul_apply, map_smul, smul_smul, ← hP.map_bracket_left]
  map_bracket_right x y := by
    simp only [LinearMap.smul_apply, map_smul, smul_smul, ← hP.map_bracket_right]

/-- For every unit scalar `c : R`, `c • P` is an averaging operator if and only if `P` is an
averaging operator. -/
theorem isAveragingOp_smul_iff_of_isUnit {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    {c : R} (hc : IsUnit c) : IsAveragingOp B α (c • P) ↔ IsAveragingOp B α P := by
  rcases hc with ⟨u, rfl⟩
  exact ⟨fun h ↦ by simpa [smul_smul] using h.smul (↑u⁻¹ : R), fun h ↦ h.smul ↑u⟩

private lemma pow_succ_apply (P : Module.End R A) (n : ℕ) (x : A) :
    (P ^ (n + 1)) x = P ((P ^ n) x) := by rw [pow_succ', mul_apply_eq_comp]

private lemma bracket_pow_succ_eq_pow_bracket {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (m r : ℕ) (x y : A) :
    B ((P ^ (m + 1)) x) ((P ^ (r + 1)) y) = (P ^ (m + r)) (B (P x) (P y)) := by
  induction m with
  | zero =>
    rw [zero_add, zero_add, pow_one]
    induction r with
    | zero => rw [pow_one, pow_zero, one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ_apply P (k + 1) y, hP.map_bracket_left x ((P ^ (k + 1)) y), ih,
        ← pow_succ_apply P k]
  | succ s ih =>
    rw [pow_succ_apply P (s + 1) x, pow_succ_apply P r y,
      hP.map_bracket_right ((P ^ (s + 1)) x) ((P ^ r) y), ← pow_succ_apply P r y, ih,
      ← pow_succ_apply P (s + r), Nat.succ_add]

/-- Positive powers of an averaging operator commute across the two slots of the bilinear bracket:
`B ((P ^ (m + 1)) x) ((P ^ (r + 1)) y) = B ((P ^ (r + 1)) x) ((P ^ (m + 1)) y)`. -/
theorem IsAveragingOp.bracket_pow_succ_comm {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (m r : ℕ) (x y : A) :
    B ((P ^ (m + 1)) x) ((P ^ (r + 1)) y) = B ((P ^ (r + 1)) x) ((P ^ (m + 1)) y) := by
  rw [bracket_pow_succ_eq_pow_bracket hP m r x y, bracket_pow_succ_eq_pow_bracket hP r m x y,
    Nat.add_comm]

/-- Left mixed-power identity `(P ^ (m + 1)) (B ((P ^ (r + 1)) x) y) =
B ((P ^ (m + 1)) x) ((P ^ (r + 1)) y)` for any averaging operator `P`. -/
theorem IsAveragingOp.pow_succ_map_bracket_left {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (m r : ℕ) (x y : A) :
    (P ^ (m + 1)) (B ((P ^ (r + 1)) x) y) = B ((P ^ (m + 1)) x) ((P ^ (r + 1)) y) := by
  have hstep : ∀ k : ℕ, (P ^ (k + 1)) (B ((P ^ (r + 1)) x) y) =
      B ((P ^ (r + 1)) x) ((P ^ (k + 1)) y) := fun k ↦ by
    induction k with
    | zero => rw [pow_one, pow_succ_apply P r x, ← hP.map_bracket_left ((P ^ r) x) y]
    | succ k ih =>
      rw [pow_succ_apply P (k + 1), ih, pow_succ_apply P r x,
        ← hP.map_bracket_left ((P ^ r) x) ((P ^ (k + 1)) y), ← pow_succ_apply P (k + 1) y]
  exact (hstep m).trans (hP.bracket_pow_succ_comm r m x y)

/-- Right mixed-power identity `(P ^ (m + 1)) (B x ((P ^ (r + 1)) y)) =
B ((P ^ (m + 1)) x) ((P ^ (r + 1)) y)` for any averaging operator `P`. -/
theorem IsAveragingOp.pow_succ_map_bracket_right {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (m r : ℕ) (x y : A) :
    (P ^ (m + 1)) (B x ((P ^ (r + 1)) y)) = B ((P ^ (m + 1)) x) ((P ^ (r + 1)) y) := by
  induction m with
  | zero => rw [pow_one, pow_succ_apply P r y, ← hP.map_bracket_right x ((P ^ r) y)]
  | succ k ih =>
    rw [pow_succ_apply P (k + 1), ih, pow_succ_apply P r y,
      ← hP.map_bracket_right ((P ^ (k + 1)) x) ((P ^ r) y), ← pow_succ_apply P (k + 1) x]

/-- Combined four-term mixed-power averaging chain for positive exponents `m + 1` and `r + 1`. -/
theorem IsAveragingOp.pow_bracket_pow {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (m r : ℕ) (x y : A) :
    (P ^ (m + 1)) (B ((P ^ (r + 1)) x) y) = B ((P ^ (m + 1)) x) ((P ^ (r + 1)) y) ∧
      B ((P ^ (m + 1)) x) ((P ^ (r + 1)) y) = (P ^ (m + 1)) (B x ((P ^ (r + 1)) y)) ∧
      (P ^ (m + 1)) (B x ((P ^ (r + 1)) y)) = B ((P ^ (r + 1)) x) ((P ^ (m + 1)) y) :=
  ⟨hP.pow_succ_map_bracket_left m r x y,
    (hP.pow_succ_map_bracket_right m r x y).symm,
    (hP.pow_succ_map_bracket_right m r x y).trans (hP.bracket_pow_succ_comm m r x y)⟩

/-- Univariate polynomial closure without constant term: for any averaging operator `P` on
`(A, B, α)` and any polynomial `F : Polynomial R` with `F.coeff 0 = 0`, the evaluated operator
`Polynomial.aeval P F` is an averaging operator on `(A, B, α)`. -/
theorem IsAveragingOp.aeval_of_coeff_zero {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsAveragingOp B α P) (F : Polynomial R) (hF : F.coeff 0 = 0) :
    IsAveragingOp B α (Polynomial.aeval P F) := by
  have haeval : Polynomial.aeval P F = ∑ i ∈ F.support, F.coeff i • P ^ i := by
    conv_lhs => rw [Polynomial.as_sum_support_C_mul_X_pow F]
    simp only [map_sum, map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.smul_def]
  rw [haeval, isAveragingOp_sum_iff F.support (fun i ↦ F.coeff i) (fun i ↦ P ^ i)
    (fun i _ ↦ hP.pow i)]
  have hpos : ∀ {i : ℕ}, i ∈ F.support → i - 1 + 1 = i := fun {i} hi ↦ by
    have hne : i ≠ 0 := by rintro rfl; exact Polynomial.mem_support_iff.mp hi hF
    exact Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hne)
  refine ⟨fun x y ↦ Finset.sum_congr rfl fun p hp ↦ ?_,
    fun x y ↦ Finset.sum_congr rfl fun p hp ↦ ?_⟩
  · rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, _⟩
    rw [← hpos hp1, ← hpos hp2, hP.pow_succ_map_bracket_left]
  · rcases Finset.mem_offDiag.mp hp with ⟨hp1, hp2, _⟩
    rw [← hpos hp1, ← hpos hp2, hP.pow_succ_map_bracket_right]

/-- The inverse `e.symm.toLinearMap` of any bijective averaging operator `e : A ≃ₗ[R] A` is also an
averaging operator on `(A, B, α)`. -/
theorem IsAveragingOp.symm {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} {e : A ≃ₗ[R] A}
    (he : IsAveragingOp B α e.toLinearMap) : IsAveragingOp B α e.symm.toLinearMap where
  comm_twist := by
    ext x; apply e.injective
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
    have h := (he.comm_twist_apply (e.symm x)).symm
    simp only [LinearEquiv.coe_toLinearMap, e.apply_symm_apply] at h; exact h
  map_bracket_left x y := by
    apply e.injective; simp only [LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
    have h := he.map_bracket_left (e.symm (e.symm x)) (e.symm y)
    simp only [LinearEquiv.coe_toLinearMap, e.apply_symm_apply] at h; exact h.symm
  map_bracket_right x y := by
    apply e.injective; simp only [LinearEquiv.coe_toLinearMap, e.apply_symm_apply]
    have h := he.map_bracket_right (e.symm x) (e.symm (e.symm y))
    simp only [LinearEquiv.coe_toLinearMap, e.apply_symm_apply] at h; exact h.symm

/-- Equivalence invariance of `IsAveragingOp` under passing from `e : A ≃ₗ[R] A` to `e.symm`. -/
theorem isAveragingOp_symm_iff {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A} (e : A ≃ₗ[R] A) :
    IsAveragingOp B α e.toLinearMap ↔ IsAveragingOp B α e.symm.toLinearMap :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

end AlgebraicClosure

/-! ### Direct-sum characterization of idempotent averaging operators -/

section IdempotentAveraging

variable {R : Type u} {A : Type v} [CommRing R] [AddCommGroup A] [Module R A]

/-- Given any internal direct-sum decomposition `A = A₀ ⊕ A₁` (`IsCompl A₀ A₁`) into `α`-invariant
`R`-submodules, the canonical projection `A₀.projection A₁ hCompl` onto `A₀` along `A₁` is an
idempotent operator commuting with `α`. -/
theorem isIdempotentOp_projection {α : Module.End R A} {A₀ A₁ : Submodule R A}
    (hCompl : IsCompl A₀ A₁) (h₀ : ∀ x ∈ A₀, α x ∈ A₀) (h₁ : ∀ x ∈ A₁, α x ∈ A₁) :
    IsIdempotentOp α (A₀.projection A₁ hCompl) where
  comm_twist := by
    ext x
    obtain ⟨u, v, rfl, _⟩ := Submodule.existsUnique_add_of_isCompl hCompl x
    calc α (A₀.projection A₁ hCompl (u + v))
        = α (A₀.projection A₁ hCompl u + A₀.projection A₁ hCompl v) := by rw [map_add]
      _ = α u := by
        rw [Submodule.projection_apply_left hCompl u, Submodule.projection_apply_right hCompl v,
          add_zero]
      _ = A₀.projection A₁ hCompl (α u) + A₀.projection A₁ hCompl (α v) := by
        rw [Submodule.projection_apply_of_mem_left hCompl (h₀ u.val u.property),
          Submodule.projection_apply_of_mem_right hCompl (h₁ v.val v.property), add_zero]
      _ = A₀.projection A₁ hCompl (α (u + v)) := by rw [← map_add, ← map_add]
  idem := Submodule.isIdempotentElem_projection hCompl

/-- Every idempotent operator `P` equals the canonical projection onto `LinearMap.range P` along
`LinearMap.ker P`. -/
theorem IsIdempotentOp.eq_projection_range_ker {α P : Module.End R A} (hP : IsIdempotentOp α P) :
    P = (LinearMap.range P).projection (LinearMap.ker P) hP.isCompl_range_ker := by
  ext x
  have hdecomp : x = P x + (x - P x) := (add_sub_cancel (P x) x).symm
  conv_rhs => rw [hdecomp]
  rw [map_add,
    Submodule.projection_apply_of_mem_left hP.isCompl_range_ker (LinearMap.mem_range_self P x),
    Submodule.projection_apply_of_mem_right hP.isCompl_range_ker (hP.sub_mem_ker x), add_zero]

/-- Canonical bijection between idempotent operators `P` commuting with `α` and complementary pairs
`(A₀, A₁)` of `α`-invariant `R`-submodules of `A`. -/
@[expose]
noncomputable def idempotentOpEquivIsCompl (α : Module.End R A) :
    {P : Module.End R A // IsIdempotentOp α P} ≃
      {S : Submodule R A × Submodule R A //
        IsCompl S.1 S.2 ∧ (∀ x ∈ S.1, α x ∈ S.1) ∧ ∀ x ∈ S.2, α x ∈ S.2} where
  toFun P := ⟨(LinearMap.range P.val, LinearMap.ker P.val),
    P.property.isCompl_range_ker, P.property.twist_mem_range, P.property.twist_mem_ker⟩
  invFun S := ⟨S.val.1.projection S.val.2 S.property.1, isIdempotentOp_projection S.property.1
      S.property.2.1 S.property.2.2⟩
  left_inv P := Subtype.ext P.property.eq_projection_range_ker.symm
  right_inv S := Subtype.ext (Prod.ext (Submodule.range_projection S.property.1)
    (Submodule.ker_projection S.property.1))

@[simp] theorem idempotentOpEquivIsCompl_apply (α : Module.End R A)
    (P : {P : Module.End R A // IsIdempotentOp α P}) :
    (idempotentOpEquivIsCompl α P).val = (LinearMap.range P.val, LinearMap.ker P.val) := rfl

@[simp] theorem idempotentOpEquivIsCompl_symm_apply (α : Module.End R A)
    (S : {S : Submodule R A × Submodule R A //
      IsCompl S.1 S.2 ∧ (∀ x ∈ S.1, α x ∈ S.1) ∧ ∀ x ∈ S.2, α x ∈ S.2}) :
    ((idempotentOpEquivIsCompl α).symm S).val = S.val.1.projection S.val.2 S.property.1 := rfl

/-- Direct-sum averaging criterion for idempotent operators: an idempotent operator `P` on
`(A, B, α)` is an averaging operator if and only if `B(im P, im P) ⊆ im P`,
`B(im P, ker P) ⊆ ker P`, and `B(ker P, im P) ⊆ ker P`. -/
theorem IsIdempotentOp.isAveragingOp_iff {B : A →ₗ[R] A →ₗ[R] A} {α P : Module.End R A}
    (hP : IsIdempotentOp α P) :
    IsAveragingOp B α P ↔
      (∀ x ∈ LinearMap.range P, ∀ y ∈ LinearMap.range P, B x y ∈ LinearMap.range P) ∧
        (∀ x ∈ LinearMap.range P, ∀ y ∈ LinearMap.ker P, B x y ∈ LinearMap.ker P) ∧
        ∀ x ∈ LinearMap.ker P, ∀ y ∈ LinearMap.range P, B x y ∈ LinearMap.ker P := by
  refine ⟨fun havg ↦
    ⟨havg.isHomSubalgebra_range.bracket_mem,
      fun _ hx _ hy ↦ havg.bracket_range_ker_mem_ker hx hy,
      fun _ hx _ hy ↦ havg.bracket_ker_range_mem_ker hx hy⟩,
    fun ⟨h00, h01, h10⟩ ↦ ⟨hP.comm_twist, fun x y ↦ ?_, fun x y ↦ ?_⟩⟩
  · have hpx : P x ∈ LinearMap.range P := LinearMap.mem_range_self P x
    have hpy : P y ∈ LinearMap.range P := LinearMap.mem_range_self P y
    have hy_eq : y = P y + (y - P y) := (add_sub_cancel (P y) y).symm
    conv_rhs => rw [hy_eq]
    rw [map_add, map_add, hP.apply_eq_self_of_mem_range (h00 (P x) hpx (P y) hpy),
      LinearMap.mem_ker.mp (h01 (P x) hpx (y - P y) (hP.sub_mem_ker y)), add_zero]
  · have hpx : P x ∈ LinearMap.range P := LinearMap.mem_range_self P x
    have hpy : P y ∈ LinearMap.range P := LinearMap.mem_range_self P y
    have hx_eq : x = P x + (x - P x) := (add_sub_cancel (P x) x).symm
    conv_rhs => rw [hx_eq]
    rw [LinearMap.map_add₂, map_add, hP.apply_eq_self_of_mem_range (h00 (P x) hpx (P y) hpy),
      LinearMap.mem_ker.mp (h10 (x - P x) (hP.sub_mem_ker x) (P y) hpy), add_zero]

/-- Skew-symmetric direct-sum averaging criterion: on a skew-symmetric Hom-algebra `(A, B, α)`, an
idempotent operator `P` is an averaging operator if and only if `B(im P, im P) ⊆ im P` and
`B(im P, ker P) ⊆ ker P`. -/
theorem IsIdempotentOp.isAveragingOp_iff_of_isSkewSymmetric {B : A →ₗ[R] A →ₗ[R] A}
    [IsSkewSymmetric B] {α P : Module.End R A} (hP : IsIdempotentOp α P) :
    IsAveragingOp B α P ↔
      (∀ x ∈ LinearMap.range P, ∀ y ∈ LinearMap.range P, B x y ∈ LinearMap.range P) ∧
        ∀ x ∈ LinearMap.range P, ∀ y ∈ LinearMap.ker P, B x y ∈ LinearMap.ker P := by
  rw [hP.isAveragingOp_iff]
  refine ⟨fun ⟨h00, h01, _⟩ ↦ ⟨h00, h01⟩, fun ⟨h00, h01⟩ ↦ ⟨h00, h01, fun x hx y hy ↦ ?_⟩⟩
  rw [IsSkewSymmetric.skew_apply (B := B) x y]
  exact (LinearMap.ker P).neg_mem (h01 y hy x hx)

/-- Every idempotent Hom-algebra endomorphism `P` of `(A, B, α)` (`P (B x y) = B (P x) (P y)`) is
an averaging operator on `(A, B, α)`. -/
theorem IsIdempotentOp.isAveragingOp_of_map_bracket {B : A →ₗ[R] A →ₗ[R] A}
    {α P : Module.End R A} (hP : IsIdempotentOp α P)
    (hmap : ∀ x y : A, P (B x y) = B (P x) (P y)) : IsAveragingOp B α P where
  comm_twist := hP.comm_twist
  map_bracket_left x y := by rw [hmap (P x) y, hP.idem_apply]
  map_bracket_right x y := by rw [hmap x (P y), hP.idem_apply]

/-- Bundled-morphism form of `IsIdempotentOp.isAveragingOp_of_map_bracket`: any bundled Hom-algebra
endomorphism `f : Hom B α B α` whose underlying linear map is idempotent is an averaging operator.
-/
theorem Hom.isAveragingOp_of_idem {B : A →ₗ[R] A →ₗ[R] A} {α : Module.End R A}
    (f : Hom B α B α) (hidem : f.toLinearMap.comp f.toLinearMap = f.toLinearMap) :
    IsAveragingOp B α f.toLinearMap :=
  have hcomm : α.comp f.toLinearMap = f.toLinearMap.comp α :=
    LinearMap.ext fun x ↦ (f.comm_twist x).symm
  (IsIdempotentOp.mk hcomm hidem).isAveragingOp_of_map_bracket f.map_bracket

end IdempotentAveraging

/-! ### Multivariable polynomial counterexample and surjectivity-sharpness witnesses -/

section CounterexampleAndWitnesses

variable (R : Type u) [CommRing R]

/-- The non-abelian 2-dimensional affine Lie bracket `B (x₁, x₂) (y₁, y₂) = (0, x₁ y₂ - x₂ y₁)`
on `R × R`. -/
@[expose]
def affineBracket : (R × R) →ₗ[R] (R × R) →ₗ[R] (R × R) :=
  LinearMap.mk₂ R
    (fun x y ↦ (0, x.1 * y.2 - x.2 * y.1))
    (fun x y z ↦ Prod.ext (by simp)
      (by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ring))
    (fun r x y ↦ Prod.ext (by simp)
      (by simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]; ring))
    (fun x y z ↦ Prod.ext (by simp)
      (by simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]; ring))
    (fun r x y ↦ Prod.ext (by simp)
      (by simp only [Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul]; ring))

@[simp, grind =]
theorem affineBracket_apply (x y : R × R) :
    affineBracket R x y = (0, x.1 * y.2 - x.2 * y.1) := rfl

/-- Diagonal twisting family `affineTwist R r (x₁, x₂) = (r * x₁, x₂)` on `R × R`. -/
@[expose]
def affineTwist (r : R) : Module.End R (R × R) where
  toFun x := (r * x.1, x.2)
  map_add' x y := Prod.ext (by simp [mul_add]) rfl
  map_smul' c x := Prod.ext
    (by simp only [Prod.smul_fst, RingHom.id_apply, smul_eq_mul]; ring) rfl

@[simp, grind =]
theorem affineTwist_apply (r : R) (x : R × R) :
    affineTwist R r x = (r * x.1, x.2) := rfl

/-- For every scalar `r : R`, `(R × R, affineBracket R, affineTwist R r)` is a Hom-Lie algebra. -/
theorem isHomLie_affineBracket_affineTwist (r : R) :
    IsHomLie (affineBracket R) (affineTwist R r) where
  skew x y := Prod.ext (by simp) (by simp only [affineBracket_apply, Prod.snd_neg]; ring)
  hom_jacobi x y z := Prod.ext (by simp)
    (by simp only [affineBracket_apply, affineTwist_apply, Prod.snd_add, Prod.snd_zero]; ring)

attribute [instance] isHomLie_affineBracket_affineTwist

/-- First-coordinate projection `(a, b) ↦ (a, 0)` on `R × R`. -/
@[expose]
def fstProjOp : Module.End R (R × R) := (LinearMap.inl R R R).comp (LinearMap.fst R R R)

/-- Unfolding `HomBracket.fstProjOp` as `(LinearMap.inl R R R).comp (LinearMap.fst R R R)`. -/
theorem fstProjOp_def : fstProjOp R = (LinearMap.inl R R R).comp (LinearMap.fst R R R) := rfl

@[simp, grind =] theorem fstProjOp_apply (x : R × R) : fstProjOp R x = (x.1, 0) := rfl

/-- The 2-dimensional affine bracket `affineBracket R` on `R × R` is a Hom-Lie algebra with
twisting map `LinearMap.id`. -/
theorem isHomLie_affineBracket_id :
    IsHomLie (affineBracket R) (LinearMap.id : Module.End R (R × R)) := by
  have heq : affineTwist R 1 = (LinearMap.id : Module.End R (R × R)) := by ext <;> simp
  exact heq ▸ isHomLie_affineBracket_affineTwist R 1
attribute [instance] isHomLie_affineBracket_id

/-- `fstProjOp R` is an idempotent operator commuting with `affineTwist R r` for every `r : R`. -/
theorem isIdempotentOp_affineTwist_fstProjOp (r : R) :
    IsIdempotentOp (affineTwist R r) (fstProjOp R) := ⟨by ext <;> simp, by ext <;> simp⟩

/-- `fstProjOp R` is an idempotent operator commuting with `LinearMap.id` on `R × R`. -/
theorem isIdempotentOp_id_fstProjOp :
    IsIdempotentOp (LinearMap.id : Module.End R (R × R)) (fstProjOp R) := ⟨rfl, by ext <;> simp⟩

/-- `fstProjOp R` is an averaging operator on `(R × R, affineBracket R, affineTwist R r)` for every
scalar `r : R`. -/
theorem isAveragingOp_affineBracket_affineTwist_fstProjOp (r : R) :
    IsAveragingOp (affineBracket R) (affineTwist R r) (fstProjOp R) :=
  ⟨by ext <;> simp, fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩

/-- `fstProjOp R` is an averaging operator on `(R × R, affineBracket R, LinearMap.id)`. -/
theorem isAveragingOp_affineBracket_fstProjOp :
    IsAveragingOp (affineBracket R) (LinearMap.id : Module.End R (R × R)) (fstProjOp R) :=
  ⟨rfl, fun _ _ ↦ by ext <;> simp, fun _ _ ↦ by ext <;> simp⟩

/-- `fstProjOp R` commutes with `LinearMap.id` in `Module.End R (R × R)`. -/
theorem comm_fstProjOp_id :
    (fstProjOp R).comp (LinearMap.id : Module.End R (R × R)) =
      (LinearMap.id : Module.End R (R × R)).comp (fstProjOp R) := rfl

/-- Over any nontrivial commutative ring `R`, the sum `fstProjOp R + LinearMap.id` of the two
commuting averaging operators `fstProjOp R` and `LinearMap.id` is NOT an averaging operator on
`(R × R, affineBracket R, LinearMap.id)`, witnessing the failure of multivariable polynomial
closure without cross-compatibility (independent of characteristic). -/
theorem not_isAveragingOp_affineBracket_fstProjOp_add_id [Nontrivial R] :
    ¬ IsAveragingOp (affineBracket R) (LinearMap.id : Module.End R (R × R))
      (fstProjOp R + LinearMap.id) := by
  intro h
  have hval := congrArg Prod.snd (h.map_bracket_left ((0 : R), 1) (1, 0))
  simp only [LinearMap.add_apply, fstProjOp_apply, LinearMap.id_apply, Prod.mk_add_mk, add_zero,
    zero_add, affineBracket_apply, mul_zero, one_mul, zero_sub] at hval
  have hadd := congrArg (· + (1 + 1)) hval
  rw [neg_add_cancel, ← add_assoc, neg_add_cancel, zero_add] at hadd
  exact zero_ne_one hadd

/-- Bundled counterexample witness for multivariable polynomials of commuting averaging operators:
over any `[CommRing R] [Nontrivial R]`, `(R × R, affineBracket R, LinearMap.id)` is an alternating
multiplicative Hom-Lie algebra on which `P₁ = fstProjOp R` and `P₂ = LinearMap.id` are commuting
averaging operators whose sum `P₁ + P₂` fails to be an averaging operator. -/
theorem commuting_averagingOp_add_not_isAveragingOp [Nontrivial R] :
    IsHomLie (affineBracket R) (LinearMap.id : Module.End R (R × R)) ∧
      IsMultiplicative (affineBracket R) (LinearMap.id : Module.End R (R × R)) ∧
      IsAveragingOp (affineBracket R) (LinearMap.id : Module.End R (R × R)) (fstProjOp R) ∧
      IsAveragingOp (affineBracket R) (LinearMap.id : Module.End R (R × R)) LinearMap.id ∧
      (fstProjOp R).comp LinearMap.id =
        (LinearMap.id : Module.End R (R × R)).comp (fstProjOp R) ∧
      ¬ IsAveragingOp (affineBracket R) (LinearMap.id : Module.End R (R × R))
        (fstProjOp R + LinearMap.id) :=
  ⟨isHomLie_affineBracket_id R, instIsMultiplicativeId (affineBracket R),
    isAveragingOp_affineBracket_fstProjOp R, isAveragingOp_id (affineBracket R) LinearMap.id,
    comm_fstProjOp_id R, not_isAveragingOp_affineBracket_fstProjOp_add_id R⟩

/-- The induced Hom-Leibniz bracket `averagingBracket (affineBracket R) (fstProjOp R)` on `R × R`
coincides with the hemisemidirect Hom-Leibniz bracket `hemiBracket R`. -/
theorem averagingBracket_affineBracket_fstProjOp :
    averagingBracket (affineBracket R) (fstProjOp R) = hemiBracket R := by ext <;> simp

/-- Surjectivity-sharpness witness: over any nontrivial commutative ring `R`, `fstProjOp R` is a
non-surjective averaging operator on the Hom-Lie algebra `(R × R, affineBracket R, affineTwist R r)`
whose induced Hom-Leibniz algebra `(R × R, averagingBracket (affineBracket R) (fstProjOp R),
affineTwist R r)` is NOT a Hom-Lie algebra. -/
theorem not_isHomLie_averagingBracket_affineBracket_fstProjOp [Nontrivial R] (r : R) :
    IsHomLie (affineBracket R) (affineTwist R r) ∧
      IsAveragingOp (affineBracket R) (affineTwist R r) (fstProjOp R) ∧
      ¬ Function.Surjective (fstProjOp R) ∧
      ¬ IsHomLie (averagingBracket (affineBracket R) (fstProjOp R)) (affineTwist R r) := by
  refine ⟨isHomLie_affineBracket_affineTwist R r,
    isAveragingOp_affineBracket_affineTwist_fstProjOp R r, ?_, ?_⟩
  · intro hsurj
    rcases hsurj (0, 1) with ⟨x, hx⟩
    exact zero_ne_one (congrArg Prod.snd hx)
  · rw [averagingBracket_affineBracket_fstProjOp]
    exact fun h ↦ not_isSkewSymmetric_hemiBracket R h.toIsSkewSymmetric

end CounterexampleAndWitnesses

end HomBracket

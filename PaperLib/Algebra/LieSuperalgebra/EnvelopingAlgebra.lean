module

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Algebra.RingQuot
public import Mathlib.LinearAlgebra.TensorAlgebra.Basic
public import Mathlib.RingTheory.GradedAlgebra.AlgHom

/-!
# Universal Enveloping Superalgebra

Constructs the universal enveloping superalgebra `EnvelopingSuperalgebra R ℒ` of a Lie
superalgebra `(L, ℒ)` over a commutative ring `R` as a `RingQuot` of `TensorAlgebra R L` by the
graded supercommutator relations, equips it with its canonical internal `ZMod 2`-grading
`envelopingSuperGrading R ℒ` (`GradedAlgebra`), establishes its universal property
`envelopingLift` and functoriality `envelopingMap`, defines subalgebra spans
`envelopingSubalgebra R ℒ N`, and proves that the character-induced left ideal
`inducedCharacterLeftIdeal R ℒ B χ` is `ZMod 2`-graded.

## Main declarations

- `LieSuperalgebra.EnvelopingSuperRel`, `LieSuperalgebra.EnvelopingSuperalgebra`,
  `LieSuperalgebra.envelopingSuperGrading`,
  `LieSuperalgebra.instGradedAlgebraEnvelopingSuperGrading`:
  universal enveloping superalgebra `U(L)` and its internal `ZMod 2`-grading.
- `LieSuperalgebra.envelopingι`, `LieSuperalgebra.envelopingι_mem`,
  `LieSuperalgebra.envelopingι_supercommutator`,
  `LieSuperalgebra.commutator_envelopingι_of_mem_zero_left`,
  `LieSuperalgebra.anticommutator_envelopingι_of_mem_one`,
  `LieSuperalgebra.mem_center_iff_forall_comm_envelopingι`,
  `LieSuperalgebra.proj_envelopingSuperGrading_ι`,
  `LieSuperalgebra.envelopingLiftAlgHom`, `LieSuperalgebra.envelopingLift`,
  `LieSuperalgebra.envelopingLift_unique`, `LieSuperalgebra.envelopingMap`:
  canonical embedding, center characterization, universal property, and functoriality.
- `LieSuperalgebra.envelopingSubalgebra`, `LieSuperalgebra.inducedCharacterLeftIdeal`,
  `LieSuperalgebra.isGradedSubmodule_inducedCharacterLeftIdeal`:
  subalgebra spans and grading of character-induced left ideals.

## References

* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

namespace LieSuperalgebra

open Superalgebra
open scoped DirectSum TensorProduct

/-! ### Universal enveloping superalgebra, grading, and universal property -/

section EnvelopingDef

variable (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- Defining supercommutator relation on `TensorAlgebra R L` for `EnvelopingSuperalgebra R ℒ`. -/
inductive EnvelopingSuperRel : TensorAlgebra R L → TensorAlgebra R L → Prop
  /-- Identifies `ι x * ι y - (-1)^(i*j) • (ι y * ι x)` with `ι [x, y]` for homogeneous `x, y`. -/
  | bracket_rel {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
      EnvelopingSuperRel
        (TensorAlgebra.ι R x * TensorAlgebra.ι R y -
          koszulSign i j • (TensorAlgebra.ι R y * TensorAlgebra.ι R x))
        (TensorAlgebra.ι R (bracket ℒ x y))

/-- The universal enveloping superalgebra `U(L)` of a Lie superalgebra `(L, ℒ)` over `R`. -/
@[expose] def EnvelopingSuperalgebra := RingQuot (EnvelopingSuperRel R ℒ)

instance : Inhabited (EnvelopingSuperalgebra R ℒ) :=
  inferInstanceAs (Inhabited (RingQuot (EnvelopingSuperRel R ℒ)))

instance : Ring (EnvelopingSuperalgebra R ℒ) :=
  inferInstanceAs (Ring (RingQuot (EnvelopingSuperRel R ℒ)))

instance : Algebra R (EnvelopingSuperalgebra R ℒ) :=
  inferInstanceAs (Algebra R (RingQuot (EnvelopingSuperRel R ℒ)))

/-- Canonical quotient `R`-algebra homomorphism `TensorAlgebra R L →ₐ[R] U(L)`. -/
def envelopingMkAlgHom : TensorAlgebra R L →ₐ[R] EnvelopingSuperalgebra R ℒ :=
  RingQuot.mkAlgHom R (EnvelopingSuperRel R ℒ)

/-- Definitional unfolding of `envelopingMkAlgHom R ℒ`. -/
theorem envelopingMkAlgHom_def :
    envelopingMkAlgHom R ℒ = RingQuot.mkAlgHom R (EnvelopingSuperRel R ℒ) := (rfl)

/-- Surjectivity of `envelopingMkAlgHom R ℒ`. -/
theorem envelopingMkAlgHom_surjective : Function.Surjective (envelopingMkAlgHom R ℒ) :=
  RingQuot.mkAlgHom_surjective R (EnvelopingSuperRel R ℒ)

/-- Canonical `R`-linear map `ι : L →ₗ[R] U(L)`. -/
def envelopingι : L →ₗ[R] EnvelopingSuperalgebra R ℒ :=
  (envelopingMkAlgHom R ℒ).toLinearMap.comp (TensorAlgebra.ι R)

/-- Definitional unfolding of `envelopingι R ℒ`. -/
theorem envelopingι_def :
    envelopingι R ℒ = (envelopingMkAlgHom R ℒ).toLinearMap.comp (TensorAlgebra.ι R) := (rfl)

/-- Pointwise evaluation of `envelopingι R ℒ x`. -/
theorem envelopingι_apply (x : L) :
    envelopingι R ℒ x = envelopingMkAlgHom R ℒ (TensorAlgebra.ι R x) := (rfl)

private lemma units_smul_alg {A B : Type*} [Ring A] [Ring B] [Algebra R A] [Algebra R B]
    (φ : A →ₐ[R] B) (u : ℤˣ) (a : A) : φ (u • a) = u • φ a := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

/-- Fundamental supercommutator relation in `EnvelopingSuperalgebra R ℒ`. -/
theorem envelopingι_supercommutator {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    envelopingι R ℒ x * envelopingι R ℒ y -
      koszulSign i j • (envelopingι R ℒ y * envelopingι R ℒ x) =
        envelopingι R ℒ (bracket ℒ x y) := by
  simp only [envelopingι_apply, ← map_mul]
  rw [← units_smul_alg R (envelopingMkAlgHom R ℒ), ← map_sub]
  exact RingQuot.mkAlgHom_rel R (EnvelopingSuperRel.bracket_rel hx hy)

/-- Variant of `envelopingι_supercommutator` written in terms of `supercommutator`. -/
theorem supercommutator_envelopingι {i j : ZMod 2} {x y : L} (hx : x ∈ ℒ i) (hy : y ∈ ℒ j) :
    supercommutator i j (envelopingι R ℒ x) (envelopingι R ℒ y) =
      envelopingι R ℒ (bracket ℒ x y) :=
  envelopingι_supercommutator R ℒ hx hy

/-- When `x ∈ ℒ 0` is even, the ordinary commutator
`envelopingι R ℒ x * envelopingι R ℒ y - envelopingι R ℒ y * envelopingι R ℒ x` equals
`envelopingι R ℒ (bracket ℒ x y)` for every `y : L`. -/
theorem commutator_envelopingι_of_mem_zero_left {x : L} (hx : x ∈ ℒ 0) (y : L) :
    envelopingι R ℒ x * envelopingι R ℒ y - envelopingι R ℒ y * envelopingι R ℒ x =
      envelopingι R ℒ (bracket ℒ x y) := by
  have hhom : ∀ {j : ZMod 2} {z : L}, z ∈ ℒ j →
      envelopingι R ℒ x * envelopingι R ℒ z - envelopingι R ℒ z * envelopingι R ℒ x =
        envelopingι R ℒ (bracket ℒ x z) := fun hz ↦ by
    simpa only [supercommutator_zero_left] using supercommutator_envelopingι R ℒ hx hz
  rw [← proj_zero_add_proj_one ℒ y, map_add, map_add, map_add, mul_add, add_mul,
    add_sub_add_comm, hhom (proj_mem ℒ 0 y), hhom (proj_mem ℒ 1 y)]

/-- When `y ∈ ℒ 0` is even, the ordinary commutator
`envelopingι R ℒ x * envelopingι R ℒ y - envelopingι R ℒ y * envelopingι R ℒ x` equals
`envelopingι R ℒ (bracket ℒ x y)` for every `x : L`. -/
theorem commutator_envelopingι_of_mem_zero_right (x : L) {y : L} (hy : y ∈ ℒ 0) :
    envelopingι R ℒ x * envelopingι R ℒ y - envelopingι R ℒ y * envelopingι R ℒ x =
      envelopingι R ℒ (bracket ℒ x y) := by
  rw [← neg_sub (envelopingι R ℒ y * envelopingι R ℒ x),
    commutator_envelopingι_of_mem_zero_left R ℒ hy x, ← map_neg,
    ← bracket_skew_of_mem_zero_right ℒ x hy]

/-- When `x ∈ ℒ 1` and `y ∈ ℒ 1` are odd, the anticommutator
`envelopingι R ℒ x * envelopingι R ℒ y + envelopingι R ℒ y * envelopingι R ℒ x` equals
`envelopingι R ℒ (bracket ℒ x y)`. -/
theorem anticommutator_envelopingι_of_mem_one {x y : L} (hx : x ∈ ℒ 1) (hy : y ∈ ℒ 1) :
    envelopingι R ℒ x * envelopingι R ℒ y + envelopingι R ℒ y * envelopingι R ℒ x =
      envelopingι R ℒ (bracket ℒ x y) := by
  simpa only [supercommutator_one_one] using supercommutator_envelopingι R ℒ hx hy

/-- `EnvelopingSuperalgebra R ℒ` is generated as an `R`-algebra by `Set.range (envelopingι R ℒ)`. -/
theorem adjoin_range_envelopingι : Algebra.adjoin R (Set.range (envelopingι R ℒ)) = ⊤ := by
  have hcomp : (⇑(envelopingι R ℒ) : L → EnvelopingSuperalgebra R ℒ) =
      ⇑(envelopingMkAlgHom R ℒ) ∘ ⇑(TensorAlgebra.ι R) := (rfl)
  rw [hcomp, Set.range_comp, ← AlgHom.map_adjoin, TensorAlgebra.adjoin_range_ι, Algebra.map_top]
  exact (AlgHom.range_eq_top _).mpr (envelopingMkAlgHom_surjective R ℒ)

/-- Induction principle on `EnvelopingSuperalgebra R ℒ`. -/
theorem enveloping_induction {p : EnvelopingSuperalgebra R ℒ → Prop}
    (algebraMap : ∀ r : R, p (Algebra.algebraMap R (EnvelopingSuperalgebra R ℒ) r))
    (ι : ∀ x : L, p (envelopingι R ℒ x)) (add : ∀ a b, p a → p b → p (a + b))
    (mul : ∀ a b, p a → p b → p (a * b)) (u : EnvelopingSuperalgebra R ℒ) : p u := by
  have hu : u ∈ Algebra.adjoin R (Set.range (envelopingι R ℒ)) := by
    rw [adjoin_range_envelopingι]; exact Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem _ h => obtain ⟨x, rfl⟩ := h; exact ι x
  | algebraMap r => exact algebraMap r
  | add _ _ _ _ ha hb => exact add _ _ ha hb
  | mul _ _ _ _ ha hb => exact mul _ _ ha hb

/-- Algebra homomorphism extensionality on `EnvelopingSuperalgebra R ℒ`. -/
@[ext] theorem enveloping_hom_ext {B : Type*} [Semiring B] [Algebra R B]
    {g₁ g₂ : EnvelopingSuperalgebra R ℒ →ₐ[R] B}
    (h : g₁.toLinearMap.comp (envelopingι R ℒ) = g₂.toLinearMap.comp (envelopingι R ℒ)) :
    g₁ = g₂ := by
  apply AlgHom.ext; intro u
  induction u using enveloping_induction R ℒ with
  | algebraMap r => simp only [AlgHom.commutes]
  | ι x => exact LinearMap.congr_fun h x
  | add _ _ ha hb => simp only [map_add, ha, hb]
  | mul _ _ ha hb => simp only [map_mul, ha, hb]

/-- An element `z : EnvelopingSuperalgebra R ℒ` lies in the associative center
`Subalgebra.center R (EnvelopingSuperalgebra R ℒ)` if and only if it commutes with
`envelopingι R ℒ x` for every `x : L`. -/
theorem mem_center_iff_forall_comm_envelopingι {z : EnvelopingSuperalgebra R ℒ} :
    z ∈ Subalgebra.center R (EnvelopingSuperalgebra R ℒ) ↔
      ∀ x : L, envelopingι R ℒ x * z = z * envelopingι R ℒ x := by
  rw [Subalgebra.mem_center_iff]
  refine ⟨fun hz x ↦ hz (envelopingι R ℒ x), fun hz u ↦ ?_⟩
  induction u using enveloping_induction R ℒ with
  | algebraMap r => exact Algebra.commutes r z
  | ι x => exact hz x
  | add a b ha hb => rw [add_mul, mul_add, ha, hb]
  | mul a b ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]

/-- Ungraded universal property of `EnvelopingSuperalgebra R ℒ`: any `R`-linear map `f : L →ₗ[R] A`
into an `R`-algebra `A` sending homogeneous `[x, y]` to `supercommutator i j (f x) (f y)` lifts to
an `R`-algebra homomorphism `EnvelopingSuperalgebra R ℒ →ₐ[R] A`. -/
def envelopingLiftAlgHom {A : Type*} [Ring A] [Algebra R A] (f : L →ₗ[R] A)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) :
    EnvelopingSuperalgebra R ℒ →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R f, fun _ _ hab ↦ by
    rcases hab with ⟨hx, hy⟩
    simp only [map_sub, map_mul, units_smul_alg R (TensorAlgebra.lift R f),
      TensorAlgebra.lift_ι_apply]; exact hbr hx hy⟩

/-- Definitional unfolding of `envelopingLiftAlgHom` in terms of `RingQuot.liftAlgHom`. -/
theorem envelopingLiftAlgHom_def {A : Type*} [Ring A] [Algebra R A] (f : L →ₗ[R] A)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y))
    (hquot : ∀ a b, EnvelopingSuperRel R ℒ a b →
      TensorAlgebra.lift R f a = TensorAlgebra.lift R f b) :
    envelopingLiftAlgHom R ℒ f hbr = RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R f, hquot⟩ :=
  (rfl)

/-- Evaluation of `envelopingLiftAlgHom` on `envelopingι R ℒ x`. -/
@[simp, grind =] theorem envelopingLiftAlgHom_ι {A : Type*} [Ring A] [Algebra R A] (f : L →ₗ[R] A)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) (x : L) :
    envelopingLiftAlgHom R ℒ f hbr (envelopingι R ℒ x) = f x := by
  change RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R f, _⟩
    (RingQuot.mkAlgHom R (EnvelopingSuperRel R ℒ) (TensorAlgebra.ι R x)) = f x
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]

/-- Composition of `envelopingLiftAlgHom` with `envelopingι R ℒ` equals `f`. -/
@[simp, grind =] theorem envelopingLiftAlgHom_comp_ι {A : Type*} [Ring A] [Algebra R A]
    (f : L →ₗ[R] A)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) :
    (envelopingLiftAlgHom R ℒ f hbr).toLinearMap.comp (envelopingι R ℒ) = f :=
  LinearMap.ext (envelopingLiftAlgHom_ι R ℒ f hbr)

/-- Uniqueness of `envelopingLiftAlgHom` as an `R`-algebra homomorphism. -/
theorem envelopingLiftAlgHom_unique {A : Type*} [Ring A] [Algebra R A] (f : L →ₗ[R] A)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y))
    {g : EnvelopingSuperalgebra R ℒ →ₐ[R] A}
    (hg : g.toLinearMap.comp (envelopingι R ℒ) = f) :
    g = envelopingLiftAlgHom R ℒ f hbr :=
  enveloping_hom_ext R ℒ (hg.trans (envelopingLiftAlgHom_comp_ι R ℒ f hbr).symm)

/-- Canonical `ZMod 2`-grading on `EnvelopingSuperalgebra R ℒ`, spanned by words in homogeneous
generators of total parity `i`. -/
def envelopingSuperGrading (i : ZMod 2) : Submodule R (EnvelopingSuperalgebra R ℒ) :=
  Submodule.span R {a | ∃ l : List (Σ j : ZMod 2, ↥(ℒ j)),
    (l.map Sigma.fst).sum = i ∧ (l.map fun x ↦ envelopingι R ℒ (x.2 : L)).prod = a}

theorem envelopingSuperGrading_def (i : ZMod 2) :
    envelopingSuperGrading R ℒ i = Submodule.span R {a | ∃ l : List (Σ j : ZMod 2, ↥(ℒ j)),
      (l.map Sigma.fst).sum = i ∧ (l.map fun x ↦ envelopingι R ℒ (x.2 : L)).prod = a} := (rfl)

/-- The canonical inclusion maps `ℒ i` into `envelopingSuperGrading R ℒ i`. -/
theorem envelopingι_mem {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    envelopingι R ℒ x ∈ envelopingSuperGrading R ℒ i :=
  Submodule.subset_span ⟨[⟨i, x, hx⟩], by simp, by simp⟩

private lemma envelopingSuperGrading_one_mem :
    (1 : EnvelopingSuperalgebra R ℒ) ∈ envelopingSuperGrading R ℒ 0 :=
  Submodule.subset_span ⟨[], by simp, by simp⟩

private lemma envelopingSuperGrading_mul_mem :
    ∀ ⦃i j : ZMod 2⦄ {a b : EnvelopingSuperalgebra R ℒ},
      a ∈ envelopingSuperGrading R ℒ i → b ∈ envelopingSuperGrading R ℒ j →
        a * b ∈ envelopingSuperGrading R ℒ (i + j) := fun i j _ _ ha hb ↦
  (by
    rw [envelopingSuperGrading_def, envelopingSuperGrading_def, Submodule.span_mul_span,
      Submodule.span_le]
    rintro _ ⟨_, ⟨l, hl, rfl⟩, _, ⟨t, ht, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨l ++ t, by simp [hl, ht], by simp⟩ :
      envelopingSuperGrading R ℒ i * envelopingSuperGrading R ℒ j ≤
        envelopingSuperGrading R ℒ (i + j))
    (Submodule.mul_mem_mul ha hb)

section GradingConstruction

private local instance instGradedMonoidEnvelopingSuperGrading :
    SetLike.GradedMonoid (envelopingSuperGrading R ℒ) where
  one_mem := envelopingSuperGrading_one_mem R ℒ
  mul_mem := envelopingSuperGrading_mul_mem R ℒ

private def gradedιLinear :
    L →ₗ[R] ⨁ i : ZMod 2, envelopingSuperGrading R ℒ i :=
  (DirectSum.lof R (ZMod 2) (fun j ↦ ↥(envelopingSuperGrading R ℒ j)) 0).comp
      (((envelopingι R ℒ).comp (proj ℒ 0)).codRestrict _
        fun x ↦ envelopingι_mem R ℒ (proj_mem ℒ 0 x)) +
    (DirectSum.lof R (ZMod 2) (fun j ↦ ↥(envelopingSuperGrading R ℒ j)) 1).comp
      (((envelopingι R ℒ).comp (proj ℒ 1)).codRestrict _
        fun x ↦ envelopingι_mem R ℒ (proj_mem ℒ 1 x))

private lemma gradedιLinear_apply {i : ZMod 2} {x : L} (hx : x ∈ ℒ i) :
    gradedιLinear R ℒ x = DirectSum.of (fun j : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ j)) i
      ⟨envelopingι R ℒ x, envelopingι_mem R ℒ hx⟩ := by
  have hzero : ∀ (j : ZMod 2) (h : envelopingι R ℒ (proj ℒ j x) ∈ envelopingSuperGrading R ℒ j),
      proj ℒ j x = 0 →
        DirectSum.lof R (ZMod 2) (fun k ↦ ↥(envelopingSuperGrading R ℒ k)) j
          ⟨envelopingι R ℒ (proj ℒ j x), h⟩ = 0 := fun j h hj ↦ by
    have hz : (⟨envelopingι R ℒ (proj ℒ j x), h⟩ : ↥(envelopingSuperGrading R ℒ j)) = 0 :=
      Subtype.ext (by simp [hj])
    rw [hz, map_zero]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · simp only [gradedιLinear, LinearMap.add_apply, LinearMap.comp_apply]
    change DirectSum.lof R (ZMod 2) (fun j ↦ ↥(envelopingSuperGrading R ℒ j)) 0
        ⟨envelopingι R ℒ (proj ℒ 0 x), _⟩ +
      DirectSum.lof R (ZMod 2) (fun j ↦ ↥(envelopingSuperGrading R ℒ j)) 1
        ⟨envelopingι R ℒ (proj ℒ 1 x), _⟩ = _
    rw [hzero 1 _ (proj_of_mem_ne ℒ hx (by decide)), add_zero, DirectSum.lof_eq_of]
    exact congrArg (DirectSum.of (fun j ↦ ↥(envelopingSuperGrading R ℒ j)) 0)
      (Subtype.ext (by simp [proj_of_mem_same ℒ hx]))
  · simp only [gradedιLinear, LinearMap.add_apply, LinearMap.comp_apply]
    change DirectSum.lof R (ZMod 2) (fun j ↦ ↥(envelopingSuperGrading R ℒ j)) 0
        ⟨envelopingι R ℒ (proj ℒ 0 x), _⟩ +
      DirectSum.lof R (ZMod 2) (fun j ↦ ↥(envelopingSuperGrading R ℒ j)) 1
        ⟨envelopingι R ℒ (proj ℒ 1 x), _⟩ = _
    rw [hzero 0 _ (proj_of_mem_ne ℒ hx (by decide)), zero_add, DirectSum.lof_eq_of]
    exact congrArg (DirectSum.of (fun j ↦ ↥(envelopingSuperGrading R ℒ j)) 1)
      (Subtype.ext (by simp [proj_of_mem_same ℒ hx]))

private def envelopingDecomposeAlgHom :
    EnvelopingSuperalgebra R ℒ →ₐ[R] ⨁ i : ZMod 2, envelopingSuperGrading R ℒ i :=
  RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (gradedιLinear R ℒ), fun _ _ hab ↦ by
    rcases hab with ⟨hx, hy⟩
    rename_i i j x y
    have h1 : TensorAlgebra.lift R (gradedιLinear R ℒ)
        (koszulSign i j • (TensorAlgebra.ι R y * TensorAlgebra.ι R x)) =
        koszulSign i j • (gradedιLinear R ℒ y * gradedιLinear R ℒ x) := by
      rcases Int.units_eq_one_or (koszulSign i j) with hu | hu
      · simp [hu, map_mul, TensorAlgebra.lift_ι_apply]
      · have hL : ∀ a : TensorAlgebra R L, (-1 : ℤˣ) • a = -a := fun a ↦ by
          change ((-1 : ℤˣ) : ℤ) • a = -a
          rw [Units.val_neg, Units.val_one, neg_one_zsmul]
        have hR : ∀ m : ⨁ k : ZMod 2, envelopingSuperGrading R ℒ k, (-1 : ℤˣ) • m = -m :=
          fun m ↦ by
            change ((-1 : ℤˣ) : ℤ) • m = -m
            rw [Units.val_neg, Units.val_one, neg_one_zsmul]
        rw [hu, hL, hR, map_neg, map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply]
    rw [map_sub, h1, map_mul, TensorAlgebra.lift_ι_apply, TensorAlgebra.lift_ι_apply,
      TensorAlgebra.lift_ι_apply]
    have hxy : gradedιLinear R ℒ x * gradedιLinear R ℒ y =
        DirectSum.of (fun k : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ k)) (i + j)
          ⟨envelopingι R ℒ x * envelopingι R ℒ y,
            SetLike.mul_mem_graded (envelopingι_mem R ℒ hx) (envelopingι_mem R ℒ hy)⟩ := by
      rw [gradedιLinear_apply R ℒ hx, gradedιLinear_apply R ℒ hy, DirectSum.of_mul_of]; rfl
    have hyx : gradedιLinear R ℒ y * gradedιLinear R ℒ x =
        DirectSum.of (fun k : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ k)) (i + j)
          ⟨envelopingι R ℒ y * envelopingι R ℒ x,
            add_comm j i ▸ SetLike.mul_mem_graded (envelopingι_mem R ℒ hy)
              (envelopingι_mem R ℒ hx)⟩ := by
      rw [gradedιLinear_apply R ℒ hy, gradedιLinear_apply R ℒ hx, DirectSum.of_mul_of]
      exact DirectSum.of_eq_of_gradedMonoid_eq (Sigma.subtype_ext (add_comm j i) rfl)
    rw [hxy, hyx, gradedιLinear_apply R ℒ (bracket_mem_grading hx hy)]
    rcases Int.units_eq_one_or (koszulSign i j) with hu | hu
    · rw [hu, one_smul, ← map_sub]
      refine congrArg
        (DirectSum.of (fun k : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ k)) (i + j))
        (Subtype.ext ?_)
      simpa [hu] using envelopingι_supercommutator R ℒ hx hy
    · have hR : ∀ m : ⨁ k : ZMod 2, envelopingSuperGrading R ℒ k, (-1 : ℤˣ) • m = -m :=
        fun m ↦ by
          change ((-1 : ℤˣ) : ℤ) • m = -m
          rw [Units.val_neg, Units.val_one, neg_one_zsmul]
      have hU : ∀ u : EnvelopingSuperalgebra R ℒ, (-1 : ℤˣ) • u = -u := fun u ↦ by
        change ((-1 : ℤˣ) : ℤ) • u = -u
        rw [Units.val_neg, Units.val_one, neg_one_zsmul]
      rw [hu, hR, sub_neg_eq_add, ← map_add]
      refine congrArg
        (DirectSum.of (fun k : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ k)) (i + j))
        (Subtype.ext ?_)
      have he := envelopingι_supercommutator R ℒ hx hy
      rw [hu, hU, sub_neg_eq_add] at he
      exact he⟩

private lemma envelopingDecomposeAlgHom_ι (x : L) :
    envelopingDecomposeAlgHom R ℒ (envelopingι R ℒ x) = gradedιLinear R ℒ x := by
  change RingQuot.liftAlgHom R ⟨TensorAlgebra.lift R (gradedιLinear R ℒ), _⟩
    (RingQuot.mkAlgHom R (EnvelopingSuperRel R ℒ) (TensorAlgebra.ι R x)) = gradedιLinear R ℒ x
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, TensorAlgebra.lift_ι_apply]

private lemma envelopingDecompose_right_inv :
    (DirectSum.coeAlgHom (envelopingSuperGrading R ℒ)).comp
      (envelopingDecomposeAlgHom R ℒ) = AlgHom.id R (EnvelopingSuperalgebra R ℒ) := by
  refine enveloping_hom_ext R ℒ (linearMap_ext_of_mem ℒ fun i x hx ↦ ?_)
  change DirectSum.coeAlgHom (envelopingSuperGrading R ℒ)
    (envelopingDecomposeAlgHom R ℒ (envelopingι R ℒ x)) = envelopingι R ℒ x
  rw [envelopingDecomposeAlgHom_ι, gradedιLinear_apply R ℒ hx, DirectSum.coeAlgHom_of]

private lemma envelopingDecompose_left_inv :
    ∀ (i : ZMod 2) (x : ↥(envelopingSuperGrading R ℒ i)),
      envelopingDecomposeAlgHom R ℒ (x : EnvelopingSuperalgebra R ℒ) =
        DirectSum.of (fun j : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ j)) i x := by
  intro i ⟨x, hx⟩
  induction hx using Submodule.span_induction with
  | mem _ hy =>
    obtain ⟨l, hl, rfl⟩ := hy
    have hprod : ∀ t : List (Σ j : ZMod 2, ↥(ℒ j)),
        envelopingDecomposeAlgHom R ℒ (t.map fun z ↦ envelopingι R ℒ (z.2 : L)).prod =
          DirectSum.of (fun j : ZMod 2 ↦ ↥(envelopingSuperGrading R ℒ j))
            (t.map Sigma.fst).sum
            ⟨(t.map fun z ↦ envelopingι R ℒ (z.2 : L)).prod,
              Submodule.subset_span ⟨t, rfl, rfl⟩⟩ := fun t ↦ by
      induction t with
      | nil => simp [DirectSum.one_def]; rfl
      | cons z t ih =>
        simp only [List.map_cons, List.prod_cons, map_mul, envelopingDecomposeAlgHom_ι,
          gradedιLinear_apply R ℒ z.2.property, ih, DirectSum.of_mul_of]; rfl
    exact hl ▸ hprod l
  | zero => rw [map_zero]; exact (map_zero (DirectSum.of _ i)).symm
  | add _ _ _ _ ha hb => rw [map_add, ha, hb, ← map_add]; rfl
  | smul _ _ _ ha => rw [map_smul, ha, ← DirectSum.of_smul]; rfl

/-- Internal `GradedAlgebra` structure on `EnvelopingSuperalgebra R ℒ`. -/
@[instance_reducible] def mkGradedAlgebraEnvelopingSuperGrading :
    GradedAlgebra (envelopingSuperGrading R ℒ) :=
  GradedAlgebra.ofAlgHom (envelopingSuperGrading R ℒ) (envelopingDecomposeAlgHom R ℒ)
    (envelopingDecompose_right_inv R ℒ) (envelopingDecompose_left_inv R ℒ)

end GradingConstruction

/-- The universal enveloping superalgebra is an internally `ZMod 2`-graded `R`-algebra. -/
instance instGradedAlgebraEnvelopingSuperGrading :
    GradedAlgebra (envelopingSuperGrading R ℒ) :=
  mkGradedAlgebraEnvelopingSuperGrading R ℒ

/-- Definitional equality between `instGradedAlgebraEnvelopingSuperGrading` and
`mkGradedAlgebraEnvelopingSuperGrading`. -/
theorem instGradedAlgebraEnvelopingSuperGrading_eq :
    instGradedAlgebraEnvelopingSuperGrading R ℒ =
      mkGradedAlgebraEnvelopingSuperGrading R ℒ := (rfl)

/-- Homogeneous projections on `EnvelopingSuperalgebra R ℒ` intertwine `envelopingι R ℒ` with
`proj ℒ i`. -/
@[simp, grind =] theorem proj_envelopingSuperGrading_ι (i : ZMod 2) (x : L) :
    proj (envelopingSuperGrading R ℒ) i (envelopingι R ℒ x) = envelopingι R ℒ (proj ℒ i x) := by
  have hx : envelopingι R ℒ (proj ℒ 0 x) + envelopingι R ℒ (proj ℒ 1 x) = envelopingι R ℒ x := by
    rw [← map_add, proj_zero_add_proj_one]
  have h0 := envelopingι_mem R ℒ (proj_mem ℒ 0 x)
  have h1 := envelopingι_mem R ℒ (proj_mem ℒ 1 x)
  conv_lhs => rw [← hx]
  rcases eq_zero_or_eq_one i with rfl | rfl
  · rw [map_add, proj_of_mem_same _ h0, proj_of_mem_ne _ h1 (by decide), add_zero]
  · rw [map_add, proj_of_mem_ne _ h0 (by decide), proj_of_mem_same _ h1, zero_add]

/-- Every universal lift `envelopingLiftAlgHom R ℒ f hbr` into an associative `R`-algebra with
graded multiplication `[SetLike.GradedMonoid 𝒜]` maps `envelopingSuperGrading R ℒ i` into `𝒜 i`
whenever `f` preserves parity (`f (ℒ j) ⊆ 𝒜 j`). -/
theorem envelopingLiftAlgHom_mem_grading {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [SetLike.GradedMonoid 𝒜] (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y))
    {i : ZMod 2} {u : EnvelopingSuperalgebra R ℒ} (hu : u ∈ envelopingSuperGrading R ℒ i) :
    envelopingLiftAlgHom R ℒ f hbr u ∈ 𝒜 i := by
  rw [envelopingSuperGrading_def] at hu
  induction hu using Submodule.span_induction with
  | mem _ hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    have hlist : ∀ t : List (Σ j : ZMod 2, ↥(ℒ j)),
        envelopingLiftAlgHom R ℒ f hbr (t.map fun z ↦ envelopingι R ℒ (z.2 : L)).prod ∈
          𝒜 (t.map Sigma.fst).sum := fun t ↦ by
      induction t with
      | nil => simpa using SetLike.one_mem_graded 𝒜
      | cons z t ih =>
        simp only [List.map_cons, List.prod_cons, List.sum_cons, map_mul, envelopingLiftAlgHom_ι]
        exact SetLike.mul_mem_graded (hdeg z.2.property) ih
    exact hl ▸ hlist l
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul r _ _ ha =>
    change envelopingLiftAlgHom R ℒ f hbr (r • _) ∈ 𝒜 i
    rw [map_smul]; exact Submodule.smul_mem _ r ha

/-- When `𝒜` carries `[GradedAlgebra 𝒜]`, `envelopingLiftAlgHom R ℒ f hbr` is homogeneous of even
degree `0`. -/
theorem isHomogeneous_zero_envelopingLiftAlgHom {A : Type*} [Ring A] [Algebra R A]
    (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜] (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) :
    LinearMap.IsHomogeneous (envelopingLiftAlgHom R ℒ f hbr).toLinearMap
      (envelopingSuperGrading R ℒ) 𝒜 0 :=
  LinearMap.isHomogeneous_def.mpr fun _ _ hu ↦ by
    rw [add_zero]; exact envelopingLiftAlgHom_mem_grading R ℒ 𝒜 f hdeg hbr hu

section UniversalProperty

variable {A : Type*} [Ring A] [Algebra R A]
variable (𝒜 : ZMod 2 → Submodule R A) [GradedAlgebra 𝒜]

/-- Universal property of `EnvelopingSuperalgebra R ℒ`: any parity-preserving `R`-linear map
`f : L →ₗ[R] A` into a `ZMod 2`-graded `R`-algebra `(A, 𝒜)` sending `[x, y]` to
`supercommutator i j (f x) (f y)` lifts uniquely to `envelopingSuperGrading R ℒ →ₐᵍ[R] 𝒜`. -/
def envelopingLift (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) :
    envelopingSuperGrading R ℒ →ₐᵍ[R] 𝒜 where
  toAlgHom := envelopingLiftAlgHom R ℒ f hbr
  map_mem := fun {_ _} hu ↦ envelopingLiftAlgHom_mem_grading R ℒ 𝒜 f hdeg hbr hu

@[simp, grind =] theorem envelopingLift_ι (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) (x : L) :
    envelopingLift R ℒ 𝒜 f hdeg hbr (envelopingι R ℒ x) = f x :=
  envelopingLiftAlgHom_ι R ℒ f hbr x

/-- Composition of `envelopingLift` with `envelopingι R ℒ` equals `f`. -/
@[simp, grind =] theorem envelopingLift_comp_ι (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) :
    (envelopingLift R ℒ 𝒜 f hdeg hbr : EnvelopingSuperalgebra R ℒ →ₐ[R] A).toLinearMap.comp
      (envelopingι R ℒ) = f :=
  LinearMap.ext (envelopingLift_ι R ℒ 𝒜 f hdeg hbr)

/-- Uniqueness of `envelopingLift` as an `R`-algebra homomorphism. -/
theorem envelopingLift_toAlgHom_unique (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y))
    (g : EnvelopingSuperalgebra R ℒ →ₐ[R] A) (hg : g.toLinearMap.comp (envelopingι R ℒ) = f) :
    g = (envelopingLift R ℒ 𝒜 f hdeg hbr : EnvelopingSuperalgebra R ℒ →ₐ[R] A) :=
  enveloping_hom_ext R ℒ (hg.trans (envelopingLift_comp_ι R ℒ 𝒜 f hdeg hbr).symm)

/-- Uniqueness of `envelopingLift` as a graded `R`-algebra homomorphism. -/
theorem envelopingLift_unique (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y))
    (g : envelopingSuperGrading R ℒ →ₐᵍ[R] 𝒜)
    (hg : (g : EnvelopingSuperalgebra R ℒ →ₐ[R] A).toLinearMap.comp (envelopingι R ℒ) = f) :
    g = envelopingLift R ℒ 𝒜 f hdeg hbr :=
  GradedAlgHom.coe_toAlgHom_injective (envelopingLift_toAlgHom_unique R ℒ 𝒜 f hdeg hbr g hg)

/-- The graded universal lift `envelopingLift R ℒ 𝒜 f hdeg hbr` is homogeneous of degree `0`. -/
theorem isHomogeneous_zero_envelopingLift (f : L →ₗ[R] A)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → f x ∈ 𝒜 i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → supercommutator i j (f x) (f y) = f (bracket ℒ x y)) :
    LinearMap.IsHomogeneous
      (envelopingLift R ℒ 𝒜 f hdeg hbr : EnvelopingSuperalgebra R ℒ →ₐ[R] A).toLinearMap
      (envelopingSuperGrading R ℒ) 𝒜 0 :=
  isHomogeneous_zero_envelopingLiftAlgHom R ℒ 𝒜 f hdeg hbr

end UniversalProperty

section Functoriality

variable {M : Type*} [AddCommGroup M] [Module R M]
variable (ℳ : ZMod 2 → Submodule R M) [DirectSum.Decomposition ℳ] [LieSuperalgebra R ℳ]

/-- Functoriality of `EnvelopingSuperalgebra` on parity-preserving Lie superalgebra morphisms. -/
def envelopingMap (φ : L →ₗ[R] M)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → φ x ∈ ℳ i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → φ (bracket ℒ x y) = bracket ℳ (φ x) (φ y)) :
    envelopingSuperGrading R ℒ →ₐᵍ[R] envelopingSuperGrading R ℳ :=
  envelopingLift R ℒ (envelopingSuperGrading R ℳ) ((envelopingι R ℳ).comp φ)
    (fun _ _ hx ↦ envelopingι_mem R ℳ (hdeg hx)) fun _ _ _ _ hx hy ↦ by
      simp only [LinearMap.comp_apply]
      rw [supercommutator_envelopingι R ℳ (hdeg hx) (hdeg hy), hbr hx hy]

@[simp, grind =] theorem envelopingMap_ι (φ : L →ₗ[R] M)
    (hdeg : ∀ ⦃i : ZMod 2⦄ ⦃x : L⦄, x ∈ ℒ i → φ x ∈ ℳ i)
    (hbr : ∀ ⦃i j : ZMod 2⦄ ⦃x y : L⦄,
      x ∈ ℒ i → y ∈ ℒ j → φ (bracket ℒ x y) = bracket ℳ (φ x) (φ y)) (x : L) :
    envelopingMap R ℒ ℳ φ hdeg hbr (envelopingι R ℒ x) = envelopingι R ℳ (φ x) :=
  envelopingLift_ι R ℒ (envelopingSuperGrading R ℳ) _ _ _ x

end Functoriality

end EnvelopingDef


section SubalgebraSpan

variable (R : Type*) {L : Type*} [CommRing R] [AddCommGroup L] [Module R L]
variable (ℒ : ZMod 2 → Submodule R L) [DirectSum.Decomposition ℒ] [LieSuperalgebra R ℒ]

/-- The `R`-subalgebra of `EnvelopingSuperalgebra R ℒ` generated by `envelopingι R ℒ '' N`. -/
def envelopingSubalgebra (N : Submodule R L) : Subalgebra R (EnvelopingSuperalgebra R ℒ) :=
  Algebra.adjoin R (envelopingι R ℒ '' (N : Set L))

theorem envelopingSubalgebra_def (N : Submodule R L) :
    envelopingSubalgebra R ℒ N = Algebra.adjoin R (envelopingι R ℒ '' (N : Set L)) := (rfl)

theorem envelopingι_mem_envelopingSubalgebra {N : Submodule R L} {x : L} (hx : x ∈ N) :
    envelopingι R ℒ x ∈ envelopingSubalgebra R ℒ N := Algebra.subset_adjoin ⟨x, hx, rfl⟩

@[simp, grind =] theorem envelopingSubalgebra_le_iff {N : Submodule R L}
    {S : Subalgebra R (EnvelopingSuperalgebra R ℒ)} :
    envelopingSubalgebra R ℒ N ≤ S ↔ ∀ x ∈ N, envelopingι R ℒ x ∈ S := by
  rw [envelopingSubalgebra_def, Algebra.adjoin_le_iff]
  exact ⟨fun h x hx ↦ h ⟨x, hx, rfl⟩, fun h _ ⟨x, hx, hEq⟩ ↦ hEq ▸ h x hx⟩

/-- Left ideal of `EnvelopingSuperalgebra R ℒ` generated by `envelopingι R ℒ x - algebraMap (χ x)`
for `x : ↥B`. -/
def inducedCharacterLeftIdeal (B : Submodule R L) (χ : ↥B →ₗ[R] R) :
    Submodule (EnvelopingSuperalgebra R ℒ) (EnvelopingSuperalgebra R ℒ) :=
  Submodule.span (EnvelopingSuperalgebra R ℒ)
    (Set.range fun x : ↥B ↦
      envelopingι R ℒ (x : L) - Algebra.algebraMap R (EnvelopingSuperalgebra R ℒ) (χ x))

theorem inducedCharacterLeftIdeal_def (B : Submodule R L) (χ : ↥B →ₗ[R] R) :
    inducedCharacterLeftIdeal R ℒ B χ = Submodule.span (EnvelopingSuperalgebra R ℒ)
      (Set.range fun x : ↥B ↦
        envelopingι R ℒ (x : L) - Algebra.algebraMap R (EnvelopingSuperalgebra R ℒ) (χ x)) := (rfl)

theorem envelopingι_sub_algebraMap_mem_inducedCharacterLeftIdeal (B : Submodule R L)
    (χ : ↥B →ₗ[R] R) (x : ↥B) :
    envelopingι R ℒ (x : L) - Algebra.algebraMap R (EnvelopingSuperalgebra R ℒ) (χ x) ∈
      inducedCharacterLeftIdeal R ℒ B χ := Submodule.subset_span ⟨x, rfl⟩

/-- When `B` is graded and `χ` vanishes on `B ⊓ ℒ 1`, `inducedCharacterLeftIdeal R ℒ B χ` is a
`ZMod 2`-graded `R`-submodule of `EnvelopingSuperalgebra R ℒ`. -/
theorem isGradedSubmodule_inducedCharacterLeftIdeal {B : Submodule R L}
    (hB : IsGradedSubmodule ℒ B) (χ : ↥B →ₗ[R] R) (hχ1 : ∀ x : ↥B, (x : L) ∈ ℒ 1 → χ x = 0) :
    IsGradedSubmodule (envelopingSuperGrading R ℒ)
      ((inducedCharacterLeftIdeal R ℒ B χ).restrictScalars R) := by
  intro i u hu
  change proj (envelopingSuperGrading R ℒ) i u ∈ inducedCharacterLeftIdeal R ℒ B χ
  have hgen : ∀ x : ↥B, ∀ q : ZMod 2, proj (envelopingSuperGrading R ℒ) q
      (envelopingι R ℒ (x : L) - Algebra.algebraMap R _ (χ x)) ∈
        inducedCharacterLeftIdeal R ℒ B χ := fun x q ↦ by
    let x₀ : ↥B := ⟨proj ℒ 0 (x : L), hB 0 x x.property⟩
    let x₁ : ↥B := ⟨proj ℒ 1 (x : L), hB 1 x x.property⟩
    have hx_sum : x = x₀ + x₁ := Subtype.ext (proj_zero_add_proj_one ℒ (x : L)).symm
    have hχ_eq : χ x = χ x₀ := by
      rw [hx_sum, map_add, hχ1 x₁ (proj_mem ℒ 1 (x : L)), add_zero]
    have hrel_split : envelopingι R ℒ (x : L) - Algebra.algebraMap R _ (χ x) =
        (envelopingι R ℒ (x₀ : L) - Algebra.algebraMap R _ (χ x₀)) + envelopingι R ℒ (x₁ : L) := by
      rw [hχ_eq, show (x : L) = (x₀ : L) + (x₁ : L) from congrArg Subtype.val hx_sum, map_add]; abel
    have heven : envelopingι R ℒ (x₀ : L) - Algebra.algebraMap R _ (χ x₀) ∈
        envelopingSuperGrading R ℒ 0 :=
      sub_mem (envelopingι_mem R ℒ (proj_mem ℒ 0 (x : L)))
        (by
          rw [Algebra.algebraMap_eq_smul_one]
          exact Submodule.smul_mem _ _ (SetLike.one_mem_graded _))
    have hodd : envelopingι R ℒ (x₁ : L) ∈ envelopingSuperGrading R ℒ 1 :=
      envelopingι_mem R ℒ (proj_mem ℒ 1 (x : L))
    rw [hrel_split, map_add]
    rcases eq_zero_or_eq_one q with rfl | rfl
    · rw [proj_of_mem_same _ heven, proj_of_mem_ne _ hodd (by decide), add_zero]
      exact envelopingι_sub_algebraMap_mem_inducedCharacterLeftIdeal R ℒ B χ x₀
    · rw [proj_of_mem_ne _ heven (by decide), proj_of_mem_same _ hodd, zero_add]
      have hm := envelopingι_sub_algebraMap_mem_inducedCharacterLeftIdeal R ℒ B χ x₁
      rwa [hχ1 x₁ (proj_mem ℒ 1 (x : L)), map_zero, sub_zero] at hm
  have hmul : ∀ a s : EnvelopingSuperalgebra R ℒ,
      (∀ q, proj (envelopingSuperGrading R ℒ) q s ∈ inducedCharacterLeftIdeal R ℒ B χ) →
      ∀ q, proj (envelopingSuperGrading R ℒ) q (a * s) ∈ inducedCharacterLeftIdeal R ℒ B χ := by
    intro a s hs q
    rw [← proj_zero_add_proj_one (envelopingSuperGrading R ℒ) a,
      ← proj_zero_add_proj_one (envelopingSuperGrading R ℒ) s]
    simp only [add_mul, mul_add, map_add]
    have hcell : ∀ p₁ p₂ : ZMod 2, proj (envelopingSuperGrading R ℒ) q
        (proj (envelopingSuperGrading R ℒ) p₁ a * proj (envelopingSuperGrading R ℒ) p₂ s) ∈
        inducedCharacterLeftIdeal R ℒ B χ := fun p₁ p₂ ↦ by
      have hm := SetLike.mul_mem_graded (proj_mem (envelopingSuperGrading R ℒ) p₁ a)
        (proj_mem (envelopingSuperGrading R ℒ) p₂ s)
      by_cases hpq : p₁ + p₂ = q
      · rw [proj_of_mem_same _ (hpq ▸ hm)]
        exact Submodule.smul_mem _ (proj (envelopingSuperGrading R ℒ) p₁ a) (hs p₂)
      · rw [proj_of_mem_ne _ hm hpq]; exact zero_mem _
    exact add_mem (add_mem (hcell 0 0) (hcell 1 0)) (add_mem (hcell 0 1) (hcell 1 1))
  have hall : ∀ q, proj (envelopingSuperGrading R ℒ) q u ∈ inducedCharacterLeftIdeal R ℒ B χ := by
    induction hu using Submodule.span_induction with
    | mem _ hy => obtain ⟨x, rfl⟩ := hy; exact hgen x
    | zero => intro q; rw [map_zero]; exact zero_mem _
    | add _ _ _ _ ha hb => intro q; rw [map_add]; exact add_mem (ha q) (hb q)
    | smul a s _ hs => exact hmul a s hs
  exact hall i

end SubalgebraSpan

end LieSuperalgebra

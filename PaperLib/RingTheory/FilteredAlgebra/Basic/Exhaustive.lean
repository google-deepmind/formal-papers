module

public import PaperLib.RingTheory.Poisson.AssociatedGraded.Basic
public import PaperLib.RingTheory.Poisson.AssociatedGraded.DifferentialOperator
public import PaperLib.RingTheory.Poisson.AssociatedGraded.Semiclassical

/-!
# Exhaustive Algebra Filtrations, Standard Constructions, and Strict Morphisms

Building on `Algebra.Filtration.prev`, `Algebra.Filtration.GradedPiece`,
`Algebra.Filtration.AssociatedGraded`, `Algebra.Filtration.symbol`, and
`Algebra.Filtration.mapAssociatedGraded` (`PaperLib.RingTheory.Poisson.AssociatedGraded`),
this module develops exhaustivity, standard constructions, and functorial strictness and
isomorphism criteria for increasing `ℕ`-indexed `R`-algebra filtrations `F : ℕ → Submodule R A`
satisfying `[IsRingFiltration F (Algebra.Filtration.prev F)]`:

1. **Exhaustive filtrations (`IsExhaustive`)**: supremum characterization `⨆ n, F n = ⊤`,
   directedness equivalence with pointwise membership `∀ a, ∃ n, a ∈ F n`, and basic step
   inclusions (`one_mem_step`, `algebraMap_mem_step`, `pow_one_le`).
2. **Standard constructions**: subalgebra pullback `restrictSubalgebra`, product `prod`, degree
   rescaling `rescale`, trivial full filtration `trivialFiltration`, and scalar base filtration
   `scalarFiltration`, together with their `IsRingFiltration` and `IsExhaustive` instances.
3. **Degree-reflecting and strict filtered morphisms**: `IsDegreeReflecting`,
   `IsImageStrictAlgHom`, `IsStrictAlgHom`, stepwise surjectivity lifting
   (`map_eq_of_surjective_mapGradedPiece_le`), surjectivity and injectivity criteria for
   `mapAssociatedGraded` (`surjective_mapAssociatedGraded_iff`,
   `injective_mapAssociatedGraded_iff`), the filtered algebra isomorphism theorem
   (`bijective_mapAssociatedGraded_iff_of_isExhaustive`), and explicit associated graded
   equivalences (`associatedGradedAlgEquiv`).

## Main declarations

- `Algebra.Filtration.IsExhaustive`, `Algebra.Filtration.isExhaustive_iff_forall_exists_mem`,
  `Algebra.Filtration.exists_mem`, `Algebra.Filtration.pow_one_le`.
- `Algebra.Filtration.restrictSubalgebra`, `Algebra.Filtration.prod`,
  `Algebra.Filtration.rescale`, `Algebra.Filtration.trivialFiltration`,
  `Algebra.Filtration.scalarFiltration`.
- `Algebra.Filtration.IsDegreeReflecting`, `Algebra.Filtration.IsImageStrictAlgHom`,
  `Algebra.Filtration.IsStrictAlgHom`,
  `Algebra.Filtration.map_eq_of_surjective_mapGradedPiece_le`,
  `Algebra.Filtration.surjective_mapAssociatedGraded_iff`,
  `Algebra.Filtration.surjective_mapAssociatedGraded_iff_of_isExhaustive`,
  `Algebra.Filtration.injective_mapAssociatedGraded_iff`,
  `Algebra.Filtration.injective_mapAssociatedGraded_iff_of_isExhaustive`,
  `Algebra.Filtration.bijective_mapAssociatedGraded_iff_of_isExhaustive`,
  `Algebra.Filtration.associatedGradedAlgEquiv`.
- `Algebra.Filtration.not_isExhaustive_scalarFiltration_prod`,
  `Algebra.Filtration.isStrictAlgHom_id_trivialFiltration`,
  `Algebra.Filtration.isImageStrictAlgHom_and_not_isDegreeReflecting_fst`,
  `Algebra.Filtration.not_isImageStrictAlgHom_id_scalar_to_trivial`.

## References

* Hung Yean Loke, Gordan Savin, *A finiteness result for split exceptional dual pairs*,
  arXiv:2610.38222 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace Algebra.Filtration

/-! ### Exhaustivity and standard constructions of increasing algebra filtrations -/

section Exhaustive

variable {R A : Type*} [Semiring R] [AddCommMonoid A] [Module R A]

/-- An `ℕ`-indexed family of `R`-submodules `F : ℕ → Submodule R A` (including increasing
`R`-algebra filtrations) is exhaustive if the supremum of all filtration steps equals `⊤`. -/
class IsExhaustive (F : ℕ → Submodule R A) : Prop where
  /-- The filtration steps span the entire module or algebra. -/
  iSup_eq_top : (⨆ n : ℕ, F n) = ⊤

/-- Definitional characterization of `IsExhaustive F` as `(⨆ n : ℕ, F n) = ⊤`. -/
theorem isExhaustive_def (F : ℕ → Submodule R A) :
    IsExhaustive F ↔ (⨆ n : ℕ, F n) = ⊤ :=
  ⟨fun h ↦ h.iSup_eq_top, fun h ↦ ⟨h⟩⟩

/-- For an exhaustive family `F : ℕ → Submodule R A`, the supremum `⨆ n, F n` equals `⊤`. -/
@[simp, grind =]
theorem iSup_eq_top_of_isExhaustive (F : ℕ → Submodule R A) [IsExhaustive F] :
    (⨆ n : ℕ, F n) = ⊤ :=
  IsExhaustive.iSup_eq_top

private lemma mem_iSup_iff_exists_mem {F : ℕ → Submodule R A} (hF : Monotone F) (a : A) :
    a ∈ (⨆ n : ℕ, F n) ↔ ∃ n : ℕ, a ∈ F n :=
  Submodule.mem_iSup_of_directed F hF.directed_le

/-- A monotone family `F : ℕ → Submodule R A` is exhaustive iff every element of `A` belongs to
some filtration step `F n`. -/
theorem isExhaustive_iff_forall_exists_mem {F : ℕ → Submodule R A} (hF : Monotone F) :
    IsExhaustive F ↔ ∀ a : A, ∃ n : ℕ, a ∈ F n := by
  rw [isExhaustive_def]
  exact ⟨fun h a ↦ (mem_iSup_iff_exists_mem hF a).mp (h ▸ Submodule.mem_top),
    fun h ↦ top_unique fun a _ ↦ (mem_iSup_iff_exists_mem hF a).mpr (h a)⟩

/-- Every element of `A` belongs to some step `F n` of a monotone exhaustive family
`F : ℕ → Submodule R A`. -/
theorem IsExhaustive.exists_mem_of_monotone {F : ℕ → Submodule R A} [IsExhaustive F]
    (hF : Monotone F) (a : A) : ∃ n : ℕ, a ∈ F n :=
  (isExhaustive_iff_forall_exists_mem hF).mp inferInstance a

end Exhaustive

section ExhaustiveAndConstructions

variable {R A B C : Type*} [CommRing R] [Ring A] [_root_.Algebra R A]
  [Ring B] [_root_.Algebra R B] [Ring C] [_root_.Algebra R C]

/-- Every element of `A` belongs to some step `F n` of an exhaustive filtration. -/
theorem exists_mem (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] [IsExhaustive F]
    (a : A) : ∃ n : ℕ, a ∈ F n :=
  IsExhaustive.exists_mem_of_monotone (mono F) a

/-- `1 : A` belongs to every filtration step `F n`. -/
theorem one_mem_step (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] (n : ℕ) :
    (1 : A) ∈ F n :=
  mono F (Nat.zero_le n) (SetLike.one_mem_graded F)

/-- `algebraMap R A r` belongs to every filtration step `F n`. -/
theorem algebraMap_mem_step (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] (r : R)
    (n : ℕ) : algebraMap R A r ∈ F n :=
  mono F (Nat.zero_le n) (algebraMap_mem_zero F r)

/-- Powers of the degree-`1` step satisfy `(F 1) ^ n ≤ F n` for every `n : ℕ`. -/
theorem pow_one_le (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] (n : ℕ) :
    F 1 ^ n ≤ F n := by
  induction n with
  | zero =>
    rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact SetLike.one_mem_graded F
  | succ n ih =>
    rw [pow_succ']
    refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
    simpa only [Nat.add_comm 1 n] using SetLike.mul_mem_graded ha (ih hb)

/-- Induced filtration `F_n S = F_n A ∩ S` on an `R`-subalgebra `S : Subalgebra R A`. -/
def restrictSubalgebra (F : ℕ → Submodule R A) (S : Subalgebra R A) : ℕ → Submodule R S := fun n ↦
  (F n).comap S.val.toLinearMap

/-- Definitional characterization of `restrictSubalgebra F S n` as
`(F n).comap S.val.toLinearMap`. -/
theorem restrictSubalgebra_def (F : ℕ → Submodule R A) (S : Subalgebra R A) (n : ℕ) :
    restrictSubalgebra F S n = (F n).comap S.val.toLinearMap := by rfl

/-- Membership in `restrictSubalgebra F S n` is equivalent to membership of the coerced element in
`F n`. -/
@[simp, grind =]
theorem mem_restrictSubalgebra_iff (F : ℕ → Submodule R A) (S : Subalgebra R A) (n : ℕ) (s : S) :
    s ∈ restrictSubalgebra F S n ↔ (s : A) ∈ F n := Iff.rfl

/-- A `SetLike.GradedMonoid` structure on `F` induces one on `restrictSubalgebra F S`. -/
instance instGradedMonoidRestrictSubalgebra (F : ℕ → Submodule R A) [SetLike.GradedMonoid F]
    (S : Subalgebra R A) : SetLike.GradedMonoid (restrictSubalgebra F S) where
  one_mem := SetLike.one_mem_graded F
  mul_mem {_ _ _ _} hx hy :=
    (mem_restrictSubalgebra_iff F S _ _).mpr
      (SetLike.mul_mem_graded ((mem_restrictSubalgebra_iff F S _ _).mp hx)
        ((mem_restrictSubalgebra_iff F S _ _).mp hy))

/-- Restricting an increasing ring filtration `F` on `A` to a subalgebra `S` yields an increasing
ring filtration on `S`. -/
instance instIsRingFiltrationRestrictSubalgebra (F : ℕ → Submodule R A)
    [IsRingFiltration F (prev F)] (S : Subalgebra R A) :
    IsRingFiltration (restrictSubalgebra F S) (prev (restrictSubalgebra F S)) :=
  isRingFiltration fun _ _ hmn _ hs ↦ mono F hmn hs

/-- The restriction of an exhaustive increasing ring filtration `F` to any subalgebra `S` is
exhaustive. -/
instance instIsExhaustiveRestrictSubalgebra (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    [IsExhaustive F] (S : Subalgebra R A) : IsExhaustive (restrictSubalgebra F S) :=
  (isExhaustive_iff_forall_exists_mem (mono (restrictSubalgebra F S))).mpr fun s ↦
    exists_mem F (s : A)

/-- Product filtration `(FA × FB)_n = FA_n × FB_n` on `A × B`. -/
def prod (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) : ℕ → Submodule R (A × B) := fun n ↦
  (FA n).prod (FB n)

/-- Definitional characterization of `prod FA FB n` as `(FA n).prod (FB n)`. -/
theorem prod_def (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (n : ℕ) :
    prod FA FB n = (FA n).prod (FB n) := by rfl

/-- An element `x : A × B` belongs to `prod FA FB n` iff `x.1 ∈ FA n` and `x.2 ∈ FB n`. -/
@[simp, grind =]
theorem mem_prod_iff (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (n : ℕ) (x : A × B) :
    x ∈ prod FA FB n ↔ x.1 ∈ FA n ∧ x.2 ∈ FB n := Iff.rfl

/-- Product `SetLike.GradedMonoid` structure on `prod FA FB`. -/
instance instGradedMonoidProd (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B)
    [SetLike.GradedMonoid FA] [SetLike.GradedMonoid FB] : SetLike.GradedMonoid (prod FA FB) where
  one_mem := ⟨SetLike.one_mem_graded FA, SetLike.one_mem_graded FB⟩
  mul_mem {_ _ _ _} hx hy := ⟨SetLike.mul_mem_graded hx.1 hy.1, SetLike.mul_mem_graded hx.2 hy.2⟩

/-- The product of two increasing ring filtrations `FA` and `FB` is an increasing ring filtration
on `A × B`. -/
instance instIsRingFiltrationProd (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B)
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] :
    IsRingFiltration (prod FA FB) (prev (prod FA FB)) :=
  isRingFiltration fun _ _ hmn _ hx ↦ ⟨mono FA hmn hx.1, mono FB hmn hx.2⟩

/-- `prod FA FB` is exhaustive iff both `FA` and `FB` are exhaustive. -/
theorem isExhaustive_prod_iff (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B)
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] :
    IsExhaustive (prod FA FB) ↔ IsExhaustive FA ∧ IsExhaustive FB := by
  rw [isExhaustive_iff_forall_exists_mem (mono (prod FA FB)),
    isExhaustive_iff_forall_exists_mem (mono FA), isExhaustive_iff_forall_exists_mem (mono FB)]
  refine ⟨fun h ↦ ⟨fun a ↦ ?_, fun b ↦ ?_⟩, fun ⟨hA, hB⟩ ⟨a, b⟩ ↦ ?_⟩
  · obtain ⟨n, hn, -⟩ := h (a, 0)
    exact ⟨n, hn⟩
  · obtain ⟨n, -, hn⟩ := h (0, b)
    exact ⟨n, hn⟩
  · obtain ⟨m, hm⟩ := hA a
    obtain ⟨n, hn⟩ := hB b
    exact ⟨max m n, mono FA (le_max_left m n) hm, mono FB (le_max_right m n) hn⟩

/-- The product of two exhaustive increasing ring filtrations `FA` and `FB` is exhaustive. -/
instance instIsExhaustiveProd (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B)
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)]
    [IsExhaustive FA] [IsExhaustive FB] : IsExhaustive (prod FA FB) :=
  (isExhaustive_prod_iff FA FB).mpr ⟨inferInstance, inferInstance⟩

/-- Rescaled filtration `F^{\langle d \rangle}_n = F_{d * n}` for `d : ℕ`. -/
def rescale (F : ℕ → Submodule R A) (d : ℕ) : ℕ → Submodule R A := fun n ↦ F (d * n)

/-- Stepwise evaluation of the `d`-rescaled filtration: `rescale F d n = F (d * n)`. -/
@[simp, grind =]
theorem rescale_apply (F : ℕ → Submodule R A) (d n : ℕ) : rescale F d n = F (d * n) := by rfl

/-- Rescaling a filtration by `1` leaves it unchanged. -/
@[simp]
theorem rescale_one (F : ℕ → Submodule R A) : rescale F 1 = F := by
  funext n; simp only [rescale_apply, one_mul]

/-- Iterated rescaling composes multiplicatively: `rescale (rescale F d) e = rescale F (d * e)`. -/
theorem rescale_mul (F : ℕ → Submodule R A) (d e : ℕ) :
    rescale (rescale F d) e = rescale F (d * e) := by
  funext n; simp only [rescale_apply, Nat.mul_assoc]

/-- Rescaling preserves `SetLike.GradedMonoid`. -/
instance instGradedMonoidRescale (F : ℕ → Submodule R A) [SetLike.GradedMonoid F] (d : ℕ) :
    SetLike.GradedMonoid (rescale F d) where
  one_mem := by simpa only [rescale_apply, mul_zero] using SetLike.one_mem_graded F
  mul_mem {i j _ _} hx hy := by
    rw [rescale_apply] at hx hy ⊢
    simpa only [Nat.mul_add] using SetLike.mul_mem_graded hx hy

/-- Rescaling an increasing ring filtration `F` by any `d : ℕ` yields an increasing ring
filtration. -/
instance instIsRingFiltrationRescale (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)]
    (d : ℕ) : IsRingFiltration (rescale F d) (prev (rescale F d)) :=
  isRingFiltration fun _ _ hmn ↦ mono F (Nat.mul_le_mul_left d hmn)

/-- For `1 ≤ d`, `rescale F d` is exhaustive iff `F` is exhaustive. -/
theorem isExhaustive_rescale_iff (F : ℕ → Submodule R A) [IsRingFiltration F (prev F)] {d : ℕ}
    (hd : 1 ≤ d) : IsExhaustive (rescale F d) ↔ IsExhaustive F := by
  rw [isExhaustive_iff_forall_exists_mem (mono (rescale F d)),
    isExhaustive_iff_forall_exists_mem (mono F)]
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨n, hn⟩ := h a
    exact ⟨d * n, hn⟩
  · obtain ⟨n, hn⟩ := h a
    exact ⟨n, mono F (Nat.le_mul_of_pos_left n hd) hn⟩

variable (R A) in
/-- Trivial full filtration `T_n A = ⊤` for all `n : ℕ`. -/
def trivialFiltration : ℕ → Submodule R A := fun _ ↦ ⊤

/-- Definitional characterization of `trivialFiltration R A` as the constant `⊤` filtration. -/
theorem trivialFiltration_def : trivialFiltration R A = fun _ ↦ (⊤ : Submodule R A) := by rfl

/-- Every step of `trivialFiltration R A` equals `⊤`. -/
@[simp, grind =]
theorem trivialFiltration_apply (n : ℕ) : trivialFiltration R A n = ⊤ := by rfl

/-- `SetLike.GradedOne` instance for `trivialFiltration R A`. -/
instance instGradedOneTrivialFiltration : SetLike.GradedOne (trivialFiltration R A) where
  one_mem := Submodule.mem_top

/-- `SetLike.GradedMul` instance for `trivialFiltration R A`. -/
instance instGradedMulTrivialFiltration : SetLike.GradedMul (trivialFiltration R A) where
  mul_mem {_ _ _ _} _ _ := Submodule.mem_top

/-- `SetLike.GradedMonoid` instance for `trivialFiltration R A`. -/
instance instGradedMonoidTrivialFiltration : SetLike.GradedMonoid (trivialFiltration R A) where

/-- `trivialFiltration R A` is an increasing ring filtration on `A`. -/
instance instIsRingFiltrationTrivialFiltration :
    IsRingFiltration (trivialFiltration R A) (prev (trivialFiltration R A)) :=
  isRingFiltration fun _ _ _ ↦ le_rfl

/-- `trivialFiltration R A` is exhaustive. -/
instance instIsExhaustiveTrivialFiltration : IsExhaustive (trivialFiltration R A) :=
  (isExhaustive_iff_forall_exists_mem (mono (trivialFiltration R A))).mpr fun _ ↦
    ⟨0, Submodule.mem_top⟩

variable (R A) in
/-- Scalar base filtration `B_n A = 1 = LinearMap.range (Algebra.linearMap R A)`. -/
def scalarFiltration : ℕ → Submodule R A := fun _ ↦ 1

/-- Definitional characterization of `scalarFiltration R A` as the constant `1` submodule
filtration. -/
theorem scalarFiltration_def : scalarFiltration R A = fun _ ↦ (1 : Submodule R A) := by rfl

/-- Every step of `scalarFiltration R A` equals `1`. -/
@[simp, grind =]
theorem scalarFiltration_apply (n : ℕ) : scalarFiltration R A n = 1 := by rfl

/-- `SetLike.GradedOne` instance for `scalarFiltration R A`. -/
instance instGradedOneScalarFiltration : SetLike.GradedOne (scalarFiltration R A) where
  one_mem := by
    rw [scalarFiltration_apply, Submodule.one_eq_span]
    exact Submodule.subset_span (Set.mem_singleton 1)

/-- `SetLike.GradedMul` instance for `scalarFiltration R A`. -/
instance instGradedMulScalarFiltration : SetLike.GradedMul (scalarFiltration R A) where
  mul_mem {_ _ _ _} hx hy := by
    simpa only [scalarFiltration_apply, mul_one] using Submodule.mul_mem_mul hx hy

/-- `SetLike.GradedMonoid` instance for `scalarFiltration R A`. -/
instance instGradedMonoidScalarFiltration : SetLike.GradedMonoid (scalarFiltration R A) where

/-- `scalarFiltration R A` is an increasing ring filtration on `A`. -/
instance instIsRingFiltrationScalarFiltration :
    IsRingFiltration (scalarFiltration R A) (prev (scalarFiltration R A)) :=
  isRingFiltration fun _ _ _ ↦ le_rfl

/-! ### Degree-reflecting and strict filtered algebra homomorphisms -/

/-- A map `φ : A →ₐ[R] B` is degree-reflecting if `φ a ∈ FB n → a ∈ FA n` for all `n` and `a`. -/
def IsDegreeReflecting (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) : Prop :=
  ∀ (n : ℕ) ⦃a : A⦄, φ a ∈ FB n → a ∈ FA n

/-- Definitional equality for `IsDegreeReflecting FA FB φ`. -/
theorem isDegreeReflecting_def (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B)
    (φ : A →ₐ[R] B) :
    IsDegreeReflecting FA FB φ = (∀ (n : ℕ) ⦃a : A⦄, φ a ∈ FB n → a ∈ FA n) := by rfl

/-- Pointwise characterization of `IsDegreeReflecting FA FB φ`. -/
@[grind =]
theorem isDegreeReflecting_iff (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B)
    (φ : A →ₐ[R] B) :
    IsDegreeReflecting FA FB φ ↔ ∀ (n : ℕ) ⦃a : A⦄, φ a ∈ FB n → a ∈ FA n := Iff.rfl

/-- `φ : A →ₐ[R] B` is image-strict if it is filtered and `(FA n).map φ = FB n ⊓ φ.range` for
every `n : ℕ`. -/
def IsImageStrictAlgHom (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) : Prop :=
  IsFilteredAlgHom FA FB φ ∧
    ∀ n : ℕ, (FA n).map φ.toLinearMap = FB n ⊓ LinearMap.range φ.toLinearMap

/-- Definitional equality for `IsImageStrictAlgHom FA FB φ`. -/
theorem isImageStrictAlgHom_def (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B)
    (φ : A →ₐ[R] B) :
    IsImageStrictAlgHom FA FB φ =
      (IsFilteredAlgHom FA FB φ ∧
        ∀ n : ℕ, (FA n).map φ.toLinearMap = FB n ⊓ LinearMap.range φ.toLinearMap) := by rfl

/-- Characterization of `IsImageStrictAlgHom FA FB φ` in terms of filtration preservation and image
intersections. -/
@[grind =]
theorem isImageStrictAlgHom_iff (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B)
    (φ : A →ₐ[R] B) :
    IsImageStrictAlgHom FA FB φ ↔
      IsFilteredAlgHom FA FB φ ∧
        ∀ n : ℕ, (FA n).map φ.toLinearMap = FB n ⊓ LinearMap.range φ.toLinearMap := Iff.rfl

/-- `φ : A →ₐ[R] B` is strictly degree-preserving if it is both filtered and degree-reflecting,
equivalently `φ a ∈ FB n ↔ a ∈ FA n` for all `n` and `a`. -/
def IsStrictAlgHom (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) : Prop :=
  IsFilteredAlgHom FA FB φ ∧ IsDegreeReflecting FA FB φ

/-- Definitional equality for `IsStrictAlgHom FA FB φ`. -/
theorem isStrictAlgHom_def (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) :
    IsStrictAlgHom FA FB φ = (IsFilteredAlgHom FA FB φ ∧ IsDegreeReflecting FA FB φ) := by rfl

/-- Pointwise equivalence characterization of `IsStrictAlgHom FA FB φ`: `φ a ∈ FB n ↔ a ∈ FA n`
for all `n : ℕ` and `a : A`. -/
@[grind =]
theorem isStrictAlgHom_iff (FA : ℕ → Submodule R A) (FB : ℕ → Submodule R B) (φ : A →ₐ[R] B) :
    IsStrictAlgHom FA FB φ ↔ ∀ (n : ℕ) (a : A), φ a ∈ FB n ↔ a ∈ FA n := by
  rw [isStrictAlgHom_def, isFilteredAlgHom_iff, isDegreeReflecting_iff]
  exact ⟨fun ⟨hf, hr⟩ n a ↦ ⟨fun h ↦ hr n h, fun h ↦ hf n h⟩,
    fun h ↦ ⟨fun n a ha ↦ (h n a).mpr ha, fun n a ha ↦ (h n a).mp ha⟩⟩

/-- Subalgebra inclusion `S.val : S →ₐ[R] A` is strictly degree-preserving for
`restrictSubalgebra F S`. -/
theorem isStrictAlgHom_subalgebraVal (F : ℕ → Submodule R A) (S : Subalgebra R A) :
    IsStrictAlgHom (restrictSubalgebra F S) F S.val :=
  (isStrictAlgHom_iff _ _ _).mpr fun _ _ ↦ Iff.rfl

private lemma mapAssociatedGraded_apply_deg {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) (x : AssociatedGraded FA) (k : ℕ) :
    (mapAssociatedGraded hφ x) k = mapGradedPiece hφ k (x k) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add p q hp hq =>
    rw [map_add, DirectSum.add_apply, DirectSum.add_apply, map_add, hp, hq]
  | of i w =>
    obtain ⟨a, rfl⟩ := principalSymbol_surjective FA i w
    change (mapAssociatedGraded hφ (symbol FA i a)) k =
      mapGradedPiece hφ k ((DirectSum.of (GradedPiece FA) i (principalSymbol FA i a)) k)
    rw [mapAssociatedGraded_symbol, symbol_def, LinearMap.comp_apply, DirectSum.lof_eq_of]
    by_cases hik : i = k
    · subst hik
      rw [DirectSum.of_eq_same, DirectSum.of_eq_same, mapGradedPiece_principalSymbol]
    · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm hik), DirectSum.of_eq_of_ne _ _ _ (Ne.symm hik),
        map_zero]

/-- Stepwise surjectivity lifting: if `mapGradedPiece hφ k` is surjective for every `k ≤ n`, then
`(FA n).map φ = FB n`. -/
theorem map_eq_of_surjective_mapGradedPiece_le {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) {n : ℕ}
    (hsurj : ∀ k ≤ n, Function.Surjective (mapGradedPiece hφ k)) :
    (FA n).map φ.toLinearMap = FB n := by
  have hφ' := (isFilteredAlgHom_iff FA FB φ).mp hφ
  induction n with
  | zero =>
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun a ha ↦ hφ' 0 ha) fun b hb ↦ ?_
    obtain ⟨u, hu⟩ := hsurj 0 le_rfl (principalSymbol FB 0 ⟨b, hb⟩)
    obtain ⟨a, rfl⟩ := principalSymbol_surjective FA 0 u
    rw [mapGradedPiece_principalSymbol, ← sub_eq_zero, ← map_sub,
      principalSymbol_eq_zero_iff, prev_zero, Submodule.mem_bot] at hu
    have hab : φ a.val = b := sub_eq_zero.mp hu
    exact ⟨a.val, a.property, hab⟩
  | succ n ih =>
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun a ha ↦ hφ' (n + 1) ha) fun b hb ↦ ?_
    obtain ⟨u, hu⟩ := hsurj (n + 1) le_rfl (principalSymbol FB (n + 1) ⟨b, hb⟩)
    obtain ⟨a₁, rfl⟩ := principalSymbol_surjective FA (n + 1) u
    rw [mapGradedPiece_principalSymbol, ← sub_eq_zero, ← map_sub,
      principalSymbol_eq_zero_iff, prev_succ] at hu
    have hu' : φ a₁.val - b ∈ FB n := hu
    have hdiff : b - φ a₁.val ∈ FB n := by
      simpa only [neg_sub] using (FB n).neg_mem hu'
    have hmem : b - φ a₁.val ∈ (FA n).map φ.toLinearMap := by
      rw [ih fun k hk ↦ hsurj k (Nat.le_succ_of_le hk)]
      exact hdiff
    rcases hmem with ⟨a₀, ha₀, ha₀_eq⟩
    refine ⟨a₁.val + a₀, (FA (n + 1)).add_mem a₁.property (mono FA (Nat.le_succ n) ha₀), ?_⟩
    have ha₀' : φ a₀ = b - φ a₁.val := ha₀_eq
    change φ (a₁.val + a₀) = b
    rw [map_add, ha₀', add_sub_cancel]

/-- `mapAssociatedGraded hφ` is surjective iff `(FA n).map φ = FB n` for every `n : ℕ`. -/
theorem surjective_mapAssociatedGraded_iff {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) :
    Function.Surjective (mapAssociatedGraded hφ) ↔
      ∀ n : ℕ, (FA n).map φ.toLinearMap = FB n := by
  refine ⟨fun hsurj n ↦ map_eq_of_surjective_mapGradedPiece_le hφ fun k _ v ↦ ?_, fun hmap y ↦ ?_⟩
  · obtain ⟨x, hx⟩ := hsurj (DirectSum.lof R ℕ (GradedPiece FB) k v)
    refine ⟨x k, ?_⟩
    rw [← mapAssociatedGraded_apply_deg hφ x k, hx, DirectSum.lof_eq_of, DirectSum.of_eq_same]
  · induction y using DirectSum.induction_on with
    | zero => exact ⟨0, map_zero _⟩
    | add u v ih₁ ih₂ =>
      rcases ih₁ with ⟨x₁, hx₁⟩
      rcases ih₂ with ⟨x₂, hx₂⟩
      exact ⟨x₁ + x₂, by rw [map_add, hx₁, hx₂]⟩
    | of n v =>
      obtain ⟨b, rfl⟩ := principalSymbol_surjective FB n v
      have hb : b.val ∈ (FA n).map φ.toLinearMap := (hmap n).symm ▸ b.property
      rcases hb with ⟨a, ha, hab⟩
      refine ⟨symbol FA n ⟨a, ha⟩, ?_⟩
      rw [mapAssociatedGraded_symbol]
      change symbol FB n ⟨φ a, _⟩ = DirectSum.of (GradedPiece FB) n (principalSymbol FB n b)
      rw [← DirectSum.lof_eq_of R, lof_principalSymbol]
      exact congrArg (symbol FB n) (Subtype.ext hab)

/-- When `FB` is exhaustive, `mapAssociatedGraded hφ` is surjective iff `φ` is surjective and
image-strict. -/
theorem surjective_mapAssociatedGraded_iff_of_isExhaustive {FA : ℕ → Submodule R A}
    {FB : ℕ → Submodule R B} [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)]
    [IsExhaustive FB] {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) :
    Function.Surjective (mapAssociatedGraded hφ) ↔
      Function.Surjective φ ∧ IsImageStrictAlgHom FA FB φ := by
  rw [surjective_mapAssociatedGraded_iff hφ, isImageStrictAlgHom_iff]
  refine ⟨fun hmap ↦ ?_, fun ⟨hsurj, _, hstrict⟩ n ↦ ?_⟩
  · have hsurj : Function.Surjective φ := fun b ↦ by
      obtain ⟨n, hn⟩ := exists_mem FB b
      have hb : b ∈ (FA n).map φ.toLinearMap := (hmap n).symm ▸ hn
      rcases hb with ⟨a, -, rfl⟩
      exact ⟨a, rfl⟩
    refine ⟨hsurj, hφ, fun n ↦ ?_⟩
    rw [hmap n, LinearMap.range_eq_top.mpr hsurj, inf_top_eq]
  · rw [hstrict n, LinearMap.range_eq_top.mpr hsurj, inf_top_eq]

/-- `mapAssociatedGraded hφ` is injective iff `φ a ∈ prev FB n → a ∈ prev FA n` for all `n` and
`a ∈ FA n`. -/
theorem injective_mapAssociatedGraded_iff {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) :
    Function.Injective (mapAssociatedGraded hφ) ↔
      ∀ (n : ℕ) ⦃a : A⦄, a ∈ FA n → φ a ∈ prev FB n → a ∈ prev FA n := by
  refine ⟨fun hinj n a ha hprev ↦ ?_, fun hrefl x y hxy ↦ ?_⟩
  · have h0 : mapAssociatedGraded hφ (symbol FA n ⟨a, ha⟩) = 0 := by
      rw [mapAssociatedGraded_symbol, symbol_eq_zero_iff]
      exact hprev
    exact (symbol_eq_zero_iff FA ⟨a, ha⟩).mp (hinj (h0.trans (map_zero _).symm))
  · rw [← sub_eq_zero] at hxy ⊢
    rw [← map_sub] at hxy
    set z := x - y
    ext n
    obtain ⟨a, ha⟩ := principalSymbol_surjective FA n (z n)
    have hzero : mapGradedPiece hφ n (principalSymbol FA n a) = 0 := by
      rw [ha, ← mapAssociatedGraded_apply_deg hφ z n, hxy, DirectSum.zero_apply]
    rw [mapGradedPiece_principalSymbol, principalSymbol_eq_zero_iff] at hzero
    rw [← ha, DirectSum.zero_apply, principalSymbol_eq_zero_iff]
    exact hrefl n a.property hzero

/-- Downward degree reflection from injective `mapAssociatedGraded`: if `a ∈ FA n`, `m ≤ n`, and
`φ a ∈ FB m`, then `a ∈ FA m`. -/
theorem mem_of_injective_mapAssociatedGraded {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] {φ : A →ₐ[R] B}
    (hφ : IsFilteredAlgHom FA FB φ) (hinj : Function.Injective (mapAssociatedGraded hφ))
    {m n : ℕ} (hmn : m ≤ n) {a : A} (han : a ∈ FA n) (hbm : φ a ∈ FB m) : a ∈ FA m := by
  have hrefl := (injective_mapAssociatedGraded_iff hφ).mp hinj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction k with
  | zero => simpa using han
  | succ k ih =>
    have hstep : a ∈ prev FA (m + k + 1) :=
      hrefl (m + k + 1) han (by rw [prev_succ]; exact mono FB (Nat.le_add_right m k) hbm)
    rw [prev_succ] at hstep
    exact ih (Nat.le_add_right m k) hstep

/-- When `FA` is exhaustive, `mapAssociatedGraded hφ` is injective iff `φ` is injective and
strictly degree-preserving. -/
theorem injective_mapAssociatedGraded_iff_of_isExhaustive {FA : ℕ → Submodule R A}
    {FB : ℕ → Submodule R B} [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)]
    [IsExhaustive FA] {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) :
    Function.Injective (mapAssociatedGraded hφ) ↔
      Function.Injective φ ∧ IsStrictAlgHom FA FB φ := by
  refine ⟨fun hinj ↦ ?_, fun ⟨hinj, hstrict⟩ ↦ ?_⟩
  · have hrefl := (injective_mapAssociatedGraded_iff hφ).mp hinj
    have hinjφ : Function.Injective φ := fun a₁ a₂ heq ↦ by
      obtain ⟨n₁, hn₁⟩ := exists_mem FA a₁
      obtain ⟨n₂, hn₂⟩ := exists_mem FA a₂
      have hd : a₁ - a₂ ∈ FA (max n₁ n₂) :=
        (FA (max n₁ n₂)).sub_mem (mono FA (le_max_left _ _) hn₁) (mono FA (le_max_right _ _) hn₂)
      have hmap0 : φ (a₁ - a₂) = 0 := by rw [map_sub, heq, sub_self]
      have h0 : a₁ - a₂ ∈ FA 0 := mem_of_injective_mapAssociatedGraded hφ hinj
        (Nat.zero_le _) hd (hmap0 ▸ (FB 0).zero_mem)
      have hbot : a₁ - a₂ ∈ prev FA 0 :=
        hrefl 0 h0 (by rw [prev_zero, Submodule.mem_bot]; exact hmap0)
      rw [prev_zero, Submodule.mem_bot] at hbot
      exact sub_eq_zero.mp hbot
    refine ⟨hinjφ, (isStrictAlgHom_iff FA FB φ).mpr fun m a ↦ ⟨fun hbm ↦ ?_,
      fun ham ↦ (isFilteredAlgHom_iff FA FB φ).mp hφ m ham⟩⟩
    obtain ⟨n, hn⟩ := exists_mem FA a
    exact mem_of_injective_mapAssociatedGraded hφ hinj (le_max_left m n)
      (mono FA (le_max_right m n) hn) hbm
  · refine (injective_mapAssociatedGraded_iff hφ).mpr fun n a _ hprev ↦ ?_
    cases n with
    | zero =>
      rw [prev_zero, Submodule.mem_bot] at hprev ⊢
      exact hinj (hprev.trans (map_zero φ).symm)
    | succ n =>
      rw [prev_succ] at hprev ⊢
      exact ((isStrictAlgHom_iff FA FB φ).mp hstrict n a).mp hprev

/-- **Filtered algebra isomorphism theorem**: between exhaustive filtrations `FA` and `FB`,
`mapAssociatedGraded hφ` is bijective iff `φ` is bijective and strictly degree-preserving. -/
theorem bijective_mapAssociatedGraded_iff_of_isExhaustive {FA : ℕ → Submodule R A}
    {FB : ℕ → Submodule R B} [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)]
    [IsExhaustive FA] [IsExhaustive FB] {φ : A →ₐ[R] B} (hφ : IsFilteredAlgHom FA FB φ) :
    Function.Bijective (mapAssociatedGraded hφ) ↔
      Function.Bijective φ ∧ IsStrictAlgHom FA FB φ := by
  rw [Function.Bijective, injective_mapAssociatedGraded_iff_of_isExhaustive hφ,
    surjective_mapAssociatedGraded_iff hφ]
  refine ⟨fun ⟨⟨hinj, hstrict⟩, hmap⟩ ↦ ⟨⟨hinj, ?_⟩, hstrict⟩,
    fun ⟨⟨hinj, hsurj⟩, hstrict⟩ ↦ ⟨⟨hinj, hstrict⟩, fun n ↦ ?_⟩⟩
  · intro b
    obtain ⟨n, hn⟩ := exists_mem FB b
    have hb : b ∈ (FA n).map φ.toLinearMap := (hmap n).symm ▸ hn
    rcases hb with ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  · have hφ' := (isFilteredAlgHom_iff FA FB φ).mp hφ
    refine le_antisymm (Submodule.map_le_iff_le_comap.mpr fun a ha ↦ hφ' n ha) fun b hb ↦ ?_
    obtain ⟨a, rfl⟩ := hsurj b
    exact ⟨a, ((isStrictAlgHom_iff FA FB φ).mp hstrict n a).mp hb, rfl⟩

/-- Explicit associated graded `R`-algebra isomorphism induced by a filtered `R`-algebra
equivalence `e : A ≃ₐ[R] B` whose inverse is also filtered. -/
noncomputable def associatedGradedAlgEquiv {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom FA FB e.toAlgHom) (hesym : IsFilteredAlgHom FB FA e.symm.toAlgHom) :
    AssociatedGraded FA ≃ₐ[R] AssociatedGraded FB :=
  AlgEquiv.ofAlgHom (mapAssociatedGraded he) (mapAssociatedGraded hesym)
    (by
      rw [← mapAssociatedGraded_comp, ← mapAssociatedGraded_id FB]
      apply AlgHom.toLinearMap_injective
      refine DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ ?_
      obtain ⟨x, rfl⟩ := principalSymbol_surjective FB n u
      change mapAssociatedGraded _ (symbol FB n x) = mapAssociatedGraded _ (symbol FB n x)
      simp)
    (by
      rw [← mapAssociatedGraded_comp, ← mapAssociatedGraded_id FA]
      apply AlgHom.toLinearMap_injective
      refine DirectSum.linearMap_ext R fun n ↦ LinearMap.ext fun u ↦ ?_
      obtain ⟨x, rfl⟩ := principalSymbol_surjective FA n u
      change mapAssociatedGraded _ (symbol FA n x) = mapAssociatedGraded _ (symbol FA n x)
      simp)

/-- Action of `associatedGradedAlgEquiv e he hesym` on homogeneous symbols `symbol FA n x`. -/
@[simp]
theorem associatedGradedAlgEquiv_symbol {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom FA FB e.toAlgHom) (hesym : IsFilteredAlgHom FB FA e.symm.toAlgHom)
    {n : ℕ} (x : FA n) :
    associatedGradedAlgEquiv e he hesym (symbol FA n x) =
      symbol FB n ⟨e x.val, (isFilteredAlgHom_iff FA FB e.toAlgHom).mp he n x.property⟩ :=
  mapAssociatedGraded_symbol he x

/-- The inverse of `associatedGradedAlgEquiv e he hesym` is
`associatedGradedAlgEquiv e.symm hesym he`. -/
@[simp]
theorem associatedGradedAlgEquiv_symm {FA : ℕ → Submodule R A} {FB : ℕ → Submodule R B}
    [IsRingFiltration FA (prev FA)] [IsRingFiltration FB (prev FB)] (e : A ≃ₐ[R] B)
    (he : IsFilteredAlgHom FA FB e.toAlgHom) (hesym : IsFilteredAlgHom FB FA e.symm.toAlgHom) :
    (associatedGradedAlgEquiv e he hesym).symm = associatedGradedAlgEquiv e.symm hesym he := by
  ext x
  rfl

end ExhaustiveAndConstructions

/-! ### Positive and negative separation witnesses -/

section Witnesses

private lemma one_zero_notMem_scalarFiltration {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    ((1 : R), (0 : R)) ∉ scalarFiltration R (R × R) n := by
  rw [scalarFiltration_apply, Submodule.one_eq_range]
  rintro ⟨r, hr⟩
  have h1 : r = 1 := congrArg Prod.fst hr
  have h0 : r = 0 := congrArg Prod.snd hr
  exact one_ne_zero (h1.symm.trans h0)

/-- Negative witness for `IsExhaustive`: over any nontrivial commutative ring `R`, the scalar
filtration on `R × R` is not exhaustive (since `(1, 0)` belongs to no filtration step). -/
theorem not_isExhaustive_scalarFiltration_prod (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsExhaustive (scalarFiltration R (R × R)) := fun hex ↦ by
  obtain ⟨n, hn⟩ := @exists_mem R (R × R) _ _ _ (scalarFiltration R (R × R)) _ hex (1, 0)
  exact one_zero_notMem_scalarFiltration n hn

/-- Positive witness for `IsDegreeReflecting`, `IsImageStrictAlgHom`, and `IsStrictAlgHom`: on
`R × R` equipped with `trivialFiltration R (R × R)`, `AlgHom.id R (R × R)` satisfies all three
strictness predicates. -/
theorem isStrictAlgHom_id_trivialFiltration (R : Type*) [CommRing R] :
    IsDegreeReflecting (trivialFiltration R (R × R)) (trivialFiltration R (R × R))
        (AlgHom.id R (R × R)) ∧
      IsImageStrictAlgHom (trivialFiltration R (R × R)) (trivialFiltration R (R × R))
        (AlgHom.id R (R × R)) ∧
      IsStrictAlgHom (trivialFiltration R (R × R)) (trivialFiltration R (R × R))
        (AlgHom.id R (R × R)) := by
  have hfilt : IsFilteredAlgHom (trivialFiltration R (R × R)) (trivialFiltration R (R × R))
      (AlgHom.id R (R × R)) :=
    (isFilteredAlgHom_iff _ _ _).mpr fun _ _ _ ↦ Submodule.mem_top
  have hrefl : IsDegreeReflecting (trivialFiltration R (R × R)) (trivialFiltration R (R × R))
      (AlgHom.id R (R × R)) := fun _ _ _ ↦ Submodule.mem_top
  refine ⟨hrefl, ⟨hfilt, fun n ↦ ?_⟩, hfilt, hrefl⟩
  simp only [trivialFiltration_apply, AlgHom.toLinearMap_id, Submodule.map_id,
    LinearMap.range_id, top_inf_eq]

/-- Separation witness between `IsImageStrictAlgHom` and `IsDegreeReflecting` / `IsStrictAlgHom`:
over any nontrivial commutative ring `R`, `AlgHom.fst R R R : R × R →ₐ[R] R` from
`scalarFiltration R (R × R)` to `trivialFiltration R R` is image-strict, yet neither
degree-reflecting nor strictly degree-preserving. -/
theorem isImageStrictAlgHom_and_not_isDegreeReflecting_fst (R : Type*) [CommRing R] [Nontrivial R] :
    IsImageStrictAlgHom (scalarFiltration R (R × R)) (trivialFiltration R R)
        (AlgHom.fst R R R) ∧
      ¬ IsDegreeReflecting (scalarFiltration R (R × R)) (trivialFiltration R R)
        (AlgHom.fst R R R) ∧
      ¬ IsStrictAlgHom (scalarFiltration R (R × R)) (trivialFiltration R R)
        (AlgHom.fst R R R) := by
  have hfilt : IsFilteredAlgHom (scalarFiltration R (R × R)) (trivialFiltration R R)
      (AlgHom.fst R R R) :=
    (isFilteredAlgHom_iff _ _ _).mpr fun _ _ _ ↦ Submodule.mem_top
  have hnotrefl : ¬ IsDegreeReflecting (scalarFiltration R (R × R)) (trivialFiltration R R)
      (AlgHom.fst R R R) := fun hrefl ↦
    one_zero_notMem_scalarFiltration 0 (hrefl 0 (a := ((1 : R), (0 : R))) Submodule.mem_top)
  refine ⟨⟨hfilt, fun n ↦ le_antisymm ?_ ?_⟩, hnotrefl, fun hstrict ↦ hnotrefl hstrict.2⟩
  · refine le_inf (fun _ _ ↦ Submodule.mem_top) ?_
    rintro _ ⟨x, -, rfl⟩
    exact ⟨x, rfl⟩
  · intro r _
    refine ⟨(r, r), ?_, rfl⟩
    rw [scalarFiltration_apply, Submodule.one_eq_range]
    exact ⟨r, rfl⟩

/-- Negative witness for `IsImageStrictAlgHom`, `IsDegreeReflecting`, and `IsStrictAlgHom`: over
any nontrivial commutative ring `R`, `AlgHom.id R (R × R)` from `scalarFiltration R (R × R)` to
`trivialFiltration R (R × R)` is filtered, yet fails all three strictness predicates. -/
theorem not_isImageStrictAlgHom_id_scalar_to_trivial (R : Type*) [CommRing R] [Nontrivial R] :
    IsFilteredAlgHom (scalarFiltration R (R × R)) (trivialFiltration R (R × R))
        (AlgHom.id R (R × R)) ∧
      ¬ IsImageStrictAlgHom (scalarFiltration R (R × R)) (trivialFiltration R (R × R))
        (AlgHom.id R (R × R)) ∧
      ¬ IsDegreeReflecting (scalarFiltration R (R × R)) (trivialFiltration R (R × R))
        (AlgHom.id R (R × R)) ∧
      ¬ IsStrictAlgHom (scalarFiltration R (R × R)) (trivialFiltration R (R × R))
        (AlgHom.id R (R × R)) := by
  have hfilt : IsFilteredAlgHom (scalarFiltration R (R × R)) (trivialFiltration R (R × R))
      (AlgHom.id R (R × R)) :=
    (isFilteredAlgHom_iff _ _ _).mpr fun _ _ _ ↦ Submodule.mem_top
  have hnotrefl : ¬ IsDegreeReflecting (scalarFiltration R (R × R)) (trivialFiltration R (R × R))
      (AlgHom.id R (R × R)) := fun hrefl ↦
    one_zero_notMem_scalarFiltration 0 (hrefl 0 (a := ((1 : R), (0 : R))) Submodule.mem_top)
  refine ⟨hfilt, fun himg ↦ ?_, hnotrefl, fun hstrict ↦ hnotrefl hstrict.2⟩
  have h0 := himg.2 0
  rw [trivialFiltration_apply, AlgHom.toLinearMap_id, Submodule.map_id, LinearMap.range_id,
    top_inf_eq] at h0
  exact one_zero_notMem_scalarFiltration 0 (h0 ▸ Submodule.mem_top)

end Witnesses

end Algebra.Filtration

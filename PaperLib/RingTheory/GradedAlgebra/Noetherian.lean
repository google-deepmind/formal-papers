module

public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Ideal

import Mathlib.RingTheory.HopkinsLevitzki
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal
import TauCeti.RingTheory.GradedAlgebra.Nakayama
import TauCeti.RingTheory.MvPolynomial.WeightedHomogeneous

/-!
# Chain Conditions on Nonnegatively Graded Rings

This module develops degree-zero ideal lifting and contraction together with the chain-condition
theory of internally graded semirings and nonnegatively (`ℕ`-)graded commutative rings:

1. **Canonical `𝒜 0`-module and ring structures on graded pieces**:
   `SetLike.GradeZero.instModule`, negation closure `DirectSum.Decomposition.neg_mem_grade`, and
   automatic `Ring`/`CommRing` instances on `𝒜 0` (`SetLike.GradeZero.instRingOfGradedRing`,
   `SetLike.GradeZero.instCommRingOfGradedRing`).
2. **Degree-zero ideal lifting, contraction, and lattice correspondence**:
   `HomogeneousIdeal.liftGradeZero`, `HomogeneousIdeal.contractGradeZero`, and the order
   isomorphism `HomogeneousIdeal.gradeZeroOrderIsoIciIrrelevant` onto
   `Set.Ici (HomogeneousIdeal.irrelevant 𝒜)`.
3. **Graded chain conditions and `ℕ`-graded Noetherian/Artinian characterizations**:
   `GradedRing.IsGradedNoetherian`, `GradedRing.IsGradedArtinian`, equivalence with finite
   generation of homogeneous left ideals, four-way `List.TFAE` characterizations of
   `IsNoetherianRing A` and `IsArtinianRing A` (`GradedRing.isNoetherianRing_tfae`,
   `GradedRing.isArtinianRing_tfae`, `GradedAlgebra.isNoetherianRing_tfae`,
   `GradedAlgebra.isArtinianRing_tfae`), and finite `𝒜 0`-module generation of each `𝒜 n`.

## Main declarations

- `SetLike.GradeZero.instModule`, `DirectSum.Decomposition.neg_mem_grade`,
  `SetLike.GradeZero.instRingOfGradedRing`, `SetLike.GradeZero.instCommRingOfGradedRing`.
- `HomogeneousIdeal.liftGradeZero`, `HomogeneousIdeal.contractGradeZero`,
  `HomogeneousIdeal.gradeZeroOrderIsoIciIrrelevant`.
- `GradedRing.IsGradedNoetherian`, `GradedRing.IsGradedArtinian`,
  `GradedRing.isGradedNoetherian_iff_forall_fg`.
- `GradedRing.isNoetherianRing_tfae`, `GradedAlgebra.isNoetherianRing_tfae`,
  `GradedRing.isNoetherianRing_iff_isGradedNoetherian`,
  `GradedRing.isNoetherianRing_iff_gradeZero_and_irrelevant_fg`,
  `GradedRing.isNoetherianRing_iff_gradeZero_and_finiteType`,
  `GradedRing.moduleFinite_grade_of_isNoetherianRing`.
- `GradedRing.isNilpotent_of_mem_of_pos_of_isGradedArtinian`,
  `GradedRing.isArtinianRing_tfae`, `GradedAlgebra.isArtinianRing_tfae`,
  `GradedRing.isArtinianRing_iff`, `GradedRing.isArtinianRing_iff_isNilpotent_irrelevant`.
-/

@[expose] public section

/-! ### Canonical `𝒜 0`-module and ring structures on homogeneous components -/

/-- In an additive group `A` equipped with an internal direct-sum decomposition `𝒜` by additive
submonoids, every homogeneous component `𝒜 i` is closed under negation. -/
theorem DirectSum.Decomposition.neg_mem_grade {ι σ A : Type*} [DecidableEq ι] [AddCommGroup A]
    [SetLike σ A] [AddSubmonoidClass σ A] (𝒜 : ι → σ) [DirectSum.Decomposition 𝒜]
    {i : ι} {x : A} (hx : x ∈ 𝒜 i) : -x ∈ 𝒜 i := by
  have hsum : DirectSum.decompose 𝒜 x + DirectSum.decompose 𝒜 (-x) = 0 := by
    rw [← DirectSum.decompose_add, add_neg_cancel, DirectSum.decompose_zero]
  have hj (j : ι) (hji : j ≠ i) : DirectSum.decompose 𝒜 (-x) j = 0 := by
    have h0 := congr_arg (fun d : DirectSum ι (fun k ↦ 𝒜 k) ↦ (d j : A)) hsum
    simp only [DirectSum.add_apply, AddMemClass.coe_add, DirectSum.zero_apply,
      ZeroMemClass.coe_zero, DirectSum.decompose_of_mem_ne 𝒜 hx (Ne.symm hji), zero_add] at h0
    exact Subtype.ext h0
  have hdec : DirectSum.decompose 𝒜 (-x) =
      DirectSum.of (fun k ↦ 𝒜 k) i (DirectSum.decompose 𝒜 (-x) i) := by
    ext j : 1
    by_cases hji : j = i
    · subst hji; rw [DirectSum.of_eq_same]
    · rw [hj j hji, DirectSum.of_eq_of_ne _ _ _ hji]
  rw [← (DirectSum.decompose 𝒜).symm_apply_apply (-x), hdec, DirectSum.decompose_symm_of]
  exact (DirectSum.decompose 𝒜 (-x) i).property

namespace SetLike.GradeZero

section Semiring
variable {ι σ A : Type*} [AddMonoid ι] [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A]
  (𝒜 : ι → σ) [SetLike.GradedMonoid 𝒜]

/-- Left multiplication by elements of `𝒜 0` endows every homogeneous component `𝒜 i` with a
canonical left `𝒜 0`-module structure. -/
instance instModule (i : ι) : Module (𝒜 0) (𝒜 i) where
  smul r x := ⟨(r : A) * (x : A),
    by simpa only [zero_add] using SetLike.mul_mem_graded r.property x.property⟩
  one_smul x := Subtype.ext (one_mul (x : A))
  mul_smul r s x := Subtype.ext (mul_assoc (r : A) (s : A) (x : A))
  smul_zero r := Subtype.ext (mul_zero (r : A))
  smul_add r x y := Subtype.ext (mul_add (r : A) (x : A) (y : A))
  add_smul r s x := Subtype.ext (add_mul (r : A) (s : A) (x : A))
  zero_smul x := Subtype.ext (zero_mul (x : A))

/-- Coercing the `𝒜 0`-scalar action on `𝒜 i` to `A` is multiplication in `A`. -/
@[simp, grind =]
theorem coe_smul {i : ι} (r : 𝒜 0) (x : 𝒜 i) :
    ((r • x : 𝒜 i) : A) = (r : A) * (x : A) := rfl

end Semiring

section GradedRingInstances
variable {ι σ : Type*} [DecidableEq ι] [AddMonoid ι]

/-- The degree-zero subring `𝒜 0` of an internally graded ring `(A, 𝒜)`. -/
def subringOfGradedRing {A : Type*} [Ring A] [SetLike σ A] [AddSubmonoidClass σ A]
    (𝒜 : ι → σ) [GradedRing 𝒜] : Subring A where
  __ := subsemiring 𝒜
  neg_mem' hx := DirectSum.Decomposition.neg_mem_grade 𝒜 hx

/-- Unfolding lemma for `SetLike.GradeZero.subringOfGradedRing`. -/
theorem subringOfGradedRing_def {A : Type*} [Ring A] [SetLike σ A] [AddSubmonoidClass σ A]
    (𝒜 : ι → σ) [GradedRing 𝒜] :
    subringOfGradedRing 𝒜 =
      { subsemiring 𝒜 with neg_mem' := fun hx ↦ DirectSum.Decomposition.neg_mem_grade 𝒜 hx } := rfl

/-- Membership in `SetLike.GradeZero.subringOfGradedRing 𝒜` coincides with membership in `𝒜 0`. -/
@[simp, grind =]
theorem mem_subringOfGradedRing_iff {A : Type*} [Ring A] [SetLike σ A] [AddSubmonoidClass σ A]
    {𝒜 : ι → σ} [GradedRing 𝒜] {x : A} :
    x ∈ subringOfGradedRing 𝒜 ↔ x ∈ 𝒜 0 := Iff.rfl

/-- Canonical `Ring` structure on `𝒜 0` for any internally graded ring `(A, 𝒜)`. -/
instance instRingOfGradedRing {A : Type*} [Ring A] [SetLike σ A] [AddSubmonoidClass σ A]
    (𝒜 : ι → σ) [GradedRing 𝒜] : Ring (𝒜 0) :=
  inferInstanceAs <| Ring (subringOfGradedRing 𝒜)

/-- Canonical `CommRing` structure on `𝒜 0` for any internally graded commutative ring `(A, 𝒜)`. -/
instance instCommRingOfGradedRing {A : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]
    (𝒜 : ι → σ) [GradedRing 𝒜] : CommRing (𝒜 0) :=
  inferInstanceAs <| CommRing (subringOfGradedRing 𝒜)

end GradedRingInstances

end SetLike.GradeZero

/-! ### Degree-zero ideal lifting, contraction, and lattice correspondence -/

namespace HomogeneousIdeal

section Contraction
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- Degree-zero contraction `ι₀⁻¹(J)` of a homogeneous left ideal `J : HomogeneousIdeal 𝒜` to a
left ideal of `𝒜 0`. -/
def contractGradeZero (𝒜 : ι → σ) [GradedRing 𝒜] (J : HomogeneousIdeal 𝒜) : Ideal (𝒜 0) :=
  J.toIdeal.comap (SetLike.GradeZero.subsemiring 𝒜).subtype

/-- Unfolding lemma for `HomogeneousIdeal.contractGradeZero`. -/
theorem contractGradeZero_def (𝒜 : ι → σ) [GradedRing 𝒜] (J : HomogeneousIdeal 𝒜) :
    contractGradeZero 𝒜 J = J.toIdeal.comap (SetLike.GradeZero.subsemiring 𝒜).subtype := rfl

section ImplicitGrading
variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- An element `a : 𝒜 0` belongs to `contractGradeZero 𝒜 J` if and only if `(a : A) ∈ J`. -/
@[simp, grind =]
theorem mem_contractGradeZero_iff {J : HomogeneousIdeal 𝒜} {a : 𝒜 0} :
    a ∈ contractGradeZero 𝒜 J ↔ (a : A) ∈ J := Iff.rfl

/-- Degree-zero contraction sends `⊥` to `⊥`. -/
@[simp, grind =]
theorem contractGradeZero_bot : contractGradeZero 𝒜 ⊥ = ⊥ :=
  Ideal.comap_bot_of_injective (SetLike.GradeZero.subsemiring 𝒜).subtype Subtype.val_injective

/-- Degree-zero contraction sends `⊤` to `⊤`. -/
@[simp, grind =]
theorem contractGradeZero_top : contractGradeZero 𝒜 ⊤ = ⊤ := Ideal.comap_top

/-- Degree-zero contraction is monotone. -/
theorem contractGradeZero_mono : Monotone (contractGradeZero 𝒜) := fun _ _ h ↦ Ideal.comap_mono h

end ImplicitGrading

end Contraction

section LiftingSemiring
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι]
  [AddCommMonoid ι] [PartialOrder ι] [CanonicallyOrderedAdd ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- Pulling any left ideal `J₀ : Ideal (𝒜 0)` back along `GradedRing.projZeroRingHom' 𝒜` yields an
`𝒜`-homogeneous left ideal of `A`. -/
theorem isHomogeneous_comap_projZeroRingHom' (𝒜 : ι → σ) [GradedRing 𝒜] (J₀ : Ideal (𝒜 0)) :
    (J₀.comap (GradedRing.projZeroRingHom' 𝒜)).IsHomogeneous 𝒜 := by
  intro i x hx
  rw [Ideal.mem_comap] at hx ⊢
  by_cases hi : i = 0
  · subst hi
    have h0 : GradedRing.projZeroRingHom' 𝒜 (DirectSum.decompose 𝒜 x 0 : A) =
        GradedRing.projZeroRingHom' 𝒜 x := by
      ext
      simp only [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply,
        DirectSum.decompose_coe, DirectSum.of_eq_same]
    rwa [h0]
  · have h0 : GradedRing.projZeroRingHom' 𝒜 (DirectSum.decompose 𝒜 x i : A) = 0 := by
      ext
      simp only [GradedRing.coe_projZeroRingHom'_apply, GradedRing.projZeroRingHom_apply,
        ZeroMemClass.coe_zero, DirectSum.decompose_of_mem_ne 𝒜 (SetLike.coe_mem _) hi]
    rw [h0]
    exact J₀.zero_mem

/-- Augmented homogeneous lift `π₀⁻¹(J₀)` of a left ideal `J₀ : Ideal (𝒜 0)` along the degree-zero
projection `GradedRing.projZeroRingHom' 𝒜 : A →+* 𝒜 0`. -/
def liftGradeZero (𝒜 : ι → σ) [GradedRing 𝒜] (J₀ : Ideal (𝒜 0)) : HomogeneousIdeal 𝒜 :=
  ⟨J₀.comap (GradedRing.projZeroRingHom' 𝒜), isHomogeneous_comap_projZeroRingHom' 𝒜 J₀⟩

/-- Unfolding lemma for `HomogeneousIdeal.liftGradeZero`. -/
theorem liftGradeZero_def (𝒜 : ι → σ) [GradedRing 𝒜] (J₀ : Ideal (𝒜 0)) :
    liftGradeZero 𝒜 J₀ =
      ⟨J₀.comap (GradedRing.projZeroRingHom' 𝒜), isHomogeneous_comap_projZeroRingHom' 𝒜 J₀⟩ := rfl

section ImplicitGrading
variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Underlying ideal of `HomogeneousIdeal.liftGradeZero 𝒜 J₀`. -/
@[simp, grind =]
theorem toIdeal_liftGradeZero (J₀ : Ideal (𝒜 0)) :
    (liftGradeZero 𝒜 J₀).toIdeal = J₀.comap (GradedRing.projZeroRingHom' 𝒜) := rfl

/-- An element `x : A` lies in `liftGradeZero 𝒜 J₀` if and only if its degree-zero projection lies
in `J₀`. -/
@[simp, grind =]
theorem mem_liftGradeZero_iff {J₀ : Ideal (𝒜 0)} {x : A} :
    x ∈ liftGradeZero 𝒜 J₀ ↔ GradedRing.projZeroRingHom' 𝒜 x ∈ J₀ := Iff.rfl

/-- Every augmented homogeneous lift `liftGradeZero 𝒜 J₀` contains `HomogeneousIdeal.irrelevant 𝒜`.
-/
theorem irrelevant_le_liftGradeZero (J₀ : Ideal (𝒜 0)) :
    irrelevant 𝒜 ≤ liftGradeZero 𝒜 J₀ := by
  intro x hx
  change GradedRing.projZeroRingHom' 𝒜 x ∈ J₀
  have hx0 : GradedRing.projZeroRingHom' 𝒜 x = 0 := Subtype.ext hx
  rw [hx0]
  exact J₀.zero_mem

/-- Lifting the zero ideal of `𝒜 0` recovers `HomogeneousIdeal.irrelevant 𝒜`. -/
@[simp, grind =]
theorem liftGradeZero_bot : liftGradeZero 𝒜 ⊥ = irrelevant 𝒜 := by ext x; exact Subtype.ext_iff

/-- Lifting `⊤` yields `⊤`. -/
@[simp, grind =]
theorem liftGradeZero_top : liftGradeZero 𝒜 ⊤ = ⊤ := by ext x; simp

/-- Augmented homogeneous lifting is monotone. -/
theorem liftGradeZero_mono : Monotone (liftGradeZero 𝒜) := fun _ _ h ↦ Ideal.comap_mono h

/-- Contracting the augmented lift of `J₀ : Ideal (𝒜 0)` recovers `J₀`. -/
@[simp, grind =]
theorem contractGradeZero_liftGradeZero (J₀ : Ideal (𝒜 0)) :
    contractGradeZero 𝒜 (liftGradeZero 𝒜 J₀) = J₀ := by
  ext a
  rw [mem_contractGradeZero_iff, mem_liftGradeZero_iff, GradedRing.projZeroRingHom'_apply_coe]

/-- Contracting `HomogeneousIdeal.irrelevant 𝒜` to `𝒜 0` yields `⊥`. -/
@[simp, grind =]
theorem contractGradeZero_irrelevant :
    contractGradeZero 𝒜 (irrelevant 𝒜) = ⊥ := by
  rw [← liftGradeZero_bot, contractGradeZero_liftGradeZero]

/-- Augmented homogeneous lifting is order-reflecting. -/
theorem liftGradeZero_le_liftGradeZero_iff {J₀ K₀ : Ideal (𝒜 0)} :
    liftGradeZero 𝒜 J₀ ≤ liftGradeZero 𝒜 K₀ ↔ J₀ ≤ K₀ :=
  ⟨fun h ↦ by
    rw [← contractGradeZero_liftGradeZero (𝒜 := 𝒜) J₀,
      ← contractGradeZero_liftGradeZero (𝒜 := 𝒜) K₀]
    exact contractGradeZero_mono h,
   fun h ↦ liftGradeZero_mono h⟩

/-- Augmented homogeneous lifting is injective. -/
theorem liftGradeZero_injective : Function.Injective (liftGradeZero 𝒜) :=
  fun _ _ h ↦ le_antisymm
    (liftGradeZero_le_liftGradeZero_iff.mp h.le)
    (liftGradeZero_le_liftGradeZero_iff.mp h.ge)

end ImplicitGrading

end LiftingSemiring

section LiftingRing
variable {ι σ A : Type*} [Ring A] [DecidableEq ι]
  [AddCommMonoid ι] [PartialOrder ι] [CanonicallyOrderedAdd ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- Subtracting the degree-zero projection of any element `x : A` lands in the irrelevant ideal. -/
theorem sub_projZeroRingHom_mem_irrelevant (𝒜 : ι → σ) [GradedRing 𝒜] (x : A) :
    x - GradedRing.projZeroRingHom 𝒜 x ∈ irrelevant 𝒜 := by
  change GradedRing.projZeroRingHom 𝒜 (x - GradedRing.projZeroRingHom 𝒜 x) = 0
  rw [map_sub]
  have hidem : GradedRing.projZeroRingHom 𝒜 (GradedRing.projZeroRingHom 𝒜 x) =
      GradedRing.projZeroRingHom 𝒜 x :=
    DirectSum.decompose_of_mem_same 𝒜 (SetLike.coe_mem (DirectSum.decompose 𝒜 x 0))
  rw [hidem, sub_self]

/-- Over a ring `A`, every homogeneous left ideal containing `HomogeneousIdeal.irrelevant 𝒜` is
recovered as the augmented homogeneous lift of its degree-zero contraction. -/
theorem liftGradeZero_contractGradeZero_of_irrelevant_le {𝒜 : ι → σ} [GradedRing 𝒜]
    {J : HomogeneousIdeal 𝒜} (hJ : irrelevant 𝒜 ≤ J) :
    liftGradeZero 𝒜 (contractGradeZero 𝒜 J) = J := by
  ext x
  rw [mem_iff, mem_liftGradeZero_iff, mem_contractGradeZero_iff,
    GradedRing.coe_projZeroRingHom'_apply, ← mem_iff]
  have hsub : x - GradedRing.projZeroRingHom 𝒜 x ∈ J.toIdeal :=
    hJ (sub_projZeroRingHom_mem_irrelevant 𝒜 x)
  exact ⟨fun h0 ↦ by simpa only [sub_add_cancel] using J.toIdeal.add_mem hsub h0,
    fun hx ↦ by simpa only [sub_sub_cancel] using J.toIdeal.sub_mem hx hsub⟩

/-- Canonical order isomorphism between left ideals of `𝒜 0` and homogeneous left ideals of `A`
containing `HomogeneousIdeal.irrelevant 𝒜`. -/
def gradeZeroOrderIsoIciIrrelevant (𝒜 : ι → σ) [GradedRing 𝒜] :
    Ideal (𝒜 0) ≃o Set.Ici (irrelevant 𝒜) where
  toFun J₀ := ⟨liftGradeZero 𝒜 J₀, irrelevant_le_liftGradeZero J₀⟩
  invFun J := contractGradeZero 𝒜 J.val
  left_inv J₀ := contractGradeZero_liftGradeZero J₀
  right_inv J := Subtype.ext (liftGradeZero_contractGradeZero_of_irrelevant_le J.property)
  map_rel_iff' := liftGradeZero_le_liftGradeZero_iff

/-- Unfolding lemma for `HomogeneousIdeal.gradeZeroOrderIsoIciIrrelevant`. -/
theorem gradeZeroOrderIsoIciIrrelevant_def (𝒜 : ι → σ) [GradedRing 𝒜] :
    gradeZeroOrderIsoIciIrrelevant 𝒜 =
      { toFun := fun J₀ ↦ ⟨liftGradeZero 𝒜 J₀, irrelevant_le_liftGradeZero J₀⟩
        invFun := fun J ↦ contractGradeZero 𝒜 J.val
        left_inv := fun J₀ ↦ contractGradeZero_liftGradeZero J₀
        right_inv :=
          fun J ↦ Subtype.ext (liftGradeZero_contractGradeZero_of_irrelevant_le J.property)
        map_rel_iff' := liftGradeZero_le_liftGradeZero_iff } := rfl

section OrderIsoSimp
variable {𝒜 : ι → σ} [GradedRing 𝒜]

/-- Coercing `gradeZeroOrderIsoIciIrrelevant 𝒜 J₀` to `HomogeneousIdeal 𝒜` gives
`liftGradeZero 𝒜 J₀`. -/
@[simp, grind =]
theorem coe_gradeZeroOrderIsoIciIrrelevant_apply (J₀ : Ideal (𝒜 0)) :
    (gradeZeroOrderIsoIciIrrelevant 𝒜 J₀ : HomogeneousIdeal 𝒜) = liftGradeZero 𝒜 J₀ := rfl

/-- Applying `(gradeZeroOrderIsoIciIrrelevant 𝒜).symm` computes `contractGradeZero 𝒜 J.1`. -/
@[simp, grind =]
theorem gradeZeroOrderIsoIciIrrelevant_symm_apply (J : Set.Ici (irrelevant 𝒜)) :
    (gradeZeroOrderIsoIciIrrelevant 𝒜).symm J = contractGradeZero 𝒜 J.val := rfl

end OrderIsoSimp

end LiftingRing

end HomogeneousIdeal

/-! ### Graded Noetherian and graded Artinian chain conditions -/

namespace GradedRing

section GeneralChainConditions
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι] [AddMonoid ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- An internally `ι`-graded semiring `(A, 𝒜)` is graded-Noetherian if `HomogeneousIdeal 𝒜`
satisfies the ascending chain condition. -/
class IsGradedNoetherian (𝒜 : ι → σ) [GradedRing 𝒜] : Prop where
  /-- Well-foundedness of `>` on `HomogeneousIdeal 𝒜`. -/
  out : WellFoundedGT (HomogeneousIdeal 𝒜)

/-- Definitional characterization of `GradedRing.IsGradedNoetherian`. -/
theorem isGradedNoetherian_def (𝒜 : ι → σ) [GradedRing 𝒜] :
    IsGradedNoetherian 𝒜 ↔ WellFoundedGT (HomogeneousIdeal 𝒜) :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- `(A, 𝒜)` is graded-Noetherian if and only if `HomogeneousIdeal 𝒜` satisfies `WellFoundedGT`. -/
@[simp, grind =]
theorem isGradedNoetherian_iff {𝒜 : ι → σ} [GradedRing 𝒜] :
    IsGradedNoetherian 𝒜 ↔ WellFoundedGT (HomogeneousIdeal 𝒜) :=
  isGradedNoetherian_def 𝒜

/-- An internally `ι`-graded semiring `(A, 𝒜)` is graded-Artinian if `HomogeneousIdeal 𝒜`
satisfies the descending chain condition. -/
class IsGradedArtinian (𝒜 : ι → σ) [GradedRing 𝒜] : Prop where
  /-- Well-foundedness of `<` on `HomogeneousIdeal 𝒜`. -/
  out : WellFoundedLT (HomogeneousIdeal 𝒜)

/-- Definitional characterization of `GradedRing.IsGradedArtinian`. -/
theorem isGradedArtinian_def (𝒜 : ι → σ) [GradedRing 𝒜] :
    IsGradedArtinian 𝒜 ↔ WellFoundedLT (HomogeneousIdeal 𝒜) :=
  ⟨fun h ↦ h.out, fun h ↦ ⟨h⟩⟩

/-- `(A, 𝒜)` is graded-Artinian if and only if `HomogeneousIdeal 𝒜` satisfies `WellFoundedLT`. -/
@[simp, grind =]
theorem isGradedArtinian_iff {𝒜 : ι → σ} [GradedRing 𝒜] :
    IsGradedArtinian 𝒜 ↔ WellFoundedLT (HomogeneousIdeal 𝒜) :=
  isGradedArtinian_def 𝒜

/-- A homogeneous left ideal `J : HomogeneousIdeal 𝒜` is a compact element of `HomogeneousIdeal 𝒜`
if and only if its underlying left ideal `J.toIdeal` is finitely generated in `A`. -/
theorem isCompactElement_homogeneousIdeal_iff_fg {𝒜 : ι → σ} [GradedRing 𝒜]
    (J : HomogeneousIdeal 𝒜) :
    IsCompactElement J ↔ J.toIdeal.FG := by
  refine ⟨fun hcomp ↦ ?_, fun hfg ↦ ?_⟩
  · have hsup : IsLUB {K : HomogeneousIdeal 𝒜 | K ≤ J ∧ K.toIdeal.FG} J := by
      refine ⟨fun K hK ↦ hK.1, fun U hU x hx ↦ ?_⟩
      classical
      rw [← DirectSum.sum_support_decompose 𝒜 x]
      refine U.toIdeal.sum_mem fun i _ ↦ ?_
      have hxi : (DirectSum.decompose 𝒜 x i : A) ∈ J.toIdeal := J.isHomogeneous i hx
      let Ki : HomogeneousIdeal 𝒜 :=
        ⟨Ideal.span {(DirectSum.decompose 𝒜 x i : A)},
          Ideal.isHomogeneous_span_singleton 𝒜 ⟨i, SetLike.coe_mem _⟩⟩
      have hKi_le : Ki ≤ J := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxi)
      have hKi_fg : Ki.toIdeal.FG := Submodule.fg_span_singleton _
      exact hU ⟨hKi_le, hKi_fg⟩ (Ideal.subset_span (Set.mem_singleton _))
    have hne : {K : HomogeneousIdeal 𝒜 | K ≤ J ∧ K.toIdeal.FG}.Nonempty :=
      ⟨⊥, bot_le, Submodule.fg_bot⟩
    have hdir : DirectedOn (· ≤ ·) {K : HomogeneousIdeal 𝒜 | K ≤ J ∧ K.toIdeal.FG} := by
      rintro K₁ ⟨h₁, hfg₁⟩ K₂ ⟨h₂, hfg₂⟩
      exact ⟨K₁ ⊔ K₂, ⟨sup_le h₁ h₂, Submodule.FG.sup hfg₁ hfg₂⟩, le_sup_left, le_sup_right⟩
    obtain ⟨K, ⟨hKJ, hKfg⟩, hJK⟩ := hcomp _ J hne hdir hsup le_rfl
    exact le_antisymm hKJ hJK ▸ hKfg
  · rw [isCompactElement_iff_le_of_directed_sSup_le]
    intro s hs hdir hJle
    have : Nonempty s := hs.to_subtype
    have hdir' : Directed (· ≤ ·) (fun K : s ↦ (K : HomogeneousIdeal 𝒜).toIdeal) :=
      fun ⟨K₁, h₁⟩ ⟨K₂, h₂⟩ ↦
        let ⟨K₃, h₃, hle₁, hle₂⟩ := hdir K₁ h₁ K₂ h₂
        ⟨⟨K₃, h₃⟩, hle₁, hle₂⟩
    have hfg_comp : IsCompactElement J.toIdeal := (Submodule.fg_iff_compact J.toIdeal).mp hfg
    rw [isCompactElement_iff_le_of_directed_sSup_le] at hfg_comp
    have hs'_le : J.toIdeal ≤ sSup (Set.range (fun K : s ↦ (K : HomogeneousIdeal 𝒜).toIdeal)) := by
      have h1 : J.toIdeal ≤ (sSup s).toIdeal := hJle
      rwa [HomogeneousIdeal.toIdeal_sSup, ← iSup_subtype'', ← sSup_range] at h1
    obtain ⟨_, ⟨⟨K, hKs⟩, rfl⟩, hJK⟩ :=
      hfg_comp _ (Set.range_nonempty _) (directedOn_range.mpr hdir') hs'_le
    exact ⟨K, hKs, hJK⟩

/-- An internally graded semiring is graded-Noetherian if and only if every homogeneous left ideal
is finitely generated as a left ideal of `A`. -/
theorem isGradedNoetherian_iff_forall_fg (𝒜 : ι → σ) [GradedRing 𝒜] :
    IsGradedNoetherian 𝒜 ↔ ∀ J : HomogeneousIdeal 𝒜, J.toIdeal.FG := by
  have hwf : WellFoundedGT (HomogeneousIdeal 𝒜) ↔
      ∀ J : HomogeneousIdeal 𝒜, IsCompactElement J :=
    (wellFoundedGT_characterisations (α := HomogeneousIdeal 𝒜)).out 1 4
  exact (isGradedNoetherian_def 𝒜).trans <|
    hwf.trans (forall_congr' (isCompactElement_homogeneousIdeal_iff_fg (𝒜 := 𝒜)))

/-- Every Noetherian graded semiring is graded-Noetherian. -/
theorem isGradedNoetherian_of_isNoetherianRing (𝒜 : ι → σ) [GradedRing 𝒜] [IsNoetherianRing A] :
    IsGradedNoetherian 𝒜 :=
  (isGradedNoetherian_iff_forall_fg 𝒜).mpr fun J ↦ IsNoetherian.noetherian J.toIdeal

/-- Instance upgrading `IsNoetherianRing A` to `IsGradedNoetherian 𝒜`. -/
instance instIsGradedNoetherianOfIsNoetherianRing (𝒜 : ι → σ) [GradedRing 𝒜] [IsNoetherianRing A] :
    IsGradedNoetherian 𝒜 :=
  isGradedNoetherian_of_isNoetherianRing 𝒜

/-- Every Artinian graded semiring is graded-Artinian. -/
theorem isGradedArtinian_of_isArtinianRing (𝒜 : ι → σ) [GradedRing 𝒜] [IsArtinianRing A] :
    IsGradedArtinian 𝒜 :=
  ⟨(OrderEmbedding.ofMapLEIff (α := HomogeneousIdeal 𝒜) HomogeneousIdeal.toIdeal
    fun _ _ ↦ Iff.rfl).wellFoundedLT⟩

/-- Instance upgrading `IsArtinianRing A` to `IsGradedArtinian 𝒜`. -/
instance instIsGradedArtinianOfIsArtinianRing (𝒜 : ι → σ) [GradedRing 𝒜] [IsArtinianRing A] :
    IsGradedArtinian 𝒜 :=
  isGradedArtinian_of_isArtinianRing 𝒜

end GeneralChainConditions

section CanonicallyOrderedDescent
variable {ι σ A : Type*} [Semiring A] [DecidableEq ι]
  [AddCommMonoid ι] [PartialOrder ι] [CanonicallyOrderedAdd ι]
  [SetLike σ A] [AddSubmonoidClass σ A]

/-- Over a canonically ordered grading monoid, if `𝒜` is graded-Noetherian then `𝒜 0` is a
Noetherian semiring. -/
theorem isNoetherianRing_gradeZero_of_isGradedNoetherian (𝒜 : ι → σ) [GradedRing 𝒜]
    [hNoeth : IsGradedNoetherian 𝒜] : IsNoetherianRing (𝒜 0) := by
  rw [isNoetherianRing_iff, isNoetherian_iff]
  have : WellFoundedGT (HomogeneousIdeal 𝒜) := hNoeth.out
  exact (OrderEmbedding.ofMapLEIff (HomogeneousIdeal.liftGradeZero 𝒜) fun _ _ ↦
    HomogeneousIdeal.liftGradeZero_le_liftGradeZero_iff).dual.wellFoundedLT

/-- Over a canonically ordered grading monoid, if `𝒜` is graded-Artinian then `𝒜 0` is an
Artinian semiring. -/
theorem isArtinianRing_gradeZero_of_isGradedArtinian (𝒜 : ι → σ) [GradedRing 𝒜]
    [hArt : IsGradedArtinian 𝒜] : IsArtinianRing (𝒜 0) := by
  have : WellFoundedLT (HomogeneousIdeal 𝒜) := hArt.out
  exact (OrderEmbedding.ofMapLEIff (HomogeneousIdeal.liftGradeZero 𝒜) fun _ _ ↦
    HomogeneousIdeal.liftGradeZero_le_liftGradeZero_iff).wellFoundedLT

end CanonicallyOrderedDescent

/-! ### Characterization of Noetherian `ℕ`-graded commutative rings -/

section NatCommSemiring
variable {σ A : Type*} [CommSemiring A] [SetLike σ A] [AddSubmonoidClass σ A]

private def projGradeLinearMap (𝒜 : ℕ → σ) [GradedRing 𝒜] (n : ℕ) : A →ₗ[𝒜 0] 𝒜 n where
  toFun x := DirectSum.decompose 𝒜 x n
  map_add' x y := by rw [DirectSum.decompose_add, DirectSum.add_apply]
  map_smul' r x := Subtype.ext <| by
    rw [Algebra.smul_def, SetLike.GradeZero.algebraMap_apply, RingHom.id_apply,
      SetLike.GradeZero.coe_smul, DirectSum.coe_decompose_mul_of_left_mem_zero 𝒜 r.property]

private lemma aeval_mem_grade_of_isWeightedHomogeneous (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {κ : Type*} {w : κ → ℕ} {g : κ → A} (hg : ∀ i, g i ∈ 𝒜 (w i)) {n : ℕ}
    {φ : MvPolynomial κ (𝒜 0)} (hφ : φ.IsWeightedHomogeneous w n) :
    MvPolynomial.aeval g φ ∈ 𝒜 n :=
  MvPolynomial.aeval_def g φ ▸ MvPolynomial.IsWeightedHomogeneous.eval₂_mem hφ (fun r ↦
    r.property) hg

private lemma aeval_weightedHomogeneousComponent_eq_decompose (𝒜 : ℕ → σ) [GradedRing 𝒜]
    {κ : Type*} {w : κ → ℕ} {g : κ → A} (hg : ∀ i, g i ∈ 𝒜 (w i))
    (φ : MvPolynomial κ (𝒜 0)) (n : ℕ) :
    MvPolynomial.aeval g (MvPolynomial.weightedHomogeneousComponent w n φ) =
      (DirectSum.decompose 𝒜 (MvPolynomial.aeval g φ) n : A) := by
  classical
  induction φ using MvPolynomial.induction_on' with
  | monomial d r =>
    have hd := MvPolynomial.isWeightedHomogeneous_monomial w d r rfl
    rw [MvPolynomial.weightedHomogeneousComponent_of_mem hd]
    have hmem := aeval_mem_grade_of_isWeightedHomogeneous 𝒜 hg hd
    split_ifs with hwn
    · subst hwn; exact (DirectSum.decompose_of_mem_same 𝒜 hmem).symm
    · rw [map_zero, DirectSum.decompose_of_mem_ne 𝒜 hmem (Ne.symm hwn)]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, DirectSum.decompose_add, DirectSum.add_apply,
      AddMemClass.coe_add]

private lemma exists_finset_adjoin_eq_top_and_mem_grade_ne_zero (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [Algebra.FiniteType (𝒜 0) A] :
    ∃ s : Finset A, Algebra.adjoin (𝒜 0) (s : Set A) = ⊤ ∧ ∀ x ∈ s, ∃ n ≠ 0, x ∈ 𝒜 n := by
  classical
  obtain ⟨F, hF⟩ := Algebra.FiniteType.out (R := 𝒜 0) (A := A)
  refine ⟨F.biUnion fun f ↦ ((DirectSum.decompose 𝒜 f).support.filter (· ≠ 0)).image
    fun n ↦ (DirectSum.decompose 𝒜 f n : A), ?_, ?_⟩
  · rw [← top_le_iff, ← hF, Algebra.adjoin_le_iff]
    intro f hf
    rw [← DirectSum.sum_support_decompose 𝒜 f]
    refine sum_mem fun n hn ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0; exact Subalgebra.algebraMap_mem _ (DirectSum.decompose 𝒜 f 0)
    · exact Algebra.subset_adjoin
        (by simpa using ⟨f, hf, n, ⟨DFinsupp.mem_support_iff.mp hn, hn0⟩, rfl⟩)
  · simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    rintro _ ⟨f, -, n, ⟨-, hn0⟩, rfl⟩
    exact ⟨n, hn0, (DirectSum.decompose 𝒜 f n).property⟩

/-- In an `ℕ`-graded commutative semiring whose irrelevant ideal is finitely generated, `A` is a
finitely generated algebra over its degree-zero subsemiring `𝒜 0`. -/
theorem finiteType_of_irrelevant_fg (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (hirr : (HomogeneousIdeal.irrelevant 𝒜).toIdeal.FG) :
    Algebra.FiniteType (𝒜 0) A := by
  classical
  obtain ⟨F, hF⟩ := hirr
  let S : Finset A :=
    F.biUnion fun f ↦ ((DirectSum.decompose 𝒜 f).support.filter (· ≠ 0)).image
      fun n ↦ (DirectSum.decompose 𝒜 f n : A)
  have hS_pos : ∀ x ∈ (S : Set A), ∃ i, 0 < i ∧ x ∈ 𝒜 i := by
    simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
    rintro _ ⟨f, -, n, ⟨-, hn0⟩, rfl⟩
    exact ⟨n, Nat.pos_of_ne_zero hn0, (DirectSum.decompose 𝒜 f n).property⟩
  have hle_span : (HomogeneousIdeal.irrelevant 𝒜).toIdeal ≤ Ideal.span (S : Set A) := by
    rw [← hF, Ideal.span_le]
    intro f hf
    have hf_irr : f ∈ HomogeneousIdeal.irrelevant 𝒜 := by
      change f ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal
      rw [← hF]; exact Ideal.subset_span hf
    rw [← DirectSum.sum_support_decompose 𝒜 f]
    refine Ideal.sum_mem _ fun n hn ↦ ?_
    by_cases hn0 : n = 0
    · subst hn0
      have h0 : (DirectSum.decompose 𝒜 f 0 : A) = 0 :=
        (HomogeneousIdeal.mem_irrelevant_iff 𝒜 f).mp hf_irr
      rw [h0]; exact Ideal.zero_mem _
    · refine Ideal.subset_span ?_
      simp only [Finset.mem_coe, S, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter]
      exact ⟨f, hf, n, ⟨hn, hn0⟩, rfl⟩
  exact ⟨⟨S, TauCeti.GradedAlgebra.adjoin_eq_top_of_irrelevant_le 𝒜 hS_pos
    (hle_span.trans le_sup_left)⟩⟩

/-- In an `ℕ`-graded commutative semiring of finite type over `𝒜 0`, every homogeneous component
`𝒜 n` is a finitely generated `𝒜 0`-module. -/
theorem moduleFinite_grade_of_finiteType (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [Algebra.FiniteType (𝒜 0) A] (n : ℕ) :
    Module.Finite (𝒜 0) (𝒜 n) := by
  classical
  obtain ⟨s, hadj, hs⟩ := exists_finset_adjoin_eq_top_and_mem_grade_ne_zero 𝒜
  choose deg hdeg_ne hdeg_mem using fun x : s ↦ hs x.val x.property
  have hev_surj : Function.Surjective (MvPolynomial.aeval (R := 𝒜 0) (Subtype.val : s → A)) := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, Subtype.range_coe, hadj]
  let φ_map : MvPolynomial.weightedHomogeneousSubmodule (𝒜 0) deg n →ₗ[𝒜 0] 𝒜 n :=
    (projGradeLinearMap 𝒜 n).comp
      ((MvPolynomial.aeval (R := 𝒜 0) (Subtype.val : s → A)).toLinearMap.comp
        (MvPolynomial.weightedHomogeneousSubmodule (𝒜 0) deg n).subtype)
  have hsurj : Function.Surjective φ_map := by
    rintro ⟨x, hxn⟩
    obtain ⟨φ, rfl⟩ := hev_surj x
    refine ⟨⟨MvPolynomial.weightedHomogeneousComponent deg n φ,
      MvPolynomial.weightedHomogeneousComponent_mem deg φ n⟩, Subtype.ext ?_⟩
    change (DirectSum.decompose 𝒜 (MvPolynomial.aeval (Subtype.val : s → A)
      (MvPolynomial.weightedHomogeneousComponent deg n φ)) n : A) = _
    have hcomp_mem := aeval_mem_grade_of_isWeightedHomogeneous 𝒜 hdeg_mem
      (MvPolynomial.weightedHomogeneousComponent_mem deg φ n)
    rw [DirectSum.decompose_of_mem_same 𝒜 hcomp_mem,
      aeval_weightedHomogeneousComponent_eq_decompose 𝒜 hdeg_mem φ n,
      DirectSum.decompose_of_mem_same 𝒜 hxn]
  have : Module.Finite (𝒜 0) (MvPolynomial.weightedHomogeneousSubmodule (𝒜 0) deg n) :=
    Module.Finite.iff_fg.mpr (MvPolynomial.weightedHomogeneousSubmodule_fg (𝒜 0) deg hdeg_ne n)
  exact Module.Finite.of_surjective φ_map hsurj

end NatCommSemiring

section NatNoetherianCommRing
variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]

/-- **Four-way characterization of Noetherian `ℕ`-graded commutative rings**:
(1) `A` is Noetherian;
(2) `HomogeneousIdeal 𝒜` satisfies the ascending chain condition (`IsGradedNoetherian 𝒜`);
(3) `𝒜 0` is Noetherian and `HomogeneousIdeal.irrelevant 𝒜` is a finitely generated ideal of `A`;
(4) `𝒜 0` is Noetherian and `A` is of finite type as an `𝒜 0`-algebra. -/
theorem isNoetherianRing_tfae (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    List.TFAE
      [IsNoetherianRing A,
       IsGradedNoetherian 𝒜,
       IsNoetherianRing (𝒜 0) ∧ (HomogeneousIdeal.irrelevant 𝒜).toIdeal.FG,
       IsNoetherianRing (𝒜 0) ∧ Algebra.FiniteType (𝒜 0) A] := by
  tfae_have 1 → 2 := fun _ ↦ isGradedNoetherian_of_isNoetherianRing 𝒜
  tfae_have 2 → 3 := fun h ↦
    ⟨@isNoetherianRing_gradeZero_of_isGradedNoetherian _ _ _ _ _ _ _ _ _ _ 𝒜 _ h,
     (isGradedNoetherian_iff_forall_fg 𝒜).mp h (HomogeneousIdeal.irrelevant 𝒜)⟩
  tfae_have 3 → 4 := fun ⟨h0, hirr⟩ ↦ ⟨h0, finiteType_of_irrelevant_fg 𝒜 hirr⟩
  tfae_have 4 → 1 := fun ⟨_, _⟩ ↦ Algebra.FiniteType.isNoetherianRing (𝒜 0) A
  tfae_finish

/-- An `ℕ`-graded commutative ring is Noetherian if and only if it is graded-Noetherian. -/
theorem isNoetherianRing_iff_isGradedNoetherian (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    IsNoetherianRing A ↔ IsGradedNoetherian 𝒜 :=
  (isNoetherianRing_tfae 𝒜).out 1 2

/-- An `ℕ`-graded commutative ring is Noetherian if and only if every homogeneous ideal is finitely
generated as an ideal of `A`. -/
theorem isNoetherianRing_iff_forall_homogeneousIdeal_fg (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    IsNoetherianRing A ↔ ∀ J : HomogeneousIdeal 𝒜, J.toIdeal.FG :=
  (isNoetherianRing_iff_isGradedNoetherian 𝒜).trans (isGradedNoetherian_iff_forall_fg 𝒜)

/-- An `ℕ`-graded commutative ring is Noetherian if and only if `𝒜 0` is Noetherian and the
irrelevant ideal `HomogeneousIdeal.irrelevant 𝒜` is finitely generated. -/
theorem isNoetherianRing_iff_gradeZero_and_irrelevant_fg (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    IsNoetherianRing A ↔
      IsNoetherianRing (𝒜 0) ∧ (HomogeneousIdeal.irrelevant 𝒜).toIdeal.FG :=
  (isNoetherianRing_tfae 𝒜).out 1 3

/-- An `ℕ`-graded commutative ring is Noetherian if and only if `𝒜 0` is Noetherian and `A` is a
finitely generated `𝒜 0`-algebra. -/
theorem isNoetherianRing_iff_gradeZero_and_finiteType (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    IsNoetherianRing A ↔ IsNoetherianRing (𝒜 0) ∧ Algebra.FiniteType (𝒜 0) A :=
  (isNoetherianRing_tfae 𝒜).out 1 4

/-- In a Noetherian `ℕ`-graded commutative ring, every homogeneous component `𝒜 n` (`n : ℕ`) is a
finitely generated `𝒜 0`-module. -/
theorem moduleFinite_grade_of_isNoetherianRing (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [hNoeth : IsNoetherianRing A] (n : ℕ) :
    Module.Finite (𝒜 0) (𝒜 n) := by
  have : Algebra.FiniteType (𝒜 0) A :=
    ((isNoetherianRing_iff_gradeZero_and_finiteType 𝒜).mp hNoeth).2
  exact moduleFinite_grade_of_finiteType 𝒜 n

end NatNoetherianCommRing

/-! ### Characterization of Artinian `ℕ`-graded commutative rings -/

section NatArtinianSemiring
variable {σ A : Type*} [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A]

/-- In any graded-Artinian `ℕ`-graded semiring (not necessarily commutative), every homogeneous
element of strictly positive degree is nilpotent. -/
theorem isNilpotent_of_mem_of_pos_of_isGradedArtinian (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [hArt : IsGradedArtinian 𝒜] {n : ℕ} (hn : 0 < n) {x : A} (hx : x ∈ 𝒜 n) :
    IsNilpotent x := by
  have hwf : WellFoundedGT (HomogeneousIdeal 𝒜)ᵒᵈ := hArt.out
  let f : ℕ →o (HomogeneousIdeal 𝒜)ᵒᵈ :=
    { toFun := fun k ↦ OrderDual.toDual
        ⟨Ideal.span {x ^ k},
          Ideal.isHomogeneous_span_singleton 𝒜 ⟨k • n, SetLike.pow_mem_graded k hx⟩⟩
      monotone' := fun k m hkm ↦ by
        change Ideal.span {x ^ m} ≤ Ideal.span {x ^ k}
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkm
        rw [Ideal.span_le, Set.singleton_subset_iff, add_comm, pow_add]
        exact Ideal.mul_mem_left _ (x ^ d) (Ideal.subset_span (Set.mem_singleton _)) }
  obtain ⟨k, hk⟩ := wellFoundedGT_iff_monotone_chain_condition.mp hwf f
  have hmem : x ^ k ∈ Ideal.span ({x ^ (k + 1)} : Set A) := by
    have heq : Ideal.span ({x ^ k} : Set A) = Ideal.span ({x ^ (k + 1)} : Set A) :=
      congr_arg HomogeneousIdeal.toIdeal (hk (k + 1) (Nat.le_succ k) :
        (OrderDual.ofDual (f k) : HomogeneousIdeal 𝒜) = OrderDual.ofDual (f (k + 1)))
    rw [← heq]; exact Ideal.subset_span (Set.mem_singleton _)
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.mp hmem
  have hxk : x ^ k ∈ 𝒜 (k • n) := SetLike.pow_mem_graded k hx
  have hxk1 : x ^ (k + 1) ∈ 𝒜 ((k + 1) • n) := SetLike.pow_mem_graded (k + 1) hx
  refine ⟨k, ?_⟩
  calc x ^ k = (DirectSum.decompose 𝒜 (x ^ k) (k • n) : A) :=
        (DirectSum.decompose_of_mem_same 𝒜 hxk).symm
    _ = (DirectSum.decompose 𝒜 (a * x ^ (k + 1)) (k • n) : A) := by rw [ha]
    _ = 0 := DirectSum.coe_decompose_mul_of_right_mem_of_not_le 𝒜 hxk1 (by rw [succ_nsmul]; omega)

end NatArtinianSemiring

section NatArtinianCommRing
variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]

private lemma exists_forall_mem_eq_zero_of_finiteType_of_nilpotent (𝒜 : ℕ → σ) [GradedRing 𝒜]
    [Algebra.FiniteType (𝒜 0) A] (hnil : ∀ n > 0, ∀ x ∈ 𝒜 n, IsNilpotent x) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x = 0 := by
  classical
  obtain ⟨s, hadj, hs⟩ := exists_finset_adjoin_eq_top_and_mem_grade_ne_zero 𝒜
  choose deg hdeg_ne hdeg_mem using fun x : s ↦ hs x.val x.property
  choose exp hexp using fun x : s ↦
    hnil (deg x) (Nat.pos_of_ne_zero (hdeg_ne x)) x.val (hdeg_mem x)
  refine ⟨(∑ x : s, exp x * deg x) + 1, fun n hn x hxn ↦ ?_⟩
  have hev_surj : Function.Surjective (MvPolynomial.aeval (R := 𝒜 0) (Subtype.val : s → A)) := by
    rw [← AlgHom.range_eq_top, MvPolynomial.aeval_range, Subtype.range_coe, hadj]
  obtain ⟨φ, rfl⟩ := hev_surj x
  rw [← DirectSum.decompose_of_mem_same 𝒜 hxn,
    ← aeval_weightedHomogeneousComponent_eq_decompose 𝒜 hdeg_mem φ n]
  set ψ := MvPolynomial.weightedHomogeneousComponent deg n φ
  have hψ : ψ.IsWeightedHomogeneous deg n := MvPolynomial.weightedHomogeneousComponent_mem deg φ n
  rw [ψ.as_sum, map_sum]
  refine Finset.sum_eq_zero fun d hd ↦ ?_
  have hwt : Finsupp.weight deg d = n := hψ (MvPolynomial.mem_support_iff.mp hd)
  rw [MvPolynomial.aeval_monomial, Finsupp.prod]
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : s, exp x₀ ≤ d x₀ := by
    by_contra! hlt
    have hsum_le : Finsupp.weight deg d ≤ ∑ x₀ : s, exp x₀ * deg x₀ := by
      rw [Finsupp.weight_apply, Finsupp.sum]
      exact (Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _).trans
        (Finset.sum_le_sum fun x₀ _ ↦ Nat.mul_le_mul_right _ (Nat.le_of_lt (hlt x₀)))
    omega
  have hx₀_pow : x₀.val ^ d x₀ = 0 := pow_eq_zero_of_le hx₀ (hexp x₀)
  by_cases hx₀_supp : x₀ ∈ d.support
  · rw [Finset.prod_eq_zero hx₀_supp hx₀_pow, mul_zero]
  · rw [Finsupp.notMem_support_iff.mp hx₀_supp, pow_zero] at hx₀_pow
    have : Subsingleton A := subsingleton_of_zero_eq_one hx₀_pow.symm
    exact Subsingleton.elim _ _

private lemma decompose_eq_zero_of_mem_irrelevant_pow (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    ∀ (k : ℕ) {y : A}, y ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ k →
      ∀ m < k, (DirectSum.decompose 𝒜 y m : A) = 0
  | 0, _, _, m, hm => (Nat.not_lt_zero m hm).elim
  | k + 1, y, hy, m, hm => by
    rw [pow_succ'] at hy
    refine Submodule.mul_induction_on hy ?_ ?_
    · intro a ha b hb
      have ha0 (i : ℕ) (hi : i < 1) : DirectSum.decompose 𝒜 a i = 0 := by
        obtain rfl : i = 0 := by omega
        exact Subtype.ext ((HomogeneousIdeal.mem_irrelevant_iff 𝒜 a).mp ha)
      have hb0 (j : ℕ) (hj : j < k) : DirectSum.decompose 𝒜 b j = 0 :=
        Subtype.ext (decompose_eq_zero_of_mem_irrelevant_pow 𝒜 k hb j hj)
      rw [DirectSum.decompose_mul]
      exact congr_arg Subtype.val (mul_apply_eq_zero ha0 hb0 (show m < 1 + k by omega))
    · intro _ _ hu hv
      rw [DirectSum.decompose_add, DirectSum.add_apply, AddMemClass.coe_add, hu, hv, add_zero]

private lemma isNilpotent_irrelevant_of_bounded (𝒜 : ℕ → σ) [GradedRing 𝒜] {N : ℕ}
    (hN : ∀ n ≥ N, ∀ x ∈ 𝒜 n, x = 0) :
    IsNilpotent (HomogeneousIdeal.irrelevant 𝒜).toIdeal := by
  refine ⟨N, ?_⟩
  rw [Ideal.zero_eq_bot, eq_bot_iff]
  intro y hy
  rw [Submodule.mem_bot]
  have hdec : DirectSum.decompose 𝒜 y = 0 := by
    ext m : 1
    by_cases hm : m < N
    · exact Subtype.ext (decompose_eq_zero_of_mem_irrelevant_pow 𝒜 N hy m hm)
    · exact Subtype.ext (hN m (Nat.le_of_not_lt hm) _ (SetLike.coe_mem _))
  simpa using congr_arg (DirectSum.decompose 𝒜).symm hdec

private lemma moduleFinite_of_grade_finite_of_bounded (𝒜 : ℕ → σ) [GradedRing 𝒜]
    (hfin : ∀ n : ℕ, Module.Finite (𝒜 0) (𝒜 n)) {N : ℕ} (hN : ∀ n ≥ N, ∀ x ∈ 𝒜 n, x = 0) :
    Module.Finite (𝒜 0) A := by
  classical
  let φ : (Π i : Fin N, 𝒜 i.val) →ₗ[𝒜 0] A :=
    { toFun := fun f ↦ ∑ i : Fin N, (f i : A)
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by
        simp only [Pi.smul_apply, SetLike.GradeZero.coe_smul, RingHom.id_apply,
          Algebra.smul_def, SetLike.GradeZero.algebraMap_apply, Finset.mul_sum] }
  have hφ_surj : Function.Surjective φ := fun x ↦
    ⟨fun i ↦ DirectSum.decompose 𝒜 x i.val, by
      change ∑ i : Fin N, (DirectSum.decompose 𝒜 x i.val : A) = x
      conv_rhs => rw [← DirectSum.sum_support_decompose 𝒜 x]
      rw [Fin.sum_univ_eq_sum_range (fun n ↦ (DirectSum.decompose 𝒜 x n : A)) N]
      symm
      refine Finset.sum_subset (fun n hn ↦ Finset.mem_range.mpr ?_) fun n _ hn ↦ ?_
      · by_contra hge
        exact DFinsupp.mem_support_iff.mp hn
          (Subtype.ext (hN n (Nat.le_of_not_lt hge) _ (SetLike.coe_mem _)))
      · by_contra hne
        exact hn (DFinsupp.mem_support_iff.mpr fun h0 ↦ hne (congr_arg Subtype.val h0))⟩
  have : ∀ i : Fin N, Module.Finite (𝒜 0) (𝒜 i.val) := fun i ↦ hfin i.val
  exact Module.Finite.of_surjective φ hφ_surj

/-- **Four-way characterization of Artinian `ℕ`-graded commutative rings**:
(1) `A` is an Artinian ring;
(2) `A` is Noetherian, `𝒜 0` is Artinian, and `𝒜 n = 0` for all sufficiently large `n`;
(3) `𝒜 0` is Artinian, each `𝒜 n` is a finitely generated `𝒜 0`-module, and `𝒜 n = 0` for all
    sufficiently large `n`;
(4) `𝒜 0` is Artinian, `HomogeneousIdeal.irrelevant 𝒜` is nilpotent, and `A` is a finitely
    generated `𝒜 0`-module. -/
theorem isArtinianRing_tfae (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    List.TFAE
      [IsArtinianRing A,
       IsNoetherianRing A ∧ IsArtinianRing (𝒜 0) ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x = 0,
       IsArtinianRing (𝒜 0) ∧ (∀ n : ℕ, Module.Finite (𝒜 0) (𝒜 n)) ∧
         ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x = 0,
       IsArtinianRing (𝒜 0) ∧ IsNilpotent (HomogeneousIdeal.irrelevant 𝒜).toIdeal ∧
         Module.Finite (𝒜 0) A] := by
  tfae_have 1 → 2 := fun _ ↦ by
    have hNoeth : IsNoetherianRing A := inferInstance
    have : IsGradedArtinian 𝒜 := isGradedArtinian_of_isArtinianRing 𝒜
    have : Algebra.FiniteType (𝒜 0) A :=
      ((isNoetherianRing_iff_gradeZero_and_finiteType 𝒜).mp hNoeth).2
    exact ⟨hNoeth, isArtinianRing_gradeZero_of_isGradedArtinian 𝒜,
      exists_forall_mem_eq_zero_of_finiteType_of_nilpotent 𝒜
        fun _ hn _ hx ↦ isNilpotent_of_mem_of_pos_of_isGradedArtinian 𝒜 hn hx⟩
  tfae_have 2 → 3 := fun ⟨_, hArt0, hbd⟩ ↦
    ⟨hArt0, moduleFinite_grade_of_isNoetherianRing 𝒜, hbd⟩
  tfae_have 3 → 4 := fun ⟨hArt0, hfin, _, hN⟩ ↦
    ⟨hArt0, isNilpotent_irrelevant_of_bounded 𝒜 hN,
      moduleFinite_of_grade_finite_of_bounded 𝒜 hfin hN⟩
  tfae_have 4 → 1 := fun ⟨_, _, _⟩ ↦ IsArtinianRing.of_finite (𝒜 0) A
  tfae_finish

/-- An `ℕ`-graded commutative ring is Artinian if and only if `𝒜 0` is Artinian, each homogeneous
component `𝒜 n` is a finitely generated `𝒜 0`-module, and `𝒜 n` vanishes for `n ≫ 0`. -/
theorem isArtinianRing_iff (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    IsArtinianRing A ↔
      IsArtinianRing (𝒜 0) ∧ (∀ n : ℕ, Module.Finite (𝒜 0) (𝒜 n)) ∧
        ∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x = 0 :=
  (isArtinianRing_tfae 𝒜).out 1 3

/-- An `ℕ`-graded commutative ring is Artinian if and only if `𝒜 0` is Artinian, the irrelevant
ideal `HomogeneousIdeal.irrelevant 𝒜` is nilpotent, and `A` is a finitely generated `𝒜 0`-module. -/
theorem isArtinianRing_iff_isNilpotent_irrelevant (𝒜 : ℕ → σ) [GradedRing 𝒜] :
    IsArtinianRing A ↔
      IsArtinianRing (𝒜 0) ∧ IsNilpotent (HomogeneousIdeal.irrelevant 𝒜).toIdeal ∧
        Module.Finite (𝒜 0) A :=
  (isArtinianRing_tfae 𝒜).out 1 4

end NatArtinianCommRing

end GradedRing

/-! ### `GradedAlgebra` specializations for `𝒜 : ℕ → Submodule R A` -/

namespace GradedAlgebra

section CommRing
variable {R A : Type*} [CommSemiring R] [CommRing A] [Algebra R A]

/-- Four-way characterization of Noetherian `ℕ`-graded commutative `R`-algebras. -/
theorem isNoetherianRing_tfae (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    List.TFAE
      [IsNoetherianRing A,
       GradedRing.IsGradedNoetherian 𝒜,
       IsNoetherianRing (𝒜 0) ∧ (HomogeneousIdeal.irrelevant 𝒜).toIdeal.FG,
       IsNoetherianRing (𝒜 0) ∧ Algebra.FiniteType (𝒜 0) A] :=
  GradedRing.isNoetherianRing_tfae 𝒜

/-- Four-way characterization of Artinian `ℕ`-graded commutative `R`-algebras, expressing
high-degree vanishing directly as `𝒜 n = ⊥` for all `n ≥ N`. -/
theorem isArtinianRing_tfae (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜] :
    List.TFAE
      [IsArtinianRing A,
       IsNoetherianRing A ∧ IsArtinianRing (𝒜 0) ∧ ∃ N : ℕ, ∀ n ≥ N, 𝒜 n = ⊥,
       IsArtinianRing (𝒜 0) ∧ (∀ n : ℕ, Module.Finite (𝒜 0) (𝒜 n)) ∧
         ∃ N : ℕ, ∀ n ≥ N, 𝒜 n = ⊥,
       IsArtinianRing (𝒜 0) ∧ IsNilpotent (HomogeneousIdeal.irrelevant 𝒜).toIdeal ∧
         Module.Finite (𝒜 0) A] := by
  have hbot : (∃ N : ℕ, ∀ n ≥ N, ∀ x ∈ 𝒜 n, x = 0) ↔ ∃ N : ℕ, ∀ n ≥ N, 𝒜 n = ⊥ := by
    simp_rw [Submodule.eq_bot_iff]
  have ht := GradedRing.isArtinianRing_tfae 𝒜
  tfae_have 1 ↔ 2 := (ht.out 1 2).trans (and_congr_right fun _ ↦ and_congr_right fun _ ↦ hbot)
  tfae_have 1 ↔ 3 := (ht.out 1 3).trans (and_congr_right fun _ ↦ and_congr_right fun _ ↦ hbot)
  tfae_have 1 ↔ 4 := ht.out 1 4
  tfae_finish

end CommRing

end GradedAlgebra

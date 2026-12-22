module

public import PaperLib.RingTheory.GradedResolution.MonomialResolution.BarileMacchia
public import PaperLib.RingTheory.GradedResolution.MonomialResolution.MorseHomotopy

/-!
# Exactness and Graded Free Resolutions via Algebraic Discrete Morse Theory

For a polynomial ring `MvPolynomial V k` (`[Finite V]`, `[CommRing k] [Nontrivial k]`), a
monomial ideal `I : Ideal (MvPolynomial V k)`, a linear order
`ord : LinearOrder (minimalMonomialGenFinset I)` on `𝒢(I)`, and a homogeneous acyclic Taylor
matching `A : Set (TaylorCell I × TaylorCell I)`, this module establishes the exactness of the
discrete Morse complex, constructs the bundled `ℤ`-graded free resolution of
`MvPolynomial V k ⧸ I`, and verifies a concrete `Fin 3` over `ℚ` witness on `bmWitnessIdeal`:

1. **Augmentation and chain-complex laws**: `MvPolynomial.morseQuotientAugmentation`,
   `MvPolynomial.morseQuotientAugmentation_basisGen_empty`,
   `MvPolynomial.morseQuotientAugmentation_surjective`,
   `MvPolynomial.isHomogeneous_morseQuotientAugmentation`,
   `MvPolynomial.morseDiff_comp_morseDiff`, and
   `MvPolynomial.morseQuotientAugmentation_comp_morseDiff_zero`.
2. **Exactness and bundled graded projective resolution**:
   `MvPolynomial.exact_morseDiff_morseQuotientAugmentation`,
   `MvPolynomial.exact_morseDiff_morseDiff`, `MvPolynomial.morseGradedResolution`, and
   `MvPolynomial.subsingleton_morseGradedResolution_X_of_gt`.
3. **Concrete witness**: `MvPolynomial.isMonomialIdeal_bmWitnessIdeal` and
   `MvPolynomial.bmWitnessIdeal_morseResolution_properties`.

## Main declarations

- `MvPolynomial.morseQuotientAugmentation`,
  `MvPolynomial.morseQuotientAugmentation_basisGen_empty`,
  `MvPolynomial.morseQuotientAugmentation_surjective`,
  `MvPolynomial.isHomogeneous_morseQuotientAugmentation`
- `MvPolynomial.morseDiff_comp_morseDiff`, `MvPolynomial.morseDiff_morseDiff`,
  `MvPolynomial.morseQuotientAugmentation_comp_morseDiff_zero`,
  `MvPolynomial.morseQuotientAugmentation_morseDiff_zero`
- `MvPolynomial.exact_morseDiff_morseQuotientAugmentation`,
  `MvPolynomial.exact_morseDiff_morseDiff`, `MvPolynomial.morseGradedResolution`,
  `MvPolynomial.subsingleton_morseGradedResolution_X_of_gt`
- `MvPolynomial.isMonomialIdeal_bmWitnessIdeal`,
  `MvPolynomial.bmWitnessIdeal_morseResolution_properties`

## References

* Trung Chau, Selvi Kara, Augustine O'Keefe, *The MorseResolutions package for Macaulay2*,
  arXiv:2307.03633 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace MvPolynomial

open CategoryTheory
open scoped BigOperators _root_.DirectSum

universe u

section ExactnessAndResolution
variable {V : Type u} {k : Type u} [CommRing k] [Nontrivial k] [Finite V]

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-- The discrete Morse quotient augmentation
`ε^A : morseTermObj I A 0 →ₗ[MvPolynomial V k] MvPolynomial V k ⧸ I` defined by
`taylorQuotientAugmentation I ∘ₗ (morseInclHom ord hA 0).hom`. -/
noncomputable def morseQuotientAugmentation {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) :
    morseTermObj I A 0 →ₗ[MvPolynomial V k] MvPolynomial V k ⧸ I :=
  taylorQuotientAugmentation I ∘ₗ (morseInclHom ord hA 0).hom

/-- Definitional unfolding of `MvPolynomial.morseQuotientAugmentation`. -/
lemma morseQuotientAugmentation_def {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) :
    morseQuotientAugmentation ord hA =
      taylorQuotientAugmentation I ∘ₗ (morseInclHom ord hA 0).hom := by rfl

/-- When `I ≠ ⊤`, `morseQuotientAugmentation` maps the empty critical cell generator `e^A_∅` to
`Ideal.Quotient.mk I 1`. -/
@[simp, grind =] theorem morseQuotientAugmentation_basisGen_empty {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hItop : I ≠ ⊤) (hA : IsHomogeneousAcyclicMatching I A) :
    morseQuotientAugmentation ord hA
        (morseBasisGen I A 0 (morseEmptyIdx hItop hA.isHomogeneousTaylorMatching)) =
      Ideal.Quotient.mk I 1 := by
  have hnot : ¬ ∃ τ, (τ, (morseEmptyIdx hItop hA.isHomogeneousTaylorMatching).val) ∈ A :=
    fun ⟨τ, hτ⟩ ↦ ((morseEmptyIdx hItop hA.isHomogeneousTaylorMatching).property.2 (τ, _) hτ).2 rfl
  have hfix : (morseFlowHom ord hA 0).hom (taylorBasisGen I 0 (taylorEmptyIdx I)) =
      taylorBasisGen I 0 (taylorEmptyIdx I) := by
    rw [morseFlowHom_zero, TauCeti.GradedModuleCat.hom_add, TauCeti.GradedModuleCat.hom_id,
      TauCeti.GradedModuleCat.hom_comp, LinearMap.add_apply, LinearMap.id_apply,
      LinearMap.comp_apply, morseMatchHom_basisGen_of_not_exists ord hA hnot, map_zero, add_zero]
  have hpow : ∀ n : ℕ,
      ((morseFlowHom ord hA 0).hom ^ n) (taylorBasisGen I 0 (taylorEmptyIdx I)) =
        taylorBasisGen I 0 (taylorEmptyIdx I) := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ', mul_apply_eq_comp, ih, hfix]
  rw [morseQuotientAugmentation_def, LinearMap.comp_apply, morseInclHom_basisGen]
  have hidx : (⟨(morseEmptyIdx hItop hA.isHomogeneousTaylorMatching).val,
      (morseEmptyIdx hItop hA.isHomogeneousTaylorMatching).property.1⟩ : TaylorBasisIdx I 0) =
      taylorEmptyIdx I := Subtype.ext rfl
  rw [hidx, hpow, taylorQuotientAugmentation_basisGen]

/-- The discrete Morse augmentation `morseQuotientAugmentation ord hA` onto
`MvPolynomial V k ⧸ I` is surjective. -/
theorem morseQuotientAugmentation_surjective {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) :
    Function.Surjective (morseQuotientAugmentation ord hA) := by
  by_cases hItop : I = ⊤
  · intro y; refine ⟨0, ?_⟩; rw [map_zero]
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ((Ideal.Quotient.eq_zero_iff_mem).mpr (hItop ▸ Submodule.mem_top)).symm
  · intro y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨f • morseBasisGen I A 0 (morseEmptyIdx hItop hA.isHomogeneousTaylorMatching), ?_⟩
    rw [map_smul, morseQuotientAugmentation_basisGen_empty]
    change Ideal.Quotient.mk I (f * 1) = Ideal.Quotient.mk I f; rw [mul_one]

/-- For a monomial ideal `I`, `morseQuotientAugmentation ord hA` is homogeneous of internal
degree `0` with respect to `TauCeti.quotientIdealGrading`. -/
theorem isHomogeneous_morseQuotientAugmentation {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) :
    LinearMap.IsHomogeneous (morseQuotientAugmentation ord hA)
      (morseTermObj I A 0).grading.piece
      (TauCeti.quotientIdealGrading V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)).piece 0 := by
  simpa only [morseQuotientAugmentation_def, zero_add] using
    (isHomogeneous_taylorQuotientAugmentation hI).comp (morseInclHom ord hA 0).isHomogeneous

/-- **Square-zero law `∂_r^A ∘ ∂_{r + 1}^A = 0`** for the discrete Morse differentials. -/
theorem morseDiff_comp_morseDiff {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    (morseDiff ord hA r).comp (morseDiff ord hA (r + 1)) = 0 := by
  have hhom : morseDiffHom ord hA (r + 1) ≫ morseDiffHom ord hA r = 0 := by
    rw [← Category.comp_id (morseDiffHom ord hA (r + 1) ≫ morseDiffHom ord hA r),
      ← morseInclHom_comp_morseProjHom ord hA r, Category.assoc,
      ← Category.assoc (morseDiffHom ord hA r), ← morseDiffHom_comp_morseInclHom, Category.assoc,
      ← Category.assoc (morseDiffHom ord hA (r + 1)), ← morseDiffHom_comp_morseInclHom,
      Category.assoc, ← Category.assoc (taylorDiffHom I ord (r + 1)),
      taylorDiffHom_comp_taylorDiffHom, Limits.zero_comp, Limits.comp_zero]
  simpa only [morseDiff_def, TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_zero]
    using congrArg TauCeti.GradedModuleCat.Hom.hom hhom

/-- Elementwise square-zero law `∂_r^A (∂_{r + 1}^A x) = 0` for the discrete Morse
differentials. -/
@[simp] theorem morseDiff_morseDiff {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) (x : morseTermObj I A (r + 2)) :
    morseDiff ord hA r (morseDiff ord hA (r + 1) x) = 0 :=
  LinearMap.congr_fun (morseDiff_comp_morseDiff ord hA r) x

/-- **Augmentation compatibility `ε^A ∘ ∂_1^A = 0`** for the discrete Morse complex. -/
theorem morseQuotientAugmentation_comp_morseDiff_zero {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) :
    (morseQuotientAugmentation ord hA).comp (morseDiff ord hA 0) = 0 := by
  rw [morseQuotientAugmentation_def, morseDiff_def, LinearMap.comp_assoc]
  have h1 : (morseInclHom ord hA 0).hom.comp (morseDiffHom ord hA 0).hom =
      (taylorDiff I ord 0).comp (morseInclHom ord hA 1).hom := by
    rw [taylorDiff_def, ← TauCeti.GradedModuleCat.hom_comp, ← TauCeti.GradedModuleCat.hom_comp,
      morseDiffHom_comp_morseInclHom]
  rw [h1, ← LinearMap.comp_assoc, taylorQuotientAugmentation_comp_taylorDiff_zero,
    LinearMap.zero_comp]

/-- Elementwise augmentation compatibility `ε^A (∂_1^A x) = 0` for the discrete Morse complex. -/
@[simp] theorem morseQuotientAugmentation_morseDiff_zero {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (x : morseTermObj I A 1) :
    morseQuotientAugmentation ord hA (morseDiff ord hA 0 x) = 0 :=
  LinearMap.congr_fun (morseQuotientAugmentation_comp_morseDiff_zero ord hA) x

/-- **Exactness of the discrete Morse complex at homological degree `0`**: for every monomial
ideal `I` and homogeneous acyclic matching `A`,
`Function.Exact (morseDiff ord hA 0) (morseQuotientAugmentation ord hA)`. -/
theorem exact_morseDiff_morseQuotientAugmentation {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) :
    Function.Exact (morseDiff ord hA 0) (morseQuotientAugmentation ord hA) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_
    (LinearMap.range_le_ker_iff.mpr (morseQuotientAugmentation_comp_morseDiff_zero ord hA))
  intro z hz
  rw [LinearMap.mem_ker, morseQuotientAugmentation_def, LinearMap.comp_apply] at hz
  have hker : (morseInclHom ord hA 0).hom z ∈ LinearMap.ker (taylorQuotientAugmentation I) := hz
  rw [LinearMap.exact_iff.mp (exact_taylorDiff_taylorQuotientAugmentation hI ord)] at hker
  obtain ⟨w, hw⟩ := hker
  refine ⟨(morseProjHom ord hA 1).hom w, ?_⟩
  have hch := congrArg (fun f : taylorTermObj I 1 ⟶ morseTermObj I A 0 ↦ f.hom w)
    (morseProjHom_comp_morseDiffHom ord hA 0)
  rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, ← taylorDiff_def, ← morseDiff_def, hw] at hch
  have hid := congrArg (fun f : morseTermObj I A 0 ⟶ morseTermObj I A 0 ↦ f.hom z)
    (morseInclHom_comp_morseProjHom ord hA 0)
  simpa [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_id] using
    hch.symm.trans hid

/-- **Exactness of the discrete Morse complex in all positive homological degrees `r + 1`**:
`Function.Exact (morseDiff ord hA (r + 1)) (morseDiff ord hA r)`. -/
theorem exact_morseDiff_morseDiff {I : Ideal (MvPolynomial V k)}
    (ord : LinearOrder (minimalMonomialGenFinset I)) {A : Set (TaylorCell I × TaylorCell I)}
    (hA : IsHomogeneousAcyclicMatching I A) (r : ℕ) :
    Function.Exact (morseDiff ord hA (r + 1)) (morseDiff ord hA r) := by
  rw [LinearMap.exact_iff]
  refine le_antisymm ?_ (LinearMap.range_le_ker_iff.mpr (morseDiff_comp_morseDiff ord hA r))
  intro z hz
  rw [LinearMap.mem_ker] at hz
  have hker : (morseInclHom ord hA (r + 1)).hom z ∈ LinearMap.ker (taylorDiff I ord r) := by
    rw [LinearMap.mem_ker]
    have hch := congrArg (fun f : morseTermObj I A (r + 1) ⟶ taylorTermObj I r ↦ f.hom z)
      (morseDiffHom_comp_morseInclHom ord hA r)
    rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
      LinearMap.comp_apply, ← taylorDiff_def, ← morseDiff_def, hz, map_zero] at hch
    exact hch
  rw [LinearMap.exact_iff.mp (exact_taylorDiff_taylorDiff I ord r)] at hker
  obtain ⟨w, hw⟩ := hker
  refine ⟨(morseProjHom ord hA (r + 2)).hom w, ?_⟩
  have hch := congrArg (fun f : taylorTermObj I (r + 2) ⟶ morseTermObj I A (r + 1) ↦ f.hom w)
    (morseProjHom_comp_morseDiffHom ord hA (r + 1))
  rw [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_comp, LinearMap.comp_apply,
    LinearMap.comp_apply, ← taylorDiff_def, ← morseDiff_def, hw] at hch
  have hid := congrArg (fun f : morseTermObj I A (r + 1) ⟶ morseTermObj I A (r + 1) ↦ f.hom z)
    (morseInclHom_comp_morseProjHom ord hA (r + 1))
  simpa [TauCeti.GradedModuleCat.hom_comp, TauCeti.GradedModuleCat.hom_id] using
    hch.symm.trans hid

/-- **Bundled `ℤ`-graded discrete Morse free resolution** of `MvPolynomial V k ⧸ I` over a
nontrivial commutative ring `k` for any monomial ideal `I`, generator order `ord`, and homogeneous
acyclic Taylor matching `A`. -/
@[expose] noncomputable def morseGradedResolution {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) :
    TauCeti.GradedProjectiveResolution.{u, u, u, u} (TauCeti.mvPolynomialGrade V k)
      (TauCeti.quotientIdealGrading V k I
        (TauCeti.isHomogeneous_ideal_of_isMonomialIdeal V k hI)) where
  X n := morseTermObj I A n
  grading n := (morseTermObj I A n).grading
  gradedSMul n := (morseTermObj I A n).gradedSMul
  projective _ := Module.Projective.directSum_iff.mpr fun _ ↦ inferInstance
  d n := morseDiff ord hA n
  «π» := morseQuotientAugmentation ord hA
  isHomogeneous_d n := isHomogeneous_morseDiff ord hA n
  isHomogeneous_π := isHomogeneous_morseQuotientAugmentation hI ord hA
  surjective_π := morseQuotientAugmentation_surjective ord hA
  exact_d_π := exact_morseDiff_morseQuotientAugmentation hI ord hA
  exact_d_d n := exact_morseDiff_morseDiff ord hA n

/-- Underlying `n`-th term module of `morseGradedResolution hI ord hA`. -/
@[simp] theorem morseGradedResolution_X {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) (n : ℕ) :
    (morseGradedResolution hI ord hA).X n = morseTermObj I A n := rfl

/-- Underlying `n`-th internal grading of `morseGradedResolution hI ord hA`. -/
@[simp] theorem morseGradedResolution_grading {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) (n : ℕ) :
    (morseGradedResolution hI ord hA).grading n = (morseTermObj I A n).grading := rfl

/-- Underlying `n`-th differential of `morseGradedResolution hI ord hA`. -/
@[simp] theorem morseGradedResolution_d {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) (n : ℕ) :
    (morseGradedResolution hI ord hA).d n = morseDiff ord hA n := rfl

/-- Underlying quotient augmentation of `morseGradedResolution hI ord hA`. -/
@[simp] theorem morseGradedResolution_π {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) :
    (morseGradedResolution hI ord hA).π = morseQuotientAugmentation ord hA := rfl

/-- Above `n = (minimalMonomialGenFinset I).card`, the terms of `morseGradedResolution hI ord hA`
vanish (`Subsingleton`). -/
theorem subsingleton_morseGradedResolution_X_of_gt {I : Ideal (MvPolynomial V k)}
    (hI : IsMonomialIdeal I) (ord : LinearOrder (minimalMonomialGenFinset I))
    {A : Set (TaylorCell I × TaylorCell I)} (hA : IsHomogeneousAcyclicMatching I A) {r : ℕ}
    (hr : (minimalMonomialGenFinset I).card < r) :
    Subsingleton ((morseGradedResolution hI ord hA).X r) :=
  subsingleton_morseTermObj_of_gt hr

end ExactnessAndResolution

/-! ### Concrete `Fin 3` over `ℚ` Morse Resolution Witness -/

section Witnesses

private noncomputable def bmMorseWitnessExp : Fin 3 → (Fin 3 →₀ ℕ)
  | 0 => Finsupp.single 0 1 + Finsupp.single 1 1
  | 1 => Finsupp.single 1 1 + Finsupp.single 2 1
  | 2 => Finsupp.single 0 1 + Finsupp.single 2 1

/-- `bmWitnessIdeal = Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2}` in `MvPolynomial (Fin 3) ℚ`
is a monomial ideal. -/
theorem isMonomialIdeal_bmWitnessIdeal : IsMonomialIdeal bmWitnessIdeal := by
  have hrng : ({X 0 * X 1, X 1 * X 2, X 0 * X 2} : Set (MvPolynomial (Fin 3) ℚ)) =
      (fun α : Fin 3 →₀ ℕ ↦ monomial α (1 : ℚ)) '' Set.range bmMorseWitnessExp := by
    ext p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_range,
      exists_exists_eq_and]
    refine ⟨fun hp ↦ ?_, fun ⟨i, hi⟩ ↦ ?_⟩
    · rcases hp with rfl | rfl | rfl
      exacts [⟨0, by simp [bmMorseWitnessExp, X, monomial_mul_monomial]⟩,
        ⟨1, by simp [bmMorseWitnessExp, X, monomial_mul_monomial]⟩,
        ⟨2, by simp [bmMorseWitnessExp, X, monomial_mul_monomial]⟩]
    · subst hi; fin_cases i
      exacts [Or.inl (by simp [bmMorseWitnessExp, X, monomial_mul_monomial]),
        Or.inr (Or.inl (by simp [bmMorseWitnessExp, X, monomial_mul_monomial])),
        Or.inr (Or.inr (by simp [bmMorseWitnessExp, X, monomial_mul_monomial]))]
  rw [bmWitnessIdeal_def, hrng]
  exact isMonomialIdeal_span_monomial_image _

/-- Concrete witness on `MvPolynomial (Fin 3) ℚ` for
`bmWitnessIdeal = Ideal.span {X 0 * X 1, X 1 * X 2, X 0 * X 2}`: instantiating
`morseGradedResolution` at `barileMacchiaMatching` yields an exact graded free resolution of
ranks `1, 3, 2, 0` (vanishing in degree `3`). -/
theorem bmWitnessIdeal_morseResolution_properties :
    ∃ (ord : LinearOrder (minimalMonomialGenFinset bmWitnessIdeal))
      (hA : IsHomogeneousAcyclicMatching bmWitnessIdeal
        (barileMacchiaMatching bmWitnessIdeal ord)),
      Fintype.card (MorseBasisIdx bmWitnessIdeal
        (barileMacchiaMatching bmWitnessIdeal ord) 0) = 1 ∧
      Fintype.card (MorseBasisIdx bmWitnessIdeal
        (barileMacchiaMatching bmWitnessIdeal ord) 1) = 3 ∧
      Fintype.card (MorseBasisIdx bmWitnessIdeal
        (barileMacchiaMatching bmWitnessIdeal ord) 2) = 2 ∧
      Fintype.card (MorseBasisIdx bmWitnessIdeal
        (barileMacchiaMatching bmWitnessIdeal ord) 3) = 0 ∧
      Subsingleton ((morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).X 3) ∧
      Function.Surjective (morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).π ∧
      Function.Exact ((morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).d 0)
        (morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).π ∧
      ∀ r : ℕ, Function.Exact
        ((morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).d (r + 1))
        ((morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).d r) := by
  obtain ⟨_, ord, _, hr0, hr1, hr2, hr3⟩ := bmWitnessIdeal_properties
  have hA := isHomogeneousAcyclicMatching_barileMacchiaMatching bmWitnessIdeal ord
  have h0 : Fintype.card (MorseBasisIdx bmWitnessIdeal
      (barileMacchiaMatching bmWitnessIdeal ord) 0) = 1 := by rw [card_morseBasisIdx, hr0]
  have h1 : Fintype.card (MorseBasisIdx bmWitnessIdeal
      (barileMacchiaMatching bmWitnessIdeal ord) 1) = 3 := by rw [card_morseBasisIdx, hr1]
  have h2 : Fintype.card (MorseBasisIdx bmWitnessIdeal
      (barileMacchiaMatching bmWitnessIdeal ord) 2) = 2 := by rw [card_morseBasisIdx, hr2]
  have h3 : Fintype.card (MorseBasisIdx bmWitnessIdeal
      (barileMacchiaMatching bmWitnessIdeal ord) 3) = 0 := by rw [card_morseBasisIdx, hr3]
  have hsub3 : Subsingleton
      ((morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).X 3) := by
    have hemp : IsEmpty (MorseBasisIdx bmWitnessIdeal
        (barileMacchiaMatching bmWitnessIdeal ord) 3) := Fintype.card_eq_zero_iff.mp h3
    rw [morseGradedResolution_X]
    exact ⟨fun _ _ ↦ morseTermObj_ext fun σ ↦ hemp.elim σ⟩
  exact ⟨ord, hA, h0, h1, h2, h3, hsub3,
    (morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).surjective_π,
    (morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).exact_d_π,
    (morseGradedResolution isMonomialIdeal_bmWitnessIdeal ord hA).exact_d_d⟩

end Witnesses

end MvPolynomial

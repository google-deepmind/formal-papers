module

public import PaperLib.Algebra.Lie.Abelianization
public import PaperLib.Algebra.Lie.CentralExtension.GarlandCover
public import Mathlib.Algebra.Lie.Free

import PaperLib.Algebra.Lie.CentralExtension.UniversalCover
import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Universal Coefficients, Batten's Five-Term Sequence, and Central Transgression

This module develops the homological and cohomological infrastructure for central extensions of
Lie algebras over fields and commutative rings:

1. **Unconditional universal coefficients for `H²(L, V)` over a field**
   (`LieAlgebra.cohomologyToHomSecondHomology_injective_of_field`,
   `LieAlgebra.cohomologyToHomSecondHomologyEquivOfField'`,
   `LieAlgebra.secondCohomologyDualEquivSecondHomology`): removes the perfectness hypothesis from
   `PaperLib.Algebra.Lie.CentralExtension.GarlandCover` over any field `K`, proving
   `secondCohomology K L V ≃ₗ[K] (SecondHomology K L →ₗ[K] V)` for **every** `K`-Lie algebra `L`
   and trivial `L`-module `V`, finite-dimensionality of `SecondHomology K L` when `L` is
   finite-dimensional, and `H²(L, K) ≃ₗ[K] H₂(L; K)`.
2. **Inflation, restriction, and transgression for central ideals**
   (`LieHom.centralInf`, `LieHom.centralRes`, `LieModule.Cohomology.centralInf`,
   `LieModule.Cohomology.centralTransgression`): constructs the section-independent transgression
   homomorphism `centralTransgression : (H →ₗ⁅K⁆ A) →ₗ[K] H²(L ⧸ H, A)` for any central ideal
   `H ≤ center K L` and abelian target `A`.
3. **Batten's exact sequence and cover theorems**
   (`LieHom.range_centralInf_eq_ker_centralRes`,
   `LieHom.range_centralRes_eq_ker_centralTransgression`,
   `LieModule.Cohomology.range_centralTransgression_eq_ker_centralInf`,
   `LieHom.mem_range_centralRes_iff`,
   `LieModule.Cohomology.centralTransgression_freeQuotient_surjective`,
   `LieModule.Cohomology.centralTransgression_bijective_of_stemCover`): proofs under standard Lean
   axioms of Batten's five-term exact sequence (Theorem 3.1), extension criterion (Theorem 3.2),
   free presentation surjectivity (Lemma 3.4), and stem-cover bijectivity (Corollary 3.7).
4. **Heisenberg central-extension witness**
   (`LieAlgebra.centralTransgression_heisenberg_center_bijective`,
   `LieAlgebra.centralInf_heisenberg_center_eq_zero`): explicit `[Nontrivial]` verification on
   `TauCeti.heisenberg ℚ`.

## Main declarations

* `LieAlgebra.cohomologyToHomSecondHomology_injective_of_field`,
  `LieAlgebra.cohomologyToHomSecondHomology_bijective_of_field`,
  `LieAlgebra.cohomologyToHomSecondHomologyEquivOfField'`,
  `LieAlgebra.instFiniteDimensionalSecondHomology`,
  `LieAlgebra.instFiniteDimensionalSecondCohomology`,
  `LieAlgebra.secondCohomologyDualEquivSecondHomology`.
* `LieHom.centralInf`, `LieHom.centralRes`, `LieHom.centralInf_injective`,
  `LieHom.range_centralInf_eq_ker_centralRes`, `LieHom.mem_range_centralRes_iff`.
* `LieModule.Cohomology.centralInf`, `LieModule.Cohomology.centralTransgressionCocycle`,
  `LieModule.Cohomology.centralTransgressionOfSection`,
  `LieModule.Cohomology.centralTransgression`,
  `LieHom.range_centralRes_eq_ker_centralTransgression`,
  `LieModule.Cohomology.range_centralTransgression_eq_ker_centralInf`.
* `LieModule.Cohomology.centralTransgression_freeQuotient_surjective`,
  `LieModule.Cohomology.centralTransgression_bijective_of_stemCover`.
* `LieAlgebra.centralTransgression_heisenberg_center_bijective`,
  `LieAlgebra.centralInf_heisenberg_center_eq_zero`.

## References

* Pradeep K. Rai, *Bogomolov multiplier of Lie algebras*, arXiv:2301.01963 (2023) (source
  licensed under CC BY 4.0).
-/

public section

namespace LieAlgebra

/-! ### Unconditional Universal Coefficients over a Field -/

section FieldUniversalCoefficients

open LieModule.Cohomology

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L]
variable {V : Type*} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  [LieModule.IsTrivial L V]

/-- Over a field `K`, the universal-coefficient pairing
`cohomologyToHomSecondHomology K L V : H²(L, V) →ₗ[K] (SecondHomology K L →ₗ[K] V)` is
injective for **every** `K`-Lie algebra `L` (without assuming `L` is perfect). -/
theorem cohomologyToHomSecondHomology_injective_of_field :
    Function.Injective (cohomologyToHomSecondHomology K L V) := by
  classical
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective K L V q
  rw [LinearMap.mem_ker] at hq
  let g : GarlandCover K L →ₗ[K] V := twoCocycleEquivGarlandHom K L V c
  have hg_ker : LinearMap.ker (GarlandCover.projLinear K L) ≤ LinearMap.ker g := fun u hu ↦ by
    rw [LinearMap.mem_ker]
    have h0 := LinearMap.congr_fun hq
      ⟨u, by simpa [LieHom.mem_ker, GarlandCover.proj_apply] using hu⟩
    simpa [cohomologyToHomSecondHomology_mk_apply, g] using h0
  let pRange := LinearMap.range (GarlandCover.projLinear K L)
  let pRes : GarlandCover K L →ₗ[K] pRange := (GarlandCover.projLinear K L).rangeRestrict
  have hpRes_surj : Function.Surjective pRes := LinearMap.surjective_rangeRestrict _
  have hpRes_ker : LinearMap.ker pRes ≤ LinearMap.ker g := fun u hu ↦
    hg_ker (LinearMap.mem_ker.mpr (congrArg Subtype.val (LinearMap.mem_ker.mp hu)))
  let eQuot := pRes.quotKerEquivOfSurjective hpRes_surj
  let h : pRange →ₗ[K] V :=
    ((LinearMap.ker pRes).liftQ g hpRes_ker).comp eQuot.symm.toLinearMap
  have hh (u : GarlandCover K L) : h (pRes u) = g u := by
    have he : eQuot.symm (pRes u) = Submodule.Quotient.mk u :=
      eQuot.injective (by simp [eQuot])
    change ((LinearMap.ker pRes).liftQ g hpRes_ker) (eQuot.symm (pRes u)) = g u
    rw [he, Submodule.liftQ_apply]
  obtain ⟨C, hC⟩ := pRange.exists_isCompl
  let f : oneCochain K L V := (-h).comp (pRange.projectionOnto C hC)
  refine (Submodule.mem_bot _).mpr (secondCohomologyMk_eq_zero_iff.mpr ⟨f, ?_⟩)
  apply (twoCocycleEquivGarlandHom K L V).injective
  rw [twoCocycleEquivGarlandHom_d₁₂Cocycle]
  refine LinearMap.ext fun u ↦ ?_
  have hproj : pRange.projectionOnto C hC (GarlandCover.projLinear K L u) = pRes u := by
    change pRange.projectionOnto C hC (pRes u : L) = pRes u
    exact Submodule.projectionOnto_apply_left hC (pRes u)
  change -(f (GarlandCover.projLinear K L u)) = g u
  rw [LinearMap.comp_apply, LinearMap.neg_apply, hproj, neg_neg, hh u]

/-- Over a field `K`, `cohomologyToHomSecondHomology K L V` is bijective for every `K`-Lie algebra
`L` and trivial `L`-module `V`. -/
theorem cohomologyToHomSecondHomology_bijective_of_field :
    Function.Bijective (cohomologyToHomSecondHomology K L V) :=
  ⟨cohomologyToHomSecondHomology_injective_of_field,
    cohomologyToHomSecondHomology_surjective_of_baer fun I g ↦ by
      rcases eq_bot_or_eq_top I with rfl | rfl
      · refine ⟨0, fun x hx ↦ ?_⟩
        rw [Subsingleton.elim (⟨x, hx⟩ : (⊥ : Ideal K)) 0, map_zero, LinearMap.zero_apply]
      · exact ⟨g.comp (LinearEquiv.ofTop ⊤ rfl).symm.toLinearMap, fun _ _ ↦ rfl⟩⟩

variable (K L V)

/-- Unconditional universal-coefficient `K`-linear isomorphism
`secondCohomology K L V ≃ₗ[K] (SecondHomology K L →ₗ[K] V)` for every `K`-Lie algebra `L` and
trivial `L`-module `V`. -/
noncomputable def cohomologyToHomSecondHomologyEquivOfField' :
    secondCohomology K L V ≃ₗ[K] (SecondHomology K L →ₗ[K] V) :=
  LinearEquiv.ofBijective (cohomologyToHomSecondHomology K L V)
    cohomologyToHomSecondHomology_bijective_of_field

@[simp, grind =]
theorem cohomologyToHomSecondHomologyEquivOfField'_apply (q : secondCohomology K L V) :
    cohomologyToHomSecondHomologyEquivOfField' K L V q =
      cohomologyToHomSecondHomology K L V q := by rfl

/-- When `L` is finite-dimensional over `K`, `GarlandCover K L` is finite-dimensional. -/
instance instFiniteDimensionalGarlandCover [FiniteDimensional K L] :
    Module.Finite K (GarlandCover K L) :=
  Module.Finite.of_surjective (GarlandCover.mkQ K L) (GarlandCover.mkQ_surjective K L)

/-- When `L` is finite-dimensional over `K`, `SecondHomology K L` is finite-dimensional. -/
instance instFiniteDimensionalSecondHomology [FiniteDimensional K L] :
    Module.Finite K (SecondHomology K L) :=
  Submodule.finiteDimensional_of_le (le_top : (SecondHomology K L).toSubmodule ≤ ⊤)

/-- When `L` and `V` are finite-dimensional over `K`, `secondCohomology K L V` is
finite-dimensional. -/
instance instFiniteDimensionalSecondCohomology [FiniteDimensional K L] [FiniteDimensional K V] :
    Module.Finite K (secondCohomology K L V) :=
  Module.Finite.equiv (cohomologyToHomSecondHomologyEquivOfField' K L V).symm

/-- Non-canonical `K`-linear isomorphism `H²(L, K) ≃ₗ[K] SecondHomology K L` for any
finite-dimensional `K`-Lie algebra `L`. -/
noncomputable def secondCohomologyDualEquivSecondHomology [FiniteDimensional K L] :
    secondCohomology K L (TrivialLieModule K L K) ≃ₗ[K] SecondHomology K L :=
  let eDual : (SecondHomology K L →ₗ[K] TrivialLieModule K L K) ≃ₗ[K]
      Module.Dual K (SecondHomology K L) :=
    (TrivialLieModule.equiv K L K).congrRight
  (cohomologyToHomSecondHomologyEquivOfField' K L (TrivialLieModule K L K)).trans
    (eDual.trans (Module.Free.chooseBasis K (SecondHomology K L)).toDualEquiv.symm)

end FieldUniversalCoefficients

end LieAlgebra

/-! ### Central-Ideal Restriction, Inflation, Transgression, and Five-Term Sequence -/

namespace LieHom

section CentralHomMaps

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  (H : LieIdeal R L) (A : Type*) [LieRing A] [LieAlgebra R A] [IsLieAbelian A]

/-- Inflation homomorphism `((L ⧸ H) →ₗ⁅R⁆ A) →ₗ[R] (L →ₗ⁅R⁆ A)` given by precomposition with
the canonical quotient projection `H.mkQ`. -/
def centralInf : ((L ⧸ H) →ₗ⁅R⁆ A) →ₗ[R] (L →ₗ⁅R⁆ A) where
  toFun α := α.comp H.mkQ
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Definitional expansion of `LieHom.centralInf`. -/
theorem centralInf_def (α : (L ⧸ H) →ₗ⁅R⁆ A) :
    centralInf H A α = α.comp H.mkQ := by rfl

@[simp, grind =]
theorem centralInf_apply (α : (L ⧸ H) →ₗ⁅R⁆ A) (x : L) :
    centralInf H A α x = α (H.mkQ x) := by rfl

/-- Restriction homomorphism `(L →ₗ⁅R⁆ A) →ₗ[R] (H →ₗ⁅R⁆ A)` given by restriction to the ideal
`H`. -/
def centralRes : (L →ₗ⁅R⁆ A) →ₗ[R] (H →ₗ⁅R⁆ A) where
  toFun f := f.comp H.incl
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

/-- Definitional expansion of `LieHom.centralRes`. -/
theorem centralRes_def (f : L →ₗ⁅R⁆ A) :
    centralRes H A f = f.comp H.incl := by rfl

@[simp, grind =]
theorem centralRes_apply (f : L →ₗ⁅R⁆ A) (h : H) :
    centralRes H A f h = f h := by rfl

/-- The inflation map `LieHom.centralInf H A` is injective. -/
theorem centralInf_injective : Function.Injective (centralInf H A) := by
  intro α₁ α₂ h
  ext x
  exact DFunLike.congr_fun h x

/-- Exactness at `(L →ₗ⁅R⁆ A)`: `range (centralInf H A) = ker (centralRes H A)`. -/
theorem range_centralInf_eq_ker_centralRes :
    LinearMap.range (centralInf H A) = LinearMap.ker (centralRes H A) := by
  ext f
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨α, rfl⟩
    ext ⟨h, hh⟩
    simp [(LieIdeal.mkQ_eq_zero H).mpr hh]
  · intro hf
    have hle : H ≤ f.ker := fun h hh ↦ by
      simpa [LieHom.mem_ker] using DFunLike.congr_fun hf ⟨h, hh⟩
    refine ⟨H.liftQ f hle, LieHom.ext fun x ↦ ?_⟩
    simp [LieIdeal.mkQ_apply]

end CentralHomMaps

section ExtensionCriterion

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  (H : LieIdeal K L) (A : Type*) [LieRing A] [LieAlgebra K A] [IsLieAbelian A]

/-- **Batten's extension characterization**: over a field `K`, a Lie homomorphism
`χ : H →ₗ⁅K⁆ A` extends to `L →ₗ⁅K⁆ A` iff `χ` vanishes on `derivedSeries K L 1 ⊓ H`. -/
theorem mem_range_centralRes_iff (χ : H →ₗ⁅K⁆ A) :
    χ ∈ LinearMap.range (centralRes H A) ↔
      ∀ x (hx : x ∈ LieAlgebra.derivedSeries K L 1 ⊓ H), χ ⟨x, hx.2⟩ = 0 := by
  classical
  rw [LinearMap.mem_range]
  constructor
  · rintro ⟨f, rfl⟩ x ⟨hxD, _⟩
    exact LieAlgebra.derivedSeries_one_le_ker f hxD
  · intro hvan
    let W : Submodule K (LieAlgebra.Abelianization K L) :=
      H.toSubmodule.map (LieAlgebra.Abelianization.mk K L).toLinearMap
    let qH : H →ₗ[K] W :=
      { toFun := fun h ↦ ⟨LieAlgebra.Abelianization.mk K L h.val, h.val, h.property, rfl⟩
        map_add' := fun _ _ ↦ Subtype.ext (map_add _ _ _)
        map_smul' := fun _ _ ↦ Subtype.ext (map_smul _ _ _) }
    have hqH_surj : Function.Surjective qH := by
      rintro ⟨_, x, hx, rfl⟩
      exact ⟨⟨x, hx⟩, rfl⟩
    have hqH_ker : LinearMap.ker qH ≤ LinearMap.ker χ.toLinearMap := by
      rintro ⟨x, hx⟩ hqx
      have hmk : LieAlgebra.Abelianization.mk K L x = 0 := congrArg Subtype.val hqx
      rw [LieAlgebra.Abelianization.mk_eq_zero_iff] at hmk
      exact hvan x ⟨hmk, hx⟩
    let eQ := qH.quotKerEquivOfSurjective hqH_surj
    let φW : W →ₗ[K] A :=
      ((LinearMap.ker qH).liftQ χ.toLinearMap hqH_ker).comp eQ.symm.toLinearMap
    have hφW (h : H) : φW (qH h) = χ h := by
      have he : eQ.symm (qH h) = Submodule.Quotient.mk h := eQ.injective (by simp [eQ])
      change ((LinearMap.ker qH).liftQ χ.toLinearMap hqH_ker) (eQ.symm (qH h)) = χ h
      rw [he, Submodule.liftQ_apply]
      rfl
    obtain ⟨C, hC⟩ := W.exists_isCompl
    let ψAb : LieAlgebra.Abelianization K L →ₗ[K] A := φW.comp (W.projectionOnto C hC)
    let ψ : L →ₗ⁅K⁆ A := (LieAlgebra.Abelianization.toLinearMapEquiv K L A).symm ψAb
    refine ⟨ψ, LieHom.ext fun h ↦ ?_⟩
    simp only [centralRes_apply, ψ, LieAlgebra.Abelianization.toLinearMapEquiv_symm_apply_apply]
    have hproj : W.projectionOnto C hC (LieAlgebra.Abelianization.mk K L h.val) = qH h :=
      Submodule.projectionOnto_apply_left hC (qH h)
    rw [LinearMap.comp_apply, hproj, hφW]

end ExtensionCriterion

end LieHom

namespace LieModule.Cohomology

section CentralCohomologyMaps

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (H : LieIdeal R L)

/-- Inflation map `H²(L ⧸ H, A) →ₗ[R] H²(L, A)` on second cohomology with trivial coefficients
in `A`. -/
def centralInf (A : Type*) [AddCommGroup A] [Module R A] :
    secondCohomology R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) →ₗ[R]
      secondCohomology R L (TrivialLieModule R L A) :=
  secondCohomologyMap
    ((TrivialLieModule.equiv R L A).symm.toLinearMap.comp
      (TrivialLieModule.equiv R (L ⧸ H) A).toLinearMap)
    H.mkQ

/-- Definitional expansion of `LieModule.Cohomology.centralInf`. -/
theorem centralInf_def (A : Type*) [AddCommGroup A] [Module R A] :
    centralInf H A =
      secondCohomologyMap
        ((TrivialLieModule.equiv R L A).symm.toLinearMap.comp
          (TrivialLieModule.equiv R (L ⧸ H) A).toLinearMap)
        H.mkQ := by rfl

@[simp, grind =]
theorem centralInf_mk (A : Type*) [AddCommGroup A] [Module R A]
    (c : twoCocycle R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)) :
    centralInf H A (secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) c) =
      secondCohomologyMk R L (TrivialLieModule R L A)
        (twoCocycleMap
          ((TrivialLieModule.equiv R L A).symm.toLinearMap.comp
            (TrivialLieModule.equiv R (L ⧸ H) A).toLinearMap)
          H.mkQ c) := by
  rw [centralInf_def, secondCohomologyMap_mk]

section Transgression

/-- For any linear section `s` of `H.mkQ`, the commutator defect `⁅s x, s y⁆ - s ⁅x, y⁆` lies in
`H`. -/
lemma section_bracket_sub_mem {s : (L ⧸ H) →ₗ[R] L} (hs : Function.LeftInverse H.mkQ s)
    (x y : L ⧸ H) : ⁅s x, s y⁆ - s ⁅x, y⁆ ∈ H := by
  rw [← LieIdeal.mkQ_eq_zero, map_sub, H.mkQ.map_lie, hs x, hs y, hs ⁅x, y⁆, sub_self]

/-- The transgression `2`-cocycle associated to a linear section `s` of `L → L ⧸ H` and a Lie
homomorphism `χ : H →ₗ⁅R⁆ A` into an `R`-Lie algebra `A`. -/
def centralTransgressionCocycle (hH : H ≤ LieAlgebra.center R L)
    (s : (L ⧸ H) →ₗ[R] L) (hs : Function.LeftInverse H.mkQ s)
    {A : Type*} [LieRing A] [LieAlgebra R A] (χ : H →ₗ⁅R⁆ A) :
    twoCocycle R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) :=
  ⟨⟨{ toFun := fun x ↦
        { toFun := fun y ↦
            (TrivialLieModule.equiv R (L ⧸ H) A).symm
              (χ ⟨⁅s x, s y⁆ - s ⁅x, y⁆, section_bracket_sub_mem H hs x y⟩)
          map_add' := fun y₁ y₂ ↦ by
            apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
            simp only [LinearEquiv.apply_symm_apply, map_add]
            refine (congrArg χ (Subtype.ext ?_)).trans (map_add χ _ _)
            simp only [map_add, lie_add, LieSubmodule.coe_add]
            abel
          map_smul' := fun r y ↦ by
            apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
            simp only [LinearEquiv.apply_symm_apply, RingHom.id_apply, map_smul]
            refine (congrArg χ (Subtype.ext ?_)).trans (map_smul χ _ _)
            simp only [map_smul, lie_smul, LieSubmodule.coe_smul, smul_sub] }
      map_add' := fun x₁ x₂ ↦ by
        ext y
        apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
        simp only [map_add, LinearMap.add_apply]
        refine (congrArg χ (Subtype.ext ?_)).trans (map_add χ _ _)
        simp only [map_add, add_lie, LieSubmodule.coe_add]
        abel
      map_smul' := fun r x ↦ by
        ext y
        apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
        simp only [RingHom.id_apply, map_smul, LinearMap.smul_apply]
        refine (congrArg χ (Subtype.ext ?_)).trans (map_smul χ _ _)
        simp only [map_smul, smul_lie, LieSubmodule.coe_smul, smul_sub] },
    fun x ↦ by
      change (TrivialLieModule.equiv R (L ⧸ H) A).symm (χ ⟨⁅s x, s x⁆ - s ⁅x, x⁆, _⟩) = 0
      have harg : (⟨⁅s x, s x⁆ - s ⁅x, x⁆, section_bracket_sub_mem H hs x x⟩ : H) = 0 := by
        apply Subtype.ext; simp [lie_self]
      rw [harg, map_zero, map_zero]⟩,
    by
      rw [mem_twoCocycle_iff_of_trivial]
      intro x y z
      apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
      simp only [map_add]
      have hdiff (a b : L ⧸ H) : ⁅s a, s b⁆ - s ⁅a, b⁆ ∈ LieAlgebra.center R L :=
        hH (section_bracket_sub_mem H hs a b)
      have hL (a b c : L ⧸ H) : ⁅s ⁅a, b⁆, s c⁆ = ⁅⁅s a, s b⁆, s c⁆ := by
        have h0 : ⁅⁅s a, s b⁆ - s ⁅a, b⁆, s c⁆ = 0 := by
          rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L _).mp (hdiff a b) (s c), neg_zero]
        rw [sub_lie, sub_eq_zero] at h0
        exact h0.symm
      have hL' (a b c : L ⧸ H) : ⁅s a, s ⁅b, c⁆⁆ = ⁅s a, ⁅s b, s c⁆⁆ := by
        rw [← lie_skew (s a), ← lie_skew (s a), hL b c a]
      have hcyc : (⁅s x, ⁅s y, s z⁆⁆ - s ⁅x, ⁅y, z⁆⁆) =
          (⁅⁅s x, s y⁆, s z⁆ - s ⁅⁅x, y⁆, z⁆) + (⁅s y, ⁅s x, s z⁆⁆ - s ⁅y, ⁅x, z⁆⁆) := by
        have h1 := lie_lie (s x) (s y) (s z)
        have h2 := congrArg s (lie_lie x y z)
        rw [map_sub] at h2
        rw [h1, h2]
        abel
      have harg :
          (⟨⁅s x, s ⁅y, z⁆⁆ - s ⁅x, ⁅y, z⁆⁆, section_bracket_sub_mem H hs x ⁅y, z⁆⟩ : H) =
          ⟨⁅s ⁅x, y⁆, s z⁆ - s ⁅⁅x, y⁆, z⁆, section_bracket_sub_mem H hs ⁅x, y⁆ z⟩ +
          ⟨⁅s y, s ⁅x, z⁆⁆ - s ⁅y, ⁅x, z⁆⁆, section_bracket_sub_mem H hs y ⁅x, z⁆⟩ := by
        apply Subtype.ext
        change ⁅s x, s ⁅y, z⁆⁆ - s ⁅x, ⁅y, z⁆⁆ =
          (⁅s ⁅x, y⁆, s z⁆ - s ⁅⁅x, y⁆, z⁆) + (⁅s y, s ⁅x, z⁆⁆ - s ⁅y, ⁅x, z⁆⁆)
        rw [hL' x y z, hL x y z, hL' y x z]
        exact hcyc
      change χ ⟨⁅s x, s ⁅y, z⁆⁆ - s ⁅x, ⁅y, z⁆⁆, _⟩ =
        χ ⟨⁅s ⁅x, y⁆, s z⁆ - s ⁅⁅x, y⁆, z⁆, _⟩ + χ ⟨⁅s y, s ⁅x, z⁆⁆ - s ⁅y, ⁅x, z⁆⁆, _⟩
      rw [harg, map_add]⟩

@[simp, grind =]
theorem centralTransgressionCocycle_apply (hH : H ≤ LieAlgebra.center R L)
    (s : (L ⧸ H) →ₗ[R] L) (hs : Function.LeftInverse H.mkQ s)
    {A : Type*} [LieRing A] [LieAlgebra R A] (χ : H →ₗ⁅R⁆ A) (x y : L ⧸ H) :
    (TrivialLieModule.equiv R (L ⧸ H) A)
        ((centralTransgressionCocycle H hH s hs χ).val x y) =
      χ ⟨⁅s x, s y⁆ - s ⁅x, y⁆, section_bracket_sub_mem H hs x y⟩ := by
  rfl

/-- The transgression linear map `(H →ₗ⁅R⁆ A) →ₗ[R] H²(L ⧸ H, A)` computed with respect to a
given linear section `s`. -/
def centralTransgressionOfSection (hH : H ≤ LieAlgebra.center R L)
    (s : (L ⧸ H) →ₗ[R] L) (hs : Function.LeftInverse H.mkQ s)
    (A : Type*) [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    (H →ₗ⁅R⁆ A) →ₗ[R] secondCohomology R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) where
  toFun χ :=
    secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)
      (centralTransgressionCocycle H hH s hs χ)
  map_add' χ₁ χ₂ := by
    rw [← map_add]
    refine congrArg (secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)) ?_
    refine Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
    simp only [twoCochain_val_apply]
    rw [Submodule.coe_add, add_apply_apply, map_add, centralTransgressionCocycle_apply,
      centralTransgressionCocycle_apply, centralTransgressionCocycle_apply]
    rfl
  map_smul' r χ := by
    rw [← map_smul]
    refine congrArg (secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)) ?_
    refine Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
    apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
    simp only [twoCochain_val_apply]
    rw [RingHom.id_apply, Submodule.coe_smul, smul_apply_apply, map_smul,
      centralTransgressionCocycle_apply, centralTransgressionCocycle_apply]
    rfl

@[simp, grind =]
theorem centralTransgressionOfSection_apply (hH : H ≤ LieAlgebra.center R L)
    (s : (L ⧸ H) →ₗ[R] L) (hs : Function.LeftInverse H.mkQ s)
    (A : Type*) [LieRing A] [LieAlgebra R A] [IsLieAbelian A] (χ : H →ₗ⁅R⁆ A) :
    centralTransgressionOfSection H hH s hs A χ =
      secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)
        (centralTransgressionCocycle H hH s hs χ) := by
  rfl

/-- Independence of `centralTransgressionOfSection` from the choice of linear section `s`. -/
theorem centralTransgressionOfSection_eq (hH : H ≤ LieAlgebra.center R L)
    (s₁ s₂ : (L ⧸ H) →ₗ[R] L)
    (hs₁ : Function.LeftInverse H.mkQ s₁) (hs₂ : Function.LeftInverse H.mkQ s₂)
    (A : Type*) [LieRing A] [LieAlgebra R A] [IsLieAbelian A] (χ : H →ₗ⁅R⁆ A) :
    centralTransgressionOfSection H hH s₁ hs₁ A χ =
      centralTransgressionOfSection H hH s₂ hs₂ A χ := by
  change secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)
      (centralTransgressionCocycle H hH s₁ hs₁ χ) =
    secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)
      (centralTransgressionCocycle H hH s₂ hs₂ χ)
  rw [secondCohomologyMk_eq_iff]
  have hmem (x : L ⧸ H) : s₁ x - s₂ x ∈ H := by
    rw [← LieIdeal.mkQ_eq_zero, map_sub, hs₁ x, hs₂ x, sub_self]
  let g : oneCochain R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) :=
    { toFun := fun x ↦ (TrivialLieModule.equiv R (L ⧸ H) A).symm (χ ⟨s₁ x - s₂ x, hmem x⟩)
      map_add' := fun x₁ x₂ ↦ by
        apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
        simp only [LinearEquiv.apply_symm_apply, map_add]
        refine (congrArg χ (Subtype.ext ?_)).trans (map_add χ _ _)
        simp only [LieSubmodule.coe_add]
        abel
      map_smul' := fun r x ↦ by
        apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
        simp only [LinearEquiv.apply_symm_apply, RingHom.id_apply, map_smul]
        refine (congrArg χ (Subtype.ext ?_)).trans (map_smul χ _ _)
        simp only [LieSubmodule.coe_smul, smul_sub] }
  refine ⟨g, Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
  change (TrivialLieModule.equiv R (L ⧸ H) A)
      ((centralTransgressionCocycle H hH s₁ hs₁ χ).val x y -
        (centralTransgressionCocycle H hH s₂ hs₂ χ).val x y) =
    (TrivialLieModule.equiv R (L ⧸ H) A) ((d₁₂Cocycle R (L ⧸ H) _ g).val x y)
  rw [map_sub, centralTransgressionCocycle_apply, centralTransgressionCocycle_apply,
    coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, map_neg]
  dsimp only [g, LinearMap.coe_mk, AddHom.coe_mk]
  rw [LinearEquiv.apply_symm_apply]
  have hbr : ⁅s₁ x, s₁ y⁆ = ⁅s₂ x, s₂ y⁆ := by
    have hz1 : s₁ x - s₂ x ∈ LieAlgebra.center R L := hH (hmem x)
    have hz2 : s₁ y - s₂ y ∈ LieAlgebra.center R L := hH (hmem y)
    have hc1 : ⁅s₁ x - s₂ x, s₁ y⁆ = 0 := by
      rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L _).mp hz1 (s₁ y), neg_zero]
    have hc2 : ⁅s₂ x, s₁ y - s₂ y⁆ = 0 :=
      (LieModule.mem_maxTrivSubmodule R L L _).mp hz2 (s₂ x)
    rw [sub_lie, sub_eq_zero] at hc1
    rw [lie_sub, sub_eq_zero] at hc2
    exact hc1.trans hc2
  rw [← map_sub, ← map_neg]
  refine congrArg χ (Subtype.ext ?_)
  change (⁅s₁ x, s₁ y⁆ - s₁ ⁅x, y⁆) - (⁅s₂ x, s₂ y⁆ - s₂ ⁅x, y⁆) = -(s₁ ⁅x, y⁆ - s₂ ⁅x, y⁆)
  rw [hbr]
  abel

/-- The canonical section-independent **transgression homomorphism**
`centralTransgression : (H →ₗ⁅R⁆ A) →ₗ[R] H²(L ⧸ H, A)` for a central ideal `H ≤ center R L`
with `L ⧸ H` projective over `R` (automatic over any field). -/
noncomputable def centralTransgression (hH : H ≤ LieAlgebra.center R L)
    [Module.Projective R (L ⧸ H)]
    (A : Type*) [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    (H →ₗ⁅R⁆ A) →ₗ[R] secondCohomology R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) :=
  let s := (Module.projective_lifting_property H.mkQ.toLinearMap LinearMap.id
    H.surjective_mkQ).choose
  have hs : Function.LeftInverse H.mkQ s := fun x ↦
    LinearMap.congr_fun (Module.projective_lifting_property H.mkQ.toLinearMap LinearMap.id
      H.surjective_mkQ).choose_spec x
  centralTransgressionOfSection H hH s hs A

/-- Evaluating `centralTransgression` agrees with `centralTransgressionOfSection` for **every**
linear section `s` of `L → L ⧸ H`. -/
theorem centralTransgression_eq_of_section (hH : H ≤ LieAlgebra.center R L)
    [Module.Projective R (L ⧸ H)] (s : (L ⧸ H) →ₗ[R] L)
    (hs : Function.LeftInverse H.mkQ s) (A : Type*) [LieRing A] [LieAlgebra R A]
    [IsLieAbelian A] :
    centralTransgression H hH A = centralTransgressionOfSection H hH s hs A := by
  ext χ
  dsimp only [centralTransgression]
  exact centralTransgressionOfSection_eq H hH _ s _ hs A χ

end Transgression

end CentralCohomologyMaps

end LieModule.Cohomology

namespace LieHom

open LieModule.Cohomology

section Transgression

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (H : LieIdeal R L)

/-- **Batten's 5-term exact sequence at `Hom(H, A)`**:
`range (LieHom.centralRes H A) = ker (centralTransgression H hH A)`. -/
theorem range_centralRes_eq_ker_centralTransgression
    (hH : H ≤ LieAlgebra.center R L) [Module.Projective R (L ⧸ H)]
    (A : Type*) [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    LinearMap.range (LieHom.centralRes H A) = LinearMap.ker (centralTransgression H hH A) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property H.mkQ.toLinearMap LinearMap.id
    H.surjective_mkQ
  have hs' : Function.LeftInverse H.mkQ s := fun x ↦ LinearMap.congr_fun hs x
  rw [centralTransgression_eq_of_section H hH s hs' A]
  ext χ
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨f, rfl⟩
    change secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)
      (centralTransgressionCocycle H hH s hs' (LieHom.centralRes H A f)) = 0
    rw [secondCohomologyMk_eq_zero_iff]
    let g : oneCochain R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) :=
      (TrivialLieModule.equiv R (L ⧸ H) A).symm.toLinearMap.comp (f.toLinearMap.comp s)
    refine ⟨g, Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
    apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
    simp only [twoCochain_val_apply]
    rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, centralTransgressionCocycle_apply]
    simp only [g, map_neg, LinearMap.comp_apply, LieHom.coe_toLinearMap,
        LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply, LieHom.centralRes_apply, map_sub, LieHom.map_lie]
    rw [trivial_lie_zero A A (f (s x)) (f (s y)), zero_sub]
  · intro hχ
    change secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)
      (centralTransgressionCocycle H hH s hs' χ) = 0 at hχ
    rw [secondCohomologyMk_eq_zero_iff] at hχ
    obtain ⟨g, hg⟩ := hχ
    let σ : (L ⧸ H) →ₗ[R] A := (TrivialLieModule.equiv R (L ⧸ H) A).toLinearMap.comp g
    have hσ (x y : L ⧸ H) :
        χ ⟨⁅s x, s y⁆ - s ⁅x, y⁆, section_bracket_sub_mem H hs' x y⟩ = -σ ⁅x, y⁆ := by
      have hxy := congrArg (fun c : twoCocycle R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) ↦
        TrivialLieModule.equiv R (L ⧸ H) A (c.val x y)) hg
      rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, centralTransgressionCocycle_apply,
        map_neg] at hxy
      exact hxy.symm
    have hmem (l : L) : l - s (H.mkQ l) ∈ H := by
      rw [← LieIdeal.mkQ_eq_zero, map_sub, hs' (H.mkQ l), sub_self]
    let ψ : L →ₗ⁅R⁆ A :=
      { toFun := fun l ↦ σ (H.mkQ l) + χ ⟨l - s (H.mkQ l), hmem l⟩
        map_add' := fun l₁ l₂ ↦ by
          have hsub :
              (⟨l₁ + l₂ - s (H.mkQ (l₁ + l₂)), hmem (l₁ + l₂)⟩ : H) =
                ⟨l₁ - s (H.mkQ l₁), hmem l₁⟩ + ⟨l₂ - s (H.mkQ l₂), hmem l₂⟩ := by
            apply Subtype.ext
            simp only [map_add, LieSubmodule.coe_add]
            abel
          rw [hsub, map_add χ, map_add H.mkQ, σ.map_add]
          abel
        map_smul' := fun r l ↦ by
          have hsub :
              (⟨r • l - s (H.mkQ (r • l)), hmem (r • l)⟩ : H) =
                r • ⟨l - s (H.mkQ l), hmem l⟩ := by
            apply Subtype.ext
            simp only [map_smul, LieSubmodule.coe_smul, smul_sub]
          rw [hsub, map_smul χ, map_smul H.mkQ, σ.map_smul, RingHom.id_apply, smul_add]
        map_lie' := fun {l₁ l₂} ↦ by
          rw [trivial_lie_zero A A]
          have hbr : ⁅l₁, l₂⁆ = ⁅s (H.mkQ l₁), s (H.mkQ l₂)⁆ := by
            have hz1 : l₁ - s (H.mkQ l₁) ∈ LieAlgebra.center R L := hH (hmem l₁)
            have hz2 : l₂ - s (H.mkQ l₂) ∈ LieAlgebra.center R L := hH (hmem l₂)
            have hc1 : ⁅l₁ - s (H.mkQ l₁), l₂⁆ = 0 := by
              rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L _).mp hz1 l₂, neg_zero]
            have hc2 : ⁅s (H.mkQ l₁), l₂ - s (H.mkQ l₂)⁆ = 0 :=
              (LieModule.mem_maxTrivSubmodule R L L _).mp hz2 _
            rw [sub_lie, sub_eq_zero] at hc1
            rw [lie_sub, sub_eq_zero] at hc2
            exact hc1.trans hc2
          have hsub :
              (⟨⁅l₁, l₂⁆ - s (H.mkQ ⁅l₁, l₂⁆), hmem ⁅l₁, l₂⁆⟩ : H) =
                ⟨⁅s (H.mkQ l₁), s (H.mkQ l₂)⁆ - s ⁅H.mkQ l₁, H.mkQ l₂⁆,
                  section_bracket_sub_mem H hs' (H.mkQ l₁) (H.mkQ l₂)⟩ := by
            apply Subtype.ext
            change ⁅l₁, l₂⁆ - s (H.mkQ ⁅l₁, l₂⁆) =
              ⁅s (H.mkQ l₁), s (H.mkQ l₂)⁆ - s ⁅H.mkQ l₁, H.mkQ l₂⁆
            rw [LieHom.map_lie H.mkQ, hbr]
          rw [hsub, hσ (H.mkQ l₁) (H.mkQ l₂), LieHom.map_lie H.mkQ l₁ l₂]
          abel }
    refine ⟨ψ, LieHom.ext fun h ↦ ?_⟩
    change σ (H.mkQ h.val) + χ ⟨h.val - s (H.mkQ h.val), hmem h.val⟩ = χ h
    have hq0 : H.mkQ h.val = 0 := (LieIdeal.mkQ_eq_zero H).mpr h.property
    have heq : (⟨h.val - s (H.mkQ h.val), hmem h.val⟩ : H) = h := by
      apply Subtype.ext; simp [hq0]
    rw [heq, hq0, map_zero, zero_add]

end Transgression

end LieHom

namespace LieModule.Cohomology

section CentralCohomologyMaps

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] (H : LieIdeal R L)

section Transgression

/-- **Batten's 5-term exact sequence at `H²(L ⧸ H, A)`**:
`range (centralTransgression H hH A) = ker (centralInf H A)`. -/
theorem range_centralTransgression_eq_ker_centralInf
    (hH : H ≤ LieAlgebra.center R L) [Module.Projective R (L ⧸ H)]
    (A : Type*) [LieRing A] [LieAlgebra R A] [IsLieAbelian A] :
    LinearMap.range (centralTransgression H hH A) = LinearMap.ker (centralInf H A) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property H.mkQ.toLinearMap LinearMap.id
    H.surjective_mkQ
  have hs' : Function.LeftInverse H.mkQ s := fun x ↦ LinearMap.congr_fun hs x
  rw [centralTransgression_eq_of_section H hH s hs' A]
  ext q
  obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) q
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨χ, hχ⟩
    have hχ' : secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)
        (centralTransgressionCocycle H hH s hs' χ) =
      secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) c := hχ
    change centralInf H A (secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) c) = 0
    rw [← hχ', centralInf_mk, secondCohomologyMk_eq_zero_iff]
    have hmem (l : L) : l - s (H.mkQ l) ∈ H := by
      rw [← LieIdeal.mkQ_eq_zero, map_sub, hs' (H.mkQ l), sub_self]
    let f : oneCochain R L (TrivialLieModule R L A) :=
      { toFun := fun l ↦ -(TrivialLieModule.equiv R L A).symm (χ ⟨l - s (H.mkQ l), hmem l⟩)
        map_add' := fun l₁ l₂ ↦ by
          apply (TrivialLieModule.equiv R L A).injective
          simp only [map_neg, LinearEquiv.apply_symm_apply, map_add]
          rw [← neg_add]
          refine congrArg Neg.neg ((congrArg χ (Subtype.ext ?_)).trans (map_add χ _ _))
          simp only [LieSubmodule.coe_add]
          abel
        map_smul' := fun r l ↦ by
          apply (TrivialLieModule.equiv R L A).injective
          simp only [map_neg, LinearEquiv.apply_symm_apply, RingHom.id_apply, map_smul, smul_neg]
          refine congrArg Neg.neg ((congrArg χ (Subtype.ext ?_)).trans (map_smul χ _ _))
          simp only [LieSubmodule.coe_smul, smul_sub] }
    refine ⟨f, Subtype.ext <| Subtype.ext <| LinearMap.ext fun l₁ ↦ LinearMap.ext fun l₂ ↦ ?_⟩
    apply (TrivialLieModule.equiv R L A).injective
    simp only [twoCochain_val_apply]
    rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, coe_twoCocycleMap, twoCochainMap_apply_apply]
    simp only [f, LinearMap.coe_mk, AddHom.coe_mk, neg_neg, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, centralTransgressionCocycle_apply]
    have hbr : ⁅l₁, l₂⁆ = ⁅s (H.mkQ l₁), s (H.mkQ l₂)⁆ := by
      have hz1 : l₁ - s (H.mkQ l₁) ∈ LieAlgebra.center R L := hH (hmem l₁)
      have hz2 : l₂ - s (H.mkQ l₂) ∈ LieAlgebra.center R L := hH (hmem l₂)
      have hc1 : ⁅l₁ - s (H.mkQ l₁), l₂⁆ = 0 := by
        rw [← lie_skew, (LieModule.mem_maxTrivSubmodule R L L _).mp hz1 l₂, neg_zero]
      have hc2 : ⁅s (H.mkQ l₁), l₂ - s (H.mkQ l₂)⁆ = 0 :=
        (LieModule.mem_maxTrivSubmodule R L L _).mp hz2 _
      rw [sub_lie, sub_eq_zero] at hc1
      rw [lie_sub, sub_eq_zero] at hc2
      exact hc1.trans hc2
    refine congrArg χ (Subtype.ext ?_)
    change ⁅l₁, l₂⁆ - s (H.mkQ ⁅l₁, l₂⁆) = ⁅s (H.mkQ l₁), s (H.mkQ l₂)⁆ - s ⁅H.mkQ l₁, H.mkQ l₂⁆
    rw [LieHom.map_lie H.mkQ, hbr]
  · rw [centralInf_mk, secondCohomologyMk_eq_zero_iff]
    rintro ⟨f, hf⟩
    let σ : L →ₗ[R] A := (TrivialLieModule.equiv R L A).toLinearMap.comp f
    let χ : H →ₗ⁅R⁆ A :=
      { toFun := fun h ↦ -σ h.val
        map_add' := fun h₁ h₂ ↦ by simp only [LieSubmodule.coe_add, map_add]; abel
        map_smul' := fun r h ↦ by simp [map_smul]
        map_lie' := fun {h₁ h₂} ↦ by
          rw [trivial_lie_zero A A]
          have h12 : ⁅h₁, h₂⁆ = 0 := by
            apply Subtype.ext
            exact (LieModule.mem_maxTrivSubmodule R L L h₂.val).mp (hH h₂.property) h₁.val
          rw [h12, LieSubmodule.coe_zero, map_zero, neg_zero] }
    refine ⟨χ, ?_⟩
    change secondCohomologyMk R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A)
      (centralTransgressionCocycle H hH s hs' χ) = _
    rw [secondCohomologyMk_eq_iff]
    let g : oneCochain R (L ⧸ H) (TrivialLieModule R (L ⧸ H) A) :=
      (TrivialLieModule.equiv R (L ⧸ H) A).symm.toLinearMap.comp (σ.comp s)
    refine ⟨-g, Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
    apply (TrivialLieModule.equiv R (L ⧸ H) A).injective
    change (TrivialLieModule.equiv R (L ⧸ H) A)
        ((centralTransgressionCocycle H hH s hs' χ).val x y - c.val x y) =
      (TrivialLieModule.equiv R (L ⧸ H) A) ((d₁₂Cocycle R (L ⧸ H) _ (-g)).val x y)
    rw [map_sub, centralTransgressionCocycle_apply, coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial,
      LinearMap.neg_apply, map_neg, map_neg, neg_neg]
    have hxy := congrArg (fun d : twoCocycle R L (TrivialLieModule R L A) ↦
      TrivialLieModule.equiv R L A (d.val (s x) (s y))) hf
    rw [coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial, coe_twoCocycleMap, twoCochainMap_apply_apply,
      LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply, hs' x, hs'
          y] at hxy
    have hcxy : (TrivialLieModule.equiv R (L ⧸ H) A) (c.val x y) = -σ ⁅s x, s y⁆ := by
      simpa [σ] using hxy.symm
    simp only [χ, g, LieHom.coe_mk, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
    rw [hcxy, map_sub]
    abel

end Transgression

end CentralCohomologyMaps

section BattenFreeAndStem

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]

/-- The central ideal `RBar = R.map N.mkQ` inside `F ⧸ [⊤, R]` is central. -/
theorem freeQuotient_ker_le_center {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L) :
    π.ker.map (⁅(⊤ : LieIdeal K (FreeLieAlgebra K X)), π.ker⁆).mkQ ≤
      LieAlgebra.center K
        (FreeLieAlgebra K X ⧸ ⁅(⊤ : LieIdeal K (FreeLieAlgebra K X)), π.ker⁆) := by
  intro q hq
  obtain ⟨⟨r, hr⟩, rfl⟩ :=
    LieIdeal.mem_map_of_surjective
      (⁅(⊤ : LieIdeal K (FreeLieAlgebra K X)), π.ker⁆).surjective_mkQ hq
  rw [LieModule.mem_maxTrivSubmodule]
  intro u
  obtain ⟨f, rfl⟩ := (⁅(⊤ : LieIdeal K (FreeLieAlgebra K X)), π.ker⁆).surjective_mkQ u
  change (⁅(⊤ : LieIdeal K (FreeLieAlgebra K X)), π.ker⁆).mkQ ⁅f, r⁆ = 0
  rw [LieIdeal.mkQ_eq_zero]
  exact LieSubmodule.lie_mem_lie (LieSubmodule.mem_top f) hr

private theorem exists_freeQuotient_lift {X : Type*} (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (N : LieIdeal K (FreeLieAlgebra K X))
    (hN : N = ⁅(⊤ : LieIdeal K (FreeLieAlgebra K X)), π.ker⁆)
    (RBar : LieIdeal K (FreeLieAlgebra K X ⧸ N)) (hRBar_eq : RBar = π.ker.map N.mkQ)
    {E : Type*} [LieRing E] [LieAlgebra K E]
    (p : E →ₗ⁅K⁆ ((FreeLieAlgebra K X ⧸ N) ⧸ RBar)) (hp : p.IsCentralExtension) :
    ∃ φ : (FreeLieAlgebra K X ⧸ N) →ₗ⁅K⁆ E, p.comp φ = RBar.mkQ := by
  classical
  let φ₀ : FreeLieAlgebra K X →ₗ⁅K⁆ E :=
    FreeLieAlgebra.lift K fun x ↦
      Function.surjInv hp.surjective (RBar.mkQ (N.mkQ (FreeLieAlgebra.of K x)))
  have hcomp : p.comp φ₀ = RBar.mkQ.comp N.mkQ := by
    apply FreeLieAlgebra.hom_ext
    intro x
    simp only [LieHom.comp_apply, φ₀, FreeLieAlgebra.lift_of_apply]
    exact Function.surjInv_eq hp.surjective _
  have hN_ker : N ≤ φ₀.ker := by
    rw [hN, LieSubmodule.lie_le_iff]
    intro f _ r hr
    rw [LieHom.mem_ker, φ₀.map_lie]
    have hrp : φ₀ r ∈ p.ker := by
      rw [LieHom.mem_ker, ← LieHom.comp_apply, hcomp, LieHom.comp_apply]
      have hnr : N.mkQ r ∈ RBar := hRBar_eq ▸ LieIdeal.mem_map hr
      exact (LieIdeal.mkQ_eq_zero RBar).mpr hnr
    exact (LieModule.mem_maxTrivSubmodule K E E _).mp (hp.ker_le_center hrp) (φ₀ f)
  refine ⟨N.liftQ φ₀ hN_ker, N.lieHom_qext fun f ↦ ?_⟩
  change p ((N.liftQ φ₀ hN_ker) (N.mkQ f)) = RBar.mkQ (N.mkQ f)
  conv_lhs => rw [LieIdeal.mkQ_apply, LieIdeal.liftQ_apply]
  exact LieHom.congr_fun hcomp f

private theorem cocycle_mem_range_centralTransgression_of_lift
    {FBar : Type*} [LieRing FBar] [LieAlgebra K FBar]
    (RBar : LieIdeal K FBar) (hRBar : RBar ≤ LieAlgebra.center K FBar)
    (s : (FBar ⧸ RBar) →ₗ[K] FBar) (hs' : Function.LeftInverse RBar.mkQ s)
    (A : Type*) [LieRing A] [LieAlgebra K A] [IsLieAbelian A]
    (c : twoCocycle K (FBar ⧸ RBar) (TrivialLieModule K (FBar ⧸ RBar) A))
    (φ : FBar →ₗ⁅K⁆ LieAlgebra.ofTwoCocycle c)
    (hpφ : (LieAlgebra.ofTwoCocycle.proj c).comp φ = RBar.mkQ) :
    ∃ χ : RBar →ₗ⁅K⁆ A,
      centralTransgressionOfSection RBar hRBar s hs' A χ =
        secondCohomologyMk K (FBar ⧸ RBar) (TrivialLieModule K (FBar ⧸ RBar) A) c := by
  let eA := TrivialLieModule.equiv K (FBar ⧸ RBar) A
  let χ : RBar →ₗ⁅K⁆ A :=
    { toFun := fun r ↦ eA ((LieAlgebra.ofProd c).symm (φ r.val)).2
      map_add' := fun r₁ r₂ ↦ by simp [map_add]
      map_smul' := fun c' r ↦ by simp [map_smul]
      map_lie' := fun {r₁ r₂} ↦ by
        rw [trivial_lie_zero A A]
        have hr12 : ⁅r₁, r₂⁆ = 0 := by
          apply Subtype.ext
          exact (LieModule.mem_maxTrivSubmodule K _ _ r₂.val).mp (hRBar r₂.property) r₁.val
        rw [hr12, LieSubmodule.coe_zero, map_zero, LieAlgebra.of_symm_zero, Prod.snd_zero,
          map_zero] }
  refine ⟨χ, ?_⟩
  change secondCohomologyMk K (FBar ⧸ RBar) (TrivialLieModule K (FBar ⧸ RBar) A)
    (centralTransgressionCocycle RBar hRBar s hs' χ) = _
  rw [secondCohomologyMk_eq_iff]
  let g : oneCochain K (FBar ⧸ RBar) (TrivialLieModule K (FBar ⧸ RBar) A) :=
    { toFun := fun x ↦ ((LieAlgebra.ofProd c).symm (φ (s x))).2
      map_add' := fun x₁ x₂ ↦ by simp [map_add]
      map_smul' := fun r x ↦ by simp [map_smul] }
  refine ⟨g, Subtype.ext <| Subtype.ext <| LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_⟩
  apply eA.injective
  change eA ((centralTransgressionCocycle RBar hRBar s hs' χ).val x y - c.val x y) =
    eA ((d₁₂Cocycle K (FBar ⧸ RBar) (TrivialLieModule K (FBar ⧸ RBar) A) g).val x y)
  rw [map_sub, centralTransgressionCocycle_apply, coe_d₁₂Cocycle, d₁₂_apply_apply_ofTrivial,
    map_neg]
  have hfst (z : FBar ⧸ RBar) : ((LieAlgebra.ofProd c).symm (φ (s z))).1 = z := by
    rw [← LieAlgebra.ofTwoCocycle.proj_apply c, ← LieHom.comp_apply, hpφ, hs' z]
  have hbr : ((LieAlgebra.ofProd c).symm ⁅φ (s x), φ (s y)⁆).2 = c.val x y := by
    simp only [LieAlgebra.bracket_ofTwoCocycle, Equiv.symm_apply_apply, hfst]
    rw [trivial_lie_zero, trivial_lie_zero, sub_zero, add_zero]
    rfl
  have hχ_lhs : χ ⟨⁅s x, s y⁆ - s ⁅x, y⁆, section_bracket_sub_mem RBar hs' x y⟩ =
      eA (c.val x y) - eA (g ⁅x, y⁆) := by
    change eA ((LieAlgebra.ofProd c).symm (φ (⁅s x, s y⁆ - s ⁅x, y⁆))).2 = _
    rw [map_sub, φ.map_lie, ← LieAlgebra.coe_ofProdLinearEquiv_symm c, map_sub,
      LieAlgebra.coe_ofProdLinearEquiv_symm, Prod.snd_sub, hbr, map_sub]
    rfl
  rw [hχ_lhs]
  abel

private theorem centralTransgression_surjective_of_lift
    {FBar : Type*} [LieRing FBar] [LieAlgebra K FBar]
    (RBar : LieIdeal K FBar) (hRBar : RBar ≤ LieAlgebra.center K FBar)
    (A : Type*) [LieRing A] [LieAlgebra K A] [IsLieAbelian A]
    (hlift : ∀ (c : twoCocycle K (FBar ⧸ RBar) (TrivialLieModule K (FBar ⧸ RBar) A)),
      ∃ φ : FBar →ₗ⁅K⁆ LieAlgebra.ofTwoCocycle c,
        (LieAlgebra.ofTwoCocycle.proj c).comp φ = RBar.mkQ) :
    Function.Surjective (centralTransgression RBar hRBar A) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property RBar.mkQ.toLinearMap LinearMap.id
    RBar.surjective_mkQ
  have hs' : Function.LeftInverse RBar.mkQ s := fun x ↦ LinearMap.congr_fun hs x
  rw [centralTransgression_eq_of_section RBar hRBar s hs' A]
  intro q
  obtain ⟨c, rfl⟩ := secondCohomologyMk_surjective K (FBar ⧸ RBar)
    (TrivialLieModule K (FBar ⧸ RBar) A) q
  obtain ⟨φ, hpφ⟩ := hlift c
  exact cocycle_mem_range_centralTransgression_of_lift RBar hRBar s hs' A c φ hpφ

/-- **Batten's free-presentation transgression surjectivity**:
for any presentation `π : FreeLieAlgebra K X →ₗ⁅K⁆ L`, the transgression map from
`RBar = π.ker / [F, π.ker]` to `H²((F / [F, π.ker]) ⧸ RBar, A)` is surjective for every
abelian Lie algebra `A`. -/
theorem centralTransgression_freeQuotient_surjective {X : Type*}
    (π : FreeLieAlgebra K X →ₗ⁅K⁆ L)
    (A : Type*) [LieRing A] [LieAlgebra K A] [IsLieAbelian A] :
    Function.Surjective
      (centralTransgression
        (π.ker.map (⁅(⊤ : LieIdeal K (FreeLieAlgebra K X)), π.ker⁆).mkQ)
        (freeQuotient_ker_le_center π) A) :=
  centralTransgression_surjective_of_lift _ (freeQuotient_ker_le_center π) A fun c ↦
    exists_freeQuotient_lift π _ rfl _ rfl (LieAlgebra.ofTwoCocycle.proj c)
      (LieHom.isCentralExtension_ofTwoCocycle_proj c)

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Batten's stem-cover transgression bijectivity**:
for a finite-dimensional Lie algebra `L` over a field `K`, any stem cover `(E, A)` with
`A ≤ center K E ⊓ derivedSeries K E 1`, `A ≃ₗ[K] H²(L, K)`, and `E ⧸ A ≃ₗ⁅K⁆ L` has a
bijective transgression map `centralTransgression A hAZ K`. -/
theorem centralTransgression_bijective_of_stemCover [FiniteDimensional K L]
    {E : Type*} [LieRing E] [LieAlgebra K E] (A : LieIdeal K E)
    (hAZ : A ≤ LieAlgebra.center K E) (hAD : A ≤ LieAlgebra.derivedSeries K E 1)
    (hIso : Nonempty (A ≃ₗ[K] secondCohomology K L (TrivialLieModule K L K)))
    (e : (E ⧸ A) ≃ₗ⁅K⁆ L) :
    Function.Bijective (centralTransgression A hAZ K) := by
  let _ : IsLieAbelian A := LieAlgebra.abelian_of_le_center K E A hAZ
  have hinj : Function.Injective (centralTransgression A hAZ K) := by
    rw [← LinearMap.ker_eq_bot, ← LieHom.range_centralRes_eq_ker_centralTransgression,
      eq_bot_iff]
    rintro χ ⟨f, rfl⟩
    rw [Submodule.mem_bot]
    ext ⟨a, ha⟩
    exact LieAlgebra.derivedSeries_one_le_ker f (hAD ha)
  have _ : FiniteDimensional K (E ⧸ A) := Module.Finite.equiv e.symm.toLinearEquiv
  have _ : FiniteDimensional K (TrivialLieModule K L K) :=
    Module.Finite.equiv (TrivialLieModule.equiv K L K).symm
  have _ : FiniteDimensional K (TrivialLieModule K (E ⧸ A) K) :=
    Module.Finite.equiv (TrivialLieModule.equiv K (E ⧸ A) K).symm
  have _ : FiniteDimensional K A :=
    hIso.elim fun iso ↦ Module.Finite.equiv iso.symm
  let eHom : (A →ₗ⁅K⁆ K) ≃ₗ[K] Module.Dual K A :=
    { toFun := fun f ↦ f.toLinearMap
      map_add' := fun _ _ ↦ by ext; rfl
      map_smul' := fun _ _ ↦ by ext; rfl
      invFun := fun f ↦ { f with map_lie' := by simp [trivial_lie_zero] }
      left_inv := fun _ ↦ by ext; rfl
      right_inv := fun _ ↦ by ext; rfl }
  have _ : FiniteDimensional K (A →ₗ⁅K⁆ K) := Module.Finite.equiv eHom.symm
  let eH2 : secondCohomology K (E ⧸ A) (TrivialLieModule K (E ⧸ A) K) ≃ₗ[K]
      secondCohomology K L (TrivialLieModule K L K) :=
    secondCohomologyEquiv
      ((TrivialLieModule.equiv K (E ⧸ A) K).trans (TrivialLieModule.equiv K L K).symm)
      e.symm
  have hdim : Module.finrank K (A →ₗ⁅K⁆ K) =
      Module.finrank K (secondCohomology K (E ⧸ A) (TrivialLieModule K (E ⧸ A) K)) := by
    rw [eHom.finrank_eq, Subspace.dual_finrank_eq, eH2.finrank_eq, hIso.some.finrank_eq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hinj⟩

end BattenFreeAndStem

end LieModule.Cohomology

/-! ### Concrete Witness on `TauCeti.heisenberg ℚ` -/

namespace LieAlgebra

open LieModule.Cohomology TauCeti

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem centralInf_eq_zero_of_transgression_surjective {K L : Type*} [Field K]
    [LieRing L] [LieAlgebra K L] (H : LieIdeal K L) (hH : H ≤ center K L)
    (A : Type*) [LieRing A] [LieAlgebra K A] [IsLieAbelian A]
    (hsurj : Function.Surjective (centralTransgression H hH A)) :
    centralInf H A = 0 := by
  rw [← LinearMap.ker_eq_top,
    ← range_centralTransgression_eq_ker_centralInf H hH A,
    LinearMap.range_eq_top]
  exact hsurj

private noncomputable def quotEquivOfIdealEq {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L]
    (I J : LieIdeal K L) (hIJ : I = J) : (L ⧸ I) ≃ₗ⁅K⁆ (L ⧸ J) where
  toLieHom := I.liftQ J.mkQ (by rw [hIJ, LieIdeal.mkQ_ker])
  invFun := J.liftQ I.mkQ (by rw [← hIJ, LieIdeal.mkQ_ker])
  left_inv q := by
    obtain ⟨x, rfl⟩ := I.surjective_mkQ q
    simp [LieIdeal.mkQ_apply]
  right_inv q := by
    obtain ⟨x, rfl⟩ := J.surjective_mkQ q
    simp [LieIdeal.mkQ_apply]

/-- For the 3-dimensional Heisenberg Lie algebra `TauCeti.heisenberg ℚ`, the transgression map
from `center ℚ (heisenberg ℚ)` to `H²(heisenberg ℚ ⧸ center ℚ (heisenberg ℚ), ℚ)` is
bijective. -/
theorem centralTransgression_heisenberg_center_bijective :
    Function.Bijective
      (centralTransgression (center ℚ (heisenberg ℚ)) le_rfl ℚ) := by
  have hZD : center ℚ (heisenberg ℚ) = derivedSeries ℚ (heisenberg ℚ) 1 := by
    rw [← LieSubmodule.toSubmodule_inj, center_heisenberg_toSubmodule_eq_span_heisenbergZ,
      ← lowerCentralSeries_heisenberg_one_toSubmodule_eq_span_heisenbergZ]
    rfl
  let eQuot : (heisenberg ℚ ⧸ center ℚ (heisenberg ℚ)) ≃ₗ⁅ℚ⁆ (ℚ × ℚ) :=
    (quotEquivOfIdealEq _ _ hZD).trans (heisenbergAbelianizationEquiv ℚ)
  have _ : FiniteDimensional ℚ (TrivialLieModule ℚ (ℚ × ℚ) ℚ) :=
    Module.Finite.equiv (TrivialLieModule.equiv ℚ (ℚ × ℚ) ℚ).symm
  have hZdim : Module.finrank ℚ (center ℚ (heisenberg ℚ)) = 1 := by
    change Module.finrank ℚ (center ℚ (heisenberg ℚ)).toSubmodule = 1
    rw [center_heisenberg_toSubmodule_eq_span_heisenbergZ,
      finrank_span_singleton (heisenbergZ_ne_zero (R := ℚ))]
  have hH2dim : Module.finrank ℚ
      (secondCohomology ℚ (ℚ × ℚ) (TrivialLieModule ℚ (ℚ × ℚ) ℚ)) = 1 := by
    rw [(secondCohomologyDualEquivSecondHomology ℚ (ℚ × ℚ)).finrank_eq,
      (secondHomologyProdEquiv ℚ).finrank_eq, Module.finrank_self]
  let bZ := Module.Free.chooseBasis ℚ (center ℚ (heisenberg ℚ))
  let bH := Module.Free.chooseBasis ℚ
    (secondCohomology ℚ (ℚ × ℚ) (TrivialLieModule ℚ (ℚ × ℚ) ℚ))
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℚ
      (center ℚ (heisenberg ℚ))) =
      Fintype.card (Module.Free.ChooseBasisIndex ℚ
        (secondCohomology ℚ (ℚ × ℚ) (TrivialLieModule ℚ (ℚ × ℚ) ℚ))) := by
    rw [← Module.finrank_eq_card_basis bZ, ← Module.finrank_eq_card_basis bH, hZdim, hH2dim]
  let hIso : center ℚ (heisenberg ℚ) ≃ₗ[ℚ]
      secondCohomology ℚ (ℚ × ℚ) (TrivialLieModule ℚ (ℚ × ℚ) ℚ) :=
    bZ.equiv bH (Fintype.equivOfCardEq hcard)
  exact centralTransgression_bijective_of_stemCover
    (center ℚ (heisenberg ℚ)) le_rfl hZD.le ⟨hIso⟩ eQuot

/-- Consequently, the inflation map
`H²(heisenberg ℚ ⧸ center ℚ (heisenberg ℚ), ℚ) → H²(heisenberg ℚ, ℚ)` is identically zero. -/
theorem centralInf_heisenberg_center_eq_zero :
    centralInf (center ℚ (heisenberg ℚ)) ℚ = 0 :=
  centralInf_eq_zero_of_transgression_surjective _ le_rfl ℚ
    centralTransgression_heisenberg_center_bijective.2

end LieAlgebra

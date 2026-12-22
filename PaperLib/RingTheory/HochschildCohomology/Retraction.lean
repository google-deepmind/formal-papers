module

public import PaperLib.RingTheory.HochschildCohomology.Cohomology
public import PaperLib.RingTheory.HochschildCohomology.NilpotenceIdeal
public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Cohomology

/-!
# Hochschild Cohomology Functoriality Along Split Projections

This module develops cochain-level and cohomology-level functoriality of Hochschild cohomology
along split `R`-algebra retractions `(p : Γ →ₐ[R] Λ, ι : Λ →ₐ[R] Γ)` satisfying `p ∘ ι = id`,
showing that pullback-pushforward induces a differential graded algebra homomorphism on cochains,
a graded algebra homomorphism on Hochschild cohomology, and a graded homomorphism modulo the
homogeneous nilpotence ideal (as well as graded algebra equivalences from algebra equivalences).

## Main definitions

* `RingTheory.HochschildCochain.retractMap`: cochain retraction `HochschildCochain R Γ n →ₗ[R]
  HochschildCochain R Λ n` along `(p, ι)`.
* `RingTheory.cochainRetractComplexHom`: the differential graded algebra morphism
  `HochschildComplex R Γ → HochschildComplex R Λ` induced by a retraction `p ∘ ι = id`.
* `RingTheory.cohomologyRetractHom`, `RingTheory.cohomologyRetractDegHom`,
  `RingTheory.cohomologyRetractModNilHom`: induced maps on graded Hochschild cohomology, degree-`n`
  cohomology modules, and cohomology modulo the homogeneous nilpotence ideal.
* `RingTheory.cohomologyAlgEquivOfAlgEquiv`: graded algebra equivalence on Hochschild cohomology
  induced by an `R`-algebra equivalence.

## Main results

* `RingTheory.HochschildCochain.retractMap_cupProduct`,
  `RingTheory.HochschildCochain.retractMap_coboundary`: compatibility of cochain retraction with
  the cup product and coboundary.
* `RingTheory.cohomologyRetractHom_mkDeg`, `RingTheory.cohomologyRetractDegHom_mk`: action of
  cohomology retraction on cocycle classes.
* `RingTheory.cohomologyRetractModNilHom_surjective`,
  `RingTheory.not_finiteType_modHomogeneousNilpotent_of_cohomologyRetract_surjective`: transfer of
  surjectivity and non-finite-generation modulo homogeneous nilpotents.

## References

* I. Assem, M. A. Gatica, R. Schiffler, and R. Taillefer, *Hochschild cohomology of relation
  extension algebras*, J. Pure Appl. Algebra 220 (2016), no. 7, 2471--2499.
* Kai Wang, Guodong Zhou, *A Symmetric Counterexample to the Snashall--Solberg Conjecture*,
  arXiv:2608.17706 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace RingTheory

open scoped GradedAlgebra

section RetractionCochain

namespace HochschildCochain

section Semiring

variable {R Λ Γ : Type*} [CommSemiring R] [Semiring Λ] [Semiring Γ]
  [Algebra R Λ] [Algebra R Γ]

/-- Given `R`-algebra homomorphisms `p : Γ →ₐ[R] Λ` and `ι : Λ →ₐ[R] Γ`, pull back and push
forward a Hochschild `n`-cochain on `Γ` to an `n`-cochain on `Λ` via `a ↦ p (f (fun i ↦ ι (a i)))`.
-/
def retractMap (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) (n : ℕ) :
    HochschildCochain R Γ n →ₗ[R] HochschildCochain R Λ n where
  toFun f :=
    ⟨p.toLinearMap.compMultilinearMap
      (f.toMultilinearMap.compLinearMap fun _ ↦ ι.toLinearMap)⟩
  map_add' f g := by ext a; simp
  map_smul' r f := by ext a; simp

/-- Definitional unfolding of `HochschildCochain.retractMap`. -/
theorem retractMap_def (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) (n : ℕ) (f : HochschildCochain R Γ n) :
    retractMap p ι n f =
      ⟨p.toLinearMap.compMultilinearMap
        (f.toMultilinearMap.compLinearMap fun _ ↦ ι.toLinearMap)⟩ := by
  rfl

@[simp]
theorem retractMap_apply (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) (n : ℕ) (f : HochschildCochain R Γ n)
    (a : Fin n → Λ) : retractMap p ι n f a = p (f (fun i ↦ ι (a i))) := by
  rfl

/-- At degree `0`, `retractMap` sends `f` to the constant `p (f 0)`. -/
theorem retractMap_zero_apply (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) (f : HochschildCochain R Γ 0)
    (a : Fin 0 → Λ) : retractMap p ι 0 f a = p (f 0) := by
  rw [retractMap_apply]
  exact congrArg (fun u ↦ p (f u)) (Subsingleton.elim _ _)

@[simp]
theorem retractMap_constOfIsEmpty (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) (x : Γ) :
    retractMap p ι 0 (constOfIsEmpty R Γ x) = constOfIsEmpty R Λ (p x) := by
  ext a
  simp

@[simp]
theorem retractMap_one (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) :
    retractMap p ι 0 (one : HochschildCochain R Γ 0) = (one : HochschildCochain R Λ 0) := by
  ext a
  simp

@[simp]
theorem retractMap_id_apply (n : ℕ) (f : HochschildCochain R Λ n) :
    retractMap (AlgHom.id R Λ) (AlgHom.id R Λ) n f = f := by
  ext a
  simp

/-- `retractMap` for identity algebra maps is the identity linear map. -/
theorem retractMap_id (n : ℕ) :
    retractMap (AlgHom.id R Λ) (AlgHom.id R Λ) n = LinearMap.id :=
  LinearMap.ext (retractMap_id_apply n)

/-- `retractMap` respects composition of pairs of algebra homomorphisms. -/
theorem retractMap_comp {Δ : Type*} [Semiring Δ] [Algebra R Δ]
    (p₂ : Δ →ₐ[R] Γ) (ι₂ : Γ →ₐ[R] Δ) (p₁ : Γ →ₐ[R] Λ) (ι₁ : Λ →ₐ[R] Γ) (n : ℕ) :
    retractMap (p₁.comp p₂) (ι₂.comp ι₁) n = (retractMap p₁ ι₁ n).comp (retractMap p₂ ι₂ n) := by
  ext f a
  simp

end Semiring

section Ring

variable {R Λ Γ : Type*} [CommSemiring R] [Ring Λ] [Ring Γ] [Algebra R Λ] [Algebra R Γ]

@[simp]
theorem retractMap_cupProduct (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) {m n : ℕ}
    (f : HochschildCochain R Γ m) (g : HochschildCochain R Γ n) :
    retractMap p ι (m + n) (f.cupProduct g) =
      (retractMap p ι m f).cupProduct (retractMap p ι n g) := by
  ext a
  simp only [retractMap_apply, cupProduct_apply, map_zsmul, map_mul]
  rfl

end Ring

end HochschildCochain

section Coboundary

variable {R Λ Γ : Type*} [CommRing R] [Ring Λ] [Ring Γ] [Algebra R Λ] [Algebra R Γ]

@[simp]
theorem HochschildCochain.retractMap_coboundary (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (n : ℕ) (f : HochschildCochain R Γ n) :
    hochschildCoboundaryDeg R Λ n (HochschildCochain.retractMap p ι n f) =
      HochschildCochain.retractMap p ι (n + 1) (hochschildCoboundaryDeg R Γ n f) := by
  have hpi : ∀ x : Λ, p (ι x) = x := AlgHom.congr_fun hpι
  ext a
  simp only [hochschildCoboundaryDeg_apply, HochschildCochain.retractMap_apply,
    map_add, map_zsmul, map_mul, map_sum, hpi]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  exact congrArg f (Fin.comp_contractNth (· * ·) (· * ·) (map_mul ι) j.castSucc a)

/-- `retractMap` sends degree-`n` cocycles on `Γ` to degree-`n` cocycles on `Λ`. -/
theorem hochschildCoboundaryDeg_retractMap_eq_zero (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) {n : ℕ} {f : HochschildCochain R Γ n}
    (hf : hochschildCoboundaryDeg R Γ n f = 0) :
    hochschildCoboundaryDeg R Λ n (HochschildCochain.retractMap p ι n f) = 0 := by
  rw [HochschildCochain.retractMap_coboundary p ι hpι, hf, map_zero]

end Coboundary

end RetractionCochain

section RetractionComplex

variable {R Λ Γ : Type*} [CommRing R] [Ring Λ] [Ring Γ] [Algebra R Λ] [Algebra R Γ]

private lemma finite_support_coeff (x : HochschildComplex R Γ) :
    {n : ℕ | HochschildComplex.coeff R Γ n x ≠ 0}.Finite := by
  induction x using HochschildComplex.induction_on with
  | zero => simp
  | of m f =>
    refine (Set.finite_singleton m).subset fun n hn ↦ ?_
    by_contra hnm
    exact hn (HochschildComplex.coeff_of_ne (Ne.symm hnm) f)
  | add x y hx hy =>
    refine (hx.union hy).subset fun n hn ↦ ?_
    by_contra hxy
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hxy
    exact hn (by rw [map_add, hxy.1, hxy.2, add_zero])

private lemma finite_support_retractSummand (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (x : HochschildComplex R Γ) :
    (Function.support fun n : ℕ ↦
      HochschildComplex.of R Λ n
        (HochschildCochain.retractMap p ι n (HochschildComplex.coeff R Γ n x))).Finite := by
  refine (finite_support_coeff x).subset fun n hn ↦ ?_
  intro h0
  apply hn
  dsimp only
  rw [h0, map_zero, map_zero]

private noncomputable def retractComplexLinearMap (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) :
    HochschildComplex R Γ →ₗ[R] HochschildComplex R Λ where
  toFun x := ∑ᶠ n : ℕ,
    HochschildComplex.of R Λ n
      (HochschildCochain.retractMap p ι n (HochschildComplex.coeff R Γ n x))
  map_add' x y := by
    have hadd : (fun n : ℕ ↦
        HochschildComplex.of R Λ n
          (HochschildCochain.retractMap p ι n (HochschildComplex.coeff R Γ n (x + y)))) =
        fun n ↦
          HochschildComplex.of R Λ n
            (HochschildCochain.retractMap p ι n (HochschildComplex.coeff R Γ n x)) +
          HochschildComplex.of R Λ n
            (HochschildCochain.retractMap p ι n (HochschildComplex.coeff R Γ n y)) := by
      funext n
      simp only [map_add]
    rw [hadd]
    exact finsum_add_distrib (finite_support_retractSummand p ι x)
      (finite_support_retractSummand p ι y)
  map_smul' r x := by
    have hsmul : (fun n : ℕ ↦
        HochschildComplex.of R Λ n
          (HochschildCochain.retractMap p ι n (HochschildComplex.coeff R Γ n (r • x)))) =
        fun n ↦ r • HochschildComplex.of R Λ n
          (HochschildCochain.retractMap p ι n (HochschildComplex.coeff R Γ n x)) := by
      funext n
      simp only [map_smul]
    rw [hsmul, RingHom.id_apply]
    exact (smul_finsum' r (finite_support_retractSummand p ι x)).symm

private theorem retractComplexLinearMap_of (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) (n : ℕ)
    (f : HochschildCochain R Γ n) :
    retractComplexLinearMap p ι (HochschildComplex.of R Γ n f) =
      HochschildComplex.of R Λ n (HochschildCochain.retractMap p ι n f) := by
  change (∑ᶠ m : ℕ, HochschildComplex.of R Λ m
    (HochschildCochain.retractMap p ι m
      (HochschildComplex.coeff R Γ m (HochschildComplex.of R Γ n f)))) = _
  rw [finsum_eq_single _ n]
  · simp
  · intro m hm
    rw [HochschildComplex.coeff_of_ne hm.symm, map_zero, map_zero]

private theorem retractComplexLinearMap_mul (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (x y : HochschildComplex R Γ) :
    retractComplexLinearMap p ι (x * y) =
      retractComplexLinearMap p ι x * retractComplexLinearMap p ι y := by
  induction x using HochschildComplex.induction_on with
  | zero => simp
  | add x₁ x₂ hx₁ hx₂ => simp [add_mul, hx₁, hx₂]
  | of m f =>
    induction y using HochschildComplex.induction_on with
    | zero => simp
    | add y₁ y₂ hy₁ hy₂ => simp [mul_add, hy₁, hy₂]
    | of n g =>
      simp only [HochschildComplex.of_mul_of, retractComplexLinearMap_of,
        HochschildCochain.retractMap_cupProduct]

/-- **Cochain retraction DG-algebra homomorphism**: given algebra homomorphisms `p : Γ →ₐ[R] Λ`
and `ι : Λ →ₐ[R] Γ` with `p ∘ ι = id`, the induced cochain map on `HochschildComplex` is a
morphism of differential graded `R`-algebras. -/
noncomputable def cochainRetractComplexHom (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) :
    TauCeti.DGAlgHom (isDGAlgebra_hochschildComplex R Γ)
      (isDGAlgebra_hochschildComplex R Λ) where
  __ := AlgHom.ofLinearMap (retractComplexLinearMap p ι)
    (by rw [← HochschildComplex.of_zero_one, retractComplexLinearMap_of,
      HochschildCochain.retractMap_one, HochschildComplex.of_zero_one])
    (retractComplexLinearMap_mul p ι)
  commutes' r := by
    change retractComplexLinearMap p ι (algebraMap R (HochschildComplex R Γ) r) = _
    rw [HochschildComplex.algebraMap_apply, retractComplexLinearMap_of,
      HochschildCochain.retractMap_constOfIsEmpty, AlgHom.commutes,
      HochschildComplex.algebraMap_apply]
  map_mem := by
    intro q x hx
    cases q with
    | ofNat n =>
      obtain ⟨f, rfl⟩ := (mem_hochschildGrading_ofNat n).mp hx
      change retractComplexLinearMap p ι (HochschildComplex.of R Γ n f) ∈ _
      rw [retractComplexLinearMap_of]
      exact of_mem_hochschildGrading n (HochschildCochain.retractMap p ι n f)
    | negSucc k =>
      rw [hochschildGrading_negSucc, Submodule.mem_bot] at hx
      subst hx
      simp
  map_d' x := by
    induction x using HochschildComplex.induction_on with
    | zero => simp
    | add x y hx hy =>
      change hochschildDifferential R Λ
          (retractComplexLinearMap p ι (x + y)) =
        retractComplexLinearMap p ι (hochschildDifferential R Γ (x + y))
      change hochschildDifferential R Λ (retractComplexLinearMap p ι x) =
          retractComplexLinearMap p ι (hochschildDifferential R Γ x) at hx
      change hochschildDifferential R Λ (retractComplexLinearMap p ι y) =
          retractComplexLinearMap p ι (hochschildDifferential R Γ y) at hy
      simp only [map_add, hx, hy]
    | of n f =>
      change hochschildDifferential R Λ
          (retractComplexLinearMap p ι (HochschildComplex.of R Γ n f)) =
        retractComplexLinearMap p ι (hochschildDifferential R Γ (HochschildComplex.of R Γ n f))
      rw [retractComplexLinearMap_of, hochschildDifferential_of, hochschildDifferential_of,
        retractComplexLinearMap_of, HochschildCochain.retractMap_coboundary p ι hpι]

/-- Definitional unfolding of `cochainRetractComplexHom`. -/
theorem cochainRetractComplexHom_def (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (x : HochschildComplex R Γ) :
    cochainRetractComplexHom p ι hpι x =
      ∑ᶠ n : ℕ, HochschildComplex.of R Λ n
        (HochschildCochain.retractMap p ι n (HochschildComplex.coeff R Γ n x)) := by
  rfl

@[simp]
theorem cochainRetractComplexHom_of (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (n : ℕ) (f : HochschildCochain R Γ n) :
    cochainRetractComplexHom p ι hpι (HochschildComplex.of R Γ n f) =
      HochschildComplex.of R Λ n (HochschildCochain.retractMap p ι n f) :=
  retractComplexLinearMap_of p ι n f

@[simp]
theorem cochainRetractComplexHom_id :
    cochainRetractComplexHom (AlgHom.id R Λ) (AlgHom.id R Λ) (AlgHom.id_comp _) =
      TauCeti.DGAlgHom.id (isDGAlgebra_hochschildComplex R Λ) := by
  apply TauCeti.DGAlgHom.ext
  intro x
  induction x using HochschildComplex.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | of n f => simp

/-- Composition law for `cochainRetractComplexHom`. -/
theorem cochainRetractComplexHom_comp {Δ : Type*} [Ring Δ] [Algebra R Δ]
    (p₂ : Δ →ₐ[R] Γ) (ι₂ : Γ →ₐ[R] Δ) (hpι₂ : p₂.comp ι₂ = AlgHom.id R Γ)
    (p₁ : Γ →ₐ[R] Λ) (ι₁ : Λ →ₐ[R] Γ) (hpι₁ : p₁.comp ι₁ = AlgHom.id R Λ)
    (hpι₁₂ : (p₁.comp p₂).comp (ι₂.comp ι₁) = AlgHom.id R Λ) :
    cochainRetractComplexHom (p₁.comp p₂) (ι₂.comp ι₁) hpι₁₂ =
      (cochainRetractComplexHom p₁ ι₁ hpι₁).comp (cochainRetractComplexHom p₂ ι₂ hpι₂) := by
  apply TauCeti.DGAlgHom.ext
  intro x
  induction x using HochschildComplex.induction_on with
  | zero => simp
  | add x y hx hy => simp [map_add, hx, hy]
  | of n f => simp [HochschildCochain.retractMap_comp]

end RetractionComplex

section RetractionCohomology

variable {R Λ Γ : Type*} [CommRing R] [Ring Λ] [Ring Γ] [Algebra R Λ] [Algebra R Γ]

/-- **Cohomology retraction**: the graded `R`-algebra homomorphism on Hochschild cohomology induced
by an algebra retraction `(p : Γ →ₐ[R] Λ, ι : Λ →ₐ[R] Γ)` with `p ∘ ι = id`. -/
noncomputable def cohomologyRetractHom (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) :
    hochschildCohomologyGrading R Γ →ₐᵍ[R] hochschildCohomologyGrading R Λ :=
  (cochainRetractComplexHom p ι hpι).cohomologyMap

/-- Definitional unfolding of `cohomologyRetractHom`. -/
theorem cohomologyRetractHom_def (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) :
    cohomologyRetractHom p ι hpι = (cochainRetractComplexHom p ι hpι).cohomologyMap := by
  rfl

@[simp]
theorem cohomologyRetractHom_id :
    cohomologyRetractHom (AlgHom.id R Λ) (AlgHom.id R Λ) (AlgHom.id_comp _) =
      GradedAlgHom.id R (hochschildCohomologyGrading R Λ) := by
  rw [cohomologyRetractHom_def, cochainRetractComplexHom_id, TauCeti.DGAlgHom.cohomologyMap_id]

/-- Composition law for `cohomologyRetractHom`. -/
theorem cohomologyRetractHom_comp {Δ : Type*} [Ring Δ] [Algebra R Δ]
    (p₂ : Δ →ₐ[R] Γ) (ι₂ : Γ →ₐ[R] Δ) (hpι₂ : p₂.comp ι₂ = AlgHom.id R Γ)
    (p₁ : Γ →ₐ[R] Λ) (ι₁ : Λ →ₐ[R] Γ) (hpι₁ : p₁.comp ι₁ = AlgHom.id R Λ)
    (hpι₁₂ : (p₁.comp p₂).comp (ι₂.comp ι₁) = AlgHom.id R Λ) :
    cohomologyRetractHom (p₁.comp p₂) (ι₂.comp ι₁) hpι₁₂ =
      (cohomologyRetractHom p₁ ι₁ hpι₁).comp (cohomologyRetractHom p₂ ι₂ hpι₂) := by
  rw [cohomologyRetractHom_def, cochainRetractComplexHom_comp p₂ ι₂ hpι₂ p₁ ι₁ hpι₁ hpι₁₂,
    TauCeti.DGAlgHom.cohomologyMap_comp]
  rfl

@[simp]
theorem cohomologyRetractHom_mkDeg (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (n : ℕ) (f : HochschildCochain R Γ n)
    (hf : hochschildCoboundaryDeg R Γ n f = 0) :
    cohomologyRetractHom p ι hpι (HochschildCohomology.mkDeg n f hf) =
      HochschildCohomology.mkDeg n (HochschildCochain.retractMap p ι n f)
        (hochschildCoboundaryDeg_retractMap_eq_zero p ι hpι hf) := by
  rw [cohomologyRetractHom_def, HochschildCohomology.mkDeg_def, HochschildCohomology.mkDeg_def,
    TauCeti.DGAlgHom.cohomologyMap_mk]
  congr 1
  apply Subtype.ext
  rw [TauCeti.DGAlgHom.cyclesMap_apply_coe, cochainRetractComplexHom_of]

private lemma cohomologyRetractHom_eq_id_of (p ι : Λ →ₐ[R] Λ)
    (hp : p = AlgHom.id R Λ) (hι : ι = AlgHom.id R Λ) (hpι : p.comp ι = AlgHom.id R Λ) :
    cohomologyRetractHom p ι hpι = GradedAlgHom.id R (hochschildCohomologyGrading R Λ) := by
  subst hp
  subst hι
  exact cohomologyRetractHom_id

/-- Degree-`n` `R`-linear map `HHⁿ(Γ) →ₗ[R] HHⁿ(Λ)` induced by `cohomologyRetractHom`,
compatible with `HochschildCohomology.gradingEquivDeg`. -/
noncomputable def cohomologyRetractDegHom (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (n : ℕ) :
    HochschildCohomologyDeg R Γ n →ₗ[R] HochschildCohomologyDeg R Λ n :=
  let gr : hochschildCohomologyGrading R Γ (n : ℤ) →ₗ[R]
      hochschildCohomologyGrading R Λ (n : ℤ) :=
    { toFun := fun x ↦ ⟨cohomologyRetractHom p ι hpι x.val,
        (cohomologyRetractHom p ι hpι).map_mem x.property⟩
      map_add' := fun x y ↦ Subtype.ext (map_add _ x.val y.val)
      map_smul' := fun r x ↦ Subtype.ext (map_smul _ r x.val) }
  (HochschildCohomology.gradingEquivDeg R Λ n).toLinearMap ∘ₗ
    (gr ∘ₗ (HochschildCohomology.gradingEquivDeg R Γ n).symm.toLinearMap)

/-- Definitional unfolding of `cohomologyRetractDegHom`. -/
theorem cohomologyRetractDegHom_def (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (n : ℕ) (x : HochschildCohomologyDeg R Γ n) :
    cohomologyRetractDegHom p ι hpι n x =
      HochschildCohomology.gradingEquivDeg R Λ n
        ⟨cohomologyRetractHom p ι hpι
          ((HochschildCohomology.gradingEquivDeg R Γ n).symm x).val,
          (cohomologyRetractHom p ι hpι).map_mem
            ((HochschildCohomology.gradingEquivDeg R Γ n).symm x).property⟩ := by
  rfl

/-- `cohomologyRetractDegHom` intertwines `(gradingEquivDeg).symm` with `cohomologyRetractHom`. -/
theorem gradingEquivDeg_symm_cohomologyRetractDegHom (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (n : ℕ) (x : HochschildCohomologyDeg R Γ n) :
    ((HochschildCohomology.gradingEquivDeg R Λ n).symm
        (cohomologyRetractDegHom p ι hpι n x) : HochschildCohomology R Λ) =
      cohomologyRetractHom p ι hpι
        ((HochschildCohomology.gradingEquivDeg R Γ n).symm x).val := by
  rw [cohomologyRetractDegHom_def, LinearEquiv.symm_apply_apply]

/-- `cohomologyRetractDegHom` intertwines `gradingEquivDeg` with `cohomologyRetractHom`. -/
theorem cohomologyRetractDegHom_gradingEquivDeg (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (n : ℕ)
    (x : hochschildCohomologyGrading R Γ (n : ℤ)) :
    cohomologyRetractDegHom p ι hpι n (HochschildCohomology.gradingEquivDeg R Γ n x) =
      HochschildCohomology.gradingEquivDeg R Λ n
        ⟨cohomologyRetractHom p ι hpι x.val,
            (cohomologyRetractHom p ι hpι).map_mem x.property⟩ := by
  rw [cohomologyRetractDegHom_def]
  exact congrArg (HochschildCohomology.gradingEquivDeg R Λ n)
    (Subtype.ext (by simp))

@[simp]
theorem cohomologyRetractDegHom_id (n : ℕ) :
    cohomologyRetractDegHom (AlgHom.id R Λ) (AlgHom.id R Λ) (AlgHom.id_comp _) n =
      LinearMap.id := by
  refine LinearMap.ext fun x ↦ ?_
  rw [cohomologyRetractDegHom_def]
  simp

/-- Composition law for `cohomologyRetractDegHom`. -/
theorem cohomologyRetractDegHom_comp {Δ : Type*} [Ring Δ] [Algebra R Δ]
    (p₂ : Δ →ₐ[R] Γ) (ι₂ : Γ →ₐ[R] Δ) (hpι₂ : p₂.comp ι₂ = AlgHom.id R Γ)
    (p₁ : Γ →ₐ[R] Λ) (ι₁ : Λ →ₐ[R] Γ) (hpι₁ : p₁.comp ι₁ = AlgHom.id R Λ) (n : ℕ)
    (hpι₁₂ : (p₁.comp p₂).comp (ι₂.comp ι₁) = AlgHom.id R Λ) :
    cohomologyRetractDegHom (p₁.comp p₂) (ι₂.comp ι₁) hpι₁₂ n =
      (cohomologyRetractDegHom p₁ ι₁ hpι₁ n).comp (cohomologyRetractDegHom p₂ ι₂ hpι₂ n) := by
  refine LinearMap.ext fun x ↦ ?_
  rw [LinearMap.comp_apply, cohomologyRetractDegHom_def, cohomologyRetractDegHom_def,
    cohomologyRetractDegHom_def, LinearEquiv.symm_apply_apply]
  exact congrArg (HochschildCohomology.gradingEquivDeg R Λ n)
    (Subtype.ext (GradedAlgHom.congr_fun
      (cohomologyRetractHom_comp p₂ ι₂ hpι₂ p₁ ι₁ hpι₁ hpι₁₂) _))

@[simp]
theorem cohomologyRetractDegHom_mk (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (n : ℕ) (f : HochschildCochain R Γ n)
    (hf : hochschildCoboundaryDeg R Γ n f = 0) :
    cohomologyRetractDegHom p ι hpι n (Submodule.Quotient.mk ⟨f, hf⟩) =
      Submodule.Quotient.mk
        ⟨HochschildCochain.retractMap p ι n f,
          hochschildCoboundaryDeg_retractMap_eq_zero p ι hpι hf⟩ := by
  rw [cohomologyRetractDegHom_def]
  simp only [HochschildCohomology.gradingEquivDeg_symm_mk]
  have hmk :
      (⟨cohomologyRetractHom p ι hpι (HochschildCohomology.mkDeg n f hf),
          (cohomologyRetractHom p ι hpι).map_mem
            (HochschildCohomology.mkDeg_mem_grading n f hf)⟩ :
        hochschildCohomologyGrading R Λ (n : ℤ)) =
        ⟨HochschildCohomology.mkDeg n (HochschildCochain.retractMap p ι n f)
            (hochschildCoboundaryDeg_retractMap_eq_zero p ι hpι hf),
          HochschildCohomology.mkDeg_mem_grading n (HochschildCochain.retractMap p ι n f)
            (hochschildCoboundaryDeg_retractMap_eq_zero p ι hpι hf)⟩ :=
    Subtype.ext (cohomologyRetractHom_mkDeg p ι hpι n f hf)
  rw [hmk, HochschildCohomology.gradingEquivDeg_mkDeg]

/-- Induced graded `R`-algebra homomorphism on Hochschild cohomology modulo homogeneous
nilpotents. -/
noncomputable def cohomologyRetractModNilHom (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) :
    GradedAlgebra.modHomogeneousNilpotentGrading (hochschildCohomologyGrading R Γ) →ₐᵍ[R]
      GradedAlgebra.modHomogeneousNilpotentGrading (hochschildCohomologyGrading R Λ) :=
  GradedAlgebra.mapModHomogeneousNilpotent (cohomologyRetractHom p ι hpι)

/-- Applying `cohomologyRetractModNilHom` to a cohomology quotient class. -/
theorem cohomologyRetractModNilHom_mk (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ) (x : HochschildCohomology R Γ) :
    cohomologyRetractModNilHom p ι hpι
        (GradedAlgebra.quotientMkModNil (hochschildCohomologyGrading R Γ) x) =
      GradedAlgebra.quotientMkModNil (hochschildCohomologyGrading R Λ)
        (cohomologyRetractHom p ι hpι x) := by
  rw [cohomologyRetractModNilHom, GradedAlgebra.quotientMkModNil_apply,
    GradedAlgebra.quotientMkModNil_apply, GradedAlgebra.mapModHomogeneousNilpotent_mk]

@[simp]
theorem cohomologyRetractModNilHom_id :
    cohomologyRetractModNilHom (AlgHom.id R Λ) (AlgHom.id R Λ) (AlgHom.id_comp _) =
      GradedAlgHom.id R
        (GradedAlgebra.modHomogeneousNilpotentGrading (hochschildCohomologyGrading R Λ)) := by
  rw [cohomologyRetractModNilHom, cohomologyRetractHom_id,
    GradedAlgebra.mapModHomogeneousNilpotent_id]

/-- Composition law for `cohomologyRetractModNilHom`. -/
theorem cohomologyRetractModNilHom_comp {Δ : Type*} [Ring Δ] [Algebra R Δ]
    (p₂ : Δ →ₐ[R] Γ) (ι₂ : Γ →ₐ[R] Δ) (hpι₂ : p₂.comp ι₂ = AlgHom.id R Γ)
    (p₁ : Γ →ₐ[R] Λ) (ι₁ : Λ →ₐ[R] Γ) (hpι₁ : p₁.comp ι₁ = AlgHom.id R Λ)
    (hpι₁₂ : (p₁.comp p₂).comp (ι₂.comp ι₁) = AlgHom.id R Λ) :
    cohomologyRetractModNilHom (p₁.comp p₂) (ι₂.comp ι₁) hpι₁₂ =
      (cohomologyRetractModNilHom p₁ ι₁ hpι₁).comp (cohomologyRetractModNilHom p₂ ι₂ hpι₂) := by
  rw [cohomologyRetractModNilHom, cohomologyRetractHom_comp p₂ ι₂ hpι₂ p₁ ι₁ hpι₁ hpι₁₂,
    GradedAlgebra.mapModHomogeneousNilpotent_comp]
  rfl

/-- Surjectivity of `cohomologyRetractHom` transfers to `cohomologyRetractModNilHom`. -/
theorem cohomologyRetractModNilHom_surjective (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ)
    (hpι : p.comp ι = AlgHom.id R Λ)
    (hsurj : Function.Surjective (cohomologyRetractHom p ι hpι)) :
    Function.Surjective (cohomologyRetractModNilHom p ι hpι) :=
  GradedAlgebra.mapModHomogeneousNilpotent_surjective hsurj

/-- Finite-type contrapositive along surjective cohomology retractions modulo homogeneous
nilpotents. -/
theorem not_finiteType_modHomogeneousNilpotent_of_cohomologyRetract_surjective
    (p : Γ →ₐ[R] Λ) (ι : Λ →ₐ[R] Γ) (hpι : p.comp ι = AlgHom.id R Λ)
    (hsurj : Function.Surjective (cohomologyRetractHom p ι hpι))
    (hnot : ¬ Algebra.FiniteType R
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R Λ))) :
    ¬ Algebra.FiniteType R
      (GradedAlgebra.ModHomogeneousNilpotent (hochschildCohomologyGrading R Γ)) :=
  GradedAlgebra.not_finiteType_modHomogeneousNilpotent_of_surjective hsurj hnot

/-- Graded `R`-algebra equivalence on Hochschild cohomology induced by an `R`-algebra equivalence
`e : Λ ≃ₐ[R] Γ`. -/
noncomputable def cohomologyAlgEquivOfAlgEquiv (e : Λ ≃ₐ[R] Γ) :
    hochschildCohomologyGrading R Λ ≃ₐᵍ[R] hochschildCohomologyGrading R Γ :=
  let fwd := cohomologyRetractHom e.symm.toAlgHom e.toAlgHom (by ext x; simp)
  let bwd := cohomologyRetractHom e.toAlgHom e.symm.toAlgHom (by ext x; simp)
  { AlgEquiv.ofAlgHom bwd.toAlgHom fwd.toAlgHom
      (by
        rw [← GradedAlgHom.comp_toAlgHom, ← cohomologyRetractHom_comp _ _ _ _ _ _ (by ext x; simp),
          cohomologyRetractHom_eq_id_of _ _ (by ext x; simp) (by ext x; simp),
          GradedAlgHom.id_toAlgHom])
      (by
        rw [← GradedAlgHom.comp_toAlgHom, ← cohomologyRetractHom_comp _ _ _ _ _ _ (by ext x; simp),
          cohomologyRetractHom_eq_id_of _ _ (by ext x; simp) (by ext x; simp),
          GradedAlgHom.id_toAlgHom]),
    bwd with }

@[simp]
theorem cohomologyAlgEquivOfAlgEquiv_toGradedAlgHom (e : Λ ≃ₐ[R] Γ) :
    (cohomologyAlgEquivOfAlgEquiv e).toGradedAlgHom =
      cohomologyRetractHom e.toAlgHom e.symm.toAlgHom (by ext x; simp) := by
  ext x
  rfl

@[simp]
theorem cohomologyAlgEquivOfAlgEquiv_apply (e : Λ ≃ₐ[R] Γ) (x : HochschildCohomology R Λ) :
    cohomologyAlgEquivOfAlgEquiv e x =
      cohomologyRetractHom e.toAlgHom e.symm.toAlgHom (by ext y; simp) x := by
  rfl

@[simp]
theorem cohomologyAlgEquivOfAlgEquiv_symm (e : Λ ≃ₐ[R] Γ) :
    GradedAlgEquiv.symm (cohomologyAlgEquivOfAlgEquiv e) =
      cohomologyAlgEquivOfAlgEquiv e.symm := by
  apply GradedAlgEquiv.toGradedAlgHom_injective
  ext x
  rfl

@[simp]
theorem cohomologyAlgEquivOfAlgEquiv_refl :
    cohomologyAlgEquivOfAlgEquiv (AlgEquiv.refl : Λ ≃ₐ[R] Λ) =
      GradedAlgEquiv.refl R (hochschildCohomologyGrading R Λ) := by
  apply GradedAlgEquiv.toGradedAlgHom_injective
  rw [cohomologyAlgEquivOfAlgEquiv_toGradedAlgHom, GradedAlgEquiv.refl_toGradedAlgHom]
  exact cohomologyRetractHom_eq_id_of _ _ rfl rfl (by ext x; simp)

/-- `cohomologyAlgEquivOfAlgEquiv` respects composition of algebra equivalences. -/
theorem cohomologyAlgEquivOfAlgEquiv_trans {Δ : Type*} [Ring Δ] [Algebra R Δ]
    (e₁ : Λ ≃ₐ[R] Γ) (e₂ : Γ ≃ₐ[R] Δ) :
    cohomologyAlgEquivOfAlgEquiv (e₁.trans e₂) =
      GradedAlgEquiv.trans (cohomologyAlgEquivOfAlgEquiv e₁)
        (cohomologyAlgEquivOfAlgEquiv e₂) := by
  apply GradedAlgEquiv.toGradedAlgHom_injective
  rw [GradedAlgEquiv.trans_toGradedAlgHom, cohomologyAlgEquivOfAlgEquiv_toGradedAlgHom,
    cohomologyAlgEquivOfAlgEquiv_toGradedAlgHom, cohomologyAlgEquivOfAlgEquiv_toGradedAlgHom,
    ← cohomologyRetractHom_comp _ _ _ _ _ _ (by ext x; simp)]
  rfl

/-- Action of `cohomologyAlgEquivOfAlgEquiv e` on a degree-`n` cocycle class `mkDeg n f hf`. -/
theorem cohomologyAlgEquivOfAlgEquiv_mkDeg (e : Λ ≃ₐ[R] Γ) (n : ℕ)
    (f : HochschildCochain R Λ n) (hf : hochschildCoboundaryDeg R Λ n f = 0) :
    cohomologyAlgEquivOfAlgEquiv e (HochschildCohomology.mkDeg n f hf) =
      HochschildCohomology.mkDeg n
        (HochschildCochain.retractMap e.toAlgHom e.symm.toAlgHom n f)
        (hochschildCoboundaryDeg_retractMap_eq_zero e.toAlgHom e.symm.toAlgHom
          (by ext x; simp) hf) := by
  rw [cohomologyAlgEquivOfAlgEquiv_apply, cohomologyRetractHom_mkDeg]

end RetractionCohomology

end RingTheory

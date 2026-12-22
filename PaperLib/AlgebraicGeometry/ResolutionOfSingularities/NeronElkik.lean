module

public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.RingHom.Smooth
public import TauCeti.RingTheory.Henselian.Approximation.Jacobian
public import TauCeti.RingTheory.Smooth.Lifting

import Mathlib.RingTheory.Smooth.Flat

/-!
# Smooth Factorization, Categorical Reduction, and Standard-Smooth Replacement

Foundational definitions and structural properties of smooth factorization used in the proof of
Néron–Popescu General Desingularization: the `Algebra.HasSmoothFactorization` predicate, basic
closure properties (smooth algebras, algebra equivalences, localizations), the categorical
reduction from smooth factorization to small filtered colimits of smooth algebras, and
standard-smooth replacement (`Algebra.exists_isStandardSmooth_factorization`, Stacks Tag 07M8),
together with (under standard Lean axioms) positive and negative nontrivial witnesses.

## Main declarations

* `Algebra.HasSmoothFactorization`: every `A`-algebra map from a finitely presented `A`-algebra
  into `R` factors through a smooth `A`-algebra.
* `Algebra.hasSmoothFactorization_def`, `Algebra.hasSmoothFactorization_iff`: definitional
  unfolding and characterization of `Algebra.HasSmoothFactorization`.
* `Algebra.HasSmoothFactorization.of_smooth`, `Algebra.HasSmoothFactorization.of_algEquiv`,
  `Algebra.HasSmoothFactorization.of_isLocalization`: closure of smooth factorization under
  smooth algebras, algebra equivalences, and localizations.
* `Algebra.exists_mvPolynomial_quotient_equiv`: finite presentation of any finitely presented
  algebra as a quotient of a multivariate polynomial ring by finitely many relations.
* `Algebra.exists_smooth_filtered_colimit_of_hasSmoothFactorization`: smooth factorization yields
  a small filtered colimit presentation by smooth `A`-algebras.
* `Algebra.exists_isStandardSmooth_factorization`: every algebra map from a smooth `A`-algebra
  factors through a standard smooth `A`-algebra.
* `Algebra.hasSmoothFactorization_int_mvPolynomial`,
  `Algebra.not_hasSmoothFactorization_int_quot_two`: proved under standard Lean axioms, positive
  and negative nontrivial
  witnesses for `Algebra.HasSmoothFactorization`.
-/

public section

open CategoryTheory Limits MvPolynomial KaehlerDifferential
open scoped TensorProduct

universe u

namespace Algebra

/-! ### 1. Smooth Factorization Predicate and Basic Closure Properties -/

/-- An `A`-algebra `R` has the smooth factorization property if every `A`-algebra homomorphism from
a finitely presented `A`-algebra `B` into `R` factors through a smooth `A`-algebra `C`. -/
@[expose]
def HasSmoothFactorization (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] : Prop :=
  ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B] (f : B →ₐ[A] R),
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (k : C →ₐ[A] R),
      Algebra.Smooth A C ∧ k.comp g = f

/-- Definitional equality for `Algebra.HasSmoothFactorization A R`. -/
theorem hasSmoothFactorization_def (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] :
    HasSmoothFactorization A R =
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B] (f : B →ₐ[A] R),
        ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (k : C →ₐ[A] R),
          Algebra.Smooth A C ∧ k.comp g = f := rfl

/-- An `A`-algebra `R` satisfies `HasSmoothFactorization A R` if and only if every `A`-algebra
homomorphism from a finitely presented `A`-algebra `B` into `R` factors through a smooth
`A`-algebra `C`. -/
@[grind =]
theorem hasSmoothFactorization_iff (A R : Type u) [CommRing A] [CommRing R] [Algebra A R] :
    HasSmoothFactorization A R ↔
      ∀ (B : Type u) [CommRing B] [Algebra A B] [Algebra.FinitePresentation A B] (f : B →ₐ[A] R),
        ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (k : C →ₐ[A] R),
          Algebra.Smooth A C ∧ k.comp g = f := Iff.rfl

/-- Every smooth `A`-algebra `R` has the smooth factorization property over `A`. -/
theorem HasSmoothFactorization.of_smooth {A R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    [Algebra.Smooth A R] : HasSmoothFactorization A R := fun _ _ _ _ f ↦
  ⟨R, inferInstance, inferInstance, f, AlgHom.id A R, inferInstance, AlgHom.id_comp f⟩

/-- The smooth factorization property transfers along an `A`-algebra equivalence `R ≃ₐ[A] R'`. -/
theorem HasSmoothFactorization.of_algEquiv {A R R' : Type u} [CommRing A] [CommRing R] [CommRing R']
    [Algebra A R] [Algebra A R'] (e : R ≃ₐ[A] R') (h : HasSmoothFactorization A R) :
    HasSmoothFactorization A R' := fun B _ _ _ f ↦ by
  obtain ⟨C, _, _, g, k, hsm, hkg⟩ := h B (e.symm.toAlgHom.comp f)
  refine ⟨C, inferInstance, inferInstance, g, e.toAlgHom.comp k, hsm, ?_⟩
  rw [AlgHom.comp_assoc, hkg, ← AlgHom.comp_assoc, AlgEquiv.comp_symm, AlgHom.id_comp]

/-- Every finitely presented `A`-algebra is isomorphic to `A[X₁, …, Xₙ] ⧸ (g₁, …, gₘ)`. -/
theorem exists_mvPolynomial_quotient_equiv {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.FinitePresentation A B] :
    ∃ (n m : ℕ) (rels : Fin m → MvPolynomial (Fin n) A),
      Nonempty ((MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range rels)) ≃ₐ[A] B) := by
  obtain ⟨n, f, hsurj, hfg⟩ := Algebra.FinitePresentation.out (R := A) (A := B)
  obtain ⟨s, hs⟩ := hfg
  let e : Fin s.card ≃ s := s.equivFin.symm
  let rels : Fin s.card → MvPolynomial (Fin n) A := fun i ↦ (e i).val
  have hrange : Set.range rels = (s : Set (MvPolynomial (Fin n) A)) := by
    ext x
    simp only [Set.mem_range, rels, Finset.mem_coe]
    constructor
    · rintro ⟨i, rfl⟩; exact (e i).property
    · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
  have hker : RingHom.ker f.toRingHom = Ideal.span (Set.range rels) := by
    rw [hrange, hs]
  refine ⟨n, s.card, rels, ⟨?_⟩⟩
  exact (Ideal.quotientEquivAlgOfEq A hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsurj)

/-- Every localization `R` of `A` at a submonoid `M` has smooth factorization over `A`. -/
theorem HasSmoothFactorization.of_isLocalization {A R : Type u} [CommRing A] [CommRing R]
    [Algebra A R] (M : Submonoid A) [IsLocalization M R] : HasSmoothFactorization A R := by
  intro B _ _ _ f
  obtain ⟨n, m, rels, ⟨e⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := B)
  let P := MvPolynomial (Fin n) A
  let q : P →ₐ[A] B := e.toAlgHom.comp (Ideal.Quotient.mkₐ A (Ideal.span (Set.range rels)))
  let fq : P →ₐ[A] R := f.comp q
  -- Write each `fq (X i)` as `a i / s i` with `s i ∈ M`.
  choose z hz using fun i : Fin n ↦ IsLocalization.surj M (fq (X i))
  let a : Fin n → A := fun i ↦ (z i).1
  let s : Fin n → M := fun i ↦ (z i).2
  have hs (i : Fin n) : fq (X i) * algebraMap A R (s i : A) = algebraMap A R (a i) := hz i
  let s₀ : M := ∏ i : Fin n, s i
  have hdiv (i : Fin n) : ∃ u : A, (s i : A) * u = s₀ := by
    classical
    refine ⟨∏ j ∈ Finset.univ.erase i, (s j : A), ?_⟩
    simpa [s₀] using Finset.mul_prod_erase Finset.univ (fun j : Fin n ↦ (s j : A))
      (Finset.mem_univ i)
  choose u hu using hdiv
  -- Map `P → Localization.Away s₀` sending `X i ↦ (a i * u i) / s₀`.
  let L₀ := Localization.Away (s₀ : A)
  have hunit₀ : IsUnit (algebraMap A R (s₀ : A)) := IsLocalization.map_units R s₀
  let φ₀ : L₀ →ₐ[A] R := IsLocalization.Away.liftAlgHom (f := Algebra.ofId A R) (s₀ : A) hunit₀
  let x₀ : Fin n → L₀ := fun i ↦
    IsLocalization.mk' L₀ (a i * u i) ⟨s₀, Submonoid.mem_powers _⟩
  let ψ₀ : P →ₐ[A] L₀ := MvPolynomial.aeval x₀
  have hφ₀ψ₀ : φ₀.comp ψ₀ = fq := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, ψ₀, MvPolynomial.aeval_X, x₀]
    apply (IsUnit.mul_left_inj hunit₀).mp
    calc φ₀ (IsLocalization.mk' L₀ (a i * u i) ⟨s₀, _⟩) * algebraMap A R (s₀ : A)
        = φ₀ (IsLocalization.mk' L₀ (a i * u i) ⟨s₀, _⟩ * algebraMap A L₀ (s₀ : A)) := by
            rw [map_mul, AlgHom.commutes]
      _ = φ₀ (algebraMap A L₀ (a i * u i)) := by
            rw [IsLocalization.mk'_spec]
      _ = algebraMap A R (a i * u i) := AlgHom.commutes φ₀ _
      _ = algebraMap A R (a i) * algebraMap A R (u i) := map_mul _ _ _
      _ = (fq (X i) * algebraMap A R (s i : A)) * algebraMap A R (u i) := by rw [← hs i]
      _ = fq (X i) * algebraMap A R ((s i : A) * u i) := by rw [mul_assoc, ← map_mul]
      _ = fq (X i) * algebraMap A R (s₀ : A) := by rw [hu i]
  -- Each relation `rels j` maps to `0` in `R`, so some `t j ∈ M` annihilates `ψ₀ (rels j)` in `L₀`
  -- after clearing its denominator.
  have hzero (j : Fin m) : ∃ t : M, algebraMap A L₀ (t : A) * ψ₀ (rels j) = 0 := by
    obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (Submonoid.powers (s₀ : A)) (ψ₀ (rels j))
    have hR : algebraMap A R num = 0 := by
      have h1 : φ₀ (ψ₀ (rels j)) = 0 := by
        change (φ₀.comp ψ₀) (rels j) = 0
        rw [hφ₀ψ₀]
        simp only [fq, q, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self j)),
          map_zero, map_zero]
      have h2 := congrArg φ₀ hden
      rw [map_mul, h1, zero_mul, AlgHom.commutes] at h2
      exact h2.symm
    obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff M R num).mp hR
    refine ⟨t, ?_⟩
    have hunit_den : IsUnit (algebraMap A L₀ (den : A)) :=
      IsLocalization.map_units L₀ den
    apply (IsUnit.mul_right_inj hunit_den).mp
    calc algebraMap A L₀ (den : A) * (algebraMap A L₀ (t : A) * ψ₀ (rels j))
        = algebraMap A L₀ (t : A) * (ψ₀ (rels j) * algebraMap A L₀ (den : A)) := by ring
      _ = algebraMap A L₀ (t : A) * algebraMap A L₀ num := by rw [hden]
      _ = algebraMap A L₀ ((t : A) * num) := (map_mul _ _ _).symm
      _ = 0 := by rw [ht, map_zero]
      _ = algebraMap A L₀ (den : A) * 0 := (mul_zero _).symm
  choose t ht using hzero
  let t₀ : M := ∏ j : Fin m, t j
  let s₁ : M := s₀ * t₀
  let L₁ := Localization.Away (s₁ : A)
  have hunit₁ : IsUnit (algebraMap A R (s₁ : A)) := IsLocalization.map_units R s₁
  have hunit₀_in₁ : IsUnit (algebraMap A L₁ (s₀ : A)) := by
    have h1 : IsUnit (algebraMap A L₁ (s₁ : A)) := IsLocalization.Away.algebraMap_isUnit (s₁ : A)
    have h2 : algebraMap A L₁ (s₁ : A) = algebraMap A L₁ (s₀ : A) * algebraMap A L₁ (t₀ : A) :=
      map_mul _ _ _
    rw [h2] at h1
    exact isUnit_of_mul_isUnit_left h1
  let ι : L₀ →ₐ[A] L₁ :=
    IsLocalization.Away.liftAlgHom (f := Algebra.ofId A L₁) (s₀ : A) hunit₀_in₁
  let φ₁ : L₁ →ₐ[A] R := IsLocalization.Away.liftAlgHom (f := Algebra.ofId A R) (s₁ : A) hunit₁
  have hφ₁ι : φ₁.comp ι = φ₀ := by
    apply IsLocalization.algHom_ext (Submonoid.powers (s₀ : A))
    ext
  have hker : Ideal.span (Set.range rels) ≤ RingHom.ker (ι.comp ψ₀).toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      AlgHom.comp_apply]
    have ht_div : (t j : A) ∣ (s₁ : A) := by
      have hdiv_t₀ : (t j : A) ∣ (t₀ : A) := by
        rw [show (t₀ : A) = ∏ k : Fin m, (t k : A) from map_prod M.subtype t Finset.univ]
        exact Finset.dvd_prod_of_mem (fun k : Fin m ↦ (t k : A)) (Finset.mem_univ j)
      exact dvd_mul_of_dvd_right hdiv_t₀ (s₀ : A)
    have hunit_tj : IsUnit (algebraMap A L₁ (t j : A)) :=
      isUnit_of_dvd_unit (map_dvd (algebraMap A L₁) ht_div)
        (IsLocalization.Away.algebraMap_isUnit (s₁ : A))
    apply (IsUnit.mul_left_inj hunit_tj).mp
    calc ι (ψ₀ (rels j)) * algebraMap A L₁ (t j : A)
        = algebraMap A L₁ (t j : A) * ι (ψ₀ (rels j)) := mul_comm _ _
      _ = ι (algebraMap A L₀ (t j : A) * ψ₀ (rels j)) := by rw [map_mul, AlgHom.commutes]
      _ = 0 := by rw [ht j, map_zero]
      _ = 0 * algebraMap A L₁ (t j : A) := (zero_mul _).symm
  let g : B →ₐ[A] L₁ :=
    (Ideal.Quotient.liftₐ (Ideal.span (Set.range rels)) (ι.comp ψ₀) fun p hp ↦ hker hp).comp
      e.symm.toAlgHom
  have hsmooth : Algebra.Smooth A L₁ :=
    ⟨Algebra.FormallySmooth.of_isLocalization (.powers (s₁ : A)),
      IsLocalization.Away.finitePresentation (s₁ : A)⟩
  refine ⟨L₁, inferInstance, inferInstance, g, φ₁, hsmooth, ?_⟩
  ext b
  obtain ⟨p, rfl⟩ := e.surjective b
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective p
  have h1 : g (e (Ideal.Quotient.mk _ p)) = ι (ψ₀ p) := by
    simp only [g, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply]
    rfl
  rw [AlgHom.comp_apply, h1]
  change (φ₁.comp ι) (ψ₀ p) = f (e (Ideal.Quotient.mk _ p))
  rw [hφ₁ι]
  exact AlgHom.congr_fun hφ₀ψ₀ p

/-! ### 2. Categorical Reduction: Smooth Factorization Implies Smooth Filtered Colimit -/

section CategoricalReduction

variable (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]

/-- Small indexing category of smooth presented `A`-algebras over `R`. -/
private structure SmoothPresOver where
  n : ℕ
  m : ℕ
  rels : Fin m → MvPolynomial (Fin n) A
  hom : (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range rels)) →ₐ[A] R
  smooth : Algebra.Smooth A (MvPolynomial (Fin n) A ⧸ Ideal.span (Set.range rels))

namespace SmoothPresOver

variable {A R}

/-- Underlying commutative `A`-algebra of an object in `SmoothPresOver A R`. -/
private abbrev Ring (i : SmoothPresOver A R) : Type u :=
  MvPolynomial (Fin i.n) A ⧸ Ideal.span (Set.range i.rels)

private instance (i : SmoothPresOver A R) : Algebra.Smooth A i.Ring := i.smooth

private noncomputable instance smallCategory : SmallCategory (SmoothPresOver A R) where
  Hom i j := { g : i.Ring →ₐ[A] j.Ring // j.hom.comp g = i.hom }
  id i := ⟨AlgHom.id A i.Ring, AlgHom.comp_id i.hom⟩
  comp f g := ⟨g.val.comp f.val, by rw [← AlgHom.comp_assoc, g.property, f.property]⟩
  id_comp _ := Subtype.ext (AlgHom.comp_id _)
  comp_id _ := Subtype.ext (AlgHom.id_comp _)
  assoc _ _ _ := Subtype.ext (AlgHom.comp_assoc _ _ _)

/-- Build an object of `SmoothPresOver A R` from any smooth `A`-algebra `C` equipped with
`k : C →ₐ[A] R`, together with the witnessing `A`-algebra equivalence. -/
private lemma exists_ofSmooth {C : Type u} [CommRing C] [Algebra A C] [Algebra.Smooth A C]
    (k : C →ₐ[A] R) :
    ∃ (i : SmoothPresOver A R) (e : i.Ring ≃ₐ[A] C), i.hom = k.comp e.toAlgHom := by
  obtain ⟨n, m, rels, ⟨e⟩⟩ := exists_mvPolynomial_quotient_equiv (A := A) (B := C)
  exact ⟨⟨n, m, rels, k.comp e.toAlgHom, Algebra.Smooth.of_equiv e.symm⟩, e, rfl⟩

private noncomputable def diagram : SmoothPresOver A R ⥤ CommAlgCat.{u} A where
  obj i := CommAlgCat.of A i.Ring
  map f := CommAlgCat.ofHom f.val
  map_id _ := rfl
  map_comp _ _ := rfl

private noncomputable def cocone : Limits.Cocone (diagram (A := A) (R := R)) where
  pt := CommAlgCat.of A R
  ι :=
    { app := fun i ↦ CommAlgCat.ofHom i.hom
      naturality := fun _ _ f ↦ by
        ext x
        exact AlgHom.congr_fun f.property x }

/-- Any two smooth algebras over `R` map into a common smooth algebra (their tensor product). -/
private lemma cocone_objs (i j : SmoothPresOver A R) :
    ∃ k : SmoothPresOver A R, Nonempty (i ⟶ k) ∧ Nonempty (j ⟶ k) := by
  have : Algebra.Smooth i.Ring (i.Ring ⊗[A] j.Ring) := Algebra.Smooth.baseChange A j.Ring i.Ring
  have : Algebra.Smooth A (i.Ring ⊗[A] j.Ring) := Algebra.Smooth.comp A i.Ring (i.Ring ⊗[A] j.Ring)
  let φ : i.Ring ⊗[A] j.Ring →ₐ[A] R :=
    Algebra.TensorProduct.lift i.hom j.hom (fun _ _ ↦ Commute.all _ _)
  obtain ⟨k, e, hke⟩ := exists_ofSmooth φ
  refine ⟨k, ⟨⟨e.symm.toAlgHom.comp Algebra.TensorProduct.includeLeft, ?_⟩⟩,
    ⟨⟨e.symm.toAlgHom.comp Algebra.TensorProduct.includeRight, ?_⟩⟩⟩
  · ext x
    rw [hke]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      Algebra.TensorProduct.includeLeft_apply, φ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, mul_one]
  · ext y
    rw [hke]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply,
      Algebra.TensorProduct.includeRight_apply, φ]
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]

/-- Under `HasSmoothFactorization A R`, any parallel pair in `SmoothPresOver A R` is coequalized. -/
private lemma cocone_maps (h : HasSmoothFactorization A R) {i j : SmoothPresOver A R}
    (f₁ f₂ : i ⟶ j) : ∃ (k : SmoothPresOver A R) (u : j ⟶ k), f₁ ≫ u = f₂ ≫ u := by
  let gen : Fin i.n → j.Ring := fun t ↦
    f₁.val (Ideal.Quotient.mk _ (X t)) - f₂.val (Ideal.Quotient.mk _ (X t))
  let I : Ideal j.Ring := Ideal.span (Set.range gen)
  let B := j.Ring ⧸ I
  have hI_fg : I.FG := Submodule.fg_span (Set.finite_range gen)
  have hB_fp : Algebra.FinitePresentation A B := Algebra.FinitePresentation.quotient hI_fg
  have hker : I ≤ RingHom.ker j.hom.toRingHom := by
    rw [Ideal.span_le]
    rintro _ ⟨t, rfl⟩
    simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      gen, map_sub, sub_eq_zero]
    exact (AlgHom.congr_fun f₁.property _).trans (AlgHom.congr_fun f₂.property _).symm
  let fB : B →ₐ[A] R := Ideal.Quotient.liftₐ I j.hom fun x hx ↦ hker hx
  obtain ⟨C, _, _, g, k, hsm, hkg⟩ := h B fB
  obtain ⟨w, e, hwe⟩ := exists_ofSmooth k
  let uHom : j.Ring →ₐ[A] w.Ring :=
    e.symm.toAlgHom.comp (g.comp (Ideal.Quotient.mkₐ A I))
  have hu_comm : w.hom.comp uHom = j.hom := by
    ext x
    rw [hwe]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, uHom, e.apply_symm_apply]
    exact AlgHom.congr_fun hkg (Ideal.Quotient.mk I x)
  refine ⟨w, ⟨uHom, hu_comm⟩, Subtype.ext ?_⟩
  refine Ideal.Quotient.algHom_ext A (MvPolynomial.algHom_ext fun t ↦ ?_)
  change uHom (f₁.val (Ideal.Quotient.mk _ (X t))) = uHom (f₂.val (Ideal.Quotient.mk _ (X t)))
  apply sub_eq_zero.mp
  rw [← map_sub]
  change e.symm (g (Ideal.Quotient.mk I (gen t))) = 0
  have hmem : gen t ∈ I := Ideal.subset_span (Set.mem_range_self t)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, map_zero]

private lemma isFiltered (h : HasSmoothFactorization A R) : IsFiltered (SmoothPresOver A R) := by
  obtain ⟨i₀, _, _⟩ := exists_ofSmooth (Algebra.ofId A R)
  exact
    { cocone_objs := fun i j ↦ by
        obtain ⟨k, ⟨f⟩, ⟨g⟩⟩ := cocone_objs i j
        exact ⟨k, f, g, trivial⟩
      cocone_maps := fun {i j} f₁ f₂ ↦ by
        obtain ⟨k, u, hu⟩ := cocone_maps h f₁ f₂
        exact ⟨k, u, hu⟩
      nonempty := ⟨i₀⟩ }

/-- Any element `x ∈ i.Ring` and `y ∈ j.Ring` with the same image in `R` become equal in some
downstream smooth algebra over `R`. -/
private lemma exists_merge_eq (h : HasSmoothFactorization A R) {i j : SmoothPresOver A R}
    {x : i.Ring} {y : j.Ring} (hxy : i.hom x = j.hom y) :
    ∃ (k : SmoothPresOver A R) (u : i ⟶ k) (v : j ⟶ k), u.val x = v.val y := by
  obtain ⟨k₀, ⟨u₀⟩, ⟨v₀⟩⟩ := cocone_objs i j
  let I : Ideal k₀.Ring := Ideal.span {u₀.val x - v₀.val y}
  let B := k₀.Ring ⧸ I
  have hB_fp : Algebra.FinitePresentation A B := Algebra.FinitePresentation.quotient
    (Submodule.fg_span_singleton _)
  have hker : I ≤ RingHom.ker k₀.hom.toRingHom := by
    rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, map_sub, sub_eq_zero]
    exact (AlgHom.congr_fun u₀.property x).trans (hxy.trans (AlgHom.congr_fun v₀.property y).symm)
  let fB : B →ₐ[A] R := Ideal.Quotient.liftₐ I k₀.hom fun z hz ↦ hker hz
  obtain ⟨C, _, _, g, k, hsm, hkg⟩ := h B fB
  obtain ⟨w, e, hwe⟩ := exists_ofSmooth k
  let qHom : k₀.Ring →ₐ[A] w.Ring := e.symm.toAlgHom.comp (g.comp (Ideal.Quotient.mkₐ A I))
  have hq_comm : w.hom.comp qHom = k₀.hom := by
    ext z
    rw [hwe]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, qHom, e.apply_symm_apply]
    exact AlgHom.congr_fun hkg (Ideal.Quotient.mk I z)
  let q : k₀ ⟶ w := ⟨qHom, hq_comm⟩
  refine ⟨w, u₀ ≫ q, v₀ ≫ q, ?_⟩
  change qHom (u₀.val x) = qHom (v₀.val y)
  apply sub_eq_zero.mp
  rw [← map_sub]
  change e.symm (g (Ideal.Quotient.mk I (u₀.val x - v₀.val y))) = 0
  have hmem : u₀.val x - v₀.val y ∈ I := Ideal.subset_span (Set.mem_singleton _)
  rw [Ideal.Quotient.eq_zero_iff_mem.mpr hmem, map_zero, map_zero]

/-- For any `r : R`, build the polynomial witness `A[X] →ₐ[A] R` sending `X ↦ r`. -/
private noncomputable def polyObj (r : R) : SmoothPresOver A R :=
  ⟨1, 0, Fin.elim0,
    (Ideal.Quotient.liftₐ _ (MvPolynomial.aeval (fun _ : Fin 1 ↦ r)) fun p hp ↦ by
      have : Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin 1) A)) = ⊥ := by
        simp
      rw [this, Ideal.mem_bot] at hp
      rw [hp, map_zero]),
    by
      have hbot : Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin 1) A)) = ⊥ := by
        simp
      let e : MvPolynomial (Fin 1) A ≃ₐ[A]
          (MvPolynomial (Fin 1) A ⧸ Ideal.span (Set.range (Fin.elim0 : Fin 0 → _))) :=
        AlgEquiv.ofBijective (Ideal.Quotient.mkₐ A _)
          ⟨by
              intro a b hab
              have hsub : a - b ∈ Ideal.span (Set.range (Fin.elim0 : Fin 0 → _)) :=
                Ideal.Quotient.eq.mp hab
              rw [hbot, Ideal.mem_bot, sub_eq_zero] at hsub
              exact hsub,
            Ideal.Quotient.mk_surjective⟩
      exact Algebra.Smooth.of_equiv e⟩

/-- The distinguished generator `X 0` in `(polyObj r).Ring`. -/
private noncomputable def polyX (r : R) : (polyObj (A := A) r).Ring :=
  Ideal.Quotient.mk _ (X (0 : Fin 1))

private lemma polyObj_hom_X (r : R) : (polyObj (A := A) r).hom (polyX r) = r := by
  change MvPolynomial.aeval (fun _ : Fin 1 ↦ r) (X (0 : Fin 1)) = r
  simp

private noncomputable def isColimit (h : HasSmoothFactorization A R) :
    Limits.IsColimit (cocone (A := A) (R := R)) := by
  have hind (s : Cocone (diagram (A := A) (R := R))) {i j : SmoothPresOver A R}
      (x : i.Ring) (y : j.Ring) (hxy : i.hom x = j.hom y) :
      (s.ι.app i).hom x = (s.ι.app j).hom y := by
    obtain ⟨k, u, v, huv⟩ := exists_merge_eq h hxy
    have hu : (s.ι.app k).hom (u.val x) = (s.ι.app i).hom x :=
      congrArg (fun m ↦ m.hom x) (s.w u)
    have hv : (s.ι.app k).hom (v.val y) = (s.ι.app j).hom y :=
      congrArg (fun m ↦ m.hom y) (s.w v)
    rw [← hu, ← hv, huv]
  refine
    { desc := fun s ↦ CommAlgCat.ofHom
        { toFun := fun r ↦ (s.ι.app (polyObj r)).hom (polyX r)
          map_one' := by
            have h1 := hind s (i := polyObj 1) (j := polyObj 1)
              (polyX 1) 1 (by simp [polyObj_hom_X])
            exact h1.trans (map_one _)
          map_mul' := fun r₁ r₂ ↦ by
            let ιMap (i : SmoothPresOver A R) : i.Ring →ₐ[A] s.pt := (s.ι.app i).hom
            let i₁ := polyObj (A := A) r₁
            let i₂ := polyObj (A := A) r₂
            obtain ⟨k, ⟨u₁⟩, ⟨u₂⟩⟩ := cocone_objs i₁ i₂
            let x₁ := u₁.val (polyX r₁)
            let x₂ := u₂.val (polyX r₂)
            have h₁ : k.hom x₁ = r₁ :=
              (AlgHom.congr_fun u₁.property _).trans (polyObj_hom_X r₁)
            have h₂ : k.hom x₂ = r₂ :=
              (AlgHom.congr_fun u₂.property _).trans (polyObj_hom_X r₂)
            have hmul : (polyObj (A := A) (r₁ * r₂)).hom (polyX (r₁ * r₂)) = k.hom (x₁ * x₂) := by
              rw [polyObj_hom_X, map_mul, h₁, h₂]
            change ιMap (polyObj (A := A) (r₁ * r₂)) (polyX (r₁ * r₂)) =
              ιMap i₁ (polyX r₁) * ιMap i₂ (polyX r₂)
            have hstep1 : ιMap (polyObj (A := A) (r₁ * r₂)) (polyX (r₁ * r₂)) =
                ιMap k (x₁ * x₂) := hind s _ _ hmul
            have hstep2 : ιMap k x₁ = ιMap i₁ (polyX r₁) :=
              hind s x₁ (polyX r₁) (h₁.trans (polyObj_hom_X r₁).symm)
            have hstep3 : ιMap k x₂ = ιMap i₂ (polyX r₂) :=
              hind s x₂ (polyX r₂) (h₂.trans (polyObj_hom_X r₂).symm)
            rw [hstep1, map_mul, hstep2, hstep3]
          map_zero' := by
            have h0 := hind s (i := polyObj (A := A) 0) (j := polyObj (A := A) 0)
              (polyX 0) 0 (by simp [polyObj_hom_X])
            exact h0.trans (map_zero _)
          map_add' := fun r₁ r₂ ↦ by
            let ιMap (i : SmoothPresOver A R) : i.Ring →ₐ[A] s.pt := (s.ι.app i).hom
            let i₁ := polyObj (A := A) r₁
            let i₂ := polyObj (A := A) r₂
            obtain ⟨k, ⟨u₁⟩, ⟨u₂⟩⟩ := cocone_objs i₁ i₂
            let x₁ := u₁.val (polyX r₁)
            let x₂ := u₂.val (polyX r₂)
            have h₁ : k.hom x₁ = r₁ :=
              (AlgHom.congr_fun u₁.property _).trans (polyObj_hom_X r₁)
            have h₂ : k.hom x₂ = r₂ :=
              (AlgHom.congr_fun u₂.property _).trans (polyObj_hom_X r₂)
            have hadd : (polyObj (A := A) (r₁ + r₂)).hom (polyX (r₁ + r₂)) = k.hom (x₁ + x₂) := by
              rw [polyObj_hom_X, map_add, h₁, h₂]
            change ιMap (polyObj (A := A) (r₁ + r₂)) (polyX (r₁ + r₂)) =
              ιMap i₁ (polyX r₁) + ιMap i₂ (polyX r₂)
            have hstep1 : ιMap (polyObj (A := A) (r₁ + r₂)) (polyX (r₁ + r₂)) =
                ιMap k (x₁ + x₂) := hind s _ _ hadd
            have hstep2 : ιMap k x₁ = ιMap i₁ (polyX r₁) :=
              hind s x₁ (polyX r₁) (h₁.trans (polyObj_hom_X r₁).symm)
            have hstep3 : ιMap k x₂ = ιMap i₂ (polyX r₂) :=
              hind s x₂ (polyX r₂) (h₂.trans (polyObj_hom_X r₂).symm)
            rw [hstep1, map_add, hstep2, hstep3]
          commutes' := fun a ↦ by
            have ha := hind s (i := polyObj (A := A) (algebraMap A R a)) (j := polyObj (A := A) 0)
              (polyX (algebraMap A R a)) (algebraMap A _ a)
              (by rw [polyObj_hom_X, AlgHom.commutes])
            exact ha.trans (AlgHom.commutes (s.ι.app (polyObj (A := A) 0)).hom a) }
      fac := fun s i ↦ by
        ext x
        exact hind s (i := polyObj (A := A) (i.hom x)) (j := i) (polyX (i.hom x)) x
          (polyObj_hom_X (i.hom x))
      uniq := fun s m hm ↦ by
        ext r
        have h := congrArg (fun f ↦ f.hom (polyX r)) (hm (polyObj (A := A) r))
        change m.hom ((polyObj (A := A) r).hom (polyX r)) =
          (s.ι.app (polyObj (A := A) r)).hom (polyX r) at h
        rw [polyObj_hom_X] at h
        exact h }

end SmoothPresOver

end CategoricalReduction

/-- **Categorical reduction**: smooth factorization of all finitely presented `A`-algebras into `R`
yields a small filtered colimit presentation of `R` by smooth `A`-algebras. -/
theorem exists_smooth_filtered_colimit_of_hasSmoothFactorization {A R : Type u} [CommRing A]
    [CommRing R] [Algebra A R] (h : HasSmoothFactorization A R) :
    ∃ (I : Type u) (_ : SmallCategory I) (_ : IsFiltered I) (D : I ⥤ CommAlgCat.{u} A)
      (c : Limits.Cocone D) (_ : Limits.IsColimit c),
      c.pt = CommAlgCat.of A R ∧ ∀ i : I, Algebra.Smooth A (D.obj i) :=
  ⟨SmoothPresOver A R, inferInstance, SmoothPresOver.isFiltered h,
    SmoothPresOver.diagram, SmoothPresOver.cocone, SmoothPresOver.isColimit h, rfl,
    fun i ↦ i.smooth⟩

/-! ### 3. Standard-Smooth Replacement (Stacks Tag 07M8) -/

section StandardSmoothReplacement

private lemma smooth_localizationAway {A : Type u} [CommRing A] (h : A) :
    Algebra.Smooth A (Localization.Away h) :=
  ⟨Algebra.FormallySmooth.of_isLocalization (.powers h), IsLocalization.Away.finitePresentation h⟩

/-- Base-change equivalence `((C ⊗[B] M) × (C ⊗[B] N)) ≃ₗ[C] C ⊗[B] (M × N)`. -/
private noncomputable def tensorProdRight {B C M N : Type u} [CommRing B] [CommRing C]
    [Algebra B C] [AddCommGroup M] [Module B M] [AddCommGroup N] [Module B N] :
    ((C ⊗[B] M) × (C ⊗[B] N)) ≃ₗ[C] (C ⊗[B] (M × N)) :=
  LinearEquiv.ofLinearMap
    (LinearMap.coprod
      (TensorProduct.AlgebraTensorModule.map LinearMap.id (LinearMap.inl B M N))
      (TensorProduct.AlgebraTensorModule.map LinearMap.id (LinearMap.inr B M N)))
    (LinearMap.prod
      (TensorProduct.AlgebraTensorModule.map LinearMap.id (LinearMap.fst B M N))
      (TensorProduct.AlgebraTensorModule.map LinearMap.id (LinearMap.snd B M N)))
    (by
      apply TensorProduct.AlgebraTensorModule.ext
      intro c p
      rcases p with ⟨m, n⟩
      change (c ⊗ₜ[B] (m, (0 : N))) + (c ⊗ₜ[B] ((0 : M), n)) = c ⊗ₜ[B] (m, n)
      rw [← TensorProduct.tmul_add]
      simp)
    (LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
      (by
        change (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
            (LinearMap.fst B M N))
            (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
              (LinearMap.inl B M N) u +
             TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
              (LinearMap.inr B M N) v) = u
        rw [map_add]
        have hu : ∀ x : C ⊗[B] M,
            TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C) (LinearMap.fst B M N)
              (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
                (LinearMap.inl B M N) x) = x := by
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul c m => rfl
          | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
        have hv : ∀ y : C ⊗[B] N,
            TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C) (LinearMap.fst B M N)
              (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
                (LinearMap.inr B M N) y) = 0 := by
          intro y
          induction y using TensorProduct.inductionOn with
          | tmul c n => change c ⊗ₜ[B] (0 : M) = 0; simp
          | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
        rw [hu, hv, add_zero])
      (by
        change (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
            (LinearMap.snd B M N))
            (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
              (LinearMap.inl B M N) u +
             TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
              (LinearMap.inr B M N) v) = v
        rw [map_add]
        have hu : ∀ x : C ⊗[B] M,
            TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C) (LinearMap.snd B M N)
              (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
                (LinearMap.inl B M N) x) = 0 := by
          intro x
          induction x using TensorProduct.inductionOn with
          | tmul c m => change c ⊗ₜ[B] (0 : N) = 0; simp
          | add x₁ x₂ h₁ h₂ => simp [map_add, h₁, h₂]
        have hv : ∀ y : C ⊗[B] N,
            TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C) (LinearMap.snd B M N)
              (TensorProduct.AlgebraTensorModule.map (LinearMap.id : C →ₗ[C] C)
                (LinearMap.inr B M N) y) = y := by
          intro y
          induction y using TensorProduct.inductionOn with
          | tmul c n => rfl
          | add y₁ y₂ h₁ h₂ => simp [map_add, h₁, h₂]
        rw [hu, hv, zero_add]))

/-- Base-change equivalence `C ⊗[B] (Fin m → B) ≃ₗ[C] (Fin m → C)`. -/
private noncomputable def tensorPiEquiv {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    (m : ℕ) : (C ⊗[B] (Fin m → B)) ≃ₗ[C] (Fin m → C) := by
  classical
  let fwd : (C ⊗[B] (Fin m → B)) →ₗ[C] (Fin m → C) :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c ↦
          { toFun := fun v i ↦ v i • c
            map_add' := fun v₁ v₂ ↦ by ext i; simp [add_smul]
            map_smul' := fun b v ↦ by ext i; simp [mul_smul] }
        map_add' := fun c₁ c₂ ↦ by ext v i; simp [smul_add]
        map_smul' := fun c₁ c₂ ↦ by ext v i; simp }
  let bwd : (Fin m → C) →ₗ[C] (C ⊗[B] (Fin m → B)) :=
    { toFun := fun w ↦ ∑ i : Fin m, w i ⊗ₜ[B] Pi.single i (1 : B)
      map_add' := fun w₁ w₂ ↦ by simp [TensorProduct.add_tmul, Finset.sum_add_distrib]
      map_smul' := fun c w ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.smul_sum, RingHom.id_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [TensorProduct.smul_tmul', smul_eq_mul] }
  exact LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun w ↦ funext fun j ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, bwd, LinearMap.coe_mk, AddHom.coe_mk,
        map_sum, fwd, TensorProduct.AlgebraTensorModule.lift_apply, Finset.sum_apply]
      simp [Pi.single_apply])
    (by
      apply TensorProduct.AlgebraTensorModule.ext
      intro c v
      change (∑ i : Fin m, (v i • c) ⊗ₜ[B] (Pi.single i (1 : B) : Fin m → B)) = c ⊗ₜ[B] v
      have hterm (i : Fin m) :
          (v i • c) ⊗ₜ[B] (Pi.single i (1 : B) : Fin m → B) =
            c ⊗ₜ[B] (v i • (Pi.single i (1 : B) : Fin m → B)) :=
        TensorProduct.smul_tmul (v i) c (Pi.single i (1 : B) : Fin m → B)
      simp_rw [hterm, ← TensorProduct.tmul_sum]
      congr 1
      ext j
      simp [Finset.sum_apply, Pi.single_apply])

private lemma tensorPiEquiv_symm_single {B C : Type u} [CommRing B] [CommRing C] [Algebra B C]
    {m : ℕ} (k : Fin m) :
    (tensorPiEquiv (B := B) (C := C) m).symm (Pi.single k (1 : C)) =
      (1 : C) ⊗ₜ[B] Pi.single k (1 : B) := by
  classical
  apply (tensorPiEquiv (B := B) (C := C) m).injective
  rw [LinearEquiv.apply_symm_apply]
  ext i
  symm
  change ((Pi.single k (1 : B) : Fin m → B) i) • (1 : C) = (Pi.single k (1 : C) : Fin m → C) i
  by_cases h : i = k <;> simp [h]

/-- Helper 1 for Standard-Smooth Replacement: given an idempotent matrix `eMat` on `B^m` with
`∑ j, eMat k j * eMat j i = eMat k i`, the quotient `C₀ := B[Y₁,…,Yₘ] ⧸ (∑ k, eMat k i * Y_k)` is
smooth over `B`, admits a retraction `ε : C₀ →ₐ[B] B` killing `Y_k`, and its relative differentials
`Ω[C₀⁄B]` are canonically isomorphic to `C₀ ⊗[B] Q` where `Q = ker π`. -/
private lemma exists_stdSmoothBase {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    {m : ℕ}
    (π : (Fin m → B) →ₗ[B] Ω[B⁄A])
    (s : Ω[B⁄A] →ₗ[B] (Fin m → B)) (hπs : ∀ ω, π (s ω) = ω) :
    let Q := LinearMap.ker π
    ∃ (C₀ : Type u) (_ : CommRing C₀) (_ : Algebra B C₀) (_ : Algebra A C₀)
      (_ : IsScalarTower A B C₀) (_ : Algebra.Smooth B C₀)
      (y : Fin m → C₀) (ε : C₀ →ₐ[B] B) (eΩB : Ω[C₀⁄B] ≃ₗ[C₀] (C₀ ⊗[B] Q)),
      (∀ k, ε (y k) = 0) ∧
      ∀ k, eΩB (D B C₀ (y k)) =
        (1 : C₀) ⊗ₜ[B] ⟨Pi.single k (1 : B) - s (π (Pi.single k (1 : B))), by
          change π (Pi.single k (1 : B) - s (π (Pi.single k (1 : B)))) = 0
          rw [map_sub, hπs, sub_self]⟩ := by
  classical
  let e : (Fin m → B) →ₗ[B] (Fin m → B) := s.comp π
  let p : (Fin m → B) →ₗ[B] (Fin m → B) := LinearMap.id - e
  have he_idem (v : Fin m → B) : e (e v) = e v := by
    change s (π (s (π v))) = s (π v)
    rw [hπs]
  have hpe (v : Fin m → B) : p (e v) = 0 := by
    simp only [p, LinearMap.sub_apply, LinearMap.id_apply, he_idem, sub_self]
  let eMat (k j : Fin m) : B := e (Pi.single j 1) k
  have he_apply (v : Fin m → B) (k : Fin m) : e v k = ∑ j, eMat k j * v j := by
    have hv : v = ∑ j, v j • Pi.single j (1 : B) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eMat, mul_comm]
  have heMat_sq (k i : Fin m) : ∑ j, eMat k j * eMat j i = eMat k i := by
    have h1 := congrFun (he_idem (Pi.single i 1)) k
    rw [he_apply] at h1
    exact h1
  let relY : Fin m → MvPolynomial (Fin m) B := fun i ↦ ∑ k, MvPolynomial.C (eMat k i) * X k
  let J : Ideal (MvPolynomial (Fin m) B) := Ideal.span (Set.range relY)
  let C₀ := MvPolynomial (Fin m) B ⧸ J
  let y : Fin m → C₀ := fun k ↦ Ideal.Quotient.mk J (X k)
  let ε : C₀ →ₐ[B] B := Ideal.Quotient.liftₐ J (MvPolynomial.aeval (fun _ : Fin m ↦ (0 : B)))
    fun q hq ↦ by
      have hJ : J ≤ RingHom.ker (MvPolynomial.aeval (fun _ : Fin m ↦ (0 : B))).toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp [relY]
      exact hJ hq
  have hεy (k : Fin m) : ε (y k) = 0 := by
    change MvPolynomial.aeval (fun _ : Fin m ↦ (0 : B)) (X k) = 0
    simp
  have hC₀_fp : Algebra.FinitePresentation B C₀ :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range relY))
  have hC₀_fs : Algebra.FormallySmooth B C₀ := by
    refine Algebra.FormallySmooth.of_comp_surjective fun T _ _ I hI g₀ ↦ ?_
    choose t ht using fun k : Fin m ↦ Ideal.Quotient.mk_surjective (g₀ (y k))
    let t' : Fin m → T := fun k ↦ t k - ∑ j, algebraMap B T (eMat j k) * t j
    have hkill (i : Fin m) : ∑ k, algebraMap B T (eMat k i) * t' k = 0 := by
      simp only [t', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      have hsum : ∀ j : Fin m,
          ∑ k, algebraMap B T (eMat k i) * (algebraMap B T (eMat j k) * t j) =
            algebraMap B T (eMat j i) * t j := fun j ↦ by
        calc ∑ k, algebraMap B T (eMat k i) * (algebraMap B T (eMat j k) * t j)
            = (∑ k, algebraMap B T (eMat j k * eMat k i)) * t j := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun k _ ↦ by rw [map_mul]; ring
          _ = algebraMap B T (∑ k, eMat j k * eMat k i) * t j := by rw [map_sum]
          _ = algebraMap B T (eMat j i) * t j := by rw [heMat_sq j i]
      simp_rw [hsum, sub_self]
    let liftPoly : MvPolynomial (Fin m) B →ₐ[B] T := MvPolynomial.aeval t'
    have hker : ∀ q ∈ J, liftPoly q = 0 := by
      have hle : J ≤ RingHom.ker liftPoly.toRingHom := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        simp only [SetLike.mem_coe, RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
          relY, liftPoly, map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
        exact hkill i
      exact fun q hq ↦ RingHom.mem_ker.mp (hle hq)
    refine ⟨Ideal.Quotient.liftₐ J liftPoly hker, ?_⟩
    refine Ideal.Quotient.algHom_ext B (MvPolynomial.algHom_ext fun k ↦ ?_)
    have hrel0 : ∑ j, algebraMap B (T ⧸ I) (eMat j k) * g₀ (y j) = 0 := by
      have h0 : g₀ (Ideal.Quotient.mk J (relY k)) = 0 := by
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k)), map_zero]
      have h1 : g₀ (Ideal.Quotient.mk J (relY k)) =
          ∑ j, algebraMap B (T ⧸ I) (eMat j k) * g₀ (y j) := by
        simp only [relY, map_sum, map_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        congr 1
        exact AlgHom.commutes g₀ (eMat j k)
      exact h1.symm.trans h0
    change Ideal.Quotient.mk I (liftPoly (X k)) = g₀ (y k)
    simp only [liftPoly, MvPolynomial.aeval_X, t', map_sub, map_sum, map_mul, ht]
    have hmk : ∀ b : B, Ideal.Quotient.mk I (algebraMap B T b) = algebraMap B (T ⧸ I) b :=
      fun _ ↦ rfl
    simp_rw [hmk]
    rw [hrel0, sub_zero]
  have hC₀_smB : Algebra.Smooth B C₀ := ⟨hC₀_fs, hC₀_fp⟩
  let Q := LinearMap.ker π
  have hp_mem (v : Fin m → B) : p v ∈ Q := by
    change π (p v) = 0
    simp only [p, LinearMap.sub_apply, LinearMap.id_apply, map_sub]
    change π v - π (s (π v)) = 0
    rw [hπs, sub_self]
  let pQ : (Fin m → B) →ₗ[B] Q := p.codRestrict Q hp_mem
  have hQ_retract (v : Q) : pQ v.val = v := by
    ext k
    change (v.val - s (π v.val)) k = v.val k
    rw [v.property, map_zero, sub_zero]
  let δPoly : Derivation B (MvPolynomial (Fin m) B) (C₀ ⊗[B] Q) :=
    MvPolynomial.mkDerivation B (fun k : Fin m ↦ (1 : C₀) ⊗ₜ[B] pQ (Pi.single k 1))
  have hδPoly_kill (i : Fin m) : δPoly (relY i) = 0 := by
    have hC (b : B) : δPoly (MvPolynomial.C b) = 0 := Derivation.map_algebraMap δPoly b
    simp only [relY, map_sum, Derivation.leibniz, hC, smul_zero, add_zero, δPoly,
      MvPolynomial.mkDerivation_X]
    have hsmul (k : Fin m) :
        (MvPolynomial.C (eMat k i) : MvPolynomial (Fin m) B) •
            ((1 : C₀) ⊗ₜ[B] pQ (Pi.single k 1)) =
          (1 : C₀) ⊗ₜ[B] (eMat k i • pQ (Pi.single k 1)) := by
      change (algebraMap B C₀ (eMat k i)) • ((1 : C₀) ⊗ₜ[B] pQ (Pi.single k 1)) = _
      rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    simp_rw [hsmul, ← TensorProduct.tmul_sum]
    have hsumQ : ∑ k : Fin m, eMat k i • pQ (Pi.single k 1) = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul, ZeroMemClass.coe_zero]
      change ∑ k : Fin m, eMat k i • p (Pi.single k 1) = 0
      simp_rw [← map_smul]
      rw [← map_sum]
      have : ∑ k : Fin m, eMat k i • Pi.single k (1 : B) = e (Pi.single i 1) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply, eMat]
      rw [this, hpe]
    rw [hsumQ, TensorProduct.tmul_zero]
  have hδPoly_J : ∀ q ∈ J, δPoly q = 0 := by
    intro q hq
    refine Submodule.span_induction (fun r hr ↦ ?_) (by simp)
      (fun a b _ _ ha hb ↦ by simp [ha, hb])
      (fun a b hb hδb ↦ by
        rw [smul_eq_mul, Derivation.leibniz, hδb, smul_zero, zero_add]
        have hzero : Ideal.Quotient.mk J b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
        change (Ideal.Quotient.mk J b) • δPoly a = 0
        rw [hzero, zero_smul]) hq
    obtain ⟨i, rfl⟩ := hr
    exact hδPoly_kill i
  let δC₀Lin : C₀ →ₗ[B] (C₀ ⊗[B] Q) :=
    Submodule.liftQ (J.restrictScalars B) δPoly.toLinearMap fun q hq ↦ hδPoly_J q hq
  let δC₀ : Derivation B C₀ (C₀ ⊗[B] Q) :=
    { toLinearMap := δC₀Lin
      map_one_eq_zero' := by
        change δPoly 1 = 0
        exact δPoly.map_one_eq_zero
      leibniz' := fun a b ↦ by
        obtain ⟨p₁, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨p₂, rfl⟩ := Ideal.Quotient.mk_surjective b
        change δPoly (p₁ * p₂) = _
        exact δPoly.leibniz p₁ p₂ }
  let fwdΩ : Ω[C₀⁄B] →ₗ[C₀] (C₀ ⊗[B] Q) := δC₀.liftKaehlerDifferential
  let bwdΩ : (C₀ ⊗[B] Q) →ₗ[C₀] Ω[C₀⁄B] :=
    TensorProduct.AlgebraTensorModule.lift
      { toFun := fun c ↦
          { toFun := fun q ↦ c • ∑ k, q.val k • D B C₀ (y k)
            map_add' := fun q₁ q₂ ↦ by simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun b q ↦ by
              simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul,
                mul_smul, ← Finset.smul_sum, smul_comm c b] }
        map_add' := fun c₁ c₂ ↦ by ext q; simp [add_smul]
        map_smul' := fun c₁ c₂ ↦ by ext q; simp [mul_smul] }
  have hfwd_y (k : Fin m) : fwdΩ (D B C₀ (y k)) = (1 : C₀) ⊗ₜ[B] pQ (Pi.single k 1) := by
    rw [Derivation.liftKaehlerDifferential_comp_D]
    change δPoly (X k) = _
    simp [δPoly]
  have hfwd_bwd : fwdΩ.comp bwdΩ = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c q
    simp only [LinearMap.comp_apply, LinearMap.id_apply, bwdΩ,
      TensorProduct.AlgebraTensorModule.lift_apply]
    change fwdΩ (c • ∑ k, q.val k • D B C₀ (y k)) = c ⊗ₜ[B] q
    rw [map_smul, map_sum]
    simp_rw [LinearMap.map_smul_of_tower, hfwd_y]
    have hsm (k : Fin m) : (q.val k : B) • ((1 : C₀) ⊗ₜ[B] pQ (Pi.single k 1)) =
        (1 : C₀) ⊗ₜ[B] (q.val k • pQ (Pi.single k 1)) :=
      (TensorProduct.tmul_smul (q.val k) (1 : C₀) (pQ (Pi.single k 1))).symm
    simp_rw [hsm, ← TensorProduct.tmul_sum]
    have hsum : ∑ k : Fin m, q.val k • pQ (Pi.single k 1) = q := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, SetLike.val_smul]
      change ∑ k : Fin m, q.val k • p (Pi.single k 1) = q.val
      simp_rw [← map_smul]
      rw [← map_sum]
      have hqvec : ∑ k : Fin m, q.val k • Pi.single k (1 : B) = q.val := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [hqvec]
      exact congrArg Subtype.val (hQ_retract q)
    rw [hsum, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have hbwd_fwd : bwdΩ.comp fwdΩ = LinearMap.id := by
    ext c
    obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective c
    induction q using MvPolynomial.induction_on with
    | C b =>
      change bwdΩ (fwdΩ (D B C₀ (algebraMap B C₀ b))) = D B C₀ (algebraMap B C₀ b)
      simp [Derivation.map_algebraMap]
    | add p₁ p₂ h₁ h₂ =>
      simp only [map_add] at h₁ h₂ ⊢
      rw [h₁, h₂]
    | mul_X p₁ k hp₁ =>
      change bwdΩ (fwdΩ (D B C₀ (Ideal.Quotient.mk J (p₁ * X k)))) =
        D B C₀ (Ideal.Quotient.mk J (p₁ * X k))
      rw [map_mul, Derivation.leibniz, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
      have hp₁' : bwdΩ (fwdΩ (D B C₀ (Ideal.Quotient.mk J p₁))) =
          D B C₀ (Ideal.Quotient.mk J p₁) := hp₁
      rw [hp₁']
      congr 2
      change bwdΩ (fwdΩ (D B C₀ (y k))) = D B C₀ (y k)
      rw [hfwd_y]
      simp only [bwdΩ, TensorProduct.AlgebraTensorModule.lift_apply]
      change (1 : C₀) • ∑ j, (pQ (Pi.single k (1 : B))).val j • D B C₀ (y j) = D B C₀ (y k)
      rw [one_smul]
      have hterm (j : Fin m) :
          (pQ (Pi.single k (1 : B))).val j = (if j = k then 1 else 0) - eMat j k := by
        change ((Pi.single k (1 : B) : Fin m → B) - e (Pi.single k 1)) j = _
        simp [Pi.single_apply, eMat]
      simp_rw [hterm, sub_smul, Finset.sum_sub_distrib]
      have h1 : ∑ j : Fin m, (if j = k then (1 : B) else 0) • D B C₀ (y j) = D B C₀ (y k) := by
        simp
      have h2 : ∑ j : Fin m, eMat j k • D B C₀ (y j) = 0 := by
        have hrel : Ideal.Quotient.mk J (relY k) = 0 :=
          Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self k))
        have hd := congrArg (D B C₀) hrel
        simp only [relY, map_sum, map_mul, Derivation.leibniz, map_zero] at hd
        have h0 (j : Fin m) : D B C₀ (Ideal.Quotient.mk J (MvPolynomial.C (eMat j k))) = 0 :=
          Derivation.map_algebraMap (D B C₀) (eMat j k)
        simp_rw [h0, smul_zero, add_zero] at hd
        have hsm (j : Fin m) :
            eMat j k • D B C₀ (y j) =
              Ideal.Quotient.mk J (MvPolynomial.C (eMat j k)) • D B C₀ (y j) :=
          (algebraMap_smul C₀ (eMat j k) (D B C₀ (y j))).symm
        simp_rw [hsm]
        exact hd
      rw [h1, h2, sub_zero]
  let eΩB : Ω[C₀⁄B] ≃ₗ[C₀] (C₀ ⊗[B] Q) := LinearEquiv.ofLinearMap fwdΩ bwdΩ hfwd_bwd hbwd_fwd
  exact ⟨C₀, inferInstance, inferInstance, inferInstance, inferInstance, hC₀_smB, y, ε, eΩB,
    hεy, fun k ↦ hfwd_y k⟩

/-- Helper 2 for Standard-Smooth Replacement: splitting the Jacobi–Zariski sequence produces a
free trivialization `Ω[C₀⁄A] ≃ₗ[C₀] (Fin m → C₀)`. -/
private noncomputable def stdSmoothOmegaEquiv {A B C₀ : Type u} [CommRing A] [CommRing B]
    [CommRing C₀] [Algebra A B] [Algebra B C₀] [Algebra A C₀] [IsScalarTower A B C₀]
    [Algebra.Smooth B C₀] {m : ℕ}
    (π : (Fin m → B) →ₗ[B] Ω[B⁄A]) (s : Ω[B⁄A] →ₗ[B] (Fin m → B))
    (hπs : ∀ ω, π (s ω) = ω)
    (eΩB : Ω[C₀⁄B] ≃ₗ[C₀] (C₀ ⊗[B] LinearMap.ker π)) :
    Ω[C₀⁄A] ≃ₗ[C₀] (Fin m → C₀) := by
  classical
  let Q := LinearMap.ker π
  let p : (Fin m → B) →ₗ[B] (Fin m → B) := LinearMap.id - s.comp π
  have hp_mem (v : Fin m → B) : p v ∈ Q := by
    change π (v - s (π v)) = 0
    rw [map_sub, hπs, sub_self]
  let pQ : (Fin m → B) →ₗ[B] Q := p.codRestrict Q hp_mem
  have hQ_retract (v : Q) : pQ v.val = v := by
    ext k
    change (v.val - s (π v.val)) k = v.val k
    rw [v.property, map_zero, sub_zero]
  let eSplitB : (Ω[B⁄A] × Q) ≃ₗ[B] (Fin m → B) :=
    LinearEquiv.ofLinearMap
      (LinearMap.coprod s Q.subtype)
      (LinearMap.prod π pQ)
      (LinearMap.ext fun v ↦ funext fun k ↦ by
        simp only [LinearMap.comp_apply, LinearMap.coprod_apply, LinearMap.prod_apply,
          LinearMap.id_apply, Submodule.coe_subtype, Pi.add_apply]
        change s (π v) k + (v - s (π v)) k = v k
        simp)
      (LinearMap.ext fun ⟨ω, q⟩ ↦ Prod.ext
        (by
          change π (s ω + q.val) = ω
          rw [map_add, hπs, q.property, add_zero])
        (by
          change pQ (s ω + q.val) = q
          rw [map_add, hQ_retract]
          have hps : pQ (s ω) = 0 := by
            apply Subtype.ext
            change s ω - s (π (s ω)) = 0
            rw [hπs, sub_self]
          rw [hps, zero_add]))
  have hinj : Function.Injective (KaehlerDifferential.mapBaseChange A B C₀) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro w hw
    have hmem : w ∈ LinearMap.range (Algebra.H1Cotangent.δ A B C₀) :=
      (Algebra.H1Cotangent.exact_δ_mapBaseChange A B C₀ w).mp hw
    obtain ⟨z, rfl⟩ := hmem
    rw [Subsingleton.elim z 0, map_zero]
    exact Submodule.zero_mem ⊥
  have hprojQ : Module.Projective C₀ Ω[C₀⁄B] := by
    have : Module.Projective B Q :=
      Module.Projective.of_split Q.subtype pQ (LinearMap.ext hQ_retract)
    have : Module.Projective C₀ (C₀ ⊗[B] Q) := inferInstance
    exact Module.Projective.of_equiv eΩB.symm
  let σ : Ω[C₀⁄B] →ₗ[C₀] Ω[C₀⁄A] :=
    (Module.projective_lifting_property (KaehlerDifferential.map A B C₀ C₀)
      LinearMap.id (KaehlerDifferential.map_surjective A B C₀)).choose
  have hσ : (KaehlerDifferential.map A B C₀ C₀).comp σ = LinearMap.id :=
    (Module.projective_lifting_property (KaehlerDifferential.map A B C₀ C₀)
      LinearMap.id (KaehlerDifferential.map_surjective A B C₀)).choose_spec
  have hmapσ (ω : Ω[C₀⁄B]) : KaehlerDifferential.map A B C₀ C₀ (σ ω) = ω :=
    LinearMap.congr_fun hσ ω
  let mapBC := KaehlerDifferential.mapBaseChange A B C₀
  have hmem_range (ω : Ω[C₀⁄A]) : ω - σ (KaehlerDifferential.map A B C₀ C₀ ω) ∈
      LinearMap.range mapBC := by
    rw [KaehlerDifferential.range_mapBaseChange A B C₀, LinearMap.mem_ker, map_sub, hmapσ, sub_self]
  let proj₁ : Ω[C₀⁄A] →ₗ[C₀] (C₀ ⊗[B] Ω[B⁄A]) :=
    (LinearEquiv.ofInjective mapBC hinj).symm.toLinearMap.comp
      ((LinearMap.id - σ.comp (KaehlerDifferential.map A B C₀ C₀)).codRestrict
        (LinearMap.range mapBC) hmem_range)
  have hmapBC_proj₁ (ω : Ω[C₀⁄A]) :
      mapBC (proj₁ ω) = ω - σ (KaehlerDifferential.map A B C₀ C₀ ω) := by
    change mapBC ((LinearEquiv.ofInjective mapBC hinj).symm
      ⟨ω - σ (KaehlerDifferential.map A B C₀ C₀ ω), hmem_range ω⟩) = _
    have h1 := LinearEquiv.apply_symm_apply (LinearEquiv.ofInjective mapBC hinj)
      ⟨ω - σ (KaehlerDifferential.map A B C₀ C₀ ω), hmem_range ω⟩
    exact congrArg Subtype.val h1
  let eJZ : Ω[C₀⁄A] ≃ₗ[C₀] (C₀ ⊗[B] Ω[B⁄A]) × (C₀ ⊗[B] Q) :=
    LinearEquiv.ofLinearMap
      (LinearMap.prod proj₁ (eΩB.toLinearMap.comp (KaehlerDifferential.map A B C₀ C₀)))
      (LinearMap.coprod mapBC (σ.comp eΩB.symm.toLinearMap))
      (LinearMap.ext fun ⟨u, v⟩ ↦ Prod.ext
        (by
          change proj₁ (mapBC u + σ (eΩB.symm v)) = u
          apply hinj
          rw [hmapBC_proj₁, map_add]
          have h1 : KaehlerDifferential.map A B C₀ C₀ (mapBC u) = 0 :=
            (KaehlerDifferential.exact_mapBaseChange_map A B C₀ _).mpr ⟨u, rfl⟩
          rw [h1, hmapσ, zero_add, add_sub_cancel_right])
        (by
          change eΩB (KaehlerDifferential.map A B C₀ C₀ (mapBC u + σ (eΩB.symm v))) = v
          rw [map_add]
          have h1 : KaehlerDifferential.map A B C₀ C₀ (mapBC u) = 0 :=
            (KaehlerDifferential.exact_mapBaseChange_map A B C₀ _).mpr ⟨u, rfl⟩
          rw [h1, hmapσ, zero_add, LinearEquiv.apply_symm_apply]))
      (LinearMap.ext fun ω ↦ by
        change mapBC (proj₁ ω) + σ (eΩB.symm (eΩB (KaehlerDifferential.map A B C₀ C₀ ω))) = ω
        rw [hmapBC_proj₁, LinearEquiv.symm_apply_apply, sub_add_cancel])
  let eBase : (C₀ ⊗[B] (Ω[B⁄A] × Q)) ≃ₗ[C₀] (Fin m → C₀) :=
    (TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C₀ C₀) eSplitB).trans
      (tensorPiEquiv (B := B) (C := C₀) m)
  exact eJZ.trans (tensorProdRight.trans eBase)

/-- Helper 3 for Standard-Smooth Replacement: inverting the determinant `h` of the matrix of
`d(x_j + y_j)` yields a standard smooth `A`-algebra `C` factoring `f`. -/
private lemma exists_isStandardSmooth_of_freeOmega {A B C₀ R : Type u} [CommRing A] [CommRing B]
    [CommRing C₀] [CommRing R] [Algebra A B] [Algebra B C₀] [Algebra A C₀] [Algebra A R]
    [IsScalarTower A B C₀] [Algebra.Smooth A C₀] {m : ℕ}
    (f : B →ₐ[A] R) (ε : C₀ →ₐ[B] B) (ψ : Ω[C₀⁄A] ≃ₗ[C₀] (Fin m → C₀))
    (z : Fin m → C₀) (ρ : Ω[C₀⁄A] →ₛₗ[ε.toRingHom] (Fin m → B))
    (hρ_z : ∀ j, ρ (D A C₀ (z j)) = Pi.single j 1) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (k : C →ₐ[A] R),
      Algebra.IsStandardSmooth A C ∧ k.comp g = f := by
  classical
  let Φ : (Fin m → C₀) →ₗ[C₀] Ω[C₀⁄A] :=
    LinearMap.lsum C₀ (fun _ : Fin m ↦ C₀) C₀ fun j ↦
      LinearMap.toSpanSingleton C₀ Ω[C₀⁄A] (D A C₀ (z j))
  have hΦ_single (j : Fin m) : Φ (Pi.single j 1) = D A C₀ (z j) := by simp [Φ]
  let L : (Fin m → C₀) →ₗ[C₀] (Fin m → C₀) := ψ.toLinearMap.comp Φ
  let h : C₀ := LinearMap.det L
  let M : Matrix (Fin m) (Fin m) C₀ := LinearMap.toMatrix' L
  have hdetM : M.det = h := LinearMap.det_toMatrix' L
  have hDj (j : Fin m) : D A C₀ (z j) = ∑ k : Fin m, M k j • ψ.symm (Pi.single k 1) := by
    have hL : L (Pi.single j 1) = ∑ k : Fin m, M k j • Pi.single k 1 := by
      ext k
      simp [M, Finset.sum_apply, Pi.single_apply]
    calc D A C₀ (z j) = ψ.symm (L (Pi.single j 1)) := by
            rw [← hΦ_single j]; exact (ψ.symm_apply_apply _).symm
      _ = ψ.symm (∑ k : Fin m, M k j • Pi.single k 1) := by rw [hL]
      _ = ∑ k : Fin m, M k j • ψ.symm (Pi.single k 1) := by simp
  let N : Matrix (Fin m) (Fin m) B := Matrix.of fun i k ↦ (ρ (ψ.symm (Pi.single k 1))) i
  have hNM : N * ε.toRingHom.mapMatrix M = 1 := by
    ext i j
    have hρj := congrArg ρ (hDj j)
    rw [hρ_z j, map_sum] at hρj
    have hcoord := congrFun hρj i
    simp only [Finset.sum_apply, LinearMap.map_smulₛₗ, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply] at hcoord
    rw [Matrix.mul_apply, Matrix.one_apply]
    convert hcoord.symm using 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [N, RingHom.mapMatrix_apply, mul_comm]
  have hunit_εh : IsUnit (ε h) := by
    have hdet1 := congrArg Matrix.det hNM
    rw [Matrix.det_mul, Matrix.det_one, ← RingHom.map_det, hdetM] at hdet1
    exact ⟨⟨ε h, N.det, by rw [mul_comm]; exact hdet1, hdet1⟩, rfl⟩
  let C := Localization.Away h
  have : Algebra.Smooth C₀ C := smooth_localizationAway h
  have : Algebra.Smooth A C := Algebra.Smooth.comp A C₀ C
  have : Algebra.FinitePresentation A C := inferInstance
  have : Subsingleton (Algebra.H1Cotangent A C) := inferInstance
  let g : B →ₐ[A] C := (IsScalarTower.toAlgHom A C₀ C).comp (IsScalarTower.toAlgHom A B C₀)
  let εC : C →ₐ[B] B := IsLocalization.Away.liftAlgHom h (f := ε) hunit_εh
  let k : C →ₐ[A] R := f.comp (εC.restrictScalars A)
  have hkg : k.comp g = f := by
    ext b
    change f (εC (algebraMap C₀ C (algebraMap B C₀ b))) = f b
    rw [IsLocalization.Away.liftAlgHom_apply, IsLocalization.Away.lift_eq]
    exact congrArg f (AlgHom.commutes ε b)
  have hmapBC_C_bij : Function.Bijective (KaehlerDifferential.mapBaseChange A C₀ C) := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro w hw
      have hmem : w ∈ LinearMap.range (Algebra.H1Cotangent.δ A C₀ C) :=
        (Algebra.H1Cotangent.exact_δ_mapBaseChange A C₀ C w).mp hw
      obtain ⟨u, rfl⟩ := hmem
      rw [Subsingleton.elim u 0, map_zero]
      exact Submodule.zero_mem ⊥
    · rw [← LinearMap.range_eq_top, KaehlerDifferential.range_mapBaseChange A C₀ C,
        _root_.eq_top_iff]
      intro ω _
      rw [LinearMap.mem_ker]
      exact Subsingleton.elim _ 0
  let eΩC : (C ⊗[C₀] Ω[C₀⁄A]) ≃ₗ[C] Ω[C⁄A] :=
    LinearEquiv.ofBijective (KaehlerDifferential.mapBaseChange A C₀ C) hmapBC_C_bij
  let MC : Matrix (Fin m) (Fin m) C := (algebraMap C₀ C).mapMatrix M
  have hunit_MC : IsUnit MC := by
    rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det, hdetM]
    exact IsLocalization.Away.algebraMap_isUnit h
  let uMC : (Matrix (Fin m) (Fin m) C)ˣ := hunit_MC.unit
  have huMC : (uMC : Matrix (Fin m) (Fin m) C) = MC := hunit_MC.unit_spec
  let LC : (Fin m → C) ≃ₗ[C] (Fin m → C) :=
    LinearEquiv.ofLinearMap (Matrix.mulVecLin (uMC : Matrix (Fin m) (Fin m) C))
      (Matrix.mulVecLin (↑uMC⁻¹ : Matrix (Fin m) (Fin m) C))
      (by rw [← Matrix.mulVecLin_mul, Units.mul_inv, Matrix.mulVecLin_one])
      (by rw [← Matrix.mulVecLin_mul, Units.inv_mul, Matrix.mulVecLin_one])
  let eC : (Fin m → C) ≃ₗ[C] Ω[C⁄A] :=
    LC.trans ((tensorPiEquiv (B := C₀) (C := C) m).symm.trans
      ((TensorProduct.AlgebraTensorModule.congr (LinearEquiv.refl C C) ψ.symm).trans eΩC))
  let bC : Module.Basis (Fin m) C Ω[C⁄A] := Module.Basis.ofEquivFun eC.symm
  have hbC : Set.range bC ⊆ Set.range (D A C) := by
    rintro _ ⟨j, rfl⟩
    refine ⟨algebraMap C₀ C (z j), ?_⟩
    have hbj : bC j = eC (Pi.single j 1) := by
      apply eC.symm.injective
      simp [bC]
    rw [hbj]
    have hLCj : LC (Pi.single j 1) = ∑ k : Fin m, algebraMap C₀ C (M k j) • Pi.single k 1 := by
      ext k
      simp [LC, huMC, MC, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.single_apply,
        RingHom.mapMatrix_apply, Algebra.smul_def]
    have heval : eC (Pi.single j 1) = eΩC ((1 : C) ⊗ₜ[C₀] D A C₀ (z j)) := by
      simp only [eC, LinearEquiv.trans_apply, hLCj, map_sum, map_smul, hDj j,
        TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [tensorPiEquiv_symm_single]
      change (algebraMap C₀ C (M k j)) •
          eΩC ((1 : C) ⊗ₜ[C₀] ψ.symm (Pi.single k 1)) =
        eΩC ((1 : C) ⊗ₜ[C₀] (M k j • ψ.symm (Pi.single k 1)))
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    rw [heval]
    symm
    change KaehlerDifferential.mapBaseChange A C₀ C ((1 : C) ⊗ₜ[C₀] D A C₀ (z j)) = _
    rw [KaehlerDifferential.mapBaseChange_tmul, one_smul, KaehlerDifferential.map_D]
  exact ⟨C, inferInstance, inferInstance, g, k,
    Algebra.IsStandardSmooth.of_basis_kaehlerDifferential bC hbC, hkg⟩

/-- Given a smooth `A`-algebra `B` and `f : B →ₐ[A] R`, there is a **standard smooth**
`A`-algebra `C` factoring `f` (in fact with a `B`-algebra retraction `C →ₐ[B] B`). -/
theorem exists_isStandardSmooth_factorization {A B R : Type u} [CommRing A] [CommRing B]
    [CommRing R] [Algebra A B] [Algebra A R] [Algebra.Smooth A B] (f : B →ₐ[A] R) :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (g : B →ₐ[A] C) (k : C →ₐ[A] R),
      Algebra.IsStandardSmooth A C ∧ k.comp g = f := by
  classical
  obtain ⟨m, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp
    (inferInstance : Algebra.FiniteType A B)
  let x : Fin m → B := fun i ↦ φ (X i)
  let π : (Fin m → B) →ₗ[B] Ω[B⁄A] :=
    LinearMap.lsum B (fun _ : Fin m ↦ B) B fun j ↦ LinearMap.toSpanSingleton B Ω[B⁄A] (D A B (x j))
  have hπ_single (j : Fin m) : π (Pi.single j (1 : B)) = D A B (x j) := by simp [π]
  have hπ_surj : Function.Surjective π := by
    rw [← LinearMap.range_eq_top, _root_.eq_top_iff]
    have hspan : Submodule.span B (Set.range (D A B ∘ x)) = ⊤ := by
      rw [_root_.eq_top_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨b, rfl⟩
      obtain ⟨p, rfl⟩ := hφ b
      induction p using MvPolynomial.induction_on with
      | C a =>
        have : φ (MvPolynomial.C a) = algebraMap A B a := AlgHom.commutes φ a
        rw [this, Derivation.map_algebraMap]
        exact Submodule.zero_mem _
      | add p₁ p₂ h₁ h₂ =>
        rw [map_add, map_add]
        exact Submodule.add_mem _ h₁ h₂
      | mul_X p j hp =>
        rw [map_mul, Derivation.leibniz]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ ?_) (Submodule.smul_mem _ _ hp)
        exact Submodule.subset_span ⟨j, rfl⟩
    rw [← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨Pi.single j 1, hπ_single j⟩
  obtain ⟨s, hs⟩ := Module.projective_lifting_property π LinearMap.id hπ_surj
  have hπs (ω : Ω[B⁄A]) : π (s ω) = ω := LinearMap.congr_fun hs ω
  obtain ⟨C₀, _, _, _, _, _, y, ε, eΩB, hεy, heΩB_y⟩ := exists_stdSmoothBase π s hπs
  have : Algebra.Smooth A C₀ := Algebra.Smooth.comp A B C₀
  let ψ : Ω[C₀⁄A] ≃ₗ[C₀] (Fin m → C₀) := stdSmoothOmegaEquiv π s hπs eΩB
  let z : Fin m → C₀ := fun j ↦ algebraMap B C₀ (x j) + y j
  have hρ₁ : ∃ ρ₁ : Ω[C₀⁄A] →ₛₗ[ε.toRingHom] Ω[B⁄A],
      ∀ c : C₀, ρ₁ (D A C₀ c) = D A B (ε c) := by
    let : Algebra C₀ B := ε.toRingHom.toAlgebra
    have : IsScalarTower A C₀ B := IsScalarTower.of_algebraMap_eq fun a ↦ by
      change algebraMap A B a = ε (algebraMap A C₀ a)
      simp [IsScalarTower.algebraMap_apply A B C₀, AlgHom.commutes]
    refine ⟨{ toFun := KaehlerDifferential.map A A C₀ B
              map_add' := map_add _
              map_smul' := fun c ω ↦ (KaehlerDifferential.map A A C₀ B).map_smul c ω }, fun c ↦ ?_⟩
    exact KaehlerDifferential.map_D A A C₀ B c
  obtain ⟨ρ₁, hρ₁D⟩ := hρ₁
  let Q := LinearMap.ker π
  let εEvalQLin : (C₀ ⊗[B] Q) →ₗ[B] Q :=
    _root_.TensorProduct.lift
      { toFun := fun c ↦ ε c • LinearMap.id (R := B) (M := Q)
        map_add' := fun c₁ c₂ ↦ by ext q; simp [add_smul]
        map_smul' := fun b c ↦ by
          ext q
          simp only [LinearMap.smul_apply, LinearMap.id_apply, RingHom.id_apply, map_smul,
            smul_eq_mul, mul_smul] }
  let εEvalQ : (C₀ ⊗[B] Q) →ₛₗ[ε.toRingHom] Q :=
    { toFun := εEvalQLin
      map_add' := map_add _
      map_smul' := fun c x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul c' q =>
          change εEvalQLin ((c * c') ⊗ₜ[B] q) = ε c • εEvalQLin (c' ⊗ₜ[B] q)
          simp [εEvalQLin, map_mul, mul_smul]
        | add x₁ x₂ h₁ h₂ => simp [smul_add, h₁, h₂] }
  let ρ₂ : Ω[C₀⁄A] →ₛₗ[ε.toRingHom] Q :=
    εEvalQ.comp (eΩB.toLinearMap.comp (KaehlerDifferential.map A B C₀ C₀))
  let ρ : Ω[C₀⁄A] →ₛₗ[ε.toRingHom] (Fin m → B) := (s.comp ρ₁) + (Q.subtype.comp ρ₂)
  have hρ_z (j : Fin m) : ρ (D A C₀ (z j)) = Pi.single j 1 := by
    have h1 : ρ₁ (D A C₀ (z j)) = D A B (x j) := by
      rw [hρ₁D]
      simp [z, map_add, AlgHom.commutes, hεy]
    have h2 : (ρ₂ (D A C₀ (z j))).val = Pi.single j 1 - s (π (Pi.single j 1)) := by
      change (εEvalQ (eΩB (KaehlerDifferential.map A B C₀ C₀
        (D A C₀ (algebraMap B C₀ (x j) + y j))))).val = _
      rw [KaehlerDifferential.map_D, Algebra.algebraMap_self, RingHom.id_apply, map_add,
        Derivation.map_algebraMap, zero_add, heΩB_y]
      change (εEvalQLin ((1 : C₀) ⊗ₜ[B] ⟨Pi.single j 1 - s (π (Pi.single j 1)), _⟩)).val = _
      simp [εEvalQLin]
    change s (ρ₁ (D A C₀ (z j))) + (ρ₂ (D A C₀ (z j))).val = Pi.single j 1
    rw [h1, h2, ← hπ_single j]
    exact add_sub_cancel _ _
  exact exists_isStandardSmooth_of_freeOmega f ε ψ z ρ hρ_z

end StandardSmoothReplacement

/-! ### 4. Positive and Negative Witnesses -/

/-- Positive witness: the polynomial ring `ℤ[X]` has the smooth factorization property over `ℤ`. -/
theorem hasSmoothFactorization_int_mvPolynomial :
    HasSmoothFactorization ℤ (MvPolynomial (Fin 1) ℤ) :=
  .of_smooth

/-- Negative witness: `ℤ ⧸ (2)` does not have the smooth factorization property over `ℤ`, since
every smooth `ℤ`-algebra is flat over `ℤ` and hence has no `2`-torsion. -/
theorem not_hasSmoothFactorization_int_quot_two :
    ¬ HasSmoothFactorization ℤ (ℤ ⧸ Ideal.span {(2 : ℤ)}) := by
  intro h
  let B := ℤ ⧸ Ideal.span {(2 : ℤ)}
  have : Algebra.FinitePresentation ℤ B :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span_singleton (2 : ℤ))
  obtain ⟨C, _, hAlgC, g, k, hsm, _⟩ := h B (AlgHom.id ℤ B)
  have : Module.Flat ℤ C := by
    convert @Algebra.Smooth.flat ℤ C _ _ hAlgC hsm
    exact Subsingleton.elim _ _
  have htwoB : (2 : ℤ) • (1 : B) = 0 := by
    change Ideal.Quotient.mk (Ideal.span {(2 : ℤ)}) (2 * 1) = 0
    rw [mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton (2 : ℤ)))
  have htwoC : (2 : ℤ) • (1 : C) = 0 := by
    have h1 := congrArg g htwoB
    rw [map_zsmul, map_one, map_zero] at h1
    exact h1
  have htriv : Module.IsTrivialRelation (fun _ : Fin 1 ↦ (2 : ℤ)) (fun _ : Fin 1 ↦ (1 : C)) :=
    Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (by simpa using htwoC)
  obtain ⟨s, c, x, hx, hc⟩ := htriv
  have hc0 : ∀ j : Fin s, c 0 j = 0 := fun j ↦ by
    have hj := hc j
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hj
    omega
  have h1C : (1 : C) = 0 := by simpa [hc0] using hx 0
  have h1B : (1 : B) = 0 := by
    have h1 := congrArg k h1C
    rw [map_one, map_zero] at h1
    exact h1
  have hmem : (1 : ℤ) ∈ Ideal.span {(2 : ℤ)} := Ideal.Quotient.eq_zero_iff_mem.mp h1B
  rw [Ideal.mem_span_singleton] at hmem
  obtain ⟨q, hq⟩ := hmem
  omega

end Algebra

module

public import PaperLib.LinearAlgebra.Determinant.ProjectiveExact
public import PaperLib.RingTheory.Norm.Projective
public import TauCeti.LinearAlgebra.ExteriorPower.Basic

import PaperLib.LinearAlgebra.Charpoly.Algebraic
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.ExteriorPower.BaseChange
import TauCeti.LinearAlgebra.ExteriorPower.Trace
import TauCeti.LinearAlgebra.Pi

/-!
# Exact-Sequence Multiplicativity, Direct-Sum Products, and Exterior-Power Trace Expansions

This file establishes multiplicativity of characteristic polynomials, reversed characteristic
polynomials, and determinants across short exact sequences, intertwining maps, finite products, and
external/internal direct sums, together with the exterior-power trace expansion of characteristic
polynomial coefficients over arbitrary commutative rings:

1. **Short-exact multiplicativity and Fowler–Guest intertwining identities**:
   - Across any short exact sequence `0 → N →[i] M →[π] Q → 0` over a commutative ring `R` with
     intertwined endomorphisms (`fM ∘ₗ i = i ∘ₗ fN`, `π ∘ₗ fM = fQ ∘ₗ π`),
     `LinearMap.projectiveDet_eq_mul_of_exact` and `LinearMap.projectiveCharpolyRev_eq_mul_of_exact`
     on finitely generated projective modules, and `LinearMap.det_eq_mul_of_exact` and
     `LinearMap.charpoly_eq_mul_of_exact` on finite free modules.
   - For any linear map `T : V₁ →ₗ[R] V₂` intertwining `f₁` and `f₂` (`f₂ ∘ₗ T = T ∘ₗ f₁`), the
     Fowler–Guest characteristic-polynomial balance
     `f₁.charpoly * coker.charpoly = ker.charpoly * f₂.charpoly` over fields
     (`LinearMap.charpoly_mul_charpoly_coker_eq_charpoly_ker_mul_charpoly`) and over commutative
     rings when the subquotients are finite free, plus injectivity/surjectivity divisibility
     (`LinearMap.charpoly_dvd_of_injective_intertwining`,
     `LinearMap.charpoly_dvd_of_surjective_intertwining`).
2. **Finite products, external direct sums, and internal decompositions**:
   `LinearMap.projectiveCharpolyRev_piMap`, `DirectSum.charpoly_lmap`,
   `DirectSum.projectiveCharpolyRev_lmap`, `DirectSum.projectiveDet_lmap`, `DirectSum.det_lmap`,
   `LinearMap.charpoly_of_isInternal`, `LinearMap.projectiveCharpolyRev_of_isInternal`,
   `LinearMap.projectiveDet_of_isInternal`, and `LinearMap.det_of_isInternal`.
3. **Exterior-power trace expansion of `projectiveCharpolyRev` and `charpoly`**:
   `(f.projectiveCharpolyRev).coeff k = (-1) ^ k * projectiveTrace R (⋀[R]^k M)
   (exteriorPower.map k f)` on any finitely generated projective `R`-module `M`, polynomial
   generating expansion when local ranks are bounded by `n`, finite-free `charpoly` coefficient and
   polynomial trace expansions, and concrete non-split integral short-exact (`2 × 2`) and
   exterior-power (`3 × 3`) witnesses.

## Main declarations

* `LinearMap.projectiveDet_prodMap_add_inl_comp_snd`,
  `LinearMap.projectiveCharpolyRev_prodMap_add_inl_comp_snd`,
  `LinearMap.projectiveDet_eq_mul_of_exact`, `LinearMap.projectiveCharpolyRev_eq_mul_of_exact`,
  `LinearMap.det_eq_mul_of_exact`
* `LinearMap.charpoly_mul_charpoly_coker_eq_charpoly_ker_mul_charpoly_of_free`,
  `LinearMap.charpoly_mul_charpoly_coker_eq_charpoly_ker_mul_charpoly`,
  `LinearMap.charpoly_dvd_of_injective_intertwining_of_free`,
  `LinearMap.charpoly_dvd_of_surjective_intertwining_of_free`,
  `LinearMap.charpoly_dvd_of_injective_intertwining`,
  `LinearMap.charpoly_dvd_of_surjective_intertwining`
* `LinearMap.projectiveCharpolyRev_piMap`,
  `DirectSum.projectiveCharpolyRev_lmap`,
  `DirectSum.projectiveDet_lmap`, `DirectSum.det_lmap`,
  `LinearMap.charpoly_of_isInternal`, `LinearMap.projectiveCharpolyRev_of_isInternal`,
  `LinearMap.projectiveDet_of_isInternal`, `LinearMap.det_of_isInternal`
* `LinearMap.coeff_projectiveCharpolyRev_eq_sign_projectiveTrace_exteriorPower`,
  `LinearMap.projectiveCharpolyRev_eq_sum_projectiveTrace_exteriorPower`,
  `LinearMap.coeff_charpoly_sub_eq_sign_trace_exteriorPower`,
  `LinearMap.charpoly_eq_sum_trace_exteriorPower`
* `LinearMap.non_split_shear_short_exact_int_witness`,
  `LinearMap.exteriorPower_trace_fin_three_int_witness`
-/

@[expose] public section

open Polynomial
open scoped TensorProduct DirectSum PaperLib.Module.Projective

namespace LinearMap

/-! ### Short-exact multiplicativity and Fowler–Guest intertwining formulas -/

section ProjectiveBlockUpper

variable {R A C : Type*} [CommRing R]
  [AddCommGroup A] [Module R A] [Module.Finite R A] [Module.Projective R A]
  [AddCommGroup C] [Module R C] [Module.Finite R C] [Module.Projective R C]

/-- On `A × C` with `A` and `C` finitely generated projective over `R`, the projective determinant
of a block upper-triangular endomorphism `fA.prodMap fC + inl ∘ u ∘ snd` is the product
`projectiveDet fA * projectiveDet fC`. -/
theorem projectiveDet_prodMap_add_inl_comp_snd
    (fA : Module.End R A) (fC : Module.End R C) (u : C →ₗ[R] A) :
    projectiveDet (fA.prodMap fC + inl R A C ∘ₗ u ∘ₗ snd R A C) =
      projectiveDet fA * projectiveDet fC := by
  obtain ⟨m, πA, σA, -, -, hA⟩ := Module.Finite.exists_comp_eq_id_of_projective R A
  obtain ⟨n, πC, σC, -, -, hC⟩ := Module.Finite.exists_comp_eq_id_of_projective R C
  have hAC : (πA.prodMap πC) ∘ₗ (σA.prodMap σC) = id :=
    LinearMap.ext fun p ↦ Prod.ext (congr($hA p.1)) (congr($hC p.2))
  let bA := Pi.basisFun R (Fin m)
  let bC := Pi.basisFun R (Fin n)
  rw [projectiveDet_eq_det_of_comp_eq_id _ _ hAC,
    projectiveDet_eq_det_of_comp_eq_id πA σA hA,
    projectiveDet_eq_det_of_comp_eq_id πC σC hC,
    ← det_toMatrix (bA.prod bC), ← det_toMatrix bA, ← det_toMatrix bC]
  set gA := σA ∘ₗ fA ∘ₗ πA + (1 - σA ∘ₗ πA)
  set gC := σC ∘ₗ fC ∘ₗ πC + (1 - σC ∘ₗ πC)
  have hop : (σA.prodMap σC) ∘ₗ (fA.prodMap fC + inl R A C ∘ₗ u ∘ₗ snd R A C) ∘ₗ
        (πA.prodMap πC) + (1 - (σA.prodMap σC) ∘ₗ (πA.prodMap πC)) =
      gA.prodMap gC + inl R (Fin m → R) (Fin n → R) ∘ₗ (σA ∘ₗ u ∘ₗ πC) ∘ₗ
        snd R (Fin m → R) (Fin n → R) := by
    refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · simp [gA]
      abel
    · simp [gC]
  rw [hop]
  have hmat : toMatrix (bA.prod bC) (bA.prod bC)
      (gA.prodMap gC + inl R _ _ ∘ₗ (σA ∘ₗ u ∘ₗ πC) ∘ₗ snd R _ _) =
      Matrix.fromBlocks (toMatrix bA bA gA)
        (toMatrix bC bA (σA ∘ₗ u ∘ₗ πC)) 0 (toMatrix bC bC gC) := by
    ext (i | i) (j | j) <;> simp [toMatrix_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁]

/-- On `A × C` with `A` and `C` finitely generated projective over `R`, the reversed characteristic
polynomial of a block upper-triangular endomorphism `fA.prodMap fC + inl ∘ u ∘ snd` is
`projectiveCharpolyRev fA * projectiveCharpolyRev fC`. -/
theorem projectiveCharpolyRev_prodMap_add_inl_comp_snd
    (fA : Module.End R A) (fC : Module.End R C) (u : C →ₗ[R] A) :
    projectiveCharpolyRev (fA.prodMap fC + inl R A C ∘ₗ u ∘ₗ snd R A C) =
      projectiveCharpolyRev fA * projectiveCharpolyRev fC := by
  obtain ⟨m, πA, σA, -, -, hA⟩ := Module.Finite.exists_comp_eq_id_of_projective R A
  obtain ⟨n, πC, σC, -, -, hC⟩ := Module.Finite.exists_comp_eq_id_of_projective R C
  have hAC : (πA.prodMap πC) ∘ₗ (σA.prodMap σC) = id :=
    LinearMap.ext fun p ↦ Prod.ext (congr($hA p.1)) (congr($hC p.2))
  let bA := Pi.basisFun R (Fin m)
  let bC := Pi.basisFun R (Fin n)
  rw [projectiveCharpolyRev_eq_charpolyRev_toMatrix (bA.prod bC) _ _ hAC,
    projectiveCharpolyRev_eq_charpolyRev_toMatrix bA πA σA hA,
    projectiveCharpolyRev_eq_charpolyRev_toMatrix bC πC σC hC]
  have hop : (σA.prodMap σC) ∘ₗ (fA.prodMap fC + inl R A C ∘ₗ u ∘ₗ snd R A C) ∘ₗ
        (πA.prodMap πC) =
      (σA ∘ₗ fA ∘ₗ πA).prodMap (σC ∘ₗ fC ∘ₗ πC) +
        inl R (Fin m → R) (Fin n → R) ∘ₗ (σA ∘ₗ u ∘ₗ πC) ∘ₗ
          snd R (Fin m → R) (Fin n → R) := by
    refine LinearMap.ext fun p ↦ Prod.ext ?_ ?_ <;> simp
  rw [hop]
  have hmat : toMatrix (bA.prod bC) (bA.prod bC)
      ((σA ∘ₗ fA ∘ₗ πA).prodMap (σC ∘ₗ fC ∘ₗ πC) +
        inl R _ _ ∘ₗ (σA ∘ₗ u ∘ₗ πC) ∘ₗ snd R _ _) =
      Matrix.fromBlocks (toMatrix bA bA (σA ∘ₗ fA ∘ₗ πA))
        (toMatrix bC bA (σA ∘ₗ u ∘ₗ πC)) 0
        (toMatrix bC bC (σC ∘ₗ fC ∘ₗ πC)) := by
    ext (i | i) (j | j) <;> simp [toMatrix_apply]
  rw [hmat, Matrix.charpolyRev_fromBlocks_zero₂₁]

end ProjectiveBlockUpper

section ShortExact

variable {R : Type*} [CommRing R]

/-- **Determinant multiplicativity along a short exact sequence of finite free modules.** -/
theorem det_eq_mul_of_exact {M N Q : Type*}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [AddCommGroup Q] [Module R Q]
    [Module.Free R N] [Module.Finite R N]
    [Module.Free R Q] [Module.Finite R Q]
    {i : N →ₗ[R] M} {π : M →ₗ[R] Q}
    (hi : Function.Injective i) (hπ : Function.Surjective π) (hexact : Function.Exact i π)
    {fM : Module.End R M} {fN : Module.End R N} {fQ : Module.End R Q}
    (hN : fM ∘ₗ i = i ∘ₗ fN) (hQ : π ∘ₗ fM = fQ ∘ₗ π) :
    LinearMap.det fM = LinearMap.det fN * LinearMap.det fQ := by
  have : Module.Finite R M := .of_exact hexact hπ
  have : Module.Free R M := .of_exact hi hπ hexact
  simp only [← projectiveDet_eq_det]
  exact projectiveDet_eq_mul_of_exact hi hπ hexact hN hQ

/-- **Fowler–Guest intertwining identity over a commutative ring** when `ker T`, `range T`, and
`V₂ ⧸ range T` are finite free: for `T : V₁ →ₗ[R] V₂` satisfying `f₂ ∘ₗ T = T ∘ₗ f₁`,
`f₁.charpoly * coker.charpoly = ker.charpoly * f₂.charpoly`. -/
theorem charpoly_mul_charpoly_coker_eq_charpoly_ker_mul_charpoly_of_free
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    {f₁ : Module.End R V₁} {f₂ : Module.End R V₂} {T : V₁ →ₗ[R] V₂}
    (hT : f₂ ∘ₗ T = T ∘ₗ f₁)
    [Module.Free R (ker T)] [Module.Finite R (ker T)]
    [Module.Free R (range T)] [Module.Finite R (range T)]
    [Module.Free R (V₂ ⧸ range T)] [Module.Finite R (V₂ ⧸ range T)]
    (hV₁_fin : Module.Finite R V₁ :=
      have : Module.Finite R (V₁ ⧸ ker T) := .equiv T.quotKerEquivRange.symm
      .of_submodule_quotient (ker T))
    (hV₁_free : Module.Free R V₁ :=
      have : Module.Free R (V₁ ⧸ ker T) := .of_equiv T.quotKerEquivRange.symm
      .of_submodule_quotient (ker T))
    (hV₂_fin : Module.Finite R V₂ := .of_submodule_quotient (range T))
    (hV₂_free : Module.Free R V₂ := .of_submodule_quotient (range T))
    (hker : ker T ≤ (ker T).comap f₁ := fun x hx ↦ by
      rw [Submodule.mem_comap, mem_ker, ← comp_apply, ← hT, comp_apply, mem_ker.mp hx, map_zero])
    (hrng : range T ≤ (range T).comap f₂ := fun _ ⟨x, hx⟩ ↦
      ⟨f₁ x, (DFunLike.congr_fun hT x).symm.trans (congrArg f₂ hx)⟩) :
    f₁.charpoly * ((range T).mapQ (range T) f₂ hrng).charpoly =
      (f₁.restrict hker).charpoly * f₂.charpoly := by
  have : Module.Free R (V₁ ⧸ ker T) := .of_equiv T.quotKerEquivRange.symm
  have : Module.Finite R (V₁ ⧸ ker T) := .equiv T.quotKerEquivRange.symm
  have hf : IsIntertwining f₁ f₂ T := hT
  have hconj : T.quotKerEquivRange.conj ((ker T).mapQ (ker T) f₁ hker) = f₂.restrict hrng :=
    hf.conj_quotKerEquivRange_eq_rangeEndo
  have h1 := f₁.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (ker T) hker
  have h2 := f₂.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ (range T) hrng
  have hmid : ((ker T).mapQ (ker T) f₁ hker).charpoly = (f₂.restrict hrng).charpoly := by
    rw [← hconj, T.quotKerEquivRange.charpoly_conj]
  rw [h1, h2, hmid]
  ring

/-- Over a commutative ring `R`, if `T : V₁ →ₗ[R] V₂` is an injective intertwiner (`f₂ ∘ₗ T = T ∘ₗ
f₁`) with `V₁` and `V₂ ⧸ range T` finite free, then `f₁.charpoly ∣ f₂.charpoly`. -/
theorem charpoly_dvd_of_injective_intertwining_of_free
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    [Module.Free R V₁] [Module.Finite R V₁]
    {f₁ : Module.End R V₁} {f₂ : Module.End R V₂} {T : V₁ →ₗ[R] V₂}
    (hT : f₂ ∘ₗ T = T ∘ₗ f₁) (hinj : Function.Injective T)
    [Module.Free R (V₂ ⧸ range T)] [Module.Finite R (V₂ ⧸ range T)]
    (hV₂_fin : Module.Finite R V₂ :=
      have : Module.Finite R (range T) := .equiv (LinearEquiv.ofInjective T hinj)
      .of_submodule_quotient (range T))
    (hV₂_free : Module.Free R V₂ :=
      have : Module.Free R (range T) := .of_equiv (LinearEquiv.ofInjective T hinj)
      .of_submodule_quotient (range T)) :
    f₁.charpoly ∣ f₂.charpoly := by
  have hex : Function.Exact T (range T).mkQ := T.exact_map_mkQ_range
  have hrng : range T ≤ (range T).comap f₂ := by
    rintro _ ⟨x, rfl⟩
    exact ⟨f₁ x, (DFunLike.congr_fun hT x).symm⟩
  have hQ : (range T).mkQ ∘ₗ f₂ = (range T).mapQ (range T) f₂ hrng ∘ₗ (range T).mkQ := rfl
  have hmul := charpoly_eq_mul_of_exact hinj (range T).mkQ_surjective hex hT hQ
  exact ⟨_, hmul⟩

/-- Over a commutative ring `R`, if `T : V₁ →ₗ[R] V₂` is a surjective intertwiner (`f₂ ∘ₗ T = T ∘ₗ
f₁`) with `ker T` and `V₂` finite free, then `f₂.charpoly ∣ f₁.charpoly`. -/
theorem charpoly_dvd_of_surjective_intertwining_of_free
    {V₁ V₂ : Type*} [AddCommGroup V₁] [Module R V₁] [AddCommGroup V₂] [Module R V₂]
    [Module.Free R V₂] [Module.Finite R V₂]
    {f₁ : Module.End R V₁} {f₂ : Module.End R V₂} {T : V₁ →ₗ[R] V₂}
    (hT : f₂ ∘ₗ T = T ∘ₗ f₁) (hsurj : Function.Surjective T)
    [Module.Free R (ker T)] [Module.Finite R (ker T)]
    (hV₁_fin : Module.Finite R V₁ :=
      .of_exact (show Function.Exact (ker T).subtype T from fun x ↦ by simp) hsurj)
    (hV₁_free : Module.Free R V₁ :=
      .of_exact (ker T).injective_subtype hsurj
        (show Function.Exact (ker T).subtype T from fun x ↦ by simp)) :
    f₂.charpoly ∣ f₁.charpoly := by
  have hex : Function.Exact (ker T).subtype T := fun x ↦ by simp
  have hker : ker T ≤ (ker T).comap f₁ := fun x hx ↦ by
    rw [Submodule.mem_comap, mem_ker, ← comp_apply, ← hT, comp_apply, mem_ker.mp hx, map_zero]
  have hf1 : f₁ ∘ₗ (ker T).subtype = (ker T).subtype ∘ₗ f₁.restrict hker := by
    ext
    rfl
  have hmul := charpoly_eq_mul_of_exact (ker T).injective_subtype hsurj hex hf1 hT.symm
  rw [mul_comm] at hmul
  exact ⟨_, hmul⟩

end ShortExact

section IntertwiningField

variable {K V₁ V₂ : Type*} [Field K] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
  [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]

/-- **Fowler–Guest intertwining characteristic-polynomial identity over fields**: for any linear map
`T : V₁ →ₗ[K] V₂` between finite-dimensional vector spaces intertwining `f₁` and `f₂`
(`f₂ ∘ₗ T = T ∘ₗ f₁`),
`f₁.charpoly * ((range T).mapQ (range T) f₂ hrng).charpoly = (f₁.restrict hker).charpoly *
  f₂.charpoly`. -/
theorem charpoly_mul_charpoly_coker_eq_charpoly_ker_mul_charpoly
    {f₁ : Module.End K V₁} {f₂ : Module.End K V₂} {T : V₁ →ₗ[K] V₂}
    (hT : f₂ ∘ₗ T = T ∘ₗ f₁)
    (hker : ker T ≤ (ker T).comap f₁ := fun x hx ↦ by
      rw [Submodule.mem_comap, mem_ker, ← comp_apply, ← hT, comp_apply, mem_ker.mp hx, map_zero])
    (hrng : range T ≤ (range T).comap f₂ := fun _ ⟨x, hx⟩ ↦
      ⟨f₁ x, (DFunLike.congr_fun hT x).symm.trans (congrArg f₂ hx)⟩) :
    f₁.charpoly * ((range T).mapQ (range T) f₂ hrng).charpoly =
      (f₁.restrict hker).charpoly * f₂.charpoly :=
  charpoly_mul_charpoly_coker_eq_charpoly_ker_mul_charpoly_of_free hT (hker := hker) (hrng := hrng)

/-- Over a field `K`, an injective intertwiner `T : V₁ →ₗ[K] V₂` (`f₂ ∘ₗ T = T ∘ₗ f₁`) between
finite-dimensional vector spaces implies `f₁.charpoly ∣ f₂.charpoly`. -/
theorem charpoly_dvd_of_injective_intertwining
    {f₁ : Module.End K V₁} {f₂ : Module.End K V₂} {T : V₁ →ₗ[K] V₂}
    (hT : f₂ ∘ₗ T = T ∘ₗ f₁) (hinj : Function.Injective T) :
    f₁.charpoly ∣ f₂.charpoly :=
  charpoly_dvd_of_injective_intertwining_of_free hT hinj

/-- Over a field `K`, a surjective intertwiner `T : V₁ →ₗ[K] V₂` (`f₂ ∘ₗ T = T ∘ₗ f₁`) between
finite-dimensional vector spaces implies `f₂.charpoly ∣ f₁.charpoly`. -/
theorem charpoly_dvd_of_surjective_intertwining
    {f₁ : Module.End K V₁} {f₂ : Module.End K V₂} {T : V₁ →ₗ[K] V₂}
    (hT : f₂ ∘ₗ T = T ∘ₗ f₁) (hsurj : Function.Surjective T) :
    f₂.charpoly ∣ f₁.charpoly :=
  charpoly_dvd_of_surjective_intertwining_of_free hT hsurj

end IntertwiningField

/-! ### Finite products, external direct sums, and internal direct-sum decompositions -/

section PiMap

variable {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

/-- On a finite dependent product of finitely generated projective `R`-modules,
`projectiveCharpolyRev (piMap f) = ∏ i, projectiveCharpolyRev (f i)`. -/
@[simp, grind =]
theorem projectiveCharpolyRev_piMap
    [∀ i, Module.Finite R (M i)] [∀ i, Module.Projective R (M i)]
    (f : ∀ i, Module.End R (M i)) :
    projectiveCharpolyRev (piMap f) = ∏ i, projectiveCharpolyRev (f i) := by
  classical
  choose n π σ _ _ h using fun i ↦ Module.Finite.exists_comp_eq_id_of_projective R (M i)
  let b (i : ι) := Pi.basisFun R (Fin (n i))
  have hpi : piMap π ∘ₗ piMap σ = id :=
    LinearMap.ext fun x ↦ funext fun i ↦ congr($(h i) (x i))
  have hcomp : piMap σ ∘ₗ piMap f ∘ₗ piMap π = piMap (fun i ↦ σ i ∘ₗ f i ∘ₗ π i) :=
    LinearMap.ext fun _ ↦ rfl
  rw [projectiveCharpolyRev_eq_charpolyRev_toMatrix (Pi.basis b) _ _ hpi, hcomp,
    toMatrix_piMap b b, Matrix.charpolyRev_blockDiagonal']
  exact Finset.prod_congr rfl fun i _ ↦
    (projectiveCharpolyRev_eq_charpolyRev_toMatrix (b i) (π i) (σ i) (h i) (f i)).symm

end PiMap

end LinearMap

namespace DirectSum

section Lmap

variable {R ι : Type*} [CommRing R] [Fintype ι] {M : ι → Type*}
  [∀ i, AddCommGroup (M i)] [∀ i, Module R (M i)]

private lemma linearEquivFunOnFintype_conj_lmap (f : ∀ i, Module.End R (M i)) :
    (linearEquivFunOnFintype R ι M).conj (lmap f) = LinearMap.piMap f := by
  classical
  set e := linearEquivFunOnFintype R ι M
  suffices e.conj (lmap f) ∘ₗ e.toLinearMap = LinearMap.piMap f ∘ₗ e.toLinearMap by
    exact LinearMap.ext fun x ↦ by simpa using congr($(this) (e.symm x))
  refine linearMap_ext R fun i ↦ LinearMap.ext fun m ↦ ?_
  ext j
  by_cases hij : i = j
  · subst hij
    simp [e, LinearEquiv.conj_apply]
  · simp [e, LinearEquiv.conj_apply, lof_eq_of, of_eq_of_ne i j _ (Ne.symm hij)]

/-- On a finite external direct sum `⨁ i, M i` of finitely generated projective `R`-modules,
`projectiveDet (DirectSum.lmap f) = ∏ i, projectiveDet (f i)`. -/
@[simp, grind =]
theorem projectiveDet_lmap [∀ i, Module.Finite R (M i)] [∀ i, Module.Projective R (M i)]
    (f : ∀ i, Module.End R (M i))
    (hfin : Module.Finite R (⨁ i, M i) :=
      .equiv (linearEquivFunOnFintype R ι M).symm)
    (hproj : Module.Projective R (⨁ i, M i) :=
      .of_equiv (linearEquivFunOnFintype R ι M).symm) :
    LinearMap.projectiveDet (lmap f) = ∏ i, LinearMap.projectiveDet (f i) := by
  let e := linearEquivFunOnFintype R ι M
  have hconj : LinearMap.projectiveDet (e.conj (lmap f)) = LinearMap.projectiveDet (lmap f) := by
    have heq : e.conj (lmap f) =
        (e : (⨁ i, M i) →ₗ[R] _) ∘ₗ lmap f ∘ₗ (e.symm : ((i : ι) → M i) →ₗ[R] _) := by
      ext x
      simp [LinearEquiv.conj_apply]
    rw [heq, LinearMap.projectiveDet_conj]
  rw [← hconj, linearEquivFunOnFintype_conj_lmap, PaperLib.LinearMap.projectiveDet_piMap]

/-- On a finite external direct sum `⨁ i, M i` of finitely generated projective `R`-modules,
`projectiveCharpolyRev (DirectSum.lmap f) = ∏ i, projectiveCharpolyRev (f i)`. -/
@[simp, grind =]
theorem projectiveCharpolyRev_lmap [∀ i, Module.Finite R (M i)] [∀ i, Module.Projective R (M i)]
    (f : ∀ i, Module.End R (M i))
    (hfin : Module.Finite R (⨁ i, M i) :=
      .equiv (linearEquivFunOnFintype R ι M).symm)
    (hproj : Module.Projective R (⨁ i, M i) :=
      .of_equiv (linearEquivFunOnFintype R ι M).symm) :
    LinearMap.projectiveCharpolyRev (lmap f) = ∏ i, LinearMap.projectiveCharpolyRev (f i) := by
  let e := linearEquivFunOnFintype R ι M
  have hconj : LinearMap.projectiveCharpolyRev (LinearMap.piMap f) =
      LinearMap.projectiveCharpolyRev (lmap f) := by
    rw [← linearEquivFunOnFintype_conj_lmap]
    simpa using LinearMap.projectiveCharpolyRev_eq_map_of_comp_eq
      (θ := RingHom.id R) (θ' := RingHom.id R) e (f := lmap f) (g := e.conj (lmap f))
      fun x ↦ by simp [LinearEquiv.conj_apply]
  rw [← hconj, LinearMap.projectiveCharpolyRev_piMap]

/-- On a finite external direct sum `⨁ i, M i` of finite free `R`-modules,
`LinearMap.det (DirectSum.lmap f) = ∏ i, LinearMap.det (f i)`. -/
@[simp, grind =]
theorem det_lmap [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    (f : ∀ i, Module.End R (M i)) :
    LinearMap.det (lmap f) = ∏ i, LinearMap.det (f i) := by
  let e := linearEquivFunOnFintype R ι M
  have heq : (e : (⨁ i, M i) →ₗ[R] _) ∘ₗ lmap f ∘ₗ (e.symm : ((i : ι) → M i) →ₗ[R] _) =
      e.conj (lmap f) := by
    ext x
    simp [LinearEquiv.conj_apply]
  rw [← LinearMap.det_conj (lmap f) e, heq, linearEquivFunOnFintype_conj_lmap, LinearMap.det_piMap]

end Lmap

end DirectSum

namespace LinearMap

section IsInternal

private lemma ofBijective_coeLinearMap_conj {R ι M : Type*} [CommRing R] [DecidableEq ι]
    [AddCommGroup M] [Module R M] {ℳ : ι → Submodule R M}
    (hℳ : DirectSum.IsInternal ℳ) (f : Module.End R M)
    (hf : ∀ i, ℳ i ≤ (ℳ i).comap f) :
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ).conj
      (DirectSum.lmap fun i ↦ f.restrict (hf i)) = f := by
  set e := LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ
  suffices e.conj (DirectSum.lmap fun i ↦ f.restrict (hf i)) ∘ₗ e.toLinearMap =
      f ∘ₗ e.toLinearMap by
    exact LinearMap.ext fun x ↦ by simpa using congr($(this) (e.symm x))
  refine DirectSum.linearMap_ext R fun i ↦ LinearMap.ext fun x ↦ ?_
  have he_lof : ∀ j (y : ℳ j),
      e (DirectSum.lof R ι (fun k ↦ ℳ k) j y) = (y : M) := fun j y ↦ by
    change DirectSum.coeLinearMap ℳ (DirectSum.lof R ι (fun k ↦ ℳ k) j y) = (y : M)
    simp
  have hsymm_lof : e.symm (x : M) = DirectSum.lof R ι (fun k ↦ ℳ k) i x :=
    e.injective (by rw [e.apply_symm_apply, he_lof])
  simp only [comp_apply, LinearEquiv.conj_apply, LinearEquiv.coe_toLinearMap, he_lof, hsymm_lof,
    DirectSum.lmap_lof, restrict_apply]

variable {R ι M : Type*} [CommRing R] [Fintype ι] [DecidableEq ι]
  [AddCommGroup M] [Module R M]

/-- **Internal direct-sum factorization of `projectiveDet`**: if `M` is the internal direct sum of a
finite family `ℳ : ι → Submodule R M` of `f`-invariant finitely generated projective submodules,
then `projectiveDet f = ∏ i, projectiveDet (f.restrict (hf i))`. -/
theorem projectiveDet_of_isInternal {ℳ : ι → Submodule R M}
    (hℳ : DirectSum.IsInternal ℳ) (f : Module.End R M) (hf : ∀ i, ℳ i ≤ (ℳ i).comap f)
    [∀ i, Module.Finite R (ℳ i)] [∀ i, Module.Projective R (ℳ i)]
    (hM_fin : Module.Finite R M := .equiv
      ((DirectSum.linearEquivFunOnFintype R ι (fun i ↦ ℳ i)).symm.trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ)))
    (hM_proj : Module.Projective R M := .of_equiv
      ((DirectSum.linearEquivFunOnFintype R ι (fun i ↦ ℳ i)).symm.trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ))) :
    projectiveDet f = ∏ i, projectiveDet (f.restrict (hf i)) := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ
  have : Module.Finite R (⨁ i, ℳ i) := .equiv e.symm
  have : Module.Projective R (⨁ i, ℳ i) := .of_equiv e.symm
  let g := DirectSum.lmap fun i ↦ f.restrict (hf i)
  have hfg : projectiveDet f = projectiveDet (e.conj g) :=
    congrArg projectiveDet (ofBijective_coeLinearMap_conj hℳ f hf).symm
  have hconj : projectiveDet (e.conj g) = projectiveDet g := by
    have heq : e.conj g = (e : (⨁ i, ℳ i) →ₗ[R] M) ∘ₗ g ∘ₗ (e.symm : M →ₗ[R] ⨁ i, ℳ i) :=
      LinearMap.ext fun x ↦ by simp [LinearEquiv.conj_apply]
    rw [heq, projectiveDet_conj]
  rw [hfg, hconj, DirectSum.projectiveDet_lmap]

/-- **Internal direct-sum factorization of `projectiveCharpolyRev`**: if `M` is the internal direct
sum of a finite family `ℳ : ι → Submodule R M` of `f`-invariant finitely generated projective
submodules, then
`f.projectiveCharpolyRev = ∏ i, (f.restrict (hf i)).projectiveCharpolyRev`. -/
theorem projectiveCharpolyRev_of_isInternal {ℳ : ι → Submodule R M}
    (hℳ : DirectSum.IsInternal ℳ) (f : Module.End R M) (hf : ∀ i, ℳ i ≤ (ℳ i).comap f)
    [∀ i, Module.Finite R (ℳ i)] [∀ i, Module.Projective R (ℳ i)]
    (hM_fin : Module.Finite R M := .equiv
      ((DirectSum.linearEquivFunOnFintype R ι (fun i ↦ ℳ i)).symm.trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ)))
    (hM_proj : Module.Projective R M := .of_equiv
      ((DirectSum.linearEquivFunOnFintype R ι (fun i ↦ ℳ i)).symm.trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ))) :
    f.projectiveCharpolyRev = ∏ i, (f.restrict (hf i)).projectiveCharpolyRev := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ
  have : Module.Finite R (⨁ i, ℳ i) := .equiv e.symm
  have : Module.Projective R (⨁ i, ℳ i) := .of_equiv e.symm
  let g := DirectSum.lmap fun i ↦ f.restrict (hf i)
  have hfg : e.conj g = f := ofBijective_coeLinearMap_conj hℳ f hf
  have hconj : f.projectiveCharpolyRev = g.projectiveCharpolyRev := by
    simpa using projectiveCharpolyRev_eq_map_of_comp_eq
      (θ := RingHom.id R) (θ' := RingHom.id R) e (f := g) (g := f)
      fun x ↦ by
        have hx := congr($(hfg) (e x))
        simpa [LinearEquiv.conj_apply] using hx.symm
  rw [hconj, DirectSum.projectiveCharpolyRev_lmap]

/-- **Internal direct-sum factorization of `LinearMap.det`** across `f`-invariant finite free
summands. -/
theorem det_of_isInternal {ℳ : ι → Submodule R M}
    (hℳ : DirectSum.IsInternal ℳ) (f : Module.End R M) (hf : ∀ i, ℳ i ≤ (ℳ i).comap f)
    [∀ i, Module.Free R (ℳ i)] [∀ i, Module.Finite R (ℳ i)] :
    LinearMap.det f = ∏ i, LinearMap.det (f.restrict (hf i)) := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ
  let g := DirectSum.lmap fun i ↦ f.restrict (hf i)
  have heq : e.conj g = (e : (⨁ i, ℳ i) →ₗ[R] M) ∘ₗ g ∘ₗ (e.symm : M →ₗ[R] ⨁ i, ℳ i) :=
    LinearMap.ext fun x ↦ by simp [LinearEquiv.conj_apply]
  have hfg : LinearMap.det f =
      LinearMap.det ((e : (⨁ i, ℳ i) →ₗ[R] M) ∘ₗ g ∘ₗ (e.symm : M →ₗ[R] ⨁ i, ℳ i)) :=
    congrArg LinearMap.det ((ofBijective_coeLinearMap_conj hℳ f hf).symm.trans heq)
  rw [hfg, det_conj, DirectSum.det_lmap]

/-- **Internal direct-sum factorization of `LinearMap.charpoly`**: if `M` is the internal direct sum
of a finite family `ℳ : ι → Submodule R M` of `f`-invariant finite free submodules, then
`f.charpoly = ∏ i, (f.restrict (hf i)).charpoly`. -/
theorem charpoly_of_isInternal {ℳ : ι → Submodule R M}
    (hℳ : DirectSum.IsInternal ℳ) (f : Module.End R M) (hf : ∀ i, ℳ i ≤ (ℳ i).comap f)
    [∀ i, Module.Free R (ℳ i)] [∀ i, Module.Finite R (ℳ i)]
    (hM_fin : Module.Finite R M := .equiv
      ((DirectSum.linearEquivFunOnFintype R ι (fun i ↦ ℳ i)).symm.trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ)))
    (hM_free : Module.Free R M := .of_equiv
      ((DirectSum.linearEquivFunOnFintype R ι (fun i ↦ ℳ i)).symm.trans
        (LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ))) :
    f.charpoly = ∏ i, (f.restrict (hf i)).charpoly := by
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap ℳ) hℳ
  have : Module.Finite R (⨁ i, ℳ i) := .equiv e.symm
  have : Module.Free R (⨁ i, ℳ i) := .of_equiv e.symm
  let g := DirectSum.lmap fun i ↦ f.restrict (hf i)
  have hfg : f.charpoly = (e.conj g).charpoly :=
    congrArg charpoly (ofBijective_coeLinearMap_conj hℳ f hf).symm
  rw [hfg, e.charpoly_conj, DirectSum.charpoly_lmap]

end IsInternal

/-! ### Exterior-power trace expansion of `projectiveCharpolyRev` and `charpoly` -/

section ExteriorPowerTrace

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- **Projective exterior-power trace formula**: over any commutative ring `R`, for any finitely
generated projective `R`-module `M` and `f : Module.End R M`, the `k`-th coefficient of
`f.projectiveCharpolyRev` equals `(-1) ^ k * projectiveTrace R (⋀[R]^k M) (exteriorPower.map k f)`.
-/
theorem coeff_projectiveCharpolyRev_eq_sign_projectiveTrace_exteriorPower
    [Module.Finite R M] [Module.Projective R M] (f : Module.End R M) (k : ℕ) :
    (f.projectiveCharpolyRev).coeff k =
      (-1 : R) ^ k * projectiveTrace R (⋀[R]^k M) (_root_.exteriorPower.map k f) := by
  refine eq_of_sub_eq_zero <| eq_zero_of_localization _ fun J hJ ↦ ?_
  let A := Localization.AtPrime J
  have : Module.Free A (A ⊗[R] M) := Module.free_of_flat_of_isLocalRing
  rw [map_sub, sub_eq_zero, ← coeff_map, ← projectiveCharpolyRev_baseChange,
    projectiveCharpolyRev_eq_reverse_charpoly, map_mul, map_pow, map_neg, map_one,
    ← projectiveTrace_baseChange]
  have hconj : (_root_.exteriorPower.baseChangeEquiv R M A k).conj
      ((_root_.exteriorPower.map k f).baseChange A) =
      _root_.exteriorPower.map k (f.baseChange A) := by
    refine LinearMap.ext fun x ↦ ?_
    rw [LinearEquiv.conj_apply_apply, ← TauCeti.exteriorPower.baseChangeEquiv_symm_map,
      LinearEquiv.apply_symm_apply]
  rw [← projectiveTrace_conj _ (_root_.exteriorPower.baseChangeEquiv R M A k), hconj,
    projectiveTrace_eq_trace, neg_one_pow_mul_trace_exteriorPower_map]

/-- **Generating polynomial expansion of `projectiveCharpolyRev`**: when `n` bounds the local ranks
`Module.rankAtStalk M p` across `Spec R`,
`f.projectiveCharpolyRev = ∑ k ∈ range (n + 1), C ((-1) ^ k * projectiveTrace R (⋀[R]^k M)
  (exteriorPower.map k f)) * X ^ k`. -/
theorem projectiveCharpolyRev_eq_sum_projectiveTrace_exteriorPower
    [Module.Finite R M] [Module.Projective R M] (f : Module.End R M) {n : ℕ}
    (hn : ∀ p, Module.rankAtStalk (R := R) M p ≤ n) :
    f.projectiveCharpolyRev =
      ∑ k ∈ Finset.range (n + 1),
        C ((-1 : R) ^ k * projectiveTrace R (⋀[R]^k M) (_root_.exteriorPower.map k f)) * X ^ k := by
  have hdeg : f.projectiveCharpolyRev.natDegree < n + 1 :=
    Nat.lt_succ_of_le (natDegree_projectiveCharpolyRev_le hn f)
  conv_lhs => rw [as_sum_range_C_mul_X_pow' f.projectiveCharpolyRev hdeg]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [coeff_projectiveCharpolyRev_eq_sign_projectiveTrace_exteriorPower]

/-- **Exterior-power trace formula for `LinearMap.charpoly` coefficients**: on a finite free
`R`-module `M`, for `k ≤ Module.finrank R M`,
`f.charpoly.coeff (Module.finrank R M - k) = (-1) ^ k * trace R (⋀[R]^k M)
  (exteriorPower.map k f)`. -/
theorem coeff_charpoly_sub_eq_sign_trace_exteriorPower
    [Module.Free R M] [Module.Finite R M] (f : Module.End R M) {k : ℕ}
    (hk : k ≤ Module.finrank R M) :
    f.charpoly.coeff (Module.finrank R M - k) =
      (-1 : R) ^ k * trace R (⋀[R]^k M) (_root_.exteriorPower.map k f) := by
  nontriviality R
  rw [neg_one_pow_mul_trace_exteriorPower_map, coeff_reverse, charpoly_natDegree, revAt_le hk]

/-- **Exterior-power trace expansion of `LinearMap.charpoly`** on a finite free `R`-module `M`:
`f.charpoly = ∑ k ∈ range (finrank R M + 1), C ((-1) ^ k * trace R (⋀[R]^k M)
  (exteriorPower.map k f)) * X ^ (finrank R M - k)`. -/
theorem charpoly_eq_sum_trace_exteriorPower
    [Module.Free R M] [Module.Finite R M] (f : Module.End R M) :
    f.charpoly =
      ∑ k ∈ Finset.range (Module.finrank R M + 1),
        C ((-1 : R) ^ k * trace R (⋀[R]^k M) (_root_.exteriorPower.map k f)) *
          X ^ (Module.finrank R M - k) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  have hdeg : f.charpoly.natDegree < Module.finrank R M + 1 := by
    rw [charpoly_natDegree]
    exact Nat.lt_succ_self _
  conv_lhs => rw [as_sum_range_C_mul_X_pow' f.charpoly hdeg]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ Module.finrank R M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hsub : Module.finrank R M + 1 - 1 - k = Module.finrank R M - k := by omega
  rw [hsub, coeff_charpoly_sub_eq_sign_trace_exteriorPower f hk_le]

end ExteriorPowerTrace

/-! ### Concrete integral non-split short-exact and `3 × 3` exterior-power witnesses -/

section IntWitnesses

/-- Non-split equivariant short-exact witness on `ℤ × ℤ`: the upper-triangular shear
`f (x, y) = (2 x + y, 2 y)` fits into `0 → ℤ →[inl] ℤ × ℤ →[snd] ℤ → 0` with `fN = 2 • id` and
`fQ = 2 • id`, satisfying `f.charpoly = (X - 2) ^ 2` while admitting no `f`-invariant complement to
`range (inl ℤ ℤ ℤ)`. -/
theorem non_split_shear_short_exact_int_witness :
    let f : Module.End ℤ (ℤ × ℤ) :=
      prod ((2 : ℤ) • fst ℤ ℤ ℤ + snd ℤ ℤ ℤ) ((2 : ℤ) • snd ℤ ℤ ℤ)
    let f₀ : Module.End ℤ ℤ := (2 : ℤ) • id
    f ∘ₗ inl ℤ ℤ ℤ = inl ℤ ℤ ℤ ∘ₗ f₀ ∧
      snd ℤ ℤ ℤ ∘ₗ f = f₀ ∘ₗ snd ℤ ℤ ℤ ∧
      f.charpoly = (X - 2) ^ 2 ∧
      ¬ ∃ W : Submodule ℤ (ℤ × ℤ), IsCompl (range (inl ℤ ℤ ℤ)) W ∧ W ≤ W.comap f := by
  let f : Module.End ℤ (ℤ × ℤ) :=
    prod ((2 : ℤ) • fst ℤ ℤ ℤ + snd ℤ ℤ ℤ) ((2 : ℤ) • snd ℤ ℤ ℤ)
  let f₀ : Module.End ℤ ℤ := (2 : ℤ) • id
  have hinl : f ∘ₗ inl ℤ ℤ ℤ = inl ℤ ℤ ℤ ∘ₗ f₀ :=
    LinearMap.ext fun x ↦ Prod.ext (by simp [f, f₀]) (by simp [f, f₀])
  have hsnd : snd ℤ ℤ ℤ ∘ₗ f = f₀ ∘ₗ snd ℤ ℤ ℤ :=
    LinearMap.ext fun p ↦ by simp [f, f₀]
  have hf₀ : f₀.charpoly = X - 2 := by
    rw [← charpoly_toMatrix f₀ (Module.Basis.singleton Unit ℤ)]
    have hmat : toMatrix (Module.Basis.singleton Unit ℤ) (Module.Basis.singleton Unit ℤ) f₀ =
        Matrix.diagonal fun _ : Unit ↦ (2 : ℤ) := by
      ext ⟨⟩ ⟨⟩
      simp [f₀]
    rw [hmat, Matrix.charpoly_diagonal]
    simp
  have hcp : f.charpoly = (X - 2) ^ 2 := by
    rw [charpoly_eq_mul_of_exact inl_injective Prod.snd_surjective Function.Exact.inl_snd
      hinl hsnd, hf₀, sq]
  refine ⟨hinl, hsnd, hcp, ?_⟩
  rintro ⟨W, hcompl, hinv⟩
  obtain ⟨u, hu, w, hw, huw⟩ := Submodule.mem_sup.mp
    (hcompl.sup_eq_top ▸ Submodule.mem_top : ((0 : ℤ), (1 : ℤ)) ∈ range (inl ℤ ℤ ℤ) ⊔ W)
  obtain ⟨a, rfl⟩ := hu
  have hw2 : w.2 = 1 := by
    have h2 := congrArg Prod.snd huw
    simpa using h2
  have hw_eq : w = (-a, 1) := by
    ext
    · have h1 := congrArg Prod.fst huw
      dsimp at h1
      omega
    · exact hw2
  rw [hw_eq] at hw
  have hfw : f (-a, 1) ∈ W := hinv hw
  have hdiff : f (-a, 1) - (2 : ℤ) • ((-a, 1) : ℤ × ℤ) ∈ W := W.sub_mem hfw (W.smul_mem 2 hw)
  have hdiff_eq : f (-a, 1) - (2 : ℤ) • ((-a, 1) : ℤ × ℤ) = (1, 0) := by
    ext
    · simp [f]
    · simp [f]
  rw [hdiff_eq] at hdiff
  have hbot : ((1 : ℤ), (0 : ℤ)) ∈ range (inl ℤ ℤ ℤ) ⊓ W :=
    ⟨⟨1, rfl⟩, hdiff⟩
  rw [hcompl.inf_eq_bot, Submodule.mem_bot] at hbot
  exact absurd (congrArg Prod.fst hbot) one_ne_zero

/-- Explicit `3 × 3` integral exterior-power trace witness: for
`A = Matrix.of ![![1, 1, 0], ![0, 1, 1], ![-1, 0, 0]]`, the endomorphism `f = A.mulVecLin` on
`Fin 3 → ℤ` has exterior-power traces `(1, 2, 1, -1)` in degrees `0, 1, 2, 3` and characteristic
polynomial `X ^ 3 - 2 * X ^ 2 + X + 1`. -/
theorem exteriorPower_trace_fin_three_int_witness :
    let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![-1, 0, 0]]
    let f : Module.End ℤ (Fin 3 → ℤ) := A.mulVecLin
    trace ℤ (⋀[ℤ]^0 (Fin 3 → ℤ)) (_root_.exteriorPower.map 0 f) = 1 ∧
      trace ℤ (⋀[ℤ]^1 (Fin 3 → ℤ)) (_root_.exteriorPower.map 1 f) = 2 ∧
      trace ℤ (⋀[ℤ]^2 (Fin 3 → ℤ)) (_root_.exteriorPower.map 2 f) = 1 ∧
      trace ℤ (⋀[ℤ]^3 (Fin 3 → ℤ)) (_root_.exteriorPower.map 3 f) = -1 ∧
      f.charpoly = X ^ 3 - 2 * X ^ 2 + X + 1 := by
  let A : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![![1, 1, 0], ![0, 1, 1], ![-1, 0, 0]]
  let f : Module.End ℤ (Fin 3 → ℤ) := A.mulVecLin
  have hb : toMatrix (Pi.basisFun ℤ (Fin 3)) (Pi.basisFun ℤ (Fin 3)) f = A := by
    rw [toMatrix_eq_toMatrix']
    simp [f]
  have hcp : f.charpoly = X ^ 3 - 2 * X ^ 2 + X + 1 := by
    rw [← charpoly_toMatrix f (Pi.basisFun ℤ (Fin 3)), hb, Matrix.charpoly,
      Matrix.det_fin_three]
    simp [Matrix.charmatrix, A]
    ring
  have hfinrank : Module.finrank ℤ (Fin 3 → ℤ) = 3 := Module.finrank_fin_fun ℤ
  have hc0 := coeff_charpoly_sub_eq_sign_trace_exteriorPower f (k := 0) (by omega)
  have hc1 := coeff_charpoly_sub_eq_sign_trace_exteriorPower f (k := 1) (by omega)
  have hc2 := coeff_charpoly_sub_eq_sign_trace_exteriorPower f (k := 2) (by omega)
  have hc3 := coeff_charpoly_sub_eq_sign_trace_exteriorPower f (k := 3) (by omega)
  rw [hfinrank, hcp] at hc0 hc1 hc2 hc3
  have hp3 : (X ^ 3 - 2 * X ^ 2 + X + 1 : ℤ[X]).coeff (3 - 0) = 1 := by
    simp [coeff_X_pow, coeff_X, coeff_one]
  have hp2 : (X ^ 3 - 2 * X ^ 2 + X + 1 : ℤ[X]).coeff (3 - 1) = -2 := by
    simp [coeff_X_pow, coeff_X, coeff_one]
  have hp1 : (X ^ 3 - 2 * X ^ 2 + X + 1 : ℤ[X]).coeff (3 - 2) = 1 := by
    simp [coeff_X_pow, coeff_X, coeff_one]
  have hp0 : (X ^ 3 - 2 * X ^ 2 + X + 1 : ℤ[X]).coeff (3 - 3) = 1 := by
    simp [coeff_X_pow, coeff_X]
  rw [hp3] at hc0
  rw [hp2] at hc1
  rw [hp1] at hc2
  rw [hp0] at hc3
  have ht0 : trace ℤ (⋀[ℤ]^0 (Fin 3 → ℤ)) (_root_.exteriorPower.map 0 f) = 1 := by linarith
  have ht1 : trace ℤ (⋀[ℤ]^1 (Fin 3 → ℤ)) (_root_.exteriorPower.map 1 f) = 2 := by linarith
  have ht2 : trace ℤ (⋀[ℤ]^2 (Fin 3 → ℤ)) (_root_.exteriorPower.map 2 f) = 1 := by linarith
  have ht3 : trace ℤ (⋀[ℤ]^3 (Fin 3 → ℤ)) (_root_.exteriorPower.map 3 f) = -1 := by linarith
  exact ⟨ht0, ht1, ht2, ht3, hcp⟩

end IntWitnesses

end LinearMap

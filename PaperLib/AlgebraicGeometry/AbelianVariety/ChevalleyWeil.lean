module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.NumberTheory.NumberField.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.SymmetricAlgebra
public import TauCeti.FieldTheory.Galois.AbsoluteGaloisGroup.Map
public import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Basic
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ClosedPoints
import TauCeti.NumberTheory.LocalField.FiniteExtension.IntermediateField
import TauCeti.NumberTheory.LocalField.Unramified.Basic
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.SeparableClosure
import TauCeti.RingTheory.DedekindDomain.SelmerGroup
import TauCeti.RingTheory.Etale.IntegralClosure
import TauCeti.RingTheory.Etale.NoetherianDescent
import TauCeti.RingTheory.Valuation.Integral.Basic

/-!
# Chevalley–Weil Local Unramifiedness for Finite Étale Covers of Projective Varieties

Let `L` be a number field and `f : X ⟶ Y` a finite étale morphism of `L`-schemes where `Y` admits
a closed immersion into `Proj (Sym_L (Fin N → L))` over `Spec L`. This module proves that there
exists a finite set `S` of finite places of `L` such that for every place `v ∉ S`, every `L`-point
`P` of `Y`, and every `Lˢ`-point `Q` of `X` lifting `P`, the local inertia subgroup at `v` acts
trivially on `Q` (`exists_finite_badPrimes_inertia_fix`).

## Main declarations

* `TauCeti.AlgebraicGeometry.AbelianVariety.exists_finite_badPrimes_inertia_fix`:
  Chevalley–Weil local unramifiedness for finite étale covers of projectively embedded schemes over
  a number field.

## Proof overview

1. Over a nonarchimedean local field `K_v`, every `K_vˢ`-point of `K_v ⊗[𝒪[K_v]] S` for a finite
   étale `𝒪[K_v]`-algebra `S` is fixed by inertia (`finiteEtale_inertia_fix`).
2. Given any `L`-point of `Proj (Sym_L (Fin N → L))` and any finite place `v` of `L`, normalizing
   by a homogeneous coordinate of maximal `v`-adic valuation places the point in a standard affine
   chart `D₊(x_j)` with all affine coordinates `x_k / x_j` of `v`-adic valuation `≤ 1`
   (`exists_proj_chart_valuation_le_one`).
3. On each of the `N` affine charts `i⁻¹ D₊(x_j)`, Noetherian descent
   (`Algebra.Etale.exists_subalgebra_fg_of_finite`) descends the finite étale ring extension to a
   finitely generated `ℤ`-subalgebra `R₀ ⊆ Γ(Y, i⁻¹ D₊(x_j))`. Expressing the finitely many
   generators of `R₀` as polynomials in the `N` affine coordinates yields a finite set of
   coefficients in `L`; outside the finitely many places where some coefficient has `v`-adic
   valuation `> 1`, the local model spreads out over `𝒪[L_v]` and local inertia fixes `Q`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry
open TauCeti TauCeti.SymmetricAlgebra
open scoped TensorProduct ValuativeRel

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

noncomputable section

/-! ### Local unramifiedness of finite étale covers over `𝒪[K_v]` -/

section LocalUnramifiedness

/-- Over a nonarchimedean local field `K`, every `K`-algebra homomorphism from the generic fiber
`K ⊗[𝒪[K]] S` of a finite étale `𝒪[K]`-algebra `S` into `SeparableClosure K` is fixed pointwise by
the inertia subgroup of `AbsoluteGaloisGroup K`. -/
private theorem finiteEtale_inertia_fix {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K]
    {S : Type*} [CommRing S] [Algebra 𝒪[K] S] [Algebra.Etale 𝒪[K] S] [Module.Finite 𝒪[K] S]
    (χ : K ⊗[𝒪[K]] S →ₐ[K] SeparableClosure K)
    {σ : AbsoluteGaloisGroup K}
    (hσ : σ ∈ (inertiaSubgroup K).map (absoluteGaloisGroupRestrictEquiv K).toMonoidHom)
    (x : K ⊗[𝒪[K]] S) :
    σ (χ x) = χ x := by
  have : Module.Finite K (K ⊗[𝒪[K]] S) := inferInstance
  have hfin_range : Module.Finite K χ.range :=
    Module.Finite.of_surjective χ.rangeRestrict.toLinearMap χ.rangeRestrict_surjective
  have hfield : IsField χ.range :=
    (Algebra.IsIntegral.isField_iff_isField (R := K) (S := χ.range)
      (FaithfulSMul.algebraMap_injective K _)).mp (Field.toIsField K)
  let E : IntermediateField K (SeparableClosure K) :=
    { χ.range with
      inv_mem' := fun a ha ↦ by
        by_cases ha0 : a = 0
        · subst ha0
          rw [inv_zero]
          exact ⟨0, map_zero _⟩
        · have ha_ne : (⟨a, ha⟩ : χ.range) ≠ 0 := fun h ↦ ha0 (congrArg Subtype.val h)
          obtain ⟨⟨b, hb⟩, hba⟩ := hfield.mul_inv_cancel ha_ne
          rw [inv_eq_of_mul_eq_one_right (congrArg Subtype.val hba)]
          exact hb }
  have _ : Module.Finite K E := hfin_range
  let _ : ValuativeRel E := finiteIntermediateFieldValuativeRel K (SeparableClosure K) E
  let _ : TopologicalSpace E := finiteIntermediateFieldTopology K (SeparableClosure K) E
  have _ : IsNonarchimedeanLocalField E :=
    finiteIntermediateField_isNonarchimedeanLocalField K (SeparableClosure K) E
  have _ : ValuativeExtension K E :=
    finiteIntermediateField_valuativeExtension K (SeparableClosure K) E
  let χE : K ⊗[𝒪[K]] S →ₐ[K] E := χ.codRestrict E.toSubalgebra fun z ↦ ⟨z, rfl⟩
  have hχE_surj : Function.Surjective χE := by
    rintro ⟨y, z, rfl⟩
    exact ⟨z, Subtype.ext rfl⟩
  have _ : IsIntegrallyClosedIn 𝒪[K] K := Valuation.integer.isIntegrallyClosedIn _
  have _ : Algebra.Etale 𝒪[K] (integralClosure 𝒪[K] E) :=
    χE.etale_integralClosure_of_surjective hχE_surj
  have hEq : 𝒪[E] = (integralClosure 𝒪[K] E).toSubring :=
    integerRing_eq_integralClosure K E
  let eInt : (integralClosure 𝒪[K] E) ≃ₐ[𝒪[K]] 𝒪[E] :=
    AlgEquiv.ofCommutes (RingEquiv.subringCongr hEq.symm) fun _ ↦ Subtype.ext rfl
  have _ : Algebra.Etale 𝒪[K] 𝒪[E] := Algebra.Etale.of_equiv eInt
  have _ : IsUnramified K E := (isUnramified_iff_etale K E).mpr inferInstance
  rw [← separableClosureInertiaSubgroup_def] at hσ
  have hle := (separableClosureInertiaSubgroup_le_fixingSubgroup_iff E).mpr inferInstance
  exact (IntermediateField.mem_fixingSubgroup_iff E σ).mp (hle hσ) (χ x) ⟨x, rfl⟩

/-- If `S₀` is a finite étale `R₀`-algebra and `φ : S₀ →+* SeparableClosure L` lies over a ring
homomorphism `ψ : R₀ →+* 𝒪[v.adicCompletion L]` along an embedding
`τ : SeparableClosure L →ₐ[L] SeparableClosure (v.adicCompletion L)`, then local inertia at `v`
acts trivially on the image of `φ` via `absoluteGaloisGroupMap τ`. -/
private theorem finiteEtale_adicCompletion_inertia_fix
    {L : Type u} [Field L] [NumberField L]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L))
    (τ : SeparableClosure L →ₐ[L] SeparableClosure (v.adicCompletion L))
    {R₀ S₀ : Type*} [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
    [Algebra.Etale R₀ S₀] [Module.Finite R₀ S₀]
    (ψ : R₀ →+* 𝒪[v.adicCompletion L])
    (φ : S₀ →+* SeparableClosure L)
    (hcompat : ∀ r : R₀, τ (φ (algebraMap R₀ S₀ r)) =
      algebraMap 𝒪[v.adicCompletion L] (SeparableClosure (v.adicCompletion L)) (ψ r))
    {σ : AbsoluteGaloisGroup (v.adicCompletion L)}
    (hσ : σ ∈ (inertiaSubgroup (v.adicCompletion L)).map
      (absoluteGaloisGroupRestrictEquiv (v.adicCompletion L)).toMonoidHom)
    (s : S₀) :
    absoluteGaloisGroupMap τ σ (φ s) = φ s := by
  let Kv := v.adicCompletion L
  let _ : Algebra R₀ 𝒪[Kv] := ψ.toAlgebra
  let _ : Algebra R₀ Kv := ((algebraMap 𝒪[Kv] Kv).comp ψ).toAlgebra
  have _ : IsScalarTower R₀ 𝒪[Kv] Kv := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let _ : Algebra R₀ (SeparableClosure Kv) :=
    ((algebraMap Kv (SeparableClosure Kv)).comp ((algebraMap 𝒪[Kv] Kv).comp ψ)).toAlgebra
  have _ : IsScalarTower R₀ Kv (SeparableClosure Kv) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let E := 𝒪[Kv] ⊗[R₀] S₀
  have _ : Algebra.Etale 𝒪[Kv] E := inferInstance
  have _ : Module.Finite 𝒪[Kv] E := inferInstance
  let φ' : S₀ →ₐ[R₀] SeparableClosure Kv :=
    { toRingHom := τ.toRingHom.comp φ
      commutes' := fun r ↦ by
        change τ (φ (algebraMap R₀ S₀ r)) =
          algebraMap Kv (SeparableClosure Kv) (algebraMap 𝒪[Kv] Kv (ψ r))
        exact hcompat r }
  let χ₁ : Kv ⊗[R₀] S₀ →ₐ[Kv] SeparableClosure Kv :=
    Algebra.TensorProduct.lift (Algebra.ofId Kv (SeparableClosure Kv)) φ' fun _ _ ↦ Commute.all _ _
  let χ : Kv ⊗[𝒪[Kv]] E →ₐ[Kv] SeparableClosure Kv :=
    χ₁.comp (Algebra.TensorProduct.cancelBaseChange R₀ 𝒪[Kv] Kv Kv S₀).toAlgHom
  have hfix := finiteEtale_inertia_fix χ hσ ((1 : Kv) ⊗ₜ[𝒪[Kv]] ((1 : 𝒪[Kv]) ⊗ₜ[R₀] s))
  have hval : χ ((1 : Kv) ⊗ₜ[𝒪[Kv]] ((1 : 𝒪[Kv]) ⊗ₜ[R₀] s)) = τ (φ s) := by
    change χ₁ ((Algebra.TensorProduct.cancelBaseChange R₀ 𝒪[Kv] Kv Kv S₀)
      ((1 : Kv) ⊗ₜ[𝒪[Kv]] ((1 : 𝒪[Kv]) ⊗ₜ[R₀] s))) = τ (φ s)
    rw [Algebra.TensorProduct.cancelBaseChange_tmul]
    simp [χ₁, φ']
  rw [hval] at hfix
  exact τ.injective ((absoluteGaloisGroupMap_commutes τ σ (φ s)).trans hfix)

end LocalUnramifiedness

/-! ### Projective coordinates and integral charts at a place `v` -/

section ProjectiveCharts

/-- The `k`-th homogeneous degree-one coordinate in `Sym_L (Fin N → L)`. -/
private abbrev projCoord (L : Type u) [Field L] (N : ℕ) (k : Fin N) :
    _root_.SymmetricAlgebra L (Fin N → L) :=
  _root_.SymmetricAlgebra.ι L (Fin N → L) (Pi.single k 1)

private lemma projCoord_mem (L : Type u) [Field L] (N : ℕ) (k : Fin N) :
    projCoord L N k ∈ homogeneousSubmodule L (Fin N → L) 1 :=
  ι_mem_homogeneousSubmodule L (Fin N → L) (Pi.single k 1)

/-- The `k`-th affine coordinate `x_k / x_j` on the standard chart `D₊(x_j)` of
`Proj (Sym_L (Fin N → L))`. -/
private def projAffCoord (L : Type u) [Field L] (N : ℕ) (j k : Fin N) :
    HomogeneousLocalization.Away (homogeneousSubmodule L (Fin N → L)) (projCoord L N j) :=
  HomogeneousLocalization.Away.mk (homogeneousSubmodule L (Fin N → L))
    (projCoord_mem L N j) 1 (projCoord L N k) (by simp)

private lemma away_algebraMap_eq_mk_zero (L : Type u) [Field L] (N : ℕ) (j : Fin N) (r : L) :
    algebraMap L (HomogeneousLocalization.Away (homogeneousSubmodule L (Fin N → L))
        (projCoord L N j)) r =
      HomogeneousLocalization.Away.mk (homogeneousSubmodule L (Fin N → L))
        (projCoord_mem L N j) 0 (algebraMap L (_root_.SymmetricAlgebra L (Fin N → L)) r)
        (by simp) := by
  apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_algebraMap,
    IsScalarTower.algebraMap_apply L (_root_.SymmetricAlgebra L (Fin N → L))
      (Localization.Away _),
    ← Localization.mk_one_eq_algebraMap]
  exact congrArg _ (Subtype.ext (pow_zero _).symm)

private lemma away_val_finset_sum {A : Type u} [CommRing A] {σ : Type u}
    [SetLike σ A] [AddSubgroupClass σ A] {𝒜 : ℕ → σ} [GradedRing 𝒜] {f : A} {ι : Type*}
    (s : Finset ι) (g : ι → HomogeneousLocalization.Away 𝒜 f) :
    (∑ k ∈ s, g k).val = ∑ k ∈ s, (g k).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [HomogeneousLocalization.val_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, HomogeneousLocalization.val_add, ih]

/-- The standard opens `D₊(x_j)` (`j : Fin N`) cover `Proj (Sym_L (Fin N → L))`. -/
private theorem iSup_basicOpen_projCoord_eq_top (L : Type u) [Field L] (N : ℕ) :
    ⨆ j : Fin N,
      Proj.basicOpen (homogeneousSubmodule L (Fin N → L)) (projCoord L N j) = ⊤ := by
  refine iSup_basicOpen_ι_eq_top L (Fin N → L) (fun j : Fin N ↦ Pi.single j (1 : L)) ?_
  rw [eq_top_iff]
  intro w _
  have hw : w = ∑ j : Fin N, w j • Pi.single j (1 : L) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rw [hw]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The affine chart ring `Away (Sym_L (Fin N → L)) (x_j)` is generated as an `L`-algebra by the
`N` affine coordinates `x_k / x_j`. -/
private theorem adjoin_projAffCoord_eq_top (L : Type u) [Field L] (N : ℕ) (j : Fin N) :
    Algebra.adjoin L (Set.range (projAffCoord L N j)) = ⊤ := by
  let 𝒜 := homogeneousSubmodule L (Fin N → L)
  have hj := projCoord_mem L N j
  have hkey : ∀ (n : ℕ) (a : _root_.SymmetricAlgebra L (Fin N → L)) (ha : a ∈ 𝒜 n),
      HomogeneousLocalization.Away.mk 𝒜 hj n a (by simpa using ha) ∈
        Algebra.adjoin L (Set.range (projAffCoord L N j)) := by
    intro n a ha
    induction ha using Submodule.pow_induction_on_left' with
    | algebraMap r =>
      have h0 : HomogeneousLocalization.Away.mk 𝒜 hj 0 (algebraMap L _ r) (by
            change algebraMap L _ r ∈ homogeneousSubmodule L (Fin N → L) (0 • 1); simp) =
          algebraMap L (HomogeneousLocalization.Away 𝒜 (projCoord L N j)) r :=
        (away_algebraMap_eq_mk_zero L N j r).symm
      rw [h0]
      exact Subalgebra.algebraMap_mem _ r
    | add a b i ha hb iha ihb =>
      have hadd : HomogeneousLocalization.Away.mk 𝒜 hj i (a + b) (by simpa using add_mem ha hb) =
          HomogeneousLocalization.Away.mk 𝒜 hj i a (by simpa using ha) +
            HomogeneousLocalization.Away.mk 𝒜 hj i b (by simpa using hb) := by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.Away.val_mk, Localization.add_mk_self]
      rw [hadd]
      exact add_mem iha ihb
    | mem_mul c hc i a ha iha =>
      obtain ⟨u, rfl⟩ := hc
      have hca : _root_.SymmetricAlgebra.ι L (Fin N → L) u * a ∈ 𝒜 ((i + 1) • 1) := by
        simpa [add_comm] using
          SetLike.mul_mem_graded (ι_mem_homogeneousSubmodule L (Fin N → L) u) ha
      have hmul : HomogeneousLocalization.Away.mk 𝒜 hj (i + 1)
            (_root_.SymmetricAlgebra.ι L (Fin N → L) u * a) hca =
          HomogeneousLocalization.Away.mk 𝒜 hj 1 (_root_.SymmetricAlgebra.ι L (Fin N → L) u)
            (by simpa only [one_smul] using ι_mem_homogeneousSubmodule L (Fin N → L) u) *
          HomogeneousLocalization.Away.mk 𝒜 hj i a (by simpa using ha) := by
        apply HomogeneousLocalization.val_injective
        simp [HomogeneousLocalization.Away.val_mk, Localization.mk_mul, pow_succ']
      rw [hmul]
      refine mul_mem ?_ iha
      have hu : u = ∑ k : Fin N, u k • Pi.single k (1 : L) := by
        ext k
        simp [Finset.sum_apply, Pi.single_apply]
      have hιu : _root_.SymmetricAlgebra.ι L (Fin N → L) u =
          ∑ k : Fin N, algebraMap L (_root_.SymmetricAlgebra L (Fin N → L)) (u k) *
            projCoord L N k := by
        conv_lhs => rw [hu]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [LinearMap.map_smul, Algebra.smul_def]
      have hlin : HomogeneousLocalization.Away.mk 𝒜 hj 1
            (_root_.SymmetricAlgebra.ι L (Fin N → L) u)
            (by simpa only [one_smul] using ι_mem_homogeneousSubmodule L (Fin N → L) u) =
          ∑ k : Fin N, algebraMap L _ (u k) * projAffCoord L N j k := by
        apply HomogeneousLocalization.val_injective
        rw [HomogeneousLocalization.Away.val_mk, hιu, Localization.mk_sum, away_val_finset_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [HomogeneousLocalization.val_mul, HomogeneousLocalization.val_algebraMap,
          IsScalarTower.algebraMap_apply L (_root_.SymmetricAlgebra L (Fin N → L))
            (Localization.Away _),
          ← Localization.mk_one_eq_algebraMap, projAffCoord, HomogeneousLocalization.Away.val_mk,
          Localization.mk_mul, one_mul]
      rw [hlin]
      exact Subalgebra.sum_mem _ fun k _ ↦
        mul_mem (Subalgebra.algebraMap_mem _ (u k)) (Algebra.subset_adjoin ⟨k, rfl⟩)
  rw [eq_top_iff]
  intro z _
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 hj z
  exact hkey n a (by simpa using ha)

/-- **Integral chart selection for projective points.** Given an `L`-rational point `p` of
`Proj (Sym_L (Fin N → L))` and a finite place `v` of a number field `L`, there exists a standard
affine chart `D₊(x_j)` through which `p` factors via an `L`-algebra homomorphism `ψ` sending every
affine coordinate `x_k / x_j` to an element of `L` with `v`-adic valuation `≤ 1`. -/
private theorem exists_proj_chart_valuation_le_one {L : Type u} [Field L] [NumberField L] {N : ℕ}
    (p : Spec (.of L) ⟶ Proj (homogeneousSubmodule L (Fin N → L)))
    (hp : p ≫ projToSpec L (Fin N → L) = 𝟙 (Spec (.of L)))
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) :
    ∃ (j : Fin N)
      (ψ : HomogeneousLocalization.Away (homogeneousSubmodule L (Fin N → L))
        (projCoord L N j) →ₐ[L] L),
      p = Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        Proj.awayι (homogeneousSubmodule L (Fin N → L)) (projCoord L N j)
          (projCoord_mem L N j) one_pos ∧
      ∀ k : Fin N, v.valuation L (ψ (projAffCoord L N j k)) ≤ 1 := by
  let 𝒜 := homogeneousSubmodule L (Fin N → L)
  have hcov := iSup_basicOpen_projCoord_eq_top L N
  have hmem_top : p (IsLocalRing.closedPoint L) ∈
      (⨆ j : Fin N, Proj.basicOpen 𝒜 (projCoord L N j)) := by
    rw [hcov]; trivial
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, p (IsLocalRing.closedPoint L) ∈
      Proj.basicOpen 𝒜 (projCoord L N j₀) := by
    simpa [TopologicalSpace.Opens.mem_iSup] using hmem_top
  have hrange : ∀ x : Spec (.of L), p x ∈ (Proj.awayι 𝒜 (projCoord L N j₀)
      (projCoord_mem L N j₀) one_pos).opensRange := by
    intro x
    rw [Subsingleton.elim x (IsLocalRing.closedPoint L), Proj.opensRange_awayι]
    exact hj₀
  let ι₀ := Proj.awayι 𝒜 (projCoord L N j₀) (projCoord_mem L N j₀) one_pos
  obtain ⟨p₀, hp₀⟩ : ∃ p₀ : Spec (.of L) ⟶ Spec (.of (HomogeneousLocalization.Away 𝒜
      (projCoord L N j₀))), p₀ ≫ ι₀ = p := by
    refine ⟨IsOpenImmersion.lift ι₀ p (by rintro _ ⟨x, rfl⟩; exact hrange x), ?_⟩
    exact IsOpenImmersion.lift_fac ι₀ p _
  obtain ⟨f₀, hf₀⟩ := Spec.map_surjective p₀
  have halg_away (j : Fin N) :
      CommRingCat.ofHom (algebraMap L (HomogeneousLocalization.Away 𝒜 (projCoord L N j))) =
        CommRingCat.ofHom (algebraMap L (𝒜 0)) ≫
        CommRingCat.ofHom (HomogeneousLocalization.fromZeroRingHom 𝒜
          (Submonoid.powers (projCoord L N j))) := by
    apply CommRingCat.hom_ext
    ext r
    rfl
  have hf₀_comp : (CommRingCat.ofHom
      (algebraMap L (HomogeneousLocalization.Away 𝒜 (projCoord L N j₀)))) ≫ f₀ =
      𝟙 (CommRingCat.of L) := by
    apply Spec.map_injective
    rw [Spec.map_comp, Spec.map_id, hf₀, halg_away j₀, Spec.map_comp, ← Category.assoc]
    have hcomp := congrArg (· ≫ projToSpec L (Fin N → L)) hp₀
    rw [Category.assoc, awayι_projToSpec, hp] at hcomp
    simpa [CommRingCat.ofHom_comp, Category.assoc] using hcomp
  let ψ₀ : HomogeneousLocalization.Away 𝒜 (projCoord L N j₀) →ₐ[L] L :=
    { toRingHom := f₀.hom
      commutes' := fun r ↦ by
        have := congrArg (fun g : CommRingCat.of L ⟶ CommRingCat.of L ↦ g r) hf₀_comp
        simpa using this }
  let lin : (Fin N → L) →ₗ[L] L :=
    ψ₀.toLinearMap ∘ₗ HomogeneousLocalization.Away.mkLinearMap (projCoord_mem L N j₀) 1 ∘ₗ
      (_root_.SymmetricAlgebra.ι L (Fin N → L)).codRestrict (𝒜 (1 • 1))
        (fun w ↦ by simpa only [one_smul] using ι_mem_homogeneousSubmodule L (Fin N → L) w)
  let φ : _root_.SymmetricAlgebra L (Fin N → L) →ₐ[L] L := _root_.SymmetricAlgebra.lift lin
  have hφ_coord (k : Fin N) : φ (projCoord L N k) = ψ₀ (projAffCoord L N j₀ k) := by
    simp [φ, lin, projCoord, projAffCoord]
  have hφ_j₀ : φ (projCoord L N j₀) = 1 := by
    rw [hφ_coord]
    have h1 : projAffCoord L N j₀ j₀ = 1 := by
      apply HomogeneousLocalization.val_injective
      simp [projAffCoord]
    rw [h1, map_one]
  have hu₀ : IsUnit (φ.toRingHom (projCoord L N j₀)) := by
    change IsUnit (φ (projCoord L N j₀))
    rw [hφ_j₀]
    exact isUnit_one
  have hψ₀_eq : ψ₀.toRingHom = HomogeneousLocalization.Away.lift 𝒜 φ.toRingHom hu₀ := by
    ext z
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective 𝒜 (projCoord_mem L N j₀) z
    have hL := ψ₀.apply_awayMk_eq_lift lin (fun w ↦ by simp [lin]) (by simpa using ha)
    have hR := HomogeneousLocalization.Away.lift_mk (𝒜 := 𝒜) φ.toRingHom hu₀
      (projCoord_mem L N j₀) n a ha
    rw [hR]
    have hunit : (↑(hu₀.unit ^ n)⁻¹ : L) = 1 := by
      rw [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val, IsUnit.unit_spec]
      change ((φ (projCoord L N j₀)) ^ n)⁻¹ = 1
      rw [hφ_j₀, one_pow, inv_one]
    rw [hunit, mul_one]
    exact hL
  have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨j₀, Finset.mem_univ j₀⟩
  obtain ⟨j₁, -, hj₁_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin N))
      (fun k ↦ v.valuation L (φ (projCoord L N k))) hne
  have hφ_j₁_ne : φ (projCoord L N j₁) ≠ 0 := by
    intro h0
    have hle := hj₁_max j₀ (Finset.mem_univ j₀)
    rw [hφ_j₀, map_one, h0, map_zero] at hle
    exact not_lt_of_ge hle zero_lt_one
  have hu₁ : IsUnit (φ.toRingHom (projCoord L N j₁)) := hφ_j₁_ne.isUnit
  let ψ₁_ring : HomogeneousLocalization.Away 𝒜 (projCoord L N j₁) →+* L :=
    HomogeneousLocalization.Away.lift 𝒜 φ.toRingHom hu₁
  let ψ₁ : HomogeneousLocalization.Away 𝒜 (projCoord L N j₁) →ₐ[L] L :=
    { toRingHom := ψ₁_ring
      commutes' := fun r ↦ by
        rw [away_algebraMap_eq_mk_zero L N j₁ r]
        change HomogeneousLocalization.Away.lift 𝒜 φ.toRingHom hu₁ _ = r
        rw [HomogeneousLocalization.Away.lift_mk]
        simp [φ] }
  refine ⟨j₁, ψ₁, ?_, fun k ↦ ?_⟩
  · rw [← hp₀, ← hf₀]
    change Spec.map (CommRingCat.ofHom ψ₀.toRingHom) ≫ ι₀ = _
    rw [hψ₀_eq]
    exact Proj.SpecMap_awayLift_awayι_eq φ.toRingHom
      (projCoord_mem L N j₀) one_pos (projCoord_mem L N j₁) one_pos hu₀ hu₁
  · change v.valuation L (HomogeneousLocalization.Away.lift 𝒜 φ.toRingHom hu₁
      (projAffCoord L N j₁ k)) ≤ 1
    rw [projAffCoord, HomogeneousLocalization.Away.lift_mk]
    have hunit : (↑(hu₁.unit ^ 1)⁻¹ : L) = (φ (projCoord L N j₁))⁻¹ := by
      rw [Units.val_inv_eq_inv_val, pow_one, IsUnit.unit_spec]; rfl
    rw [hunit, map_mul, map_inv₀]
    have hle := hj₁_max k (Finset.mem_univ k)
    have hpos : v.valuation L (φ (projCoord L N j₁)) ≠ 0 := by
      rw [ne_eq, Valuation.zero_iff]
      exact hφ_j₁_ne
    calc v.valuation L (φ (projCoord L N k)) * (v.valuation L (φ (projCoord L N j₁)))⁻¹
        ≤ v.valuation L (φ (projCoord L N j₁)) * (v.valuation L (φ (projCoord L N j₁)))⁻¹ :=
          mul_le_mul_of_nonneg_right hle zero_le
      _ = 1 := mul_inv_cancel₀ hpos

end ProjectiveCharts

/-! ### Chevalley–Weil spreading out of finite étale covers of projective varieties -/

section ChevalleyWeil

private lemma algebraMap_adicCompletion_mem_integer_of_valuation_le_one
    {L : Type u} [Field L] [NumberField L]
    (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L))
    {c : L} (hc : v.valuation L c ≤ 1) :
    algebraMap L (v.adicCompletion L) c ∈ 𝒪[v.adicCompletion L] := by
  rw [IsDedekindDomain.HeightOneSpectrum.integer_eq_adicCompletionIntegers,
    ValuationSubring.mem_toSubring,
    IsDedekindDomain.HeightOneSpectrum.mem_adicCompletionIntegers]
  have hv : Valued.v (algebraMap L (v.adicCompletion L) c) = v.valuation L c := by
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion]
    exact v.valuedAdicCompletion_eq_valuation' c
  rw [hv]
  exact hc

/-- **Chevalley–Weil local unramifiedness for finite étale covers of projective varieties.**
Let `f : X ⟶ Y` be a finite étale morphism of `L`-schemes over a number field `L`, where `Y`
admits a closed immersion into `Proj (Sym_L (Fin N → L))` over `Spec L`. Then there exists a finite
set `S` of finite places of `L` such that for every place `v ∉ S`, every `L`-embedding
`τ : Lˢ →ₐ[L] L_vˢ`, every `L`-point `P` of `Y`, every `Lˢ`-point `Q` of `X` lifting `P`, and
every `σ` in the inertia subgroup of `L_v`, the automorphism `absoluteGaloisGroupMap τ σ` fixes `Q`.
-/
theorem exists_finite_badPrimes_inertia_fix
    {L : Type u} [Field L] [NumberField L] {N : ℕ}
    {X Y : Scheme.{u}} (pX : X ⟶ Spec (.of L)) (pY : Y ⟶ Spec (.of L))
    (f : X ⟶ Y) [IsFinite f] [Etale f] (_ : f ≫ pY = pX)
    (i : Y ⟶ Proj (homogeneousSubmodule L (Fin N → L))) [IsClosedImmersion i]
    (hi : i ≫ projToSpec L (Fin N → L) = pY) :
    ∃ S : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), S.Finite ∧
      ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)), v ∉ S →
        ∀ (τ : SeparableClosure L →ₐ[L] SeparableClosure (v.adicCompletion L))
          (P : Spec (.of L) ⟶ Y), P ≫ pY = 𝟙 (Spec (.of L)) →
        ∀ (Q : Spec (.of (SeparableClosure L)) ⟶ X),
          Q ≫ f = Spec.map (CommRingCat.ofHom (algebraMap L (SeparableClosure L))) ≫ P →
        ∀ (σ : AbsoluteGaloisGroup (v.adicCompletion L)),
          σ ∈ (inertiaSubgroup (v.adicCompletion L)).map
            (absoluteGaloisGroupRestrictEquiv (v.adicCompletion L)).toMonoidHom →
          Spec.map (CommRingCat.ofHom (absoluteGaloisGroupMap τ σ).toRingHom) ≫ Q = Q := by
  classical
  let 𝒜 := homogeneousSubmodule L (Fin N → L)
  let A (j : Fin N) := HomogeneousLocalization.Away 𝒜 (projCoord L N j)
  let U (j : Fin N) : (Proj 𝒜).Opens := Proj.basicOpen 𝒜 (projCoord L N j)
  let ιU (j : Fin N) : Spec (.of (A j)) ⟶ Proj 𝒜 :=
    Proj.awayι 𝒜 (projCoord L N j) (projCoord_mem L N j) one_pos
  have hU (j : Fin N) : IsAffineOpen (U j) := by
    dsimp only [U]
    rw [← Proj.opensRange_awayι 𝒜 (projCoord L N j) (projCoord_mem L N j) one_pos]
    exact isAffineOpen_opensRange (ιU j)
  let V (j : Fin N) : Y.Opens := i ⁻¹ᵁ U j
  have hV (j : Fin N) : IsAffineOpen (V j) := (hU j).preimage i
  let W (j : Fin N) : X.Opens := f ⁻¹ᵁ V j
  have hW (j : Fin N) : IsAffineOpen (W j) := (hV j).preimage f
  let R (j : Fin N) := Γ(Y, V j)
  let S (j : Fin N) := Γ(X, W j)
  let eU (j : Fin N) : (U j).toScheme ≅ Spec (.of (A j)) :=
    Proj.basicOpenIsoSpec 𝒜 (projCoord L N j) (projCoord_mem L N j) one_pos
  let iChart (j : Fin N) : Spec (R j) ⟶ Spec (.of (A j)) :=
    (hV j).isoSpec.inv ≫ (i ∣_ U j) ≫ (eU j).hom
  have hiChart_closed (j : Fin N) : IsClosedImmersion (iChart j) := by
    have : IsClosedImmersion (i ∣_ U j) :=
      IsZariskiLocalAtTarget.restrict (P := @IsClosedImmersion) inferInstance (U j)
    exact IsClosedImmersion.comp _ _
  have hiChart_fac (j : Fin N) : iChart j ≫ ιU j = (hV j).fromSpec ≫ i := by
    dsimp only [iChart, ιU, eU]
    rw [Category.assoc, Category.assoc, ← Proj.basicOpenIsoSpec_inv_ι, Iso.hom_inv_id_assoc,
      morphismRestrict_ι, ← Category.assoc, IsAffineOpen.isoSpec_inv_ι]
  choose π hπ using fun j : Fin N ↦ Spec.map_surjective (iChart j)
  have hπ_surj (j : Fin N) : Function.Surjective (π j).hom := by
    have _ : IsClosedImmersion (Spec.map (π j)) := hπ j ▸ hiChart_closed j
    have hsurj : Function.Surjective ((Spec.map (π j)).appTop).hom :=
      (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map (π j))).2
    have hnat : (Scheme.ΓSpecIso (.of (A j))).inv ≫ (Spec.map (π j)).appTop =
        π j ≫ (Scheme.ΓSpecIso (R j)).inv := by
      rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
      exact Scheme.ΓSpecIso_naturality (π j)
    intro y
    obtain ⟨x, hx⟩ := hsurj ((Scheme.ΓSpecIso (R j)).inv y)
    refine ⟨(Scheme.ΓSpecIso (.of (A j))).hom x, ?_⟩
    have h1 := congrArg (fun g : CommRingCat.of (A j) ⟶ Γ(Spec (R j), ⊤) ↦
      g ((Scheme.ΓSpecIso (.of (A j))).hom x)) hnat
    have h2 : (Scheme.ΓSpecIso (R j)).inv ((π j).hom ((Scheme.ΓSpecIso (.of (A j))).hom x)) =
        (Scheme.ΓSpecIso (R j)).inv y := by
      rw [← hx]
      have h3 : ((Scheme.ΓSpecIso (.of (A j))).inv ≫ (Spec.map (π j)).appTop)
          ((Scheme.ΓSpecIso (.of (A j))).hom x) = (Spec.map (π j)).appTop x := by
        change (Spec.map (π j)).appTop
          (((Scheme.ΓSpecIso (.of (A j))).hom ≫ (Scheme.ΓSpecIso (.of (A j))).inv) x) = _
        rw [Iso.hom_inv_id]
        rfl
      exact h1.symm.trans h3
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (R j)).inv).1 h2
  let algL (j : Fin N) : CommRingCat.of L ⟶ R j :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ pY.appLE ⊤ (V j) (by simp)
  have halgL_spec (j : Fin N) : Spec.map (algL j) = (hV j).fromSpec ≫ pY := by
    have htop := (isAffineOpen_top (Spec (.of L))).SpecMap_appLE_fromSpec pY (hV j)
      (show V j ≤ pY ⁻¹ᵁ ⊤ by simp)
    rw [IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at htop
    dsimp only [algL]
    rw [Spec.map_comp]
    exact htop
  have halg_away (j : Fin N) :
      algebraMap L (A j) =
        (HomogeneousLocalization.fromZeroRingHom 𝒜
          (Submonoid.powers (projCoord L N j))).comp (algebraMap L (𝒜 0)) := by
    apply RingHom.ext
    intro c
    rfl
  have hπ_comm (j : Fin N) (c : L) :
      (π j).hom (algebraMap L (A j) c) = (algL j).hom c := by
    have hspec : Spec.map (CommRingCat.ofHom (algebraMap L (A j)) ≫ π j) = Spec.map (algL j) :=
      calc Spec.map (CommRingCat.ofHom (algebraMap L (A j)) ≫ π j)
          = iChart j ≫ Spec.map (CommRingCat.ofHom (algebraMap L (A j))) := by
              rw [Spec.map_comp, hπ j]
        _ = iChart j ≫ (ιU j ≫ projToSpec L (Fin N → L)) := by
              rw [halg_away j, ← awayι_projToSpec L (Fin N → L) (projCoord_mem L N j) one_pos]
        _ = (hV j).fromSpec ≫ i ≫ projToSpec L (Fin N → L) := by
              rw [← Category.assoc, hiChart_fac j, Category.assoc]
        _ = Spec.map (algL j) := by
              rw [hi, halgL_spec j]
    have heq := Spec.map_injective hspec
    exact congrArg (fun g : CommRingCat.of L ⟶ R j ↦ g c) heq
  let r (j : Fin N) (k : Fin N) : R j := (π j).hom (projAffCoord L N j k)
  have hfin_f (j : Fin N) : (f.app (V j)).hom.Finite := IsFinite.finite_app f (V j) (hV j)
  have het_f (j : Fin N) : (f.app (V j)).hom.Etale := by
    rw [Scheme.Hom.app_eq_appLE]
    exact f.etale_appLE (hV j) (hW j) le_rfl
  have hmodel (j : Fin N) :
      ∃ (R₀ : Subalgebra ℤ (R j)) (S₀ : Type u) (_ : CommRing S₀) (_ : Algebra R₀ S₀)
        (C : Finset L),
        let _ : Algebra (R j) (S j) := (f.app (V j)).hom.toAlgebra
        Algebra.Etale R₀ S₀ ∧ Module.Finite R₀ S₀ ∧
        Nonempty (S j ≃ₐ[R j] R j ⊗[R₀] S₀) ∧
        ∀ (v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)),
          (∀ c ∈ C, v.valuation L c ≤ 1) →
          ∀ (φP : R j →+* L),
            (∀ c : L, φP ((algL j).hom c) = c) →
            (∀ k : Fin N, v.valuation L (φP (r j k)) ≤ 1) →
            ∀ x ∈ R₀, v.valuation L (φP x) ≤ 1 := by
    let _ : Algebra (R j) (S j) := (f.app (V j)).hom.toAlgebra
    have _ : Module.Finite (R j) (S j) := RingHom.finite_algebraMap.mp (hfin_f j)
    have _ : Algebra.Etale (R j) (S j) := RingHom.etale_algebraMap.mp (het_f j)
    obtain ⟨R₀, S₀, _, _, hR₀_fg, hEt₀, hFin₀, he⟩ :=
      Algebra.Etale.exists_subalgebra_fg_of_finite ℤ (R j) (S j)
    obtain ⟨G, hG⟩ := hR₀_fg
    let _ : Algebra L (R j) := (algL j).hom.toAlgebra
    let πAlg : A j →ₐ[L] R j :=
      { toRingHom := (π j).hom
        commutes' := fun c ↦ hπ_comm j c }
    have hR_gen : Algebra.adjoin L (Set.range (r j)) = ⊤ := by
      have h1 : (Algebra.adjoin L (Set.range (projAffCoord L N j))).map πAlg = ⊤ := by
        rw [adjoin_projAffCoord_eq_top L N j, Algebra.map_top, AlgHom.range_eq_top]
        exact hπ_surj j
      rw [AlgHom.map_adjoin, ← Set.range_comp] at h1
      exact h1
    have hexists_poly (g : G) :
        ∃ p : MvPolynomial (Fin N) L, MvPolynomial.aeval (r j) p = (g : R j) := by
      have hmem : (g : R j) ∈ (MvPolynomial.aeval (R := L) (r j)).range := by
        rw [MvPolynomial.aeval_range, hR_gen]
        exact Algebra.mem_top
      exact hmem
    choose poly hpoly using hexists_poly
    let C : Finset L := G.attach.biUnion fun g ↦
      (poly g).support.image (fun d ↦ (poly g).coeff d)
    refine ⟨R₀, S₀, inferInstance, inferInstance, C, hEt₀, hFin₀, he,
      fun v hCv φP hφP_L hφP_r x hx ↦ ?_⟩
    rw [← hG] at hx
    induction hx using Algebra.adjoin_induction with
    | mem g hg =>
      let g' : G := ⟨g, hg⟩
      have hpg : φP g = MvPolynomial.eval (fun k ↦ φP (r j k)) (poly g') := by
        change φP (g' : R j) = _
        rw [← hpoly g']
        let φP_alg : R j →ₐ[L] L :=
          { toRingHom := φP
            commutes' := fun c ↦ hφP_L c }
        change (φP_alg.comp (MvPolynomial.aeval (r j))) (poly g') = _
        rw [MvPolynomial.comp_aeval]
        rfl
      rw [hpg, MvPolynomial.eval_eq']
      refine (v.valuation L).map_sum_le fun d hd ↦ ?_
      rw [map_mul]
      have hcoeff : v.valuation L ((poly g').coeff d) ≤ 1 :=
        hCv _ (Finset.mem_biUnion.mpr ⟨g', Finset.mem_attach _ _,
          Finset.mem_image.mpr ⟨d, hd, rfl⟩⟩)
      have hprod : v.valuation L (∏ k : Fin N, φP (r j k) ^ d k) ≤ 1 := by
        rw [map_prod]
        refine Finset.prod_le_one fun k _ ↦ ?_
        rw [map_pow]
        exact pow_le_one (hφP_r k) (d k)
      simpa using mul_le_mul' hcoeff hprod
    | algebraMap n =>
      have hn : φP (algebraMap ℤ (R j) n) = (n : L) := by simp
      rw [hn]
      have hint : (n : L) =
          algebraMap (NumberField.RingOfIntegers L) L (n : NumberField.RingOfIntegers L) := by
        simp
      rw [hint, IsDedekindDomain.HeightOneSpectrum.valuation_of_algebraMap]
      exact v.intValuation_le_one _
    | add a b _ _ ha hb =>
      rw [map_add]
      exact ((v.valuation L).map_add _ _).trans (max_le ha hb)
    | mul a b _ _ ha hb =>
      rw [map_mul]
      simpa using mul_le_mul' ha hb
  choose R₀ S₀ instCR instAlg C hEt₀ hFin₀ he hvalR₀ using hmodel
  let badSet : Set (IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L)) :=
    ⋃ j : Fin N, ⋃ c ∈ C j, {v | 1 < v.valuation L c}
  have hbad_finite : badSet.Finite := by
    refine Set.finite_iUnion fun j ↦ Set.Finite.biUnion (C j).finite_toSet fun c _ ↦ ?_
    by_cases hc : c = 0
    · subst hc
      have hemp : {v : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers L) |
          1 < v.valuation L (0 : L)} = ∅ := by
        ext v; simp
      rw [hemp]
      exact Set.finite_empty
    · refine (IsDedekindDomain.HeightOneSpectrum.finite_setOfPred_valuation_ne_one
        (R := NumberField.RingOfIntegers L) hc).subset fun v hv ↦ ?_
      exact ne_of_gt hv
  refine ⟨badSet, hbad_finite, fun v hv τ P hP Q hQ σ hσ ↦ ?_⟩
  obtain ⟨j, ψ, hPi, hψ_val⟩ := exists_proj_chart_valuation_le_one (P ≫ i)
    (by rw [Category.assoc, hi, hP]) v
  have hP_in_V : ∀ x : Spec (.of L), P x ∈ (hV j).fromSpec.opensRange := by
    intro x
    rw [IsAffineOpen.opensRange_fromSpec]
    change i (P x) ∈ U j
    dsimp only [U]
    rw [← Scheme.Hom.comp_apply, hPi, Scheme.Hom.comp_apply,
      ← Proj.opensRange_awayι 𝒜 (projCoord L N j) (projCoord_mem L N j) one_pos]
    exact ⟨_, rfl⟩
  let P_V : Spec (.of L) ⟶ Spec (R j) :=
    IsOpenImmersion.lift (hV j).fromSpec P (by rintro _ ⟨x, rfl⟩; exact hP_in_V x)
  have hP_V : P_V ≫ (hV j).fromSpec = P := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φP, hφP⟩ := Spec.map_surjective P_V
  have hφP_L (c : L) : φP.hom ((algL j).hom c) = c := by
    have hspec : Spec.map (algL j ≫ φP) = Spec.map (𝟙 (CommRingCat.of L)) := by
      rw [Spec.map_comp, Spec.map_id, hφP, halgL_spec j, ← Category.assoc, hP_V, hP]
    exact congrArg (fun g : CommRingCat.of L ⟶ CommRingCat.of L ↦ g c)
      (Spec.map_injective hspec)
  have hφP_π : φP.hom.comp (π j).hom = ψ.toRingHom := by
    have hspec : Spec.map (π j ≫ φP) = Spec.map (CommRingCat.ofHom ψ.toRingHom) := by
      rw [← cancel_mono (ιU j), Spec.map_comp, hφP, hπ j, Category.assoc, hiChart_fac j,
        ← Category.assoc, hP_V, hPi]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hφP_r (k : Fin N) : v.valuation L (φP.hom (r j k)) ≤ 1 := by
    have hrk : φP.hom (r j k) = ψ (projAffCoord L N j k) :=
      congrArg (fun g : A j →+* L ↦ g (projAffCoord L N j k)) hφP_π
    rw [hrk]
    exact hψ_val k
  have hQ_in_W : ∀ x : Spec (.of (SeparableClosure L)), Q x ∈ (hW j).fromSpec.opensRange := by
    intro x
    rw [IsAffineOpen.opensRange_fromSpec]
    change f (Q x) ∈ V j
    rw [← Scheme.Hom.comp_apply, hQ, Scheme.Hom.comp_apply]
    simpa [IsAffineOpen.opensRange_fromSpec] using hP_in_V _
  let Q_W : Spec (.of (SeparableClosure L)) ⟶ Spec (S j) :=
    IsOpenImmersion.lift (hW j).fromSpec Q (by rintro _ ⟨x, rfl⟩; exact hQ_in_W x)
  have hQ_W : Q_W ≫ (hW j).fromSpec = Q := IsOpenImmersion.lift_fac _ _ _
  obtain ⟨φQ, hφQ⟩ := Spec.map_surjective Q_W
  have hφQ_compat : φQ.hom.comp (f.app (V j)).hom =
      (algebraMap L (SeparableClosure L)).comp φP.hom := by
    have hspec : Spec.map (f.app (V j) ≫ φQ) =
        Spec.map (φP ≫ CommRingCat.ofHom (algebraMap L (SeparableClosure L))) := by
      rw [← cancel_mono (hV j).fromSpec, Spec.map_comp, Spec.map_comp, hφQ, hφP, Category.assoc,
        Category.assoc, hP_V]
      have hfspec := (hV j).SpecMap_appLE_fromSpec f (hW j) le_rfl
      rw [← Scheme.Hom.app_eq_appLE] at hfspec
      rw [hfspec, ← Category.assoc, hQ_W, hQ]
    exact congrArg CommRingCat.Hom.hom (Spec.map_injective hspec)
  have hCv : ∀ c ∈ C j, v.valuation L c ≤ 1 := by
    intro c hc
    by_contra hlt
    exact hv (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨c, Set.mem_iUnion.mpr
      ⟨hc, lt_of_not_ge hlt⟩⟩⟩)
  have hR₀_val : ∀ x ∈ R₀ j, v.valuation L (φP.hom x) ≤ 1 :=
    hvalR₀ j v hCv φP.hom hφP_L hφP_r
  let ψv : R₀ j →+* 𝒪[v.adicCompletion L] :=
    ((algebraMap L (v.adicCompletion L)).comp
      (φP.hom.comp (R₀ j).subtype)).codRestrict
      𝒪[v.adicCompletion L] fun x ↦
        algebraMap_adicCompletion_mem_integer_of_valuation_le_one v (hR₀_val x.val x.property)
  let _ : Algebra (R j) (S j) := (f.app (V j)).hom.toAlgebra
  have _ : Algebra.Etale (R₀ j) (S₀ j) := hEt₀ j
  have _ : Module.Finite (R₀ j) (S₀ j) := hFin₀ j
  obtain ⟨e⟩ := he j
  let φ₀ : S₀ j →+* SeparableClosure L :=
    φQ.hom.comp (e.symm.toRingHom.comp
      (Algebra.TensorProduct.includeRight (R := R₀ j) (A := R j) (B := S₀ j)).toRingHom)
  have hφ₀_compat (x : R₀ j) :
      τ (φ₀ (algebraMap (R₀ j) (S₀ j) x)) =
        algebraMap 𝒪[v.adicCompletion L] (SeparableClosure (v.adicCompletion L)) (ψv x) := by
    have htmul : ((1 : R j) ⊗ₜ[R₀ j] algebraMap (R₀ j) (S₀ j) x) =
        algebraMap (R j) (R j ⊗[R₀ j] S₀ j) (x : R j) := by
      rw [Algebra.algebraMap_eq_smul_one, TensorProduct.tmul_smul, TensorProduct.smul_tmul',
        Algebra.TensorProduct.algebraMap_apply, Algebra.smul_def, mul_one]
      rfl
    have h1 : e.symm ((1 : R j) ⊗ₜ[R₀ j] algebraMap (R₀ j) (S₀ j) x) =
        algebraMap (R j) (S j) (x : R j) := by
      rw [htmul, e.symm.commutes]
    change τ (φQ.hom (e.symm ((1 : R j) ⊗ₜ[R₀ j] algebraMap (R₀ j) (S₀ j) x))) = _
    rw [h1]
    have h2 : φQ.hom (algebraMap (R j) (S j) (x : R j)) =
        algebraMap L (SeparableClosure L) (φP.hom x.val) :=
      congrArg (fun g : R j →+* SeparableClosure L ↦ g x.val) hφQ_compat
    rw [h2, τ.commutes]
    rw [IsScalarTower.algebraMap_apply 𝒪[v.adicCompletion L] (v.adicCompletion L)
      (SeparableClosure (v.adicCompletion L))]
    rw [IsScalarTower.algebraMap_apply L (v.adicCompletion L)
      (SeparableClosure (v.adicCompletion L))]
    rfl
  have hfix_S₀ (s₀ : S₀ j) :
      absoluteGaloisGroupMap τ σ (φ₀ s₀) = φ₀ s₀ :=
    finiteEtale_adicCompletion_inertia_fix v τ ψv φ₀ hφ₀_compat hσ s₀
  have hfix_S (s : S j) : absoluteGaloisGroupMap τ σ (φQ.hom s) = φQ.hom s := by
    let g := absoluteGaloisGroupMap τ σ
    have heq : s = e.symm (e s) := (e.symm_apply_apply s).symm
    rw [heq]
    induction (e s) using TensorProduct.inductionOn with
    | tmul r' s₀ =>
      have hsplit : e.symm (r' ⊗ₜ[R₀ j] s₀) =
          algebraMap (R j) (S j) r' * e.symm ((1 : R j) ⊗ₜ[R₀ j] s₀) := by
        rw [← e.symm.commutes r', ← map_mul]
        congr 1
        simp [Algebra.TensorProduct.algebraMap_apply]
      rw [hsplit, map_mul, map_mul]
      have hr' : φQ.hom (algebraMap (R j) (S j) r') =
          algebraMap L (SeparableClosure L) (φP.hom r') :=
        congrArg (fun h : R j →+* SeparableClosure L ↦ h r') hφQ_compat
      rw [hr', g.commutes]
      change _ * g (φ₀ s₀) = _ * φ₀ s₀
      rw [hfix_S₀ s₀]
    | add a b ha hb =>
      rw [map_add, map_add, map_add, ha, hb]
  rw [← hQ_W, ← hφQ, ← Category.assoc, ← Spec.map_comp]
  congr 2
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro s
  exact hfix_S s

end ChevalleyWeil

end

end TauCeti.AlgebraicGeometry.AbelianVariety

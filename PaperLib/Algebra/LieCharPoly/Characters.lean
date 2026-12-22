module

public import PaperLib.Algebra.LieCharPoly.Basic
public import PaperLib.Algebra.LieCharPoly.HighestWeightCharacters
public import PaperLib.Algebra.LieCharPoly.LinearFactors
public import Mathlib.Algebra.CharP.Invertible
public import Mathlib.Algebra.Lie.DirectSum
public import Mathlib.Algebra.Lie.TensorProduct
public import TauCeti.Algebra.Lie.HighestWeight.FiniteDimensional
public import TauCeti.Algebra.Lie.Multiplicity
public import TauCeti.Algebra.Lie.Weights.FormalCharacter
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Alternating
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Denominator.Basic
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Invariant
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Numerator

import Mathlib.LinearAlgebra.RootSystem.BaseExists
import TauCeti.Algebra.Lie.Weights.Reflection
import TauCeti.LinearAlgebra.RootSystem.Weyl.DominantIntegral
import TauCeti.LinearAlgebra.RootSystem.Weyl.IntegralDetermination

/-!
# Formal Characters, Weyl-Alternating Inversion, and Cartan Resolution Compatibility

This module develops formal character injectivity via Weyl-alternating inversion and
multivariable characteristic-polynomial rigidity over a splitting Cartan subalgebra of a
finite-dimensional Killing Lie algebra in characteristic zero, without assuming algebraic closure
of the base field.

## Main declarations

* `RootPairing.weylAlternatingSum`, `RootPairing.det_weylGroup_coe_eq_weylSign`,
  `LieModule.weylAlternatingSum_weylVector_mul_formalCharacter`,
  `LieModule.coeff_weylAlternatingSum_weylVector_mul_formalCharacter`,
  `LieModule.nonempty_lieModuleEquiv_iff_formalCharacter_eq`:
  symmetric Weyl-alternating sums, explicit multiplicity inversion, and injectivity of formal
  characters on finite-dimensional representations.
* `LieModule.cartanWeightMult`, `LieModule.charPoly_restrict_cartan`,
  `LieModule.charPoly_cartan_eq_weightPoly`, `LieModule.nonempty_lieModuleEquiv_tfae`,
  `LieModule.charPoly_cartan_tensorProduct`:
  Cartan restriction, representation isomorphism rigidity, and tensor-product compatibility with
  the resolution product `MvPolynomial.resolutionMul`.

## References

* Amin Geng, Shoumin Liu, Xumin Wang, *Characteristic polynomials and finitely dimensional
  representations of simple Lie Algebras*, arXiv:2211.00979 (2022) (source licensed under CC0
  1.0).
-/

public section

open scoped BigOperators DirectSum TensorProduct

/-! ### 1. Symmetric Weyl-alternating sums, reflection determinants, and character injectivity -/

namespace RootPairing

section WeylAlternatingSum

open TauCeti

variable {ι : Type*} {R : Type*} {M : Type*} {N : Type*}
  [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N) [Finite ι] [CharZero R] [IsDomain R] [Invertible (2 : R)]
  [P.IsCrystallographic] [P.IsReduced] [Fintype P.weylGroup] (b : P.Base)

/-- The symmetric **Weyl alternating sum** `A_μ = ∑_{w ∈ W} sgn(w) e^{w(μ)}` in `ℤ[M]`. -/
@[expose] noncomputable def weylAlternatingSum (μ : M) : AddMonoidAlgebra ℤ M :=
  ∑ w : P.weylGroup, AddMonoidAlgebra.single (w • μ) (weylSign P b w : ℤ)

omit [Invertible (2 : R)] in
theorem weylAlternatingSum_def (μ : M) :
    weylAlternatingSum P b μ =
      ∑ w : P.weylGroup, AddMonoidAlgebra.single (w • μ) (weylSign P b w : ℤ) :=
  rfl

/-- Shifting by `ρ` relates the symmetric Weyl alternating sum to `TauCeti.weylNumerator`:
`A_{λ + ρ} = e^ρ · N(λ)`. -/
theorem weylAlternatingSum_add_weylVector_eq (lam : M) :
    weylAlternatingSum P b (lam + weylVector P b) =
      AddMonoidAlgebra.single (weylVector P b) 1 * weylNumerator P b lam := by
  rw [weylAlternatingSum_def, weylNumerator_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [AddMonoidAlgebra.single_mul_single, one_mul, dotAction_def, add_sub_cancel]

end WeylAlternatingSum

section WeylReflectionDet

open TauCeti

/-- Every Weyl reflection `ofIdx P i` has determinant `-1` on a finite-dimensional weight space
over a characteristic-zero field. -/
theorem det_weylGroup_ofIdx_eq_neg_one {K : Type*} [Field K] [CharZero K]
    {ι M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) (i : ι) :
    LinearMap.det ((P.reflection i : M ≃ₗ[K] M) : M →ₗ[K] M) = -1 := by
  let f := P.coroot' i; let v := P.root i; have hf2 : f v = 2 := P.coroot_root_two i
  have hv0 : v ≠ 0 := fun h ↦ by simp [h] at hf2
  let S := Submodule.span K ({v} : Set M)
  have hc : IsCompl S (LinearMap.ker f) := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff, eq_bot_iff, eq_top_iff]
    refine ⟨fun x ⟨hxS, hxk⟩ ↦ ?_, fun y _ ↦ ?_⟩
    · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hxS
      have ha : a * 2 = 0 := by simpa [map_smul, hf2, smul_eq_mul] using LinearMap.mem_ker.mp hxk
      simp [(mul_eq_zero.mp ha).resolve_right two_ne_zero]
    · have hy : y - (f y / 2) • v ∈ LinearMap.ker f := by
        simp only [LinearMap.mem_ker, map_sub, map_smul, hf2, smul_eq_mul]
        rw [div_mul_cancel₀ _ two_ne_zero, sub_self]
      rw [show y = (f y / 2) • v + (y - (f y / 2) • v) by abel]
      exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) hy
  let e := S.prodEquivOfIsCompl (LinearMap.ker f) hc
  let g : (S × LinearMap.ker f) →ₗ[K] (S × LinearMap.ker f) :=
    ((-1 : K) • LinearMap.id).prodMap LinearMap.id
  have hconj' : (P.reflection i : M →ₗ[K] M) ∘ₗ (e : S × LinearMap.ker f →ₗ[K] M) =
      (e : S × LinearMap.ker f →ₗ[K] M) ∘ₗ g := by
    refine LinearMap.ext ?_; rintro ⟨⟨x, hx⟩, ⟨u, hu⟩⟩
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
    have hfu : f (a • v + u) = 2 * a := by
      simp [map_add, map_smul, hf2, LinearMap.mem_ker.mp hu, smul_eq_mul, mul_comm]
    have hsub : (P.reflection i) (a • v + u) = (-a) • v + u := by
      rw [P.reflection_apply, show P.coroot' i (a • v + u) = f (a • v + u) from rfl, hfu]; module
    simp [e, g, hsub]
  have hconj : (e.symm : M →ₗ[K] S × LinearMap.ker f) ∘ₗ (P.reflection i : M →ₗ[K] M) ∘ₗ
      (e : S × LinearMap.ker f →ₗ[K] M) = g := by
    rw [hconj', ← LinearMap.comp_assoc, show (e.symm : M →ₗ[K] S × LinearMap.ker f) ∘ₗ
      (e : S × LinearMap.ker f →ₗ[K] M) = LinearMap.id from e.symm_comp, LinearMap.id_comp]
  rw [← LinearMap.det_conj (P.reflection i : M →ₗ[K] M) e.symm,
    show (e.symm.symm : (S × LinearMap.ker f) →ₗ[K] M) = e from rfl, hconj,
    LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_id, LinearMap.det_id,
    finrank_span_singleton hv0, pow_one, mul_one, mul_one]

private theorem det_weylGroup_coe_eq_weylSign_of_mem {K : Type*} [Field K] [CharZero K]
    {ι M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Finite ι]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) {w : P.Aut} (hw : w ∈ P.weylGroup) :
    LinearMap.det (w.weightEquiv.toLinearMap : M →ₗ[K] M) = (weylSign P b ⟨w, hw⟩ : K) := by
  induction hw using RootPairing.weylGroup.induction with
  | mem i =>
    have hcoe : ((RootPairing.Equiv.reflection P i).weightEquiv.toLinearMap : M →ₗ[K] M) =
        (P.reflection i : M ≃ₗ[K] M).toLinearMap := by rw [RootPairing.Equiv.reflection_weightEquiv]
    change LinearMap.det
      ((RootPairing.Equiv.reflection P i).weightEquiv.toLinearMap : M →ₗ[K] M) =
      (weylSign P b (RootPairing.weylGroup.ofIdx P i) : K)
    rw [hcoe, det_weylGroup_ofIdx_eq_neg_one P i, weylSign_ofIdx]; norm_num
  | one => change LinearMap.det (LinearMap.id : M →ₗ[K] M) = ((weylSign P b 1 : ℤˣ) : K); simp
  | mul x y hx hy ihx ihy =>
    have hmul : ((x * y : P.Aut).weightEquiv.toLinearMap : M →ₗ[K] M) =
        (x.weightEquiv.toLinearMap : M →ₗ[K] M) ∘ₗ (y.weightEquiv.toLinearMap : M →ₗ[K] M) := by
      ext v; rfl
    rw [hmul, LinearMap.det_comp, ihx, ihy]
    have hsign : weylSign P b ⟨x * y, Subgroup.mul_mem _ hx hy⟩ =
        weylSign P b ⟨x, hx⟩ * weylSign P b ⟨y, hy⟩ := by rw [← map_mul]; rfl
    rw [hsign, Units.val_mul, Int.cast_mul]

/-- For a finite root pairing over a characteristic-zero field, the determinant of `w ∈ W` acting
on the weight space equals `weylSign P b w`. -/
theorem det_weylGroup_coe_eq_weylSign {K : Type*} [Field K] [CharZero K]
    {ι M N : Type*} [AddCommGroup M] [Module K M] [FiniteDimensional K M]
    [AddCommGroup N] [Module K N] (P : RootPairing ι K M N) [Finite ι]
    [P.IsCrystallographic] [P.IsReduced] (b : P.Base) (w : P.weylGroup) :
    LinearMap.det ((w : P.Aut).weightEquiv.toLinearMap : M →ₗ[K] M) = (weylSign P b w : K) :=
  det_weylGroup_coe_eq_weylSign_of_mem P b w.property

end WeylReflectionDet

end RootPairing

namespace LieModule

section FormalCharacterInjectivity

open Finset LieAlgebra RootPairing TauCeti Module

universe u v w w₁ w₂

variable {K : Type u} {L : Type v} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]

/-- The symmetric Weyl denominator `A_ρ` equals `e^ρ · Δ`. -/
theorem weylAlternatingSum_weylVector_eq (b : (IsKilling.rootSystem H).Base)
    [Fintype (IsKilling.rootSystem H).weylGroup] :
    weylAlternatingSum (IsKilling.rootSystem H) b (weylVector (IsKilling.rootSystem H) b) =
      AddMonoidAlgebra.single (weylVector (IsKilling.rootSystem H) b) 1 *
        weylDenominator (IsKilling.rootSystem H) b := by
  rw [← zero_add (weylVector (IsKilling.rootSystem H) b), weylAlternatingSum_add_weylVector_eq,
    weylDenominator_eq_weylNumerator_zero_of_isTriangularizable, zero_add]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
private theorem finsum_mul_left_eq {α : Type*} (a : AddMonoidAlgebra ℤ (Dual K H))
    (f : α → AddMonoidAlgebra ℤ (Dual K H)) (hf : Function.HasFiniteSupport f) :
    a * ∑ᶠ x, f x = ∑ᶠ x, a * f x := by
  classical
  have hsub : Function.support (fun x ↦ a * f x) ⊆ hf.toFinset := fun x hx ↦
    hf.mem_toFinset.mpr fun h0 ↦ hx (by simp [h0])
  rw [finsum_eq_finsetSum_of_support_subset _ hf.coe_toFinset.symm.subset, Finset.mul_sum]
  exact (finsum_eq_finsetSum_of_support_subset _ hsub).symm

private theorem hasFiniteSupport_isotypicMultiplicity_smul
    (b : (IsKilling.rootSystem H).Base) {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M]
    (f : {l : Dual K H // IsDominantIntegral b l} → AddMonoidAlgebra ℤ (Dual K H)) :
    Function.HasFiniteSupport fun lam ↦
      (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) : ℤ) • f lam := by
  refine ((formalCharacter K H M).coeff.support : Set (Dual K H)).toFinite.preimage
    Subtype.val_injective.injOn |>.subset fun lam hlam ↦ ?_
  rw [Set.mem_preimage, Finset.mem_coe, Finsupp.mem_support_iff, Ne,
    formalCharacter_coeff_eq_zero_iff]
  exact genWeightSpace_ne_bot_of_isotypicMultiplicity_irreducibleQuotient_ne_zero' (b := b)
    (M := M) fun h0 ↦ hlam (by simp [h0])

/-- **Weyl character expansion**: for any finite-dimensional `L`-module `M` over a split field `K`,
`ch(M) * Δ = ∑ᶠ λ ∈ P⁺, c_λ(M) • N(λ)`. -/
theorem formalCharacter_mul_weylDenominator_eq_finsum_weylNumerator_of_isTriangularizable
    (b : (IsKilling.rootSystem H).Base) [Fintype (IsKilling.rootSystem H).weylGroup]
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] :
    formalCharacter K H M * weylDenominator (IsKilling.rootSystem H) b =
      ∑ᶠ lam : {l : Dual K H // IsDominantIntegral b l},
        (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) : ℤ) •
          weylNumerator (IsKilling.rootSystem H) b lam.val := by
  classical
  have hsupp := hasFiniteSupport_isotypicMultiplicity_smul b (M := M)
    (fun lam ↦ splitIrreducibleFormalCharacter b lam)
  rw [formalCharacter_eq_finsum_isotypicMultiplicity_smul_of_isTriangularizable b,
    mul_comm _ (weylDenominator (IsKilling.rootSystem H) b), finsum_mul_left_eq _ _ hsupp]
  refine finsum_congr fun lam ↦ ?_
  have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral lam.property
  rw [mul_comm, smul_mul_assoc, splitIrreducibleFormalCharacter_def,
    formalCharacter_mul_weylDenominator_eq_weylNumerator_of_isTriangularizable
      (isHighestWeightVector_irreducibleQuotientGenerator b lam.val)
      (lieSpan_irreducibleQuotientGenerator_eq_top b lam.val)]

/-- **Symmetric Weyl character expansion**: `A_ρ * ch(M) = ∑ᶠ λ ∈ P⁺, c_λ(M) • A_{λ + ρ}`. -/
theorem weylAlternatingSum_weylVector_mul_formalCharacter (b : (IsKilling.rootSystem H).Base)
    [Fintype (IsKilling.rootSystem H).weylGroup] {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] :
    weylAlternatingSum (IsKilling.rootSystem H) b (weylVector (IsKilling.rootSystem H) b) *
        formalCharacter K H M =
      ∑ᶠ lam : {l : Dual K H // IsDominantIntegral b l},
        (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b lam.val) : ℤ) •
          weylAlternatingSum (IsKilling.rootSystem H) b
            (lam.val + weylVector (IsKilling.rootSystem H) b) := by
  classical
  have hsupp := hasFiniteSupport_isotypicMultiplicity_smul b (M := M)
    (fun lam ↦ weylNumerator (IsKilling.rootSystem H) b lam.val)
  rw [weylAlternatingSum_weylVector_eq, mul_assoc,
    mul_comm (weylDenominator (IsKilling.rootSystem H) b) (formalCharacter K H M),
    formalCharacter_mul_weylDenominator_eq_finsum_weylNumerator_of_isTriangularizable b,
    finsum_mul_left_eq _ _ hsupp]
  refine finsum_congr fun lam ↦ ?_; rw [mul_smul_comm, ← weylAlternatingSum_add_weylVector_eq]

/-- **Weyl-alternating inversion (unshifted)**: `[e^ν](Δ · ch(M)) = c_ν(M)` for every dominant
integral weight `ν`, over any splitting Cartan subalgebra. -/
theorem coeff_weylDenominator_mul_formalCharacter_eq_isotypicMultiplicity_of_isTriangularizable
    (b : (IsKilling.rootSystem H).Base) {M : Type w} [AddCommGroup M] [Module K M]
    [LieRingModule L M] [LieModule K L M] [FiniteDimensional K M] {nu : Dual K H}
    (hnu : IsDominantIntegral b nu) :
    (weylDenominator (IsKilling.rootSystem H) b * formalCharacter K H M).coeff nu =
      (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b nu) : ℤ) := by
  classical
  have _ := RootPairing.finite_weylGroup_of_base (IsKilling.rootSystem H) b
  have _ : Fintype (IsKilling.rootSystem H).weylGroup := Fintype.ofFinite _
  let φ : AddMonoidAlgebra ℤ (Dual K H) →+ ℤ :=
    { toFun := fun x ↦ (x * weylDenominator (IsKilling.rootSystem H) b).coeff nu
      map_zero' := by simp
      map_add' := fun x y ↦ by simp [add_mul] }
  have hφ : ∀ x, φ x = (x * weylDenominator (IsKilling.rootSystem H) b).coeff nu := fun _ ↦ rfl
  have hsupp := hasFiniteSupport_isotypicMultiplicity_smul b (M := M)
    (fun lam ↦ splitIrreducibleFormalCharacter b lam)
  have hφ_smul (c : ℤ) (lam : {l : Dual K H // IsDominantIntegral b l}) :
      φ (c • splitIrreducibleFormalCharacter b lam) = c * (if lam.val = nu then 1 else 0) := by
    have _ := finiteDimensional_irreducibleQuotient_of_isDominantIntegral lam.property
    rw [map_zsmul, hφ, splitIrreducibleFormalCharacter_def,
      formalCharacter_mul_weylDenominator_eq_weylNumerator_of_isTriangularizable
        (isHighestWeightVector_irreducibleQuotientGenerator b lam.val)
        (lieSpan_irreducibleQuotientGenerator_eq_top b lam.val)]
    have hlam' := isDominantIntegral_iff_forall_coroot'.mp lam.property
    have hnu' := isDominantIntegral_iff_forall_coroot'.mp hnu
    split_ifs with h
    · subst h; rw [coeff_weylNumerator_self_of_dominantIntegral hlam', zsmul_eq_mul, Int.cast_id,
        mul_one]
    · rw [coeff_weylNumerator_eq_zero_of_dominantIntegral_of_ne hlam' hnu' (Ne.symm h),
        zsmul_eq_mul, mul_zero, mul_zero]
  rw [mul_comm, ← hφ, formalCharacter_eq_finsum_isotypicMultiplicity_smul_of_isTriangularizable b,
    φ.map_finsum hsupp, finsum_eq_single _ ⟨nu, hnu⟩]
  · rw [hφ_smul]; simp
  · intro lam hlam; rw [hφ_smul]; simp [Subtype.ext_iff.not.mp hlam]

/-- **Weyl-alternating inversion (symmetric form)**:
`[e^{ν + ρ}](A_ρ · ch(M)) = c_ν(M)` for every dominant integral weight `ν`. -/
theorem coeff_weylAlternatingSum_weylVector_mul_formalCharacter
    (b : (IsKilling.rootSystem H).Base) [Fintype (IsKilling.rootSystem H).weylGroup]
    {M : Type w} [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]
    [FiniteDimensional K M] {nu : Dual K H} (hnu : IsDominantIntegral b nu) :
    (weylAlternatingSum (IsKilling.rootSystem H) b (weylVector (IsKilling.rootSystem H) b) *
        formalCharacter K H M).coeff (nu + weylVector (IsKilling.rootSystem H) b) =
      (LieModule.isotypicMultiplicity K L M (irreducibleQuotient b nu) : ℤ) := by
  rw [weylAlternatingSum_weylVector_eq, mul_assoc, add_comm nu _,
    AddMonoidAlgebra.coeff_single_mul_apply, neg_add_cancel_left, one_mul]
  exact coeff_weylDenominator_mul_formalCharacter_eq_isotypicMultiplicity_of_isTriangularizable
    b hnu

/-- **Formal character injectivity**: two finite-dimensional `L`-modules over a split field `K`
are isomorphic as `L`-modules if and only if they have the same formal character on `H`. -/
theorem nonempty_lieModuleEquiv_iff_formalCharacter_eq {V : Type w₁} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] {W : Type w₂} [AddCommGroup W]
    [Module K W] [LieRingModule L W] [LieModule K L W] [FiniteDimensional K W] :
    Nonempty (V ≃ₗ⁅K,L⁆ W) ↔ formalCharacter K H V = formalCharacter K H W := by
  refine ⟨fun ⟨e⟩ ↦ formalCharacter_congr (e.restrictLie H), fun hch ↦ ?_⟩
  obtain ⟨b⟩ := (IsKilling.rootSystem H).nonempty_base
  have _ := RootPairing.finite_weylGroup_of_base (IsKilling.rootSystem H) b
  have _ : Fintype (IsKilling.rootSystem H).weylGroup := Fintype.ofFinite _
  obtain ⟨eV⟩ :=
    nonempty_lieModuleEquiv_directSum_irreducibleQuotient_of_isTriangularizable (M := V) b
  obtain ⟨eW⟩ :=
    nonempty_lieModuleEquiv_directSum_irreducibleQuotient_of_isTriangularizable (M := W) b
  have hmult : ∀ lam : {l : Dual K H // IsDominantIntegral b l},
      LieModule.isotypicMultiplicity K L V (irreducibleQuotient b lam.val) =
        LieModule.isotypicMultiplicity K L W (irreducibleQuotient b lam.val) := fun lam ↦ by
    have hV :=
      coeff_weylDenominator_mul_formalCharacter_eq_isotypicMultiplicity_of_isTriangularizable
        (M := V) b lam.property
    have hW :=
      coeff_weylDenominator_mul_formalCharacter_eq_isotypicMultiplicity_of_isTriangularizable
        (M := W) b lam.property
    rw [hch] at hV; exact_mod_cast hV.symm.trans hW
  let eIdx :
      (Σ lam : {l : Dual K H // IsDominantIntegral b l},
        Fin (LieModule.isotypicMultiplicity K L V (irreducibleQuotient b lam.val))) ≃
      (Σ lam : {l : Dual K H // IsDominantIntegral b l},
        Fin (LieModule.isotypicMultiplicity K L W (irreducibleQuotient b lam.val))) :=
    Equiv.sigmaCongrRight fun lam ↦
      ⟨Fin.cast (hmult lam), Fin.cast (hmult lam).symm, fun _ ↦ Fin.ext rfl, fun _ ↦ Fin.ext rfl⟩
  exact ⟨(eV.trans (DirectSum.lieModuleEquivCongrLeft K L eIdx)).trans eW.symm⟩

/-- Formal character equality implies `L`-module isomorphism. -/
theorem nonempty_lieModuleEquiv_of_formalCharacter_eq {V : Type w₁} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] {W : Type w₂} [AddCommGroup W]
    [Module K W] [LieRingModule L W] [LieModule K L W] [FiniteDimensional K W]
    (hch : formalCharacter K H V = formalCharacter K H W) : Nonempty (V ≃ₗ⁅K,L⁆ W) :=
  nonempty_lieModuleEquiv_iff_formalCharacter_eq.mpr hch

end FormalCharacterInjectivity

/-! ### 2. Cartan restriction, isomorphism rigidity, and tensor resolution compatibility -/

open LieAlgebra Module MvPolynomial TauCeti

section CartanCharPoly

universe u v w w₁ w₂

variable {K : Type u} {L : Type v} [Field K] [CharZero K]
  [LieRing L] [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L]
  {H : LieSubalgebra K L} [H.IsCartanSubalgebra] [IsTriangularizable K H L]
  {ιH : Type*}

/-- The linear isomorphism `Dual K H ≃ₗ[K] (ιH → K)` evaluating linear forms on a basis `BH` of
`H`. -/
@[expose] noncomputable def cartanDualEquivFun (BH : Module.Basis ιH K H) :
    Dual K H ≃ₗ[K] (ιH → K) where
  toFun lam i := lam (BH i)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := BH.constr K v
  left_inv lam := BH.ext fun i ↦ by dsimp only; rw [Module.Basis.constr_basis]
  right_inv v := funext fun i ↦ by dsimp only; rw [Module.Basis.constr_basis]

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
@[simp, grind =]
theorem cartanDualEquivFun_apply (BH : Module.Basis ιH K H) (lam : Dual K H) (i : ιH) :
    cartanDualEquivFun BH lam i = lam (BH i) := rfl

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
@[simp, grind =]
theorem cartanDualEquivFun_symm_apply (BH : Module.Basis ιH K H) (v : ιH → K) (i : ιH) :
    (cartanDualEquivFun BH).symm v (BH i) = v i := by
  have h : (cartanDualEquivFun BH).symm v = BH.constr K v := rfl
  rw [h, Module.Basis.constr_basis]

variable (K H) in
/-- The `ℕ`-valued weight multiplicity measure `μ_V ∈ ℕ[ιH → K]` obtained by pushing forward the
formal character of a finite-dimensional `L`-module `V` along `cartanDualEquivFun BH`. -/
@[expose] noncomputable def cartanWeightMult (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    (BH : Module.Basis ιH K H) : AddMonoidAlgebra ℕ (ιH → K) :=
  ∑ w : Weight K H V, AddMonoidAlgebra.single (cartanDualEquivFun BH (w : Dual K H))
    (finrank K (weightSpace V (w : H → K)))

omit [IsKilling K L] [FiniteDimensional K L] [IsTriangularizable K H L] in
theorem cartanWeightMult_def (V : Type w) [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [FiniteDimensional K V] (BH : Module.Basis ιH K H) :
    cartanWeightMult K H V BH = ∑ w : Weight K H V,
      AddMonoidAlgebra.single (cartanDualEquivFun BH (w : Dual K H))
        (finrank K (weightSpace V (w : H → K))) := rfl

omit [CharZero K] [IsTriangularizable K H L] in
private theorem weight_dual_inj {V : Type w} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] :
    Function.Injective (fun w : Weight K H V ↦ (w : Dual K H)) := fun w w' h ↦ by
  ext x; exact LinearMap.congr_fun h x

/-- The integer cast of the coefficient of `cartanWeightMult K H V BH` at `cartanDualEquivFun BH χ`
equals the coefficient of `formalCharacter K H V` at `χ`. -/
@[simp, grind =]
theorem intCast_coeff_cartanWeightMult (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    (BH : Module.Basis ιH K H) (χ : Dual K H) :
    ((cartanWeightMult K H V BH).coeff (cartanDualEquivFun BH χ) : ℤ) =
      (formalCharacter K H V).coeff χ := by
  classical
  rw [cartanWeightMult_def, formalCharacter_coeff, genWeightSpace_eq_weightSpace]
  simp only [AddMonoidAlgebra.coeff_sum, sum_apply, AddMonoidAlgebra.coeff_single,
    Nat.cast_sum]
  by_cases hχ : genWeightSpace V (χ : H → K) = ⊥
  · have hnone : ∀ w : Weight K H V, cartanDualEquivFun BH (w : Dual K H) ≠
        cartanDualEquivFun BH χ := by
      intro w hw
      have hw' := (cartanDualEquivFun BH).injective hw
      have hw'' : (w : H → K) = (χ : H → K) := funext fun x ↦ LinearMap.congr_fun hw' x
      exact w.genWeightSpace_ne_bot V ((congrArg (genWeightSpace V) hw'').trans hχ)
    rw [genWeightSpace_eq_weightSpace] at hχ
    rw [hχ, LieSubmodule.finrank_bot, Nat.cast_zero]
    exact Finset.sum_eq_zero fun w _ ↦ by
      rw [Finsupp.single_eq_of_ne (Ne.symm (hnone w)), Nat.cast_zero]
  · obtain ⟨w₀, hw₀⟩ := exists_weight_coe_eq K H V hχ
    rw [Finset.sum_eq_single w₀]
    · rw [show (w₀ : H → K) = (χ : H → K) from by rw [← hw₀]; rfl]; simp [hw₀]
    · intro w _ hne
      have hne' : cartanDualEquivFun BH (w : Dual K H) ≠ cartanDualEquivFun BH χ := fun h ↦
        hne (weight_dual_inj (((cartanDualEquivFun BH).injective h).trans hw₀.symm))
      simp [Finsupp.single_eq_of_ne (Ne.symm hne')]
    · intro hm; exact absurd (Finset.mem_univ w₀) hm

/-- Two finite-dimensional `L`-modules have equal `cartanWeightMult` iff they have equal
`formalCharacter`. -/
theorem cartanWeightMult_eq_iff_formalCharacter_eq {V : Type w₁} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] {W : Type w₂} [AddCommGroup W]
    [Module K W] [LieRingModule L W] [LieModule K L W] [FiniteDimensional K W]
    (BH : Module.Basis ιH K H) :
    cartanWeightMult K H V BH = cartanWeightMult K H W BH ↔
      formalCharacter K H V = formalCharacter K H W := by
  constructor
  · intro h; refine AddMonoidAlgebra.ext (Finsupp.ext fun χ ↦ ?_)
    have h' := congrArg (fun f : AddMonoidAlgebra ℕ (ιH → K) ↦
      (f.coeff (cartanDualEquivFun BH χ) : ℤ)) h
    simpa [intCast_coeff_cartanWeightMult] using h'
  · intro h; refine AddMonoidAlgebra.ext (Finsupp.ext fun u ↦ ?_)
    obtain ⟨χ, rfl⟩ := (cartanDualEquivFun BH).surjective u
    have h' := congrArg (fun f : AddMonoidAlgebra ℤ (Dual K H) ↦ f.coeff χ) h
    rw [← intCast_coeff_cartanWeightMult V BH χ, ← intCast_coeff_cartanWeightMult W BH χ] at h'
    exact_mod_cast h'

/-- `cartanWeightMult` is additive on binary products. -/
@[simp]
theorem cartanWeightMult_prod {V : Type w₁} [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [FiniteDimensional K V] {W : Type w₂} [AddCommGroup W] [Module K W]
    [LieRingModule L W] [LieModule K L W] [FiniteDimensional K W] (BH : Module.Basis ιH K H) :
    cartanWeightMult K H (V × W) BH = cartanWeightMult K H V BH + cartanWeightMult K H W BH := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun u ↦ ?_)
  obtain ⟨χ, rfl⟩ := (cartanDualEquivFun BH).surjective u; apply Nat.cast_injective (R := ℤ)
  rw [AddMonoidAlgebra.coeff_add, add_apply, Nat.cast_add, intCast_coeff_cartanWeightMult,
    intCast_coeff_cartanWeightMult, intCast_coeff_cartanWeightMult, formalCharacter_prod,
    AddMonoidAlgebra.coeff_add, add_apply]

/-- `cartanWeightMult` is multiplicative on tensor products. -/
@[simp]
theorem cartanWeightMult_tensorProduct {V : Type w₁} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] {W : Type w₂} [AddCommGroup W]
    [Module K W] [LieRingModule L W] [LieModule K L W] [FiniteDimensional K W]
    (BH : Module.Basis ιH K H) :
    cartanWeightMult K H (V ⊗[K] W) BH =
      cartanWeightMult K H V BH * cartanWeightMult K H W BH := by
  classical
  refine AddMonoidAlgebra.ext (Finsupp.ext fun u ↦ ?_)
  obtain ⟨χ, rfl⟩ := (cartanDualEquivFun BH).surjective u; apply Nat.cast_injective (R := ℤ)
  let f := cartanWeightMult K H V BH; let g := cartanWeightMult K H W BH
  change ((cartanWeightMult K H (V ⊗[K] W) BH).coeff (cartanDualEquivFun BH χ) : ℤ) =
    (((f * g).coeff (cartanDualEquivFun BH χ) : ℕ) : ℤ)
  rw [intCast_coeff_cartanWeightMult]
  have hten := congrArg (fun x : AddMonoidAlgebra ℤ (Dual K H) ↦ x.coeff χ)
    (formalCharacter_tensor (K := K) (L := H) (M := V) (N := W))
  erw [hten]; rw [AddMonoidAlgebra.coeff_mul, AddMonoidAlgebra.coeff_mul]
  change (∑ x ∈ (formalCharacter K H V).coeff.support,
      ∑ y ∈ (formalCharacter K H W).coeff.support, if x + y = χ then
        (formalCharacter K H V).coeff x * (formalCharacter K H W).coeff y else 0) =
    ((∑ a ∈ f.coeff.support, ∑ b ∈ g.coeff.support,
        if a + b = cartanDualEquivFun BH χ then f.coeff a * g.coeff b else 0 : ℕ) : ℤ)
  have hsuppV : f.coeff.support =
      (formalCharacter K H V).coeff.support.image (cartanDualEquivFun BH) := by
    ext v; obtain ⟨ξ, rfl⟩ := (cartanDualEquivFun BH).surjective v
    simp only [f, Finsupp.mem_support_iff, Finset.mem_image,
      (cartanDualEquivFun BH).injective.eq_iff, exists_eq_right, ne_eq]
    rw [← Int.natCast_eq_zero (n := (cartanWeightMult K H V BH).coeff (cartanDualEquivFun BH ξ)),
      intCast_coeff_cartanWeightMult]
  have hsuppW : g.coeff.support =
      (formalCharacter K H W).coeff.support.image (cartanDualEquivFun BH) := by
    ext v; obtain ⟨ξ, rfl⟩ := (cartanDualEquivFun BH).surjective v
    simp only [g, Finsupp.mem_support_iff, Finset.mem_image,
      (cartanDualEquivFun BH).injective.eq_iff, exists_eq_right, ne_eq]
    rw [← Int.natCast_eq_zero (n := (cartanWeightMult K H W BH).coeff (cartanDualEquivFun BH ξ)),
      intCast_coeff_cartanWeightMult]
  rw [Nat.cast_sum, hsuppV, hsuppW, Finset.sum_image fun _ _ _ _ h ↦
    (cartanDualEquivFun BH).injective h]
  refine Finset.sum_congr rfl fun ξ₁ _ ↦ ?_
  rw [Nat.cast_sum, Finset.sum_image fun _ _ _ _ h ↦ (cartanDualEquivFun BH).injective h]
  refine Finset.sum_congr rfl fun ξ₂ _ ↦ ?_
  have hiff : cartanDualEquivFun BH ξ₁ + cartanDualEquivFun BH ξ₂ = cartanDualEquivFun BH χ ↔
      ξ₁ + ξ₂ = χ := by rw [← map_add, (cartanDualEquivFun BH).injective.eq_iff]
  rw [hiff]; split_ifs <;> simp [f, g]

section FintypeCartan

variable [Fintype ιH]

omit [IsKilling K L] [FiniteDimensional K L] [IsTriangularizable K H L] in
private theorem charPoly_weightSpace_eq {V : Type w} [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    (BH : Module.Basis ιH K H) (w : Weight K H V) :
    charPoly K H (weightSpace V (w : H → K)) BH =
      monicLinearPoly (cartanDualEquivFun BH (w : Dual K H)) ^
        finrank K (weightSpace V (w : H → K)) := by
  classical
  let W_w := weightSpace V (w : H → K); let c := Module.Free.chooseBasis K W_w
  have hmat : genericCharMatrix K H W_w BH c =
      Matrix.diagonal (fun _ ↦ monicLinearPoly (cartanDualEquivFun BH (w : Dual K H))) := by
    refine Matrix.ext fun j k ↦ ?_
    have hact : ∀ i : ιH, LinearMap.toMatrix c c (toEnd K H W_w (BH i)) j k =
        if j = k then w (BH i) else 0 := fun i ↦ by
      have hm : toEnd K H W_w (BH i) (c k) = (w : H → K) (BH i) • c k := by
        ext; exact (mem_weightSpace (w : H → K) (c k : V)).mp (c k).property (BH i)
      rw [LinearMap.toMatrix_apply, hm, map_smul, smul_apply, Module.Basis.repr_self,
        Finsupp.single_apply, smul_eq_mul, mul_boole]
    simp only [genericCharMatrix_apply, hact, Matrix.diagonal_apply, monicLinearPoly_def]
    split_ifs with hjk
    · simp only [cartanDualEquivFun_apply, Weight.toLinear_apply]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    · simp
  rw [charPoly_eq_det_genericCharMatrix BH c, hmat, Matrix.det_diagonal, Finset.prod_const,
    Finset.card_univ, Module.finrank_eq_card_chooseBasisIndex]

omit [FiniteDimensional K L] in
/-- **Explicit Cartan characteristic polynomial**: on `H`, `charPoly K H V BH` factors as
`∏_{λ} (z₀ + ∑_i λ(h_i) z_i)^{dim V_λ} = Ψ(μ_V)`. -/
theorem charPoly_cartan_eq_prod_monicLinearPoly (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    (BH : Module.Basis ιH K H) :
    charPoly K H V BH =
      ∏ w : Weight K H V,
        monicLinearPoly (cartanDualEquivFun BH (w : Dual K H)) ^
          finrank K (weightSpace V (w : H → K)) := by
  classical
  let e : (⨁ w : Weight K H V, weightSpace V (w : H → K)) ≃ₗ⁅K,H⁆ V :=
    DirectSum.lieModuleEquivOfIsInternal (fun w : Weight K H V ↦ weightSpace V (w : H → K))
      (isInternal_weightSpace K H V)
  rw [← charPoly_congr BH e, charPoly_directSum]
  exact Finset.prod_congr rfl fun w _ ↦ charPoly_weightSpace_eq BH w

omit [FiniteDimensional K L] in
/-- `charPoly K H V BH` equals `MvPolynomial.weightPoly (cartanWeightMult K H V BH)`. -/
theorem charPoly_cartan_eq_weightPoly (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] (BH : Module.Basis ιH K H) :
    charPoly K H V BH = weightPoly (cartanWeightMult K H V BH) := by
  classical
  rw [charPoly_cartan_eq_prod_monicLinearPoly, cartanWeightMult_def, weightPoly_sum]
  exact Finset.prod_congr rfl fun w _ ↦ (weightPoly_single _ _).symm

omit [FiniteDimensional K L] in
/-- `charPoly K H V BH` splits completely into linear factors over `K`. -/
theorem splitsLinear_charPoly_cartan (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] (BH : Module.Basis ιH K H) :
    SplitsLinear (charPoly K H V BH) := by
  rw [charPoly_cartan_eq_weightPoly]; exact splitsLinear_weightPoly _

omit [FiniteDimensional K L] in
/-- `charPoly K H V BH` belongs to `MvPolynomial.weightPolySet ιH K`. -/
theorem charPoly_cartan_mem_weightPolySet (V : Type w) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] (BH : Module.Basis ιH K H) :
    charPoly K H V BH ∈ weightPolySet ιH K := by
  rw [charPoly_cartan_eq_weightPoly]; exact weightPoly_mem_weightPolySet _

omit [FiniteDimensional K L] in
/-- **Cartan restriction formula**: specializing the complementary basis variables to `0` maps
`charPoly K L V B` to `charPoly K H V BH = weightPoly (cartanWeightMult K H V BH)`. -/
theorem charPoly_restrict_cartan {ιC : Type*} [Fintype ιC] (V : Type w) [AddCommGroup V]
    [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V]
    (BH : Module.Basis ιH K H) (B : Module.Basis (ιH ⊕ ιC) K L)
    (hB : ∀ i, B (.inl i) = (BH i : L)) :
    MvPolynomial.aeval (fun x ↦ Option.elim x (MvPolynomial.X none)
        (Sum.elim (fun i ↦ MvPolynomial.X (some i)) (fun _ ↦ 0))) (charPoly K L V B) =
      weightPoly (cartanWeightMult K H V BH) := by
  rw [charPoly_restrict_sum H BH B hB, charPoly_cartan_eq_weightPoly]

omit [CharZero K] [IsKilling K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] [Fintype ιH] in
private theorem exists_basis_sum_extending (BH : Module.Basis ιH K H) :
    ∃ (ιC : Type v) (_ : Fintype ιC) (B : Module.Basis (ιH ⊕ ιC) K L),
      ∀ i, B (.inl i) = (BH i : L) := by
  classical
  obtain ⟨C, hC⟩ := H.toSubmodule.exists_isCompl
  let ιC := Module.Free.ChooseBasisIndex K C; let _ : Fintype ιC := Fintype.ofFinite ιC
  let BC : Module.Basis ιC K C := Module.Free.chooseBasis K C
  let e : (H.toSubmodule × C) ≃ₗ[K] L := H.toSubmodule.prodEquivOfIsCompl C hC
  refine ⟨ιC, inferInstance, (BH.prod BC).map e, fun i ↦ ?_⟩
  have hp : BH.prod BC (Sum.inl i) = (BH i, 0) :=
    Prod.ext (BH.prod_apply_inl_fst BC i) (BH.prod_apply_inl_snd BC i)
  rw [Module.Basis.map_apply, hp, show e = H.toSubmodule.prodEquivOfIsCompl C hC from rfl,
    Submodule.coe_prodEquivOfIsCompl']
  simp

/-- **Representation isomorphism rigidity**: for finite-dimensional `L`-modules `V` and `W` over
a characteristic-zero field with a splitting Cartan subalgebra `H` (with basis `BH`), and for any
ordered basis `B` of `L`, the following are equivalent:
1. `V` and `W` are isomorphic as `L`-modules;
2. `V` and `W` have equal formal characters on `H`;
3. `charPoly K H V BH = charPoly K H W BH`;
4. `charPoly K L V B = charPoly K L W B`. -/
theorem nonempty_lieModuleEquiv_tfae {ι : Type*} [Fintype ι] (V : Type w₁) [AddCommGroup V]
    [Module K V] [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] (W : Type w₂)
    [AddCommGroup W] [Module K W] [LieRingModule L W] [LieModule K L W] [FiniteDimensional K W]
    (BH : Module.Basis ιH K H) (B : Module.Basis ι K L) :
    List.TFAE [Nonempty (V ≃ₗ⁅K,L⁆ W), formalCharacter K H V = formalCharacter K H W,
      charPoly K H V BH = charPoly K H W BH, charPoly K L V B = charPoly K L W B] := by
  tfae_have 1 → 4 := fun ⟨e⟩ ↦ charPoly_congr B e
  tfae_have 4 → 3 := fun hB ↦ by
    obtain ⟨ιC, _, Bext, hBext⟩ := exists_basis_sum_extending BH
    have hBext_eq : charPoly K L V Bext = charPoly K L W Bext := by
      rw [charPoly_basisChange B Bext, hB, ← charPoly_basisChange B Bext]
    rw [← charPoly_restrict_sum H BH Bext hBext (V := V), hBext_eq,
      charPoly_restrict_sum H BH Bext hBext (V := W)]
  tfae_have 3 → 2 := fun hH ↦ by
    rw [charPoly_cartan_eq_weightPoly, charPoly_cartan_eq_weightPoly] at hH
    exact (cartanWeightMult_eq_iff_formalCharacter_eq BH).mp (weightPoly_injective hH)
  tfae_have 2 → 1 := fun hch ↦ nonempty_lieModuleEquiv_of_formalCharacter_eq hch
  tfae_finish

omit [CharZero K] [IsKilling K L] [FiniteDimensional K L] [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] in
/-- Direct-sum compatibility on `H`:
`charPoly K H (V × W) BH = charPoly K H V BH * charPoly K H W BH`. -/
theorem charPoly_cartan_prod (V : Type w₁) [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [FiniteDimensional K V] (W : Type w₂) [AddCommGroup W] [Module K W]
    [LieRingModule L W] [LieModule K L W] [FiniteDimensional K W] (BH : Module.Basis ιH K H) :
    charPoly K H (V × W) BH = charPoly K H V BH * charPoly K H W BH := charPoly_prod BH

/-- **Tensor-product resolution compatibility**: on a splitting Cartan subalgebra `H`, the
multivariable characteristic polynomial of `V ⊗[K] W` equals the resolution product
`MvPolynomial.resolutionMul` of the Cartan characteristic polynomials of `V` and `W`. -/
theorem charPoly_cartan_tensorProduct (V : Type w₁) [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] (W : Type w₂) [AddCommGroup W]
    [Module K W] [LieRingModule L W] [LieModule K L W] [FiniteDimensional K W]
    (BH : Module.Basis ιH K H) :
    charPoly K H (V ⊗[K] W) BH = resolutionMul (charPoly K H V BH) (charPoly K H W BH) := by
  rw [charPoly_cartan_eq_weightPoly, charPoly_cartan_eq_weightPoly,
    charPoly_cartan_eq_weightPoly, resolutionMul_weightPoly, cartanWeightMult_tensorProduct]

end FintypeCartan
end CartanCharPoly

/-! ### 3. Non-vacuity and benchmark witnesses -/

section Witnesses

/-- Non-vacuity witness on a splitting Cartan subalgebra: every reflection `ofIdx` in the Weyl
group acts on `Dual K H` with determinant `-1` and `weylSign = -1`. -/
theorem det_weylGroup_ofIdx_witness {K L : Type*} [Field K] [CharZero K] [LieRing L]
    [LieAlgebra K L] [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L}
    [H.IsCartanSubalgebra] [IsTriangularizable K H L] (b : (IsKilling.rootSystem H).Base)
    (i : H.root) :
    LinearMap.det (((RootPairing.weylGroup.ofIdx (IsKilling.rootSystem H) i :
      (IsKilling.rootSystem H).Aut).weightEquiv.toLinearMap) : Dual K H →ₗ[K] Dual K H) = -1 := by
  rw [RootPairing.det_weylGroup_coe_eq_weylSign (IsKilling.rootSystem H) b, weylSign_ofIdx]
  norm_num

end Witnesses
end LieModule

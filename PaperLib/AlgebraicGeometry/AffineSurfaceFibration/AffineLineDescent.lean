module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.FieldTheory.GaloisCohomology.AdditiveHilbert90
import TauCeti.FieldTheory.GaloisCohomology.Hilbert90

/-!
# Characteristic-Zero Galois Descent for $\mathbb{A}^1$-Forms

This module proves that over a characteristic-zero field `F`, any commutative `F`-algebra `A`
becoming isomorphic to `Polynomial (AlgebraicClosure F)` after base change to `AlgebraicClosure F`
is already isomorphic over `F` to `Polynomial F`.

The proof transports the Krull-continuous Galois action of `Gal(AlgebraicClosure F / F)` onto
`Polynomial (AlgebraicClosure F)` and trivializes the resulting multiplicative and additive
1-cocycles via `TauCeti.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant` (Hilbert 90) and
`TauCeti.isCoboundary₁_of_isCocycle₁_of_isLocallyConstant` (additive Hilbert 90).

## Main declarations

- `Algebra.nonempty_algEquiv_polynomial_of_algebraicClosure`: characteristic-zero Galois descent
  for $\mathbb{A}^1$-forms.
-/

open scoped TensorProduct

namespace Algebra

private theorem natDegree_apply_X_eq_one {K : Type*} [Field K]
    (g : Polynomial K ≃ₐ[K] Polynomial K) :
    (g Polynomial.X).natDegree = 1 := by
  let p := g Polynomial.X
  let q := g.symm Polynomial.X
  have hcomp : q.comp p = Polynomial.X := by
    have hge : g.toAlgHom = Polynomial.aeval p := Polynomial.algHom_ext (by simp [p])
    calc
      q.comp p = Polynomial.aeval p q := rfl
      _ = g q := by rw [← hge]; rfl
      _ = Polynomial.X := g.apply_symm_apply Polynomial.X
  have hdeg : q.natDegree * p.natDegree = 1 := by
    rw [← Polynomial.natDegree_comp, hcomp, Polynomial.natDegree_X]
  exact Nat.eq_one_of_mul_eq_one_left hdeg

private theorem eq_C_mul_X_add_C_of_natDegree_eq_one {K : Type*} [CommRing K]
    {p : Polynomial K} (hp : p.natDegree = 1) :
    p = Polynomial.C (p.coeff 1) * Polynomial.X + Polynomial.C (p.coeff 0) := by
  ext n
  match n with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private theorem exists_finset_fixing_tensor {F K A : Type*} [Field F] [Field K] [Algebra F K]
    [CommRing A] [Algebra F A] (t : K ⊗[F] A) :
    ∃ S : Finset K, ∀ σ : K ≃ₐ[F] K, (∀ c ∈ S, σ c = c) →
      Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) t = t := by
  classical
  induction t using _root_.TensorProduct.inductionOn with
  | tmul c a =>
    refine ⟨{c}, fun σ hσ ↦ ?_⟩
    simp [hσ c (Finset.mem_singleton_self c)]
  | add t₁ t₂ ih₁ ih₂ =>
    obtain ⟨S₁, h₁⟩ := ih₁
    obtain ⟨S₂, h₂⟩ := ih₂
    refine ⟨S₁ ∪ S₂, fun σ hσ ↦ ?_⟩
    rw [map_add,
      h₁ σ (fun c hc ↦ hσ c (Finset.mem_union_left _ hc)),
      h₂ σ (fun c hc ↦ hσ c (Finset.mem_union_right _ hc))]

private theorem isLocallyConstant_of_finset_fixed {F K : Type*} [Field F] [Field K] [Algebra F K]
    [Algebra.IsAlgebraic F K] {α : Type*} (f : (K ≃ₐ[F] K) → α) (S : Finset K)
    (hf : ∀ σ τ : K ≃ₐ[F] K, (∀ c ∈ S, (σ⁻¹ * τ) c = c) → f τ = f σ) :
    IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro σ
  have : Algebra.IsIntegral F K := Algebra.IsAlgebraic.isIntegral
  have hopen : IsOpen (⋂ c ∈ S, (fun τ : K ≃ₐ[F] K ↦ σ⁻¹ * τ) ⁻¹'
      (MulAction.stabilizer (K ≃ₐ[F] K) c : Set (K ≃ₐ[F] K))) :=
    isOpen_biInter_finset fun c _ ↦
      (stabilizer_isOpen_of_isIntegral (K := F) (L := K) c).preimage
        (continuous_const.mul continuous_id)
  have hmem : σ ∈ ⋂ c ∈ S, (fun τ : K ≃ₐ[F] K ↦ σ⁻¹ * τ) ⁻¹'
      (MulAction.stabilizer (K ≃ₐ[F] K) c : Set (K ≃ₐ[F] K)) := by
    simp only [Set.mem_iInter, Set.mem_preimage, SetLike.mem_coe, MulAction.mem_stabilizer_iff,
      inv_mul_cancel]
    intro c _
    rfl
  filter_upwards [hopen.mem_nhds hmem] with τ hτ
  refine hf σ τ fun c hc ↦ ?_
  have hτc := Set.mem_iInter₂.mp hτ c hc
  simpa [MulAction.mem_stabilizer_iff, AlgEquiv.smul_def] using hτc

private theorem exists_one_tmul_eq_of_fixed {F K A : Type*} [Field F] [Field K] [Algebra F K]
    [IsGalois F K] [CommRing A] [Algebra F A] (t : K ⊗[F] A)
    (ht : ∀ σ : K ≃ₐ[F] K,
      Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) t = t) :
    ∃ z : A, (1 : K) ⊗ₜ[F] z = t := by
  classical
  let b := Module.Basis.ofVectorSpace F A
  let bK := b.baseChange K
  have hrepr : ∀ (σ : K ≃ₐ[F] K) (u : K ⊗[F] A) (i),
      bK.repr (Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) u) i =
        σ (bK.repr u i) := by
    intro σ u i
    induction u using _root_.TensorProduct.inductionOn with
    | tmul c a =>
      have hcongr : Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A) (c ⊗ₜ[F] a) =
          (σ c) ⊗ₜ[F] a := by simp
      rw [hcongr]
      dsimp only [bK]
      simp only [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, map_mul, AlgEquiv.commutes]
    | add u₁ u₂ ih₁ ih₂ =>
      rw [map_add, map_add, add_apply, map_add, add_apply, map_add, ih₁, ih₂]
  have hmem : ∀ i, ∃ r : F, algebraMap F K r = bK.repr t i := fun i ↦
    (InfiniteGalois.mem_range_algebraMap_iff_fixed (k := F) (bK.repr t i)).2 fun σ ↦ by
      rw [← hrepr σ t i, ht σ]
  choose r hr using hmem
  let z : A := ∑ i ∈ (bK.repr t).support, r i • b i
  refine ⟨z, bK.repr.injective ?_⟩
  ext i
  have h1z : (1 : K) ⊗ₜ[F] z = ∑ j ∈ (bK.repr t).support, (algebraMap F K (r j)) • bK j := by
    simp only [z, _root_.TensorProduct.tmul_sum, _root_.TensorProduct.tmul_smul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [bK]
    rw [Module.Basis.baseChange_apply, algebraMap_smul]
  rw [h1z, map_sum, ← FunLike.evalAddMonoidHom_apply, map_sum]
  simp only [FunLike.evalAddMonoidHom_apply, map_smul, Module.Basis.repr_self, smul_apply,
    Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq]
  split_ifs with hi
  · exact hr i
  · exact (Finsupp.notMem_support_iff.mp hi).symm

private theorem bijective_of_lTensor_bijective {F K M N : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N] (f : M →ₗ[F] N)
    (hf : Function.Bijective (LinearMap.lTensor K f)) :
    Function.Bijective f := by
  have hinj_alg : LinearMap.ker (Algebra.linearMap F K) = ⊥ :=
    LinearMap.ker_eq_bot.mpr (algebraMap F K).injective
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K) hinj_alg
  have hπ1 : π 1 = 1 := by
    have := LinearMap.congr_fun hπ 1
    simpa using this
  let retM : (K ⊗[F] M) →ₗ[F] M :=
    _root_.TensorProduct.lift (LinearMap.mk₂ F (fun (c : K) (x : M) ↦ π c • x)
      (fun c₁ c₂ x ↦ by rw [map_add, add_smul])
      (fun r c x ↦ by rw [map_smul, smul_assoc])
      (fun c x₁ x₂ ↦ smul_add _ _ _)
      (fun r c x ↦ smul_comm _ _ _))
  let retN : (K ⊗[F] N) →ₗ[F] N :=
    _root_.TensorProduct.lift (LinearMap.mk₂ F (fun (c : K) (x : N) ↦ π c • x)
      (fun c₁ c₂ x ↦ by rw [map_add, add_smul])
      (fun r c x ↦ by rw [map_smul, smul_assoc])
      (fun c x₁ x₂ ↦ smul_add _ _ _)
      (fun r c x ↦ smul_comm _ _ _))
  have hretM_tmul : ∀ (c : K) (x : M), retM (c ⊗ₜ[F] x) = π c • x := fun _ _ ↦ rfl
  have hretN_tmul : ∀ (c : K) (x : N), retN (c ⊗ₜ[F] x) = π c • x := fun _ _ ↦ rfl
  have hret_nat : ∀ t : K ⊗[F] M, retN (LinearMap.lTensor K f t) = f (retM t) := fun t ↦ by
    induction t using _root_.TensorProduct.inductionOn with
    | tmul c x =>
      simp only [LinearMap.lTensor_tmul, hretM_tmul, hretN_tmul, map_smul]
    | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  refine ⟨fun x₁ x₂ hx ↦ ?_, fun y ↦ ?_⟩
  · have ht : LinearMap.lTensor K f ((1 : K) ⊗ₜ[F] x₁) =
        LinearMap.lTensor K f ((1 : K) ⊗ₜ[F] x₂) := by
      simp [hx]
    have h1 := congr_arg retM (hf.1 ht)
    simpa [hretM_tmul, hπ1] using h1
  · obtain ⟨t, ht⟩ := hf.2 ((1 : K) ⊗ₜ[F] y)
    refine ⟨retM t, ?_⟩
    rw [← hret_nat t, ht, hretN_tmul, hπ1, one_smul]

/-- **Characteristic-zero Galois descent for $\mathbb{A}^1$-forms**: over a characteristic-zero
field `F`, every commutative `F`-algebra `A` whose base change to `AlgebraicClosure F` is
isomorphic to `Polynomial (AlgebraicClosure F)` is already isomorphic over `F` to
`Polynomial F`. -/
public theorem nonempty_algEquiv_polynomial_of_algebraicClosure
    {F : Type*} [Field F] [CharZero F] {A : Type*} [CommRing A] [Algebra F A]
    (φ : (AlgebraicClosure F ⊗[F] A) ≃ₐ[AlgebraicClosure F] Polynomial (AlgebraicClosure F)) :
    Nonempty (A ≃ₐ[F] Polynomial F) := by
  let K := AlgebraicClosure F
  have : Algebra.IsIntegral F K := Algebra.IsAlgebraic.isIntegral
  have : Algebra.IsSeparable F K := Algebra.IsSeparable.of_integral F K
  have : IsGalois F K := {}
  let σA (σ : K ≃ₐ[F] K) : (K ⊗[F] A) ≃ₐ[F] (K ⊗[F] A) :=
    Algebra.TensorProduct.congr σ (AlgEquiv.refl : A ≃ₐ[F] A)
  let ψ (σ : K ≃ₐ[F] K) : Polynomial K ≃ₐ[F] Polynomial K :=
    (φ.restrictScalars F).symm.trans ((σA σ).trans (φ.restrictScalars F))
  have hσA_mul : ∀ (σ τ : K ≃ₐ[F] K) (t : K ⊗[F] A), σA (σ * τ) t = σA σ (σA τ t) := by
    intro σ τ t
    induction t using _root_.TensorProduct.inductionOn with
    | tmul c a =>
      have h1 : σA (σ * τ) (c ⊗ₜ[F] a) = (σ (τ c)) ⊗ₜ[F] a := by simp [σA]
      have h2 : σA τ (c ⊗ₜ[F] a) = (τ c) ⊗ₜ[F] a := by simp [σA]
      have h3 : σA σ ((τ c) ⊗ₜ[F] a) = (σ (τ c)) ⊗ₜ[F] a := by simp [σA]
      rw [h1, h2, h3]
    | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  have hψ_mul : ∀ (σ τ : K ≃ₐ[F] K) (p : Polynomial K), ψ (σ * τ) p = ψ σ (ψ τ p) := by
    intro σ τ p
    change φ (σA (σ * τ) (φ.symm p)) = φ (σA σ (φ.symm (φ (σA τ (φ.symm p)))))
    rw [hσA_mul, φ.symm_apply_apply]
  have hψ_C : ∀ (σ : K ≃ₐ[F] K) (c : K), ψ σ (Polynomial.C c) = Polynomial.C (σ c) := by
    intro σ c
    have h1 : φ.symm (Polynomial.C c) = c ⊗ₜ[F] (1 : A) := by
      rw [← Polynomial.algebraMap_eq, φ.symm.commutes c]
      rfl
    have h2 : σA σ (c ⊗ₜ[F] (1 : A)) = (σ c) ⊗ₜ[F] (1 : A) := by simp [σA]
    have h3 : φ ((σ c) ⊗ₜ[F] (1 : A)) = Polynomial.C (σ c) := by
      rw [← Polynomial.algebraMap_eq, ← φ.commutes (σ c)]
      rfl
    change φ (σA σ (φ.symm (Polynomial.C c))) = Polynomial.C (σ c)
    rw [h1, h2, h3]
  have hdeg : ∀ σ : K ≃ₐ[F] K, (ψ σ Polynomial.X).natDegree = 1 := by
    intro σ
    let g : Polynomial K ≃ₐ[K] Polynomial K :=
      AlgEquiv.ofCommutes ((Polynomial.mapAlgEquiv σ).symm.trans (ψ σ)).toRingEquiv fun c ↦ by
        change ψ σ ((Polynomial.mapAlgEquiv σ).symm (Polynomial.C c)) = Polynomial.C c
        have hmap : (Polynomial.mapAlgEquiv σ).symm (Polynomial.C c) =
            Polynomial.C (σ.symm c) := by
          apply (Polynomial.mapAlgEquiv σ).injective
          simp
        rw [hmap, hψ_C, σ.apply_symm_apply]
    have hgX : g Polynomial.X = ψ σ Polynomial.X := by
      change ψ σ ((Polynomial.mapAlgEquiv σ).symm Polynomial.X) = ψ σ Polynomial.X
      have hmapX : (Polynomial.mapAlgEquiv σ).symm Polynomial.X = Polynomial.X := by
        apply (Polynomial.mapAlgEquiv σ).injective
        simp
      rw [hmapX]
    rw [← hgX]
    exact natDegree_apply_X_eq_one g
  have hψ_X : ∀ σ : K ≃ₐ[F] K,
      ψ σ Polynomial.X =
        Polynomial.C ((ψ σ Polynomial.X).coeff 1) * Polynomial.X +
          Polynomial.C ((ψ σ Polynomial.X).coeff 0) :=
    fun σ ↦ eq_C_mul_X_add_C_of_natDegree_eq_one (hdeg σ)
  have ha_ne : ∀ σ : K ≃ₐ[F] K, (ψ σ Polynomial.X).coeff 1 ≠ 0 := fun σ ↦ by
    have hlc : (ψ σ Polynomial.X).leadingCoeff ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr
        (Polynomial.ne_zero_of_natDegree_gt (n := 0) (by rw [hdeg σ]; omega))
    simpa [Polynomial.leadingCoeff, hdeg σ] using hlc
  let a : (K ≃ₐ[F] K) → Kˣ := fun σ ↦ Units.mk0 ((ψ σ Polynomial.X).coeff 1) (ha_ne σ)
  let b : (K ≃ₐ[F] K) → K := fun σ ↦ (ψ σ Polynomial.X).coeff 0
  have hψ_X_ab : ∀ σ : K ≃ₐ[F] K,
      ψ σ Polynomial.X = Polynomial.C (a σ : K) * Polynomial.X + Polynomial.C (b σ) :=
    fun σ ↦ hψ_X σ
  obtain ⟨S₀, hS₀⟩ := exists_finset_fixing_tensor (φ.symm Polynomial.X)
  have hψ_eq_of_fixed : ∀ σ τ : K ≃ₐ[F] K, (∀ c ∈ S₀, (σ⁻¹ * τ) c = c) →
      ψ τ Polynomial.X = ψ σ Polynomial.X := by
    intro σ τ hfix
    have h1 : ψ (σ⁻¹ * τ) Polynomial.X = Polynomial.X := by
      change φ (σA (σ⁻¹ * τ) (φ.symm Polynomial.X)) = Polynomial.X
      rw [hS₀ (σ⁻¹ * τ) hfix, φ.apply_symm_apply]
    have h2 : τ = σ * (σ⁻¹ * τ) := by simp
    conv_lhs => rw [h2, hψ_mul, h1]
  have ha_lc : IsLocallyConstant a :=
    isLocallyConstant_of_finset_fixed a S₀ fun σ τ hfix ↦ Units.ext (by
      change (ψ τ Polynomial.X).coeff 1 = (ψ σ Polynomial.X).coeff 1
      rw [hψ_eq_of_fixed σ τ hfix])
  have hb_lc : IsLocallyConstant b :=
    isLocallyConstant_of_finset_fixed b S₀ fun σ τ hfix ↦ by
      change (ψ τ Polynomial.X).coeff 0 = (ψ σ Polynomial.X).coeff 0
      rw [hψ_eq_of_fixed σ τ hfix]
  have ha_cocycle : groupCohomology.IsMulCocycle₁ a := by
    intro σ τ
    apply Units.ext
    have hmul : ψ (σ * τ) Polynomial.X =
        Polynomial.C (σ (a τ : K) * (a σ : K)) * Polynomial.X +
          Polynomial.C (σ (a τ : K) * b σ + σ (b τ)) := by
      rw [hψ_mul, hψ_X_ab τ, map_add, map_mul, hψ_C, hψ_C, hψ_X_ab σ]
      simp only [map_mul, map_add]
      ring
    have hcoeff := congr_arg (fun p : Polynomial K ↦ p.coeff 1) (hmul.symm.trans (hψ_X_ab (σ * τ)))
    simpa [AlgEquiv.smul_units_def] using hcoeff.symm
  obtain ⟨u, hu⟩ := TauCeti.isMulCoboundary₁_of_isMulCocycle₁_of_isLocallyConstant ha_cocycle ha_lc
  have hu_val : ∀ σ : K ≃ₐ[F] K, (a σ : K) = σ (u : K) / (u : K) := fun σ ↦ by
    have := congr_arg Units.val (hu σ)
    simpa [AlgEquiv.smul_units_def] using this.symm
  let Y : Polynomial K := Polynomial.C ((u⁻¹ : Kˣ) : K) * Polynomial.X
  let d : (K ≃ₐ[F] K) → K := fun σ ↦ (σ (u : K))⁻¹ * b σ
  have hψ_Y : ∀ σ : K ≃ₐ[F] K, ψ σ Y = Y + Polynomial.C (d σ) := by
    intro σ
    have hσu_ne : σ (u : K) ≠ 0 := map_ne_zero_iff σ σ.injective |>.mpr u.ne_zero
    have hcoeff : σ ((u⁻¹ : Kˣ) : K) * (a σ : K) = ((u⁻¹ : Kˣ) : K) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀, hu_val σ]
      field_simp [hσu_ne, u.ne_zero]
    have hconst : σ ((u⁻¹ : Kˣ) : K) * b σ = d σ := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
    calc
      ψ σ Y = Polynomial.C (σ ((u⁻¹ : Kˣ) : K)) *
          (Polynomial.C (a σ : K) * Polynomial.X + Polynomial.C (b σ)) := by
        simp only [Y, map_mul, hψ_C, hψ_X_ab]
      _ = Polynomial.C (σ ((u⁻¹ : Kˣ) : K) * (a σ : K)) * Polynomial.X +
          Polynomial.C (σ ((u⁻¹ : Kˣ) : K) * b σ) := by
        simp only [map_mul]; ring
      _ = Y + Polynomial.C (d σ) := by
        rw [hcoeff, hconst]
  have hd_cocycle : groupCohomology.IsCocycle₁ d := by
    intro σ τ
    have h1 : Y + Polynomial.C (d (σ * τ)) = Y + Polynomial.C (σ (d τ) + d σ) := by
      calc
        Y + Polynomial.C (d (σ * τ)) = ψ (σ * τ) Y := (hψ_Y (σ * τ)).symm
        _ = ψ σ (ψ τ Y) := hψ_mul σ τ Y
        _ = ψ σ (Y + Polynomial.C (d τ)) := by rw [hψ_Y τ]
        _ = (Y + Polynomial.C (d σ)) + Polynomial.C (σ (d τ)) := by rw [map_add, hψ_Y σ, hψ_C]
        _ = Y + Polynomial.C (σ (d τ) + d σ) := by rw [map_add]; ring
    exact Polynomial.C_injective (add_left_cancel h1)
  have hd_lc : IsLocallyConstant d := by
    classical
    refine isLocallyConstant_of_finset_fixed d (insert (u : K) S₀) fun σ τ hfix ↦ ?_
    have hfix_S₀ : ∀ c ∈ S₀, (σ⁻¹ * τ) c = c := fun c hc ↦ hfix c (Finset.mem_insert_of_mem hc)
    have hfix_u : (σ⁻¹ * τ) (u : K) = (u : K) := hfix (u : K) (Finset.mem_insert_self _ _)
    have hτu : τ (u : K) = σ (u : K) := by
      have := congr_arg σ hfix_u
      simpa [AlgEquiv.mul_apply] using this
    have hb_eq : b τ = b σ := by
      change (ψ τ Polynomial.X).coeff 0 = (ψ σ Polynomial.X).coeff 0
      rw [hψ_eq_of_fixed σ τ hfix_S₀]
    simp only [d, hτu, hb_eq]
  obtain ⟨v, hv⟩ := TauCeti.isCoboundary₁_of_isCocycle₁_of_isLocallyConstant hd_cocycle hd_lc
  let W : Polynomial K := Y - Polynomial.C v
  have hψ_W : ∀ σ : K ≃ₐ[F] K, ψ σ W = W := fun σ ↦ by
    have hvσ : σ v - v = d σ := by simpa [AlgEquiv.smul_def] using hv σ
    calc
      ψ σ W = Y + Polynomial.C (d σ) - Polynomial.C (σ v) := by
        simp only [W, map_sub, hψ_Y, hψ_C]
      _ = Y + Polynomial.C (σ v - v) - Polynomial.C (σ v) := by rw [← hvσ]
      _ = Y - Polynomial.C v := by rw [map_sub]; ring
  have ht_fixed : ∀ σ : K ≃ₐ[F] K, σA σ (φ.symm W) = φ.symm W := fun σ ↦ by
    apply φ.injective
    simpa [ψ] using hψ_W σ
  obtain ⟨z, hz⟩ := exists_one_tmul_eq_of_fixed (φ.symm W) ht_fixed
  have hφz : φ ((1 : K) ⊗ₜ[F] z) = W := by rw [hz, φ.apply_symm_apply]
  let f : Polynomial F →ₐ[F] A := Polynomial.aeval z
  let eW : Polynomial K ≃ₐ[K] Polynomial K :=
    AlgEquiv.ofAlgHom
      (Polynomial.aeval W)
      (Polynomial.aeval (Polynomial.C (u : K) * (Polynomial.X + Polynomial.C v)))
      (Polynomial.algHom_ext <| by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
          map_mul, map_add, Polynomial.aeval_C, W, Y, Units.val_inv_eq_inv_val]
        simp only [Polynomial.algebraMap_eq]
        have hu0 : (u : K) ≠ 0 := u.ne_zero
        calc
          Polynomial.C (u : K) *
              (Polynomial.C (u : K)⁻¹ * Polynomial.X - Polynomial.C v + Polynomial.C v)
              = Polynomial.C ((u : K) * (u : K)⁻¹) * Polynomial.X := by rw [map_mul]; ring
          _ = Polynomial.X := by rw [mul_inv_cancel₀ hu0, map_one, one_mul])
      (Polynomial.algHom_ext <| by
        simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.id_apply, Polynomial.aeval_X,
          map_sub, map_mul, Polynomial.aeval_C, W, Y, Units.val_inv_eq_inv_val]
        simp only [Polynomial.algebraMap_eq]
        have hu0 : (u : K) ≠ 0 := u.ne_zero
        calc
          Polynomial.C (u : K)⁻¹ * (Polynomial.C (u : K) * (Polynomial.X + Polynomial.C v)) -
              Polynomial.C v
              = Polynomial.C ((u : K)⁻¹ * (u : K)) * (Polynomial.X + Polynomial.C v) -
                  Polynomial.C v := by rw [map_mul]; ring
          _ = Polynomial.X := by rw [inv_mul_cancel₀ hu0, map_one, one_mul]; ring)
  let baseF : (K ⊗[F] Polynomial F) →ₐ[K] (K ⊗[F] A) :=
    Algebra.TensorProduct.map (AlgHom.id K K) f
  have hcomp : ((φ.toAlgHom.comp baseF).comp (polyEquivTensor' F K).toAlgHom) = eW.toAlgHom := by
    apply Polynomial.algHom_ext
    have hX : (polyEquivTensor' F K) Polynomial.X = (1 : K) ⊗ₜ[F] Polynomial.X := by simp
    change φ (baseF ((polyEquivTensor' F K) Polynomial.X)) = eW Polynomial.X
    rw [hX]
    simp [baseF, f, hφz, eW]
  have hbij_base : Function.Bijective baseF := by
    have h1 : Function.Bijective (φ ∘ baseF ∘ (polyEquivTensor' F K)) := by
      have heq : (φ ∘ baseF ∘ (polyEquivTensor' F K)) = eW := by
        funext p
        exact AlgHom.congr_fun hcomp p
      rw [heq]
      exact eW.bijective
    have h2 : Function.Bijective (baseF ∘ (polyEquivTensor' F K)) :=
      (φ.bijective.of_comp_iff' _).mp h1
    exact (Function.Bijective.of_comp_iff _ (polyEquivTensor' F K).bijective).mp h2
  have hbase_eq : (LinearMap.lTensor K f.toLinearMap : (K ⊗[F] Polynomial F) → (K ⊗[F] A)) =
      baseF := by
    funext t
    induction t using _root_.TensorProduct.inductionOn with
    | tmul c p => rfl
    | add t₁ t₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  have hbij_f : Function.Bijective f :=
    bijective_of_lTensor_bijective f.toLinearMap (hbase_eq ▸ hbij_base)
  exact ⟨(AlgEquiv.ofBijective f hbij_f).symm⟩

end Algebra

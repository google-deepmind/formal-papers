module

public import PaperLib.RingTheory.LocallyFiniteDerivation.Jordan
public import PaperLib.RingTheory.LocallyFiniteDerivation.JordanAut
public import PaperLib.RingTheory.LocallyFiniteDerivation.NontrivialIsotropy
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The Exponential Map of Locally Finite Derivations over `ℂ`

For any commutative `ℂ`-algebra `A` and locally finite `ℂ`-derivation `D : Derivation ℂ A A`, this
module constructs the analytic exponential automorphism `D.exp hD : A ≃ₐ[ℂ] A` by exponentiating
restrictions of `D` to finite-dimensional `D`-stable subspaces via `NormedSpace.exp`:

1. **Finite-dimensional exponential naturality**: via `LinearEquiv.ofFinrankEq` into `Fin d → ℂ`
   and `NormedSpace.exp` on continuous endomorphisms, every linear map intertwining two operators on
   finite-dimensional `ℂ`-vector spaces intertwines their exponentials, yielding independence of
   subspace choice and multiplicativity via Kronecker sums on tensor products.
2. **Algebraic properties and Jordan compatibility**: `exp(0) = 1`,
   `exp(D₁ + D₂) = exp(D₁) * exp(D₂)` for commuting derivations, `exp(-D) = exp(D)⁻¹`,
   `exp(n • D) = exp(D)^n`, conjugation equivariance, agreement with `D.taylorExpAlgEquiv` on
   locally nilpotent derivations, eigenvalue action `exp(D)(v) = Complex.exp μ • v`, and
   compatibility with the global additive and multiplicative Jordan–Chevalley decompositions
   (`(exp D)_s = exp(D_s)`, `(exp D)_u = exp(D_n)`).
3. **Isotropy comparisons**: `D.isotropySubgroup ≤ (D.exp hD).isotropySubgroup`, commutation
   criterion, equality for locally nilpotent derivations, spectral injectivity criterion, kernel
   exponential subgroup, and a strict containment example
   `D.isotropySubgroup < (D.exp hD).isotropySubgroup` for `2πi X ∂_X` on `ℂ[X_0, X_1]`.

## Main declarations

- `Derivation.IsLocallyFinite.neg`, `Derivation.exp`, `Derivation.exp_zero`,
  `Derivation.exp_add_of_lie_eq_zero`, `Derivation.exp_neg`, `Derivation.exp_nsmul`,
  `Derivation.exp_zsmul`, `Derivation.exp_conjAlgEquiv`, `Derivation.isLocallyFinite_exp`,
  `Derivation.isotropySubgroup_le_isotropySubgroup_exp`,
  `Derivation.exp_apply_of_mem_eigenspace`, `Derivation.exp_eq_taylorExpAlgEquiv`,
  `Derivation.isSemisimple_exp_lfSemisimplePart`, `Derivation.isUnipotent_exp_lfNilpotentPart`,
  `Derivation.lfSemisimplePart_exp`, `Derivation.lfUnipotentPart_exp`.
- `Derivation.mem_isotropySubgroup_exp_of_lie_eq_zero`,
  `Derivation.lie_eq_zero_of_isLocallyNilpotent_of_mem_isotropySubgroup_exp`,
  `Derivation.isotropySubgroup_exp_eq_of_isLocallyNilpotent`,
  `Derivation.isotropySubgroup_exp_eq_of_hasEigenvalue_mem`,
  `Derivation.isotropySubgroup_exp_eq_of_injOn`,
  `Derivation.kerExpSubgroup`, `Derivation.kerExpSubgroup_le_isotropySubgroup`.
- `MvPolynomial.isotropySubgroup_lt_isotropySubgroup_exp_witness`.

## References

* Luis Cid, Marcelo Veloso, *On isotropy group of locally finite derivations on
  $\mathbb{K}[X,Y]$*, arXiv:2603.23709 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped TensorProduct DirectSum

namespace Derivation

/-! ### 1. Finite-dimensional complex operator exponential and naturality -/

section FinDimExp

private noncomputable def finDimCoordEquiv (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] :
    V ≃ₗ[ℂ] (Fin (Module.finrank ℂ V) → ℂ) :=
  LinearEquiv.ofFinrankEq V (Fin (Module.finrank ℂ V) → ℂ) (Module.finrank_fin_fun ℂ).symm

private noncomputable def finDimEndEquiv (V : Type*) [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] :
    Module.End ℂ V ≃ₐ[ℂ] ((Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ V) → ℂ)) :=
  ((finDimCoordEquiv V).conjAlgEquiv ℂ).trans
    (Module.End.toContinuousLinearMap (Fin (Module.finrank ℂ V) → ℂ))

private noncomputable def finDimExp {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (T : Module.End ℂ V) : Module.End ℂ V :=
  (finDimEndEquiv V).symm (NormedSpace.exp (finDimEndEquiv V T))

private lemma finDimEndEquiv_apply_coord {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] (T : Module.End ℂ V) (v : V) :
    (finDimEndEquiv V T) (finDimCoordEquiv V v) = finDimCoordEquiv V (T v) := by
  change (LinearMap.toContinuousLinearMap
    ((finDimCoordEquiv V).toLinearMap ∘ₗ T ∘ₗ (finDimCoordEquiv V).symm.toLinearMap))
    (finDimCoordEquiv V v) = _
  rw [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]

private lemma finDimExp_zero {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] :
    finDimExp (0 : Module.End ℂ V) = 1 := by
  simp [finDimExp, map_zero, NormedSpace.exp_zero, map_one]

private lemma finDimExp_add_of_commute {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {T₁ T₂ : Module.End ℂ V} (hcomm : Commute T₁ T₂) :
    finDimExp (T₁ + T₂) = finDimExp T₁ * finDimExp T₂ := by
  let EndV := (Fin (Module.finrank ℂ V) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ V) → ℂ)
  simp only [finDimExp, map_add]
  have h1 : (finDimEndEquiv V T₁ : EndV) ∈
      Metric.eball 0 (NormedSpace.expSeries ℂ EndV).radius :=
    (NormedSpace.expSeries_radius_eq_top ℂ EndV).symm ▸ edist_lt_top _ _
  have h2 : (finDimEndEquiv V T₂ : EndV) ∈
      Metric.eball 0 (NormedSpace.expSeries ℂ EndV).radius :=
    (NormedSpace.expSeries_radius_eq_top ℂ EndV).symm ▸ edist_lt_top _ _
  rw [NormedSpace.exp_add_of_commute_of_mem_ball (hcomm.map (finDimEndEquiv V)) h1 h2, map_mul]

private lemma finDimExp_nsmul {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    (n : ℕ) (T : Module.End ℂ V) :
    finDimExp (n • T) = finDimExp T ^ n := by
  induction n with
  | zero => rw [zero_smul, pow_zero, finDimExp_zero]
  | succ n ih =>
    rw [succ_nsmul, pow_succ, finDimExp_add_of_commute ((Commute.refl T).smul_left n), ih]

private lemma finDimExp_intertwine {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : V →ₗ[ℂ] W) {T₁ : Module.End ℂ V} {T₂ : Module.End ℂ W}
    (hf : f ∘ₗ T₁ = T₂ ∘ₗ f) :
    f ∘ₗ finDimExp T₁ = finDimExp T₂ ∘ₗ f := by
  let d₁ := Module.finrank ℂ V
  let d₂ := Module.finrank ℂ W
  let eV := finDimCoordEquiv V
  let eW := finDimCoordEquiv W
  let f' : (Fin d₁ → ℂ) →L[ℂ] (Fin d₂ → ℂ) :=
    LinearMap.toContinuousLinearMap (eW.toLinearMap ∘ₗ f ∘ₗ eV.symm.toLinearMap)
  let U₁ := finDimEndEquiv V T₁
  let U₂ := finDimEndEquiv W T₂
  have hf'_apply : ∀ v : V, f' (eV v) = eW (f v) := fun v ↦ by
    change (LinearMap.toContinuousLinearMap (eW.toLinearMap ∘ₗ f ∘ₗ eV.symm.toLinearMap))
      (eV v) = _
    rw [LinearMap.coe_toContinuousLinearMap', LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap, LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply]
  have hcomp : f'.comp U₁ = U₂.comp f' := by
    ext1 x
    have hx := LinearMap.congr_fun hf (eV.symm x)
    have hx' : eW (f (T₁ (eV.symm x))) = eW (T₂ (f (eV.symm x))) := congrArg eW hx
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    nth_rw 1 [← eV.apply_symm_apply x]
    nth_rw 2 [← eV.apply_symm_apply x]
    change f' (U₁ (eV (eV.symm x))) = U₂ (f' (eV (eV.symm x)))
    rw [finDimEndEquiv_apply_coord, hf'_apply, hf'_apply, finDimEndEquiv_apply_coord]
    exact hx'
  have hpow : ∀ k : ℕ, f'.comp (U₁ ^ k) = (U₂ ^ k).comp f' := fun k ↦ by
    induction k with
    | zero =>
      simp only [pow_zero, ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.id_comp]
    | succ k ih =>
      rw [pow_succ', ContinuousLinearMap.mul_def]
      change f'.comp (U₁.comp (U₁ ^ k)) = (U₂ ^ (k + 1)).comp f'
      rw [← ContinuousLinearMap.comp_assoc, hcomp, ContinuousLinearMap.comp_assoc, ih,
        ← ContinuousLinearMap.comp_assoc, pow_succ', ContinuousLinearMap.mul_def]
  have hsum₁ : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • f'.comp (U₁ ^ k))
      (f'.comp (NormedSpace.exp U₁)) := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) U₁).map
      (ContinuousLinearMap.compL ℂ (Fin d₁ → ℂ) (Fin d₁ → ℂ) (Fin d₂ → ℂ) f')
      (ContinuousLinearMap.continuous _)
    have hseq : (⇑(ContinuousLinearMap.compL ℂ (Fin d₁ → ℂ) (Fin d₁ → ℂ) (Fin d₂ → ℂ) f') ∘
        fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • U₁ ^ k) =
        fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • f'.comp (U₁ ^ k) := funext fun k ↦ by
      ext1 y
      simp only [Function.comp_apply, ContinuousLinearMap.compL_apply,
        ContinuousLinearMap.comp_apply, _root_.map_smul, smul_apply]
    exact hseq ▸ h
  have hsum₂ : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (U₂ ^ k).comp f')
      ((NormedSpace.exp U₂).comp f') := by
    have h := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) U₂).map
      ((ContinuousLinearMap.compL ℂ (Fin d₁ → ℂ) (Fin d₂ → ℂ) (Fin d₂ → ℂ)).flip f')
      (ContinuousLinearMap.continuous _)
    have hseq : (⇑((ContinuousLinearMap.compL ℂ (Fin d₁ → ℂ) (Fin d₂ → ℂ) (Fin d₂ → ℂ)).flip f') ∘
        fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • U₂ ^ k) =
        fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (U₂ ^ k).comp f' := funext fun k ↦ by
      ext1 y
      simp only [Function.comp_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.compL_apply, ContinuousLinearMap.comp_apply, smul_apply]
    exact hseq ▸ h
  have hfun : (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • f'.comp (U₁ ^ k)) =
      (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • (U₂ ^ k).comp f') := funext fun k ↦ by
    rw [hpow k]
  have hexp : f'.comp (NormedSpace.exp U₁) = (NormedSpace.exp U₂).comp f' :=
    hsum₁.unique (hfun ▸ hsum₂)
  ext v
  have hv : f' (NormedSpace.exp U₁ (eV v)) = (NormedSpace.exp U₂) (f' (eV v)) :=
    DFunLike.congr_fun hexp (eV v)
  have h1 : f' (NormedSpace.exp U₁ (eV v)) = eW (f (finDimExp T₁ v)) := by
    have hthis : (finDimEndEquiv V) (finDimExp T₁) = NormedSpace.exp U₁ :=
      (finDimEndEquiv V).apply_symm_apply (NormedSpace.exp U₁)
    rw [← DFunLike.congr_fun hthis (eV v), finDimEndEquiv_apply_coord, hf'_apply]
  have h2 : (NormedSpace.exp U₂) (f' (eV v)) = eW (finDimExp T₂ (f v)) := by
    have hthis : (finDimEndEquiv W) (finDimExp T₂) = NormedSpace.exp U₂ :=
      (finDimEndEquiv W).apply_symm_apply (NormedSpace.exp U₂)
    rw [hf'_apply, ← DFunLike.congr_fun hthis (eW (f v)), finDimEndEquiv_apply_coord]
  rw [h1, h2] at hv
  exact eW.injective hv

private lemma finDimExp_apply_of_eigen {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {T : Module.End ℂ V} {v : V} {μ : ℂ} (hv : T v = μ • v) :
    finDimExp T v = Complex.exp μ • v := by
  let f : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V v
  let T₁ : Module.End ℂ ℂ := μ • (1 : Module.End ℂ ℂ)
  have hf : f ∘ₗ T₁ = T ∘ₗ f := by
    apply LinearMap.ext
    intro c
    change (μ * c) • v = T (c • v)
    rw [LinearMap.map_smul, hv, smul_smul, mul_comm]
  have hinter := LinearMap.congr_fun (finDimExp_intertwine f hf) (1 : ℂ)
  have hscalar : finDimExp T₁ = Complex.exp μ • (1 : Module.End ℂ ℂ) := by
    have halg : finDimEndEquiv ℂ T₁ =
        algebraMap ℂ ((Fin (Module.finrank ℂ ℂ) → ℂ) →L[ℂ] (Fin (Module.finrank ℂ ℂ) → ℂ)) μ := by
      rw [Algebra.algebraMap_eq_smul_one]
      change finDimEndEquiv ℂ (μ • (1 : Module.End ℂ ℂ)) = μ • 1
      rw [_root_.map_smul, map_one]
    rw [finDimExp, halg, ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
      AlgEquiv.commutes, Algebra.algebraMap_eq_smul_one]
  rw [hscalar] at hinter
  simpa [f] using hinter.symm

private lemma finDimExp_eq_sum_of_pow_eq_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] {T : Module.End ℂ V} {N : ℕ} (hTN : T ^ N = 0) :
    finDimExp T = ∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • T ^ i := by
  let U := finDimEndEquiv V T
  have hUN : U ^ N = 0 := by rw [← map_pow, hTN, map_zero]
  have hsum : HasSum (fun k : ℕ ↦ (k.factorial : ℂ)⁻¹ • U ^ k)
      (∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • U ^ i) := by
    refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
    rw [Finset.mem_range, not_lt] at hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hUN, zero_mul, smul_zero]
  have hexp : NormedSpace.exp U = ∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • U ^ i :=
    (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) U).unique hsum
  change (finDimEndEquiv V).symm (NormedSpace.exp U) = _
  rw [hexp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [_root_.map_smul, map_pow, AlgEquiv.symm_apply_apply]

end FinDimExp

/-! ### 2. Global exponential of locally finite complex derivations -/

section GlobalExp

variable {A : Type*} [CommRing A] [Algebra ℂ A]

private lemma finDimExp_restrict_eq_of_mem {D : Derivation ℂ A A}
    {V W : Submodule ℂ A} [Module.Finite ℂ V] [Module.Finite ℂ W]
    (hV : ∀ x ∈ V, D x ∈ V) (hW : ∀ x ∈ W, D x ∈ W) {a : A} (haV : a ∈ V) (haW : a ∈ W) :
    (finDimExp (D.toLinearMap.restrict hV) ⟨a, haV⟩ : A) =
      (finDimExp (D.toLinearMap.restrict hW) ⟨a, haW⟩ : A) := by
  let U : Submodule ℂ A := V ⊔ W
  have hU : ∀ x ∈ U, D x ∈ U := fun x hx ↦ by
    rcases Submodule.mem_sup.mp hx with ⟨v, hv, w, hw, rfl⟩
    rw [map_add]
    exact Submodule.add_mem _ (Submodule.mem_sup_left (hV v hv))
      (Submodule.mem_sup_right (hW w hw))
  let iV : V →ₗ[ℂ] U := Submodule.inclusion le_sup_left
  let iW : W →ₗ[ℂ] U := Submodule.inclusion le_sup_right
  have hiV : iV ∘ₗ (D.toLinearMap.restrict hV) = (D.toLinearMap.restrict hU) ∘ₗ iV :=
    LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have hiW : iW ∘ₗ (D.toLinearMap.restrict hW) = (D.toLinearMap.restrict hU) ∘ₗ iW :=
    LinearMap.ext fun ⟨_, _⟩ ↦ rfl
  have h1 := LinearMap.congr_fun (finDimExp_intertwine iV hiV) ⟨a, haV⟩
  have h2 := LinearMap.congr_fun (finDimExp_intertwine iW hiW) ⟨a, haW⟩
  exact (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm

private noncomputable def expFun (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) (a : A) : A :=
  have : Module.Finite ℂ (D.orbitSubmodule a) := hD a
  (finDimExp (D.toLinearMap.restrict fun _ hx ↦ D.map_mem_orbitSubmodule hx)
    ⟨a, D.self_mem_orbitSubmodule a⟩ : A)

private lemma expFun_eq_restrict {D : Derivation ℂ A A} (hD : D.IsLocallyFinite)
    {V : Submodule ℂ A} [Module.Finite ℂ V] (hV : ∀ x ∈ V, D x ∈ V) {a : A} (ha : a ∈ V) :
    expFun D hD a = (finDimExp (D.toLinearMap.restrict hV) ⟨a, ha⟩ : A) := by
  have : Module.Finite ℂ (D.orbitSubmodule a) := hD a
  exact finDimExp_restrict_eq_of_mem _ hV (D.self_mem_orbitSubmodule a) ha

private noncomputable def expAlgHom (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) :
    A →ₐ[ℂ] A where
  toFun := expFun D hD
  map_one' := by
    let V : Submodule ℂ A := ℂ ∙ 1
    have hV : ∀ x ∈ V, D x ∈ V := fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [D.map_smul, D.map_one_eq_zero, smul_zero]
      exact Submodule.zero_mem _
    rw [expFun_eq_restrict hD hV (Submodule.mem_span_singleton_self 1)]
    have hzero : D.toLinearMap.restrict hV = 0 := by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      apply Subtype.ext
      change D (c • 1) = 0
      rw [D.map_smul, D.map_one_eq_zero, smul_zero]
    rw [hzero, finDimExp_zero]
    rfl
  map_mul' a b := by
    let V := D.orbitSubmodule a
    let W := D.orbitSubmodule b
    have : Module.Finite ℂ V := hD a
    have : Module.Finite ℂ W := hD b
    have hV : ∀ x ∈ V, D x ∈ V := fun _ hx ↦ D.map_mem_orbitSubmodule hx
    have hW : ∀ x ∈ W, D x ∈ W := fun _ hx ↦ D.map_mem_orbitSubmodule hx
    let dV : Module.End ℂ V := D.toLinearMap.restrict hV
    let dW : Module.End ℂ W := D.toLinearMap.restrict hW
    let m : V ⊗[ℂ] W →ₗ[ℂ] A :=
      TensorProduct.lift
        { toFun := fun v ↦
            { toFun := fun w ↦ v.val * w.val
              map_add' := fun _ _ ↦ by simp [mul_add]
              map_smul' := fun _ _ ↦ by simp }
          map_add' := fun _ _ ↦ by ext; simp [add_mul]
          map_smul' := fun _ _ ↦ by ext; simp }
    let U : Submodule ℂ A := LinearMap.range m
    have : Module.Finite ℂ U := Module.Finite.range m
    have hU : ∀ x ∈ U, D x ∈ U := fun x hx ↦ by
      rcases hx with ⟨z, rfl⟩
      induction z using TensorProduct.inductionOn with
      | tmul v w =>
        refine ⟨⟨D v.val, hV v.val v.property⟩ ⊗ₜ[ℂ] w + v ⊗ₜ[ℂ] ⟨D w.val, hW w.val w.property⟩, ?_⟩
        simp [m, D.leibniz, smul_eq_mul, add_comm, mul_comm]
      | add _ _ hz₁ hz₂ => rw [map_add, map_add]; exact Submodule.add_mem _ hz₁ hz₂
    let m' : V ⊗[ℂ] W →ₗ[ℂ] U := m.rangeRestrict
    let L : Module.End ℂ (V ⊗[ℂ] W) := dV.rTensor W
    let R : Module.End ℂ (V ⊗[ℂ] W) := dW.lTensor V
    have hcomm : Commute L R := by
      apply TensorProduct.ext'
      intro v w
      simp [L, R, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul]
    have hinter : m' ∘ₗ (L + R) = (D.toLinearMap.restrict hU) ∘ₗ m' :=
      TensorProduct.ext' fun v w ↦ Subtype.ext (by
        simp [L, R, m', m, dV, dW, D.leibniz, smul_eq_mul, add_comm, mul_comm])
    have hexp_m := LinearMap.congr_fun (finDimExp_intertwine m' hinter)
      (⟨a, D.self_mem_orbitSubmodule a⟩ ⊗ₜ[ℂ] ⟨b, D.self_mem_orbitSubmodule b⟩)
    have hL_inter : ∀ w₀ : W,
        (TensorProduct.mk ℂ V W).flip w₀ ∘ₗ dV = L ∘ₗ (TensorProduct.mk ℂ V W).flip w₀ :=
      fun w₀ ↦ LinearMap.ext fun v ↦ rfl
    have hR_inter : ∀ v₀ : V,
        (TensorProduct.mk ℂ V W) v₀ ∘ₗ dW = R ∘ₗ (TensorProduct.mk ℂ V W) v₀ :=
      fun v₀ ↦ LinearMap.ext fun w ↦ rfl
    have hL_exp : ∀ (v : V) (w : W),
        finDimExp L (v ⊗ₜ[ℂ] w) = (finDimExp dV v) ⊗ₜ[ℂ] w := fun v w ↦ by
      have h := LinearMap.congr_fun (finDimExp_intertwine ((TensorProduct.mk ℂ V W).flip w)
        (hL_inter w)) v
      exact h.symm
    have hR_exp : ∀ (v : V) (w : W),
        finDimExp R (v ⊗ₜ[ℂ] w) = v ⊗ₜ[ℂ] (finDimExp dW w) := fun v w ↦ by
      have h := LinearMap.congr_fun (finDimExp_intertwine (TensorProduct.mk ℂ V W v)
        (hR_inter v)) w
      exact h.symm
    rw [LinearMap.comp_apply, LinearMap.comp_apply, finDimExp_add_of_commute hcomm,
      mul_apply_eq_comp, hR_exp, hL_exp] at hexp_m
    have hab : a * b ∈ U :=
      ⟨⟨a, D.self_mem_orbitSubmodule a⟩ ⊗ₜ[ℂ] ⟨b, D.self_mem_orbitSubmodule b⟩, rfl⟩
    have hm_left : (m' ((finDimExp dV ⟨a, D.self_mem_orbitSubmodule a⟩) ⊗ₜ[ℂ]
        (finDimExp dW ⟨b, D.self_mem_orbitSubmodule b⟩)) : A) =
        expFun D hD a * expFun D hD b := by
      rw [expFun_eq_restrict hD hV (D.self_mem_orbitSubmodule a),
        expFun_eq_restrict hD hW (D.self_mem_orbitSubmodule b)]
      rfl
    have hm_right : (m' (⟨a, D.self_mem_orbitSubmodule a⟩ ⊗ₜ[ℂ]
        ⟨b, D.self_mem_orbitSubmodule b⟩) : U) = ⟨a * b, hab⟩ := Subtype.ext rfl
    have hval := congrArg Subtype.val hexp_m
    rw [hm_left, hm_right, ← expFun_eq_restrict hD hU hab] at hval
    exact hval.symm
  map_zero' := by
    let V : Submodule ℂ A := ⊥
    have hV : ∀ x ∈ V, D x ∈ V := fun x hx ↦ by
      simp only [V, Submodule.mem_bot] at hx ⊢; simp [hx]
    rw [expFun_eq_restrict hD hV (Submodule.zero_mem V)]
    exact congrArg Subtype.val (map_zero _)
  map_add' a b := by
    let V := D.orbitSubmodule a ⊔ D.orbitSubmodule b
    have : Module.Finite ℂ (D.orbitSubmodule a) := hD a
    have : Module.Finite ℂ (D.orbitSubmodule b) := hD b
    have hV : ∀ x ∈ V, D x ∈ V := fun x hx ↦ by
      rcases Submodule.mem_sup.mp hx with ⟨u, hu, v, hv, rfl⟩
      rw [map_add]
      exact Submodule.add_mem _ (Submodule.mem_sup_left (D.map_mem_orbitSubmodule hu))
        (Submodule.mem_sup_right (D.map_mem_orbitSubmodule hv))
    have ha : a ∈ V := Submodule.mem_sup_left (D.self_mem_orbitSubmodule a)
    have hb : b ∈ V := Submodule.mem_sup_right (D.self_mem_orbitSubmodule b)
    have hab : a + b ∈ V := Submodule.add_mem _ ha hb
    rw [expFun_eq_restrict hD hV ha, expFun_eq_restrict hD hV hb,
      expFun_eq_restrict hD hV hab, ← Submodule.coe_add, ← map_add]
    rfl
  commutes' r := by
    let V : Submodule ℂ A := ℂ ∙ 1
    have hV : ∀ x ∈ V, D x ∈ V := fun x hx ↦ by
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      rw [D.map_smul, D.map_one_eq_zero, smul_zero]
      exact Submodule.zero_mem _
    have hr : algebraMap ℂ A r ∈ V := by
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r (Submodule.mem_span_singleton_self 1)
    rw [expFun_eq_restrict hD hV hr]
    have hzero : D.toLinearMap.restrict hV = 0 := by
      apply LinearMap.ext
      rintro ⟨x, hx⟩
      rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
      apply Subtype.ext
      change D (c • 1) = 0
      rw [D.map_smul, D.map_one_eq_zero, smul_zero]
    rw [hzero, finDimExp_zero]
    rfl

/-- If `D` is a locally finite `ℂ`-derivation, then `-D` is also locally finite. -/
theorem IsLocallyFinite.neg {D : Derivation ℂ A A} (hD : D.IsLocallyFinite) :
    (-D).IsLocallyFinite := by
  simpa using hD.smul (-1 : ℂ)

private lemma isLocallyFinite_neg {D : Derivation ℂ A A} (hD : D.IsLocallyFinite) :
    (-D).IsLocallyFinite :=
  hD.neg

private lemma expFun_add_of_lie_eq_zero {D₁ D₂ : Derivation ℂ A A}
    (h₁ : D₁.IsLocallyFinite) (h₂ : D₂.IsLocallyFinite) (hcomm : ⁅D₁, D₂⁆ = 0)
    (h₁₂ : (D₁ + D₂).IsLocallyFinite) (a : A) :
    expFun (D₁ + D₂) h₁₂ a = expFun D₁ h₁ (expFun D₂ h₂ a) := by
  classical
  have hcomm_fun : ∀ x : A, D₁ (D₂ x) = D₂ (D₁ x) := fun x ↦ by
    have h := congrFun (congrArg DFunLike.coe hcomm) x
    rw [commutator_apply, zero_apply, sub_eq_zero] at h
    exact h
  have hgrid : ∃ W : Submodule ℂ A, Module.Finite ℂ W ∧ a ∈ W ∧
      (∀ x ∈ W, D₁ x ∈ W) ∧ (∀ x ∈ W, D₂ x ∈ W) := by
    let V₁ := D₁.orbitSubmodule a
    have : Module.Finite ℂ V₁ := h₁ a
    obtain ⟨S₁, hS₁⟩ := Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ V₁)
    let W : Submodule ℂ A := S₁.sup D₂.orbitSubmodule
    have hW_fin : ∀ s : Finset A, Module.Finite ℂ (s.sup D₂.orbitSubmodule : Submodule ℂ A) :=
      fun s ↦ by
        induction s using Finset.induction_on with
        | empty => rw [Finset.sup_empty]; infer_instance
        | insert v s _ ih =>
          rw [Finset.sup_insert]
          have : Module.Finite ℂ (D₂.orbitSubmodule v) := h₂ v
          have : Module.Finite ℂ (s.sup D₂.orbitSubmodule : Submodule ℂ A) := ih
          exact inferInstance
    refine ⟨W, hW_fin S₁, ?_, ?_, ?_⟩
    · have haV : a ∈ Submodule.span ℂ (S₁ : Set A) := by
        rw [hS₁]; exact D₁.self_mem_orbitSubmodule a
      refine Submodule.span_induction ?_ (Submodule.zero_mem _)
        (fun _ _ _ _ hu hv ↦ Submodule.add_mem _ hu hv)
        (fun r _ _ hu ↦ Submodule.smul_mem _ r hu) haV
      intro v hv
      exact Finset.le_sup (f := D₂.orbitSubmodule) (Finset.mem_coe.mp hv)
        (D₂.self_mem_orbitSubmodule v)
    · intro x hx
      have hsub : ∀ v ∈ S₁, ∀ y ∈ D₂.orbitSubmodule v, D₁ y ∈ W := fun v hv y hy ↦ by
        rw [Derivation.orbitSubmodule_def] at hy
        refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv' ↦ by
          rw [map_add]; exact Submodule.add_mem _ hu hv') (fun r _ _ hu ↦ by
          rw [D₁.map_smul]; exact Submodule.smul_mem _ r hu) hy
        rintro _ ⟨n, rfl⟩
        dsimp only
        rw [Function.Semiconj.iterate_right hcomm_fun n v]
        have hv_mem : v ∈ Submodule.span ℂ (S₁ : Set A) :=
          Submodule.subset_span (Finset.mem_coe.mpr hv)
        have hv1 : D₁ v ∈ Submodule.span ℂ (S₁ : Set A) := by
          rw [hS₁] at hv_mem ⊢
          exact D₁.map_mem_orbitSubmodule hv_mem
        have hiter_smul : ∀ (r : ℂ) (z : A), (⇑D₂)^[n] (r • z) = r • (⇑D₂)^[n] z := fun r z ↦ by
          induction n with
          | zero => rfl
          | succ m ih =>
            rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, D₂.map_smul]
        have hlift : ∀ z ∈ Submodule.span ℂ (S₁ : Set A), (⇑D₂)^[n] z ∈ W := fun z hz ↦ by
          refine Submodule.span_induction ?_ (by rw [iterate_map_zero]; exact Submodule.zero_mem _)
            (fun _ _ _ _ hu hv' ↦ by
              rw [iterate_map_add]; exact Submodule.add_mem _ hu hv')
            (fun r _ _ hu ↦ by
              rw [hiter_smul]; exact Submodule.smul_mem _ r hu) hz
          intro s hs
          exact Finset.le_sup (f := D₂.orbitSubmodule) (Finset.mem_coe.mp hs)
            (D₂.iterate_mem_orbitSubmodule s n)
        exact hlift _ hv1
      have hS_sub : ∀ s : Finset A, (∀ v ∈ s, v ∈ S₁) →
          ∀ y ∈ (s.sup D₂.orbitSubmodule : Submodule ℂ A), D₁ y ∈ W := by
        intro s hs
        induction s using Finset.induction_on with
        | empty => intro y hy; simp only [Finset.sup_empty, Submodule.mem_bot] at hy; simp [hy]
        | insert v s _ ih =>
          intro y hy
          rw [Finset.sup_insert] at hy
          rcases Submodule.mem_sup.mp hy with ⟨u, hu, z, hz, rfl⟩
          rw [map_add]
          exact Submodule.add_mem _ (hsub v (hs v (Finset.mem_insert_self v s)) u hu)
            (ih (fun u' hu' ↦ hs u' (Finset.mem_insert_of_mem hu')) z hz)
      exact hS_sub S₁ (fun _ h ↦ h) x hx
    · intro x hx
      suffices hs : ∀ s : Finset A,
          ∀ y ∈ (s.sup D₂.orbitSubmodule : Submodule ℂ A),
            D₂ y ∈ (s.sup D₂.orbitSubmodule : Submodule ℂ A) from
        hs S₁ x hx
      intro s
      induction s using Finset.induction_on with
      | empty => intro y hy; simp only [Finset.sup_empty, Submodule.mem_bot] at hy; simp [hy]
      | insert v s _ ih =>
        intro y hy
        rw [Finset.sup_insert] at hy ⊢
        rcases Submodule.mem_sup.mp hy with ⟨u, hu, z, hz, rfl⟩
        rw [map_add]
        exact Submodule.add_mem _ (Submodule.mem_sup_left (D₂.map_mem_orbitSubmodule hu))
          (Submodule.mem_sup_right (ih z hz))
  obtain ⟨W, _, haW, hW₁, hW₂⟩ := hgrid
  have hW₁₂ : ∀ x ∈ W, (D₁ + D₂) x ∈ W := fun x hx ↦ Submodule.add_mem _ (hW₁ x hx) (hW₂ x hx)
  have hC : Commute (D₁.toLinearMap.restrict hW₁) (D₂.toLinearMap.restrict hW₂) :=
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (hcomm_fun x)
  have hAdd : (D₁ + D₂).toLinearMap.restrict hW₁₂ =
      D₁.toLinearMap.restrict hW₁ + D₂.toLinearMap.restrict hW₂ := by
    apply LinearMap.ext; rintro ⟨x, _⟩; exact Subtype.ext rfl
  have hexp2_mem : expFun D₂ h₂ a ∈ W := by
    rw [expFun_eq_restrict h₂ hW₂ haW]; exact Submodule.coe_mem _
  have hexp_sub : (⟨expFun D₂ h₂ a, hexp2_mem⟩ : W) =
      finDimExp (D₂.toLinearMap.restrict hW₂) ⟨a, haW⟩ :=
    Subtype.ext (expFun_eq_restrict h₂ hW₂ haW)
  rw [expFun_eq_restrict h₁₂ hW₁₂ haW, hAdd, finDimExp_add_of_commute hC, mul_apply_eq_comp,
    ← hexp_sub]
  exact (expFun_eq_restrict h₁ hW₁ hexp2_mem).symm

/-- The exponential automorphism `exp(D) = ∑_{n ≥ 0} (1/n!) D^n ∈ A ≃ₐ[ℂ] A` of a locally finite
`ℂ`-derivation `D`. -/
noncomputable def exp (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) : A ≃ₐ[ℂ] A :=
  AlgEquiv.ofAlgHom (expAlgHom D hD) (expAlgHom (-D) (isLocallyFinite_neg hD))
    (AlgHom.ext fun a ↦ by
      change expFun D hD (expFun (-D) (isLocallyFinite_neg hD) a) = a
      have hcomm : ⁅D, -D⁆ = 0 := by ext x; simp
      have h0 : (D + -D).IsLocallyFinite := by
        rw [add_neg_cancel]; exact isLocallyFinite_zero
      have heq := expFun_add_of_lie_eq_zero hD (isLocallyFinite_neg hD) hcomm h0 a
      rw [← heq]
      have hzero : expFun (D + -D) h0 a = a := by
        let V : Submodule ℂ A := ℂ ∙ a
        have hV : ∀ x ∈ V, (D + -D) x ∈ V := fun x hx ↦ by
          simp only [add_neg_cancel, zero_apply, Submodule.zero_mem]
        rw [expFun_eq_restrict h0 hV (Submodule.mem_span_singleton_self a)]
        have hzv : (D + -D).toLinearMap.restrict hV = 0 := by
          apply LinearMap.ext; rintro ⟨x, _⟩; apply Subtype.ext; simp
        rw [hzv, finDimExp_zero]
        rfl
      exact hzero)
    (AlgHom.ext fun a ↦ by
      change expFun (-D) (isLocallyFinite_neg hD) (expFun D hD a) = a
      have hcomm : ⁅-D, D⁆ = 0 := by ext x; simp
      have h0 : (-D + D).IsLocallyFinite := by
        rw [neg_add_cancel]; exact isLocallyFinite_zero
      have heq := expFun_add_of_lie_eq_zero (isLocallyFinite_neg hD) hD hcomm h0 a
      rw [← heq]
      have hzero : expFun (-D + D) h0 a = a := by
        let V : Submodule ℂ A := ℂ ∙ a
        have hV : ∀ x ∈ V, (-D + D) x ∈ V := fun x hx ↦ by
          simp only [neg_add_cancel, zero_apply, Submodule.zero_mem]
        rw [expFun_eq_restrict h0 hV (Submodule.mem_span_singleton_self a)]
        have hzv : (-D + D).toLinearMap.restrict hV = 0 := by
          apply LinearMap.ext; rintro ⟨x, _⟩; apply Subtype.ext; simp
        rw [hzv, finDimExp_zero]
        rfl
      exact hzero)

private lemma exp_congr {D₁ D₂ : Derivation ℂ A A} (h₁ : D₁.IsLocallyFinite)
    (h₂ : D₂.IsLocallyFinite) (h : D₁ = D₂) : D₁.exp h₁ = D₂.exp h₂ := by
  subst h; rfl

@[simp]
theorem exp_zero :
    (0 : Derivation ℂ A A).exp isLocallyFinite_zero = 1 := by
  ext a
  change expFun (0 : Derivation ℂ A A) isLocallyFinite_zero a = a
  let V : Submodule ℂ A := ℂ ∙ a
  have hV : ∀ x ∈ V, (0 : Derivation ℂ A A) x ∈ V := fun _ _ ↦ by simp
  rw [expFun_eq_restrict isLocallyFinite_zero hV (Submodule.mem_span_singleton_self a)]
  have hz : (0 : Derivation ℂ A A).toLinearMap.restrict hV = 0 := by
    apply LinearMap.ext; rintro ⟨x, _⟩; apply Subtype.ext; simp
  rw [hz, finDimExp_zero]
  rfl

theorem exp_add_of_lie_eq_zero {D₁ D₂ : Derivation ℂ A A}
    (h₁ : D₁.IsLocallyFinite) (h₂ : D₂.IsLocallyFinite) (hcomm : ⁅D₁, D₂⁆ = 0) :
    (D₁ + D₂).exp (h₁.add_of_commute h₂ hcomm) = D₁.exp h₁ * D₂.exp h₂ := by
  ext a
  exact expFun_add_of_lie_eq_zero h₁ h₂ hcomm (h₁.add_of_commute h₂ hcomm) a

theorem exp_neg (D : Derivation ℂ A A) (hD : D.IsLocallyFinite)
    (hneg : (-D).IsLocallyFinite := hD.neg) :
    (-D).exp hneg = (D.exp hD)⁻¹ := by
  apply mul_right_cancel (b := D.exp hD)
  rw [inv_mul_cancel]
  have hcomm : ⁅-D, D⁆ = 0 := by ext x; simp
  have hadd := exp_add_of_lie_eq_zero hneg hD hcomm
  calc (-D).exp hneg * D.exp hD =
        (-D + D).exp (hneg.add_of_commute hD hcomm) := hadd.symm
    _ = (0 : Derivation ℂ A A).exp isLocallyFinite_zero :=
        exp_congr (hneg.add_of_commute hD hcomm) isLocallyFinite_zero (neg_add_cancel D)
    _ = 1 := exp_zero

theorem exp_nsmul (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) (n : ℕ) :
    ((n : ℂ) • D).exp (hD.smul (n : ℂ)) = (D.exp hD) ^ n := by
  induction n with
  | zero =>
    have hz : ((0 : ℕ) : ℂ) • D = 0 := by rw [Nat.cast_zero, zero_smul]
    calc (((0 : ℕ) : ℂ) • D).exp (hD.smul ((0 : ℕ) : ℂ)) =
          (0 : Derivation ℂ A A).exp isLocallyFinite_zero :=
            exp_congr (hD.smul ((0 : ℕ) : ℂ)) isLocallyFinite_zero hz
      _ = 1 := exp_zero
      _ = (D.exp hD) ^ 0 := (pow_zero _).symm
  | succ n ih =>
    have hcomm : ⁅(n : ℂ) • D, D⁆ = 0 := by
      ext x
      rw [commutator_apply, zero_apply, sub_eq_zero, smul_apply, smul_apply, D.map_smul]
    have hadd : (((n + 1 : ℕ) : ℂ) • D) = (n : ℂ) • D + D := by
      rw [Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hmul := exp_add_of_lie_eq_zero (hD.smul (n : ℂ)) hD hcomm
    calc (((n + 1 : ℕ) : ℂ) • D).exp (hD.smul ((n + 1 : ℕ) : ℂ)) =
          ((n : ℂ) • D + D).exp ((hD.smul (n : ℂ)).add_of_commute hD hcomm) :=
            exp_congr (hD.smul ((n + 1 : ℕ) : ℂ)) ((hD.smul (n : ℂ)).add_of_commute hD hcomm) hadd
      _ = ((n : ℂ) • D).exp (hD.smul (n : ℂ)) * D.exp hD := hmul
      _ = (D.exp hD) ^ n * D.exp hD := by rw [ih]
      _ = (D.exp hD) ^ (n + 1) := (pow_succ _ _).symm

theorem exp_zsmul (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) (z : ℤ) :
    ((z : ℂ) • D).exp (hD.smul (z : ℂ)) = (D.exp hD) ^ z := by
  rcases z with n | n
  · simp only [Int.ofNat_eq_natCast, Int.cast_natCast, zpow_natCast]
    exact exp_nsmul D hD n
  · rw [zpow_negSucc]
    have hpow := exp_nsmul D hD (n + 1)
    have heq : ((Int.negSucc n : ℤ) : ℂ) • D = -(((n + 1 : ℕ) : ℂ) • D) := by
      rw [← neg_smul]
      congr 1
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    have hneg_lf : (-(((n + 1 : ℕ) : ℂ) • D)).IsLocallyFinite :=
      heq ▸ hD.smul ((Int.negSucc n : ℤ) : ℂ)
    have hneg := exp_neg (((n + 1 : ℕ) : ℂ) • D) (hD.smul ((n + 1 : ℕ) : ℂ)) hneg_lf
    calc (((Int.negSucc n : ℤ) : ℂ) • D).exp (hD.smul ((Int.negSucc n : ℤ) : ℂ)) =
          (-(((n + 1 : ℕ) : ℂ) • D)).exp hneg_lf :=
            exp_congr (hD.smul ((Int.negSucc n : ℤ) : ℂ)) hneg_lf heq
      _ = ((((n + 1 : ℕ) : ℂ) • D).exp (hD.smul ((n + 1 : ℕ) : ℂ)))⁻¹ := hneg
      _ = ((D.exp hD) ^ (n + 1))⁻¹ := by rw [hpow]

/-- Conjugation equivariance of the complex derivation exponential:
`exp(φ D φ⁻¹) = φ * exp(D) * φ⁻¹`. -/
theorem exp_conjAlgEquiv (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) (σ : A ≃ₐ[ℂ] A) :
    (D.conjAlgEquiv σ).exp (hD.conjAlgEquiv σ) = σ * D.exp hD * σ⁻¹ := by
  ext a
  change expFun (D.conjAlgEquiv σ) (hD.conjAlgEquiv σ) a = σ (expFun D hD (σ.symm a))
  have : Module.Finite ℂ (D.orbitSubmodule (σ.symm a)) := hD (σ.symm a)
  have : Module.Finite ℂ ((D.conjAlgEquiv σ).orbitSubmodule a) := (hD.conjAlgEquiv σ) a
  have hV : ∀ x ∈ D.orbitSubmodule (σ.symm a), D x ∈ D.orbitSubmodule (σ.symm a) := fun _ hx ↦
    D.map_mem_orbitSubmodule hx
  have hW : ∀ x ∈ (D.conjAlgEquiv σ).orbitSubmodule a,
      (D.conjAlgEquiv σ) x ∈ (D.conjAlgEquiv σ).orbitSubmodule a := fun _ hx ↦
    (D.conjAlgEquiv σ).map_mem_orbitSubmodule hx
  let f : D.orbitSubmodule (σ.symm a) →ₗ[ℂ] (D.conjAlgEquiv σ).orbitSubmodule a :=
    LinearMap.codRestrict _
      (σ.toLinearEquiv.toLinearMap.comp (D.orbitSubmodule (σ.symm a)).subtype)
      fun x ↦ by
        have hx := (D.orbitSubmoduleAlgEquiv σ (σ.symm a) x).property
        change σ x.val ∈ (D.conjAlgEquiv σ).orbitSubmodule (σ (σ.symm a)) at hx
        rwa [σ.apply_symm_apply] at hx
  have hf : f ∘ₗ (D.toLinearMap.restrict hV) =
      ((D.conjAlgEquiv σ).toLinearMap.restrict hW) ∘ₗ f :=
    LinearMap.ext fun ⟨x, _⟩ ↦ Subtype.ext (by
      change σ (D x) = (D.conjAlgEquiv σ) (σ x)
      rw [conjAlgEquiv_apply, σ.symm_apply_apply])
  have hinter := congrArg Subtype.val (LinearMap.congr_fun (finDimExp_intertwine f hf)
    ⟨σ.symm a, D.self_mem_orbitSubmodule (σ.symm a)⟩)
  change σ (finDimExp (D.toLinearMap.restrict hV)
      ⟨σ.symm a, D.self_mem_orbitSubmodule (σ.symm a)⟩ : A) =
    (finDimExp ((D.conjAlgEquiv σ).toLinearMap.restrict hW)
      ⟨σ (σ.symm a), by
        rw [σ.apply_symm_apply]; exact (D.conjAlgEquiv σ).self_mem_orbitSubmodule a⟩ : A)
    at hinter
  have hpair : (⟨σ (σ.symm a), by
      rw [σ.apply_symm_apply]; exact (D.conjAlgEquiv σ).self_mem_orbitSubmodule a⟩ :
      (D.conjAlgEquiv σ).orbitSubmodule a) =
      ⟨a, (D.conjAlgEquiv σ).self_mem_orbitSubmodule a⟩ := Subtype.ext (σ.apply_symm_apply a)
  rw [hpair] at hinter
  rw [expFun_eq_restrict hD hV (D.self_mem_orbitSubmodule (σ.symm a)),
    expFun_eq_restrict (hD.conjAlgEquiv σ) hW ((D.conjAlgEquiv σ).self_mem_orbitSubmodule a)]
  exact hinter.symm

theorem isotropySubgroup_le_isotropySubgroup_exp (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) :
    D.isotropySubgroup ≤ (D.exp hD).isotropySubgroup := fun φ hφ ↦ by
  rw [Derivation.mem_isotropySubgroup_iff] at hφ
  rw [AlgEquiv.mem_isotropySubgroup_iff_conj]
  exact (exp_conjAlgEquiv D hD φ).symm.trans (exp_congr _ _ hφ)

/-- `D.exp hD` is a locally finite `ℂ`-algebra automorphism of `A`. -/
theorem isLocallyFinite_exp (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) :
    (D.exp hD).IsLocallyFinite := fun a ↦ by
  have : Module.Finite ℂ (D.orbitSubmodule a) := hD a
  have hV : ∀ x ∈ D.orbitSubmodule a, D.exp hD x ∈ D.orbitSubmodule a := fun x hx ↦ by
    change expFun D hD x ∈ D.orbitSubmodule a
    rw [expFun_eq_restrict hD (fun _ hy ↦ D.map_mem_orbitSubmodule hy) hx]
    exact Submodule.coe_mem _
  exact Module.End.finite_orbitSubmodule_of_mem_stable hV (D.self_mem_orbitSubmodule a)

/-- Action of `D.exp hD` on a `μ`-eigenvector of `D`. -/
theorem exp_apply_of_mem_eigenspace (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) {μ : ℂ}
    {v : A} (hv : v ∈ Module.End.eigenspace D.toLinearMap μ) :
    D.exp hD v = Complex.exp μ • v := by
  have hv_eq : D v = μ • v := Module.End.mem_eigenspace_iff.mp hv
  let V : Submodule ℂ A := ℂ ∙ v
  have hV : ∀ x ∈ V, D x ∈ V := fun x hx ↦ by
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    rw [D.map_smul, hv_eq, smul_comm]
    exact Submodule.smul_mem _ μ (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self v))
  change expFun D hD v = _
  rw [expFun_eq_restrict hD hV (Submodule.mem_span_singleton_self v)]
  have hv' : (D.toLinearMap.restrict hV) ⟨v, Submodule.mem_span_singleton_self v⟩ =
      μ • ⟨v, Submodule.mem_span_singleton_self v⟩ :=
    Subtype.ext hv_eq
  exact congrArg Subtype.val (finDimExp_apply_of_eigen hv')

private lemma restrict_pow_apply {D : Derivation ℂ A A} {V : Submodule ℂ A}
    (hV : ∀ x ∈ V, D x ∈ V) {a : A} (ha : a ∈ V) (m : ℕ) :
    (((D.toLinearMap.restrict hV) ^ m) ⟨a, ha⟩ : A) = (⇑D)^[m] a := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ']
    change D (((D.toLinearMap.restrict hV ^ m) ⟨a, ha⟩ : A)) = _
    rw [ih, Function.iterate_succ_apply']

/-- For a locally nilpotent `ℂ`-derivation `D`, `D.exp` agrees with the finite Taylor exponential
`D.taylorExpAlgEquiv`. -/
theorem exp_eq_taylorExpAlgEquiv [Algebra ℚ A] {D : Derivation ℂ A A} (hD : D.IsLocallyNilpotent) :
    D.exp hD.isLocallyFinite = D.taylorExpAlgEquiv hD := by
  ext a
  change expFun D hD.isLocallyFinite a = D.taylorExpAlgEquiv hD a
  let V := D.orbitSubmodule a
  have : Module.Finite ℂ V := hD.isLocallyFinite a
  have hV : ∀ x ∈ V, D x ∈ V := fun _ hx ↦ D.map_mem_orbitSubmodule hx
  have hnil : IsNilpotent (D.toLinearMap.restrict hV) :=
    Module.End.isNilpotent_restrict_of_forall_pow_eq_zero hV fun b ↦ by
      obtain ⟨n, hn⟩ := hD b; exact ⟨n, by rwa [_root_.pow_apply_eq_iterate]⟩
  obtain ⟨N, hN⟩ := hnil
  have hNa : (⇑D)^[N] a = 0 := by
    have h0 := congrArg Subtype.val (LinearMap.congr_fun hN ⟨a, D.self_mem_orbitSubmodule a⟩)
    rwa [restrict_pow_apply] at h0
  rw [expFun_eq_restrict hD.isLocallyFinite hV (D.self_mem_orbitSubmodule a),
    finDimExp_eq_sum_of_pow_eq_zero hN, D.taylorExpAlgEquiv_apply_eq_sum hD hNa]
  simp only [LinearMap.sum_apply, Submodule.coe_sum, LinearMap.smul_apply, Submodule.coe_smul]
  have hq : algebraMap ℚ A = (algebraMap ℂ A).comp (algebraMap ℚ ℂ) := Subsingleton.elim _ _
  have : IsScalarTower ℚ ℂ A := IsScalarTower.of_algebraMap_eq (DFunLike.congr_fun hq)
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [restrict_pow_apply, ← IsScalarTower.algebraMap_smul ℂ (i.factorial : ℚ)⁻¹]
  congr 1
  simp

/-- `exp(D_s)` is globally semisimple over `ℂ`. -/
theorem isSemisimple_exp_lfSemisimplePart (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) :
    ((D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1).IsSemisimple := by
  have hDs_ss : (D.lfSemisimplePart hD).IsSemisimple :=
    D.isSemisimple_lfSemisimplePart_of_isAlgClosed hD
  rw [AlgEquiv.isSemisimple_iff, eq_top_iff]
  intro a _
  have ha : a ∈ ⨆ μ : ℂ, Module.End.eigenspace (D.lfSemisimplePart hD).toLinearMap μ := by
    rw [(Derivation.isSemisimple_iff _).mp hDs_ss]; exact Submodule.mem_top
  refine Submodule.iSup_induction
    (p := fun μ : ℂ ↦ Module.End.eigenspace (D.lfSemisimplePart hD).toLinearMap μ)
    (motive := fun x ↦ x ∈ ⨆ ν : ℂ, Module.End.eigenspace
      ((D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1).toLinearMap ν)
    ha (fun μ v hv ↦ Submodule.mem_iSup_of_mem (Complex.exp μ) ?_) (Submodule.zero_mem _)
    (fun _ _ hu hw ↦ Submodule.add_mem _ hu hw)
  rw [Module.End.mem_eigenspace_iff]
  exact exp_apply_of_mem_eigenspace (D.lfSemisimplePart hD)
    (D.isLocallySemisimple_lfSemisimplePart hD).1 hv

/-- `exp(D_n)` is unipotent. -/
theorem isUnipotent_exp_lfNilpotentPart (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) :
    ((D.lfNilpotentPart hD).exp
      (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite).IsUnipotent := by
  let : Algebra ℚ A := RingHom.toAlgebra ((algebraMap ℂ A).comp (algebraMap ℚ ℂ))
  rw [exp_eq_taylorExpAlgEquiv (D.isLocallyNilpotent_lfNilpotentPart hD)]
  exact Derivation.isUnipotent_taylorExpAlgEquiv (D.isLocallyNilpotent_lfNilpotentPart hD)

/-- The canonical semisimple part of `exp(D)` equals `exp(D_s)`. -/
theorem lfSemisimplePart_exp (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) :
    (D.exp hD).lfSemisimplePart (D.isLocallyFinite_exp hD) =
      (D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1 := by
  have hmul :
      ((D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1) *
        ((D.lfNilpotentPart hD).exp (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite) =
        D.exp hD := by
    rw [← exp_add_of_lie_eq_zero _ _ (D.lie_lfSemisimplePart_lfNilpotentPart hD)]
    exact exp_congr _ _ (D.lfSemisimplePart_add_lfNilpotentPart hD)
  have hcomm_back : ⁅D.lfNilpotentPart hD, D.lfSemisimplePart hD⁆ = 0 := by
    rw [← neg_eq_zero, ← lie_skew, neg_neg]
    exact D.lie_lfSemisimplePart_lfNilpotentPart hD
  have hcomm : Commute
      ((D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1)
      ((D.lfNilpotentPart hD).exp (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite) := by
    rw [commute_iff_eq, ← exp_add_of_lie_eq_zero _ _ (D.lie_lfSemisimplePart_lfNilpotentPart hD),
      ← exp_add_of_lie_eq_zero _ _ hcomm_back]
    exact exp_congr _ _ (add_comm _ _)
  exact (AlgEquiv.eq_lfSemisimplePart_and_lfUnipotentPart_of_isSemisimple
    (D.isLocallyFinite_exp hD) hmul (isSemisimple_exp_lfSemisimplePart D hD)
    (isUnipotent_exp_lfNilpotentPart D hD) hcomm).1.symm

/-- The canonical unipotent part of `exp(D)` equals `exp(D_n)`. -/
theorem lfUnipotentPart_exp (D : Derivation ℂ A A) (hD : D.IsLocallyFinite) :
    (D.exp hD).lfUnipotentPart (D.isLocallyFinite_exp hD) =
      (D.lfNilpotentPart hD).exp (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite := by
  have hmul :
      ((D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1) *
        ((D.lfNilpotentPart hD).exp (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite) =
        D.exp hD := by
    rw [← exp_add_of_lie_eq_zero _ _ (D.lie_lfSemisimplePart_lfNilpotentPart hD)]
    exact exp_congr _ _ (D.lfSemisimplePart_add_lfNilpotentPart hD)
  have hcomm_back : ⁅D.lfNilpotentPart hD, D.lfSemisimplePart hD⁆ = 0 := by
    rw [← neg_eq_zero, ← lie_skew, neg_neg]
    exact D.lie_lfSemisimplePart_lfNilpotentPart hD
  have hcomm : Commute
      ((D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1)
      ((D.lfNilpotentPart hD).exp (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite) := by
    rw [commute_iff_eq, ← exp_add_of_lie_eq_zero _ _ (D.lie_lfSemisimplePart_lfNilpotentPart hD),
      ← exp_add_of_lie_eq_zero _ _ hcomm_back]
    exact exp_congr _ _ (add_comm _ _)
  exact (AlgEquiv.eq_lfSemisimplePart_and_lfUnipotentPart_of_isSemisimple
    (D.isLocallyFinite_exp hD) hmul (isSemisimple_exp_lfSemisimplePart D hD)
    (isUnipotent_exp_lfNilpotentPart D hD) hcomm).2.symm

end GlobalExp

/-! ### 3. Isotropy comparison theorems and kernel exponential subgroup -/

section IsotropyComparisons

variable {A : Type*} [CommRing A] [Algebra ℂ A]

private lemma polynomial_eq_zero_of_forall_nat_eval_eq_zero {P : Polynomial A}
    (hP : ∀ n : ℕ, P.eval (n : A) = 0) : P = 0 := by
  rcases subsingleton_or_nontrivial A with hsub | _
  · exact Subsingleton.elim P 0
  suffices h : ∀ N : ℕ, ∀ P : Polynomial A, P.natDegree < N →
      (∀ n : ℕ, P.eval (n : A) = 0) → P = 0 from
    h (P.natDegree + 1) P (Nat.lt_succ_self _) hP
  intro N
  induction N with
  | zero => intro P hdeg _; omega
  | succ N ih =>
    intro P hdeg hP_eval
    by_cases hP0 : P = 0
    · exact hP0
    · have hc0 : P.coeff 0 = 0 := by
        rw [Polynomial.coeff_zero_eq_eval_zero]; simpa using hP_eval 0
      let P₁ : Polynomial A :=
        ∑ i ∈ Finset.range N, Polynomial.C (P.coeff (i + 1)) * Polynomial.X ^ i
      have hP_eq : P = Polynomial.X * P₁ := by
        ext k
        cases k with
        | zero => simp [hc0]
        | succ k =>
          simp only [P₁, Polynomial.coeff_X_mul, Polynomial.finsetSum_coeff,
            Polynomial.coeff_C_mul_X_pow]
          simp_rw [eq_comm (a := k)]
          rw [Finset.sum_ite_eq']
          split_ifs with hk
          · rfl
          · rw [Finset.mem_range, not_lt] at hk
            exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      have hP₁_eval : ∀ m : ℕ, P₁.eval ((m + 1 : ℕ) : A) = 0 := fun m ↦ by
        have hm := hP_eval (m + 1)
        rw [hP_eq, Polynomial.eval_mul, Polynomial.eval_X] at hm
        have hunit : (algebraMap ℂ A ((m + 1 : ℕ) : ℂ)⁻¹ * ((m + 1 : ℕ) : A)) = 1 := by
          have hcast : ((m + 1 : ℕ) : A) = algebraMap ℂ A ((m + 1 : ℕ) : ℂ) := by simp
          rw [hcast, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)),
            map_one]
        calc P₁.eval ((m + 1 : ℕ) : A) = 1 * P₁.eval ((m + 1 : ℕ) : A) := (one_mul _).symm
          _ = (algebraMap ℂ A ((m + 1 : ℕ) : ℂ)⁻¹ * ((m + 1 : ℕ) : A)) *
                P₁.eval ((m + 1 : ℕ) : A) := by rw [hunit]
          _ = algebraMap ℂ A ((m + 1 : ℕ) : ℂ)⁻¹ *
                (((m + 1 : ℕ) : A) * P₁.eval ((m + 1 : ℕ) : A)) := mul_assoc _ _ _
          _ = 0 := by rw [hm, mul_zero]
      let P₂ : Polynomial A := P₁.comp (Polynomial.X + 1)
      have hP₂_deg : P₂.natDegree < N := by
        by_cases hP1_0 : P₁ = 0
        · simp only [P₂, hP1_0, Polynomial.zero_comp, Polynomial.natDegree_zero]
          exact Nat.pos_of_ne_zero (by
            intro hN0; subst hN0
            simp only [P₁, Finset.range_zero, Finset.sum_empty, mul_zero] at hP_eq
            exact hP0 hP_eq)
        · have h1 : P₁.natDegree < N := by
            by_cases hN0 : N = 0
            · subst hN0; simp only [P₁, Finset.range_zero, Finset.sum_empty] at hP1_0
              exact absurd trivial hP1_0
            · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
              rw [Finset.fold_max_lt]
              refine ⟨Nat.pos_of_ne_zero hN0, fun i hi ↦ ?_⟩
              exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le _ i)
                (Finset.mem_range.mp hi)
          have hdeg_add : (Polynomial.X + (1 : Polynomial A)).natDegree = 1 :=
            Polynomial.natDegree_X_add_C 1
          exact lt_of_le_of_lt (Polynomial.natDegree_comp_le) (by rw [hdeg_add, mul_one]; exact h1)
      have hP₂_eval : ∀ m : ℕ, P₂.eval (m : A) = 0 := fun m ↦ by
        simp only [P₂, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_one]
        simpa [Nat.cast_add, Nat.cast_one] using hP₁_eval m
      have hP₂_0 : P₂ = 0 := ih P₂ hP₂_deg hP₂_eval
      have hP₁_0 : P₁ = 0 := by
        have hc : P₂.comp (Polynomial.X - 1) = P₁ := by
          simp only [P₂, Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp,
            Polynomial.one_comp, sub_add_cancel, Polynomial.comp_X]
        rw [← hc, hP₂_0, Polynomial.zero_comp]
      rw [hP_eq, hP₁_0, mul_zero]

/-- If `D'` commutes with `D`, then `exp(D') ∈ Aut(A)_D`. -/
theorem mem_isotropySubgroup_exp_of_lie_eq_zero {D' D : Derivation ℂ A A}
    (hD' : D'.IsLocallyFinite) (hcomm : ⁅D', D⁆ = 0) :
    D'.exp hD' ∈ D.isotropySubgroup := by
  rw [Derivation.mem_isotropySubgroup_iff_commute]
  intro a
  have hD_comm : ∀ x : A, D (D' x) = D' (D x) := fun x ↦ by
    have h := congrFun (congrArg DFunLike.coe hcomm) x
    rw [commutator_apply, zero_apply, sub_eq_zero] at h
    exact h.symm
  have : Module.Finite ℂ (D'.orbitSubmodule a) := hD' a
  have : Module.Finite ℂ (D'.orbitSubmodule (D a)) := hD' (D a)
  have hV : ∀ x ∈ D'.orbitSubmodule a, D' x ∈ D'.orbitSubmodule a := fun _ hx ↦
    D'.map_mem_orbitSubmodule hx
  have hW : ∀ x ∈ D'.orbitSubmodule (D a), D' x ∈ D'.orbitSubmodule (D a) := fun _ hx ↦
    D'.map_mem_orbitSubmodule hx
  have hD_mem : ∀ x ∈ D'.orbitSubmodule a, D x ∈ D'.orbitSubmodule (D a) := fun x hx ↦ by
    rw [Derivation.orbitSubmodule_def] at hx
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ hu hv ↦ by
      rw [map_add]; exact Submodule.add_mem _ hu hv) (fun r _ _ hu ↦ by
      rw [D.map_smul]; exact Submodule.smul_mem _ r hu) hx
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [Function.Semiconj.iterate_right hD_comm n a]
    exact D'.iterate_mem_orbitSubmodule (D a) n
  let f : D'.orbitSubmodule a →ₗ[ℂ] D'.orbitSubmodule (D a) :=
    LinearMap.codRestrict _ (D.toLinearMap.comp (D'.orbitSubmodule a).subtype)
      (fun c ↦ hD_mem c.val c.property)
  have hf : f ∘ₗ (D'.toLinearMap.restrict hV) = (D'.toLinearMap.restrict hW) ∘ₗ f := by
    apply LinearMap.ext; rintro ⟨x, _⟩; apply Subtype.ext; exact hD_comm x
  have hinter := congrArg Subtype.val (LinearMap.congr_fun (finDimExp_intertwine f hf)
    ⟨a, D'.self_mem_orbitSubmodule a⟩)
  change (f (finDimExp (D'.toLinearMap.restrict hV) ⟨a, D'.self_mem_orbitSubmodule a⟩) : A) =
    (finDimExp (D'.toLinearMap.restrict hW) (f ⟨a, D'.self_mem_orbitSubmodule a⟩) : A) at hinter
  have h1 : D (expFun D' hD' a) =
      (f (finDimExp (D'.toLinearMap.restrict hV) ⟨a, D'.self_mem_orbitSubmodule a⟩) : A) := by
    rw [expFun_eq_restrict hD' hV (D'.self_mem_orbitSubmodule a)]
    rfl
  have h2 : expFun D' hD' (D a) =
      (finDimExp (D'.toLinearMap.restrict hW) (f ⟨a, D'.self_mem_orbitSubmodule a⟩) : A) :=
    expFun_eq_restrict hD' hW (D'.self_mem_orbitSubmodule (D a))
  change D'.exp hD' (D a) = D (D'.exp hD' a)
  change expFun D' hD' (D a) = D (expFun D' hD' a)
  rw [h1, h2]
  exact hinter.symm

private lemma iterate_nat_smul_derivation (D : Derivation ℂ A A) (n m : ℕ) (x : A) :
    (⇑((n : ℂ) • D))^[m] x = (n : ℂ) ^ m • (⇑D)^[m] x := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      smul_apply, D.map_smul, smul_smul, pow_succ']

private lemma isLocallyNilpotent_nat_smul {D : Derivation ℂ A A} (hD : D.IsLocallyNilpotent)
    (n : ℕ) : ((n : ℂ) • D).IsLocallyNilpotent := fun b ↦ by
  obtain ⟨k, hk⟩ := hD b
  exact ⟨k, by rw [iterate_nat_smul_derivation, hk, smul_zero]⟩

private lemma rat_inv_factorial_smul_eq [Algebra ℚ A] [IsScalarTower ℚ ℂ A] (i : ℕ) (x : A) :
    (i.factorial : ℚ)⁻¹ • x = (i.factorial : ℂ)⁻¹ • x := by
  rw [← IsScalarTower.algebraMap_smul ℂ (i.factorial : ℚ)⁻¹ x]
  congr 1
  simp

private lemma exp_nat_smul_eq_complex_sum {D : Derivation ℂ A A} (hD : D.IsLocallyNilpotent)
    (n N : ℕ) {a : A} (hNa : (⇑D)^[N] a = 0) :
    ((n : ℂ) • D).exp (hD.isLocallyFinite.smul (n : ℂ)) a =
      ∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • (⇑D)^[i] a) := by
  let : Algebra ℚ A := RingHom.toAlgebra ((algebraMap ℂ A).comp (algebraMap ℚ ℂ))
  have : IsScalarTower ℚ ℂ A := IsScalarTower.of_algebraMap_eq fun q ↦ rfl
  have hn_nil := isLocallyNilpotent_nat_smul hD n
  rw [exp_eq_taylorExpAlgEquiv hn_nil,
    taylorExpAlgEquiv_apply_eq_sum hn_nil
      (by rw [iterate_nat_smul_derivation, hNa, smul_zero])]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iterate_nat_smul_derivation, rat_inv_factorial_smul_eq]

/-- Converse of `mem_isotropySubgroup_exp_of_lie_eq_zero` when `D'` is locally nilpotent:
if `exp(D') ∈ Aut(A)_D`, then `[D', D] = 0`. -/
theorem lie_eq_zero_of_isLocallyNilpotent_of_mem_isotropySubgroup_exp {D' D : Derivation ℂ A A}
    (hD' : D'.IsLocallyNilpotent)
    (hmem : D'.exp hD'.isLocallyFinite ∈ D.isotropySubgroup) :
    ⁅D', D⁆ = 0 := by
  ext a
  rw [commutator_apply, zero_apply, sub_eq_zero]
  have hpow : ∀ n : ℕ, ((n : ℂ) • D').exp (hD'.isLocallyFinite.smul (n : ℂ)) ∈
      D.isotropySubgroup := fun n ↦ by
    rw [exp_nsmul]; exact Subgroup.pow_mem _ hmem n
  obtain ⟨N₀, hN₀⟩ := hD' a
  obtain ⟨N₁, hN₁⟩ := hD' (D a)
  let N := max N₀ N₁ + 2
  have hNa : (⇑D')^[N] a = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N₀ ≤ N by omega)
    rw [hk, Nat.add_comm N₀, Function.iterate_add_apply, hN₀, iterate_map_zero]
  have hNDa : (⇑D')^[N] (D a) = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N₁ ≤ N by omega)
    rw [hk, Nat.add_comm N₁, Function.iterate_add_apply, hN₁, iterate_map_zero]
  let P : Polynomial A :=
    ∑ i ∈ Finset.range N,
      Polynomial.C ((i.factorial : ℂ)⁻¹ • (D ((⇑D')^[i] a) - (⇑D')^[i] (D a))) * Polynomial.X ^ i
  have hP_eval : ∀ n : ℕ, P.eval (n : A) = 0 := fun n ↦ by
    have hcomm_n := (Derivation.mem_isotropySubgroup_iff_commute D _).mp (hpow n) a
    have h1 : ((n : ℂ) • D').exp (hD'.isLocallyFinite.smul (n : ℂ)) (D a) =
        ∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • (⇑D')^[i] (D a)) :=
      exp_nat_smul_eq_complex_sum hD' n N hNDa
    have h2 : D (((n : ℂ) • D').exp (hD'.isLocallyFinite.smul (n : ℂ)) a) =
        ∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • D ((⇑D')^[i] a)) := by
      rw [exp_nat_smul_eq_complex_sum hD' n N hNa, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [D.map_smul, D.map_smul]
    rw [h1, h2] at hcomm_n
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    calc ∑ i ∈ Finset.range N,
          ((i.factorial : ℂ)⁻¹ • (D ((⇑D')^[i] a) - (⇑D')^[i] (D a))) * (n : A) ^ i
        = ∑ i ∈ Finset.range N,
            ((i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • D ((⇑D')^[i] a)) -
              (i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • (⇑D')^[i] (D a))) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Algebra.smul_def, mul_sub]
          have hpow_cast : (n : A) ^ i = algebraMap ℂ A ((n : ℂ) ^ i) := by simp
          rw [hpow_cast]
          ring
      _ = (∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • D ((⇑D')^[i] a))) -
            (∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • (⇑D')^[i] (D a))) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := by rw [← hcomm_n, sub_self]
  have hP0 := polynomial_eq_zero_of_forall_nat_eval_eq_zero hP_eval
  have hc1 := congrArg (fun q : Polynomial A ↦ q.coeff 1) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc1
  simp_rw [eq_comm (a := (1 : ℕ))] at hc1
  rw [Finset.sum_ite_eq'] at hc1
  simp only [Finset.mem_range, show 1 < N by omega, ↓reduceIte, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul] at hc1
  exact (sub_eq_zero.mp hc1).symm

/-- For any locally nilpotent derivation `D` on a `ℂ`-algebra `A`, the isotropy subgroup of `D`
coincides with the isotropy subgroup of `exp(D)`. -/
theorem isotropySubgroup_exp_eq_of_isLocallyNilpotent {D : Derivation ℂ A A}
    (hD : D.IsLocallyNilpotent) :
    D.isotropySubgroup = (D.exp hD.isLocallyFinite).isotropySubgroup := by
  refine le_antisymm (isotropySubgroup_le_isotropySubgroup_exp D hD.isLocallyFinite) ?_
  intro φ hφ
  let E := D.conjAlgEquiv φ
  have hE : E.IsLocallyNilpotent := (D.isLocallyNilpotent_conjAlgEquiv_iff φ).mpr hD
  have hexp_eq : E.exp hE.isLocallyFinite = D.exp hD.isLocallyFinite := by
    rw [exp_conjAlgEquiv D hD.isLocallyFinite φ]
    exact (AlgEquiv.mem_isotropySubgroup_iff_conj _ _).mp hφ
  have hpow : ∀ n : ℕ, ((n : ℂ) • E).exp (hE.isLocallyFinite.smul (n : ℂ)) =
      ((n : ℂ) • D).exp (hD.isLocallyFinite.smul (n : ℂ)) := fun n ↦ by
    rw [exp_nsmul E hE.isLocallyFinite n, exp_nsmul D hD.isLocallyFinite n, hexp_eq]
  rw [Derivation.mem_isotropySubgroup_iff]
  change E = D
  ext a
  obtain ⟨N₀, hN₀⟩ := hD a
  obtain ⟨N₁, hN₁⟩ := hE a
  let N := max N₀ N₁ + 2
  have hNa : (⇑D)^[N] a = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N₀ ≤ N by omega)
    rw [hk, Nat.add_comm N₀, Function.iterate_add_apply, hN₀, iterate_map_zero]
  have hNEa : (⇑E)^[N] a = 0 := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (show N₁ ≤ N by omega)
    rw [hk, Nat.add_comm N₁, Function.iterate_add_apply, hN₁, iterate_map_zero]
  let P : Polynomial A :=
    ∑ i ∈ Finset.range N,
      Polynomial.C ((i.factorial : ℂ)⁻¹ • ((⇑E)^[i] a - (⇑D)^[i] a)) * Polynomial.X ^ i
  have hP_eval : ∀ n : ℕ, P.eval (n : A) = 0 := fun n ↦ by
    have hcomm := congrArg (fun f : A ≃ₐ[ℂ] A ↦ f a) (hpow n)
    change ((n : ℂ) • E).exp (hE.isLocallyFinite.smul (n : ℂ)) a =
      ((n : ℂ) • D).exp (hD.isLocallyFinite.smul (n : ℂ)) a at hcomm
    rw [exp_nat_smul_eq_complex_sum hE n N hNEa,
      exp_nat_smul_eq_complex_sum hD n N hNa] at hcomm
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X]
    calc ∑ i ∈ Finset.range N,
          ((i.factorial : ℂ)⁻¹ • ((⇑E)^[i] a - (⇑D)^[i] a)) * (n : A) ^ i
        = ∑ i ∈ Finset.range N,
            ((i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • (⇑E)^[i] a) -
              (i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • (⇑D)^[i] a)) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Algebra.smul_def, mul_sub]
          have hpow_cast : (n : A) ^ i = algebraMap ℂ A ((n : ℂ) ^ i) := by simp
          rw [hpow_cast]
          ring
      _ = (∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • (⇑E)^[i] a)) -
            (∑ i ∈ Finset.range N, (i.factorial : ℂ)⁻¹ • ((n : ℂ) ^ i • (⇑D)^[i] a)) :=
          Finset.sum_sub_distrib _ _
      _ = 0 := by rw [← hcomm, sub_self]
  have hP0 := polynomial_eq_zero_of_forall_nat_eval_eq_zero hP_eval
  have hc1 := congrArg (fun q : Polynomial A ↦ q.coeff 1) hP0
  simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow,
    Polynomial.coeff_zero] at hc1
  simp_rw [eq_comm (a := (1 : ℕ))] at hc1
  rw [Finset.sum_ite_eq'] at hc1
  simp only [Finset.mem_range, show 1 < N by omega, ↓reduceIte, Nat.factorial_one,
    Nat.cast_one, inv_one, one_smul] at hc1
  exact sub_eq_zero.mp hc1

/-- For any `b ∈ A`, the `D`-orbit submodule `D.orbitSubmodule b` is stable under
`D.lfSemisimplePart`. -/
theorem mem_orbitSubmodule_lfSemisimplePart {D : Derivation ℂ A A} (hD : D.IsLocallyFinite)
    {b x : A} (hx : x ∈ D.orbitSubmodule b) :
    D.lfSemisimplePart hD x ∈ D.orbitSubmodule b := by
  have : Module.Finite ℂ (D.orbitSubmodule b) := hD b
  rw [lfSemisimplePart_apply_eq_restrict hD (fun _ hy ↦ D.map_mem_orbitSubmodule hy) hx]
  exact Submodule.coe_mem _

/-- **Spectral injectivity criterion for isotropy equality**: if all eigenvalues of `D_s` lie in a
subset `Ω ⊆ ℂ` on which `Complex.exp` is injective, then `Aut(A)_D = Aut(A)_{exp(D)}`. -/
theorem isotropySubgroup_exp_eq_of_hasEigenvalue_mem {D : Derivation ℂ A A}
    (hD : D.IsLocallyFinite) {Ω : Set ℂ}
    (hΩ : ∀ μ : ℂ, Module.End.HasEigenvalue (D.lfSemisimplePart hD).toLinearMap μ → μ ∈ Ω)
    (hinj : Set.InjOn Complex.exp Ω) :
    D.isotropySubgroup = (D.exp hD).isotropySubgroup := by
  refine le_antisymm (isotropySubgroup_le_isotropySubgroup_exp D hD) ?_
  intro φ hφ
  let E := D.conjAlgEquiv φ
  have hE : E.IsLocallyFinite := hD.conjAlgEquiv φ
  have hexp_eq : E.exp hE = D.exp hD := by
    rw [exp_conjAlgEquiv D hD φ]
    exact (AlgEquiv.mem_isotropySubgroup_iff_conj _ _).mp hφ
  have hEs_exp : (E.lfSemisimplePart hE).exp (E.isLocallySemisimple_lfSemisimplePart hE).1 =
      (D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1 := by
    rw [← lfSemisimplePart_exp E hE, ← lfSemisimplePart_exp D hD]
    congr 1
  have hEn_exp :
      (E.lfNilpotentPart hE).exp (E.isLocallyNilpotent_lfNilpotentPart hE).isLocallyFinite =
        (D.lfNilpotentPart hD).exp (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite := by
    rw [← lfUnipotentPart_exp E hE, ← lfUnipotentPart_exp D hD]
    congr 1
  have hEn_eq : E.lfNilpotentPart hE = D.lfNilpotentPart hD := by
    have hconj := D.lfNilpotentPart_conjAlgEquiv hD φ
    have hphi : φ ∈ ((D.lfNilpotentPart hD).exp
        (D.isLocallyNilpotent_lfNilpotentPart hD).isLocallyFinite).isotropySubgroup := by
      rw [AlgEquiv.mem_isotropySubgroup_iff_conj, ← exp_conjAlgEquiv _ _ φ]
      exact (exp_congr _ _ hconj.symm).trans hEn_exp
    rw [← isotropySubgroup_exp_eq_of_isLocallyNilpotent
      (D.isLocallyNilpotent_lfNilpotentPart hD)] at hphi
    rw [hconj]
    exact (Derivation.mem_isotropySubgroup_iff _ _).mp hphi
  have hEs_conj : E.lfSemisimplePart hE = (D.lfSemisimplePart hD).conjAlgEquiv φ :=
    D.lfSemisimplePart_conjAlgEquiv hD φ
  have hEs_ss : (E.lfSemisimplePart hE).IsSemisimple :=
    E.isSemisimple_lfSemisimplePart_of_isAlgClosed hE
  have hEs_eq : E.lfSemisimplePart hE = D.lfSemisimplePart hD := by
    ext a
    have hDs_ss : (D.lfSemisimplePart hD).IsSemisimple :=
      D.isSemisimple_lfSemisimplePart_of_isAlgClosed hD
    have ha : a ∈ ⨆ lam : ℂ, Module.End.eigenspace (D.lfSemisimplePart hD).toLinearMap lam := by
      rw [(Derivation.isSemisimple_iff _).mp hDs_ss]; exact Submodule.mem_top
    refine Submodule.iSup_induction
      (p := fun lam : ℂ ↦ Module.End.eigenspace (D.lfSemisimplePart hD).toLinearMap lam)
      (motive := fun x ↦ E.lfSemisimplePart hE x = D.lfSemisimplePart hD x)
      ha (fun lam v hv ↦ ?_) (by simp) (fun _ _ h1 h2 ↦ by
        rw [map_add, map_add, h1, h2])
    by_cases hv0 : v = 0
    · subst hv0; simp
    have hlam_eig : Module.End.HasEigenvalue (D.lfSemisimplePart hD).toLinearMap lam := by
      rw [Module.End.hasEigenvalue_iff]
      intro hbot
      have : v ∈ (⊥ : Submodule ℂ A) := hbot ▸ hv
      exact hv0 this
    have hlam_mem : lam ∈ Ω := hΩ lam hlam_eig
    classical
    let Es_eig := fun μ : ℂ ↦ Module.End.eigenspace (E.lfSemisimplePart hE).toLinearMap μ
    have hind : iSupIndep Es_eig := Module.End.eigenspaces_iSupIndep _
    have hInt : DirectSum.IsInternal Es_eig :=
      DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hind
        ((Derivation.isSemisimple_iff _).mp hEs_ss)
    let e : (⨁ μ : ℂ, Es_eig μ) ≃ₗ[ℂ] A :=
      LinearEquiv.ofBijective (DirectSum.coeLinearMap Es_eig) hInt
    let d := e.symm v
    have hd_sum : ∑ μ ∈ d.support, (d μ : A) = v := by
      have h1 : e d = v := e.apply_symm_apply v
      change DirectSum.coeLinearMap Es_eig d = v at h1
      rw [DirectSum.coeLinearMap_eq_dfinsuppSum, DFinsupp.sum] at h1
      exact h1
    have hterm : ∀ μ ∈ d.support, Complex.exp μ = Complex.exp lam := fun μ hμ ↦ by
      have hd_ne : (d μ : A) ≠ 0 := fun h0 ↦
        DFinsupp.mem_support_iff.mp hμ (Subtype.ext h0)
      have hexp_eq_v := congrArg (fun f : A ≃ₐ[ℂ] A ↦ f v) hEs_exp
      have hLHS : ((E.lfSemisimplePart hE).exp (E.isLocallySemisimple_lfSemisimplePart hE).1) v =
          ∑ ν ∈ d.support, Complex.exp ν • (d ν : A) := by
        conv_lhs => rw [← hd_sum]
        rw [map_sum]
        refine Finset.sum_congr rfl fun ν _ ↦ ?_
        exact exp_apply_of_mem_eigenspace _ _ (d ν).property
      have hRHS : ((D.lfSemisimplePart hD).exp (D.isLocallySemisimple_lfSemisimplePart hD).1) v =
          ∑ ν ∈ d.support, Complex.exp lam • (d ν : A) := by
        rw [exp_apply_of_mem_eigenspace _ _ hv, ← hd_sum, Finset.smul_sum]
      rw [hLHS, hRHS] at hexp_eq_v
      have hcoe_lof : ∀ (ν : ℂ) (x : Es_eig ν),
          e (DirectSum.lof ℂ ℂ (fun κ ↦ Es_eig κ) ν x) = (x : A) := fun ν x ↦ by
        change DirectSum.coeLinearMap Es_eig (DirectSum.lof ℂ ℂ (fun κ ↦ Es_eig κ) ν x) = _
        simp
      have hcomp_eq : e (∑ ν ∈ d.support, DirectSum.lof ℂ ℂ (fun κ ↦ Es_eig κ) ν
          ⟨Complex.exp ν • (d ν : A), Submodule.smul_mem _ _ (d ν).property⟩) =
          e (∑ ν ∈ d.support, DirectSum.lof ℂ ℂ (fun κ ↦ Es_eig κ) ν
          ⟨Complex.exp lam • (d ν : A), Submodule.smul_mem _ _ (d ν).property⟩) := by
        rw [map_sum, map_sum]
        simp only [hcoe_lof]
        exact hexp_eq_v
      have hsum_inj := e.injective hcomp_eq
      have hcoeff := congrArg (fun z : ⨁ κ : ℂ, Es_eig κ ↦ (z μ : A)) hsum_inj
      simp only [DirectSum.sum_apply, DirectSum.lof_eq_of, Submodule.coe_sum] at hcoeff
      have hfin : ∀ g : ℂ → ℂ,
          (∑ x ∈ d.support, ((DirectSum.of (fun κ ↦ ↥(Es_eig κ)) x)
            ⟨g x • (d x : A), Submodule.smul_mem _ _ (d x).property⟩ μ : A)) =
          g μ • (d μ : A) := fun g ↦ by
        rw [Finset.sum_eq_single μ]
        · simp
        · intro ν _ hν; simp [DirectSum.of_apply, hν]
        · intro hnot; exact absurd hμ hnot
      have hsmul : Complex.exp μ • (d μ : A) = Complex.exp lam • (d μ : A) := by
        rw [← hfin Complex.exp, ← hfin (fun _ ↦ Complex.exp lam)]
        exact hcoeff
      have hdiff0 : (Complex.exp μ - Complex.exp lam) • (d μ : A) = 0 := by
        rw [sub_smul, hsmul, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hdiff0).resolve_right hd_ne)
    have hμ_eq : ∀ μ ∈ d.support, μ = lam := fun μ hμ ↦ by
      have hμ_eig : Module.End.HasEigenvalue (D.lfSemisimplePart hD).toLinearMap μ := by
        rw [Module.End.hasEigenvalue_iff]
        intro hbot
        apply fun h0 ↦ DFinsupp.mem_support_iff.mp hμ (Subtype.ext h0)
        have hmem_Es : (d μ : A) ∈ Module.End.eigenspace (E.lfSemisimplePart hE).toLinearMap μ :=
          (d μ).property
        rw [hEs_conj, Module.End.mem_eigenspace_iff] at hmem_Es
        change ((D.lfSemisimplePart hD).conjAlgEquiv φ) (d μ : A) = μ • (d μ : A) at hmem_Es
        rw [conjAlgEquiv_apply] at hmem_Es
        have hpre : D.lfSemisimplePart hD (φ.symm (d μ : A)) = μ • φ.symm (d μ : A) := by
          apply φ.injective
          rw [hmem_Es, _root_.map_smul, φ.apply_symm_apply]
        have hmem_bot : φ.symm (d μ : A) ∈ (⊥ : Submodule ℂ A) :=
          hbot ▸ (Module.End.mem_eigenspace_iff.mpr hpre)
        rw [Submodule.mem_bot] at hmem_bot
        have h0' := congrArg φ hmem_bot
        rwa [φ.apply_symm_apply, map_zero] at h0'
      exact hinj (hΩ μ hμ_eig) hlam_mem (hterm μ hμ)
    have hv_eig : v ∈ Module.End.eigenspace (E.lfSemisimplePart hE).toLinearMap lam := by
      rw [← hd_sum]
      refine Submodule.sum_mem _ fun μ hμ ↦ ?_
      exact hμ_eq μ hμ ▸ (d μ).property
    have h1 := Module.End.mem_eigenspace_iff.mp hv_eig
    have h2 := Module.End.mem_eigenspace_iff.mp hv
    exact h1.trans h2.symm
  rw [Derivation.mem_isotropySubgroup_iff]
  change E = D
  rw [← E.lfSemisimplePart_add_lfNilpotentPart hE, ← D.lfSemisimplePart_add_lfNilpotentPart hD,
    hEs_eq, hEn_eq]

/-- **Spectral injectivity criterion (orbit-subspace form)**: if for every `b ∈ A` all eigenvalues
of `D_s|_{D.orbitSubmodule b}` belong to `Ω ⊆ ℂ` and `Complex.exp` is injective on `Ω`, then
`Aut(A)_D = Aut(A)_{exp(D)}`. -/
theorem isotropySubgroup_exp_eq_of_injOn {D : Derivation ℂ A A} (hD : D.IsLocallyFinite)
    {Ω : Set ℂ}
    (hΩ : ∀ b : A, ∀ μ : ℂ, Module.End.HasEigenvalue
      ((D.lfSemisimplePart hD).toLinearMap.restrict
        (fun (_ : A) (hx : _ ∈ D.orbitSubmodule b) ↦
          mem_orbitSubmodule_lfSemisimplePart hD hx)) μ → μ ∈ Ω)
    (hinj : Set.InjOn Complex.exp Ω) :
    D.isotropySubgroup = (D.exp hD).isotropySubgroup := by
  refine isotropySubgroup_exp_eq_of_hasEigenvalue_mem hD (fun μ hμ ↦ ?_) hinj
  rw [Module.End.hasEigenvalue_iff] at hμ
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hμ
  refine hΩ v μ ?_
  rw [Module.End.hasEigenvalue_iff]
  refine (Submodule.ne_bot_iff _).mpr ⟨⟨v, D.self_mem_orbitSubmodule v⟩, ?_,
    fun h ↦ hv0 (congrArg Subtype.val h)⟩
  rw [Module.End.mem_eigenspace_iff]
  exact Subtype.ext (Module.End.mem_eigenspace_iff.mp hv)

/-- For a locally nilpotent derivation `D` and `a ∈ D.kerSubalgebra`, `a • D` is locally
nilpotent and `[a • D, D] = 0`, so `{exp(a • D) | a ∈ D.kerSubalgebra}` forms a subgroup of
`D.isotropySubgroup`. -/
noncomputable def kerExpSubgroup {D : Derivation ℂ A A} (hD : D.IsLocallyNilpotent) :
    Subgroup (A ≃ₐ[ℂ] A) where
  carrier := {φ : A ≃ₐ[ℂ] A | ∃ a ∈ D.kerSubalgebra, ∃ ha : (a • D).IsLocallyNilpotent,
    φ = (a • D).exp ha.isLocallyFinite}
  mul_mem' := by
    rintro _ _ ⟨a, ha, ha_nil, rfl⟩ ⟨b, hb, hb_nil, rfl⟩
    have hab : a + b ∈ D.kerSubalgebra := Subalgebra.add_mem _ ha hb
    have hcomm : ⁅a • D, b • D⁆ = 0 := by
      ext x
      rw [commutator_apply, zero_apply, sub_eq_zero]
      change a * D (b * D x) = b * D (a * D x)
      rw [D.map_mul_of_mem_kerSubalgebra_left hb, D.map_mul_of_mem_kerSubalgebra_left ha]
      ring
    have hab_nil : ((a + b) • D).IsLocallyNilpotent := fun c ↦ by
      obtain ⟨n, hn⟩ := hD c
      refine ⟨n, ?_⟩
      have hiter : ∀ m y, (⇑((a + b) • D))^[m] y = (a + b) ^ m * (⇑D)^[m] y := fun m y ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, smul_apply,
            smul_eq_mul, D.map_mul_of_mem_kerSubalgebra_left (Subalgebra.pow_mem _ hab m),
            ← mul_assoc, ← pow_succ']
      rw [hiter, hn, mul_zero]
    refine ⟨a + b, hab, hab_nil, ?_⟩
    rw [← exp_add_of_lie_eq_zero ha_nil.isLocallyFinite hb_nil.isLocallyFinite hcomm]
    exact exp_congr _ _ (add_smul a b D).symm
  one_mem' := by
    have h0_nil : ((0 : A) • D).IsLocallyNilpotent := fun c ↦
      ⟨1, by rw [Function.iterate_one, zero_smul, zero_apply]⟩
    refine ⟨0, Subalgebra.zero_mem _, h0_nil, ?_⟩
    calc (1 : A ≃ₐ[ℂ] A) = (0 : Derivation ℂ A A).exp isLocallyFinite_zero := exp_zero.symm
      _ = ((0 : A) • D).exp h0_nil.isLocallyFinite := exp_congr _ _ (zero_smul A D).symm
  inv_mem' := by
    rintro _ ⟨a, ha, ha_nil, rfl⟩
    have hna : -a ∈ D.kerSubalgebra := Subalgebra.neg_mem _ ha
    have hna_nil : ((-a) • D).IsLocallyNilpotent := fun c ↦ by
      obtain ⟨n, hn⟩ := hD c
      refine ⟨n, ?_⟩
      have hiter : ∀ m y, (⇑((-a) • D))^[m] y = (-a) ^ m * (⇑D)^[m] y := fun m y ↦ by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, smul_apply,
            smul_eq_mul, D.map_mul_of_mem_kerSubalgebra_left (Subalgebra.pow_mem _ hna m),
            ← mul_assoc, ← pow_succ']
      rw [hiter, hn, mul_zero]
    refine ⟨-a, hna, hna_nil, ?_⟩
    have hneg_eq : (-a) • D = -(a • D) := neg_smul a D
    have hneg_lf : (-(a • D)).IsLocallyFinite := hneg_eq ▸ hna_nil.isLocallyFinite
    rw [← exp_neg (a • D) ha_nil.isLocallyFinite hneg_lf]
    exact (exp_congr hna_nil.isLocallyFinite hneg_lf hneg_eq).symm

theorem kerExpSubgroup_le_isotropySubgroup {D : Derivation ℂ A A} (hD : D.IsLocallyNilpotent) :
    kerExpSubgroup hD ≤ D.isotropySubgroup := by
  rintro _ ⟨a, ha, ha_nil, rfl⟩
  refine mem_isotropySubgroup_exp_of_lie_eq_zero ha_nil.isLocallyFinite ?_
  ext x
  rw [commutator_apply, zero_apply, sub_eq_zero]
  change a * D (D x) = D (a * D x)
  rw [D.map_mul_of_mem_kerSubalgebra_left ha]

end IsotropyComparisons

end Derivation

/-! ### 4. Semisimple obstruction witness on `ℂ[X_0, X_1]` -/

namespace MvPolynomial

/-- Counterexample to `Aut(B)_D = Aut(B)_{exp(D)}` in the semisimple case: for
`D = 2πi * X_0 ∂_0` on `ℂ[X_0, X_1]`, `exp(D) = 1`, so
`D.isotropySubgroup < (D.exp hD).isotropySubgroup`. -/
theorem isotropySubgroup_lt_isotropySubgroup_exp_witness :
    let D : Derivation ℂ (MvPolynomial (Fin 2) ℂ) (MvPolynomial (Fin 2) ℂ) :=
      ((2 * Real.pi * Complex.I : ℂ) • (X 0 : MvPolynomial (Fin 2) ℂ)) • pderiv 0
    ∃ hD : D.IsLocallyFinite,
      D.exp hD = 1 ∧ D.isotropySubgroup < (D.exp hD).isotropySubgroup := by
  intro D
  have hD_ss : D.IsSemisimple := by
    refine Derivation.isSemisimple_of_adjoin_eq_top
      (s := Set.range (X : Fin 2 → MvPolynomial (Fin 2) ℂ))
      (MvPolynomial.adjoin_range_X (R := ℂ) (σ := Fin 2)) ?_
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · refine Submodule.mem_iSup_of_mem (2 * Real.pi * Complex.I : ℂ) ?_
      rw [Module.End.mem_eigenspace_iff]
      change D (X 0) = (2 * Real.pi * Complex.I : ℂ) • X 0
      simp [D, Algebra.smul_def]
    · refine Submodule.mem_iSup_of_mem (0 : ℂ) ?_
      rw [Module.End.mem_eigenspace_iff]
      simp [D]
  have hD : D.IsLocallyFinite := hD_ss.isLocallyFinite
  have hexp1 : D.exp hD = 1 := by
    apply AlgEquiv.ext
    intro p
    change (D.exp hD).toAlgHom p =
      (1 : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ).toAlgHom p
    refine AlgHom.congr_fun (MvPolynomial.algHom_ext fun i ↦ ?_) p
    fin_cases i
    · have hv : X (0 : Fin 2) ∈
          Module.End.eigenspace D.toLinearMap (2 * Real.pi * Complex.I : ℂ) := by
        rw [Module.End.mem_eigenspace_iff]
        change D (X 0) = (2 * Real.pi * Complex.I : ℂ) • X 0
        simp [D, Algebra.smul_def]
      change D.exp hD (X 0) = X 0
      rw [Derivation.exp_apply_of_mem_eigenspace D hD hv, Complex.exp_two_pi_mul_I, one_smul]
    · have hv : X (1 : Fin 2) ∈ Module.End.eigenspace D.toLinearMap (0 : ℂ) := by
        rw [Module.End.mem_eigenspace_iff]
        simp [D]
      change D.exp hD (X 1) = X 1
      rw [Derivation.exp_apply_of_mem_eigenspace D hD hv, Complex.exp_zero, one_smul]
  refine ⟨hD, hexp1, lt_of_le_of_ne (Derivation.isotropySubgroup_le_isotropySubgroup_exp D hD) ?_⟩
  intro heq
  let sw : MvPolynomial (Fin 2) ℂ ≃ₐ[ℂ] MvPolynomial (Fin 2) ℂ :=
    MvPolynomial.renameEquiv ℂ (Equiv.swap (0 : Fin 2) 1)
  have hsw_mem : sw ∈ (D.exp hD).isotropySubgroup := by
    rw [hexp1, AlgEquiv.mem_isotropySubgroup_iff, mul_one, one_mul]
  rw [← heq, Derivation.mem_isotropySubgroup_iff_commute] at hsw_mem
  have h0 := hsw_mem (X 0)
  have hD0 : D (X 0) = (2 * Real.pi * Complex.I : ℂ) • X 0 := by
    simp [D, Algebra.smul_def]
  have hsw0 : sw (X 0) = X 1 := by simp [sw]
  have hsw1 : sw (X 1) = X 0 := by simp [sw]
  have hD1 : D (X 1) = 0 := by simp [D]
  rw [hD0, map_smul, hsw0, hD1] at h0
  have h0' := congrArg (fun p : MvPolynomial (Fin 2) ℂ ↦ p.coeff (Finsupp.single 1 1)) h0
  simp only [AddMonoidAlgebra.coeff_smul, smul_apply, coeff_X, ↓reduceIte, smul_eq_mul,
    mul_one, AddMonoidAlgebra.coeff_zero, zero_apply] at h0'
  have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact hpi h0'

end MvPolynomial

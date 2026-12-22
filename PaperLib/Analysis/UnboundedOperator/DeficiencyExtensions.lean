/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.UnboundedOperator.SelfAdjointExtension

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Self-Adjoint Extensions for Deficiency `(1, 1)` (Complex-Parameter Wrapper)

This module provides the general complex-parameter family `deficiencyExtensionDomain` and
`deficiencyExtension A phiP phiM z` (`z : ℂ`), factoring all symmetry, self-adjointness,
and `[0, 2π)` angular classification theorems onto the canonical `Circle`-parameterized family
in `PaperLib.Analysis.UnboundedOperator.SelfAdjointExtension` (which also exports
`LinearPMap.symplecticForm`).

## Main declarations

* `LinearPMap.deficiencyExtensionDomain`, `LinearPMap.deficiencyExtensionDomain_def`,
  `LinearPMap.mem_deficiencyExtensionDomain_iff`,
  `LinearPMap.deficiencyExtensionDomain_eq_oneParamExtensionDom`
* `LinearPMap.deficiencyExtension`, `LinearPMap.deficiencyExtension_def`,
  `LinearPMap.deficiencyExtension_domain`, `LinearPMap.le_deficiencyExtension`,
  `LinearPMap.deficiencyExtension_apply`, `LinearPMap.deficiencyExtension_eq_oneParamExtension`,
  `LinearPMap.deficiencyExtension_exp_eq_oneParamExtensionAngle`
* `LinearPMap.isFormalAdjoint_deficiencyExtension`,
  `LinearPMap.isSelfAdjoint_deficiencyExtension`,
  `LinearPMap.existsUnique_theta_deficiencyExtension_eq_of_isSelfAdjoint`
* `LinearPMap.exists_distinct_deficiencyExtensions_l2`

## References

* M. A. Naimark, *Linear Differential Operators, Part II*, Ungar (1968).
* M. Reed and B. Simon, *Methods of Modern Mathematical Physics II: Fourier Analysis,
  Self-Adjointness*, Academic Press (1975), Section X.1.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space*, Springer (2012), Chapter 13.
* Jaime Angulo Pava, Ramón G. Plaza, *Instability theory of kink and anti-kink profiles for the
  sine-Gordon equation on Josephson tricrystal boundaries*, arXiv:2104.09911 (2021) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex
open scoped InnerProductSpace LinearPMap ComplexConjugate

namespace LinearPMap

section VonNeumannOneOne

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The domain `D(A) ⊔ ℂ (phiP + z • phiM)` for the rank-1 extension parameterized by `z : ℂ`. -/
@[expose] def deficiencyExtensionDomain (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) :
    Submodule ℂ H :=
  A.domain ⊔ Submodule.span ℂ {phiP + z • phiM}

/-- Definitional expansion of `LinearPMap.deficiencyExtensionDomain`. -/
theorem deficiencyExtensionDomain_def (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) :
    A.deficiencyExtensionDomain phiP phiM z = A.domain ⊔ Submodule.span ℂ {phiP + z • phiM} := rfl

/-- Membership characterization of `LinearPMap.deficiencyExtensionDomain`. -/
theorem mem_deficiencyExtensionDomain_iff (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) (u : H) :
    u ∈ A.deficiencyExtensionDomain phiP phiM z ↔
      ∃ (x : A.domain) (zeta : ℂ), u = (x : H) + zeta • (phiP + z • phiM) := by
  rw [deficiencyExtensionDomain_def, Submodule.mem_sup]
  constructor
  · rintro ⟨x, hx, w, hw, rfl⟩
    obtain ⟨zeta, rfl⟩ := Submodule.mem_span_singleton.mp hw
    exact ⟨⟨x, hx⟩, zeta, rfl⟩
  · rintro ⟨x, zeta, rfl⟩
    exact ⟨(x : H), x.property, zeta • (phiP + z • phiM),
      Submodule.smul_mem _ _ (Submodule.subset_span rfl), rfl⟩

/-- When `z = (ζ : ℂ)` lies on `Circle`, `deficiencyExtensionDomain` coincides with
`oneParamExtensionDom`. -/
theorem deficiencyExtensionDomain_eq_oneParamExtensionDom (A : H →ₗ.[ℂ] H)
    (phiP phiM : H) (ζ : Circle) :
    A.deficiencyExtensionDomain phiP phiM (ζ : ℂ) = A.oneParamExtensionDom phiP phiM ζ := by
  ext u
  rw [mem_deficiencyExtensionDomain_iff, mem_oneParamExtensionDom_iff]

private lemma deficiencyExtensionDomain_smul_eq' (A : H →ₗ.[ℂ] H) {c : ℂ} (hc : c ≠ 0)
    (phiP phiM : H) (z : ℂ) :
    A.deficiencyExtensionDomain (c • phiP) (c • phiM) z =
      A.deficiencyExtensionDomain phiP phiM z := by
  have hvec : c • phiP + z • (c • phiM) = c • (phiP + z • phiM) := by
    rw [smul_add, smul_smul, smul_smul, mul_comm z c]
  rw [deficiencyExtensionDomain_def, deficiencyExtensionDomain_def, hvec,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc)]

section ExtensionComplete
variable [CompleteSpace H]

/-- The extension of `A` on `D(A) ⊔ ℂ (phiP + z • phiM)` obtained by restricting `A†`. -/
@[expose] def deficiencyExtension (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) : H →ₗ.[ℂ] H :=
  A†.domRestrict (A.deficiencyExtensionDomain phiP phiM z)

/-- Definitional expansion of `LinearPMap.deficiencyExtension`. -/
theorem deficiencyExtension_def (A : H →ₗ.[ℂ] H) (phiP phiM : H) (z : ℂ) :
    A.deficiencyExtension phiP phiM z =
      A†.domRestrict (A.deficiencyExtensionDomain phiP phiM z) := rfl

/-- When `z = (ζ : ℂ)` lies on `Circle`, `deficiencyExtension` coincides with
`oneParamExtension`. -/
theorem deficiencyExtension_eq_oneParamExtension (A : H →ₗ.[ℂ] H)
    (phiP phiM : H) (ζ : Circle) :
    A.deficiencyExtension phiP phiM (ζ : ℂ) = A.oneParamExtension phiP phiM ζ := by
  rw [deficiencyExtension_def, oneParamExtension_def,
    deficiencyExtensionDomain_eq_oneParamExtensionDom]

/-- At `z = exp (θ * I)`, `deficiencyExtension` coincides with `oneParamExtensionAngle`. -/
theorem deficiencyExtension_exp_eq_oneParamExtensionAngle (A : H →ₗ.[ℂ] H)
    (phiP phiM : H) (θ : ℝ) :
    A.deficiencyExtension phiP phiM (Complex.exp ((θ : ℂ) * I)) =
      A.oneParamExtensionAngle phiP phiM θ := by
  rw [oneParamExtensionAngle_def, ← deficiencyExtension_eq_oneParamExtension]
  rfl

private lemma deficiencyExtension_smul_eq (A : H →ₗ.[ℂ] H) {c : ℂ} (hc : c ≠ 0)
    (phiP phiM : H) (z : ℂ) :
    A.deficiencyExtension (c • phiP) (c • phiM) z = A.deficiencyExtension phiP phiM z := by
  rw [deficiencyExtension_def, deficiencyExtension_def,
    deficiencyExtensionDomain_smul_eq' A hc phiP phiM z]

/-- When `phiP ∈ K_+` and `phiM ∈ K_-`, the domain of `A.deficiencyExtension phiP phiM z` is
precisely `A.deficiencyExtensionDomain phiP phiM z`. -/
theorem deficiencyExtension_domain {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus) (z : ℂ) :
    (A.deficiencyExtension phiP phiM z).domain = A.deficiencyExtensionDomain phiP phiM z := by
  rw [deficiencyExtension_def, domRestrict_domain, inf_eq_left, deficiencyExtensionDomain_def]
  exact sup_le (hsym.le_adjoint hd).1
    (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      (A†.domain.add_mem (A.deficiencyPlus_le_adjoint_domain hP)
        (A†.domain.smul_mem z (A.deficiencyMinus_le_adjoint_domain hM)))))

theorem le_deficiencyExtension {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus) (z : ℂ) :
    A ≤ A.deficiencyExtension phiP phiM z := by
  have hle_adj := hsym.le_adjoint hd
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [deficiencyExtension_domain hd hsym hP hM z]
    exact (le_sup_left : A.domain ≤ A.deficiencyExtensionDomain phiP phiM z) hx
  · have hact : (A.deficiencyExtension phiP phiM z) y = A† ⟨(y : H), y.property.2⟩ := rfl
    rw [hact]
    exact hle_adj.2 hxy

/-- Explicit action of `deficiencyExtension A phiP phiM z` on `x + zeta • (phiP + z • phiM)`. -/
theorem deficiencyExtension_apply {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus) (z : ℂ)
    (x : A.domain) (zeta : ℂ)
    (hx : (x : H) + zeta • (phiP + z • phiM) ∈ (A.deficiencyExtension phiP phiM z).domain) :
    A.deficiencyExtension phiP phiM z ⟨(x : H) + zeta • (phiP + z • phiM), hx⟩ =
      A x + zeta • (I • phiP - (I * z) • phiM) := by
  have hdom : (x : H) + zeta • (phiP + z • phiM) = (x : H) + zeta • phiP + (zeta * z) • phiM := by
    rw [smul_add, smul_smul]; abel
  have hadj := A.adjoint_apply_of_decomp hd hsym ⟨(x : H) + zeta • (phiP + z • phiM), hx.2⟩
    x ⟨zeta • phiP, A.deficiencyPlus.smul_mem zeta hP⟩
    ⟨(zeta * z) • phiM, A.deficiencyMinus.smul_mem _ hM⟩ hdom
  have hact : A.deficiencyExtension phiP phiM z ⟨(x : H) + zeta • (phiP + z • phiM), hx⟩ =
      A† ⟨(x : H) + zeta • (phiP + z • phiM), hx.2⟩ := rfl
  rw [hact]
  refine hadj.trans ?_
  change A x + I • (zeta • phiP) - I • ((zeta * z) • phiM) =
    A x + zeta • (I • phiP - (I * z) • phiM)
  rw [smul_sub, smul_smul, smul_smul, smul_smul, smul_smul, mul_comm I zeta,
    show I * (zeta * z) = zeta * (I * z) by ring, add_sub_assoc]

/-- Symmetry of `A.deficiencyExtension phiP phiM z` whenever `‖phiP‖ = ‖phiM‖` and `‖z‖ = 1`. -/
theorem isFormalAdjoint_deficiencyExtension {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus)
    (hnorm : ‖phiP‖ = ‖phiM‖) {z : ℂ} (hz : ‖z‖ = 1) :
    (A.deficiencyExtension phiP phiM z).IsFormalAdjoint (A.deficiencyExtension phiP phiM z) := by
  let ζ : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  rw [show z = (ζ : ℂ) from rfl, deficiencyExtension_eq_oneParamExtension]
  exact isFormalAdjoint_oneParamExtension hd hsym hP hM hnorm ζ

private lemma hasDeficiencyIndicesOneOne_of_eq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : H →ₗ.[ℂ] H)
    (h1p : A.deficiencyIndexPlus = 1) (h1m : A.deficiencyIndexMinus = 1) :
    A.HasDeficiencyIndicesOneOne := by
  have _ : FiniteDimensional ℂ A.deficiencyPlus :=
    (deficiencyIndexPlus_lt_aleph0_iff A).mp (by rw [h1p]; exact Cardinal.natCast_lt_aleph0)
  have _ : FiniteDimensional ℂ A.deficiencyMinus :=
    (deficiencyIndexMinus_lt_aleph0_iff A).mp (by rw [h1m]; exact Cardinal.natCast_lt_aleph0)
  have hfp : Module.finrank ℂ (A.deficiencySubspace Complex.I) = 1 := by
    rw [← Nat.cast_inj (R := Cardinal)]
    change ((Module.finrank ℂ A.deficiencyPlus : ℕ) : Cardinal) = 1
    rw [← deficiencyIndexPlus_eq_finrank A, h1p]
  have hfm : Module.finrank ℂ (A.deficiencySubspace (-Complex.I)) = 1 := by
    rw [← Nat.cast_inj (R := Cardinal)]
    change ((Module.finrank ℂ A.deficiencyMinus : ℕ) : Cardinal) = 1
    rw [← deficiencyIndexMinus_eq_finrank A, h1m]
  exact (hasDeficiencyIndicesOneOne_iff_finrank A).mpr ⟨hfp, hfm⟩

/-- **Self-adjointness of `A.deficiencyExtension phiP phiM z`** for `‖phiP‖ = ‖phiM‖ ≠ 0` and
`‖z‖ = 1` when `n_+(A) = n_-(A) = 1`. -/
theorem isSelfAdjoint_deficiencyExtension {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hcl : A.IsClosed)
    (h1p : A.deficiencyIndexPlus = 1) (h1m : A.deficiencyIndexMinus = 1)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus)
    (hphi_ne : phiP ≠ 0) (hnorm : ‖phiP‖ = ‖phiM‖) {z : ℂ} (hz : ‖z‖ = 1) :
    IsSelfAdjoint (A.deficiencyExtension phiP phiM z) := by
  let ζ : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
  let r : ℂ := ((‖phiP‖⁻¹ : ℝ) : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hphi_ne))
  have hvP_norm : ‖r • phiP‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hphi_ne)]
  have hvM_norm : ‖r • phiM‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      ← hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hphi_ne)]
  have hidx : A.HasDeficiencyIndicesOneOne := hasDeficiencyIndicesOneOne_of_eq_one A h1p h1m
  rw [← deficiencyExtension_smul_eq A hr_ne phiP phiM z, show z = (ζ : ℂ) from rfl,
    deficiencyExtension_eq_oneParamExtension]
  exact isSelfAdjoint_oneParamExtension hd hsym hcl hidx (A.deficiencyPlus.smul_mem r hP)
    (A.deficiencyMinus.smul_mem r hM) hvP_norm hvM_norm ζ

/-- **von Neumann's `U(1)` parametrization of self-adjoint extensions** when `n_+(A) = n_-(A) = 1`:
for any self-adjoint extension `B` of `A`, there exists a unique `θ ∈ [0, 2π)` such that
`B = A.deficiencyExtension phiP phiM (exp (θ * i))`. -/
theorem existsUnique_theta_deficiencyExtension_eq_of_isSelfAdjoint {A : H →ₗ.[ℂ] H}
    (hd : Dense (A.domain : Set H)) (hsym : A.IsFormalAdjoint A) (hcl : A.IsClosed)
    (h1p : A.deficiencyIndexPlus = 1) (h1m : A.deficiencyIndexMinus = 1)
    {phiP phiM : H} (hP : phiP ∈ A.deficiencyPlus) (hM : phiM ∈ A.deficiencyMinus)
    (hphi_ne : phiP ≠ 0) (hnorm : ‖phiP‖ = ‖phiM‖)
    {B : H →ₗ.[ℂ] H} (hle : A ≤ B) (hB : IsSelfAdjoint B) :
    ∃! θ : ℝ, θ ∈ Set.Ico 0 (2 * Real.pi) ∧
      B = A.deficiencyExtension phiP phiM (Complex.exp ((θ : ℂ) * I)) := by
  let r : ℂ := ((‖phiP‖⁻¹ : ℝ) : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hphi_ne))
  have hvP_norm : ‖r • phiP‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hphi_ne)]
  have hvM_norm : ‖r • phiM‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      ← hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hphi_ne)]
  have hidx : A.HasDeficiencyIndicesOneOne := hasDeficiencyIndicesOneOne_of_eq_one A h1p h1m
  have huniq := existsUnique_oneParamExtensionAngle_of_isSelfAdjoint hd hsym hcl hidx
    (A.deficiencyPlus.smul_mem r hP) (A.deficiencyMinus.smul_mem r hM)
    hvP_norm hvM_norm hle hB
  simpa only [← deficiencyExtension_exp_eq_oneParamExtensionAngle,
    deficiencyExtension_smul_eq A hr_ne phiP phiM] using huniq

end ExtensionComplete

end VonNeumannOneOne

/-! ### Parametrized `U(1)` distinct-extension witness on `ℓ²(ℕ, ℂ)` -/

section Witness

private lemma deficiencySubspace_oneParamExtension_of_two {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {T : H →ₗ.[ℂ] H} (hd : Dense (T.domain : Set H)) (hsym : T.IsFormalAdjoint T)
    (hcl : T.IsClosed) (h2p : T.deficiencyIndexPlus = 2) (h2m : T.deficiencyIndexMinus = 2) :
    ∃ (A : H →ₗ.[ℂ] H) (phiP phiM : H),
      Dense (A.domain : Set H) ∧ A.IsFormalAdjoint A ∧ A.IsClosed ∧
      A.deficiencyIndexPlus = 1 ∧ A.deficiencyIndexMinus = 1 ∧
      phiP ∈ A.deficiencyPlus ∧ phiM ∈ A.deficiencyMinus ∧
      phiP ≠ 0 ∧ ‖phiP‖ = ‖phiM‖ := by
  have _ : FiniteDimensional ℂ T.deficiencyPlus :=
    (deficiencyIndexPlus_lt_aleph0_iff T).mp (by rw [h2p]; exact Cardinal.natCast_lt_aleph0)
  have hfp : Module.finrank ℂ T.deficiencyPlus = 2 := by
    rw [← Nat.cast_inj (R := Cardinal), ← deficiencyIndexPlus_eq_finrank T, h2p]; simp
  have _ : FiniteDimensional ℂ T.deficiencyMinus :=
    (deficiencyIndexMinus_lt_aleph0_iff T).mp (by rw [h2m]; exact Cardinal.natCast_lt_aleph0)
  have hfm : Module.finrank ℂ T.deficiencyMinus = 2 := by
    rw [← Nat.cast_inj (R := Cardinal), ← deficiencyIndexMinus_eq_finrank T, h2m]; simp
  let bP := (stdOrthonormalBasis ℂ T.deficiencyPlus).reindex (finCongr hfp)
  let bM := (stdOrthonormalBasis ℂ T.deficiencyMinus).reindex (finCongr hfm)
  let e₁ : H := bP 0
  let e₂ : H := bP 1
  let f₁ : H := bM 0
  let f₂ : H := bM 1
  have he₁ : e₁ ∈ T.deficiencyPlus := (bP 0).property
  have he₂ : e₂ ∈ T.deficiencyPlus := (bP 1).property
  have hf₁ : f₁ ∈ T.deficiencyMinus := (bM 0).property
  have hf₂ : f₂ ∈ T.deficiencyMinus := (bM 1).property
  have he₁_norm : ‖e₁‖ = 1 := bP.orthonormal.norm_eq_one 0
  have he₂_norm : ‖e₂‖ = 1 := bP.orthonormal.norm_eq_one 1
  have hf₁_norm : ‖f₁‖ = 1 := bM.orthonormal.norm_eq_one 0
  have hf₂_norm : ‖f₂‖ = 1 := bM.orthonormal.norm_eq_one 1
  have he_ortho : ⟪e₁, e₂⟫_ℂ = 0 := bP.orthonormal.inner_eq_zero (by decide)
  have hf_ortho : ⟪f₁, f₂⟫_ℂ = 0 := bM.orthonormal.inner_eq_zero (by decide)
  let A := T.oneParamExtension e₁ f₁ 1
  have hTA : T ≤ A := le_oneParamExtension hd hsym e₁ f₁ 1
  have hdA : Dense (A.domain : Set H) := hd.mono hTA.1
  have hsymA : A.IsFormalAdjoint A :=
    isFormalAdjoint_oneParamExtension hd hsym he₁ hf₁ (he₁_norm.trans hf₁_norm.symm) 1
  have hclA : A.IsClosed := isClosed_oneParamExtension hd hsym hcl he₁ hf₁ 1
  have hadj_le : A† ≤ T† := adjoint_anti hTA hd
  have he₂_mem : e₂ ∈ A.deficiencyPlus := by
    obtain ⟨hD₂, hE₂⟩ := (mem_deficiencyPlus_iff_adjoint hd _).mp he₂
    have he₂₁ : ⟪e₂, e₁⟫_ℂ = 0 := by rw [← inner_conj_symm, he_ortho, _root_.map_zero]
    have hex : ∀ x : A.domain, ⟪I • e₂, (x : H)⟫_ℂ = ⟪e₂, A x⟫_ℂ := fun x ↦ by
      have hx_dom : (x : H) ∈ T.oneParamExtensionDom e₁ f₁ 1 := by
        rw [← oneParamExtension_domain hd hsym he₁ hf₁ 1]; exact x.property
      obtain ⟨x₀, c, hxu⟩ := (mem_oneParamExtensionDom_iff T e₁ f₁ 1 _).mp hx_dom
      have happ := oneParamExtension_apply_decomp hd hsym he₁ hf₁ 1 x x₀ c hxu
      have hx₀_inner : (-I) * ⟪e₂, (x₀ : H)⟫_ℂ = ⟪e₂, T x₀⟫_ℂ := by
        have h := adjoint_isFormalAdjoint hd ⟨e₂, hD₂⟩ x₀
        rwa [hE₂, inner_smul_left, Complex.conj_I] at h
      rw [happ, hxu]
      simp only [Circle.coe_one, mul_one, inner_add_right, inner_sub_right,
        inner_smul_left, inner_smul_right, Complex.conj_I, he₂₁, mul_zero, add_zero]
      rw [hx₀_inner]
      ring
    have he₂_adj : e₂ ∈ A†.domain := mem_adjoint_domain_of_exists _ ⟨I • e₂, hex⟩
    exact (mem_deficiencyPlus_iff_adjoint hdA _).mpr
      ⟨he₂_adj, adjoint_apply_eq hdA ⟨e₂, he₂_adj⟩ hex⟩
  have hf₂_mem : f₂ ∈ A.deficiencyMinus := by
    obtain ⟨hD₂, hE₂⟩ := (mem_deficiencyMinus_iff_adjoint hd _).mp hf₂
    have hf₂₁ : ⟪f₂, f₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hf_ortho, _root_.map_zero]
    have hex : ∀ x : A.domain, ⟪(-I) • f₂, (x : H)⟫_ℂ = ⟪f₂, A x⟫_ℂ := fun x ↦ by
      have hx_dom : (x : H) ∈ T.oneParamExtensionDom e₁ f₁ 1 := by
        rw [← oneParamExtension_domain hd hsym he₁ hf₁ 1]; exact x.property
      obtain ⟨x₀, c, hxu⟩ := (mem_oneParamExtensionDom_iff T e₁ f₁ 1 _).mp hx_dom
      have happ := oneParamExtension_apply_decomp hd hsym he₁ hf₁ 1 x x₀ c hxu
      have hx₀_inner : I * ⟪f₂, (x₀ : H)⟫_ℂ = ⟪f₂, T x₀⟫_ℂ := by
        have h := adjoint_isFormalAdjoint hd ⟨f₂, hD₂⟩ x₀
        rwa [hE₂, inner_smul_left, _root_.map_neg, Complex.conj_I, neg_neg] at h
      rw [happ, hxu]
      simp only [Circle.coe_one, mul_one, inner_add_right, inner_sub_right,
        inner_smul_left, inner_smul_right, _root_.map_neg, Complex.conj_I, neg_neg,
        hf₂₁, mul_zero, sub_zero]
      rw [hx₀_inner]
      ring
    have hf₂_adj : f₂ ∈ A†.domain := mem_adjoint_domain_of_exists _ ⟨(-I) • f₂, hex⟩
    exact (mem_deficiencyMinus_iff_adjoint hdA _).mpr
      ⟨hf₂_adj, adjoint_apply_eq hdA ⟨f₂, hf₂_adj⟩ hex⟩
  have h1_dom : e₁ + f₁ ∈ A.domain := by
    rw [oneParamExtension_domain hd hsym he₁ hf₁ 1, mem_oneParamExtensionDom_iff]
    exact ⟨0, 1, by simp⟩
  have hsp_p : A.deficiencyPlus = Submodule.span ℂ {e₂} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr he₂_mem))
    intro u hu
    obtain ⟨huA, hAu⟩ := (mem_deficiencyPlus_iff_adjoint hdA u).mp hu
    have huT : u ∈ T.deficiencyPlus := (mem_deficiencyPlus_iff_adjoint hd u).mpr
      ⟨hadj_le.1 huA, (hadj_le.2 (x := ⟨u, huA⟩) (y := ⟨u, hadj_le.1 huA⟩) rfl).symm ▸ hAu⟩
    have hrepr := bP.sum_repr' ⟨u, huT⟩
    rw [Fin.sum_univ_two] at hrepr
    let a₀ : ℂ := ⟪bP 0, ⟨u, huT⟩⟫_ℂ
    let a₁ : ℂ := ⟪bP 1, ⟨u, huT⟩⟫_ℂ
    have hu_eq : u = a₀ • e₁ + a₁ • e₂ := congrArg Subtype.val hrepr.symm
    let x₁ : A.domain := ⟨e₁ + f₁, h1_dom⟩
    have hinner0 : ⟪(x₁ : H), A† ⟨u, huA⟩⟫_ℂ - ⟪A x₁, u⟫_ℂ = 0 :=
      sub_eq_zero.mpr ((adjoint_isFormalAdjoint hdA).symm x₁ ⟨u, huA⟩).symm
    have hAx₁ : A x₁ = T† ⟨(x₁ : H), (oneParamExtension_le_adjoint T e₁ f₁ 1).1 h1_dom⟩ :=
      oneParamExtension_apply T e₁ f₁ 1 x₁
    have hAu' : A† ⟨u, huA⟩ = T† ⟨u, hadj_le.1 huA⟩ :=
      hadj_le.2 (x := ⟨u, huA⟩) (y := ⟨u, hadj_le.1 huA⟩) rfl
    rw [hAx₁, hAu'] at hinner0
    have hsymp := inner_adjoint_sub_adjoint_inner_of_decomp hd hsym
      (u := ⟨(x₁ : H), (oneParamExtension_le_adjoint T e₁ f₁ 1).1 h1_dom⟩)
      (v := ⟨u, hadj_le.1 huA⟩) (u₀ := 0) (v₀ := 0)
      (uPlus := ⟨e₁, he₁⟩) (vPlus := ⟨u, huT⟩)
      (uMinus := ⟨f₁, hf₁⟩) (vMinus := 0)
      (by simp [x₁]) (by simp)
    have heu : ⟪((⟨e₁, he₁⟩ : T.deficiencyPlus) : H),
        ((⟨u, huT⟩ : T.deficiencyPlus) : H)⟫_ℂ = a₀ := by
      change ⟪e₁, u⟫_ℂ = a₀
      rw [hu_eq, inner_add_right, inner_smul_right, inner_smul_right, he_ortho,
        inner_self_eq_norm_sq_to_K, he₁_norm]
      simp
    rw [hinner0, heu] at hsymp
    have ha0 : a₀ = 0 := by
      have hmul : (2 * Complex.I) * a₀ = 0 := by
        simpa only [Submodule.coe_zero, inner_zero_right, sub_zero] using hsymp.symm
      exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    rw [hu_eq, ha0, zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have hsp_m : A.deficiencyMinus = Submodule.span ℂ {f₂} := by
    refine le_antisymm ?_ (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hf₂_mem))
    intro u hu
    obtain ⟨huA, hAu⟩ := (mem_deficiencyMinus_iff_adjoint hdA u).mp hu
    have huT : u ∈ T.deficiencyMinus := (mem_deficiencyMinus_iff_adjoint hd u).mpr
      ⟨hadj_le.1 huA, (hadj_le.2 (x := ⟨u, huA⟩) (y := ⟨u, hadj_le.1 huA⟩) rfl).symm ▸ hAu⟩
    have hrepr := bM.sum_repr' ⟨u, huT⟩
    rw [Fin.sum_univ_two] at hrepr
    let b₀ : ℂ := ⟪bM 0, ⟨u, huT⟩⟫_ℂ
    let b₁ : ℂ := ⟪bM 1, ⟨u, huT⟩⟫_ℂ
    have hu_eq : u = b₀ • f₁ + b₁ • f₂ := congrArg Subtype.val hrepr.symm
    let x₁ : A.domain := ⟨e₁ + f₁, h1_dom⟩
    have hinner0 : ⟪(x₁ : H), A† ⟨u, huA⟩⟫_ℂ - ⟪A x₁, u⟫_ℂ = 0 :=
      sub_eq_zero.mpr ((adjoint_isFormalAdjoint hdA).symm x₁ ⟨u, huA⟩).symm
    have hAx₁ : A x₁ = T† ⟨(x₁ : H), (oneParamExtension_le_adjoint T e₁ f₁ 1).1 h1_dom⟩ :=
      oneParamExtension_apply T e₁ f₁ 1 x₁
    have hAu' : A† ⟨u, huA⟩ = T† ⟨u, hadj_le.1 huA⟩ :=
      hadj_le.2 (x := ⟨u, huA⟩) (y := ⟨u, hadj_le.1 huA⟩) rfl
    rw [hAx₁, hAu'] at hinner0
    have hsymp := inner_adjoint_sub_adjoint_inner_of_decomp hd hsym
      (u := ⟨(x₁ : H), (oneParamExtension_le_adjoint T e₁ f₁ 1).1 h1_dom⟩)
      (v := ⟨u, hadj_le.1 huA⟩) (u₀ := 0) (v₀ := 0)
      (uPlus := ⟨e₁, he₁⟩) (vPlus := 0)
      (uMinus := ⟨f₁, hf₁⟩) (vMinus := ⟨u, huT⟩)
      (by simp [x₁]) (by simp)
    have hfu : ⟪((⟨f₁, hf₁⟩ : T.deficiencyMinus) : H),
        ((⟨u, huT⟩ : T.deficiencyMinus) : H)⟫_ℂ = b₀ := by
      change ⟪f₁, u⟫_ℂ = b₀
      rw [hu_eq, inner_add_right, inner_smul_right, inner_smul_right, hf_ortho,
        inner_self_eq_norm_sq_to_K, hf₁_norm]
      simp
    rw [hinner0, hfu] at hsymp
    have hb0 : b₀ = 0 := by
      have hmul : (-(2 * Complex.I)) * b₀ = 0 := by
        simpa only [Submodule.coe_zero, inner_zero_right, zero_sub, mul_neg, neg_mul] using
          hsymp.symm
      exact (mul_eq_zero.mp hmul).resolve_left
        (neg_ne_zero.mpr (mul_ne_zero (by norm_num) Complex.I_ne_zero))
    rw [hu_eq, hb0, zero_smul, zero_add]
    exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  have he₂_ne : e₂ ≠ 0 := fun h ↦ by simp [h] at he₂_norm
  have h1p : A.deficiencyIndexPlus = 1 := by
    have _ : FiniteDimensional ℂ A.deficiencyPlus := by
      rw [hsp_p]; exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    rw [deficiencyIndexPlus_eq_finrank, hsp_p, finrank_span_singleton he₂_ne]; simp
  have hf₂_ne : f₂ ≠ 0 := fun h ↦ by simp [h] at hf₂_norm
  have h1m : A.deficiencyIndexMinus = 1 := by
    have _ : FiniteDimensional ℂ A.deficiencyMinus := by
      rw [hsp_m]; exact FiniteDimensional.span_of_finite ℂ (Set.toFinite _)
    rw [deficiencyIndexMinus_eq_finrank, hsp_m, finrank_span_singleton hf₂_ne]; simp
  exact ⟨A, e₂, f₂, hdA, hsymA, hclA, h1p, h1m, he₂_mem, hf₂_mem, he₂_ne,
    he₂_norm.trans hf₂_norm.symm⟩

/-- Parametrized `U(1)` distinct-extension witness on `ℓ²(ℕ, ℂ)` showing that distinct angles
`θ ∈ [0, 2π)` produce distinct self-adjoint extensions of a `(1, 1)` closed symmetric operator. -/
theorem exists_distinct_deficiencyExtensions_l2 :
    ∃ (A : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ.[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (phiP phiM : lp (fun _ : ℕ ↦ ℂ) 2),
      Dense (A.domain : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
      A.IsFormalAdjoint A ∧
      A.IsClosed ∧
      phiP ∈ A.deficiencyPlus ∧
      phiM ∈ A.deficiencyMinus ∧
      phiP ≠ 0 ∧
      ‖phiP‖ = ‖phiM‖ ∧
      IsSelfAdjoint (A.deficiencyExtension phiP phiM 1) ∧
      IsSelfAdjoint (A.deficiencyExtension phiP phiM (-1)) ∧
      A.deficiencyExtension phiP phiM 1 ≠ A.deficiencyExtension phiP phiM (-1) := by
  obtain ⟨T, hdT, hsymT, hclT, _, h2p, h2m⟩ := exists_closedSymmetric_deficiencyIndex_two_l2
  obtain ⟨A, phiP, phiM, hd, hsym, hcl, h1p, h1m, hP, hM, hphi_ne, hnorm⟩ :=
    deficiencySubspace_oneParamExtension_of_two hdT hsymT hclT h2p h2m
  let r : ℂ := ((‖phiP‖⁻¹ : ℝ) : ℂ)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (norm_ne_zero_iff.mpr hphi_ne))
  have hvP_norm : ‖r • phiP‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hphi_ne)]
  have hvM_norm : ‖r • phiM‖ = 1 := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      ← hnorm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hphi_ne)]
  have h1 : IsSelfAdjoint (A.deficiencyExtension phiP phiM 1) :=
    isSelfAdjoint_deficiencyExtension hd hsym hcl h1p h1m hP hM hphi_ne hnorm (by simp)
  have hm1 : IsSelfAdjoint (A.deficiencyExtension phiP phiM (-1)) :=
    isSelfAdjoint_deficiencyExtension hd hsym hcl h1p h1m hP hM hphi_ne hnorm (by simp)
  have hne : A.deficiencyExtension phiP phiM 1 ≠ A.deficiencyExtension phiP phiM (-1) := by
    intro hEq
    have h1eq : A.deficiencyExtension (r • phiP) (r • phiM) 1 =
        A.oneParamExtension (r • phiP) (r • phiM) 1 := by
      rw [← deficiencyExtension_eq_oneParamExtension]; simp
    have hm1eq : A.deficiencyExtension (r • phiP) (r • phiM) (-1) =
        A.oneParamExtension (r • phiP) (r • phiM) (-1) := by
      rw [← deficiencyExtension_eq_oneParamExtension]; simp
    rw [← deficiencyExtension_smul_eq A hr_ne phiP phiM 1,
      ← deficiencyExtension_smul_eq A hr_ne phiP phiM (-1), h1eq, hm1eq] at hEq
    exact Circle.neg_ne_self (1 : Circle)
      (oneParamExtension_injective hd hsym hcl (A.deficiencyPlus.smul_mem r hP)
        (A.deficiencyMinus.smul_mem r hM) hvP_norm hvM_norm hEq).symm
  exact ⟨A, phiP, phiM, hd, hsym, hcl, hP, hM, hphi_ne, hnorm, h1, hm1, hne⟩

end Witness

end LinearPMap

end

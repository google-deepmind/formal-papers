module

public import PaperLib.Analysis.CoronaCauchyBeltrami.WirtingerCalculus
public import PaperLib.Analysis.InnerProductSpace.CowenDouglas
public import TauCeti.Analysis.Complex.Wirtinger.LeviForm

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Rank-One Cowen–Douglas Curvature, Holomorphic Eigensections, and Wirtinger Logarithmic Laplacians

Three-condition characterization of the Cowen–Douglas class $B_n(\Omega)$ for $n \ge 1$ and the
empty-rank guard $T \notin B_0(\Omega)$ for $\Omega \ne \emptyset$, unitary equivalence
`ContinuousLinearMap.AreUnitarilyEquivalent` of bounded Hilbert-space operators, planar Wirtinger
logarithmic Laplacians bridged to `TauCeti.leviForm`, local Neumann power-series construction and
holomorphic transition functions for rank-one eigensections, and the rank-one Cowen–Douglas
curvature `ContinuousLinearMap.cowenDouglasCurvature` together with its Hermitian quotient formula,
nonpositivity, and unitary invariance.

## Main declarations

* `ContinuousLinearMap.not_isCowenDouglas_zero_of_nonempty`,
  `ContinuousLinearMap.isCowenDouglas_iff_of_pos`: empty-rank guard for $B_0(\Omega)$ on nonempty
  domains and equivalence between the four-condition and three-condition definitions of
  $B_n(\Omega)$ for $n \ge 1$.
* `ContinuousLinearMap.AreUnitarilyEquivalent`,
  `ContinuousLinearMap.areUnitarilyEquivalent_adjoint_iff`,
  `ContinuousLinearMap.AreUnitarilyEquivalent.isCowenDouglas_iff`: unitary equivalence of bounded
  operators, equivalence-relation laws, adjoint symmetry, and invariance of $B_n(\Omega)$.
* `Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm`,
  `Complex.planarWirtingerDeriv_planarWirtingerDerivBar_comp_conj`,
  `Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_add_norm_sq`,
  `Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_one_sub_norm_sq`,
  `Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_norm_sq_eq_zero`: Levi-form bridge,
  conjugation chain rule, and holomorphic logarithmic Laplacian identities.
* `ContinuousLinearMap.IsHolomorphicEigensection`,
  `ContinuousLinearMap.IsCowenDouglas.exists_hasFPowerSeriesOnBall_eigensection`,
  `ContinuousLinearMap.IsCowenDouglas.exists_isHolomorphicEigensection_nhds`,
  `ContinuousLinearMap.IsHolomorphicEigensection.exists_holomorphic_smul_nhds`,
  `ContinuousLinearMap.IsHolomorphicEigensection.exists_holomorphic_smul`: holomorphic
  eigensections, local Neumann power-series existence, and nonvanishing holomorphic transitions.
* `ContinuousLinearMap.cowenDouglasCurvature`,
  `ContinuousLinearMap.planarWirtingerDeriv_planarWirtingerDerivBar_log_norm_sq_hilbert`,
  `ContinuousLinearMap.cowenDouglasCurvature_eq_of_isHolomorphicEigensection`,
  `ContinuousLinearMap.cowenDouglasCurvature_eq_quotient_of_isHolomorphicEigensection`,
  `ContinuousLinearMap.cowenDouglasCurvature_nonpos`,
  `ContinuousLinearMap.AreUnitarilyEquivalent.cowenDouglasCurvature_eq`: rank-one Cowen–Douglas
  curvature, eigensection independence, Cauchy–Schwarz quotient formula, nonpositivity, and unitary
  invariance.

## References

* Emmanuel Fricain, Jaydeb Sarkar, *The Cowen-Douglas class and de Branges-Rovnyak spaces*,
  arXiv:2504.04068 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped ENNReal NNReal InnerProduct InnerProductSpace ComplexConjugate Topology

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

/-! ### Empty-rank guard and three-condition Cowen–Douglas characterization -/

section ThreeConditionCowenDouglas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Over any nonempty subset `Ω ⊆ ℂ`, no bounded operator belongs to `B_0(Ω)`. -/
theorem not_isCowenDouglas_zero_of_nonempty {Ω : Set ℂ} (hΩ : Ω.Nonempty)
    (T : H →L[ℂ] H) : ¬ IsCowenDouglas 0 Ω T := by
  intro hT
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · obtain ⟨z, hz⟩ := hΩ
    have hunit : IsUnit (Algebra.algebraMap ℂ (H →L[ℂ] H) z - T) :=
      ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    exact spectrum.mem_iff.mp (hT.subset_spectrum hz) hunit
  · have hker_bot : ∀ z ∈ Ω,
        LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ⊥ := by
      intro z hz
      have hr := hT.rank_ker_eq hz
      rw [Nat.cast_zero] at hr
      have h0 := rank_zero_iff_forall_zero.mp hr
      exact (Submodule.eq_bot_iff _).mpr fun x hx ↦ congrArg Subtype.val (h0 ⟨x, hx⟩)
    have hiSup : (⨆ z ∈ Ω,
        LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) = ⊥ :=
      iSup₂_eq_bot.mpr hker_bot
    have hbot_cl : (⊥ : Submodule ℂ H).topologicalClosure = ⊥ := by
      ext x
      have hset : ((⊥ : Submodule ℂ H) : Set H) = {0} := by ext y; simp
      change x ∈ closure ((⊥ : Submodule ℂ H) : Set H) ↔ x = 0
      rw [hset, isClosed_singleton.closure_eq, Set.mem_singleton_iff]
    have hcl := hT.topologicalClosure_iSup_ker_eq_top
    rw [hiSup, hbot_cl] at hcl
    exact bot_ne_top hcl

/-- For `0 < n`, membership in the Cowen–Douglas class `B_n(Ω)` is equivalent to the
three-condition characterization requiring constant kernel rank `n`, dense span of kernels, and
surjectivity of `T - z • 1` on `Ω`. -/
theorem isCowenDouglas_iff_of_pos {n : ℕ} (hn : 0 < n) {Ω : Set ℂ} {T : H →L[ℂ] H} :
    IsCowenDouglas n Ω T ↔
      (∀ z ∈ Ω,
        Module.rank ℂ (LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) =
          (n : Cardinal)) ∧
      (⨆ z ∈ Ω,
        LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)).topologicalClosure = ⊤ ∧
      (∀ z ∈ Ω, LinearMap.range ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ⊤) := by
  rw [isCowenDouglas_iff]
  refine ⟨fun ⟨_, hrange, hcl, hrank⟩ ↦ ⟨hrank, hcl, hrange⟩,
    fun ⟨hrank, hcl, hrange⟩ ↦ ⟨?_, hrange, hcl, hrank⟩⟩
  intro z hz
  have hne_bot : LinearMap.ker ((T - z • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) ≠ ⊥ := by
    intro hbot
    have hr := hrank z hz
    rw [hbot, rank_bot] at hr
    exact (Nat.cast_ne_zero.mpr hn.ne') hr.symm
  obtain ⟨v, hv_ker, hv_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  have hzv : (Algebra.algebraMap ℂ (H →L[ℂ] H) z - T) v = 0 := by
    rw [Algebra.algebraMap_eq_smul_one,
      show z • (1 : H →L[ℂ] H) - T = -(T - z • (1 : H →L[ℂ] H)) by abel,
      neg_apply, show (T - z • (1 : H →L[ℂ] H)) v = 0 from hv_ker, neg_zero]
  have hinv := DFunLike.congr_fun u.inv_mul v
  simp only [mul_apply_eq_comp, one_apply_eq_self] at hinv
  rw [hu, hzv, map_zero] at hinv
  exact hv_ne hinv.symm

end ThreeConditionCowenDouglas

/-! ### Unitary equivalence of bounded Hilbert-space operators -/

section UnitaryEquivalence

variable {H₁ H₂ H₃ : Type*}
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
  [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]

/-- Two bounded operators `T₁ : H₁ →L[ℂ] H₁` and `T₂ : H₂ →L[ℂ] H₂` on complex inner product
spaces are *unitarily equivalent* if there exists a linear isometric equivalence
`U : H₁ ≃ₗᵢ[ℂ] H₂` intertwining them (`U ∘L T₁ = T₂ ∘L U`). -/
def AreUnitarilyEquivalent (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂) : Prop :=
  ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, (U : H₁ →L[ℂ] H₂) ∘L T₁ = T₂ ∘L (U : H₁ →L[ℂ] H₂)

theorem areUnitarilyEquivalent_def (T₁ : H₁ →L[ℂ] H₁) (T₂ : H₂ →L[ℂ] H₂) :
    T₁.AreUnitarilyEquivalent T₂ =
      (∃ U : H₁ ≃ₗᵢ[ℂ] H₂, (U : H₁ →L[ℂ] H₂) ∘L T₁ = T₂ ∘L (U : H₁ →L[ℂ] H₂)) := rfl

@[simp, grind =]
theorem areUnitarilyEquivalent_iff {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} :
    T₁.AreUnitarilyEquivalent T₂ ↔
      ∃ U : H₁ ≃ₗᵢ[ℂ] H₂, (U : H₁ →L[ℂ] H₂) ∘L T₁ = T₂ ∘L (U : H₁ →L[ℂ] H₂) := Iff.rfl

private lemma intertwine_symm {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} (U : H₁ ≃ₗᵢ[ℂ] H₂)
    (hU : (U : H₁ →L[ℂ] H₂) ∘L T₁ = T₂ ∘L (U : H₁ →L[ℂ] H₂)) :
    (U.symm : H₂ →L[ℂ] H₁) ∘L T₂ = T₁ ∘L (U.symm : H₂ →L[ℂ] H₁) := by
  ext y
  have hy : U (T₁ (U.symm y)) = T₂ (U (U.symm y)) := DFunLike.congr_fun hU (U.symm y)
  change U.symm (T₂ y) = T₁ (U.symm y)
  rw [U.apply_symm_apply] at hy; rw [← hy, U.symm_apply_apply]

/-- Unitary equivalence is reflexive. -/
@[refl]
theorem AreUnitarilyEquivalent.refl (T : H₁ →L[ℂ] H₁) : T.AreUnitarilyEquivalent T :=
  ⟨LinearIsometryEquiv.refl ℂ H₁, by ext x; simp⟩

/-- Unitary equivalence is symmetric. -/
@[symm]
theorem AreUnitarilyEquivalent.symm {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (h : T₁.AreUnitarilyEquivalent T₂) : T₂.AreUnitarilyEquivalent T₁ := by
  obtain ⟨U, hU⟩ := h; exact ⟨U.symm, intertwine_symm U hU⟩

/-- Unitary equivalence is transitive. -/
@[trans]
theorem AreUnitarilyEquivalent.trans {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    {T₃ : H₃ →L[ℂ] H₃} (h₁₂ : T₁.AreUnitarilyEquivalent T₂)
    (h₂₃ : T₂.AreUnitarilyEquivalent T₃) : T₁.AreUnitarilyEquivalent T₃ := by
  obtain ⟨U₁, hU₁⟩ := h₁₂; obtain ⟨U₂, hU₂⟩ := h₂₃
  refine ⟨U₁.trans U₂, ?_⟩
  ext x
  have hx₁ : U₁ (T₁ x) = T₂ (U₁ x) := DFunLike.congr_fun hU₁ x
  have hx₂ : U₂ (T₂ (U₁ x)) = T₃ (U₂ (U₁ x)) := DFunLike.congr_fun hU₂ (U₁ x)
  change U₂ (U₁ (T₁ x)) = T₃ (U₂ (U₁ x)); rw [hx₁, hx₂]

private lemma adjoint_linearIsometryEquiv_coe [CompleteSpace H₁] [CompleteSpace H₂]
    (U : H₁ ≃ₗᵢ[ℂ] H₂) : (U : H₁ →L[ℂ] H₂)† = (U.symm : H₂ →L[ℂ] H₁) := by
  refine ((eq_adjoint_iff _ _).mpr fun y x ↦ ?_).symm
  change ⟪U.symm y, x⟫_ℂ = ⟪y, U x⟫_ℂ; rw [← U.inner_map_map, U.apply_symm_apply]

private lemma areUnitarilyEquivalent_adjoint [CompleteSpace H₁] [CompleteSpace H₂]
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} (h : T₁.AreUnitarilyEquivalent T₂) :
    (T₁†).AreUnitarilyEquivalent (T₂†) := by
  obtain ⟨U, hU⟩ := h
  have hadj := congrArg ContinuousLinearMap.adjoint hU
  rw [adjoint_comp, adjoint_comp, adjoint_linearIsometryEquiv_coe] at hadj
  exact ⟨U, by simpa only [LinearIsometryEquiv.symm_symm] using intertwine_symm U.symm hadj.symm⟩

/-- On complete complex Hilbert spaces, `T₁†` and `T₂†` are unitarily equivalent if and only if
`T₁` and `T₂` are unitarily equivalent. -/
theorem areUnitarilyEquivalent_adjoint_iff [CompleteSpace H₁] [CompleteSpace H₂]
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} :
    (T₁†).AreUnitarilyEquivalent (T₂†) ↔ T₁.AreUnitarilyEquivalent T₂ :=
  ⟨fun h ↦ by simpa only [adjoint_adjoint] using areUnitarilyEquivalent_adjoint h,
    areUnitarilyEquivalent_adjoint⟩

/-- Unitary equivalence preserves membership in the Cowen–Douglas class `B_n(Ω)`. -/
theorem AreUnitarilyEquivalent.isCowenDouglas_iff {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (h : T₁.AreUnitarilyEquivalent T₂) {n : ℕ} {Ω : Set ℂ} :
    IsCowenDouglas n Ω T₁ ↔ IsCowenDouglas n Ω T₂ := by
  obtain ⟨U, hU⟩ := h
  have hconj : (U : H₁ →L[ℂ] H₂) ∘L T₁ ∘L (U.symm : H₂ →L[ℂ] H₁) = T₂ := by
    ext y
    have hy : U (T₁ (U.symm y)) = T₂ (U (U.symm y)) := DFunLike.congr_fun hU (U.symm y)
    rw [U.apply_symm_apply] at hy
    exact hy
  rw [← hconj, isCowenDouglas_unitary_conj_iff]

end UnitaryEquivalence

end ContinuousLinearMap

/-! ### Wirtinger logarithmic Laplacians and Hilbert-space norm-squared calculus -/

namespace Complex

section PlanarWirtingerLogLaplacian

/-- Bridge identifying the mixed planar Wirtinger derivative `∂_ω ∂_{\bar ω} u(ω)` of a `C²`
real-valued function `u : ℂ → ℝ` with the Levi-form diagonal `TauCeti.leviForm u ω 1 1`. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm
    {u : ℂ → ℝ} {ω : ℂ} (hu : ContDiffAt ℝ 2 u ω) :
    planarWirtingerDeriv (planarWirtingerDerivBar (fun z ↦ (u z : ℂ))) ω =
      TauCeti.leviForm u ω 1 1 := by
  rw [planarWirtingerDeriv_apply, planarWirtingerDerivBar_def]
  exact TauCeti.wirtingerDeriv_conjWirtingerDeriv_eq_leviForm hu 1 1

/-- For a `C²` real-valued function `u : ℂ → ℝ`, the mixed planar Wirtinger derivative
`∂_ω ∂_{\bar ω} u(ω)` has vanishing imaginary part. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_im
    {u : ℂ → ℝ} {ω : ℂ} (hu : ContDiffAt ℝ 2 u ω) :
    (planarWirtingerDeriv (planarWirtingerDerivBar (fun z ↦ (u z : ℂ))) ω).im = 0 := by
  rw [planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu,
    TauCeti.leviForm_apply_self hu, ofReal_im]

/-- A `C²` real-valued function `u : ℂ → ℝ` has real mixed planar Wirtinger derivative:
`∂_ω ∂_{\bar ω} u(ω) = ((∂_ω ∂_{\bar ω} u(ω)).re : ℂ)`. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_re
    {u : ℂ → ℝ} {ω : ℂ} (hu : ContDiffAt ℝ 2 u ω) :
    planarWirtingerDeriv (planarWirtingerDerivBar (fun z ↦ (u z : ℂ))) ω =
      ((planarWirtingerDeriv (planarWirtingerDerivBar (fun z ↦ (u z : ℂ))) ω).re : ℂ) := by
  apply Complex.ext
  · simp
  · simp [planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_im hu]

/-- Conjugation chain rule for the mixed planar Wirtinger derivative of a `C²` real function:
`∂_ω ∂_{\bar ω} (u(\bar ω)) = (∂_z ∂_{\bar z} u)(\bar ω)`. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_comp_conj
    {u : ℂ → ℝ} {ω : ℂ} (hu : ContDiffAt ℝ 2 u (starRingEnd ℂ ω)) :
    planarWirtingerDeriv
        (planarWirtingerDerivBar (fun z ↦ (u (starRingEnd ℂ z) : ℂ))) ω =
      planarWirtingerDeriv
        (planarWirtingerDerivBar (fun z ↦ (u z : ℂ))) (starRingEnd ℂ ω) := by
  let C : ℂ →L[ℝ] ℂ := conjCLE.toContinuousLinearMap
  have hC : ContDiffAt ℝ 2 C ω := C.contDiff.contDiffAt
  have hu' : ContDiffAt ℝ 2 u (C ω) := hu
  have huC : ContDiffAt ℝ 2 (u ∘ C) ω := hu'.comp ω hC
  have hfC : ∀ z, fderiv ℝ C z = C := fun _ ↦ C.fderiv
  have hfC2 : fderiv ℝ (fderiv ℝ C) ω = 0 := by rw [funext hfC]; exact fderiv_const_apply C
  rw [show (fun z : ℂ ↦ (u (starRingEnd ℂ z) : ℂ)) = fun z ↦ ((u ∘ C) z : ℂ) from rfl,
    planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm huC,
    planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hu,
    TauCeti.leviForm_apply_self huC, TauCeti.leviForm_apply_self hu]
  congr 2
  rw [TauCeti.hessianQuadraticForm_apply, TauCeti.hessianQuadraticForm_apply,
    TauCeti.hessianQuadraticForm_apply, TauCeti.hessianQuadraticForm_apply,
    TauCeti.fderiv_fderiv_comp_apply hu' hC, TauCeti.fderiv_fderiv_comp_apply hu' hC]
  simp only [hfC, hfC2, zero_apply, map_zero, add_zero]
  have h1 : C 1 = 1 := by simp [C]
  have hI : C (I • (1 : ℂ)) = -(I • (1 : ℂ)) := by simp [C, smul_eq_mul]
  change (fderiv ℝ (fderiv ℝ u) (C ω)) (C 1) (C 1) +
      (fderiv ℝ (fderiv ℝ u) (C ω)) (C (I • 1)) (C (I • 1)) =
    (fderiv ℝ (fderiv ℝ u) (C ω)) 1 1 + (fderiv ℝ (fderiv ℝ u) (C ω)) (I • 1) (I • 1)
  rw [h1, hI]; simp only [map_neg, neg_apply, neg_neg]

end PlanarWirtingerLogLaplacian
end Complex

section WirtingerLogLaplacianHelpers

private lemma leviForm_norm_sq_apply_self {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (x u : H) :
    TauCeti.leviForm (fun v : H ↦ ‖v‖ ^ 2) x u u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have hcd : ContDiffAt ℝ 2 (fun v : H ↦ ‖v‖ ^ 2) x := (contDiff_norm_sq ℝ (E := H)).contDiffAt
  have hf2 : fderiv ℝ (fderiv ℝ (fun v : H ↦ ‖v‖ ^ 2)) x = 2 • innerSL ℝ (E := H) := by
    rw [fderiv_norm_sq (F := H)]; exact (2 • innerSL ℝ (E := H)).fderiv
  have hu1 : ((innerSL ℝ (E := H)) u) u = ‖u‖ ^ 2 := real_inner_self_eq_norm_sq u
  have hu2 : ((innerSL ℝ (E := H)) (Complex.I • u)) (Complex.I • u) = ‖u‖ ^ 2 :=
    (real_inner_self_eq_norm_sq (Complex.I • u)).trans (by rw [norm_smul, Complex.norm_I, one_mul])
  rw [TauCeti.leviForm_apply_self hcd]
  congr 1
  simp only [TauCeti.hessianQuadraticForm_apply, hf2, smul_apply, hu1, hu2, nsmul_eq_mul]
  ring

private lemma leviForm_norm_sq_comp_apply_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {γ : ℂ → H} {ω : ℂ}
    (hγC : ContDiffAt ℂ 2 γ ω) :
    TauCeti.leviForm (fun z ↦ ‖γ z‖ ^ 2) ω 1 1 = ((‖deriv γ ω‖ ^ 2 : ℝ) : ℂ) := by
  change TauCeti.leviForm ((fun v : H ↦ ‖v‖ ^ 2) ∘ γ) ω 1 1 = _
  rw [TauCeti.leviForm_comp_apply (contDiff_norm_sq ℂ).contDiffAt hγC 1 1,
    fderiv_apply_one_eq_deriv, leviForm_norm_sq_apply_self]

private lemma extendRCLike_fderiv_norm_sq_comp_apply_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {γ : ℂ → H} {ω : ℂ}
    (hγ : DifferentiableAt ℂ γ ω) :
    StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ (fun z ↦ ‖γ z‖ ^ 2) ω) 1 =
      2 * ⟪γ ω, deriv γ ω⟫_ℂ := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.complexToReal
  have hfR : HasFDerivAt γ ((fderiv ℂ γ ω).restrictScalars ℝ) ω :=
    hγ.hasFDerivAt.restrictScalars ℝ
  have hns : fderiv ℝ (fun z ↦ ‖γ z‖ ^ 2) ω =
      2 • (innerSL ℝ (γ ω)).comp ((fderiv ℂ γ ω).restrictScalars ℝ) := hfR.norm_sq.fderiv
  have hd1 : fderiv ℂ γ ω 1 = deriv γ ω := fderiv_apply_one_eq_deriv
  have hdI : fderiv ℂ γ ω ((RCLike.I : ℂ) • (1 : ℂ)) = Complex.I • deriv γ ω := by
    rw [map_smul, hd1, RCLike.I_to_complex]
  rw [StrongDual.extendRCLike_apply, hns]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', hd1, hdI, nsmul_eq_mul]
  change (((2 : ℕ) * (⟪γ ω, deriv γ ω⟫_ℂ).re : ℝ) : ℂ) -
      (RCLike.I : ℂ) * (((2 : ℕ) * (⟪γ ω, Complex.I • deriv γ ω⟫_ℂ).re : ℝ) : ℂ) =
    2 * ⟪γ ω, deriv γ ω⟫_ℂ
  rw [inner_smul_right, RCLike.I_to_complex]
  apply Complex.ext <;> simp

private lemma planarWirtingerDeriv_planarWirtingerDerivBar_log_ofReal {f : ℂ → ℝ} {ω : ℂ}
    (hf : ContDiffAt ℝ 2 f ω) (hpos : 0 < f ω) :
    Complex.planarWirtingerDeriv
        (Complex.planarWirtingerDerivBar (fun z ↦ (Real.log (f z) : ℂ))) ω =
      (f ω : ℂ)⁻¹ * TauCeti.leviForm f ω 1 1 -
        ((f ω : ℂ) ^ 2)⁻¹ * ((4 : ℂ)⁻¹ *
          ((‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f ω) 1‖ ^ 2 : ℝ) : ℂ)) := by
  have hlog : ContDiffAt ℝ 2 Real.log (f ω) := Real.contDiffAt_log.mpr hpos.ne'
  have hlogf : ContDiffAt ℝ 2 (fun z ↦ Real.log (f z)) ω := hlog.comp ω hf
  have hd1 : deriv Real.log (f ω) = (f ω)⁻¹ := Real.deriv_log (f ω)
  have hd2 : iteratedDeriv 2 Real.log (f ω) = -((f ω) ^ 2)⁻¹ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, Real.deriv_log', deriv_inv]
  rw [Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hlogf]
  change TauCeti.leviForm (Real.log ∘ f) ω 1 1 = _
  rw [TauCeti.leviForm_scalar_comp_apply hlog hf 1 1, hd1, hd2,
    mul_comm (conj _) _, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_inv, Complex.ofReal_neg, Complex.ofReal_inv, Complex.ofReal_pow,
    neg_mul, ← sub_eq_add_neg]

private lemma leviForm_const_one_apply_one (ω : ℂ) :
    TauCeti.leviForm (fun _ : ℂ ↦ (1 : ℝ)) ω 1 1 = 0 := by
  have hre : (fun _ : ℂ ↦ (1 : ℝ)) = fun _ : ℂ ↦ ((1 : ℂ)).re := by ext; simp
  rw [hre, TauCeti.leviForm_re_eq_zero contDiffAt_const]; simp

end WirtingerLogLaplacianHelpers

namespace Complex

section PlanarWirtingerHolomorphicLog

/-- Mixed planar Wirtinger derivative of `log (1 + ‖φ z‖ ^ 2)` for a function `φ` holomorphic on
an open neighborhood `U` of `ω`:
`∂_ω ∂_{\bar ω} log(1 + ‖φ(ω)‖²) = ‖φ'(ω)‖² / (1 + ‖φ(ω)‖²)²`. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_log_one_add_norm_sq
    {U : Set ℂ} {φ : ℂ → ℂ} {ω : ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hω : ω ∈ U) :
    planarWirtingerDeriv
        (planarWirtingerDerivBar (fun z ↦ (Real.log (1 + ‖φ z‖ ^ 2) : ℂ))) ω =
      ((‖deriv φ ω‖ ^ 2 / (1 + ‖φ ω‖ ^ 2) ^ 2 : ℝ) : ℂ) := by
  have hφC : ContDiffAt ℂ 2 φ ω := (hφ.contDiffOn hU).contDiffAt (hU.mem_nhds hω)
  have hφd : DifferentiableAt ℂ φ ω := hφ.differentiableAt (hU.mem_nhds hω)
  let g : ℂ → ℝ := fun z ↦ ‖φ z‖ ^ 2
  let f : ℂ → ℝ := (fun _ : ℂ ↦ (1 : ℝ)) + g
  have hg : ContDiffAt ℝ 2 g ω := (hφC.restrict_scalars ℝ).norm_sq ℂ
  have hc : ContDiffAt ℝ 2 (fun _ : ℂ ↦ (1 : ℝ)) ω := contDiffAt_const
  have hf : ContDiffAt ℝ 2 f ω := hc.add hg
  have hpos : 0 < f ω := by change 0 < 1 + ‖φ ω‖ ^ 2; positivity
  have hLf : TauCeti.leviForm f ω 1 1 = ((‖deriv φ ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [TauCeti.leviForm_add hc hg, LinearMap.add_apply, LinearMap.add_apply,
      leviForm_const_one_apply_one, leviForm_norm_sq_comp_apply_one hφC, zero_add]
  have hdf : fderiv ℝ f ω = fderiv ℝ g ω := fderiv_const_add 1
  have hext : ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f ω) 1‖ ^ 2 =
      4 * (‖φ ω‖ ^ 2 * ‖deriv φ ω‖ ^ 2) := by
    rw [hdf, extendRCLike_fderiv_norm_sq_comp_apply_one hφd, norm_mul, RCLike.norm_ofNat,
      RCLike.inner_apply, norm_mul, Complex.norm_conj]
    ring
  have hden : ((1 + ‖φ ω‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [show (fun z : ℂ ↦ (Real.log (1 + ‖φ z‖ ^ 2) : ℂ)) = fun z ↦ (Real.log (f z) : ℂ) from rfl,
    planarWirtingerDeriv_planarWirtingerDerivBar_log_ofReal hf hpos, hLf, hext]
  change ((1 + ‖φ ω‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖deriv φ ω‖ ^ 2 : ℝ) : ℂ) -
      (((1 + ‖φ ω‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ *
        ((4 : ℂ)⁻¹ * ((4 * (‖φ ω‖ ^ 2 * ‖deriv φ ω‖ ^ 2) : ℝ) : ℂ)) = _
  push_cast
  field_simp [hden]
  ring

/-- Mixed planar Wirtinger derivative of `log (1 - ‖φ z‖ ^ 2)` for a function `φ` holomorphic on
an open neighborhood `U` of `ω` with `‖φ ω‖ < 1`:
`∂_ω ∂_{\bar ω} log(1 - ‖φ(ω)‖²) = -‖φ'(ω)‖² / (1 - ‖φ(ω)‖²)²`. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_log_one_sub_norm_sq
    {U : Set ℂ} {φ : ℂ → ℂ} {ω : ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hω : ω ∈ U) (hbound : ‖φ ω‖ < 1) :
    planarWirtingerDeriv
        (planarWirtingerDerivBar (fun z ↦ (Real.log (1 - ‖φ z‖ ^ 2) : ℂ))) ω =
      ((-(‖deriv φ ω‖ ^ 2 / (1 - ‖φ ω‖ ^ 2) ^ 2) : ℝ) : ℂ) := by
  have hφC : ContDiffAt ℂ 2 φ ω := (hφ.contDiffOn hU).contDiffAt (hU.mem_nhds hω)
  have hφd : DifferentiableAt ℂ φ ω := hφ.differentiableAt (hU.mem_nhds hω)
  let g : ℂ → ℝ := fun z ↦ ‖φ z‖ ^ 2
  let f : ℂ → ℝ := (fun _ : ℂ ↦ (1 : ℝ)) + -g
  have hg : ContDiffAt ℝ 2 g ω := (hφC.restrict_scalars ℝ).norm_sq ℂ
  have hng : ContDiffAt ℝ 2 (-g) ω := hg.neg
  have hc : ContDiffAt ℝ 2 (fun _ : ℂ ↦ (1 : ℝ)) ω := contDiffAt_const
  have hf : ContDiffAt ℝ 2 f ω := hc.add hng
  have hpos' : 0 < 1 - ‖φ ω‖ ^ 2 := by nlinarith [norm_nonneg (φ ω)]
  have hpos : 0 < f ω := by simpa [f, g, sub_eq_add_neg] using hpos'
  have hLf : TauCeti.leviForm f ω 1 1 = -((‖deriv φ ω‖ ^ 2 : ℝ) : ℂ) := by
    rw [TauCeti.leviForm_add hc hng, TauCeti.leviForm_neg,
      LinearMap.add_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.neg_apply,
      leviForm_const_one_apply_one, leviForm_norm_sq_comp_apply_one hφC, zero_add]
  have hdf : fderiv ℝ f ω = -fderiv ℝ g ω := (fderiv_const_add 1).trans fderiv_neg
  have hext : ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f ω) 1‖ ^ 2 =
      4 * (‖φ ω‖ ^ 2 * ‖deriv φ ω‖ ^ 2) := by
    have hneg : StrongDual.extendRCLike (𝕜 := ℂ) (-fderiv ℝ g ω) 1 =
        -StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g ω) 1 := by
      simp [StrongDual.extendRCLike_apply]
      ring
    rw [hdf, hneg, norm_neg, extendRCLike_fderiv_norm_sq_comp_apply_one hφd,
      norm_mul, RCLike.norm_ofNat, RCLike.inner_apply, norm_mul, Complex.norm_conj]
    ring
  have hden : ((1 - ‖φ ω‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos'.ne'
  have hfeq : (fun z : ℂ ↦ (Real.log (1 - ‖φ z‖ ^ 2) : ℂ)) = fun z ↦ (Real.log (f z) : ℂ) := by
    ext z; simp [f, g, sub_eq_add_neg]
  rw [hfeq, planarWirtingerDeriv_planarWirtingerDerivBar_log_ofReal hf hpos, hLf, hext]
  have hfω : f ω = 1 - ‖φ ω‖ ^ 2 := by simp [f, g, sub_eq_add_neg]
  rw [hfω]
  push_cast
  field_simp [hden]
  ring

/-- For a function `φ` holomorphic on an open set `U` and nonvanishing at `ω ∈ U`, `log (‖φ z‖ ^ 2)`
is harmonic at `ω`: `∂_ω ∂_{\bar ω} log(‖φ(ω)‖²) = 0`. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_log_norm_sq_eq_zero
    {U : Set ℂ} {φ : ℂ → ℂ} {ω : ℂ}
    (hU : IsOpen U) (hφ : DifferentiableOn ℂ φ U) (hω : ω ∈ U) (hne : φ ω ≠ 0) :
    planarWirtingerDeriv
        (planarWirtingerDerivBar (fun z ↦ (Real.log (‖φ z‖ ^ 2) : ℂ))) ω = 0 := by
  have hφC : ContDiffAt ℂ 2 φ ω := (hφ.contDiffOn hU).contDiffAt (hU.mem_nhds hω)
  have hφd : DifferentiableAt ℂ φ ω := hφ.differentiableAt (hU.mem_nhds hω)
  let g : ℂ → ℝ := fun z ↦ ‖φ z‖ ^ 2
  have hg : ContDiffAt ℝ 2 g ω := (hφC.restrict_scalars ℝ).norm_sq ℂ
  have hpos : 0 < g ω := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hext : ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ g ω) 1‖ ^ 2 =
      4 * (‖φ ω‖ ^ 2 * ‖deriv φ ω‖ ^ 2) := by
    rw [extendRCLike_fderiv_norm_sq_comp_apply_one hφd, norm_mul, RCLike.norm_ofNat,
      RCLike.inner_apply, norm_mul, Complex.norm_conj]
    ring
  have hden : ((‖φ ω‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [show (fun z : ℂ ↦ (Real.log (‖φ z‖ ^ 2) : ℂ)) = fun z ↦ (Real.log (g z) : ℂ) from rfl,
    planarWirtingerDeriv_planarWirtingerDerivBar_log_ofReal hg hpos,
    leviForm_norm_sq_comp_apply_one hφC, hext]
  change ((‖φ ω‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖deriv φ ω‖ ^ 2 : ℝ) : ℂ) -
      (((‖φ ω‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ *
        ((4 : ℂ)⁻¹ * ((4 * (‖φ ω‖ ^ 2 * ‖deriv φ ω‖ ^ 2) : ℝ) : ℂ)) = 0
  push_cast
  field_simp [hden]
  ring

end PlanarWirtingerHolomorphicLog

end Complex

namespace ContinuousLinearMap

open PaperLib.ContinuousLinearMap

/-! ### Holomorphic eigensections and rank-one Cowen–Douglas curvature -/

section HolomorphicEigensectionBasic

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]

/-- A map `γ : ℂ → H` is a *holomorphic eigensection* of `T : H →L[ℂ] H` on `U : Set ℂ` if `U` is
open, `γ` is complex differentiable on `U`, and at every `ω ∈ U`, `γ ω ≠ 0` and `ℂ ∙ γ ω` equals
`ker (T - ω • 1)`. -/
def IsHolomorphicEigensection (T : H →L[ℂ] H) (U : Set ℂ) (γ : ℂ → H) : Prop :=
  IsOpen U ∧ DifferentiableOn ℂ γ U ∧
  ∀ ω ∈ U, γ ω ≠ 0 ∧
    (ℂ ∙ γ ω) = LinearMap.ker ((T - ω • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)

theorem isHolomorphicEigensection_def (T : H →L[ℂ] H) (U : Set ℂ) (γ : ℂ → H) :
    T.IsHolomorphicEigensection U γ =
      (IsOpen U ∧ DifferentiableOn ℂ γ U ∧
        ∀ ω ∈ U, γ ω ≠ 0 ∧
          (ℂ ∙ γ ω) = LinearMap.ker ((T - ω • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) := rfl

@[simp, grind =]
theorem isHolomorphicEigensection_iff {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H} :
    T.IsHolomorphicEigensection U γ ↔
      IsOpen U ∧ DifferentiableOn ℂ γ U ∧
      ∀ ω ∈ U, γ ω ≠ 0 ∧
        (ℂ ∙ γ ω) = LinearMap.ker ((T - ω • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) := Iff.rfl

theorem IsHolomorphicEigensection.isOpen {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicEigensection U γ) : IsOpen U := hγ.1

theorem IsHolomorphicEigensection.differentiableOn {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicEigensection U γ) : DifferentiableOn ℂ γ U := hγ.2.1

theorem IsHolomorphicEigensection.ne_zero {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicEigensection U γ) {ω : ℂ} (hω : ω ∈ U) : γ ω ≠ 0 := (hγ.2.2 ω hω).1

theorem IsHolomorphicEigensection.span_eq_ker {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicEigensection U γ) {ω : ℂ} (hω : ω ∈ U) :
    (ℂ ∙ γ ω) = LinearMap.ker ((T - ω • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) := (hγ.2.2 ω hω).2

theorem IsHolomorphicEigensection.mem_ker {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicEigensection U γ) {ω : ℂ} (hω : ω ∈ U) :
    γ ω ∈ LinearMap.ker ((T - ω • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) := by
  rw [← hγ.span_eq_ker hω]; exact Submodule.mem_span_singleton_self (γ ω)

theorem IsHolomorphicEigensection.apply_eq_smul {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicEigensection U γ) {ω : ℂ} (hω : ω ∈ U) : T (γ ω) = ω • γ ω := by
  have h0 : (T - ω • (1 : H →L[ℂ] H)) (γ ω) = 0 := hγ.mem_ker hω
  simpa only [sub_apply, smul_apply, one_apply_eq_self, sub_eq_zero] using h0

/-- Restricting a holomorphic eigensection to an open subset preserves
`IsHolomorphicEigensection`. -/
theorem IsHolomorphicEigensection.mono {T : H →L[ℂ] H} {U V : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicEigensection U γ) (hV : IsOpen V) (hVU : V ⊆ U) :
    T.IsHolomorphicEigensection V γ :=
  ⟨hV, hγ.differentiableOn.mono hVU, fun ω hω ↦ hγ.2.2 ω (hVU hω)⟩

/-- Scaling a holomorphic eigensection by a nonvanishing holomorphic scalar function produces
another holomorphic eigensection on the same open set. -/
theorem IsHolomorphicEigensection.smul {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H} {φ : ℂ → ℂ}
    (hγ : T.IsHolomorphicEigensection U γ) (hφ : DifferentiableOn ℂ φ U)
    (hne : ∀ ω ∈ U, φ ω ≠ 0) :
    T.IsHolomorphicEigensection U (fun z ↦ φ z • γ z) := by
  refine ⟨hγ.isOpen, hφ.smul hγ.differentiableOn, fun ω hω ↦ ⟨?_, ?_⟩⟩
  · exact smul_ne_zero (hne ω hω) (hγ.ne_zero hω)
  · rw [← hγ.span_eq_ker hω]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 (φ ω) (hne ω hω)) _

/-- Transporting a holomorphic eigensection across an intertwining linear isometric equivalence
produces a holomorphic eigensection of the target operator. -/
theorem IsHolomorphicEigensection.map_linearIsometryEquiv
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂} (U_op : H₁ ≃ₗᵢ[ℂ] H₂)
    (hU_op : (U_op : H₁ →L[ℂ] H₂) ∘L T₁ = T₂ ∘L (U_op : H₁ →L[ℂ] H₂))
    {W : Set ℂ} {γ : ℂ → H₁} (hγ : T₁.IsHolomorphicEigensection W γ) :
    T₂.IsHolomorphicEigensection W (fun z ↦ U_op (γ z)) := by
  refine ⟨hγ.isOpen,
    (U_op : H₁ →L[ℂ] H₂).differentiable.comp_differentiableOn hγ.differentiableOn,
    fun ω hω ↦ ⟨?_, ?_⟩⟩
  · intro h0
    exact hγ.ne_zero hω (U_op.injective (h0.trans (map_zero U_op).symm))
  · ext y
    rw [Submodule.mem_span_singleton, LinearMap.mem_ker]
    have hconj : (T₂ - ω • (1 : H₂ →L[ℂ] H₂)) y =
        U_op ((T₁ - ω • (1 : H₁ →L[ℂ] H₁)) (U_op.symm y)) := by
      have hy : U_op (T₁ (U_op.symm y)) = T₂ (U_op (U_op.symm y)) :=
        DFunLike.congr_fun hU_op (U_op.symm y)
      rw [U_op.apply_symm_apply] at hy
      simp [sub_apply, ← hy]
    change (∃ a : ℂ, a • U_op (γ ω) = y) ↔ (T₂ - ω • (1 : H₂ →L[ℂ] H₂)) y = 0
    rw [hconj]
    constructor
    · rintro ⟨a, rfl⟩
      rw [← map_smul U_op a (γ ω), U_op.symm_apply_apply]
      have hmem : a • γ ω ∈ LinearMap.ker ((T₁ - ω • (1 : H₁ →L[ℂ] H₁)) : H₁ →ₗ[ℂ] H₁) := by
        rw [← hγ.span_eq_ker hω]
        exact Submodule.mem_span_singleton.mpr ⟨a, rfl⟩
      rw [show (T₁ - ω • (1 : H₁ →L[ℂ] H₁)) (a • γ ω) = 0 from hmem, map_zero]
    · intro hy0
      have hmem : U_op.symm y ∈ LinearMap.ker ((T₁ - ω • (1 : H₁ →L[ℂ] H₁)) : H₁ →ₗ[ℂ] H₁) :=
        U_op.injective (hy0.trans (map_zero U_op).symm)
      rw [← hγ.span_eq_ker hω, Submodule.mem_span_singleton] at hmem
      obtain ⟨a, ha⟩ := hmem
      exact ⟨a, by rw [← map_smul U_op a (γ ω), ha, U_op.apply_symm_apply]⟩

/-- Given two holomorphic eigensections `γ₁` on `U₁` and `γ₂` on `U₂` of `T` and any point
`ω₀ ∈ U₁ ∩ U₂`, there exist an open neighborhood `V ⊆ U₁ ∩ U₂` of `ω₀` (where
`⟪γ₁ ω₀, γ₁ z⟫_ℂ ≠ 0`) and a nonvanishing holomorphic scalar function `φ` on `V` such that
`γ₂ z = φ z • γ₁ z` on `V`. -/
theorem IsHolomorphicEigensection.exists_holomorphic_smul_nhds
    {T : H →L[ℂ] H} {U₁ U₂ : Set ℂ} {γ₁ γ₂ : ℂ → H}
    (h₁ : T.IsHolomorphicEigensection U₁ γ₁) (h₂ : T.IsHolomorphicEigensection U₂ γ₂)
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ U₁ ∩ U₂) :
    ∃ (V : Set ℂ) (φ : ℂ → ℂ),
      IsOpen V ∧ ω₀ ∈ V ∧ V ⊆ U₁ ∩ U₂ ∧
      DifferentiableOn ℂ φ V ∧
      ∀ z ∈ V, φ z ≠ 0 ∧ γ₂ z = φ z • γ₁ z := by
  let L : H →L[ℂ] ℂ := innerSL ℂ (γ₁ ω₀)
  have hL₁ : DifferentiableOn ℂ (fun z ↦ L (γ₁ z)) (U₁ ∩ U₂) :=
    (L.differentiable.comp_differentiableOn h₁.differentiableOn).mono Set.inter_subset_left
  have hL₂ : DifferentiableOn ℂ (fun z ↦ L (γ₂ z)) (U₁ ∩ U₂) :=
    (L.differentiable.comp_differentiableOn h₂.differentiableOn).mono Set.inter_subset_right
  let V : Set ℂ := (U₁ ∩ U₂) ∩ (fun z ↦ L (γ₁ z)) ⁻¹' ({0}ᶜ : Set ℂ)
  have hV_open : IsOpen V :=
    hL₁.continuousOn.isOpen_inter_preimage (h₁.isOpen.inter h₂.isOpen) isOpen_compl_singleton
  have hω₀V : ω₀ ∈ V := ⟨hω₀, inner_self_ne_zero.mpr (h₁.ne_zero hω₀.1)⟩
  let φ : ℂ → ℂ := fun z ↦ L (γ₂ z) / L (γ₁ z)
  have hφ_diff : DifferentiableOn ℂ φ V :=
    (hL₂.mono Set.inter_subset_left).div (hL₁.mono Set.inter_subset_left) fun z hz ↦ hz.2
  refine ⟨V, φ, hV_open, hω₀V, Set.inter_subset_left, hφ_diff, fun z hz ↦ ?_⟩
  have hspan : γ₂ z ∈ (ℂ ∙ γ₁ z) := by
    rw [h₁.span_eq_ker hz.1.1, ← h₂.span_eq_ker hz.1.2]
    exact Submodule.mem_span_singleton_self (γ₂ z)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
  have hc_eq : c = φ z := by
    have hLc : L (c • γ₁ z) = L (γ₂ z) := congrArg L hc
    rw [map_smul, smul_eq_mul] at hLc
    exact eq_div_of_mul_eq hz.2 hLc
  have hsmul : γ₂ z = φ z • γ₁ z := by rw [← hc_eq, hc]
  exact ⟨fun h0 ↦ h₂.ne_zero hz.1.2 (by rwa [h0, zero_smul] at hsmul), hsmul⟩

/-- Global holomorphic transition between any two holomorphic eigensections `γ₁` on `U₁` and `γ₂`
on `U₂`: there exists a nonvanishing holomorphic function `φ : ℂ → ℂ` on `U₁ ∩ U₂` such that
`γ₂ z = φ z • γ₁ z` for all `z ∈ U₁ ∩ U₂`. -/
theorem IsHolomorphicEigensection.exists_holomorphic_smul
    {T : H →L[ℂ] H} {U₁ U₂ : Set ℂ} {γ₁ γ₂ : ℂ → H}
    (h₁ : T.IsHolomorphicEigensection U₁ γ₁) (h₂ : T.IsHolomorphicEigensection U₂ γ₂) :
    ∃ φ : ℂ → ℂ,
      DifferentiableOn ℂ φ (U₁ ∩ U₂) ∧
      ∀ z ∈ U₁ ∩ U₂, φ z ≠ 0 ∧ γ₂ z = φ z • γ₁ z := by
  let φ : ℂ → ℂ := fun z ↦ ⟪γ₁ z, γ₂ z⟫_ℂ / ⟪γ₁ z, γ₁ z⟫_ℂ
  have hpoint : ∀ z ∈ U₁ ∩ U₂, φ z ≠ 0 ∧ γ₂ z = φ z • γ₁ z := by
    intro z hz
    have hspan : γ₂ z ∈ (ℂ ∙ γ₁ z) := by
      rw [h₁.span_eq_ker hz.1, ← h₂.span_eq_ker hz.2]
      exact Submodule.mem_span_singleton_self (γ₂ z)
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
    have hden : ⟪γ₁ z, γ₁ z⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (h₁.ne_zero hz.1)
    have hcφ : c = φ z := by
      dsimp only [φ]
      rw [← hc, inner_smul_right, mul_div_cancel_right₀ _ hden]
    have hsmul : γ₂ z = φ z • γ₁ z := by rw [← hcφ, hc]
    exact ⟨fun h0 ↦ h₂.ne_zero hz.2 (by rwa [h0, zero_smul] at hsmul), hsmul⟩
  refine ⟨φ, fun ω₀ hω₀ ↦ ?_, hpoint⟩
  obtain ⟨V, ψ, hV_open, hω₀V, hVU, hψ_diff, hψ_eq⟩ :=
    h₁.exists_holomorphic_smul_nhds h₂ hω₀
  have heq : ψ =ᶠ[𝓝 ω₀] φ := by
    filter_upwards [hV_open.mem_nhds hω₀V] with z hz
    have heq_vec : ψ z • γ₁ z = φ z • γ₁ z :=
      (hψ_eq z hz).2.symm.trans (hpoint z (hVU hz)).2
    have hsub : (ψ z - φ z) • γ₁ z = 0 := by rw [sub_smul, sub_eq_zero]; exact heq_vec
    exact sub_eq_zero.mp
      ((smul_eq_zero.mp hsub).resolve_right (h₁.ne_zero (hVU hz).1))
  exact ((hψ_diff.differentiableAt (hV_open.mem_nhds hω₀V)).congr_of_eventuallyEq
    heq.symm).differentiableWithinAt

/-- The rank-one Cowen–Douglas curvature `𝓚_T(ω)` of `T : H →L[ℂ] H` at `ω ∈ ℂ`, defined as
`-(∂_ω ∂_{\bar ω} log ‖γ(ω)‖²).re` for any local holomorphic eigensection `γ` of `T` defined on an
open neighborhood of `ω`, and `0` when no such local holomorphic eigensection exists. -/
noncomputable def cowenDouglasCurvature (T : H →L[ℂ] H) (ω : ℂ) : ℝ := by
  classical exact
    if h : ∃ (U : Set ℂ) (γ : ℂ → H), ω ∈ U ∧ T.IsHolomorphicEigensection U γ then
      -(Complex.planarWirtingerDeriv
          (Complex.planarWirtingerDerivBar
            (fun z ↦ (Real.log (‖h.choose_spec.choose z‖ ^ 2) : ℂ))) ω).re
    else 0

theorem cowenDouglasCurvature_def (T : H →L[ℂ] H) (ω : ℂ) :
    T.cowenDouglasCurvature ω = by
      classical exact
        if h : ∃ (U : Set ℂ) (γ : ℂ → H), ω ∈ U ∧ T.IsHolomorphicEigensection U γ then
          -(Complex.planarWirtingerDeriv
              (Complex.planarWirtingerDerivBar
                (fun z ↦ (Real.log (‖h.choose_spec.choose z‖ ^ 2) : ℂ))) ω).re
        else 0 := rfl

end HolomorphicEigensectionBasic

section CompleteHilbertCurvature

variable {H H₁ H₂ : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- Mixed planar Wirtinger derivative of `log (‖γ z‖ ^ 2)` for a holomorphic map `γ : ℂ → H` into
a complete complex Hilbert space `H` at a point `ω ∈ U` where `γ ω ≠ 0`:
`∂_ω ∂_{\bar ω} log ‖γ(ω)‖² = (‖γ(ω)‖² ‖γ'(ω)‖² - ‖⟪γ(ω), γ'(ω)⟫_ℂ‖²) / ‖γ(ω)‖⁴`. -/
theorem planarWirtingerDeriv_planarWirtingerDerivBar_log_norm_sq_hilbert
    {U : Set ℂ} {γ : ℂ → H} {ω : ℂ}
    (hU : IsOpen U) (hγ : DifferentiableOn ℂ γ U) (hω : ω ∈ U) (hne : γ ω ≠ 0) :
    Complex.planarWirtingerDeriv
        (Complex.planarWirtingerDerivBar (fun z ↦ (Real.log (‖γ z‖ ^ 2) : ℂ))) ω =
      (((‖γ ω‖ ^ 2 * ‖deriv γ ω‖ ^ 2 - ‖⟪γ ω, deriv γ ω⟫_ℂ‖ ^ 2) / ‖γ ω‖ ^ 4 : ℝ) : ℂ) := by
  have hγC : ContDiffAt ℂ 2 γ ω := (hγ.contDiffOn hU).contDiffAt (hU.mem_nhds hω)
  have hγd : DifferentiableAt ℂ γ ω := hγ.differentiableAt (hU.mem_nhds hω)
  let f : ℂ → ℝ := fun z ↦ ‖γ z‖ ^ 2
  have hf : ContDiffAt ℝ 2 f ω := (hγC.restrict_scalars ℝ).norm_sq ℂ
  have hpos : 0 < f ω := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hext : ‖StrongDual.extendRCLike (𝕜 := ℂ) (fderiv ℝ f ω) 1‖ ^ 2 =
      4 * ‖⟪γ ω, deriv γ ω⟫_ℂ‖ ^ 2 := by
    rw [extendRCLike_fderiv_norm_sq_comp_apply_one hγd, norm_mul, RCLike.norm_ofNat]
    ring
  have hden : ((‖γ ω‖ : ℂ)) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hne
  rw [show (fun z : ℂ ↦ (Real.log (‖γ z‖ ^ 2) : ℂ)) = fun z ↦ (Real.log (f z) : ℂ) from rfl,
    planarWirtingerDeriv_planarWirtingerDerivBar_log_ofReal hf hpos,
    leviForm_norm_sq_comp_apply_one hγC, hext]
  change ((‖γ ω‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖deriv γ ω‖ ^ 2 : ℝ) : ℂ) -
      (((‖γ ω‖ ^ 2 : ℝ) : ℂ) ^ 2)⁻¹ * ((4 : ℂ)⁻¹ * ((4 * ‖⟪γ ω, deriv γ ω⟫_ℂ‖ ^ 2 : ℝ) : ℂ)) = _
  push_cast
  field_simp [hden]

/-- Local Neumann power-series construction of a holomorphic eigensection for `T ∈ B_1(Ω)` around
any `ω₀ ∈ Ω`: with `R₀ = canonicalRightInverse (T - ω₀ • 1)` and a unit vector `e₀` spanning
`ker (T - ω₀ • 1)`, the series `γ ω = ∑' k : ℕ, (ω - ω₀) ^ k • ((R₀ ^ k) e₀)` defines an analytic
holomorphic eigensection on a ball `Metric.ball ω₀ r ⊆ Ω` (`0 < r`) with `⟪e₀, γ ω⟫_ℂ = 1`. -/
theorem IsCowenDouglas.exists_hasFPowerSeriesOnBall_eigensection
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {T : H →L[ℂ] H} (hT : IsCowenDouglas 1 Ω T)
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Ω) :
    ∃ (e₀ : H) (r : ℝ≥0),
      0 < r ∧ ‖e₀‖ = 1 ∧
      LinearMap.ker ((T - ω₀ • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) = ℂ ∙ e₀ ∧
      Metric.ball ω₀ (r : ℝ) ⊆ Ω ∧
      HasFPowerSeriesOnBall
        (fun ω ↦ ∑' k : ℕ,
          (ω - ω₀) ^ k • ((canonicalRightInverse (T - ω₀ • (1 : H →L[ℂ] H)) ^ k) e₀))
        (fun k ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin k)
          ((canonicalRightInverse (T - ω₀ • (1 : H →L[ℂ] H)) ^ k) e₀))
        ω₀ r ∧
      T.IsHolomorphicEigensection (Metric.ball ω₀ (r : ℝ))
        (fun ω ↦ ∑' k : ℕ,
          (ω - ω₀) ^ k • ((canonicalRightInverse (T - ω₀ • (1 : H →L[ℂ] H)) ^ k) e₀)) ∧
      ∀ ω ∈ Metric.ball ω₀ (r : ℝ),
        ⟪e₀, ∑' k : ℕ,
          (ω - ω₀) ^ k • ((canonicalRightInverse (T - ω₀ • (1 : H →L[ℂ] H)) ^ k) e₀)⟫_ℂ = 1 := by
  set A₀ : H →L[ℂ] H := T - ω₀ • (1 : H →L[ℂ] H)
  set R₀ : H →L[ℂ] H := canonicalRightInverse A₀
  have hsurj : LinearMap.range (A₀ : H →ₗ[ℂ] H) = ⊤ := hT.range_sub_smul_eq_top hω₀
  have hrank : Module.rank ℂ (LinearMap.ker (A₀ : H →ₗ[ℂ] H)) = 1 := by
    have hr := hT.rank_ker_eq hω₀
    rw [Nat.cast_one] at hr
    exact hr
  obtain ⟨e₀, he₀_norm, hker₀⟩ := exists_unit_span_of_rank_eq_one hrank
  obtain ⟨hA₀R₀, horth⟩ := isStandardRightInverse_iff.mp
    ((isStandardRightInverse_iff_eq_canonicalRightInverse hsurj).mpr rfl)
  have he₀_ker : A₀ e₀ = 0 := by
    change e₀ ∈ LinearMap.ker (A₀ : H →ₗ[ℂ] H)
    rw [hker₀]
    exact Submodule.mem_span_singleton_self e₀
  have he₀_orth : ∀ x : H, ⟪e₀, R₀ x⟫_ℂ = 0 := fun x ↦
    (Submodule.mem_orthogonal _ _).mp (horth x) e₀
      (hker₀ ▸ Submodule.mem_span_singleton_self e₀)
  obtain ⟨δ₁, hδ₁_pos, hball_sub⟩ := Metric.isOpen_iff.mp hΩ ω₀ hω₀
  set ρ : ℝ := min (δ₁ / 2) ((‖R₀‖ + 1)⁻¹ / 2)
  have hρ_pos : 0 < ρ := lt_min (half_pos hδ₁_pos) (half_pos (inv_pos.mpr (by positivity)))
  let r : ℝ≥0 := ⟨ρ, hρ_pos.le⟩
  have hr_pos : 0 < r := hρ_pos
  have hr_sub : Metric.ball ω₀ (r : ℝ) ⊆ Ω :=
    Set.Subset.trans (Metric.ball_subset_ball
      ((min_le_left _ _).trans (half_le_self hδ₁_pos.le))) hball_sub
  have hrR₀ : (r : ℝ) * ‖R₀‖ < 1 := by
    have hpos_den : 0 < ‖R₀‖ + 1 := by positivity
    calc (r : ℝ) * ‖R₀‖ ≤ ((‖R₀‖ + 1)⁻¹ / 2) * ‖R₀‖ :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg R₀)
      _ < ((‖R₀‖ + 1)⁻¹ / 2) * (‖R₀‖ + 1) :=
          mul_lt_mul_of_pos_left (by linarith) (half_pos (inv_pos.mpr hpos_den))
      _ = 1 / 2 := by field_simp [hpos_den.ne']
      _ < 1 := by norm_num
  let p : FormalMultilinearSeries ℂ ℂ H :=
    fun k ↦ ContinuousMultilinearMap.mkPiRing ℂ (Fin k) ((R₀ ^ k) e₀)
  let γ : ℂ → H := fun ω ↦ ∑' k : ℕ, (ω - ω₀) ^ k • ((R₀ ^ k) e₀)
  have hp_norm_le : ∀ k : ℕ, ‖p k‖ ≤ ‖R₀‖ ^ k := by
    intro k
    rw [ContinuousMultilinearMap.norm_mkPiRing]
    induction k with
    | zero => simp [he₀_norm]
    | succ m ih =>
      have hpow : (R₀ ^ (m + 1)) e₀ = R₀ ((R₀ ^ m) e₀) := by rw [pow_succ']; rfl
      rw [hpow, pow_succ']
      exact (R₀.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg R₀))
  have hrad : (r : ℝ≥0∞) ≤ p.radius := by
    refine p.le_radius_of_bound 1 fun k ↦ ?_
    calc ‖p k‖ * (r : ℝ) ^ k ≤ ‖R₀‖ ^ k * (r : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (hp_norm_le k) (pow_nonneg r.coe_nonneg k)
      _ = ((r : ℝ) * ‖R₀‖) ^ k := by rw [← mul_pow, mul_comm]
      _ ≤ 1 := pow_le_one₀ (mul_nonneg r.coe_nonneg (norm_nonneg R₀)) hrR₀.le
  have hsum_ball : ∀ w : ℂ, ‖w‖ < (r : ℝ) →
      Summable (fun k : ℕ ↦ w ^ k • ((R₀ ^ k) e₀)) := by
    intro w hw
    have hwR : ‖w‖ * ‖R₀‖ < 1 :=
      (mul_le_mul_of_nonneg_right hw.le (norm_nonneg R₀)).trans_lt hrR₀
    refine Summable.of_norm_bounded
      (summable_geometric_of_lt_one (mul_nonneg (norm_nonneg w) (norm_nonneg R₀)) hwR) fun k ↦ ?_
    rw [norm_smul, norm_pow]
    calc ‖w‖ ^ k * ‖(R₀ ^ k) e₀‖ ≤ ‖w‖ ^ k * ‖R₀‖ ^ k :=
          mul_le_mul_of_nonneg_left
            (by simpa [p, ContinuousMultilinearMap.norm_mkPiRing] using hp_norm_le k)
            (pow_nonneg (norm_nonneg w) k)
      _ = (‖w‖ * ‖R₀‖) ^ k := (mul_pow _ _ _).symm
  have hfpower : HasFPowerSeriesOnBall γ p ω₀ r :=
    { r_le := hrad
      r_pos := ENNReal.coe_pos.mpr hr_pos
      hasSum := fun {w} hw ↦ by
        rw [Metric.mem_eball, edist_zero_right, eNorm_lt_coe] at hw
        have hs := (hsum_ball w hw).hasSum
        dsimp only [γ]
        rw [add_sub_cancel_left]
        exact hs.congr_fun fun k ↦ by simp [p, ContinuousMultilinearMap.mkPiRing_apply] }
  have hinner_one : ∀ ω ∈ Metric.ball ω₀ (r : ℝ), ⟪e₀, γ ω⟫_ℂ = 1 := by
    intro ω hω
    have hw' : ‖ω - ω₀‖ < (r : ℝ) := by simpa only [Metric.mem_ball, dist_eq_norm] using hω
    have hs := ((hsum_ball (ω - ω₀) hw').hasSum).map (innerSL ℂ e₀) (innerSL ℂ e₀).continuous
    have htsum := hs.tsum_eq
    rw [tsum_eq_single 0] at htsum
    · simpa [he₀_norm] using htsum.symm
    · intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [Function.comp_apply, innerSL_apply_apply, inner_smul_right]
      have hpow : (R₀ ^ (m + 1)) e₀ = R₀ ((R₀ ^ m) e₀) := by rw [pow_succ']; rfl
      rw [hpow, he₀_orth, mul_zero]
  have heig : T.IsHolomorphicEigensection (Metric.ball ω₀ (r : ℝ)) γ := by
    have hdiff : DifferentiableOn ℂ γ (Metric.ball ω₀ (r : ℝ)) := by
      have han := hfpower.analyticOnNhd
      rw [Metric.eball_coe] at han
      exact han.differentiableOn
    refine ⟨Metric.isOpen_ball, hdiff, fun ω hω ↦ ?_⟩
    have hne0 : γ ω ≠ 0 := fun h0 ↦ by
      have h1 := hinner_one ω hω
      rw [h0, inner_zero_right] at h1
      exact zero_ne_one h1
    refine ⟨hne0, ?_⟩
    have hw' : ‖ω - ω₀‖ < (r : ℝ) := by simpa only [Metric.mem_ball, dist_eq_norm] using hω
    have hs_orig := (hsum_ball (ω - ω₀) hw').hasSum
    have hs_shift := (hasSum_nat_add_iff' 1).mpr (hs_orig.map A₀ A₀.continuous)
    simp only [Finset.sum_range_one, Function.comp_apply, pow_zero, one_smul, one_apply_eq_self,
      he₀_ker, sub_zero] at hs_shift
    have hs_eq : (fun m : ℕ ↦ A₀ ((ω - ω₀) ^ (m + 1) • ((R₀ ^ (m + 1)) e₀))) =
        fun m : ℕ ↦ (ω - ω₀) • ((ω - ω₀) ^ m • ((R₀ ^ m) e₀)) := by
      ext m
      have hpow : (R₀ ^ (m + 1)) e₀ = R₀ ((R₀ ^ m) e₀) := by rw [pow_succ']; rfl
      have hARm : A₀ (R₀ ((R₀ ^ m) e₀)) = (R₀ ^ m) e₀ := by
        simpa only [comp_apply, one_apply_eq_self] using DFunLike.congr_fun hA₀R₀ ((R₀ ^ m) e₀)
      rw [map_smul, hpow, hARm, pow_succ', mul_smul]
    rw [hs_eq] at hs_shift
    have hA₀_γ : A₀ (γ ω) = (ω - ω₀) • γ ω := hs_shift.unique (hs_orig.const_smul (ω - ω₀))
    have hmem_ker : γ ω ∈ LinearMap.ker ((T - ω • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H) := by
      rw [LinearMap.mem_ker]
      have hsplit : T - ω • (1 : H →L[ℂ] H) = A₀ - (ω - ω₀) • (1 : H →L[ℂ] H) := by
        ext x; simp [A₀, sub_smul]
      change (T - ω • (1 : H →L[ℂ] H)) (γ ω) = 0
      rw [hsplit, sub_apply, hA₀_γ, smul_apply, one_apply_eq_self, sub_self]
    have hωΩ : ω ∈ Ω := hr_sub hω
    have _ : FiniteDimensional ℂ (LinearMap.ker ((T - ω • (1 : H →L[ℂ] H)) : H →ₗ[ℂ] H)) :=
      hT.finiteDimensional_ker hωΩ
    exact Submodule.eq_of_le_of_finrank_eq
      ((Submodule.span_singleton_le_iff_mem _ _).mpr hmem_ker)
      (by rw [finrank_span_singleton hne0, hT.finrank_ker_eq hωΩ])
  exact ⟨e₀, r, hr_pos, he₀_norm, hker₀, hr_sub, hfpower, heig, hinner_one⟩

/-- Around every point `ω₀ ∈ Ω` of an open set `Ω` with `T ∈ B_1(Ω)`, there exists an open ball
`Metric.ball ω₀ r ⊆ Ω` (`0 < r`) carrying a holomorphic eigensection of `T`. -/
theorem IsCowenDouglas.exists_isHolomorphicEigensection_nhds
    {Ω : Set ℂ} (hΩ : IsOpen Ω) {T : H →L[ℂ] H} (hT : IsCowenDouglas 1 Ω T)
    {ω₀ : ℂ} (hω₀ : ω₀ ∈ Ω) :
    ∃ (r : ℝ) (γ : ℂ → H), 0 < r ∧ Metric.ball ω₀ r ⊆ Ω ∧
      T.IsHolomorphicEigensection (Metric.ball ω₀ r) γ := by
  obtain ⟨_, r, hr_pos, _, _, hr_sub, _, heig, _⟩ :=
    IsCowenDouglas.exists_hasFPowerSeriesOnBall_eigensection hΩ hT hω₀
  exact ⟨(r : ℝ), _, NNReal.coe_pos.mpr hr_pos, hr_sub, heig⟩

/-- Independence from the choice of eigensection: for any open set `U`, any `ω ∈ U`, and any
holomorphic eigensection `γ` of `T` on `U`, the Cowen–Douglas curvature equals
`-(∂_ω ∂_{\bar ω} log ‖γ(ω)‖²).re`. -/
theorem cowenDouglasCurvature_eq_of_isHolomorphicEigensection
    {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicEigensection U γ) {ω : ℂ} (hω : ω ∈ U) :
    T.cowenDouglasCurvature ω =
      -(Complex.planarWirtingerDeriv
          (Complex.planarWirtingerDerivBar
            (fun z ↦ (Real.log (‖γ z‖ ^ 2) : ℂ))) ω).re := by
  classical
  have hex : ∃ (U' : Set ℂ) (γ' : ℂ → H), ω ∈ U' ∧ T.IsHolomorphicEigensection U' γ' :=
    ⟨U, γ, hω, hγ⟩
  rw [cowenDouglasCurvature_def, dite_eq_left hex]
  set U₀ : Set ℂ := hex.choose
  set γ₀ : ℂ → H := hex.choose_spec.choose
  have hspec : ω ∈ U₀ ∧ T.IsHolomorphicEigensection U₀ γ₀ := hex.choose_spec.choose_spec
  obtain ⟨hω₀, hγ₀⟩ := hspec
  obtain ⟨V, φ, hV_open, hωV, hVU, hφ_diff, hφ_eq⟩ :=
    hγ.exists_holomorphic_smul_nhds hγ₀ ⟨hω, hω₀⟩
  have hev : (fun z ↦ Real.log (‖γ₀ z‖ ^ 2)) =ᶠ[𝓝 ω]
      ((fun z ↦ Real.log (‖φ z‖ ^ 2)) + fun z ↦ Real.log (‖γ z‖ ^ 2)) := by
    filter_upwards [hV_open.mem_nhds hωV] with z hz
    have hφz : φ z ≠ 0 := (hφ_eq z hz).1
    have hγz : γ z ≠ 0 := hγ.ne_zero (hVU hz).1
    rw [Pi.add_apply, (hφ_eq z hz).2, norm_smul, mul_pow,
      Real.log_mul (pow_ne_zero 2 (norm_ne_zero_iff.mpr hφz))
        (pow_ne_zero 2 (norm_ne_zero_iff.mpr hγz))]
  have hcd_φ : ContDiffAt ℝ 2 (fun z ↦ Real.log (‖φ z‖ ^ 2)) ω := by
    have hφC : ContDiffAt ℂ 2 φ ω := (hφ_diff.contDiffOn hV_open).contDiffAt (hV_open.mem_nhds hωV)
    have hpos : ‖φ ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hφ_eq ω hωV).1)
    exact (Real.contDiffAt_log.mpr hpos).comp ω ((hφC.restrict_scalars ℝ).norm_sq ℂ)
  have hcd_γ : ContDiffAt ℝ 2 (fun z ↦ Real.log (‖γ z‖ ^ 2)) ω := by
    have hγC : ContDiffAt ℂ 2 γ ω :=
      (hγ.differentiableOn.contDiffOn hγ.isOpen).contDiffAt (hγ.isOpen.mem_nhds hω)
    have hpos : ‖γ ω‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr (hγ.ne_zero hω))
    exact (Real.contDiffAt_log.mpr hpos).comp ω ((hγC.restrict_scalars ℝ).norm_sq ℂ)
  have hcd_γ₀ : ContDiffAt ℝ 2 (fun z ↦ Real.log (‖γ₀ z‖ ^ 2)) ω :=
    (hcd_φ.add hcd_γ).congr_of_eventuallyEq hev
  have hφ_zero : TauCeti.leviForm (fun z ↦ Real.log (‖φ z‖ ^ 2)) ω 1 1 = 0 := by
    rw [← Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hcd_φ]
    exact Complex.planarWirtingerDeriv_planarWirtingerDerivBar_log_norm_sq_eq_zero
      hV_open hφ_diff hωV (hφ_eq ω hωV).1
  congr 2
  rw [Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hcd_γ₀,
    Complex.planarWirtingerDeriv_planarWirtingerDerivBar_ofReal_eq_leviForm hcd_γ,
    TauCeti.leviForm_congr_of_eventuallyEq hev, TauCeti.leviForm_add hcd_φ hcd_γ,
    LinearMap.add_apply, LinearMap.add_apply, hφ_zero, zero_add]

/-- Explicit Hermitian quotient formula for the Cowen–Douglas curvature along any holomorphic
eigensection `γ` on `U` at `ω ∈ U`:
`𝓚_T(ω) = -(‖γ(ω)‖² ‖γ'(ω)‖² - ‖⟪γ(ω), γ'(ω)⟫_ℂ‖²) / ‖γ(ω)‖⁴`. -/
theorem cowenDouglasCurvature_eq_quotient_of_isHolomorphicEigensection
    {T : H →L[ℂ] H} {U : Set ℂ} {γ : ℂ → H}
    (hγ : T.IsHolomorphicEigensection U γ) {ω : ℂ} (hω : ω ∈ U) :
    T.cowenDouglasCurvature ω =
      -(‖γ ω‖ ^ 2 * ‖deriv γ ω‖ ^ 2 - ‖⟪γ ω, deriv γ ω⟫_ℂ‖ ^ 2) / ‖γ ω‖ ^ 4 := by
  rw [cowenDouglasCurvature_eq_of_isHolomorphicEigensection hγ hω,
    planarWirtingerDeriv_planarWirtingerDerivBar_log_norm_sq_hilbert
      hγ.isOpen hγ.differentiableOn hω (hγ.ne_zero hω),
    Complex.ofReal_re, neg_div]

/-- The rank-one Cowen–Douglas curvature is everywhere nonpositive (`𝓚_T(ω) ≤ 0`). -/
theorem cowenDouglasCurvature_nonpos (T : H →L[ℂ] H) (ω : ℂ) :
    T.cowenDouglasCurvature ω ≤ 0 := by
  classical
  by_cases hex : ∃ (U : Set ℂ) (γ : ℂ → H), ω ∈ U ∧ T.IsHolomorphicEigensection U γ
  · obtain ⟨U, γ, hω, hγ⟩ := hex
    rw [cowenDouglasCurvature_eq_quotient_of_isHolomorphicEigensection hγ hω]
    have hle : ‖⟪γ ω, deriv γ ω⟫_ℂ‖ ≤ ‖γ ω‖ * ‖deriv γ ω‖ :=
      norm_inner_le_norm (γ ω) (deriv γ ω)
    have hcs : ‖⟪γ ω, deriv γ ω⟫_ℂ‖ ^ 2 ≤ ‖γ ω‖ ^ 2 * ‖deriv γ ω‖ ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hle 2
      rwa [mul_pow] at h1
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sub_nonneg.mpr hcs))
      (pow_nonneg (norm_nonneg _) 4)
  · rw [cowenDouglasCurvature_def, dite_eq_right hex]

/-- Unitary equivalence preserves the Cowen–Douglas curvature everywhere. -/
theorem AreUnitarilyEquivalent.cowenDouglasCurvature_eq
    {T₁ : H₁ →L[ℂ] H₁} {T₂ : H₂ →L[ℂ] H₂}
    (h : T₁.AreUnitarilyEquivalent T₂) (ω : ℂ) :
    T₁.cowenDouglasCurvature ω = T₂.cowenDouglasCurvature ω := by
  classical
  obtain ⟨U_op, hU_op⟩ := h
  by_cases hex₁ : ∃ (U : Set ℂ) (γ : ℂ → H₁), ω ∈ U ∧ T₁.IsHolomorphicEigensection U γ
  · obtain ⟨U, γ, hω, hγ⟩ := hex₁
    have hγ₂ : T₂.IsHolomorphicEigensection U (fun z ↦ U_op (γ z)) :=
      hγ.map_linearIsometryEquiv U_op hU_op
    rw [cowenDouglasCurvature_eq_of_isHolomorphicEigensection hγ hω,
      cowenDouglasCurvature_eq_of_isHolomorphicEigensection hγ₂ hω]
    simp only [LinearIsometryEquiv.norm_map]
  · have hex₂ : ¬ ∃ (U : Set ℂ) (γ : ℂ → H₂), ω ∈ U ∧ T₂.IsHolomorphicEigensection U γ := by
      rintro ⟨U, γ, hω, hγ⟩
      exact hex₁ ⟨U, fun z ↦ U_op.symm (γ z), hω,
        hγ.map_linearIsometryEquiv U_op.symm (intertwine_symm U_op hU_op)⟩
    rw [cowenDouglasCurvature_def, dite_eq_right hex₁,
      cowenDouglasCurvature_def, dite_eq_right hex₂]

end CompleteHilbertCurvature

end ContinuousLinearMap

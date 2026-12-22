/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Fredholm.CalkinAlgebra
public import PaperLib.Analysis.Fredholm.EssentialSpectrum
public import PaperLib.Analysis.Spectral.TaylorSpectrum

import PaperLib.Analysis.CStarAlgebra.PureState
import Mathlib.Analysis.CStarAlgebra.CStarMatrix
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Analysis.Normed.Operator.Fredholm.Open
import TauCeti.Analysis.Fredholm.Adjoint
import TauCeti.Analysis.Fredholm.Basic
import TauCeti.Analysis.Fredholm.ClosedRange
import TauCeti.Analysis.Fredholm.CompactPerturbation
import TauCeti.Analysis.Fredholm.Prod
import TauCeti.Analysis.InnerProductSpace.Amplification
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness

/-!
# Essential Taylor Spectrum and Multivariable Fredholm Theory

Curto's essential Taylor spectrum $\sigma_e(T) \subseteq \mathbb{C}^d$ for finite tuples of
bounded linear operators on complex Hilbert spaces, built on
`PaperLib.Analysis.Spectral.TaylorSpectrum` and `PaperLib.Analysis.Fredholm.CalkinAlgebra`
under standard Lean axioms:

* `ContinuousLinearMap.essentialTaylorSpectrum`,
  `ContinuousLinearMap.mem_essentialTaylorSpectrum_iff`: essential Taylor spectrum via Fredholmness
  of Vasilescu's Koszul operator $\alpha_{T - \mu I}$.
* `ContinuousLinearMap.isFredholm_vasilescuOp_iff_finiteDimensional_cohomology`: Vasilescu–Curto
  characterization equating Fredholmness of $\alpha_T$ with closed range of $\delta_T$ and
  finite-dimensional total Koszul cohomology $\ker \delta_T / \mathrm{ran}\,\delta_T$.
* `ContinuousLinearMap.essentialTaylorSpectrum_subset_taylorSpectrum`,
  `ContinuousLinearMap.isClosed_essentialTaylorSpectrum`,
  `ContinuousLinearMap.isBounded_essentialTaylorSpectrum`,
  `ContinuousLinearMap.isCompact_essentialTaylorSpectrum`,
  `ContinuousLinearMap.essentialTaylorSpectrum_fin_one`: topological properties and single-operator
  compatibility with `essentialSpectrum ℂ (T 0)`.
* `ContinuousLinearMap.taylorSpectrum_comp_calkinStarAlgHom_eq_essentialTaylorSpectrum`: Curto's
  multivariable Atkinson theorem identifying $\sigma_e(T)$ with $\sigma(\pi(q(T)))$ for every
  faithful unital $\star$-representation $\pi$ of the Calkin algebra $\mathcal{Q}(H)$.
* `ContinuousLinearMap.nonempty_essentialTaylorSpectrum`,
  `ContinuousLinearMap.essentialTaylorSpectrum_eq_empty_of_finiteDimensional`,
  `ContinuousLinearMap.essentialTaylorSpectrum_add_of_isCompactOperator`: nonemptiness in infinite
  dimensions, vanishing in finite dimensions, and compact-perturbation invariance.

## References

* Sameer Chavan, Md. Ramiz Reza, Shanola S. Sequeira, *Sum of self-commutators of commuting
  operators*, arXiv:2609.19287 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function Metric Set Submodule Topology
open scoped ENNReal InnerProductSpace NNReal

namespace ContinuousLinearMap

section EssentialTaylorSpectrum

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private noncomputable def piLpSingleCLM {ι : Type*} [DecidableEq ι] (i : ι) :
    H →L[ℂ] PiLp 2 (fun _ : ι ↦ H) :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : ι ↦ H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι ↦ H) i

omit [CompleteSpace H] in
@[simp]
private lemma piLpSingleCLM_ofLp {ι : Type*} [DecidableEq ι] (i j : ι) (x : H) :
    (piLpSingleCLM i x).ofLp j = if j = i then x else 0 := by
  simp [piLpSingleCLM]

private lemma ker_adjoint_eq_orthogonal_range {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (A : E →L[ℂ] F) :
    LinearMap.ker A.adjoint.toLinearMap = (LinearMap.range A.toLinearMap)ᗮ := by
  ext y
  simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_orthogonal]
  refine ⟨fun hy u ⟨x, hx⟩ ↦ ?_, fun hy ↦ ext_inner_left ℂ fun x ↦ ?_⟩
  · subst hx
    change ⟪A x, y⟫_ℂ = 0
    rw [← ContinuousLinearMap.adjoint_inner_right, hy, inner_zero_right]
  · rw [ContinuousLinearMap.adjoint_inner_right, inner_zero_right]
    exact hy (A x) ⟨x, rfl⟩

/-- **Essential Taylor Spectrum** $\sigma_e(T) \subseteq \mathbb{C}^d$ of an operator tuple $T$ on a
complex Hilbert space $H$, defined via Fredholmness of Vasilescu's self-adjoint Koszul operator
$\alpha_{T - \mu I}$ (R. E. Curto, 1981). -/
def essentialTaylorSpectrum {d : ℕ} (T : Fin d → H →L[ℂ] H) : Set (Fin d → ℂ) :=
  {μ : Fin d → ℂ | ¬ (vasilescuOp (fun j ↦ T j - μ j • 1)).IsFredholm}

/-- Definition unfolding for `essentialTaylorSpectrum`. -/
theorem essentialTaylorSpectrum_def {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    essentialTaylorSpectrum T =
      {μ : Fin d → ℂ | ¬ (vasilescuOp (fun j ↦ T j - μ j • 1)).IsFredholm} := by rfl

@[simp, grind =]
theorem mem_essentialTaylorSpectrum_iff {d : ℕ} {T : Fin d → H →L[ℂ] H} {μ : Fin d → ℂ} :
    μ ∈ essentialTaylorSpectrum T ↔ ¬ (vasilescuOp (fun j ↦ T j - μ j • 1)).IsFredholm := by rfl

/-- **Vasilescu–Curto Fredholm Characterization** (R. E. Curto, 1981): for a commuting tuple $T$,
Vasilescu's self-adjoint Koszul operator $\alpha_T = \delta_T + \delta_T^*$ is Fredholm if and only
if the Koszul differential $\delta_T$ has closed range and finite-dimensional total cohomology
$\ker \delta_T / \mathrm{ran}\,\delta_T$. -/
theorem isFredholm_vasilescuOp_iff_finiteDimensional_cohomology {d : ℕ}
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k)) :
    (vasilescuOp T).IsFredholm ↔
      IsClosed (LinearMap.range (koszulDiff T).toLinearMap : Set (KoszulSpace d H)) ∧
      FiniteDimensional ℂ
        (LinearMap.ker (koszulDiff T).toLinearMap ⧸
          Submodule.comap (LinearMap.ker (koszulDiff T).toLinearMap).subtype
            (LinearMap.range (koszulDiff T).toLinearMap)) := by
  let δ := koszulDiff T
  let α := vasilescuOp T
  let K : Submodule ℂ (KoszulSpace d H) := LinearMap.ker δ.toLinearMap
  let R : Submodule ℂ (KoszulSpace d H) := LinearMap.range δ.toLinearMap
  have hα_eq : ∀ x, α x = δ x + δ.adjoint x := fun x ↦ by
    change vasilescuOp T x = _; rw [vasilescuOp_def, add_apply]
  have hsq : δ * δ = 0 := koszulDiff_sq_eq_zero hT
  have hRK : R ≤ K := by rintro _ ⟨x, rfl⟩; exact DFunLike.congr_fun hsq x
  have hK_closed : IsClosed (K : Set (KoszulSpace d H)) := δ.isClosed_ker
  have hker_α : LinearMap.ker α.toLinearMap = K ⊓ Rᗮ := by
    ext x
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_inf,
      ← ker_adjoint_eq_orthogonal_range]
    refine ⟨fun hx ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hx0 : δ x + δ.adjoint x = 0 := by rw [← hα_eq]; exact hx
      have hortho : ⟪δ x, δ.adjoint x⟫_ℂ = 0 := by
        rw [ContinuousLinearMap.adjoint_inner_right,
          show δ (δ x) = 0 from DFunLike.congr_fun hsq x, inner_zero_left]
      have hnorm : ‖δ x‖ ^ 2 + ‖δ.adjoint x‖ ^ 2 = 0 := by
        have h0 : ⟪δ x + δ.adjoint x, δ x + δ.adjoint x⟫_ℂ = 0 := by rw [hx0, inner_zero_left]
        rw [inner_add_left, inner_add_right, inner_add_right, hortho,
          show ⟪δ.adjoint x, δ x⟫_ℂ = 0 by rw [← inner_conj_symm, hortho, map_zero],
          add_zero, zero_add, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h0
        have h0' : (((‖δ x‖ ^ 2 + ‖δ.adjoint x‖ ^ 2 : ℝ) : ℂ)) = 0 := by simpa using h0
        exact Complex.ofReal_eq_zero.mp h0'
      have h1 : δ x = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖δ x‖, sq_nonneg ‖δ.adjoint x‖])
      have h2 : δ.adjoint x = 0 :=
        norm_eq_zero.mp (by nlinarith [sq_nonneg ‖δ x‖, sq_nonneg ‖δ.adjoint x‖])
      exact ⟨h1, h2⟩
    · have h1' : δ x = 0 := h1
      have h2' : δ.adjoint x = 0 := h2
      rw [hα_eq, h1', h2', add_zero]
  constructor
  · intro hα
    have hα_closed : IsClosed (LinearMap.range α.toLinearMap : Set (KoszulSpace d H)) :=
      hα.isClosed_range
    have hR_closed : IsClosed (R : Set (KoszulSpace d H)) := by
      have hR_eq : (R : Set (KoszulSpace d H)) =
          (K : Set (KoszulSpace d H)) ∩
            (LinearMap.range α.toLinearMap : Set (KoszulSpace d H)) := by
        ext y; simp only [SetLike.mem_coe, Set.mem_inter_iff]
        refine ⟨fun ⟨x, hx⟩ ↦ ⟨hRK ⟨x, hx⟩, ?_⟩, fun ⟨hyK, ⟨x, hx⟩⟩ ↦ ?_⟩
        · have : K.HasOrthogonalProjection :=
            Submodule.hasOrthogonalProjection_iff_isClosed.mpr hK_closed
          let x₂ := x - K.starProjection x
          have hδx₂ : δ x₂ = y := by
            rw [show x₂ = x - K.starProjection x from rfl, map_sub,
              show δ (K.starProjection x) = 0 from K.starProjection_apply_mem x, sub_zero]; exact hx
          have hadjx₂ : δ.adjoint x₂ = 0 := by
            have hx₂K : x₂ ∈ Kᗮ := Submodule.sub_starProjection_mem_orthogonal x
            have hx₂_ker : x₂ ∈ LinearMap.ker δ.adjoint.toLinearMap :=
              (ker_adjoint_eq_orthogonal_range δ).symm ▸ Submodule.orthogonal_le hRK hx₂K
            exact hx₂_ker
          exact ⟨x₂, by change α x₂ = y; rw [hα_eq, hδx₂, hadjx₂, add_zero]⟩
        · have hδy : δ (δ x + δ.adjoint x) = 0 := by
            rw [← hα_eq, show α x = y from hx]; exact hyK
          rw [map_add, show δ (δ x) = 0 from DFunLike.congr_fun hsq x, zero_add] at hδy
          have hadjx : δ.adjoint x = 0 := by
            rw [← inner_self_eq_zero (𝕜 := ℂ), ← ContinuousLinearMap.adjoint_inner_left,
              ContinuousLinearMap.adjoint_adjoint, hδy, inner_zero_left]
          exact ⟨x, by change δ x = y; rw [← zero_add (δ x), add_comm, ← hadjx, ← hα_eq]; exact hx⟩
      rw [hR_eq]; exact hK_closed.inter hα_closed
    have : R.HasOrthogonalProjection :=
      Submodule.hasOrthogonalProjection_iff_isClosed.mpr hR_closed
    have hfd_ker : FiniteDimensional ℂ (LinearMap.ker α.toLinearMap) := hα.finite_ker
    have hsurj : Function.Surjective
        (fun x : LinearMap.ker α.toLinearMap ↦
          Submodule.Quotient.mk (p := Submodule.comap K.subtype R)
            (⟨x.val, (show x.val ∈ K ⊓ Rᗮ from hker_α ▸ x.property).1⟩ : K)) := by
      intro q
      obtain ⟨⟨y, hyK⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      let z := y - R.starProjection y
      have hzR : z ∈ Rᗮ := Submodule.sub_starProjection_mem_orthogonal y
      have hzK : z ∈ K := K.sub_mem hyK (hRK (R.starProjection_apply_mem y))
      refine ⟨⟨z, show z ∈ LinearMap.ker α.toLinearMap from hker_α.symm ▸ ⟨hzK, hzR⟩⟩, ?_⟩
      rw [Submodule.Quotient.eq]
      change z - y ∈ R
      have : z - y = -R.starProjection y := by simp [z]
      rw [this]; exact R.neg_mem (R.starProjection_apply_mem y)
    let f_lin : LinearMap.ker α.toLinearMap →ₗ[ℂ]
        (K ⧸ Submodule.comap K.subtype R) :=
      (Submodule.comap K.subtype R).mkQ.comp
        ((LinearMap.ker α.toLinearMap).inclusion (hker_α.le.trans inf_le_left))
    exact ⟨hR_closed, Module.Finite.of_surjective f_lin hsurj⟩
  · rintro ⟨hR_closed, hcoh⟩
    have : R.HasOrthogonalProjection :=
      Submodule.hasOrthogonalProjection_iff_isClosed.mpr hR_closed
    have : K.HasOrthogonalProjection :=
      Submodule.hasOrthogonalProjection_iff_isClosed.mpr hK_closed
    let f_lin : LinearMap.ker α.toLinearMap →ₗ[ℂ] (K ⧸ Submodule.comap K.subtype R) :=
      (Submodule.comap K.subtype R).mkQ.comp
        ((LinearMap.ker α.toLinearMap).inclusion (hker_α.le.trans inf_le_left))
    have hinj : Function.Injective f_lin := by
      rw [injective_iff_map_eq_zero]
      rintro ⟨x, hx⟩ h0
      rw [hker_α] at hx
      have hxR : x ∈ R := by
        simpa [f_lin, Submodule.Quotient.mk_eq_zero] using h0
      have hbot : x ∈ R ⊓ Rᗮ := ⟨hxR, hx.2⟩
      rw [Submodule.inf_orthogonal_eq_bot, Submodule.mem_bot] at hbot
      exact Subtype.ext hbot
    have hfd_ker : FiniteDimensional ℂ (LinearMap.ker α.toLinearMap) :=
      FiniteDimensional.of_injective f_lin hinj
    have hran_adj : LinearMap.range δ.adjoint.toLinearMap = Kᗮ :=
      ContinuousLinearMap.range_adjoint_eq_orthogonal_ker_of_isClosed_range δ hR_closed
    have hker_adj : LinearMap.ker δ.adjoint.toLinearMap = Rᗮ :=
      ker_adjoint_eq_orthogonal_range δ
    have hR_le_ran : R ≤ LinearMap.range α.toLinearMap := by
      rintro _ ⟨u, rfl⟩
      let u₂ := u - K.starProjection u
      refine ⟨u₂, ?_⟩
      change α u₂ = δ u
      have h1 : δ u₂ = δ u := by
        rw [show u₂ = u - K.starProjection u from rfl, map_sub,
          show δ (K.starProjection u) = 0 from K.starProjection_apply_mem u, sub_zero]
      have h2 : δ.adjoint u₂ = 0 := by
        have hu₂_ker : u₂ ∈ LinearMap.ker δ.adjoint.toLinearMap :=
          hker_adj.symm ▸
            Submodule.orthogonal_le hRK (Submodule.sub_starProjection_mem_orthogonal u)
        exact hu₂_ker
      rw [hα_eq, h1, h2, add_zero]
    have hKorth_le_ran : Kᗮ ≤ LinearMap.range α.toLinearMap := by
      intro y hy
      obtain ⟨v, hv⟩ : y ∈ LinearMap.range δ.adjoint.toLinearMap := hran_adj.symm ▸ hy
      let v₁ := R.starProjection v
      refine ⟨v₁, ?_⟩
      change α v₁ = y
      have h1 : δ v₁ = 0 := hRK (R.starProjection_apply_mem v)
      have h2 : δ.adjoint (v - v₁) = 0 := by
        have hv_ker : v - v₁ ∈ LinearMap.ker δ.adjoint.toLinearMap :=
          hker_adj.symm ▸ Submodule.sub_starProjection_mem_orthogonal v
        exact hv_ker
      rw [hα_eq, h1, zero_add, show v₁ = v - (v - v₁) by abel, map_sub, h2, sub_zero]; exact hv
    have hfd_coker : FiniteDimensional ℂ
        (KoszulSpace d H ⧸ LinearMap.range α.toLinearMap) := by
      let g : (K ⧸ Submodule.comap K.subtype R) →ₗ[ℂ]
          (KoszulSpace d H ⧸ LinearMap.range α.toLinearMap) :=
        Submodule.liftQ _ ((LinearMap.range α.toLinearMap).mkQ.comp K.subtype) fun x hx ↦
          (Submodule.Quotient.mk_eq_zero _).mpr (hR_le_ran hx)
      have hg_surj : Function.Surjective g := fun q ↦ by
        obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
        refine ⟨Submodule.Quotient.mk ⟨K.starProjection y, K.starProjection_apply_mem y⟩, ?_⟩
        change Submodule.Quotient.mk (K.starProjection y : KoszulSpace d H) =
          Submodule.Quotient.mk y
        rw [Submodule.Quotient.eq]
        have : K.starProjection y - y = -(y - K.starProjection y) := by abel
        change K.starProjection y - y ∈ LinearMap.range α.toLinearMap
        rw [this]
        exact Submodule.neg_mem _
          (hKorth_le_ran (Submodule.sub_starProjection_mem_orthogonal y))
      exact Module.Finite.of_surjective g hg_surj
    exact (TauCeti.isFredholm_iff_finite_ker_coker α).mpr ⟨hfd_ker, hfd_coker⟩

/-- The essential Taylor spectrum is contained in the Taylor joint spectrum for every commuting
operator tuple. -/
theorem essentialTaylorSpectrum_subset_taylorSpectrum {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    essentialTaylorSpectrum T ⊆ taylorSpectrum T := by
  intro μ hμ
  rw [mem_taylorSpectrum_iff_not_isUnit_vasilescuOp hT]
  intro hu
  have hbij := ContinuousLinearMap.isUnit_iff_bijective.mp hu
  have hfred : (vasilescuOp (fun j ↦ T j - μ j • 1)).IsFredholm :=
    (ContinuousLinearEquiv.ofBijective _ (LinearMap.ker_eq_bot.mpr hbij.1)
      (LinearMap.range_eq_top.mpr hbij.2)).isFredholm
  exact hμ hfred

/-- The essential Taylor spectrum is closed in $\mathbb{C}^d$. -/
theorem isClosed_essentialTaylorSpectrum {d : ℕ} (T : Fin d → H →L[ℂ] H) :
    IsClosed (essentialTaylorSpectrum T) := by
  have heq : essentialTaylorSpectrum T =
      (fun μ : Fin d → ℂ ↦ vasilescuOp (fun j ↦ T j - μ j • 1)) ⁻¹'
        {u : KoszulSpace d H →L[ℂ] KoszulSpace d H | ¬ u.IsFredholm} :=
    Set.ext fun _ ↦ mem_essentialTaylorSpectrum_iff
  rw [heq]
  exact isOpen_setOfPred_isFredholm.isClosed_compl.preimage (continuous_vasilescuOp_sub_smul T)

/-- The essential Taylor spectrum of a commuting operator tuple is bounded in $\mathbb{C}^d$. -/
theorem isBounded_essentialTaylorSpectrum {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    Bornology.IsBounded (essentialTaylorSpectrum T) :=
  (isBounded_taylorSpectrum hT).subset (essentialTaylorSpectrum_subset_taylorSpectrum hT)

/-- The essential Taylor spectrum of a commuting operator tuple is compact in $\mathbb{C}^d$. -/
theorem isCompact_essentialTaylorSpectrum {d : ℕ} {T : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) :
    IsCompact (essentialTaylorSpectrum T) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_essentialTaylorSpectrum T) (isBounded_essentialTaylorSpectrum hT)

/-- On a finite-dimensional complex Hilbert space, the essential Taylor spectrum is empty. -/
theorem essentialTaylorSpectrum_eq_empty_of_finiteDimensional {d : ℕ} [FiniteDimensional ℂ H]
    (T : Fin d → H →L[ℂ] H) :
    essentialTaylorSpectrum T = ∅ := by
  have : FiniteDimensional ℂ (KoszulSpace d H) :=
    Module.Finite.equiv
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Finset (Fin d) ↦ H)).symm.toLinearEquiv
  ext μ
  simp only [mem_essentialTaylorSpectrum_iff, mem_empty_iff_false, iff_false, not_not]
  exact (vasilescuOp (fun j ↦ T j - μ j • 1)).isFredholm_of_finiteDimensional

/-- For a single operator ($d = 1$), the essential Taylor spectrum coincides with the classical
Fredholm essential spectrum `essentialSpectrum ℂ (T 0)`. -/
theorem essentialTaylorSpectrum_fin_one (T : Fin 1 → H →L[ℂ] H) :
    essentialTaylorSpectrum T = {μ : Fin 1 → ℂ | μ 0 ∈ essentialSpectrum ℂ (T 0)} := by
  ext μ
  simp only [mem_essentialTaylorSpectrum_iff, Set.mem_ofPred_eq, mem_essentialSpectrum_iff]
  let B : H →L[ℂ] H := T 0 - μ 0 • 1
  have hfun : (fun j : Fin 1 ↦ T j - μ j • (1 : H →L[ℂ] H)) = fun _ ↦ B :=
    funext fun j ↦ by rw [Fin.eq_zero j]
  rw [hfun]
  refine not_congr ?_
  let p0 : KoszulSpace 1 H →L[ℂ] H := PiLp.proj 2 (fun _ : Finset (Fin 1) ↦ H) ∅
  let p1 : KoszulSpace 1 H →L[ℂ] H := PiLp.proj 2 (fun _ : Finset (Fin 1) ↦ H) {0}
  let s0 : H →L[ℂ] KoszulSpace 1 H := piLpSingleCLM ∅
  let s1 : H →L[ℂ] KoszulSpace 1 H := piLpSingleCLM {0}
  let e : KoszulSpace 1 H ≃L[ℂ] (H × H) :=
    { toLinearEquiv :=
        { toFun := fun ψ ↦ (ψ.ofLp ∅, ψ.ofLp {0})
          invFun := fun p ↦ s0 p.1 + s1 p.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun ψ ↦ by
            ext U
            by_cases h0 : (0 : Fin 1) ∈ U
            · have hU : U = {0} := Finset.ext fun x ↦ by rw [Fin.eq_zero x]; simp [h0]
              subst hU; simp [s0, s1]
            · have hU : U = ∅ := Finset.ext fun x ↦ by rw [Fin.eq_zero x]; simp [h0]
              subst hU; simp [s0, s1, (Finset.singleton_nonempty (0 : Fin 1)).ne_empty.symm]
          right_inv := fun ⟨x, y⟩ ↦ Prod.ext
            (by simp [s0, s1, (Finset.singleton_nonempty (0 : Fin 1)).ne_empty.symm])
            (by simp [s0, s1]) }
      continuous_toFun := p0.continuous.prodMk p1.continuous
      continuous_invFun :=
        (s0.continuous.comp continuous_fst).add (s1.continuous.comp continuous_snd) }
  let sw : (H × H) ≃L[ℂ] (H × H) :=
    { toLinearEquiv := LinearEquiv.prodComm ℂ H H
      continuous_toFun := continuous_snd.prodMk continuous_fst
      continuous_invFun := continuous_snd.prodMk continuous_fst }
  have hconj : sw.toContinuousLinearMap ∘L e.toContinuousLinearMap ∘L
      vasilescuOp (fun _ : Fin 1 ↦ B) ∘L e.symm.toContinuousLinearMap =
      B.prodMap B.adjoint := by
    refine ContinuousLinearMap.ext fun p ↦ Prod.ext ?_ ?_
    · have he1 : (e.symm p).ofLp ∅ = p.1 := by
        change ((s0 p.1 + s1 p.2).ofLp ∅) = p.1
        simp [s0, s1, (Finset.singleton_nonempty (0 : Fin 1)).ne_empty.symm]
      have he2 : (e.symm p).ofLp {0} = p.2 := by
        change ((s0 p.1 + s1 p.2).ofLp {0}) = p.2
        simp [s0, s1]
      have h1 : koszulDiff (fun _ : Fin 1 ↦ B) (e.symm p) {0} = B p.1 := by
        rw [koszulDiff_apply, Finset.sum_singleton, Finset.erase_singleton, koszulSign_empty]
        simp [he1]
      have h2 : (koszulDiff (fun _ : Fin 1 ↦ B)).adjoint (e.symm p) {0} = 0 := by
        rw [adjoint_koszulDiff_apply]
        have : ({0} : Finset (Fin 1))ᶜ = ∅ := by ext j; rw [Fin.eq_zero j]; simp
        rw [this, Finset.sum_empty]
      change ((e.toContinuousLinearMap (vasilescuOp (fun _ : Fin 1 ↦ B) (e.symm p))).2) = B p.1
      change (vasilescuOp (fun _ : Fin 1 ↦ B) (e.symm p)).ofLp {0} = B p.1
      rw [vasilescuOp_apply, h1, h2, add_zero]
    · have he2 : (e.symm p).ofLp {0} = p.2 := by
        change ((s0 p.1 + s1 p.2).ofLp {0}) = p.2
        simp [s0, s1]
      have h1 : koszulDiff (fun _ : Fin 1 ↦ B) (e.symm p) ∅ = 0 := by
        rw [koszulDiff_apply, Finset.sum_empty]
      have h2 : (koszulDiff (fun _ : Fin 1 ↦ B)).adjoint (e.symm p) ∅ = B.adjoint p.2 := by
        rw [adjoint_koszulDiff_apply]
        have hc : (∅ : Finset (Fin 1))ᶜ = {0} := by ext j; rw [Fin.eq_zero j]; simp
        rw [hc, Finset.sum_singleton, koszulSign_empty]
        simp [he2]
      change ((e.toContinuousLinearMap (vasilescuOp (fun _ : Fin 1 ↦ B) (e.symm p))).1) =
        B.adjoint p.2
      change (vasilescuOp (fun _ : Fin 1 ↦ B) (e.symm p)).ofLp ∅ = B.adjoint p.2
      rw [vasilescuOp_apply, h1, h2, zero_add]
  have hiff : (vasilescuOp (fun _ : Fin 1 ↦ B)).IsFredholm ↔ (B.prodMap B.adjoint).IsFredholm := by
    rw [← hconj, ContinuousLinearMap.isFredholm_equiv_comp,
      ContinuousLinearMap.isFredholm_equiv_comp, ContinuousLinearMap.isFredholm_comp_equiv]
  rw [hiff, ContinuousLinearMap.isFredholm_prodMap_iff, TauCeti.isFredholm_adjoint_iff, and_self]

omit [CompleteSpace H] in
private lemma sum_piLpSingleCLM_comp_apply {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → E →L[ℂ] E) (ψ : PiLp 2 (fun _ : ι ↦ E)) (U : ι) :
    ((∑ U' : ι, ∑ V : ι, piLpSingleCLM U' ∘L A U' V ∘L PiLp.proj 2 (fun _ : ι ↦ E) V) ψ).ofLp U =
      ∑ V : ι, A U V (ψ.ofLp V) := by
  simp only [sum_apply, WithLp.ofLp_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
  rw [Finset.sum_eq_single U]
  · refine Finset.sum_congr rfl fun V _ ↦ ?_
    simp [piLpSingleCLM]
  · intro U' _ hU'
    exact Finset.sum_eq_zero fun V _ ↦ by simp [piLpSingleCLM, hU'.symm]
  · intro hU; exact absurd (Finset.mem_univ U) hU

omit [CompleteSpace H] in
private lemma piLpEntry_sum_piLpSingleCLM {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : ι → ι → E →L[ℂ] E) (U V : ι) :
    (∑ U' : ι, ∑ V' : ι,
      piLpSingleCLM U' ∘L A U' V' ∘L PiLp.proj 2 (fun _ : ι ↦ E) V').piLpEntry U V = A U V := by
  ext x
  rw [ContinuousLinearMap.piLpEntry_apply]
  change ((∑ U' : ι, ∑ V' : ι,
    piLpSingleCLM U' ∘L A U' V' ∘L PiLp.proj 2 (fun _ : ι ↦ E) V')
      (PiLp.single 2 V x)).ofLp U = A U V x
  rw [sum_piLpSingleCLM_comp_apply, Finset.sum_eq_single V]
  · simp
  · intro V' _ hV'V; simp [hV'V]
  · intro hV; exact absurd (Finset.mem_univ V) hV

omit [CompleteSpace H] in
private lemma isCompactOperator_sum_clm {E F ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    (s : Finset ι) (f : ι → (E →L[ℂ] F))
    (hf : ∀ i ∈ s, IsCompactOperator (f i)) :
    IsCompactOperator ⇑(∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using isCompactOperator_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    change IsCompactOperator (⇑(f a) + ⇑(∑ i ∈ s, f i))
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

omit [CompleteSpace H] in
private lemma isCompactOperator_piLp_iff {ι : Type*} [Finite ι] [DecidableEq ι]
    (X : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) :
    IsCompactOperator X ↔ ∀ i j : ι, IsCompactOperator (X.piLpEntry i j) := by
  cases nonempty_fintype ι
  constructor
  · intro hX i j
    let proj_i : PiLp 2 (fun _ : ι ↦ H) →L[ℂ] H := PiLp.proj 2 (fun _ : ι ↦ H) i
    let sing_j : H →L[ℂ] PiLp 2 (fun _ : ι ↦ H) := piLpSingleCLM j
    have heq : X.piLpEntry i j = (proj_i ∘L X) ∘L sing_j :=
      ContinuousLinearMap.ext fun x ↦ by
        rw [ContinuousLinearMap.piLpEntry_apply]
        rfl
    rw [heq]
    exact (hX.clm_comp proj_i).comp_clm sing_j
  · intro h
    let block : ι → ι → (PiLp 2 (fun _ : ι ↦ H) →L[ℂ] PiLp 2 (fun _ : ι ↦ H)) :=
      fun i j ↦ piLpSingleCLM i ∘L X.piLpEntry i j ∘L PiLp.proj 2 (fun _ : ι ↦ H) j
    have hXeq : X = ∑ i : ι, ∑ j : ι, block i j := by
      ext ψ k
      rw [ContinuousLinearMap.apply_eq_sum_piLpEntry X ψ k]
      exact (sum_piLpSingleCLM_comp_apply X.piLpEntry ψ k).symm
    rw [hXeq]
    refine isCompactOperator_sum_clm Finset.univ (fun i ↦ ∑ j : ι, block i j) fun i _ ↦
      isCompactOperator_sum_clm Finset.univ (fun j ↦ block i j) fun j _ ↦ ?_
    exact ((h i j).clm_comp (piLpSingleCLM i)).comp_clm (PiLp.proj 2 (fun _ : ι ↦ H) j)

private lemma isUnit_map_iff_of_injective_starAlgHom {A B : Type*}
    [CStarAlgebra A] [CStarAlgebra B] (Φ : A →⋆ₐ[ℂ] B) (hΦ : Function.Injective Φ) (a : A) :
    IsUnit (Φ a) ↔ IsUnit a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map Φ⟩
  let e : A ≃⋆ₐ[ℂ] Φ.range := StarAlgEquiv.ofInjective Φ hΦ
  have hunit_range : IsUnit (e a) := (StarSubalgebra.coe_isUnit (S := Φ.range)).mp h
  simpa using hunit_range.map e.symm

private lemma isUnit_map_iff_of_injective_matrixStarAlgHom {ι A B : Type*}
    [Fintype ι] [DecidableEq ι] [CStarAlgebra A] [CStarAlgebra B]
    (Φ : Matrix ι ι A →⋆ₐ[ℂ] B) (hΦ : Function.Injective Φ) (M : Matrix ι ι A) :
    IsUnit (Φ M) ↔ IsUnit M := by
  let _ : PartialOrder A := CStarAlgebra.spectralOrder A
  let _ : StarOrderedRing A := CStarAlgebra.spectralOrderedRing A
  let e : Matrix ι ι A ≃⋆ₐ[ℂ] CStarMatrix ι ι A := CStarMatrix.ofMatrixStarAlgEquiv
  have h1 : IsUnit ((Φ.comp e.symm.toStarAlgHom) (e M)) ↔ IsUnit (e M) :=
    isUnit_map_iff_of_injective_starAlgHom _ (hΦ.comp e.symm.injective) (e M)
  have h2 : (Φ.comp e.symm.toStarAlgHom) (e M) = Φ M := by
    simp [e]
  rw [h2] at h1
  exact h1.trans ⟨fun h ↦ by simpa [e] using h.map e.symm.toRingHom, fun h ↦ h.map e.toRingHom⟩

private noncomputable def koszulCalkinHom (H₁ : Type*) [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (PiLp 2 (fun _ : ι ↦ H₁) →L[ℂ] PiLp 2 (fun _ : ι ↦ H₁)) →⋆ₐ[ℂ]
      Matrix ι ι (CalkinAlgebra ℂ H₁) where
  toFun X := Matrix.of fun U V ↦ calkinStarAlgHom H₁ (X.piLpEntry U V)
  map_one' := by
    ext U V
    simp only [Matrix.of_apply, Matrix.one_apply]
    have h1 : (1 : PiLp 2 (fun _ : ι ↦ H₁) →L[ℂ] PiLp 2 (fun _ : ι ↦ H₁)).piLpEntry U V =
        if U = V then 1 else 0 := by
      rw [← map_one (PiLp.diagStarAlgHom ℂ H₁ ι), ContinuousLinearMap.piLpEntry_diagStarAlgHom]
    rw [h1]; split_ifs <;> simp
  map_mul' X Y := by
    ext U V
    simp only [Matrix.of_apply, Matrix.mul_apply, piLpEntry_mul, map_sum, map_mul]
  map_zero' := by
    ext U V
    simp
  map_add' X Y := by
    ext U V
    have ha : (X + Y).piLpEntry U V = X.piLpEntry U V + Y.piLpEntry U V := by
      ext x; simp [ContinuousLinearMap.piLpEntry_apply]
    simp
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext U V
    simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply]
    have hc : (c • (1 : PiLp 2 (fun _ : ι ↦ H₁) →L[ℂ] PiLp 2 (fun _ : ι ↦ H₁))).piLpEntry U V =
        if U = V then c • 1 else 0 := by
      rw [← map_one (PiLp.diagStarAlgHom ℂ H₁ ι), ← _root_.map_smul,
        ContinuousLinearMap.piLpEntry_diagStarAlgHom]
    rw [hc]
    by_cases hUV : U = V
    · simp only [eq_true hUV, ↓reduceIte, Algebra.smul_def, mul_one]
      rw [← AlgHomClass.commutes (calkinStarAlgHom H₁) c]
    · simp only [eq_false hUV, ↓reduceIte, map_zero, Algebra.smul_def, mul_zero]
  map_star' X := by
    ext U V
    simp [Matrix.star_apply]

private noncomputable def koszulLiftMatrixHom {H₁ K : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (ι : Type*) [Fintype ι] [DecidableEq ι]
    (π : CalkinAlgebra ℂ H₁ →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    Matrix ι ι (CalkinAlgebra ℂ H₁) →⋆ₐ[ℂ]
      (PiLp 2 (fun _ : ι ↦ K) →L[ℂ] PiLp 2 (fun _ : ι ↦ K)) where
  toFun M := ∑ U : ι, ∑ V : ι, piLpSingleCLM U ∘L π (M U V) ∘L PiLp.proj 2 (fun _ : ι ↦ K) V
  map_one' := by
    ext ψ U
    change ((∑ U' : ι, ∑ V : ι, piLpSingleCLM U' ∘L π ((1 : Matrix ι ι _) U' V) ∘L
      PiLp.proj 2 (fun _ : ι ↦ K) V) ψ).ofLp U = ψ.ofLp U
    rw [sum_piLpSingleCLM_comp_apply (fun U' V ↦ π ((1 : Matrix ι ι _) U' V)) ψ U,
      Finset.sum_eq_single U]
    · simp
    · intro V _ hVU; simp [hVU.symm]
    · intro h; exact absurd (Finset.mem_univ U) h
  map_mul' M N := by
    ext ψ U
    change ((∑ U' : ι, ∑ V : ι, piLpSingleCLM U' ∘L π ((M * N) U' V) ∘L
      PiLp.proj 2 (fun _ : ι ↦ K) V) ψ).ofLp U =
      ((∑ U' : ι, ∑ V : ι, piLpSingleCLM U' ∘L π (M U' V) ∘L PiLp.proj 2 (fun _ : ι ↦ K) V)
        ((∑ U' : ι, ∑ V : ι, piLpSingleCLM U' ∘L π (N U' V) ∘L
          PiLp.proj 2 (fun _ : ι ↦ K) V) ψ)).ofLp U
    rw [sum_piLpSingleCLM_comp_apply (fun U' V ↦ π ((M * N) U' V)) ψ U,
      sum_piLpSingleCLM_comp_apply (fun U' V ↦ π (M U' V)) _ U]
    calc ∑ V : ι, π ((M * N) U V) (ψ.ofLp V)
        = ∑ V : ι, ∑ j : ι, (π (M U j)) ((π (N j V)) (ψ.ofLp V)) := by
          refine Finset.sum_congr rfl fun V _ ↦ ?_
          rw [Matrix.mul_apply, map_sum, sum_apply]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [map_mul]; rfl
      _ = ∑ j : ι, ∑ V : ι, (π (M U j)) ((π (N j V)) (ψ.ofLp V)) := Finset.sum_comm
      _ = ∑ j : ι, (π (M U j)) (∑ V : ι, (π (N j V)) (ψ.ofLp V)) := by
          refine Finset.sum_congr rfl fun j _ ↦ (map_sum (π (M U j)) _ _).symm
      _ = ∑ j : ι, (π (M U j)) (((∑ U' : ι, ∑ V : ι, piLpSingleCLM U' ∘L π (N U' V) ∘L
            PiLp.proj 2 (fun _ : ι ↦ K) V) ψ).ofLp j) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sum_piLpSingleCLM_comp_apply (fun U' V ↦ π (N U' V)) ψ j]
  map_zero' := by ext ψ U; simp
  map_add' M N := by
    ext ψ U
    simp [map_add, add_comp, comp_add, Finset.sum_add_distrib]
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
    ext ψ U
    change ((∑ U' : ι, ∑ V : ι, piLpSingleCLM U' ∘L
        π ((c • (1 : Matrix ι ι (CalkinAlgebra ℂ H₁))) U' V) ∘L
        PiLp.proj 2 (fun _ : ι ↦ K) V) ψ).ofLp U =
      ((c • (1 : PiLp 2 (fun _ : ι ↦ K) →L[ℂ] PiLp 2 (fun _ : ι ↦ K))) ψ).ofLp U
    rw [sum_piLpSingleCLM_comp_apply
        (fun U' V ↦ π ((c • (1 : Matrix ι ι (CalkinAlgebra ℂ H₁))) U' V)) ψ U,
      Finset.sum_eq_single U]
    · simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte]
      rw [Algebra.smul_def, mul_one, AlgHomClass.commutes, Algebra.algebraMap_eq_smul_one]
      simp
    · intro V _ hVU
      simp only [Matrix.smul_apply, Matrix.one_apply, eq_false hVU.symm, ↓reduceIte,
        Algebra.smul_def, mul_zero, map_zero, zero_apply]
    · intro h; exact absurd (Finset.mem_univ U) h
  map_star' M := by
    simp only [ContinuousLinearMap.star_eq_adjoint]
    rw [ContinuousLinearMap.eq_adjoint_iff]
    intro ψ φ
    simp only [PiLp.inner_apply]
    have hL : ∀ U, ((∑ U' : ι, ∑ V : ι, piLpSingleCLM U' ∘L π ((star M) U' V) ∘L
        PiLp.proj 2 (fun _ : ι ↦ K) V) ψ).ofLp U =
        ∑ V : ι, (π (M V U)).adjoint (ψ.ofLp V) := fun U ↦ by
      rw [sum_piLpSingleCLM_comp_apply (fun U' V ↦ π ((star M) U' V)) ψ U]
      refine Finset.sum_congr rfl fun V _ ↦ ?_
      rw [Matrix.star_apply, map_star, ContinuousLinearMap.star_eq_adjoint]
    have hR : ∀ U, ((∑ U' : ι, ∑ V : ι, piLpSingleCLM U' ∘L π (M U' V) ∘L
        PiLp.proj 2 (fun _ : ι ↦ K) V) φ).ofLp U = ∑ V : ι, π (M U V) (φ.ofLp V) :=
      fun U ↦ sum_piLpSingleCLM_comp_apply (fun U' V ↦ π (M U' V)) φ U
    simp_rw [hL, hR, sum_inner, inner_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun U _ ↦ Finset.sum_congr rfl fun V _ ↦
      ContinuousLinearMap.adjoint_inner_left _ _ _

private lemma piLpEntry_vasilescuOp {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {d : ℕ} (A : Fin d → E →L[ℂ] E) (U V : Finset (Fin d)) :
    (vasilescuOp A).piLpEntry U V =
      (∑ j ∈ U, if U.erase j = V then (koszulSign j (U.erase j) : ℂ) • A j else 0) +
      (∑ j ∈ Uᶜ, if insert j U = V then (koszulSign j U : ℂ) • (A j).adjoint else 0) := by
  ext x
  rw [ContinuousLinearMap.piLpEntry_apply, vasilescuOp_apply, koszulDiff_apply,
    adjoint_koszulDiff_apply, add_apply, sum_apply, sum_apply]
  congr 1
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hUV : U.erase j = V
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hUV h, hUV]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hUV]; simp [hUV]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hUV : insert j U = V
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hUV h, hUV]; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hUV]; simp [hUV]

/-- **Curto's Multivariable Atkinson Theorem** (R. E. Curto, 1981, Theorem 2): if
$\pi : \mathcal{Q}(H) \to B(K)$ is any faithful unital $\star$-representation of the Calkin
algebra $\mathcal{Q}(H)$ on a complex Hilbert space $K$, then the Taylor joint spectrum of the
image tuple $\pi(q(T))$ coincides with the essential Taylor spectrum of $T$. -/
theorem taylorSpectrum_comp_calkinStarAlgHom_eq_essentialTaylorSpectrum {d : ℕ} {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (π : CalkinAlgebra ℂ H →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπ : Function.Injective π)
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k)) :
    taylorSpectrum (fun j ↦ π (calkinStarAlgHom H (T j))) = essentialTaylorSpectrum T := by
  let ι := Finset (Fin d)
  let q := calkinStarAlgHom H
  let S : Fin d → K →L[ℂ] K := fun j ↦ π (q (T j))
  have hS : ∀ j k, Commute (S j) (S k) := fun j k ↦ by
    change Commute (π (q (T j))) (π (q (T k)))
    exact ((hT j k).map q).map π
  let Q := koszulCalkinHom H ι
  let PiMap := koszulLiftMatrixHom ι π
  have hPiMap_entry : ∀ (M : Matrix ι ι (CalkinAlgebra ℂ H)) (U V : ι),
      (PiMap M).piLpEntry U V = π (M U V) := fun M U V ↦
    piLpEntry_sum_piLpSingleCLM (fun U' V' ↦ π (M U' V')) U V
  have hPiMap_inj : Function.Injective PiMap := fun M N hMN ↦ by
    ext U V; apply hπ; rw [← hPiMap_entry M U V, ← hPiMap_entry N U V, hMN]
  have hQ_surj : Function.Surjective Q := fun M ↦ by
    choose A hA using fun U V ↦ calkinMk_surjective (M U V)
    refine ⟨∑ U : ι, ∑ V : ι, piLpSingleCLM U ∘L A U V ∘L PiLp.proj 2 (fun _ : ι ↦ H) V, ?_⟩
    ext U V
    change calkinStarAlgHom H ((∑ U' : ι, ∑ V' : ι,
      piLpSingleCLM U' ∘L A U' V' ∘L PiLp.proj 2 (fun _ : ι ↦ H) V').piLpEntry U V) = M U V
    rw [piLpEntry_sum_piLpSingleCLM A U V, calkinStarAlgHom_apply, hA]
  have hQ_zero : ∀ X : KoszulSpace d H →L[ℂ] KoszulSpace d H,
      Q X = 0 ↔ IsCompactOperator X := fun X ↦ by
    rw [isCompactOperator_piLp_iff]
    refine ⟨fun h U V ↦ ?_, fun h ↦ ?_⟩
    · have hUV : Q X U V = 0 := by rw [h]; rfl
      simpa [Q, koszulCalkinHom, calkinStarAlgHom_apply, calkinMk_eq_zero_iff] using hUV
    · ext U V
      simpa [Q, koszulCalkinHom, calkinStarAlgHom_apply, calkinMk_eq_zero_iff] using h U V
  have hQ_unit : ∀ X : KoszulSpace d H →L[ℂ] KoszulSpace d H,
      IsUnit (Q X) ↔ X.IsFredholm := fun X ↦ by
    rw [TauCeti.isFredholm_iff_exists_isCompactOperator_comp_sub_one]
    constructor
    · rintro ⟨u, hu⟩
      obtain ⟨Y, hY⟩ := hQ_surj ↑u⁻¹
      refine ⟨Y, (hQ_zero (Y * X - 1)).mp ?_, (hQ_zero (X * Y - 1)).mp ?_⟩
      · rw [map_sub, map_mul, map_one, hY, ← hu, Units.inv_mul, sub_self]
      · rw [map_sub, map_mul, map_one, hY, ← hu, Units.mul_inv, sub_self]
    · rintro ⟨Y, hYX, hXY⟩
      have h1 : Q Y * Q X = 1 := sub_eq_zero.mp <| by
        rw [← map_mul, ← map_one Q, ← map_sub]; exact (hQ_zero _).mpr hYX
      have h2 : Q X * Q Y = 1 := sub_eq_zero.mp <| by
        rw [← map_mul, ← map_one Q, ← map_sub]; exact (hQ_zero _).mpr hXY
      exact ⟨⟨Q X, Q Y, h2, h1⟩, rfl⟩
  have hPiMapQ_vas : ∀ μ : Fin d → ℂ,
      PiMap (Q (vasilescuOp (fun j ↦ T j - μ j • 1))) =
        vasilescuOp (fun j ↦ S j - μ j • 1) := fun μ ↦ by
    ext ψ U
    rw [ContinuousLinearMap.apply_eq_sum_piLpEntry (PiMap (Q _)) ψ U,
      ContinuousLinearMap.apply_eq_sum_piLpEntry (vasilescuOp _) ψ U]
    refine Finset.sum_congr rfl fun V _ ↦ ?_
    rw [hPiMap_entry]
    change π (q ((vasilescuOp (fun j ↦ T j - μ j • 1)).piLpEntry U V)) (ψ.ofLp V) =
      ((vasilescuOp (fun j ↦ S j - μ j • 1)).piLpEntry U V) (ψ.ofLp V)
    rw [piLpEntry_vasilescuOp (fun j ↦ T j - μ j • 1) U V,
      piLpEntry_vasilescuOp (fun j ↦ S j - μ j • 1) U V]
    have hmap : ∀ j : Fin d, π (q (T j - μ j • 1)) = S j - μ j • 1 := fun j ↦ by
      rw [map_sub, _root_.map_smul, map_one, map_sub, _root_.map_smul, map_one]
    have hmap_adj : ∀ j : Fin d, π (q (T j - μ j • 1).adjoint) = (S j - μ j • 1).adjoint :=
      fun j ↦ by
        rw [← ContinuousLinearMap.star_eq_adjoint, map_star, map_star, hmap j,
          ContinuousLinearMap.star_eq_adjoint]
    simp only [map_add, map_sum]
    have hsum1 :
        (∑ j ∈ U,
            π (q (if U.erase j = V then (koszulSign j (U.erase j) : ℂ) • (T j - μ j • 1)
              else 0))) =
          ∑ j ∈ U,
            if U.erase j = V then (koszulSign j (U.erase j) : ℂ) • (S j - μ j • 1) else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hUV : U.erase j = V
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hUV h,
            ite_eq_left_iff.mpr fun h ↦ absurd hUV h, _root_.map_smul, _root_.map_smul, hmap j]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hUV,
            ite_eq_right_iff.mpr fun h ↦ absurd h hUV, map_zero, map_zero]
    have hsum2 :
        (∑ j ∈ Uᶜ,
            π (q (if insert j U = V then (koszulSign j U : ℂ) • (T j - μ j • 1).adjoint
              else 0))) =
          ∑ j ∈ Uᶜ,
            if insert j U = V then (koszulSign j U : ℂ) • (S j - μ j • 1).adjoint else 0 :=
      Finset.sum_congr rfl fun j _ ↦ by
        by_cases hUV : insert j U = V
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hUV h,
            ite_eq_left_iff.mpr fun h ↦ absurd hUV h, _root_.map_smul, _root_.map_smul, hmap_adj j]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hUV,
            ite_eq_right_iff.mpr fun h ↦ absurd h hUV, map_zero, map_zero]
    exact congrArg (fun f : K →L[ℂ] K ↦ f (ψ.ofLp V)) (congrArg₂ (· + ·) hsum1 hsum2)
  have hunit_pi : ∀ M : Matrix ι ι (CalkinAlgebra ℂ H), IsUnit (PiMap M) ↔ IsUnit M :=
    fun M ↦ isUnit_map_iff_of_injective_matrixStarAlgHom PiMap hPiMap_inj M
  ext μ
  rw [mem_taylorSpectrum_iff_not_isUnit_vasilescuOp hS, mem_essentialTaylorSpectrum_iff,
    ← hPiMapQ_vas μ, hunit_pi, hQ_unit]

/-- On an infinite-dimensional complex Hilbert space $H$, every commuting $d$-tuple $T$ has
nonempty essential Taylor spectrum $\sigma_e(T)$. -/
theorem nonempty_essentialTaylorSpectrum {d : ℕ} (hH : ¬ FiniteDimensional ℂ H)
    {T : Fin d → H →L[ℂ] H} (hT : ∀ j k, Commute (T j) (T k)) :
    (essentialTaylorSpectrum T).Nonempty := by
  have : Nontrivial (CalkinAlgebra ℂ H) := nontrivial_calkinAlgebra_of_not_finiteDimensional hH
  obtain ⟨K₀, _, _, _, π, hπ⟩ :=
    CStarAlgebra.exists_unital_isometric_starAlgHom (CalkinAlgebra ℂ H)
  let π' : CalkinAlgebra ℂ H →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀) :=
    { toFun := π
      map_one' := map_one π
      map_mul' := map_mul π
      map_zero' := map_zero π
      map_add' := map_add π
      commutes' := π.commutes
      map_star' := map_star π }
  have hπ'_inj : Function.Injective π' := hπ.injective
  have h1_ne : (1 : K₀ →L[ℂ] K₀) ≠ 0 := fun h10 ↦
    one_ne_zero (hπ'_inj (by rw [map_one, map_zero, h10]))
  have : Nontrivial K₀ := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    exact h1_ne (Subsingleton.elim _ _)
  have hS : ∀ j k, Commute (π' (calkinStarAlgHom H (T j))) (π' (calkinStarAlgHom H (T k))) :=
    fun j k ↦ ((hT j k).map (calkinStarAlgHom H)).map π'
  rw [← taylorSpectrum_comp_calkinStarAlgHom_eq_essentialTaylorSpectrum π' hπ'_inj hT]
  exact nonempty_taylorSpectrum hS

/-- Compact-perturbation invariance of the essential Taylor spectrum for commuting tuples. -/
theorem essentialTaylorSpectrum_add_of_isCompactOperator {d : ℕ} {T K : Fin d → H →L[ℂ] H}
    (hT : ∀ j k, Commute (T j) (T k)) (hTK : ∀ j k, Commute (T j + K j) (T k + K k))
    (hK : ∀ j, IsCompactOperator (K j)) :
    essentialTaylorSpectrum (T + K) = essentialTaylorSpectrum T := by
  by_cases hH : FiniteDimensional ℂ H
  · rw [essentialTaylorSpectrum_eq_empty_of_finiteDimensional,
      essentialTaylorSpectrum_eq_empty_of_finiteDimensional]
  · change essentialTaylorSpectrum (fun j ↦ T j + K j) = essentialTaylorSpectrum T
    have : Nontrivial (CalkinAlgebra ℂ H) := nontrivial_calkinAlgebra_of_not_finiteDimensional hH
    obtain ⟨K₀, _, _, _, π, hπ⟩ :=
      CStarAlgebra.exists_unital_isometric_starAlgHom (CalkinAlgebra ℂ H)
    let π' : CalkinAlgebra ℂ H →⋆ₐ[ℂ] (K₀ →L[ℂ] K₀) :=
      { toFun := π
        map_one' := map_one π
        map_mul' := map_mul π
        map_zero' := map_zero π
        map_add' := map_add π
        commutes' := π.commutes
        map_star' := map_star π }
    have hπ'_inj : Function.Injective π' := hπ.injective
    rw [← taylorSpectrum_comp_calkinStarAlgHom_eq_essentialTaylorSpectrum π' hπ'_inj hTK,
      ← taylorSpectrum_comp_calkinStarAlgHom_eq_essentialTaylorSpectrum π' hπ'_inj hT]
    have hfun : (fun j ↦ π' (calkinStarAlgHom H (T j + K j))) =
        fun j ↦ π' (calkinStarAlgHom H (T j)) := by
      ext j x
      have hq : calkinStarAlgHom H (T j + K j) = calkinStarAlgHom H (T j) := by
        simp only [map_add, calkinStarAlgHom_apply, calkinMk_eq_zero_iff.mpr (hK j), add_zero]
      exact congrArg (fun f : K₀ →L[ℂ] K₀ ↦ f x) (congrArg π' hq)
    rw [hfun]

end EssentialTaylorSpectrum

end ContinuousLinearMap

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Calculus.BorelLemma
public import PaperLib.Geometry.WaveFront.CurveCusp
public import PaperLib.Geometry.Euclidean.WaveFront.CurveFlatness
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear

/-!
# Planar Curve Cusps: Finite-Jet Normal-Form Classifications

Complete finite-jet normal-form characterizations for the four low-order planar curve cusp
singularities under local smooth $\mathcal{A}$-equivalence:

1. **$(2, 3)$-cusp (ordinary cusp)**: `WaveFront.isCusp32At_of_jet` and
   `WaveFront.isCusp32At_iff`.
2. **$(3, 4)$-cusp**: `WaveFront.isCusp43At_of_jet` and `WaveFront.isCusp43At_iff`.
3. **$(2, 5)$-cusp (rhamphoid cusp)**: `WaveFront.isCusp52At_of_jet` and
   `WaveFront.isCusp52At_iff`.
4. **$(3, 5)$-cusp**: `WaveFront.isCusp53At_of_jet` and `WaveFront.isCusp53At_iff`.
5. **Model examples and separation**: `WaveFront.isCusp32At_cuspModel`,
   `WaveFront.isCusp43At_cuspModel`, `WaveFront.isCusp52At_cuspModel`,
   `WaveFront.isCusp53At_cuspModel`, `WaveFront.not_isCusp52At_cuspModel_two_four`,
   `WaveFront.not_isCusp32At_cuspModel_52`, and `WaveFront.not_isCusp43At_cuspModel_53`.

The sufficiency proofs reduce every germ satisfying the finite-jet criteria to a coordinate
normal form $(t^p, Y(t))$ via translation, linear normalization, and $p$-th root source
reparametrization, eliminate the single non-semigroup Taylor term in the $(3, 4)$ and $(3, 5)$
cases by a cubic/quadratic shear, match the full remaining Taylor series via Borel's lemma, and
absorb the flat remainder via `PaperLib.WaveFront.isCurveAEquivAt_of_flat_perturbation_snd` and
`PaperLib.WaveFront.isCurveAEquivAt_of_flat_perturbation_fst`. All proofs use only standard Lean
axioms.

## Main declarations

* `WaveFront.isCusp32At_of_jet`, `WaveFront.isCusp32At_iff`.
* `WaveFront.isCusp43At_of_jet`, `WaveFront.isCusp43At_iff`.
* `WaveFront.isCusp52At_of_jet`, `WaveFront.isCusp52At_iff`.
* `WaveFront.isCusp53At_of_jet`, `WaveFront.isCusp53At_iff`.
* `WaveFront.isCusp32At_cuspModel`, `WaveFront.isCusp43At_cuspModel`,
  `WaveFront.isCusp52At_cuspModel`, `WaveFront.isCusp53At_cuspModel`,
  `WaveFront.not_isCusp52At_cuspModel_two_four`, `WaveFront.not_isCusp32At_cuspModel_52`,
  `WaveFront.not_isCusp43At_cuspModel_53`.

## References

* Michał Zwierzyński, *Singularities of the Wigner Caustic and the Centre Symmetry Set of
  Frontal Curves in the Euclidean Plane*, arXiv:2609.14653 (2026) (source licensed under CC BY
  4.0).
-/

public section

noncomputable section

open Filter Set Topology WithLp
open scoped ContDiff Nat

namespace WaveFront

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-! ### 1. Private calculus, coordinate-change, and jet-reduction helpers -/

section PrivateHelpers

private lemma seqPow_eq_zero_of_gt_mul {t : ℕ → ℝ} (d : ℕ) (ht : ∀ j, d < j → t j = 0) :
    ∀ {m k : ℕ}, m * d < k → seqPow t m k = 0
  | 0, k, hk => by
    rw [zero_mul] at hk
    rw [seqPow_zero_apply, ite_eq_right_iff]
    intro hk0; exact absurd hk0 hk.ne'
  | m + 1, k, hk => by
    rw [seqPow_succ_apply, seqMul_apply]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi' : i < k + 1 := Finset.mem_range.mp hi
    by_cases hid : d < i
    · rw [ht i hid, zero_mul]
    · have hlt : m * d < k - i := by rw [Nat.succ_mul] at hk; omega
      rw [seqPow_eq_zero_of_gt_mul d ht hlt, mul_zero]

private lemma shift_contDiffAt {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContDiffAt ℝ ∞ f t₀) :
    ContDiffAt ℝ ∞ (fun t ↦ f (t₀ + t) - f t₀) 0 :=
  ((by simpa using hf : ContDiffAt ℝ ∞ f (t₀ + 0)).comp 0
    (contDiffAt_const.add contDiffAt_id)).sub contDiffAt_const

private lemma iteratedDeriv_shift_zero (f : ℝ → ℝ²) (t₀ : ℝ) {k : ℕ} (hk : 1 ≤ k) :
    iteratedDeriv k (fun t ↦ f (t₀ + t) - f t₀) 0 = iteratedDeriv k f t₀ := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hd : deriv (fun t ↦ f (t₀ + t) - f t₀) = deriv (fun t ↦ f (t₀ + t)) :=
    funext fun _ ↦ deriv_sub_const (f t₀)
  rw [iteratedDeriv_eq_iterate, Function.iterate_succ_apply, hd, ← Function.iterate_succ_apply,
    ← iteratedDeriv_eq_iterate, iteratedDeriv_comp_const_add]
  dsimp only; rw [add_zero]

private lemma contDiffAt_toLp_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {x : E} (ha : ContDiffAt ℝ ∞ a x) (hb : ContDiffAt ℝ ∞ b x) :
    ContDiffAt ℝ ∞ (fun q ↦ toLp 2 ![a q, b q]) x := by
  rw [show (fun q ↦ toLp 2 ![a q, b q]) =
      fun q ↦ a q • toLp 2 ![(1 : ℝ), 0] + b q • toLp 2 ![(0 : ℝ), 1] by
    ext q i; fin_cases i <;> simp]
  exact (ha.smul contDiffAt_const).add (hb.smul contDiffAt_const)

private lemma hasFDerivAt_toLp_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : E → ℝ} {da db : E →L[ℝ] ℝ} {x : E}
    (ha : HasFDerivAt a da x) (hb : HasFDerivAt b db x) :
    HasFDerivAt (fun q ↦ toLp 2 ![a q, b q])
      (da.smulRight (toLp 2 ![(1 : ℝ), 0]) + db.smulRight (toLp 2 ![(0 : ℝ), 1])) x := by
  rw [show (fun q ↦ toLp 2 ![a q, b q]) =
      fun q ↦ a q • toLp 2 ![(1 : ℝ), 0] + b q • toLp 2 ![(0 : ℝ), 1] by
    ext q i; fin_cases i <;> simp]
  exact (ha.smul_const _).add (hb.smul_const _)

private lemma linearEquivOfVec_exists (v₁ : ℝ²) (hv₁ : v₁ ≠ 0) :
    ∃ L : ℝ² ≃L[ℝ] ℝ², L (toLp 2 ![1, 0]) = v₁ := by
  let v₂ : ℝ² := toLp 2 ![-v₁ 1, v₁ 0]
  have hdet : curveDet2 v₁ v₂ ≠ 0 := by
    rw [curveDet2_apply]
    have hpos : 0 < v₁ 0 ^ 2 + v₁ 1 ^ 2 := by
      by_contra hle; push Not at hle
      have h0 : v₁ 0 = 0 := by nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1)]
      have h1 : v₁ 1 = 0 := by nlinarith [sq_nonneg (v₁ 0), sq_nonneg (v₁ 1)]
      exact hv₁ (by ext i; fin_cases i <;> simp [h0, h1])
    simpa [v₂, sq] using hpos.ne'
  let A₀ : ℝ² →L[ℝ] ℝ² := (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight v₁ +
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight v₂
  exact ⟨continuousLinearEquivOfCurveDet2NeZero A₀ (by simpa [A₀] using hdet),
    by simp [continuousLinearEquivOfCurveDet2NeZero_apply, A₀]⟩

private def scaleSndEquiv (c : ℝ) (hc : c ≠ 0) : ℝ² ≃L[ℝ] ℝ² :=
  let A : ℝ² →L[ℝ] ℝ² :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight (toLp 2 ![(1 : ℝ), 0]) +
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight (toLp 2 ![(0 : ℝ), c])
  continuousLinearEquivOfCurveDet2NeZero A (by simpa [A, curveDet2_apply] using hc)

private lemma scaleSndEquiv_apply (c : ℝ) (hc : c ≠ 0) (q : ℝ²) :
    scaleSndEquiv c hc q = toLp 2 ![q 0, c * q 1] := by
  ext i; fin_cases i <;>
    simp [scaleSndEquiv, continuousLinearEquivOfCurveDet2NeZero_apply, mul_comm]

private def shearFstEquiv (c : ℝ) : ℝ² ≃L[ℝ] ℝ² :=
  let A : ℝ² →L[ℝ] ℝ² :=
    (EuclideanSpace.proj (0 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight (toLp 2 ![(1 : ℝ), 0]) +
    (EuclideanSpace.proj (1 : Fin 2) : ℝ² →L[ℝ] ℝ).smulRight (toLp 2 ![c, (1 : ℝ)])
  continuousLinearEquivOfCurveDet2NeZero A (by simp [A, curveDet2_apply])

private lemma shearFstEquiv_apply (c : ℝ) (q : ℝ²) :
    shearFstEquiv c q = toLp 2 ![q 0 + c * q 1, q 1] := by
  ext i; fin_cases i <;>
    simp [shearFstEquiv, continuousLinearEquivOfCurveDet2NeZero_apply, mul_comm]

private lemma isCurveAEquivAt_comp_target {f : ℝ → ℝ²} {Ψ : ℝ² → ℝ²} {L : ℝ² ≃L[ℝ] ℝ²}
    (hf0 : f 0 = 0) (hΨ0 : Ψ 0 = 0) (hΨ : ContDiffAt ℝ ∞ Ψ 0)
    (hΨ' : HasFDerivAt Ψ (L : ℝ² →L[ℝ] ℝ²) 0) :
    IsCurveAEquivAt f (Ψ ∘ f) 0 0 :=
  IsCurveAEquivAt.of_maps (σ := id) rfl contDiffAt_id (by simp)
    (by simp [hf0, hΨ0]) (by rwa [hf0]) L (by rwa [hf0]) (Eventually.of_forall fun _ ↦ rfl)

private lemma isCurveAEquivAt_comp_linear {f : ℝ → ℝ²} (L : ℝ² ≃L[ℝ] ℝ²) (hf0 : f 0 = 0) :
    IsCurveAEquivAt f (L ∘ f) 0 0 :=
  isCurveAEquivAt_comp_target hf0 (map_zero L) L.contDiff.contDiffAt L.hasFDerivAt

private lemma exists_localInverse_of_deriv_ne_zero {σ : ℝ → ℝ}
    (hσ0 : σ 0 = 0) (hσ : ContDiffAt ℝ ∞ σ 0) (hσ' : deriv σ 0 ≠ 0) :
    ∃ τ : ℝ → ℝ, τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ deriv τ 0 ≠ 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), σ (τ s) = s) ∧ (∀ᶠ t in 𝓝 (0 : ℝ), τ (σ t) = t) := by
  let Lσ : ℝ ≃L[ℝ] ℝ := ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv σ 0) hσ')
  have hσ_da : DifferentiableAt ℝ σ 0 := (hσ.of_le (by simp)).differentiableAt one_ne_zero
  have hσ_fd : HasFDerivAt σ (Lσ : ℝ →L[ℝ] ℝ) 0 := hσ_da.hasDerivAt.hasFDerivAt.congr_fderiv
    (by ext; simp [Lσ, ContinuousLinearEquiv.unitsEquivAut_apply])
  have hne : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  let σ_oph := hσ.toOpenPartialHomeomorph σ hσ_fd hne
  have hmem := hσ.mem_toOpenPartialHomeomorph_source hσ_fd hne
  have hsymm : ContDiffAt ℝ ∞ σ_oph.symm 0 := by
    have h1 : ContDiffAt ℝ ∞ (hσ.localInverse hσ_fd hne) (σ 0) :=
      hσ.to_localInverse hσ_fd hne
    have h_eq : (σ_oph.symm : ℝ → ℝ) = hσ.localInverse hσ_fd hne := rfl
    rw [h_eq]; rwa [hσ0] at h1
  have h_left : ∀ᶠ t in 𝓝 (0 : ℝ), σ_oph.symm (σ t) = t := by
    filter_upwards [σ_oph.open_source.mem_nhds hmem] with t ht; exact σ_oph.left_inv ht
  have h_right : ∀ᶠ s in 𝓝 (0 : ℝ), σ (σ_oph.symm s) = s := by
    have htgt : (0 : ℝ) ∈ σ_oph.target := by simpa [σ_oph, hσ0] using σ_oph.map_source hmem
    filter_upwards [σ_oph.open_target.mem_nhds htgt] with s hs; exact σ_oph.right_inv hs
  have hτ0 : σ_oph.symm 0 = 0 := by
    have h : σ_oph.symm (σ_oph 0) = 0 := σ_oph.left_inv hmem
    have h0 : σ_oph 0 = 0 := hσ0
    rwa [h0] at h
  have hmul : deriv σ_oph.symm 0 * deriv σ 0 = 1 := by
    have h_id : (σ_oph.symm ∘ σ) =ᶠ[𝓝 (0 : ℝ)] id := h_left
    have hd := h_id.deriv_eq; rw [deriv_id] at hd
    have hda_symm : DifferentiableAt ℝ σ_oph.symm (σ 0) := by
      rw [hσ0]; exact (hsymm.of_le (by simp)).differentiableAt one_ne_zero
    rw [(hda_symm.hasDerivAt.comp 0 hσ_da.hasDerivAt).deriv, hσ0] at hd
    exact hd
  exact ⟨σ_oph.symm, hτ0, hsymm, left_ne_zero_of_mul_eq_one hmul, h_right, h_left⟩

private lemma taylorCoeff_eq_zero_iff (g : ℝ → ℝ) (k : ℕ) :
    taylorCoeff g k = 0 ↔ iteratedDeriv k g 0 = 0 := by
  rw [taylorCoeff_apply]
  have hfac : (k ! : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
  simp [hfac]

private lemma taylorCoeff_congr_eventuallyEq {f g : ℝ → ℝ} (hfg : f =ᶠ[𝓝 (0 : ℝ)] g) (k : ℕ) :
    taylorCoeff f k = taylorCoeff g k := by
  simp only [taylorCoeff_apply, hfg.iteratedDeriv_eq k]

private lemma taylorCoeff_comp_of_vanish {γ σ : ℝ → ℝ}
    (hγ : ContDiffAt ℝ ∞ γ 0) (hσ : ContDiffAt ℝ ∞ σ 0) (hσ0 : σ 0 = 0)
    {r : ℕ} (hvan : ∀ m < r, taylorCoeff γ m = 0) :
    (∀ k < r, taylorCoeff (fun t ↦ γ (σ t)) k = 0) ∧
      taylorCoeff (fun t ↦ γ (σ t)) r = taylorCoeff γ r * deriv σ 0 ^ r := by
  have hs0 : taylorCoeff σ 0 = 0 := by simpa [iteratedDeriv_zero] using hσ0
  have hs1 : taylorCoeff σ 1 = deriv σ 0 := by simp [iteratedDeriv_one]
  refine ⟨fun k hk ↦ ?_, ?_⟩
  · rw [taylorCoeff_comp_eq_sum hγ hσ hσ0 k]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    rw [hvan m (by have := Finset.mem_range.mp hm; omega), zero_mul]
  · rw [taylorCoeff_comp_eq_sum hγ hσ hσ0 r, Finset.sum_eq_single r]
    · rw [seqPow_self hs0 r, hs1]
    · intro m hm hmr
      rw [hvan m (by have := Finset.mem_range.mp hm; omega), zero_mul]
    · exact fun hmem ↦ absurd (Finset.mem_range.mpr (Nat.lt_succ_self r)) hmem

private lemma cusp52JetInvariant_linearMap (L : ℝ² →L[ℝ] ℝ²) (γ : ℝ → ℝ²)
    (hγ : ContDiffAt ℝ ∞ γ 0) :
    cusp52JetInvariant (L ∘ γ) 0 = LinearMap.det L.toLinearMap * cusp52JetInvariant γ 0 := by
  have hL := curveDet2_linearMap L.toLinearMap
  simp only [cusp52JetInvariant_apply,
    L.iteratedDeriv_comp_left hγ (by simp : ((2 : ℕ) : WithTop ℕ∞) ≤ ∞),
    L.iteratedDeriv_comp_left hγ (by simp : ((3 : ℕ) : WithTop ℕ∞) ≤ ∞),
    L.iteratedDeriv_comp_left hγ (by simp : ((4 : ℕ) : WithTop ℕ∞) ≤ ∞),
    L.iteratedDeriv_comp_left hγ (by simp : ((5 : ℕ) : WithTop ℕ∞) ≤ ∞)]
  change 3 * curveDet2 (L.toLinearMap _) (L.toLinearMap _) -
      10 * curveDet2 (L.toLinearMap _) (L.toLinearMap _) = _
  rw [hL, hL]; ring

private lemma cusp52JetInvariant_comp {γ : ℝ → ℝ²} {σ : ℝ → ℝ}
    (hγ : ContDiffAt ℝ ∞ γ 0) (hγ0 : γ 0 = 0) (hγ1 : deriv γ 0 = 0)
    (hσ : ContDiffAt ℝ ∞ σ 0) (hσ0 : σ 0 = 0)
    (hdet23 : curveDet2 (iteratedDeriv 2 γ 0) (iteratedDeriv 3 γ 0) = 0) :
    cusp52JetInvariant (γ ∘ σ) 0 = (deriv σ 0) ^ 7 * cusp52JetInvariant γ 0 := by
  let g₀ : ℝ → ℝ := EuclideanSpace.proj (0 : Fin 2) ∘ γ
  let g₁ : ℝ → ℝ := EuclideanSpace.proj (1 : Fin 2) ∘ γ
  have hg₀ : ContDiffAt ℝ ∞ g₀ 0 := (EuclideanSpace.proj (0 : Fin 2)).contDiff.contDiffAt.comp 0 hγ
  have hg₁ : ContDiffAt ℝ ∞ g₁ 0 := (EuclideanSpace.proj (1 : Fin 2)).contDiff.contDiffAt.comp 0 hγ
  have hcomp_cd : ContDiffAt ℝ ∞ (γ ∘ σ) 0 := (by rwa [hσ0] : ContDiffAt ℝ ∞ γ (σ 0)).comp 0 hσ
  have hcoord (psi : ℝ → ℝ²) (hpsi : ContDiffAt ℝ ∞ psi 0) (i : Fin 2) (k : ℕ) :
      iteratedDeriv k psi 0 i = (k ! : ℝ) * taylorCoeff (EuclideanSpace.proj i ∘ psi) k := by
    have h := (EuclideanSpace.proj i).iteratedDeriv_comp_left hpsi
      (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)
    have hfac : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    rw [taylorCoeff_apply]
    change iteratedDeriv k psi 0 i =
      (k ! : ℝ) * ((k ! : ℝ)⁻¹ * iteratedDeriv k (EuclideanSpace.proj i ∘ psi) 0)
    rw [h]; field_simp; rfl
  have hg₀0 : taylorCoeff g₀ 0 = 0 := by simp [g₀, hγ0, iteratedDeriv_zero]
  have hg₁0 : taylorCoeff g₁ 0 = 0 := by simp [g₁, hγ0, iteratedDeriv_zero]
  have hg₀1 : taylorCoeff g₀ 1 = 0 := by
    have h := hcoord γ hγ 0 1; rw [iteratedDeriv_one, hγ1] at h; simpa [g₀] using h.symm
  have hg₁1 : taylorCoeff g₁ 1 = 0 := by
    have h := hcoord γ hγ 1 1; rw [iteratedDeriv_one, hγ1] at h; simpa [g₁] using h.symm
  have hs0 : taylorCoeff σ 0 = 0 := by simpa [iteratedDeriv_zero] using hσ0
  have hs1 : taylorCoeff σ 1 = deriv σ 0 := by simp [iteratedDeriv_one]
  have hγ₀_eq : EuclideanSpace.proj (0 : Fin 2) ∘ γ = g₀ := rfl
  have hγ₁_eq : EuclideanSpace.proj (1 : Fin 2) ∘ γ = g₁ := rfl
  simp only [cusp52JetInvariant_apply, curveDet2_apply, hcoord γ hγ,
    hcoord (γ ∘ σ) hcomp_cd, hγ₀_eq, hγ₁_eq] at hdet23 ⊢
  change 3 * _ - 10 * _ = _
  rw [show EuclideanSpace.proj (0 : Fin 2) ∘ (γ ∘ σ) = fun s ↦ g₀ (σ s) from rfl,
    show EuclideanSpace.proj (1 : Fin 2) ∘ (γ ∘ σ) = fun s ↦ g₁ (σ s) from rfl]
  rw [taylorCoeff_comp_eq_sum hg₀ hσ hσ0 2, taylorCoeff_comp_eq_sum hg₁ hσ hσ0 2,
    taylorCoeff_comp_eq_sum hg₀ hσ hσ0 3, taylorCoeff_comp_eq_sum hg₁ hσ hσ0 3,
    taylorCoeff_comp_eq_sum hg₀ hσ hσ0 4, taylorCoeff_comp_eq_sum hg₁ hσ hσ0 4,
    taylorCoeff_comp_eq_sum hg₀ hσ hσ0 5, taylorCoeff_comp_eq_sum hg₁ hσ hσ0 5]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hg₀0, hg₁0, hg₀1, hg₁1,
    zero_mul, add_zero, seqPow_succ_apply, seqPow_zero_apply, seqMul_apply, hs0, hs1]
  simp only [taylorCoeff_apply] at hdet23 ⊢; norm_num at hdet23 ⊢
  linear_combination
    (70 * deriv σ 0 ^ 4 * iteratedDeriv 3 σ 0 - 105 * deriv σ 0 ^ 3 * iteratedDeriv 2 σ 0 ^ 2) *
      hdet23

/-- Reparametrizes a curve `h` whose first coordinate starts as `t ^ p + O(t ^ (p + 1))` so that
the first coordinate becomes identically `s ^ p` near `0`. -/
private lemma exists_pow_reparam_first_coord {p : ℕ} (hp : 1 ≤ p) {h : ℝ → ℝ²}
    (hh : ContDiffAt ℝ ∞ h 0) (hvan : ∀ k < p, iteratedDeriv k (fun t ↦ h t 0) 0 = 0)
    (hp_val : iteratedDeriv p (fun t ↦ h t 0) 0 = (p ! : ℝ)) :
    ∃ (σ τ : ℝ → ℝ),
      σ 0 = 0 ∧ ContDiffAt ℝ ∞ σ 0 ∧ 0 < deriv σ 0 ∧
      (∀ᶠ t in 𝓝 (0 : ℝ), σ t ^ p = h t 0) ∧
      τ 0 = 0 ∧ ContDiffAt ℝ ∞ τ 0 ∧ deriv τ 0 ≠ 0 ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), σ (τ s) = s) ∧
      (∀ᶠ s in 𝓝 (0 : ℝ), h (τ s) = toLp 2 ![s ^ p, h (τ s) 1]) := by
  let π₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let X : ℝ → ℝ := fun t ↦ h t 0
  have hX_cd : ContDiffAt ℝ ∞ X 0 := π₀.contDiff.contDiffAt.comp 0 hh
  obtain ⟨u, hu_cd, hu_eq, hu0, _⟩ := ContDiff.exists_contDiffAt_eq_pow_mul_real hX_cd hvan
  have hu0_one : u 0 = 1 := by
    rw [hu0, hp_val, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr p.factorial_ne_zero)]
  obtain ⟨σ, hσ0, hσ_cd, hσ_pos, hσ_pow⟩ :=
    exists_contDiffAt_pow_reparam hp hu_cd (by linarith : (0 : ℝ) < u 0)
  have hσX : ∀ᶠ t in 𝓝 (0 : ℝ), σ t ^ p = h t 0 := by
    filter_upwards [hσ_pow, hu_eq] with t h1 h2; exact h1.trans h2.symm
  obtain ⟨τ, hτ0, hτ_cd, hτ', hστ, _⟩ :=
    exists_localInverse_of_deriv_ne_zero hσ0 hσ_cd hσ_pos.ne'
  have hhtau : ∀ᶠ s in 𝓝 (0 : ℝ), h (τ s) = toLp 2 ![s ^ p, h (τ s) 1] := by
    have hpull : ∀ᶠ s in 𝓝 (0 : ℝ), σ (τ s) ^ p = h (τ s) 0 :=
      hτ_cd.continuousAt.tendsto.eventually (by simpa [hτ0] using hσX)
    filter_upwards [hpull, hστ] with s h1 h2
    ext i; fin_cases i
    · simp [← h1, h2]
    · simp
  exact ⟨σ, τ, hσ0, hσ_cd, hσ_pos, hσX, hτ0, hτ_cd, hτ', hστ, hhtau⟩

/-- Common first-coordinate normal-form reduction: given a smooth germ `f` at `t₀` whose first
`p - 1` derivatives vanish and whose `p`-th derivative is nonzero (`p ≥ 2`), produces a smooth
function `Y` with `(f, t₀) ~_A (s ↦ (s^p, Y s), 0)` together with exact transport of the first
two higher-order determinant conditions and (for `p = 2`) the `cusp52JetInvariant`. -/
private lemma reduce_to_pow_fst {p : ℕ} (hp : 2 ≤ p) {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀)
    (hvan : ∀ k : ℕ, 1 ≤ k → k < p → iteratedDeriv k f t₀ = 0)
    (hp_ne : iteratedDeriv p f t₀ ≠ 0) :
    ∃ Y : ℝ → ℝ, ContDiffAt ℝ ∞ Y 0 ∧
      IsCurveAEquivAt f (fun s ↦ toLp 2 ![s ^ p, Y s]) t₀ 0 ∧
      (∀ k ≤ p, taylorCoeff Y k = 0) ∧
      (curveDet2 (iteratedDeriv p f t₀) (iteratedDeriv (p + 1) f t₀) ≠ 0 →
        taylorCoeff Y (p + 1) ≠ 0) ∧
      (curveDet2 (iteratedDeriv p f t₀) (iteratedDeriv (p + 1) f t₀) = 0 →
        taylorCoeff Y (p + 1) = 0 ∧
          (curveDet2 (iteratedDeriv p f t₀) (iteratedDeriv (p + 2) f t₀) ≠ 0 →
            taylorCoeff Y (p + 2) ≠ 0) ∧
          (p = 2 → cusp52JetInvariant f t₀ ≠ 0 → taylorCoeff Y 5 ≠ 0)) := by
  let f₀ : ℝ → ℝ² := fun t ↦ f (t₀ + t) - f t₀
  have hf₀_cd : ContDiffAt ℝ ∞ f₀ 0 := shift_contDiffAt hf
  have hf₀0 : f₀ 0 = 0 := by simp [f₀]
  have hfac : (p ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.factorial_ne_zero
  let v₁ : ℝ² := (p ! : ℝ)⁻¹ • iteratedDeriv p f t₀
  have hv₁ : v₁ ≠ 0 := smul_ne_zero (inv_ne_zero hfac) hp_ne
  obtain ⟨L, hL1⟩ := linearEquivOfVec_exists v₁ hv₁
  let h : ℝ → ℝ² := L.symm ∘ f₀
  have hh_cd : ContDiffAt ℝ ∞ h 0 := L.symm.contDiff.contDiffAt.comp 0 hf₀_cd
  have hh0 : h 0 = 0 := by simp [h, hf₀0]
  have hh_deriv (k : ℕ) (hk : 1 ≤ k) : iteratedDeriv k h 0 = L.symm (iteratedDeriv k f t₀) := by
    have h1 := L.symm.toContinuousLinearMap.iteratedDeriv_comp_left hf₀_cd
      (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)
    change iteratedDeriv k h 0 = L.symm (iteratedDeriv k f₀ 0) at h1
    rw [h1, iteratedDeriv_shift_zero f t₀ hk]
  have hh_coord (i : Fin 2) (k : ℕ) :
      iteratedDeriv k (fun t ↦ h t i) 0 = iteratedDeriv k h 0 i := by
    let πi : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
    have h1 := πi.iteratedDeriv_comp_left hh_cd (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)
    change iteratedDeriv k (fun t ↦ h t i) 0 = iteratedDeriv k h 0 i at h1
    exact h1
  have hh_van : ∀ k < p, iteratedDeriv k h 0 = 0 := fun k hk ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simpa [iteratedDeriv_zero] using hh0
    · rw [hh_deriv k (Nat.pos_of_ne_zero hk0), hvan k (Nat.pos_of_ne_zero hk0) hk, map_zero]
  have hh_p : iteratedDeriv p h 0 = (p ! : ℝ) • toLp 2 ![(1 : ℝ), 0] := by
    rw [hh_deriv p (by omega)]
    have hfp : iteratedDeriv p f t₀ = (p ! : ℝ) • v₁ := by
      simp [v₁, smul_smul, mul_inv_cancel₀ hfac]
    rw [hfp, map_smul, ← hL1, L.symm_apply_apply]
  have hdet_eq (j : ℕ) (hj : 1 ≤ j) :
      (p ! : ℝ) * iteratedDeriv j (fun t ↦ h t 1) 0 =
        LinearMap.det L.symm.toLinearMap *
          curveDet2 (iteratedDeriv p f t₀) (iteratedDeriv j f t₀) := by
    have h1 := curveDet2_linearMap L.symm.toLinearMap (iteratedDeriv p f t₀) (iteratedDeriv j f t₀)
    change curveDet2 (L.symm (iteratedDeriv p f t₀)) (L.symm (iteratedDeriv j f t₀)) = _ at h1
    rw [← hh_deriv p (by omega), ← hh_deriv j hj, hh_p] at h1
    rw [hh_coord 1 j]
    simpa [curveDet2_apply] using h1
  have hdetL_ne : LinearMap.det L.symm.toLinearMap ≠ 0 := by
    have h1 : LinearMap.det L.toLinearMap * LinearMap.det L.symm.toLinearMap = 1 := by
      rw [← LinearMap.det_comp]
      have h_id : L.toLinearMap.comp L.symm.toLinearMap = LinearMap.id := by ext v; simp
      rw [h_id, LinearMap.det_id]
    exact right_ne_zero_of_mul_eq_one h1
  obtain ⟨σ, τ, _, _, _, _, hτ0, hτ_cd, hτ', _, hhtau⟩ :=
    exists_pow_reparam_first_coord (by omega : 1 ≤ p) hh_cd
      (fun k hk ↦ by rw [hh_coord 0 k, hh_van k hk]; simp)
      (by rw [hh_coord 0 p, hh_p]; simp)
  let π₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let h₁ : ℝ → ℝ := fun t ↦ h t 1
  have hh₁_cd : ContDiffAt ℝ ∞ h₁ 0 := π₁.contDiff.contDiffAt.comp 0 hh_cd
  have hh₁_van : ∀ k ≤ p, taylorCoeff h₁ k = 0 := fun k hk ↦ by
    rw [taylorCoeff_eq_zero_iff, hh_coord 1 k]
    rcases lt_or_eq_of_le hk with hlt | rfl
    · rw [hh_van k hlt]; simp
    · rw [hh_p]; simp
  let Y : ℝ → ℝ := fun s ↦ h₁ (τ s)
  have hY_cd : ContDiffAt ℝ ∞ Y 0 := (by rwa [hτ0] : ContDiffAt ℝ ∞ h₁ (τ 0)).comp 0 hτ_cd
  have hequiv : IsCurveAEquivAt f (fun s ↦ toLp 2 ![s ^ p, Y s]) t₀ 0 := by
    have h1 : IsCurveAEquivAt f f₀ t₀ 0 := isCurveAEquivAt_shift f t₀
    have h2 : IsCurveAEquivAt f₀ h 0 0 := isCurveAEquivAt_comp_linear L.symm hf₀0
    have h3 : IsCurveAEquivAt (h ∘ τ) h 0 0 := by
      rw [IsCurveAEquivAt.comp_reparam_iff hτ_cd hτ', hτ0]; exact IsCurveAEquivAt.refl h 0
    have h3' : IsCurveAEquivAt h (h ∘ τ) 0 0 :=
      h3.symm ((by rwa [hτ0] : ContDiffAt ℝ ∞ h (τ 0)).comp 0 hτ_cd).continuousAt
    have h4 : IsCurveAEquivAt h (fun s ↦ toLp 2 ![s ^ p, Y s]) 0 0 :=
      h3'.congr_right hhtau
    exact (h1.trans hf.continuousAt h2).trans hf.continuousAt h4
  have hcomp_p1 := taylorCoeff_comp_of_vanish hh₁_cd hτ_cd hτ0
    (r := p + 1) (fun m hm ↦ hh₁_van m (by omega))
  refine ⟨Y, hY_cd, hequiv, fun k hk ↦ hcomp_p1.1 k (by omega), fun hdet_ne ↦ ?_, fun hdet_eq0 ↦ ?_⟩
  · rw [hcomp_p1.2]
    have hh₁_ne : taylorCoeff h₁ (p + 1) ≠ 0 := by
      rw [ne_eq, taylorCoeff_eq_zero_iff]
      intro hz; have hd := hdet_eq (p + 1) (by omega)
      rw [show (fun t ↦ h t 1) = h₁ from rfl, hz, mul_zero] at hd
      exact mul_ne_zero hdetL_ne hdet_ne hd.symm
    exact mul_ne_zero hh₁_ne (pow_ne_zero _ hτ')
  · have hh₁_p1 : taylorCoeff h₁ (p + 1) = 0 := by
      rw [taylorCoeff_eq_zero_iff]
      have hd := hdet_eq (p + 1) (by omega)
      rw [hdet_eq0, mul_zero] at hd
      exact (mul_eq_zero.mp hd).resolve_left hfac
    have hcomp_p2 := taylorCoeff_comp_of_vanish hh₁_cd hτ_cd hτ0 (r := p + 2) fun m hm ↦ by
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hm) with hlt | rfl
      · exact hh₁_van m (by omega)
      · exact hh₁_p1
    refine ⟨hcomp_p2.1 (p + 1) (by omega), fun hdet2_ne ↦ ?_, fun hp2 hinv_ne ↦ ?_⟩
    · rw [hcomp_p2.2]
      have hh₁_ne : taylorCoeff h₁ (p + 2) ≠ 0 := by
        rw [ne_eq, taylorCoeff_eq_zero_iff]
        intro hz; have hd := hdet_eq (p + 2) (by omega)
        rw [show (fun t ↦ h t 1) = h₁ from rfl, hz, mul_zero] at hd
        exact mul_ne_zero hdetL_ne hdet2_ne hd.symm
      exact mul_ne_zero hh₁_ne (pow_ne_zero _ hτ')
    · subst hp2
      let k : ℝ → ℝ² := fun s ↦ toLp 2 ![s ^ 2, Y s]
      have hk_inv_eq : cusp52JetInvariant k 0 = cusp52JetInvariant (h ∘ τ) 0 := by
        have hkeq : (h ∘ τ) =ᶠ[𝓝 (0 : ℝ)] k := hhtau
        simp only [cusp52JetInvariant_apply, hkeq.iteratedDeriv_eq 2, hkeq.iteratedDeriv_eq 3,
          hkeq.iteratedDeriv_eq 4, hkeq.iteratedDeriv_eq 5]
      have hh1_zero : deriv h 0 = 0 := by
        rw [← iteratedDeriv_one]; exact hh_van 1 (by decide)
      have hh_det23 : curveDet2 (iteratedDeriv 2 h 0) (iteratedDeriv 3 h 0) = 0 := by
        have h1 := curveDet2_linearMap L.symm.toLinearMap (iteratedDeriv 2 f t₀)
          (iteratedDeriv 3 f t₀)
        change curveDet2 (L.symm (iteratedDeriv 2 f t₀)) (L.symm (iteratedDeriv 3 f t₀)) = _ at h1
        rw [← hh_deriv 2 (by decide), ← hh_deriv 3 (by decide), hdet_eq0, mul_zero] at h1
        exact h1
      have hinv_htau : cusp52JetInvariant (h ∘ τ) 0 ≠ 0 := by
        have h_lin := cusp52JetInvariant_linearMap L.symm.toContinuousLinearMap f₀ hf₀_cd
        have h_eq : (L.symm.toContinuousLinearMap : ℝ² → ℝ²) ∘ f₀ = h := rfl
        rw [h_eq] at h_lin
        rw [cusp52JetInvariant_comp hh_cd hh0 hh1_zero hτ_cd hτ0 hh_det23, h_lin]
        have hf₀_inv : cusp52JetInvariant f₀ 0 = cusp52JetInvariant f t₀ := by
          simp only [cusp52JetInvariant_apply, f₀,
            iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 2),
            iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 3),
            iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 4),
            iteratedDeriv_shift_zero f t₀ (by decide : 1 ≤ 5)]
        rw [hf₀_inv]
        exact mul_ne_zero (pow_ne_zero 7 hτ') (mul_ne_zero hdetL_ne hinv_ne)
      have hk_cd : ContDiffAt ℝ ∞ k 0 := contDiffAt_toLp_fin2 (contDiffAt_id.pow 2) hY_cd
      have hk_coord (i : Fin 2) (j : ℕ) :
          iteratedDeriv j (fun s ↦ k s i) 0 = iteratedDeriv j k 0 i := by
        let πi : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj i
        have h1 := πi.iteratedDeriv_comp_left hk_cd (by simp : ((j : ℕ) : WithTop ℕ∞) ≤ ∞)
        change iteratedDeriv j (fun s ↦ k s i) 0 = iteratedDeriv j k 0 i at h1
        exact h1
      have hk2_0 : iteratedDeriv 2 k 0 0 = 2 := by
        rw [← hk_coord 0 2]; simp [k]
      have hk2_1 : iteratedDeriv 2 k 0 1 = 0 := by
        rw [← hk_coord 1 2]; exact (taylorCoeff_eq_zero_iff Y 2).mp (hcomp_p1.1 2 (by decide))
      have hk3_0 : iteratedDeriv 3 k 0 0 = 0 := by
        rw [← hk_coord 0 3]; simp [k]
      have hk3_1 : iteratedDeriv 3 k 0 1 = 0 := by
        rw [← hk_coord 1 3]; exact (taylorCoeff_eq_zero_iff Y 3).mp (hcomp_p2.1 3 (by decide))
      have hk5_0 : iteratedDeriv 5 k 0 0 = 0 := by
        rw [← hk_coord 0 5]; simp [k]
      have hk5_1 : iteratedDeriv 5 k 0 1 = iteratedDeriv 5 Y 0 := by
        rw [← hk_coord 1 5]; rfl
      have hk_inv_val : cusp52JetInvariant k 0 = 6 * iteratedDeriv 5 Y 0 := by
        rw [cusp52JetInvariant_apply, curveDet2_apply, curveDet2_apply, hk2_0, hk2_1, hk3_0, hk3_1,
          hk5_0, hk5_1]; ring
      rw [ne_eq, taylorCoeff_eq_zero_iff]
      intro hY5; rw [hY5, mul_zero, hk_inv_eq] at hk_inv_val
      exact hinv_htau hk_inv_val

end PrivateHelpers

/-! ### 2. Normal-form reductions for $(2, q)$ and $(3, q)$ cusps -/

section NormalFormReductions

/-- Eliminates all higher-order and flat terms from `(u ^ 2, Y u)` for `q ∈ {3, 5}` when `Y`
vanishes through order `2` (and order `3` when `q = 5`) with nonzero `u ^ q` coefficient. -/
private lemma cusp2q_normalForm {q : ℕ} (hq : q = 3 ∨ q = 5) {Y : ℝ → ℝ}
    (hY : ContDiffAt ℝ ∞ Y 0)
    (hvan : ∀ k ≤ 2, taylorCoeff Y k = 0)
    (hq3 : q = 5 → taylorCoeff Y 3 = 0)
    (haq : taylorCoeff Y q ≠ 0) :
    IsCurveAEquivAt (fun u ↦ toLp 2 ![u ^ 2, Y u]) (cuspModel 2 q) 0 0 := by
  let c : ℝ := (taylorCoeff Y q)⁻¹
  have hc : c ≠ 0 := inv_ne_zero haq
  let Y₁ : ℝ → ℝ := fun u ↦ c * Y u
  have hY₁_cd : ContDiffAt ℝ ∞ Y₁ 0 := contDiffAt_const.mul hY
  have hY₁_van : ∀ k ≤ 2, taylorCoeff Y₁ k = 0 := fun k hk ↦ by
    rw [taylorCoeff_const_mul, hvan k hk, mul_zero]
  have hY₁_3 : q = 5 → taylorCoeff Y₁ 3 = 0 := fun h5 ↦ by
    rw [taylorCoeff_const_mul, hq3 h5, mul_zero]
  have hY₁_q : taylorCoeff Y₁ q = 1 := by
    rw [taylorCoeff_const_mul]; exact inv_mul_cancel₀ haq
  have hscale : IsCurveAEquivAt (fun u ↦ toLp 2 ![u ^ 2, Y u])
      (fun u ↦ toLp 2 ![u ^ 2, Y₁ u]) 0 0 := by
    have h0 : toLp 2 ![(0 : ℝ) ^ 2, Y 0] = 0 := by
      have hY0 : Y 0 = 0 := by
        simpa [iteratedDeriv_zero] using (taylorCoeff_eq_zero_iff Y 0).mp (hvan 0 (by decide))
      ext i; fin_cases i <;> simp [hY0]
    have hcomp : (scaleSndEquiv c hc) ∘ (fun u ↦ toLp 2 ![u ^ 2, Y u]) =
        fun u ↦ toLp 2 ![u ^ 2, Y₁ u] := by
      ext u i; fin_cases i <;> simp [scaleSndEquiv_apply, Y₁]
    rw [← hcomp]; exact isCurveAEquivAt_comp_linear (scaleSndEquiv c hc) h0
  obtain ⟨A, hA_cd, hA_deriv⟩ :=
    ContDiff.exists_contDiff_real_iteratedDeriv_eq (fun m ↦ (m ! : ℝ) * taylorCoeff Y₁ (2 * m)) 0
  obtain ⟨B, hB_cd, hB_deriv⟩ := ContDiff.exists_contDiff_real_iteratedDeriv_eq
    (fun m ↦ (m ! : ℝ) * taylorCoeff Y₁ (2 * m + q)) 0
  have hA_tc (m : ℕ) : taylorCoeff A m = taylorCoeff Y₁ (2 * m) := by
    rw [taylorCoeff_apply, hA_deriv m,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  have hB_tc (m : ℕ) : taylorCoeff B m = taylorCoeff Y₁ (2 * m + q) := by
    rw [taylorCoeff_apply, hB_deriv m,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  have hA0 : A 0 = 0 := by
    have h := hA_tc 0
    rw [hY₁_van 0 (by decide), taylorCoeff_apply, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_mul, iteratedDeriv_zero] at h
    exact h
  have hdA0 : deriv A 0 = 0 := by
    have h := hA_tc 1
    rw [hY₁_van 2 (by decide), taylorCoeff_apply, Nat.factorial_one, Nat.cast_one, inv_one,
      one_mul, iteratedDeriv_one] at h
    exact h
  have hB0 : B 0 = 1 := by
    have h := hB_tc 0
    rw [mul_zero, zero_add, hY₁_q, taylorCoeff_apply, Nat.factorial_zero, Nat.cast_one, inv_one,
      one_mul, iteratedDeriv_zero] at h
    exact h
  let G : ℝ → ℝ := fun u ↦ A (u ^ 2) + u ^ q * B (u ^ 2)
  have hA2_cd : ContDiffAt ℝ ∞ (fun u : ℝ ↦ A (u ^ 2)) 0 :=
    hA_cd.contDiffAt.comp 0 (contDiffAt_id.pow 2)
  have hB2_cd : ContDiffAt ℝ ∞ (fun u : ℝ ↦ B (u ^ 2)) 0 :=
    hB_cd.contDiffAt.comp 0 (contDiffAt_id.pow 2)
  have hG_cd : ContDiffAt ℝ ∞ G 0 := hA2_cd.add ((contDiffAt_id.pow q).mul hB2_cd)
  have hG_tc (k : ℕ) : taylorCoeff Y₁ k = taylorCoeff G k := by
    have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hsplit : taylorCoeff G k =
        taylorCoeff (fun u : ℝ ↦ A (u ^ 2)) k + taylorCoeff (fun u : ℝ ↦ u ^ q * B (u ^ 2)) k :=
      taylorCoeff_add (hA2_cd.of_le hk_le) (((contDiffAt_id.pow q).mul hB2_cd).of_le hk_le)
    rw [hsplit, taylorCoeff_comp_pow hA_cd.contDiffAt (by decide : 1 ≤ 2) k]
    by_cases h2 : 2 ∣ k
    · obtain ⟨m, rfl⟩ := h2
      have hterm2 : taylorCoeff (fun u : ℝ ↦ u ^ q * B (u ^ 2)) (2 * m) = 0 := by
        by_cases hlt : 2 * m < q
        · exact taylorCoeff_pow_mul_lt hlt (hB2_cd.of_le hk_le)
        · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le (not_lt.mp hlt)
          rw [hi, taylorCoeff_pow_mul_add q i
              (hB2_cd.of_le (by simp : ((q : WithTop ℕ∞) + i) ≤ ∞)),
            taylorCoeff_comp_pow hB_cd.contDiffAt (by decide : 1 ≤ 2) i]
          have hodd : ¬ (2 ∣ i) := by rcases hq with rfl | rfl <;> omega
          simp [hodd]
      simp only [Nat.dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
      rw [hterm2, add_zero, hA_tc m]
    · simp only [h2, ↓reduceIte, zero_add]
      by_cases hlt : k < q
      · rw [taylorCoeff_pow_mul_lt hlt (hB2_cd.of_le hk_le)]
        rcases hq with rfl | rfl
        · have hk1 : k = 1 := by omega
          rw [hk1]; exact hY₁_van 1 (by decide)
        · rcases (by omega : k = 1 ∨ k = 3) with rfl | rfl
          · exact hY₁_van 1 (by decide)
          · exact hY₁_3 rfl
      · obtain ⟨m, hm⟩ : ∃ m : ℕ, k = q + 2 * m :=
          ⟨(k - q) / 2, by rcases hq with rfl | rfl <;> omega⟩
        have hqm_le : ((q + 2 * m : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
        rw [hm, taylorCoeff_pow_mul_add q (2 * m) (hB2_cd.of_le hqm_le),
          taylorCoeff_comp_pow hB_cd.contDiffAt (by decide : 1 ≤ 2) (2 * m)]
        simp only [Nat.dvd_mul_right, ↓reduceIte, Nat.mul_div_right _ (by decide : 0 < 2)]
        rw [hB_tc m, add_comm (2 * m) q]
  let r : ℝ → ℝ := fun u ↦ Y₁ u - G u
  have hr_cd : ContDiffAt ℝ ∞ r 0 := hY₁_cd.sub hG_cd
  have hr_flat : ContDiff.IsFlatDerivAt r 0 :=
    isFlatDerivAt_sub_of_taylorCoeff_eq hY₁_cd hG_cd hG_tc
  let π₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let Ψ : ℝ² → ℝ² := fun p ↦ toLp 2 ![π₀ p, (π₁ p - A (π₀ p)) * (B (π₀ p))⁻¹]
  have hΨ0 : Ψ 0 = 0 := by ext i; fin_cases i <;> simp [Ψ, π₀, π₁, hA0, hB0]
  have hBπ₀_cd : ContDiffAt ℝ ∞ (fun p : ℝ² ↦ (B (π₀ p))⁻¹) 0 :=
    (hB_cd.contDiffAt.comp (0 : ℝ²) π₀.contDiff.contDiffAt).inv (by simp [π₀, hB0])
  have hΨ_cd : ContDiffAt ℝ ∞ Ψ 0 := contDiffAt_toLp_fin2 π₀.contDiff.contDiffAt
    ((π₁.contDiff.contDiffAt.sub (hA_cd.contDiffAt.comp (0 : ℝ²) π₀.contDiff.contDiffAt)).mul
      hBπ₀_cd)
  have hΨ_fd : HasFDerivAt Ψ (ContinuousLinearEquiv.refl ℝ ℝ² : ℝ² →L[ℝ] ℝ²) 0 := by
    have hA_da : HasDerivAt A 0 0 := by
      have h := ((hA_cd.contDiffAt (x := (0 : ℝ))).differentiableAt (by simp)).hasDerivAt
      rwa [hdA0] at h
    have hAπ₀ : HasFDerivAt (fun p : ℝ² ↦ A (π₀ p)) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      simpa [π₀, Function.comp_def] using hA_da.comp_hasFDerivAt (0 : ℝ²) π₀.hasFDerivAt
    have hnum : HasFDerivAt (fun p : ℝ² ↦ π₁ p - A (π₀ p)) π₁ 0 := by
      simpa using π₁.hasFDerivAt.fun_sub hAπ₀
    have hden : DifferentiableAt ℝ (fun p : ℝ² ↦ (B (π₀ p))⁻¹) 0 :=
      (hBπ₀_cd.of_le (by simp)).differentiableAt one_ne_zero
    have hprod := hnum.fun_mul hden.hasFDerivAt
    have hprod' : HasFDerivAt (fun p : ℝ² ↦ (π₁ p - A (π₀ p)) * (B (π₀ p))⁻¹) π₁ 0 := by
      simpa [π₀, π₁, hA0, hB0] using hprod
    have htot := hasFDerivAt_toLp_fin2 π₀.hasFDerivAt hprod'
    refine htot.congr_fderiv ?_
    ext v i; fin_cases i <;> simp [π₀, π₁]
  have hY₁0 : Y₁ 0 = 0 := by
    simpa [iteratedDeriv_zero] using (taylorCoeff_eq_zero_iff Y₁ 0).mp (hY₁_van 0 (by decide))
  have hk₁0 : toLp 2 ![(0 : ℝ) ^ 2, Y₁ 0] = 0 := by ext i; fin_cases i <;> simp [hY₁0]
  have hΨ_eqv : IsCurveAEquivAt (fun u ↦ toLp 2 ![u ^ 2, Y₁ u])
      (Ψ ∘ fun u ↦ toLp 2 ![u ^ 2, Y₁ u]) 0 0 :=
    isCurveAEquivAt_comp_target hk₁0 hΨ0 hΨ_cd hΨ_fd
  let r₂ : ℝ → ℝ := fun u ↦ r u * (B (u ^ 2))⁻¹
  have hB2inv_cd : ContDiffAt ℝ ∞ (fun u : ℝ ↦ (B (u ^ 2))⁻¹) 0 :=
    hB2_cd.inv (by simp [hB0])
  have hr₂_cd : ContDiffAt ℝ ∞ r₂ 0 := hr_cd.mul hB2inv_cd
  have hr₂_flat : ContDiff.IsFlatDerivAt r₂ 0 := hr_flat.mul_right hr_cd hB2inv_cd
  have hΨ_ev : (Ψ ∘ fun u ↦ toLp 2 ![u ^ 2, Y₁ u]) =ᶠ[𝓝 (0 : ℝ)]
      fun u ↦ toLp 2 ![u ^ 2 + (0 : ℝ), u ^ q + r₂ u] := by
    have hBne : ∀ᶠ u in 𝓝 (0 : ℝ), B (u ^ 2) ≠ 0 :=
      hB2_cd.continuousAt.eventually_ne (by simp [hB0])
    filter_upwards [hBne] with u hBu
    ext i; fin_cases i
    · simp [Ψ, π₀]
    · simp only [Function.comp_apply, Ψ, π₀, π₁, PiLp.proj_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, ofLp_toLp, r₂, r, G]
      change (Y₁ u - A (u ^ 2)) * (B (u ^ 2))⁻¹ =
        u ^ q + (Y₁ u - (A (u ^ 2) + u ^ q * B (u ^ 2))) * (B (u ^ 2))⁻¹
      field_simp [hBu]; ring
  have hflat_eqv : IsCurveAEquivAt (fun u ↦ toLp 2 ![u ^ 2 + (0 : ℝ), u ^ q + r₂ u])
      (cuspModel 2 q) 0 0 := by
    have hderiv_lb : ∃ δ > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d : ℕ,
        ∀ s : ℝ, |s| < δ → s ≠ 0 → c' * |s| ^ d ≤ deriv (fun t : ℝ ↦ t ^ q) s := by
      refine ⟨1, one_pos, (q : ℝ), by rcases hq with rfl | rfl <;> norm_num, q - 1, fun s _ _ ↦ ?_⟩
      rw [(hasDerivAt_pow q s).deriv]
      rcases hq with rfl | rfl
      · simp [sq_abs]
      · have h4 : |s| ^ 4 = s ^ 4 := by
          calc |s| ^ 4 = (|s| ^ 2) ^ 2 := by ring
            _ = (s ^ 2) ^ 2 := by rw [sq_abs]
            _ = s ^ 4 := by ring
        simp [h4]
    have h := isCurveAEquivAt_of_flat_perturbation_snd (X := fun u : ℝ ↦ u ^ 2)
      (Y := fun u : ℝ ↦ u ^ q) (r₁ := fun _ ↦ 0) (r₂ := r₂)
      (contDiffAt_id.pow q) (by rcases hq with rfl | rfl <;> simp)
      contDiffAt_const (ContDiff.isFlatDerivAt_zero 0) hr₂_cd hr₂_flat hderiv_lb
    simpa [cuspModel_def] using h
  have hk₁_cont : ContinuousAt (fun u ↦ toLp 2 ![u ^ 2, Y₁ u]) 0 :=
    (contDiffAt_toLp_fin2 (contDiffAt_id.pow 2) hY₁_cd).continuousAt
  have hk_cont : ContinuousAt (fun u ↦ toLp 2 ![u ^ 2, Y u]) 0 :=
    (contDiffAt_toLp_fin2 (contDiffAt_id.pow 2) hY).continuousAt
  exact hscale.trans hk_cont ((hΨ_eqv.congr_right hΨ_ev).trans hk₁_cont hflat_eqv)

/-- Eliminates all semigroup and flat terms from `(w ^ 3, Y w)` for `q ∈ {4, 5}` once the single
missing Taylor coefficient at `2 * q - 3` vanishes (`5` for `q = 4`, `7` for `q = 5`). -/
private lemma cusp3q_of_missing_zero {q : ℕ} (hq : q = 4 ∨ q = 5) {Y : ℝ → ℝ}
    (hY : ContDiffAt ℝ ∞ Y 0)
    (hvan : ∀ k < q, taylorCoeff Y k = 0)
    (haq : taylorCoeff Y q = 1)
    (hmiss : taylorCoeff Y (2 * q - 3) = 0) :
    IsCurveAEquivAt (fun w ↦ toLp 2 ![w ^ 3, Y w]) (cuspModel 3 q) 0 0 := by
  let aSeq : ℕ → ℝ := fun m ↦ if m < 2 then 0 else taylorCoeff Y (3 * m)
  let bSeq : ℕ → ℝ := fun m ↦ if m = 0 then 0 else taylorCoeff Y (3 * m + q)
  let cSeq : ℕ → ℝ := fun m ↦ taylorCoeff Y (3 * m + 2 * q)
  obtain ⟨A, hA_cd, hA_deriv⟩ :=
    ContDiff.exists_contDiff_real_iteratedDeriv_eq (fun m ↦ (m ! : ℝ) * aSeq m) 0
  obtain ⟨B, hB_cd, hB_deriv⟩ :=
    ContDiff.exists_contDiff_real_iteratedDeriv_eq (fun m ↦ (m ! : ℝ) * bSeq m) 0
  obtain ⟨C, hC_cd, hC_deriv⟩ :=
    ContDiff.exists_contDiff_real_iteratedDeriv_eq (fun m ↦ (m ! : ℝ) * cSeq m) 0
  have hA_tc (m : ℕ) : taylorCoeff A m = aSeq m := by
    rw [taylorCoeff_apply, hA_deriv m,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  have hB_tc (m : ℕ) : taylorCoeff B m = bSeq m := by
    rw [taylorCoeff_apply, hB_deriv m,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  have hC_tc (m : ℕ) : taylorCoeff C m = cSeq m := by
    rw [taylorCoeff_apply, hC_deriv m,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  have hA0 : A 0 = 0 := by simpa [iteratedDeriv_zero, aSeq] using hA_tc 0
  have hdA0 : deriv A 0 = 0 := by simpa [iteratedDeriv_one, aSeq] using hA_tc 1
  have hB0 : B 0 = 0 := by simpa [iteratedDeriv_zero, bSeq] using hB_tc 0
  let G : ℝ → ℝ := fun w ↦ w ^ q + A (w ^ 3) + w ^ q * B (w ^ 3) + w ^ (2 * q) * C (w ^ 3)
  have hA3_cd : ContDiffAt ℝ ∞ (fun w : ℝ ↦ A (w ^ 3)) 0 :=
    hA_cd.contDiffAt.comp 0 (contDiffAt_id.pow 3)
  have hB3_cd : ContDiffAt ℝ ∞ (fun w : ℝ ↦ B (w ^ 3)) 0 :=
    hB_cd.contDiffAt.comp 0 (contDiffAt_id.pow 3)
  have hC3_cd : ContDiffAt ℝ ∞ (fun w : ℝ ↦ C (w ^ 3)) 0 :=
    hC_cd.contDiffAt.comp 0 (contDiffAt_id.pow 3)
  have hG_cd : ContDiffAt ℝ ∞ G 0 :=
    (((contDiffAt_id.pow q).add hA3_cd).add ((contDiffAt_id.pow q).mul hB3_cd)).add
      ((contDiffAt_id.pow (2 * q)).mul hC3_cd)
  have hG_tc (k : ℕ) : taylorCoeff Y k = taylorCoeff G k := by
    have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have ht1 : ContDiffAt ℝ k (fun w : ℝ ↦ w ^ q) 0 := (contDiffAt_id.pow q).of_le hk_le
    have ht2 : ContDiffAt ℝ k (fun w : ℝ ↦ A (w ^ 3)) 0 := hA3_cd.of_le hk_le
    have ht3 : ContDiffAt ℝ k (fun w : ℝ ↦ w ^ q * B (w ^ 3)) 0 :=
      ((contDiffAt_id.pow q).mul hB3_cd).of_le hk_le
    have ht4 : ContDiffAt ℝ k (fun w : ℝ ↦ w ^ (2 * q) * C (w ^ 3)) 0 :=
      ((contDiffAt_id.pow (2 * q)).mul hC3_cd).of_le hk_le
    have hsplit : taylorCoeff G k =
        taylorCoeff (fun w : ℝ ↦ w ^ q) k + taylorCoeff (fun w : ℝ ↦ A (w ^ 3)) k +
          taylorCoeff (fun w : ℝ ↦ w ^ q * B (w ^ 3)) k +
          taylorCoeff (fun w : ℝ ↦ w ^ (2 * q) * C (w ^ 3)) k := by
      dsimp only [G]
      rw [taylorCoeff_add ((ht1.add ht2).add ht3) ht4, taylorCoeff_add (ht1.add ht2) ht3,
        taylorCoeff_add ht1 ht2]
    rw [hsplit, taylorCoeff_pow_nat q k,
      taylorCoeff_comp_pow hA_cd.contDiffAt (by decide : 1 ≤ 3) k]
    have htcB : taylorCoeff (fun w : ℝ ↦ w ^ q * B (w ^ 3)) k =
        if q ≤ k ∧ 3 ∣ (k - q) then bSeq ((k - q) / 3) else 0 := by
      by_cases hqk : q ≤ k
      · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le hqk
        have hk_le' : (((q + i : ℕ) : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
        have hi_sub : k - q = i := by omega
        rw [hi, taylorCoeff_pow_mul_add q i (hB3_cd.of_le hk_le'),
          taylorCoeff_comp_pow hB_cd.contDiffAt (by decide : 1 ≤ 3) i, hB_tc, ← hi_sub]
        simp [hqk]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hqk)]
        exact taylorCoeff_pow_mul_lt (not_le.mp hqk) (hB3_cd.of_le hk_le)
    have htcC : taylorCoeff (fun w : ℝ ↦ w ^ (2 * q) * C (w ^ 3)) k =
        if 2 * q ≤ k ∧ 3 ∣ (k - 2 * q) then cSeq ((k - 2 * q) / 3) else 0 := by
      by_cases h2qk : 2 * q ≤ k
      · obtain ⟨i, hi⟩ := Nat.exists_eq_add_of_le h2qk
        have hk_le' : (((2 * q + i : ℕ) : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
        have hi_sub : k - 2 * q = i := by omega
        rw [hi, taylorCoeff_pow_mul_add (2 * q) i (hC3_cd.of_le hk_le'),
          taylorCoeff_comp_pow hC_cd.contDiffAt (by decide : 1 ≤ 3) i, hC_tc, ← hi_sub]
        simp [h2qk]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.1 h2qk)]
        exact taylorCoeff_pow_mul_lt (not_le.mp h2qk) (hC3_cd.of_le hk_le)
    rw [htcB, htcC, hA_tc]
    rcases hq with rfl | rfl
    · by_cases hk : k < 8
      · interval_cases k
        · simpa [aSeq, bSeq, cSeq] using hvan 0 (by decide)
        · simpa [aSeq, bSeq, cSeq] using hvan 1 (by decide)
        · simpa [aSeq, bSeq, cSeq] using hvan 2 (by decide)
        · simpa [aSeq, bSeq, cSeq] using hvan 3 (by decide)
        · simpa [aSeq, bSeq, cSeq] using haq
        · simpa [aSeq, bSeq, cSeq] using hmiss
        · simp [aSeq, bSeq, cSeq]
        · simp [aSeq, bSeq, cSeq]
      · have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · have h0 : 3 ∣ k := Nat.dvd_of_mod_eq_zero hm
          have h1 : ¬ (4 ≤ k ∧ 3 ∣ (k - 4)) := fun h ↦ by omega
          have h2 : ¬ (2 * 4 ≤ k ∧ 3 ∣ (k - 2 * 4)) := fun h ↦ by omega
          have hk4 : k ≠ 4 := by omega
          have ha : aSeq (k / 3) = taylorCoeff Y k := by
            dsimp only [aSeq]
            rw [ite_eq_right_iff.mpr (fun hlt ↦ by omega), show 3 * (k / 3) = k by omega]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk4),
            ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ha]
          ring
        · have h0 : ¬ (3 ∣ k) := by omega
          have h1 : 4 ≤ k ∧ 3 ∣ (k - 4) := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
          have h2 : ¬ (2 * 4 ≤ k ∧ 3 ∣ (k - 2 * 4)) := fun h ↦ by omega
          have hk4 : k ≠ 4 := by omega
          have hb : bSeq ((k - 4) / 3) = taylorCoeff Y k := by
            dsimp only [bSeq]
            rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), show 3 * ((k - 4) / 3) + 4 = k by omega]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk4),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), hb]
          ring
        · have h0 : ¬ (3 ∣ k) := by omega
          have h1 : ¬ (4 ≤ k ∧ 3 ∣ (k - 4)) := fun h ↦ by omega
          have h2 : 2 * 4 ≤ k ∧ 3 ∣ (k - 2 * 4) := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
          have hk4 : k ≠ 4 := by omega
          have hc : cSeq ((k - 2 * 4) / 3) = taylorCoeff Y k := by
            dsimp only [cSeq]; rw [show 3 * ((k - 2 * 4) / 3) + 2 * 4 = k by omega]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk4),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            hc]
          ring
    · by_cases hk : k < 10
      · interval_cases k
        · simpa [aSeq, bSeq, cSeq] using hvan 0 (by decide)
        · simpa [aSeq, bSeq, cSeq] using hvan 1 (by decide)
        · simpa [aSeq, bSeq, cSeq] using hvan 2 (by decide)
        · simpa [aSeq, bSeq, cSeq] using hvan 3 (by decide)
        · simpa [aSeq, bSeq, cSeq] using hvan 4 (by decide)
        · simpa [aSeq, bSeq, cSeq] using haq
        · simp [aSeq, bSeq, cSeq]
        · simpa [aSeq, bSeq, cSeq] using hmiss
        · simp [aSeq, bSeq, cSeq]
        · simp [aSeq, bSeq, cSeq]
      · have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
        rcases hmod with hm | hm | hm
        · have h0 : 3 ∣ k := Nat.dvd_of_mod_eq_zero hm
          have h1 : ¬ (5 ≤ k ∧ 3 ∣ (k - 5)) := fun h ↦ by omega
          have h2 : ¬ (2 * 5 ≤ k ∧ 3 ∣ (k - 2 * 5)) := fun h ↦ by omega
          have hk5 : k ≠ 5 := by omega
          have ha : aSeq (k / 3) = taylorCoeff Y k := by
            dsimp only [aSeq]
            rw [ite_eq_right_iff.mpr (fun hlt ↦ by omega), show 3 * (k / 3) = k by omega]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk5),
            ite_eq_left_iff.mpr (fun h ↦ absurd h0 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), ha]
          ring
        · have h0 : ¬ (3 ∣ k) := by omega
          have h1 : ¬ (5 ≤ k ∧ 3 ∣ (k - 5)) := fun h ↦ by omega
          have h2 : 2 * 5 ≤ k ∧ 3 ∣ (k - 2 * 5) := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
          have hk5 : k ≠ 5 := by omega
          have hc : cSeq ((k - 2 * 5) / 3) = taylorCoeff Y k := by
            dsimp only [cSeq]; rw [show 3 * ((k - 2 * 5) / 3) + 2 * 5 = k by omega]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk5),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h0),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h1), ite_eq_left_iff.mpr (fun h ↦ absurd h2 h),
            hc]
          ring
        · have h0 : ¬ (3 ∣ k) := by omega
          have h1 : 5 ≤ k ∧ 3 ∣ (k - 5) := ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega)⟩
          have h2 : ¬ (2 * 5 ≤ k ∧ 3 ∣ (k - 2 * 5)) := fun h ↦ by omega
          have hk5 : k ≠ 5 := by omega
          have hb : bSeq ((k - 5) / 3) = taylorCoeff Y k := by
            dsimp only [bSeq]
            rw [ite_eq_right_iff.mpr (fun h0 ↦ by omega), show 3 * ((k - 5) / 3) + 5 = k by omega]
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk5),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h0), ite_eq_left_iff.mpr (fun h ↦ absurd h1 h),
            ite_eq_right_iff.mpr (fun h ↦ absurd h h2), hb]
          ring
  let r : ℝ → ℝ := fun w ↦ Y w - G w
  have hr_cd : ContDiffAt ℝ ∞ r 0 := hY.sub hG_cd
  have hr_flat : ContDiff.IsFlatDerivAt r 0 := isFlatDerivAt_sub_of_taylorCoeff_eq hY hG_cd hG_tc
  have hflat : IsCurveAEquivAt (fun w ↦ toLp 2 ![w ^ 3, Y w])
      (fun w ↦ toLp 2 ![w ^ 3, G w]) 0 0 := by
    have hderiv_lb : ∃ δ > (0 : ℝ), ∃ c' > (0 : ℝ), ∃ d : ℕ,
        ∀ s : ℝ, |s| < δ → s ≠ 0 → c' * |s| ^ d ≤ deriv (fun t : ℝ ↦ t ^ 3) s :=
      ⟨1, one_pos, 3, by norm_num, 2, fun s _ _ ↦ by
        rw [(hasDerivAt_pow 3 s).deriv]; simp [sq_abs]⟩
    have h := isCurveAEquivAt_of_flat_perturbation_fst (X := fun w : ℝ ↦ w ^ 3)
      (Y := G) (r₁ := fun _ ↦ 0) (r₂ := r)
      (contDiffAt_id.pow 3) (by simp)
      contDiffAt_const (ContDiff.isFlatDerivAt_zero 0) hr_cd hr_flat hderiv_lb
    refine h.congr_left (Eventually.of_forall fun w ↦ ?_)
    ext i; fin_cases i <;> simp [r]
  let π₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let π₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  let Φ : ℝ² → ℝ² := fun p ↦
    toLp 2 ![π₀ p, π₁ p + A (π₀ p) + π₁ p * B (π₀ p) + π₁ p ^ 2 * C (π₀ p)]
  have hΦ0 : Φ 0 = 0 := by ext i; fin_cases i <;> simp [Φ, π₀, π₁, hA0]
  have hΦ_cd : ContDiffAt ℝ ∞ Φ 0 := contDiffAt_toLp_fin2 π₀.contDiff.contDiffAt
    (((π₁.contDiff.contDiffAt.add (hA_cd.contDiffAt.comp (0 : ℝ²) π₀.contDiff.contDiffAt)).add
      (π₁.contDiff.contDiffAt.mul (hB_cd.contDiffAt.comp (0 : ℝ²) π₀.contDiff.contDiffAt))).add
      ((π₁.contDiff.contDiffAt.pow 2).mul
        (hC_cd.contDiffAt.comp (0 : ℝ²) π₀.contDiff.contDiffAt)))
  have hΦ_fd : HasFDerivAt Φ (ContinuousLinearEquiv.refl ℝ ℝ² : ℝ² →L[ℝ] ℝ²) 0 := by
    have hA_da : HasDerivAt A 0 0 := by
      have h := ((hA_cd.contDiffAt (x := (0 : ℝ))).differentiableAt (by simp)).hasDerivAt
      rwa [hdA0] at h
    have hAπ₀ : HasFDerivAt (fun p : ℝ² ↦ A (π₀ p)) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      simpa [π₀, Function.comp_def] using hA_da.comp_hasFDerivAt (0 : ℝ²) π₀.hasFDerivAt
    have hB_da : DifferentiableAt ℝ (fun p : ℝ² ↦ B (π₀ p)) 0 :=
      (hB_cd.contDiffAt.comp (0 : ℝ²) π₀.contDiff.contDiffAt |>.of_le (by simp)).differentiableAt
        one_ne_zero
    have hC_da : DifferentiableAt ℝ (fun p : ℝ² ↦ C (π₀ p)) 0 :=
      (hC_cd.contDiffAt.comp (0 : ℝ²) π₀.contDiff.contDiffAt |>.of_le (by simp)).differentiableAt
        one_ne_zero
    have htermB : HasFDerivAt (fun p : ℝ² ↦ π₁ p * B (π₀ p)) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      have h := π₁.hasFDerivAt.fun_mul hB_da.hasFDerivAt
      simpa [π₀, hB0] using h
    have hπ₁_sq : HasFDerivAt (fun p : ℝ² ↦ π₁ p ^ 2) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      have h := (π₁.hasFDerivAt (x := (0 : ℝ²))).pow 2
      simpa using h
    have htermC : HasFDerivAt (fun p : ℝ² ↦ π₁ p ^ 2 * C (π₀ p)) (0 : ℝ² →L[ℝ] ℝ) 0 := by
      have h := hπ₁_sq.fun_mul hC_da.hasFDerivAt
      simpa [π₁] using h
    have h2 : HasFDerivAt
        (fun p : ℝ² ↦ π₁ p + A (π₀ p) + π₁ p * B (π₀ p) + π₁ p ^ 2 * C (π₀ p)) π₁ 0 := by
      simpa using ((π₁.hasFDerivAt.fun_add hAπ₀).fun_add htermB).fun_add htermC
    refine (hasFDerivAt_toLp_fin2 π₀.hasFDerivAt h2).congr_fderiv ?_
    ext v i; fin_cases i <;> simp [π₀, π₁]
  have hcusp0 : cuspModel 3 q 0 = 0 := by
    have hq0 : q ≠ 0 := by rcases hq with rfl | rfl <;> decide
    ext i; fin_cases i <;> simp [cuspModel_apply_zero, cuspModel_apply_one, zero_pow hq0]
  have hΦ_eqv : IsCurveAEquivAt (cuspModel 3 q) (Φ ∘ cuspModel 3 q) 0 0 :=
    isCurveAEquivAt_comp_target hcusp0 hΦ0 hΦ_cd hΦ_fd
  have hΦ_comp : Φ ∘ cuspModel 3 q = fun w ↦ toLp 2 ![w ^ 3, G w] := by
    ext w i; fin_cases i
    · simp [Φ, π₀, PiLp.proj_apply, cuspModel_apply_zero]
    · simp only [Function.comp_apply, Φ, π₀, π₁, PiLp.proj_apply, cuspModel_apply_zero,
        cuspModel_apply_one, ofLp_toLp, G]
      rw [← pow_mul, mul_comm q 2]
  rw [hΦ_comp] at hΦ_eqv
  exact hflat.trans (contDiffAt_toLp_fin2 (contDiffAt_id.pow 3) hY).continuousAt
    (hΦ_eqv.symm (contDiff_cuspModel 3 q).continuous.continuousAt)

/-- Full normal-form reduction for `(s ^ 3, Y s)` when `q ∈ {4, 5}`, `Y` vanishes through order
`q - 1`, and `taylorCoeff Y q ≠ 0`. Eliminates the single non-semigroup term `2 * q - 3` via
`s = u + c * u ^ (q - 2)` and the linear shear `(x, y) ↦ (x - 3 c y, y)`, then invokes
`cusp3q_of_missing_zero`. -/
private lemma cusp3q_normalForm {q : ℕ} (hq : q = 4 ∨ q = 5) {Y : ℝ → ℝ}
    (hY : ContDiffAt ℝ ∞ Y 0)
    (hvan : ∀ k < q, taylorCoeff Y k = 0)
    (haq : taylorCoeff Y q ≠ 0) :
    IsCurveAEquivAt (fun s ↦ toLp 2 ![s ^ 3, Y s]) (cuspModel 3 q) 0 0 := by
  let sc : ℝ := (taylorCoeff Y q)⁻¹
  have hsc : sc ≠ 0 := inv_ne_zero haq
  let Y₁ : ℝ → ℝ := fun s ↦ sc * Y s
  have hY₁_cd : ContDiffAt ℝ ∞ Y₁ 0 := contDiffAt_const.mul hY
  have hY₁_van : ∀ k < q, taylorCoeff Y₁ k = 0 := fun k hk ↦ by
    rw [taylorCoeff_const_mul, hvan k hk, mul_zero]
  have hY₁_q : taylorCoeff Y₁ q = 1 := by
    rw [taylorCoeff_const_mul]; exact inv_mul_cancel₀ haq
  have hY0 : Y 0 = 0 := by
    simpa [iteratedDeriv_zero] using (taylorCoeff_eq_zero_iff Y 0).mp (hvan 0 (by omega))
  have hscale : IsCurveAEquivAt (fun s ↦ toLp 2 ![s ^ 3, Y s])
      (fun s ↦ toLp 2 ![s ^ 3, Y₁ s]) 0 0 := by
    have h0 : toLp 2 ![(0 : ℝ) ^ 3, Y 0] = 0 := by ext i; fin_cases i <;> simp [hY0]
    have hcomp : (scaleSndEquiv sc hsc) ∘ (fun s ↦ toLp 2 ![s ^ 3, Y s]) =
        fun s ↦ toLp 2 ![s ^ 3, Y₁ s] := by
      ext s i; fin_cases i <;> simp [scaleSndEquiv_apply, Y₁]
    rw [← hcomp]; exact isCurveAEquivAt_comp_linear (scaleSndEquiv sc hsc) h0
  let c : ℝ := -(taylorCoeff Y₁ (2 * q - 3)) / (q : ℝ)
  let sMap : ℝ → ℝ := fun u ↦ u + c * u ^ (q - 2)
  have hs_cd : ContDiffAt ℝ ∞ sMap 0 :=
    contDiffAt_id.add (contDiffAt_const.mul (contDiffAt_id.pow (q - 2)))
  have hs0 : sMap 0 = 0 := by
    simp [sMap, zero_pow (by rcases hq with rfl | rfl <;> omega : q - 2 ≠ 0)]
  have hs_deriv : deriv sMap 0 = 1 := by
    have hd : HasDerivAt sMap (1 + c * ((q - 2 : ℕ) * (0 : ℝ) ^ (q - 2 - 1))) 0 :=
      (hasDerivAt_id (0 : ℝ)).add ((hasDerivAt_pow (q - 2) (0 : ℝ)).const_mul c)
    rw [hd.deriv]; rcases hq with rfl | rfl <;> simp
  let k₁ : ℝ → ℝ² := fun s ↦ toLp 2 ![s ^ 3, Y₁ s]
  let h_c : ℝ → ℝ² := (shearFstEquiv (-3 * c)) ∘ (k₁ ∘ sMap)
  have hk₁_cd : ContDiffAt ℝ ∞ k₁ 0 := contDiffAt_toLp_fin2 (contDiffAt_id.pow 3) hY₁_cd
  have hks_cd : ContDiffAt ℝ ∞ (k₁ ∘ sMap) 0 :=
    (by rwa [hs0] : ContDiffAt ℝ ∞ k₁ (sMap 0)).comp 0 hs_cd
  have hh_c_cd : ContDiffAt ℝ ∞ h_c 0 :=
    (shearFstEquiv (-3 * c)).contDiff.contDiffAt.comp 0 hks_cd
  let X_new : ℝ → ℝ := fun u ↦ h_c u 0
  let Y_mid : ℝ → ℝ := fun u ↦ h_c u 1
  have hX_new_eq : X_new = fun u ↦ sMap u ^ 3 + (-3 * c) * Y₁ (sMap u) := by
    ext u; simp [X_new, h_c, k₁, shearFstEquiv_apply]
  have hY_mid_eq : Y_mid = fun u ↦ Y₁ (sMap u) := by
    ext u; simp [Y_mid, h_c, k₁, shearFstEquiv_apply]
  have hY_mid_cd : ContDiffAt ℝ ∞ Y_mid 0 := by
    rw [hY_mid_eq]; exact (by rwa [hs0] : ContDiffAt ℝ ∞ Y₁ (sMap 0)).comp 0 hs_cd
  have hs_tc (j : ℕ) : taylorCoeff sMap j =
      (if j = 1 then 1 else 0) + c * (if j = q - 2 then 1 else 0) := by
    have hj_le : ((j : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    have hsplit : taylorCoeff sMap j =
        taylorCoeff (fun u : ℝ ↦ u) j + taylorCoeff (fun u : ℝ ↦ c * u ^ (q - 2)) j :=
      taylorCoeff_add (contDiffAt_id.of_le hj_le)
        ((contDiffAt_const.mul (contDiffAt_id.pow (q - 2))).of_le hj_le)
    rw [hsplit, taylorCoeff_const_mul,
      show (fun u : ℝ ↦ u) = fun u : ℝ ↦ u ^ 1 by ext; simp,
      taylorCoeff_pow_nat 1 j, taylorCoeff_pow_nat (q - 2) j]
  have hs_tc0 : taylorCoeff sMap 0 = 0 := by rw [hs_tc 0]; rcases hq with rfl | rfl <;> simp
  have hs_tc1 : taylorCoeff sMap 1 = 1 := by rw [hs_tc 1]; rcases hq with rfl | rfl <;> simp
  have hY_mid_van : (∀ k < q, taylorCoeff Y_mid k = 0) ∧ taylorCoeff Y_mid q = 1 := by
    rw [hY_mid_eq]
    have h := taylorCoeff_comp_of_vanish hY₁_cd hs_cd hs0 hY₁_van
    exact ⟨h.1, by rw [h.2, hY₁_q, hs_deriv]; simp⟩
  have hspow_diag (a : ℕ → ℝ) (ha0 : a 0 = 0) (m : ℕ) :
      seqPow a m m = a 1 ^ m := seqPow_self ha0 m
  have hspow_lt (a : ℕ → ℝ) (ha0 : a 0 = 0) {m k : ℕ} (hk : k < m) :
      seqPow a m k = 0 := seqPow_eq_zero_of_lt ha0 hk
  have hspow_shift {a : ℕ → ℝ} (ha0 : a 0 = 0) (ha1 : a 1 = 1) (m n : ℕ) :
      seqPow a m (m + n + 1) =
        (m : ℝ) * a (n + 2) + seqPow (fun j ↦ if j ≤ n + 1 then a j else 0) m (m + n + 1) :=
    seqPow_succ_shift ha0 ha1 m n
  have hY_mid_miss : taylorCoeff Y_mid (2 * q - 3) = 0 := by
    rw [hY_mid_eq, taylorCoeff_comp_eq_sum hY₁_cd hs_cd hs0 (2 * q - 3)]
    rcases hq with rfl | rfl
    · have hs_tc2 : taylorCoeff sMap 2 = c := by rw [hs_tc 2]; simp
      have hsp45 : seqPow (taylorCoeff sMap) 4 5 = 4 * c := by
        rw [show (5 : ℕ) = 4 + 0 + 1 by rfl, hspow_shift hs_tc0 hs_tc1 4 0, hs_tc2]
        have hz : seqPow (fun j ↦ if j ≤ 1 then taylorCoeff sMap j else 0) 4 5 = 0 :=
          seqPow_eq_zero_of_gt_mul 1 (fun j hj ↦ by simp [show ¬(j ≤ 1) by omega]) (by decide)
        rw [hz]; norm_num
      have hsp55 : seqPow (taylorCoeff sMap) 5 5 = 1 := by
        rw [hspow_diag _ hs_tc0 5, hs_tc1, one_pow]
      rw [show 2 * 4 - 3 = 5 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      rw [hY₁_van 0 (by decide), hY₁_van 1 (by decide), hY₁_van 2 (by decide),
        hY₁_van 3 (by decide), hY₁_q, hsp45, hsp55]
      simp only [c]; ring
    · have hs_tc2 : taylorCoeff sMap 2 = 0 := by rw [hs_tc 2]; simp
      have hs_tc3 : taylorCoeff sMap 3 = c := by rw [hs_tc 3]; simp
      have hsp57 : seqPow (taylorCoeff sMap) 5 7 = 5 * c := by
        rw [show (7 : ℕ) = 5 + 1 + 1 by rfl, hspow_shift hs_tc0 hs_tc1 5 1, hs_tc3]
        have hz : seqPow (fun j ↦ if j ≤ 2 then taylorCoeff sMap j else 0) 5 7 = 0 :=
          seqPow_eq_zero_of_gt_mul 1 (fun j hj ↦ by
            split_ifs with hle
            · have : j = 2 := by omega
              subst this; exact hs_tc2
            · rfl) (by decide)
        rw [hz]; norm_num
      have hsp67 : seqPow (taylorCoeff sMap) 6 7 = 0 := by
        rw [show (7 : ℕ) = 6 + 0 + 1 by rfl, hspow_shift hs_tc0 hs_tc1 6 0, hs_tc2]
        have hz : seqPow (fun j ↦ if j ≤ 1 then taylorCoeff sMap j else 0) 6 7 = 0 :=
          seqPow_eq_zero_of_gt_mul 1 (fun j hj ↦ by simp [show ¬(j ≤ 1) by omega]) (by decide)
        rw [hz]; norm_num
      have hsp77 : seqPow (taylorCoeff sMap) 7 7 = 1 := by
        rw [hspow_diag _ hs_tc0 7, hs_tc1, one_pow]
      rw [show 2 * 5 - 3 = 7 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      rw [hY₁_van 0 (by decide), hY₁_van 1 (by decide), hY₁_van 2 (by decide),
        hY₁_van 3 (by decide), hY₁_van 4 (by decide), hY₁_q, hsp57, hsp67, hsp77]
      simp only [c]; ring
  have hX_tc (k : ℕ) (hk : k ≤ q) : taylorCoeff X_new k = if k = 3 then 1 else 0 := by
    have hk_le : ((k : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
    rw [hX_new_eq, taylorCoeff_add ((hs_cd.pow 3).of_le hk_le)
      ((contDiffAt_const.mul (by rwa [← hY_mid_eq])).of_le hk_le),
      taylorCoeff_const_mul, ← hY_mid_eq, taylorCoeff_pow (hs_cd.of_le hk_le) 3]
    rcases hq with rfl | rfl
    · interval_cases k
      · rw [hspow_lt _ hs_tc0 (by decide), hY_mid_van.1 0 (by decide)]; simp
      · rw [hspow_lt _ hs_tc0 (by decide), hY_mid_van.1 1 (by decide)]; simp
      · rw [hspow_lt _ hs_tc0 (by decide), hY_mid_van.1 2 (by decide)]; simp
      · rw [hspow_diag _ hs_tc0 3, hs_tc1, hY_mid_van.1 3 (by decide)]; simp
      · have hsp34 : seqPow (taylorCoeff sMap) 3 4 = 3 * c := by
          have hs_tc2 : taylorCoeff sMap 2 = c := by rw [hs_tc 2]; simp
          rw [show (4 : ℕ) = 3 + 0 + 1 by rfl, hspow_shift hs_tc0 hs_tc1 3 0, hs_tc2]
          have hz : seqPow (fun j ↦ if j ≤ 1 then taylorCoeff sMap j else 0) 3 4 = 0 :=
            seqPow_eq_zero_of_gt_mul 1 (fun j hj ↦ by simp [show ¬(j ≤ 1) by omega]) (by decide)
          rw [hz]; norm_num
        rw [hsp34, hY_mid_van.2]
        simp only [show (4 : ℕ) ≠ 3 by decide, ↓reduceIte]; ring
    · interval_cases k
      · rw [hspow_lt _ hs_tc0 (by decide), hY_mid_van.1 0 (by decide)]; simp
      · rw [hspow_lt _ hs_tc0 (by decide), hY_mid_van.1 1 (by decide)]; simp
      · rw [hspow_lt _ hs_tc0 (by decide), hY_mid_van.1 2 (by decide)]; simp
      · rw [hspow_diag _ hs_tc0 3, hs_tc1, hY_mid_van.1 3 (by decide)]; simp
      · have hs_tc2 : taylorCoeff sMap 2 = 0 := by rw [hs_tc 2]; simp
        have hsp34 : seqPow (taylorCoeff sMap) 3 4 = 0 := by
          rw [show (4 : ℕ) = 3 + 0 + 1 by rfl, hspow_shift hs_tc0 hs_tc1 3 0, hs_tc2]
          have hz : seqPow (fun j ↦ if j ≤ 1 then taylorCoeff sMap j else 0) 3 4 = 0 :=
            seqPow_eq_zero_of_gt_mul 1 (fun j hj ↦ by simp [show ¬(j ≤ 1) by omega]) (by decide)
          rw [hz]; norm_num
        rw [hsp34, hY_mid_van.1 4 (by decide)]; simp
      · have hs_tc2 : taylorCoeff sMap 2 = 0 := by rw [hs_tc 2]; simp
        have hs_tc3 : taylorCoeff sMap 3 = c := by rw [hs_tc 3]; simp
        have hsp35 : seqPow (taylorCoeff sMap) 3 5 = 3 * c := by
          rw [show (5 : ℕ) = 3 + 1 + 1 by rfl, hspow_shift hs_tc0 hs_tc1 3 1, hs_tc3]
          have hz : seqPow (fun j ↦ if j ≤ 2 then taylorCoeff sMap j else 0) 3 5 = 0 :=
            seqPow_eq_zero_of_gt_mul 1 (fun j hj ↦ by
              split_ifs with hle
              · have : j = 2 := by omega
                subst this; exact hs_tc2
              · rfl) (by decide)
          rw [hz]; norm_num
        rw [hsp35, hY_mid_van.2]
        simp only [show (5 : ℕ) ≠ 3 by decide, ↓reduceIte]; ring
  have hX_van : ∀ k < 3, iteratedDeriv k X_new 0 = 0 := fun k hk ↦
    (taylorCoeff_eq_zero_iff X_new k).mp (by
      rw [hX_tc k (by rcases hq with rfl | rfl <;> omega)]; simp [Nat.ne_of_lt hk])
  have hX_3 : iteratedDeriv 3 X_new 0 = (3 ! : ℝ) := by
    have h := hX_tc 3 (by rcases hq with rfl | rfl <;> omega)
    simp only [↓reduceIte, taylorCoeff_apply] at h
    have hfac : (3 ! : ℝ) ≠ 0 := by norm_num
    field_simp [hfac] at h; linarith
  obtain ⟨σ, τ, hσ0, hσ_cd, hσ_pos, hσX, hτ0, hτ_cd, hτ', hστ, hhtau⟩ :=
    exists_pow_reparam_first_coord (p := 3) (by decide) hh_c_cd hX_van hX_3
  have hσ_tc0 : taylorCoeff σ 0 = 0 := by simpa [iteratedDeriv_zero] using hσ0
  have hσ_tc1 : taylorCoeff σ 1 = 1 := by
    have h3 := taylorCoeff_congr_eventuallyEq hσX 3
    rw [taylorCoeff_pow (hσ_cd.of_le (by simp)) 3, seqPow_self hσ_tc0 3,
      show (fun t ↦ h_c t 0) = X_new from rfl,
      hX_tc 3 (by rcases hq with rfl | rfl <;> omega)] at h3
    simp only [↓reduceIte] at h3
    have hpos : 0 < taylorCoeff σ 1 := by simpa [iteratedDeriv_one] using hσ_pos
    nlinarith [sq_nonneg (taylorCoeff σ 1 - 1)]
  have hσ_tc2 : taylorCoeff σ 2 = 0 := by
    have h4 := taylorCoeff_congr_eventuallyEq hσX 4
    rw [taylorCoeff_pow (hσ_cd.of_le (by simp)) 3, show (fun t ↦ h_c t 0) = X_new from rfl,
      hX_tc 4 (by rcases hq with rfl | rfl <;> omega)] at h4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, seqPow_succ_apply, seqPow_zero_apply,
      seqMul_apply, hσ_tc0, hσ_tc1] at h4
    norm_num at h4; rw [taylorCoeff_apply]; norm_num; linarith
  have hσ_tc3 : q = 5 → taylorCoeff σ 3 = 0 := fun hq5 ↦ by
    have h5 := taylorCoeff_congr_eventuallyEq hσX 5
    rw [taylorCoeff_pow (hσ_cd.of_le (by simp)) 3, show (fun t ↦ h_c t 0) = X_new from rfl,
      hX_tc 5 (by omega)] at h5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, seqPow_succ_apply, seqPow_zero_apply,
      seqMul_apply, hσ_tc0, hσ_tc1, hσ_tc2] at h5
    norm_num at h5; rw [taylorCoeff_apply]; norm_num; linarith
  have hτ_tc0 : taylorCoeff τ 0 = 0 := by simpa [iteratedDeriv_zero] using hτ0
  have hτ_tc1 : taylorCoeff τ 1 = 1 := by
    have h1 := taylorCoeff_congr_eventuallyEq hστ 1
    rw [taylorCoeff_comp_eq_sum hσ_cd hτ_cd hτ0 1,
      show (fun s : ℝ ↦ s) = fun s : ℝ ↦ s ^ 1 by ext; simp, taylorCoeff_pow_nat 1 1] at h1
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, seqPow_succ_apply, seqPow_zero_apply,
      seqMul_apply, hσ_tc0, hσ_tc1, hτ_tc0] at h1
    norm_num at h1; rw [taylorCoeff_apply]; norm_num; linarith
  have hτ_tc2 : taylorCoeff τ 2 = 0 := by
    have h2 := taylorCoeff_congr_eventuallyEq hστ 2
    rw [taylorCoeff_comp_eq_sum hσ_cd hτ_cd hτ0 2,
      show (fun s : ℝ ↦ s) = fun s : ℝ ↦ s ^ 1 by ext; simp, taylorCoeff_pow_nat 1 2] at h2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, seqPow_succ_apply, seqPow_zero_apply,
      seqMul_apply, hσ_tc0, hσ_tc1, hσ_tc2, hτ_tc0, hτ_tc1] at h2
    norm_num at h2; rw [taylorCoeff_apply]; norm_num; linarith
  have hτ_tc3 : q = 5 → taylorCoeff τ 3 = 0 := fun hq5 ↦ by
    have h3 := taylorCoeff_congr_eventuallyEq hστ 3
    rw [taylorCoeff_comp_eq_sum hσ_cd hτ_cd hτ0 3,
      show (fun s : ℝ ↦ s) = fun s : ℝ ↦ s ^ 1 by ext; simp, taylorCoeff_pow_nat 1 3] at h3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, seqPow_succ_apply, seqPow_zero_apply,
      seqMul_apply, hσ_tc0, hσ_tc1, hσ_tc2, hσ_tc3 hq5, hτ_tc0, hτ_tc1, hτ_tc2] at h3
    norm_num at h3; rw [taylorCoeff_apply]; norm_num; linarith
  let Y_new : ℝ → ℝ := fun w ↦ Y_mid (τ w)
  have hY_new_cd : ContDiffAt ℝ ∞ Y_new 0 :=
    (by rwa [hτ0] : ContDiffAt ℝ ∞ Y_mid (τ 0)).comp 0 hτ_cd
  have hτ_deriv1 : deriv τ 0 = 1 := by simpa [iteratedDeriv_one] using hτ_tc1
  have hY_new_van := taylorCoeff_comp_of_vanish hY_mid_cd hτ_cd hτ0 hY_mid_van.1
  have hY_new_q : taylorCoeff Y_new q = 1 := by
    rw [hY_new_van.2, hY_mid_van.2, hτ_deriv1]; simp
  have hY_new_miss : taylorCoeff Y_new (2 * q - 3) = 0 := by
    rw [taylorCoeff_comp_eq_sum hY_mid_cd hτ_cd hτ0 (2 * q - 3)]
    rcases hq with rfl | rfl
    · have htp45 : seqPow (taylorCoeff τ) 4 5 = 0 := by
        rw [show (5 : ℕ) = 4 + 0 + 1 by rfl, hspow_shift hτ_tc0 hτ_tc1 4 0, hτ_tc2]
        have hz : seqPow (fun j ↦ if j ≤ 1 then taylorCoeff τ j else 0) 4 5 = 0 :=
          seqPow_eq_zero_of_gt_mul 1 (fun j hj ↦ by simp [show ¬(j ≤ 1) by omega]) (by decide)
        rw [hz]; norm_num
      have htp55 : seqPow (taylorCoeff τ) 5 5 = 1 := by
        rw [hspow_diag _ hτ_tc0 5, hτ_tc1, one_pow]
      rw [show 2 * 4 - 3 = 5 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero]
      rw [hY_mid_van.1 0 (by decide), hY_mid_van.1 1 (by decide), hY_mid_van.1 2 (by decide),
        hY_mid_van.1 3 (by decide), hY_mid_van.2, hY_mid_miss, htp45, htp55]
      norm_num
    · have htp57 : seqPow (taylorCoeff τ) 5 7 = 0 := by
        rw [show (7 : ℕ) = 5 + 1 + 1 by rfl, hspow_shift hτ_tc0 hτ_tc1 5 1, hτ_tc3 rfl]
        have hz : seqPow (fun j ↦ if j ≤ 2 then taylorCoeff τ j else 0) 5 7 = 0 :=
          seqPow_eq_zero_of_gt_mul 1 (fun j hj ↦ by
            split_ifs with hle
            · have : j = 2 := by omega
              subst this; exact hτ_tc2
            · rfl) (by decide)
        rw [hz]; norm_num
      have htp67 : seqPow (taylorCoeff τ) 6 7 = 0 := by
        rw [show (7 : ℕ) = 6 + 0 + 1 by rfl, hspow_shift hτ_tc0 hτ_tc1 6 0, hτ_tc2]
        have hz : seqPow (fun j ↦ if j ≤ 1 then taylorCoeff τ j else 0) 6 7 = 0 :=
          seqPow_eq_zero_of_gt_mul 1 (fun j hj ↦ by simp [show ¬(j ≤ 1) by omega]) (by decide)
        rw [hz]; norm_num
      have htp77 : seqPow (taylorCoeff τ) 7 7 = 1 := by
        rw [hspow_diag _ hτ_tc0 7, hτ_tc1, one_pow]
      rw [show 2 * 5 - 3 = 7 by rfl, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      rw [hY_mid_van.1 0 (by decide), hY_mid_van.1 1 (by decide), hY_mid_van.1 2 (by decide),
        hY_mid_van.1 3 (by decide), hY_mid_van.1 4 (by decide), hY_mid_van.2, hY_mid_miss,
        htp57, htp67, htp77]
      norm_num
  have hfinal : IsCurveAEquivAt (fun w ↦ toLp 2 ![w ^ 3, Y_new w]) (cuspModel 3 q) 0 0 :=
    cusp3q_of_missing_zero hq hY_new_cd hY_new_van.1 hY_new_q hY_new_miss
  have hk₁_reparam : IsCurveAEquivAt k₁ (k₁ ∘ sMap) 0 0 := by
    have h1 : IsCurveAEquivAt (k₁ ∘ sMap) k₁ 0 0 := by
      rw [IsCurveAEquivAt.comp_reparam_iff hs_cd (by rw [hs_deriv]; exact one_ne_zero), hs0]
      exact IsCurveAEquivAt.refl k₁ 0
    exact h1.symm hks_cd.continuousAt
  have hY₁0 : Y₁ 0 = 0 := by
    simpa [iteratedDeriv_zero] using (taylorCoeff_eq_zero_iff Y₁ 0).mp (hY₁_van 0 (by omega))
  have hks0 : (k₁ ∘ sMap) 0 = 0 := by ext i; fin_cases i <;> simp [k₁, hs0, hY₁0]
  have hshear : IsCurveAEquivAt (k₁ ∘ sMap) h_c 0 0 :=
    isCurveAEquivAt_comp_linear (shearFstEquiv (-3 * c)) hks0
  have htau_eqv : IsCurveAEquivAt h_c (fun w ↦ toLp 2 ![w ^ 3, Y_new w]) 0 0 := by
    have h1 : IsCurveAEquivAt (h_c ∘ τ) h_c 0 0 := by
      rw [IsCurveAEquivAt.comp_reparam_iff hτ_cd hτ', hτ0]; exact IsCurveAEquivAt.refl h_c 0
    have h1' : IsCurveAEquivAt h_c (h_c ∘ τ) 0 0 :=
      h1.symm ((by rwa [hτ0] : ContDiffAt ℝ ∞ h_c (τ 0)).comp 0 hτ_cd).continuousAt
    exact h1'.congr_right hhtau
  have hk_cont : ContinuousAt (fun s : ℝ ↦ toLp 2 ![s ^ 3, Y s]) 0 :=
    (contDiffAt_toLp_fin2 (contDiffAt_id.pow 3) hY).continuousAt
  exact (((hscale.trans hk_cont hk₁_reparam).trans hk_cont hshear).trans hk_cont htau_eqv).trans
    hk_cont hfinal

end NormalFormReductions

/-! ### 3. Finite-jet normal-form classifications -/

section Classifications

/-- **$(2, 3)$-cusp recognition (sufficiency)**: a smooth planar curve germ at $t_0$ with
$f'(t_0) = 0$, $f''(t_0) \neq 0$, and $\det(f''(t_0), f'''(t_0)) \neq 0$ is a $(2, 3)$-cusp. -/
theorem isCusp32At_of_jet {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (h1 : deriv f t₀ = 0) (h2 : iteratedDeriv 2 f t₀ ≠ 0)
    (hdet : curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) ≠ 0) :
    IsCusp32At f t₀ := by
  rw [isCusp32At_def]
  obtain ⟨Y, hY_cd, heqv, hvan, h3, _⟩ := reduce_to_pow_fst (p := 2) le_rfl hf
    (fun k hk1 hk2 ↦ by
      have hk_eq : k = 1 := by omega
      subst hk_eq; rw [iteratedDeriv_one]; exact h1) h2
  exact heqv.trans hf.continuousAt
    (cusp2q_normalForm (Or.inl rfl) hY_cd hvan (fun h35 ↦ by cases h35) (h3 hdet))

/-- **$(2, 3)$-cusp finite-jet characterization**: a continuous planar curve germ $(f, t_0)$ is
locally smoothly $\mathcal{A}$-equivalent to $(t^2, t^3)$ at $0$ if and only if $f$ is $C^\infty$
at $t_0$, $f'(t_0) = 0$, $f''(t_0) \neq 0$, and $\det(f''(t_0), f'''(t_0)) \neq 0$. -/
theorem isCusp32At_iff {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    IsCusp32At f t₀ ↔
      ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ ≠ 0 ∧
        curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) ≠ 0 :=
  ⟨fun h ↦ h.jet_nec hf, fun ⟨hcd, h1, h2, hdet⟩ ↦ isCusp32At_of_jet hcd h1 h2 hdet⟩

/-- **$(3, 4)$-cusp recognition (sufficiency)**: a smooth planar curve germ at $t_0$ with
$f'(t_0) = f''(t_0) = 0$, $f'''(t_0) \neq 0$, and $\det(f'''(t_0), f^{(4)}(t_0)) \neq 0$ is a
$(3, 4)$-cusp. -/
theorem isCusp43At_of_jet {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (h1 : deriv f t₀ = 0) (h2 : iteratedDeriv 2 f t₀ = 0)
    (h3 : iteratedDeriv 3 f t₀ ≠ 0)
    (hdet : curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) ≠ 0) :
    IsCusp43At f t₀ := by
  rw [isCusp43At_def]
  obtain ⟨Y, hY_cd, heqv, hvan, h4, _⟩ := reduce_to_pow_fst (p := 3) (by decide) hf
    (fun k hk1 hk3 ↦ by
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · rw [iteratedDeriv_one]; exact h1
      · exact h2) h3
  exact heqv.trans hf.continuousAt
    (cusp3q_normalForm (Or.inl rfl) hY_cd (fun k hk ↦ hvan k (Nat.lt_succ_iff.mp hk)) (h4 hdet))

/-- **$(3, 4)$-cusp finite-jet characterization**: a continuous planar curve germ $(f, t_0)$ is
locally smoothly $\mathcal{A}$-equivalent to $(t^3, t^4)$ at $0$ if and only if $f$ is $C^\infty$
at $t_0$, $f'(t_0) = f''(t_0) = 0$, $f'''(t_0) \neq 0$, and
$\det(f'''(t_0), f^{(4)}(t_0)) \neq 0$. -/
theorem isCusp43At_iff {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    IsCusp43At f t₀ ↔
      ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧
        iteratedDeriv 3 f t₀ ≠ 0 ∧
        curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) ≠ 0 :=
  ⟨fun h ↦ h.jet_nec hf, fun ⟨hcd, h1, h2, h3, hdet⟩ ↦ isCusp43At_of_jet hcd h1 h2 h3 hdet⟩

/-- **$(2, 5)$-cusp recognition (sufficiency)**: a smooth planar curve germ at $t_0$ with
$f'(t_0) = 0$, $f''(t_0) \neq 0$, $\det(f''(t_0), f'''(t_0)) = 0$, and
$I_{5/2}(f, t_0) \neq 0$ is a $(2, 5)$-cusp. -/
theorem isCusp52At_of_jet {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (h1 : deriv f t₀ = 0) (h2 : iteratedDeriv 2 f t₀ ≠ 0)
    (hdet23 : curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) = 0)
    (hinv : cusp52JetInvariant f t₀ ≠ 0) :
    IsCusp52At f t₀ := by
  rw [isCusp52At_def]
  obtain ⟨Y, hY_cd, heqv, hvan, _, h5⟩ := reduce_to_pow_fst (p := 2) le_rfl hf
    (fun k hk1 hk2 ↦ by
      have hk_eq : k = 1 := by omega
      subst hk_eq; rw [iteratedDeriv_one]; exact h1) h2
  obtain ⟨hY3, _, hY5⟩ := h5 hdet23
  exact heqv.trans hf.continuousAt
    (cusp2q_normalForm (Or.inr rfl) hY_cd hvan (fun _ ↦ hY3) (hY5 rfl hinv))

/-- **$(2, 5)$-cusp finite-jet characterization**: a continuous planar curve germ $(f, t_0)$ is
locally smoothly $\mathcal{A}$-equivalent to $(t^2, t^5)$ at $0$ if and only if $f$ is $C^\infty$
at $t_0$, $f'(t_0) = 0$, $f''(t_0) \neq 0$, $\det(f''(t_0), f'''(t_0)) = 0$, and
$I_{5/2}(f, t_0) \neq 0$. -/
theorem isCusp52At_iff {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    IsCusp52At f t₀ ↔
      ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ ≠ 0 ∧
        curveDet2 (iteratedDeriv 2 f t₀) (iteratedDeriv 3 f t₀) = 0 ∧
        cusp52JetInvariant f t₀ ≠ 0 :=
  ⟨fun h ↦ h.jet_nec hf, fun ⟨hcd, h1, h2, hdet, hinv⟩ ↦ isCusp52At_of_jet hcd h1 h2 hdet hinv⟩

/-- **$(3, 5)$-cusp recognition (sufficiency)**: a smooth planar curve germ at $t_0$ with
$f'(t_0) = f''(t_0) = 0$, $f'''(t_0) \neq 0$, $\det(f'''(t_0), f^{(4)}(t_0)) = 0$, and
$\det(f'''(t_0), f^{(5)}(t_0)) \neq 0$ is a $(3, 5)$-cusp. -/
theorem isCusp53At_of_jet {f : ℝ → ℝ²} {t₀ : ℝ}
    (hf : ContDiffAt ℝ ∞ f t₀) (h1 : deriv f t₀ = 0) (h2 : iteratedDeriv 2 f t₀ = 0)
    (h3 : iteratedDeriv 3 f t₀ ≠ 0)
    (hdet34 : curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) = 0)
    (hdet35 : curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 5 f t₀) ≠ 0) :
    IsCusp53At f t₀ := by
  rw [isCusp53At_def]
  obtain ⟨Y, hY_cd, heqv, hvan, _, h5⟩ := reduce_to_pow_fst (p := 3) (by decide) hf
    (fun k hk1 hk3 ↦ by
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · rw [iteratedDeriv_one]; exact h1
      · exact h2) h3
  obtain ⟨hY4, hY5, _⟩ := h5 hdet34
  refine heqv.trans hf.continuousAt
    (cusp3q_normalForm (Or.inr rfl) hY_cd ?_ (hY5 hdet35))
  intro k hk
  rcases lt_or_eq_of_le (Nat.le_of_lt_succ hk) with hlt | rfl
  · exact hvan k (by omega)
  · exact hY4

/-- **$(3, 5)$-cusp finite-jet characterization**: a continuous planar curve germ $(f, t_0)$ is
locally smoothly $\mathcal{A}$-equivalent to $(t^3, t^5)$ at $0$ if and only if $f$ is $C^\infty$
at $t_0$, $f'(t_0) = f''(t_0) = 0$, $f'''(t_0) \neq 0$, $\det(f'''(t_0), f^{(4)}(t_0)) = 0$,
and $\det(f'''(t_0), f^{(5)}(t_0)) \neq 0$. -/
theorem isCusp53At_iff {f : ℝ → ℝ²} {t₀ : ℝ} (hf : ContinuousAt f t₀) :
    IsCusp53At f t₀ ↔
      ContDiffAt ℝ ∞ f t₀ ∧ deriv f t₀ = 0 ∧ iteratedDeriv 2 f t₀ = 0 ∧
        iteratedDeriv 3 f t₀ ≠ 0 ∧
        curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 4 f t₀) = 0 ∧
        curveDet2 (iteratedDeriv 3 f t₀) (iteratedDeriv 5 f t₀) ≠ 0 :=
  ⟨fun h ↦ h.jet_nec hf,
    fun ⟨hcd, h1, h2, h3, h34, h35⟩ ↦ isCusp53At_of_jet hcd h1 h2 h3 h34 h35⟩

end Classifications

/-! ### 4. Model examples and singularity separation -/

section Examples

private lemma iteratedDeriv_cuspModel_zero (p q k : ℕ) :
    iteratedDeriv k (cuspModel p q) 0 =
      toLp 2 ![if k = p then (p ! : ℝ) else 0, if k = q then (q ! : ℝ) else 0] := by
  ext i; fin_cases i
  · let π₀ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
    have hproj := π₀.iteratedDeriv_comp_left
      ((contDiff_cuspModel p q).contDiffAt (x := (0 : ℝ)))
      (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)
    have h0 : π₀ ∘ cuspModel p q = fun t : ℝ ↦ t ^ p := by
      ext t; simp [π₀, cuspModel_apply_zero]
    rw [h0] at hproj
    have hval : (iteratedDeriv k (cuspModel p q) 0).ofLp 0 =
        iteratedDeriv k (fun t : ℝ ↦ t ^ p) 0 := by
      change π₀ (iteratedDeriv k (cuspModel p q) 0) = _
      exact hproj.symm
    change (iteratedDeriv k (cuspModel p q) 0).ofLp 0 = _
    rw [hval, iteratedDeriv_fun_pow_zero]; simp
  · let π₁ : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
    have hproj := π₁.iteratedDeriv_comp_left
      ((contDiff_cuspModel p q).contDiffAt (x := (0 : ℝ)))
      (by simp : ((k : ℕ) : WithTop ℕ∞) ≤ ∞)
    have h1 : π₁ ∘ cuspModel p q = fun t : ℝ ↦ t ^ q := by
      ext t; simp [π₁, cuspModel_apply_one]
    rw [h1] at hproj
    have hval : (iteratedDeriv k (cuspModel p q) 0).ofLp 1 =
        iteratedDeriv k (fun t : ℝ ↦ t ^ q) 0 := by
      change π₁ (iteratedDeriv k (cuspModel p q) 0) = _
      exact hproj.symm
    change (iteratedDeriv k (cuspModel p q) 0).ofLp 1 = _
    rw [hval, iteratedDeriv_fun_pow_zero]; simp

/-- The canonical polynomial curve `cuspModel 2 3` is a $(2, 3)$-cusp at $0$. -/
theorem isCusp32At_cuspModel : IsCusp32At (cuspModel 2 3) 0 := by
  rw [isCusp32At_def]; exact IsCurveAEquivAt.refl _ 0

/-- The canonical polynomial curve `cuspModel 3 4` is a $(3, 4)$-cusp at $0$. -/
theorem isCusp43At_cuspModel : IsCusp43At (cuspModel 3 4) 0 := by
  rw [isCusp43At_def]; exact IsCurveAEquivAt.refl _ 0

/-- The canonical polynomial curve `cuspModel 2 5` is a $(2, 5)$-cusp at $0$. -/
theorem isCusp52At_cuspModel : IsCusp52At (cuspModel 2 5) 0 := by
  rw [isCusp52At_def]; exact IsCurveAEquivAt.refl _ 0

/-- The canonical polynomial curve `cuspModel 3 5` is a $(3, 5)$-cusp at $0$. -/
theorem isCusp53At_cuspModel : IsCusp53At (cuspModel 3 5) 0 := by
  rw [isCusp53At_def]; exact IsCurveAEquivAt.refl _ 0

/-- The degenerate curve $t \mapsto (t^2, t^4)$ is not a $(2, 5)$-cusp at $0$ (its $5$-jet
invariant vanishes identically). -/
theorem not_isCusp52At_cuspModel_two_four : ¬ IsCusp52At (cuspModel 2 4) 0 := by
  intro h
  have hinv := ((isCusp52At_iff (contDiff_cuspModel 2 4).continuous.continuousAt).mp h).2.2.2.2
  rw [cusp52JetInvariant_apply, iteratedDeriv_cuspModel_zero, iteratedDeriv_cuspModel_zero,
    iteratedDeriv_cuspModel_zero, iteratedDeriv_cuspModel_zero] at hinv
  simp [curveDet2_apply] at hinv

/-- The $(2, 5)$-cusp model is not a $(2, 3)$-cusp at $0$. -/
theorem not_isCusp32At_cuspModel_52 : ¬ IsCusp32At (cuspModel 2 5) 0 := by
  intro h
  have hdet := ((isCusp32At_iff (contDiff_cuspModel 2 5).continuous.continuousAt).mp h).2.2.2
  rw [iteratedDeriv_cuspModel_zero, iteratedDeriv_cuspModel_zero] at hdet
  simp [curveDet2_apply] at hdet

/-- The $(3, 5)$-cusp model is not a $(3, 4)$-cusp at $0$. -/
theorem not_isCusp43At_cuspModel_53 : ¬ IsCusp43At (cuspModel 3 5) 0 := by
  intro h
  have hdet := ((isCusp43At_iff (contDiff_cuspModel 3 5).continuous.continuousAt).mp h).2.2.2.2
  rw [iteratedDeriv_cuspModel_zero, iteratedDeriv_cuspModel_zero] at hdet
  simp [curveDet2_apply] at hdet

end Examples

end WaveFront

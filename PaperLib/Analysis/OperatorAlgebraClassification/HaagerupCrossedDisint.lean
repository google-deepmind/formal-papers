/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.OperatorAlgebraClassification.HaagerupExpDisint
public import TauCeti.Analysis.VonNeumannAlgebra.Kaplansky

/-!
# Haagerup Crossed-Product Disintegration

This module extends `haagerupDisint` to the Haagerup conditional expectation `haagerupExp`
and proves membership of disintegrated crossed-product elements in `crossedVNA` on each fiber.
-/

@[expose] public section

open scoped ComplexOrder ENNReal InnerProductSpace Topology
open Filter MeasureTheory TauCeti TopologicalSpace

namespace VonNeumannAlgebra

section HaagerupCrossedDisint

variable {K : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  [CompleteSpace K] [SeparableSpace K] {N : VonNeumannAlgebra K}

private lemma disintVec_zero_ae (sk : CountableSkeleton K N) :
    ∀ᵐ x ∂skMeasure sk, disintVec sk 0 x = 0 := by
  filter_upwards [disintVec_smul sk 0 0] with x hx
  simpa using hx

private lemma haagerupV_comm_ampliation (sk : CountableSkeleton K N)
    (U_mod : ℝ → K →L[ℂ] K) (hU_comm : ∀ t i, U_mod t * sk.z i = sk.z i * U_mod t)
    (n : ℕ) (t : ℝ) (i : ℕ) :
    haagerupV U_mod n t * lp.ampliation DyadicG 2 (sk.z i) =
      lp.ampliation DyadicG 2 (sk.z i) * haagerupV U_mod n t := by
  have hU_lp : lp.ampliation DyadicG 2 (U_mod t) * lp.ampliation DyadicG 2 (sk.z i) =
      lp.ampliation DyadicG 2 (sk.z i) * lp.ampliation DyadicG 2 (U_mod t) := by
    rw [← lp.ampliation_mul, ← lp.ampliation_mul, hU_comm t i]
  rw [haagerupV_def, mul_assoc, hU_lp, ← mul_assoc,
    (exp_smul_comm (haagerupA_comm_ampliation n (sk.z i)) (-Complex.I * (t : ℂ))).eq.symm,
    mul_assoc]

private lemma haagerupV_conj_comm_ampliation (sk : CountableSkeleton K N)
    (U_mod : ℝ → K →L[ℂ] K) (hU_comm : ∀ t i, U_mod t * sk.z i = sk.z i * U_mod t)
    (n : ℕ) (s : ℝ) (y : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hy_comm : ∀ i,
      y * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * y) (i : ℕ) :
    (haagerupV U_mod n s * y * haagerupV U_mod n (-s)) * lp.ampliation DyadicG 2 (sk.z i) =
      lp.ampliation DyadicG 2 (sk.z i) * (haagerupV U_mod n s * y * haagerupV U_mod n (-s)) := by
  have hV := fun t ↦ haagerupV_comm_ampliation sk U_mod hU_comm n t i
  calc (haagerupV U_mod n s * y * haagerupV U_mod n (-s)) * lp.ampliation DyadicG 2 (sk.z i)
      = (haagerupV U_mod n s * y) *
          (haagerupV U_mod n (-s) * lp.ampliation DyadicG 2 (sk.z i)) := by
        rw [mul_assoc]
    _ = (haagerupV U_mod n s * y) *
          (lp.ampliation DyadicG 2 (sk.z i) * haagerupV U_mod n (-s)) := by
        rw [hV (-s)]
    _ = (haagerupV U_mod n s * (y * lp.ampliation DyadicG 2 (sk.z i))) *
          haagerupV U_mod n (-s) := by
        simp only [mul_assoc]
    _ = ((haagerupV U_mod n s * lp.ampliation DyadicG 2 (sk.z i)) * y) *
          haagerupV U_mod n (-s) := by
        rw [hy_comm i]; simp only [mul_assoc]
    _ = lp.ampliation DyadicG 2 (sk.z i) *
          (haagerupV U_mod n s * y * haagerupV U_mod n (-s)) := by
        rw [hV s]; simp only [mul_assoc]

private lemma haagerupDisint_riemannApprox (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω)
    (n : ℕ) (y : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hy_comm : ∀ i,
      y * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * y) (k : ℕ) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    let R_glob : HaagerupSpace K →L[ℂ] HaagerupSpace K :=
      ((2 : ℂ)⁻¹ ^ k) • ∑ r ∈ Finset.range (2 ^ k),
        haagerupV U_mod n ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) * y *
          haagerupV U_mod n (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k))
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        haagerupDisint sk R_glob x =
          ((2 : ℂ)⁻¹ ^ k) • ∑ r ∈ Finset.range (2 ^ k),
            haagerupV (fiberDelta (disintOp sk H_mod x) hx_sa) n
                ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) *
              haagerupDisint sk y x *
              haagerupV (fiberDelta (disintOp sk H_mod x) hx_sa) n
                (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k)) := by
  intro H_mod U_mod R_glob
  have hU_comm : ∀ t i, U_mod t * sk.z i = sk.z i * U_mod t := fun t i ↦
    (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep (sk.hz_mem i)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent i a ha).symm)
      (sk.hz_proj i).isSelfAdjoint t).symm
  have hV_comm : ∀ t i,
      haagerupV U_mod n t * lp.ampliation DyadicG 2 (sk.z i) =
        lp.ampliation DyadicG 2 (sk.z i) * haagerupV U_mod n t :=
    fun t i ↦ haagerupV_comm_ampliation sk U_mod hU_comm n t i
  let term : ℕ → HaagerupSpace K →L[ℂ] HaagerupSpace K := fun r ↦
    haagerupV U_mod n ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) * y *
      haagerupV U_mod n (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k))
  have hterm_comm : ∀ r i,
      term r * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * term r :=
    fun r i ↦ haagerupV_conj_comm_ampliation sk U_mod hU_comm n _ y hy_comm i
  have hsum_comm : ∀ s : Finset ℕ, ∀ i,
      (∑ r ∈ s, term r) * lp.ampliation DyadicG 2 (sk.z i) =
        lp.ampliation DyadicG 2 (sk.z i) * ∑ r ∈ s, term r :=
    fun s i ↦ by
    rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ hterm_comm r i
  have hsum_dis : ∀ s : Finset ℕ, ∀ᵐ x ∂skMeasure sk,
      haagerupDisint sk (∑ r ∈ s, term r) x = ∑ r ∈ s, haagerupDisint sk (term r) x := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact ae_of_all _ fun x ↦ haagerupDisint_zero sk x
    | @insert r s hrs ih =>
        simp_rw [Finset.sum_insert hrs]
        filter_upwards [ih, haagerupDisint_add sk (term r) (∑ j ∈ s, term j)
          (hterm_comm r) (hsum_comm s)] with x hxih hxadd
        rw [hxadd, hxih]
  have hterm_dis : ∀ r : ℕ, ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        haagerupDisint sk (term r) x =
          haagerupV (fiberDelta (disintOp sk H_mod x) hx_sa) n
              ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) *
            haagerupDisint sk y x *
            haagerupV (fiberDelta (disintOp sk H_mod x) hx_sa) n
              (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k)) := fun r ↦ by
    have hm1 := haagerupDisint_mul sk
      (haagerupV U_mod n ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) * y)
      (haagerupV U_mod n (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k)))
      (fun i ↦ by rw [mul_assoc, hy_comm i, ← mul_assoc, hV_comm _ i, mul_assoc])
      (hV_comm _)
    have hm2 := haagerupDisint_mul sk
      (haagerupV U_mod n ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k)) y
      (hV_comm _) hy_comm
    let t_r : ℝ := (r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k
    filter_upwards [hm1, hm2,
      haagerupDisint_haagerupV sk Ω hΩ_cyc hΩ_sep n t_r,
      haagerupDisint_haagerupV sk Ω hΩ_cyc hΩ_sep n (-t_r)]
      with x hx1 hx2 ⟨hx_sa, hVp⟩ ⟨_, hVn⟩
    refine ⟨hx_sa, ?_⟩
    dsimp only [term]
    rw [hx1, hx2, hVp, hVn]
  have hsm := haagerupDisint_smul sk ((2 : ℂ)⁻¹ ^ k) (∑ r ∈ Finset.range (2 ^ k), term r)
    (hsum_comm _)
  filter_upwards [hsm, hsum_dis (Finset.range (2 ^ k)),
    ae_all_iff.mpr hterm_dis, ae_fiberDelta_eq_disintOp sk Ω hΩ_cyc hΩ_sep]
    with x hxsm hxsum hxterm ⟨hx_sa, _⟩
  refine ⟨hx_sa, ?_⟩
  change haagerupDisint sk (((2 : ℂ)⁻¹ ^ k) • ∑ r ∈ Finset.range (2 ^ k), term r) x = _
  rw [hxsm, hxsum]
  congr 1
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  obtain ⟨_, hr⟩ := hxterm r
  exact hr

private lemma haagerupDisint_cyl_inner (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ i, A * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * A)
    (g g' : DyadicG) (p q m : ℕ) (b : Fin m → Bool) :
    ∫ x in cantorCyl m b,
        ⟪disintHaagerupVec sk (lp.single 2 g (sk.v₀ p)) x,
          haagerupDisint sk A x
            (disintHaagerupVec sk (lp.single 2 g' (sk.v₀ q)) x)⟫_ℂ ∂(skMeasure sk) =
      ⟪lp.ampliation DyadicG 2 (cylProj sk.z m b) (lp.single 2 g (sk.v₀ p)),
        A (lp.single 2 g' (sk.v₀ q))⟫_ℂ := by
  let ξ₀ : HaagerupSpace K := lp.single 2 g (sk.v₀ p)
  let η₀ : HaagerupSpace K := lp.single 2 g' (sk.v₀ q)
  let μ := skMeasure sk
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have h0_vec : ∀ h : DyadicG, h ≠ g →
      ∀ᵐ x ∂μ, fiberDensity sk.z sk.hz_proj sk.hz_comm μ (ξ₀ h) ((A η₀) h) x = 0 := by
    intro h hh
    have hzero_vec : ξ₀ h = 0 := by
      change (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ p)) h = 0
      simp [hh]
    filter_upwards [disintVec_inner sk (ξ₀ h) ((A η₀) h), disintVec_zero_ae sk] with x hxi hxz
    dsimp only [μ]
    rw [← hxi, hzero_vec, hxz, inner_zero_left]
  have h0_all : ∀ᵐ x ∂μ, ∀ h : DyadicG, h ≠ g →
      fiberDensity sk.z sk.hz_proj sk.hz_comm μ (ξ₀ h) ((A η₀) h) x = 0 :=
    ae_all_iff.mpr fun h ↦ by
      by_cases hh : h = g
      · exact ae_of_all _ fun _ hne ↦ absurd hh hne
      · exact (h0_vec h hh).mono fun x hx _ ↦ hx
  have hae_integrand : ∀ᵐ x ∂μ,
      ⟪disintHaagerupVec sk ξ₀ x, haagerupDisint sk A x (disintHaagerupVec sk η₀ x)⟫_ℂ =
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ p) ((A η₀) g) x := by
    filter_upwards [haagerupDisint_disintHaagerupVec sk A hA η₀,
      disintHaagerupVec_inner sk ξ₀ (A η₀), h0_all] with x hxA hxin hx0
    rw [hxA, hxin]
    have htsum : ∑' h : DyadicG,
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (ξ₀ h) ((A η₀) h) x =
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (ξ₀ g) ((A η₀) g) x :=
      tsum_eq_single g fun h hh ↦ hx0 h hh
    rw [htsum]
    have hξg : ξ₀ g = sk.v₀ p := by dsimp only [ξ₀]; simp
    rw [hξg]
  rw [setIntegral_congr_ae (isClopen_cantorCyl m b).isOpen.measurableSet
    (hae_integrand.mono fun _ hx _ ↦ hx)]
  dsimp only [μ]; rw [skMeasure_def]
  rw [setIntegral_fiberDensity_cyl sk.z sk.hz_proj sk.hz_comm
    (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ p))
    (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm ((A η₀) g)) m b]
  have hP_proj := cylProj_isStarProjection sk.z sk.hz_proj sk.hz_comm m b
  have hdiag_lhs : lp.ampliation DyadicG 2 (cylProj sk.z m b) ξ₀ =
      lp.single (E := fun _ : DyadicG ↦ K) 2 g (cylProj sk.z m b (sk.v₀ p)) :=
    lp.ampliation_single (cylProj sk.z m b) g (sk.v₀ p)
  have hleft : ⟪cylProj sk.z m b (sk.v₀ p), cylProj sk.z m b ((A η₀) g)⟫_ℂ =
      ⟪lp.ampliation DyadicG 2 (cylProj sk.z m b) ξ₀,
        lp.ampliation DyadicG 2 (cylProj sk.z m b) (A η₀)⟫_ℂ := by
    rw [hdiag_lhs, lp.inner_single_left, lp.ampliation_apply_apply]
  rw [hleft, ← ContinuousLinearMap.adjoint_inner_left, lpDiagConst_cylProj_adjoint sk m b]
  have hidem : lp.ampliation DyadicG 2 (cylProj sk.z m b)
      (lp.ampliation DyadicG 2 (cylProj sk.z m b) ξ₀) =
      lp.ampliation DyadicG 2 (cylProj sk.z m b) ξ₀ := by
    rw [← mul_apply_eq_comp, ← lp.ampliation_mul, hP_proj.isIdempotentElem]
  rw [hidem]

private lemma ae_integrable_disint_inner (sk : CountableSkeleton K N)
    (A : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hA : ∀ i, A * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * A)
    (g g' : DyadicG) (p q : ℕ) :
    Integrable (fun x ↦
      ⟪disintHaagerupVec sk (lp.single 2 g (sk.v₀ p)) x,
        haagerupDisint sk A x (disintHaagerupVec sk (lp.single 2 g' (sk.v₀ q)) x)⟫_ℂ)
      (skMeasure sk) := by
  let ξ₀ : HaagerupSpace K := lp.single 2 g (sk.v₀ p)
  let η₀ : HaagerupSpace K := lp.single 2 g' (sk.v₀ q)
  let μ := skMeasure sk
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have h0_all : ∀ᵐ x ∂μ, ∀ h : DyadicG, h ≠ g →
      fiberDensity sk.z sk.hz_proj sk.hz_comm μ (ξ₀ h) ((A η₀) h) x = 0 :=
    ae_all_iff.mpr fun h ↦ by
      by_cases hh : h = g
      · exact ae_of_all _ fun _ hne ↦ absurd hh hne
      · have hz : ξ₀ h = 0 := by
          change (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ p)) h = 0
          simp [hh]
        filter_upwards [disintVec_inner sk (ξ₀ h) ((A η₀) h), disintVec_zero_ae sk]
          with x hxi hxz _
        dsimp only [μ]
        rw [← hxi, hz, hxz, inner_zero_left]
  have hae : (fun x ↦ ⟪disintHaagerupVec sk ξ₀ x,
        haagerupDisint sk A x (disintHaagerupVec sk η₀ x)⟫_ℂ) =ᵐ[μ]
      fiberDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ p) ((A η₀) g) := by
    filter_upwards [haagerupDisint_disintHaagerupVec sk A hA η₀,
      disintHaagerupVec_inner sk ξ₀ (A η₀), h0_all] with x hxA hxin hx0
    rw [hxA, hxin]
    have htsum : ∑' h : DyadicG,
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (ξ₀ h) ((A η₀) h) x =
        fiberDensity sk.z sk.hz_proj sk.hz_comm μ (ξ₀ g) ((A η₀) g) x :=
      tsum_eq_single g fun h hh ↦ hx0 h hh
    rw [htsum]
    have hξg : ξ₀ g = sk.v₀ p := by dsimp only [ξ₀]; simp
    rw [hξg]
  exact (integrable_fiberDensity sk.z sk.hz_proj sk.hz_comm
    (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ p))
    (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm ((A η₀) g))).congr hae.symm

omit [SeparableSpace K] in
private lemma tomitaDeltaPow_unitary (Ω : K) (hΩ_cyc : N.IsCyclicVector Ω)
    (hΩ_sep : N.commutant.IsCyclicVector Ω) (t : ℝ) :
    tomitaDeltaPow N Ω hΩ_cyc hΩ_sep t * star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep t) = 1 ∧
      star (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep t) * tomitaDeltaPow N Ω hΩ_cyc hΩ_sep t = 1 :=
  ⟨by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_mul_neg ..,
   by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_neg_mul ..⟩

private lemma haagerupDisint_haagerupExp_entry (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω)
    (n : ℕ) (y : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hy_comm : ∀ i,
      y * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * y)
    (g g' : DyadicG) (p q : ℕ) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    let E_glob := haagerupExp U_mod
      (tomitaDeltaPow_unitary Ω hΩ_cyc hΩ_sep)
      (tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep)
      (tomitaDeltaPow_zero N Ω hΩ_cyc hΩ_sep)
      (tomitaDeltaPow_add N Ω hΩ_cyc hΩ_sep)
      (tomitaDeltaPow_continuous_apply N Ω hΩ_cyc hΩ_sep) n y
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
            (fiberSpanVec sk x (Finsupp.single p 1)),
          haagerupDisint sk E_glob x
            (lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g'
              (fiberSpanVec sk x (Finsupp.single q 1)))⟫_ℂ =
        ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
            (fiberSpanVec sk x (Finsupp.single p 1)),
          haagerupExp (fiberDelta (disintOp sk H_mod x) hx_sa)
            (fun t ↦ fiberDelta_unitary hx_sa t)
            (fun t ↦ fiberDelta_star hx_sa t)
            (fiberDelta_zero hx_sa)
            (fun s t ↦ fiberDelta_add hx_sa s t)
            (fun v ↦ fiberDelta_continuous_apply hx_sa v)
            n (haagerupDisint sk y x)
            (lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g'
              (fiberSpanVec sk x (Finsupp.single q 1)))⟫_ℂ := by
  classical
  intro H_mod U_mod E_glob
  let hU_unitary : ∀ t : ℝ, U_mod t * star (U_mod t) = 1 ∧ star (U_mod t) * U_mod t = 1 :=
    tomitaDeltaPow_unitary Ω hΩ_cyc hΩ_sep
  let hU_star : ∀ t : ℝ, star (U_mod t) = U_mod (-t) := tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep
  let hU_zero : U_mod 0 = 1 := tomitaDeltaPow_zero N Ω hΩ_cyc hΩ_sep
  let hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t :=
    tomitaDeltaPow_add N Ω hΩ_cyc hΩ_sep
  let hU_cont : ∀ v : K, Continuous (fun t : ℝ ↦ U_mod t v) :=
    tomitaDeltaPow_continuous_apply N Ω hΩ_cyc hΩ_sep
  have hU_comm : ∀ t i, U_mod t * sk.z i = sk.z i * U_mod t := fun t i ↦
    (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep (sk.hz_mem i)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent i a ha).symm)
      (sk.hz_proj i).isSelfAdjoint t).symm
  have hE_comm : ∀ i,
      E_glob * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * E_glob :=
    haagerupExp_comm_lpDiagConst sk U_mod hU_unitary hU_star hU_zero hU_add hU_cont hU_comm n y
      hy_comm
  let R_glob : ℕ → HaagerupSpace K →L[ℂ] HaagerupSpace K := fun k ↦
    ((2 : ℂ)⁻¹ ^ k) • ∑ r ∈ Finset.range (2 ^ k),
      haagerupV U_mod n ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) * y *
        haagerupV U_mod n (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k))
  have hR_comm : ∀ k i,
      R_glob k * lp.ampliation DyadicG 2 (sk.z i) =
        lp.ampliation DyadicG 2 (sk.z i) * R_glob k := by
    intro k i
    dsimp only [R_glob]
    rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact haagerupV_conj_comm_ampliation sk U_mod hU_comm n _ y hy_comm i
  let ξ₀ : HaagerupSpace K := lp.single 2 g (sk.v₀ p)
  let η₀ : HaagerupSpace K := lp.single 2 g' (sk.v₀ q)
  let μ := skMeasure sk
  have _ : IsFiniteMeasure (domMeasure sk.z sk.hz_proj sk.hz_comm) := isFiniteMeasure_skMeasure sk
  have hsing_ξ : ∀ᵐ x ∂μ,
      disintHaagerupVec sk ξ₀ x =
        lp.single 2 g (fiberSpanVec sk x (Finsupp.single p 1)) := by
    filter_upwards [disintHaagerupVec_single sk g (sk.v₀ p), disintVec_v₀ sk p] with x hx1 hx2
    rw [hx1, hx2]
  have hsing_η : ∀ᵐ x ∂μ,
      disintHaagerupVec sk η₀ x =
        lp.single 2 g' (fiberSpanVec sk x (Finsupp.single q 1)) := by
    filter_upwards [disintHaagerupVec_single sk g' (sk.v₀ q), disintVec_v₀ sk q] with x hx1 hx2
    rw [hx1, hx2]
  let fL : CantorSpace → ℂ := fun x ↦
    ⟪disintHaagerupVec sk ξ₀ x,
      haagerupDisint sk E_glob x (disintHaagerupVec sk η₀ x)⟫_ℂ
  let fR : CantorSpace → ℂ := fun x ↦
    if hx : IsSelfAdjoint (disintOp sk H_mod x) then
      ⟪disintHaagerupVec sk ξ₀ x,
        haagerupExp (fiberDelta (disintOp sk H_mod x) hx)
          (fun t ↦ fiberDelta_unitary hx t)
          (fun t ↦ fiberDelta_star hx t)
          (fiberDelta_zero hx)
          (fun s t ↦ fiberDelta_add hx s t)
          (fun v ↦ fiberDelta_continuous_apply hx v)
          n (haagerupDisint sk y x) (disintHaagerupVec sk η₀ x)⟫_ℂ
    else 0
  have hint_L : Integrable fL μ := ae_integrable_disint_inner sk E_glob hE_comm g g' p q
  let G_k : ℕ → CantorSpace → ℂ := fun k x ↦
    ⟪disintHaagerupVec sk ξ₀ x,
      haagerupDisint sk (R_glob k) x (disintHaagerupVec sk η₀ x)⟫_ℂ
  have hGk_int : ∀ k, Integrable (G_k k) μ :=
    fun k ↦ ae_integrable_disint_inner sk (R_glob k) (hR_comm k) g g' p q
  have hR_bd_norm : ∀ k, ‖R_glob k‖ ≤ ‖y‖ := fun k ↦ by
    dsimp only [R_glob]
    rw [norm_smul, norm_pow, norm_inv, Complex.norm_ofNat]
    have hterm_bd : ∀ r : ℕ,
        ‖haagerupV U_mod n ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) * y *
          haagerupV U_mod n
            (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k))‖ ≤ ‖y‖ :=
      fun r ↦ by
      have hVn (s : ℝ) : ‖haagerupV U_mod n s‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
          rw [one_mul]; exact (norm_eq_of_unitary_apply (Unitary.mem_iff.mp
            (haagerupV_unitary hU_star hU_zero hU_add n s)).1 ξ).le
      calc ‖haagerupV U_mod n ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) * y *
              haagerupV U_mod n (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k))‖
          ≤ (‖haagerupV U_mod n _‖ * ‖y‖) * ‖haagerupV U_mod n _‖ :=
            (ContinuousLinearMap.opNorm_comp_le _ _).trans
              (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _)
                (norm_nonneg _))
        _ ≤ (1 * ‖y‖) * 1 := mul_le_mul (mul_le_mul_of_nonneg_right (hVn _) (norm_nonneg y))
            (hVn _) (norm_nonneg _) (by positivity)
        _ = ‖y‖ := by ring
    calc ((2 : ℝ)⁻¹ ^ k) * ‖∑ r ∈ Finset.range (2 ^ k),
            haagerupV U_mod n ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) * y *
              haagerupV U_mod n (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k))‖
        ≤ ((2 : ℝ)⁻¹ ^ k) * ∑ r ∈ Finset.range (2 ^ k),
            ‖haagerupV U_mod n ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) * y *
              haagerupV U_mod n (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k))‖ := by
          gcongr; exact norm_sum_le _ _
      _ ≤ ((2 : ℝ)⁻¹ ^ k) * ∑ _r ∈ Finset.range (2 ^ k), ‖y‖ := by
          gcongr with r hr; exact hterm_bd r
      _ = ((2 : ℝ)⁻¹ ^ k) * ((2 ^ k : ℕ) * ‖y‖) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ‖y‖ := by
          push_cast
          rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow, one_mul]
  let dom_bd : CantorSpace → ℝ := fun x ↦
    ‖y‖ * (cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ p) x +
      cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ q) x)
  have hdom_int : Integrable dom_bd μ :=
    ((integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm (sk.v₀ p)
      (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ p))).add
      (integrable_cantorRealDensity sk.z sk.hz_proj sk.hz_comm (sk.v₀ q)
        (cantorMeasure_ac_domMeasure sk.z sk.hz_proj sk.hz_comm (sk.v₀ q)))).const_mul ‖y‖
  have hGk_dom : ∀ k, ∀ᵐ x ∂μ, ‖G_k k x‖ ≤ dom_bd x := fun k ↦ by
    filter_upwards [hsing_ξ, hsing_η, disintVec_norm_sq sk (sk.v₀ p),
      disintVec_norm_sq sk (sk.v₀ q), disintVec_v₀ sk p, disintVec_v₀ sk q]
      with x hxξ hxη hnp hnq hvp hvq
    have hnξ : ‖disintHaagerupVec sk ξ₀ x‖ ^ 2 =
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ p) x := by
      rw [hxξ, lp.norm_single (by norm_num), ← hvp, hnp]
    have hnη : ‖disintHaagerupVec sk η₀ x‖ ^ 2 =
        cantorRealDensity sk.z sk.hz_proj sk.hz_comm μ (sk.v₀ q) x := by
      rw [hxη, lp.norm_single (by norm_num), ← hvq, hnq]
    calc ‖G_k k x‖
        ≤ ‖disintHaagerupVec sk ξ₀ x‖ *
            ‖haagerupDisint sk (R_glob k) x (disintHaagerupVec sk η₀ x)‖ :=
          norm_inner_le_norm _ _
      _ ≤ ‖disintHaagerupVec sk ξ₀ x‖ *
            (‖R_glob k‖ * ‖disintHaagerupVec sk η₀ x‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right (norm_haagerupDisint_le sk _ x) (norm_nonneg _))
      _ ≤ ‖R_glob k‖ *
            (‖disintHaagerupVec sk ξ₀ x‖ * ‖disintHaagerupVec sk η₀ x‖) := by
          linarith
      _ ≤ ‖y‖ *
            (‖disintHaagerupVec sk ξ₀ x‖ * ‖disintHaagerupVec sk η₀ x‖) := by
          gcongr; exact hR_bd_norm k
      _ ≤ ‖y‖ *
            (‖disintHaagerupVec sk ξ₀ x‖ ^ 2 + ‖disintHaagerupVec sk η₀ x‖ ^ 2) := by
          gcongr
          nlinarith [sq_nonneg
            (‖disintHaagerupVec sk ξ₀ x‖ - ‖disintHaagerupVec sk η₀ x‖)]
      _ = dom_bd x := by rw [hnξ, hnη]
  have hGk_lim_ae : ∀ᵐ x ∂μ, Tendsto (fun k ↦ G_k k x) atTop (𝓝 (fR x)) := by
    have hR_dis : ∀ k : ℕ, ∀ᵐ x ∂μ,
        ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
          haagerupDisint sk (R_glob k) x =
            ((2 : ℂ)⁻¹ ^ k) • ∑ r ∈ Finset.range (2 ^ k),
              haagerupV (fiberDelta (disintOp sk H_mod x) hx_sa) n
                  ((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k) *
                haagerupDisint sk y x *
                haagerupV (fiberDelta (disintOp sk H_mod x) hx_sa) n
                  (-((r : ℝ) * (2 : ℝ)⁻¹ ^ n * (2 : ℝ)⁻¹ ^ k)) :=
      fun k ↦ haagerupDisint_riemannApprox sk Ω hΩ_cyc hΩ_sep n y hy_comm k
    filter_upwards [ae_all_iff.mpr hR_dis, ae_fiberDelta_eq_disintOp sk Ω hΩ_cyc hΩ_sep]
      with x hxR ⟨hx_sa, _⟩
    have hfR_eq : fR x =
        ⟪disintHaagerupVec sk ξ₀ x,
          haagerupExp (fiberDelta (disintOp sk H_mod x) hx_sa)
            (fun t ↦ fiberDelta_unitary hx_sa t)
            (fun t ↦ fiberDelta_star hx_sa t)
            (fiberDelta_zero hx_sa)
            (fun s t ↦ fiberDelta_add hx_sa s t)
            (fun v ↦ fiberDelta_continuous_apply hx_sa v)
            n (haagerupDisint sk y x) (disintHaagerupVec sk η₀ x)⟫_ℂ := by
      dsimp only [fR]
      split_ifs with h
      · rfl
      · exact absurd hx_sa h
    rw [hfR_eq, haagerupExp_inner]
    let U_x := fiberDelta (disintOp sk H_mod x) hx_sa
    let g_x : ℝ → ℂ := fun t ↦
      ⟪disintHaagerupVec sk ξ₀ x,
        (haagerupV U_x n t * haagerupDisint sk y x * haagerupV U_x n (-t))
          (disintHaagerupVec sk η₀ x)⟫_ℂ
    have hg_cont : Continuous g_x := by
      have hstep (t : ℝ) : g_x t =
          ⟪haagerupV U_x n (-t) (disintHaagerupVec sk ξ₀ x),
            haagerupDisint sk y x (haagerupV U_x n (-t) (disintHaagerupVec sk η₀ x))⟫_ℂ := by
        dsimp only [g_x]
        rw [mul_apply_eq_comp, mul_apply_eq_comp,
          ← ContinuousLinearMap.adjoint_inner_left (haagerupV U_x n t),
          ← ContinuousLinearMap.star_eq_adjoint,
          haagerupV_star (fun s ↦ fiberDelta_star hx_sa s)]
      change Continuous (fun t ↦ g_x t)
      simp_rw [hstep]
      exact ((haagerupV_cont (fun t ↦ fiberDelta_unitary hx_sa t)
          (fun v ↦ fiberDelta_continuous_apply hx_sa v) n
          (disintHaagerupVec sk ξ₀ x)).comp continuous_neg).inner
        ((haagerupDisint sk y x).continuous.comp ((haagerupV_cont
          (fun t ↦ fiberDelta_unitary hx_sa t)
          (fun v ↦ fiberDelta_continuous_apply hx_sa v) n
          (disintHaagerupVec sk η₀ x)).comp continuous_neg))
    have hR_lim :=
      riemannSum_tendsto_intervalIntegral (a := (2 : ℝ)⁻¹ ^ n) (by positivity) hg_cont
    rw [Complex.ofReal_inv] at hR_lim
    refine hR_lim.congr fun k ↦ ?_
    obtain ⟨_, hkR⟩ := hxR k
    dsimp only [G_k, g_x]
    rw [hkR, smul_apply, sum_apply, inner_smul_right, inner_sum]
  have hR_meas : AEStronglyMeasurable fR μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k ↦ (hGk_int k).aestronglyMeasurable)
      hGk_lim_ae
  have hint_R : Integrable fR μ :=
    hdom_int.mono' hR_meas (by
      filter_upwards [hGk_lim_ae, ae_all_iff.mpr hGk_dom] with x hlim hdom
      exact le_of_tendsto hlim.norm (Eventually.of_forall hdom))
  have hset_eq : ∀ (m : ℕ) (b : Fin m → Bool),
      ∫ x in cantorCyl m b, fL x ∂μ = ∫ x in cantorCyl m b, fR x ∂μ := fun m b ↦ by
    have h_int_R_lim : Tendsto (fun k ↦ ∫ x in cantorCyl m b, G_k k x ∂μ) atTop
        (𝓝 (∫ x in cantorCyl m b, fR x ∂μ)) :=
      tendsto_integral_of_dominated_convergence dom_bd
        (fun k ↦ (hGk_int k).integrableOn.aestronglyMeasurable) hdom_int.integrableOn
        (fun k ↦ ae_restrict_of_ae (hGk_dom k)) (ae_restrict_of_ae hGk_lim_ae)
    have h_int_L_lim : Tendsto (fun k ↦ ∫ x in cantorCyl m b, G_k k x ∂μ) atTop
        (𝓝 (∫ x in cantorCyl m b, fL x ∂μ)) := by
      simp_rw [show ∀ k, ∫ x in cantorCyl m b, G_k k x ∂μ =
          ⟪lp.ampliation DyadicG 2 (cylProj sk.z m b) ξ₀, R_glob k η₀⟫_ℂ from
        fun k ↦ haagerupDisint_cyl_inner sk (R_glob k) (hR_comm k) g g' p q m b]
      rw [haagerupDisint_cyl_inner sk E_glob hE_comm g g' p q m b]
      dsimp only [E_glob]
      rw [haagerupExp_inner]
      let ξ_cyl := lp.ampliation DyadicG 2 (cylProj sk.z m b) ξ₀
      let g_glob : ℝ → ℂ := fun t ↦
        ⟪ξ_cyl, (haagerupV U_mod n t * y * haagerupV U_mod n (-t)) η₀⟫_ℂ
      have hg_cont : Continuous g_glob := by
        have hstep (t : ℝ) : g_glob t =
            ⟪haagerupV U_mod n (-t) ξ_cyl, y (haagerupV U_mod n (-t) η₀)⟫_ℂ := by
          dsimp only [g_glob]
          rw [mul_apply_eq_comp, mul_apply_eq_comp,
            ← ContinuousLinearMap.adjoint_inner_left (haagerupV U_mod n t),
            ← ContinuousLinearMap.star_eq_adjoint, haagerupV_star hU_star]
        change Continuous (fun t ↦ g_glob t)
        simp_rw [hstep]
        exact ((haagerupV_cont hU_unitary hU_cont n ξ_cyl).comp continuous_neg).inner
          (y.continuous.comp ((haagerupV_cont hU_unitary hU_cont n η₀).comp continuous_neg))
      have hlim :=
        riemannSum_tendsto_intervalIntegral (a := (2 : ℝ)⁻¹ ^ n) (by positivity) hg_cont
      rw [Complex.ofReal_inv] at hlim
      refine hlim.congr fun k ↦ ?_
      dsimp only [R_glob, g_glob]
      rw [smul_apply, sum_apply, inner_smul_right, inner_sum]
    exact tendsto_nhds_unique h_int_L_lim h_int_R_lim
  have _ : IsFiniteMeasure μ := isFiniteMeasure_skMeasure sk
  have hae_LR := ae_eq_of_forall_cantorCyl_setIntegral_eq hint_L hint_R hset_eq
  filter_upwards [hae_LR, hsing_ξ, hsing_η, ae_fiberDelta_eq_disintOp sk Ω hΩ_cyc hΩ_sep]
    with x hxLR hxξ hxη ⟨hx_sa, _⟩
  refine ⟨hx_sa, ?_⟩
  have hfR_eq : fR x =
      ⟪disintHaagerupVec sk ξ₀ x,
        haagerupExp (fiberDelta (disintOp sk H_mod x) hx_sa)
          (fun t ↦ fiberDelta_unitary hx_sa t)
          (fun t ↦ fiberDelta_star hx_sa t)
          (fiberDelta_zero hx_sa)
          (fun s t ↦ fiberDelta_add hx_sa s t)
          (fun v ↦ fiberDelta_continuous_apply hx_sa v)
          n (haagerupDisint sk y x) (disintHaagerupVec sk η₀ x)⟫_ℂ := by
    dsimp only [fR]
    split_ifs with h
    · rfl
    · exact absurd hx_sa h
  dsimp only [fL] at hxLR
  rw [← hxξ, ← hxη, hxLR, hfR_eq]

lemma haagerupDisint_haagerupExp (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω)
    (n : ℕ) (y : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hy_comm : ∀ i,
      y * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * y) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        haagerupDisint sk
            (haagerupExp U_mod
              (fun t ↦ ⟨by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_mul_neg ..,
                by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_neg_mul ..⟩)
              (tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep)
              (tomitaDeltaPow_zero N Ω hΩ_cyc hΩ_sep)
              (tomitaDeltaPow_add N Ω hΩ_cyc hΩ_sep)
              (tomitaDeltaPow_continuous_apply N Ω hΩ_cyc hΩ_sep) n y) x =
          haagerupExp (fiberDelta (disintOp sk H_mod x) hx_sa)
            (fun t ↦ fiberDelta_unitary hx_sa t)
            (fun t ↦ fiberDelta_star hx_sa t)
            (fiberDelta_zero hx_sa)
            (fun s t ↦ fiberDelta_add hx_sa s t)
            (fun v ↦ fiberDelta_continuous_apply hx_sa v)
            n (haagerupDisint sk y x) := by
  intro H_mod U_mod
  let E_glob := haagerupExp U_mod
    (tomitaDeltaPow_unitary Ω hΩ_cyc hΩ_sep)
    (tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep)
    (tomitaDeltaPow_zero N Ω hΩ_cyc hΩ_sep)
    (tomitaDeltaPow_add N Ω hΩ_cyc hΩ_sep)
    (tomitaDeltaPow_continuous_apply N Ω hΩ_cyc hΩ_sep) n y
  have hentry_ae := fun (t : DyadicG × ℕ × DyadicG × ℕ) ↦
    haagerupDisint_haagerupExp_entry sk Ω hΩ_cyc hΩ_sep n y hy_comm t.1 t.2.2.1 t.2.1 t.2.2.2
  filter_upwards [ae_all_iff.mpr hentry_ae,
    ae_fiberDelta_eq_disintOp sk Ω hΩ_cyc hΩ_sep] with x hxent ⟨hx_sa, _⟩
  refine ⟨hx_sa, haagerupSpace_ext_single_basis' fun g' q ↦ ?_⟩
  apply ext_inner_left ℂ; intro ξ
  let ηq : HaagerupSpace (fiberSubspace sk x) :=
    lp.single 2 g' (fiberSpanVec sk x (Finsupp.single q 1))
  have hsingle : ∀ (g : DyadicG) (p : ℕ),
      ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
          (fiberSpanVec sk x (Finsupp.single p 1)),
        haagerupDisint sk E_glob x ηq⟫_ℂ =
      ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
          (fiberSpanVec sk x (Finsupp.single p 1)),
        haagerupExp (fiberDelta (disintOp sk H_mod x) hx_sa)
          (fun t ↦ fiberDelta_unitary hx_sa t)
          (fun t ↦ fiberDelta_star hx_sa t)
          (fiberDelta_zero hx_sa)
          (fun s t ↦ fiberDelta_add hx_sa s t)
          (fun v ↦ fiberDelta_continuous_apply hx_sa v)
          n (haagerupDisint sk y x) ηq⟫_ℂ := fun g p ↦ by
    obtain ⟨_, h⟩ := hxent (g, p, g', q)
    exact h
  have hrat : ∀ (g : DyadicG) (f : ℕ →₀ ℚ × ℚ),
      ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
          (fiberSpanVec sk x (ratToComplexFinsupp f)),
        haagerupDisint sk E_glob x ηq⟫_ℂ =
      ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g
          (fiberSpanVec sk x (ratToComplexFinsupp f)),
        haagerupExp (fiberDelta (disintOp sk H_mod x) hx_sa)
          (fun t ↦ fiberDelta_unitary hx_sa t)
          (fun t ↦ fiberDelta_star hx_sa t)
          (fiberDelta_zero hx_sa)
          (fun s t ↦ fiberDelta_add hx_sa s t)
          (fun v ↦ fiberDelta_continuous_apply hx_sa v)
          n (haagerupDisint sk y x) ηq⟫_ℂ := fun g f ↦ by
    rw [fiberSpanVec_eq_sum (ratToComplexFinsupp f)]
    induction (ratToComplexFinsupp f).support using Finset.induction_on with
    | empty => simp
    | @insert p s hps ih =>
        rw [Finset.sum_insert hps, lp.single_add, lp.single_smul,
          inner_add_left, inner_add_left, inner_smul_left, inner_smul_left, hsingle g p, ih]
  have hw : ∀ (g : DyadicG) (w : fiberSubspace sk x),
      ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g w,
        haagerupDisint sk E_glob x ηq⟫_ℂ =
      ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g w,
        haagerupExp (fiberDelta (disintOp sk H_mod x) hx_sa)
          (fun t ↦ fiberDelta_unitary hx_sa t)
          (fun t ↦ fiberDelta_star hx_sa t)
          (fiberDelta_zero hx_sa)
          (fun s t ↦ fiberDelta_add hx_sa s t)
          (fun v ↦ fiberDelta_continuous_apply hx_sa v)
          n (haagerupDisint sk y x) ηq⟫_ℂ := fun g w ↦
    DenseRange.induction_on (denseRange_ratFiberSpanVec sk x) w
      (isClosed_eq
        ((continuous_lpSingle' g).inner continuous_const)
        ((continuous_lpSingle' g).inner continuous_const))
      (hrat g)
  let φ₁ : HaagerupSpace (fiberSubspace sk x) →SL[starRingEnd ℂ] ℂ :=
    { toFun := fun v ↦ ⟪v, haagerupDisint sk E_glob x ηq⟫_ℂ
      map_add' := fun u v ↦ inner_add_left u v _
      map_smul' := fun c u ↦ inner_smul_left u _ c
      cont := continuous_id.inner continuous_const }
  have h1 : HasSum (fun g : DyadicG ↦
      ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g (ξ g),
        haagerupDisint sk E_glob x ηq⟫_ℂ)
      ⟪ξ, haagerupDisint sk E_glob x ηq⟫_ℂ :=
    (lp.hasSum_single (E := fun _ : DyadicG ↦ fiberSubspace sk x) (p := 2)
      (by norm_num) ξ).map φ₁ φ₁.continuous
  let E_loc := haagerupExp (fiberDelta (disintOp sk H_mod x) hx_sa)
    (fun t ↦ fiberDelta_unitary hx_sa t) (fun t ↦ fiberDelta_star hx_sa t)
    (fiberDelta_zero hx_sa) (fun s t ↦ fiberDelta_add hx_sa s t)
    (fun v ↦ fiberDelta_continuous_apply hx_sa v) n (haagerupDisint sk y x) ηq
  let φ₂ : HaagerupSpace (fiberSubspace sk x) →SL[starRingEnd ℂ] ℂ :=
    { toFun := fun v ↦ ⟪v, E_loc⟫_ℂ
      map_add' := fun u v ↦ inner_add_left u v E_loc
      map_smul' := fun c u ↦ inner_smul_left u E_loc c
      cont := continuous_id.inner continuous_const }
  have h2 : HasSum (fun g : DyadicG ↦
      ⟪lp.single (E := fun _ : DyadicG ↦ fiberSubspace sk x) 2 g (ξ g), E_loc⟫_ℂ)
      ⟪ξ, E_loc⟫_ℂ :=
    (lp.hasSum_single (E := fun _ : DyadicG ↦ fiberSubspace sk x) (p := 2)
      (by norm_num) ξ).map φ₂ φ₂.continuous
  exact h1.unique (h2.congr_fun fun g ↦ hw g (ξ g))

private lemma crossedSpan_comm_ampliation (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω) :
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    let hU_unitary := tomitaDeltaPow_unitary Ω hΩ_cyc hΩ_sep
    let hU_star := tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep
    ∀ s ∈ Submodule.span ℂ {T : HaagerupSpace K →L[ℂ] HaagerupSpace K |
        ∃ a ∈ N, ∃ h : DyadicG, T = crossedRep U_mod hU_unitary hU_star a * lpShift h},
      ∀ i, s * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * s := by
  intro U_mod hU_unitary hU_star s hspan i
  have hU_comm : ∀ t m, U_mod t * sk.z m = sk.z m * U_mod t := fun t m ↦
    (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep (sk.hz_mem m)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent m a ha).symm)
      (sk.hz_proj m).isSelfAdjoint t).symm
  refine Submodule.span_induction ?_ (by simp) (fun a b _ _ ha hb ↦ ?_)
    (fun c a _ ha ↦ ?_) hspan
  · rintro _ ⟨a, haN, h, rfl⟩
    have ha_comm : ∀ m, a * sk.z m = sk.z m * a := fun m ↦ (sk.hz_cent m a haN).symm
    have hrep_comm :
        crossedRep U_mod hU_unitary hU_star a * lp.ampliation DyadicG 2 (sk.z i) =
          lp.ampliation DyadicG 2 (sk.z i) * crossedRep U_mod hU_unitary hU_star a := by
      ext1 ξ; apply lp.ext; funext g
      simp only [mul_apply_eq_comp, crossedRep_apply, lp.ampliation_apply_apply]
      have hc : (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) * sk.z i =
          sk.z i * (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) := by
        calc (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) * sk.z i
            = U_mod (-dyadicToReal g) * (a * (sk.z i * U_mod (dyadicToReal g))) := by
              rw [mul_assoc, hU_comm]; simp only [mul_assoc]
          _ = U_mod (-dyadicToReal g) * (sk.z i * a * U_mod (dyadicToReal g)) := by
              rw [← mul_assoc a, ha_comm, mul_assoc]
          _ = sk.z i * (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) := by
              rw [← mul_assoc, ← mul_assoc, hU_comm]; simp only [mul_assoc]
      simpa [mul_apply_eq_comp] using congrArg (fun T : K →L[ℂ] K ↦ T (ξ g)) hc
    rw [mul_assoc, (lpShift_commute_ampliation h (sk.z i)).eq, ← mul_assoc, hrep_comm,
      mul_assoc]
  · rw [add_mul, mul_add, ha, hb]
  · rw [smul_mul_assoc, mul_smul_comm, ha]

private lemma crossedSpan_disint_mem (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    let hU_unitary := tomitaDeltaPow_unitary Ω hΩ_cyc hΩ_sep
    let hU_star := tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep
    ∀ s ∈ Submodule.span ℂ {T : HaagerupSpace K →L[ℂ] HaagerupSpace K |
        ∃ a ∈ N, ∃ h : DyadicG, T = crossedRep U_mod hU_unitary hU_star a * lpShift h},
      ∀ᵐ x ∂skMeasure sk,
        ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
          haagerupDisint sk s x ∈ crossedVNA (fiberAlg (sk := sk) x)
            (fiberDelta (disintOp sk H_mod x) hx_sa)
            (fun t ↦ fiberDelta_unitary hx_sa t)
            (fun t ↦ fiberDelta_star hx_sa t) := by
  classical
  intro H_mod U_mod hU_unitary hU_star s hspan
  have hU_comm : ∀ t m, U_mod t * sk.z m = sk.z m * U_mod t := fun t m ↦
    (central_comm_tomitaDeltaPow N Ω hΩ_cyc hΩ_sep (sk.hz_mem m)
      (mem_commutant_iff.mpr fun a ha ↦ (sk.hz_cent m a ha).symm)
      (sk.hz_proj m).isSelfAdjoint t).symm
  have hspan_comm := crossedSpan_comm_ampliation sk Ω hΩ_cyc hΩ_sep
  induction hspan using Submodule.span_induction with
  | mem _ hx =>
      rcases hx with ⟨a, haN, h, rfl⟩
      have ha_comm : ∀ m, a * sk.z m = sk.z m * a := fun m ↦ (sk.hz_cent m a haN).symm
      have hrep_comm : ∀ i,
          crossedRep U_mod hU_unitary hU_star a * lp.ampliation DyadicG 2 (sk.z i) =
            lp.ampliation DyadicG 2 (sk.z i) *
              crossedRep U_mod hU_unitary hU_star a := fun i ↦ by
        ext1 ξ; apply lp.ext; funext g
        simp only [mul_apply_eq_comp, crossedRep_apply, lp.ampliation_apply_apply]
        have hc : (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) * sk.z i =
            sk.z i * (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) := by
          calc (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) * sk.z i
              = U_mod (-dyadicToReal g) * (a * (sk.z i * U_mod (dyadicToReal g))) := by
                rw [mul_assoc, hU_comm]; simp only [mul_assoc]
            _ = U_mod (-dyadicToReal g) * (sk.z i * a * U_mod (dyadicToReal g)) := by
                rw [← mul_assoc a, ha_comm, mul_assoc]
            _ = sk.z i * (U_mod (-dyadicToReal g) * a * U_mod (dyadicToReal g)) := by
                rw [← mul_assoc, ← mul_assoc, hU_comm]; simp only [mul_assoc]
        simpa [mul_apply_eq_comp] using congrArg (fun T : K →L[ℂ] K ↦ T (ξ g)) hc
      let Ux : ∀ x : CantorSpace, ℝ → (fiberSubspace sk x →L[ℂ] fiberSubspace sk x) :=
        fun x ↦ if hx : IsSelfAdjoint (disintOp sk H_mod x) then
          fiberDelta (disintOp sk H_mod x) hx else fun _ ↦ 1
      have hx_u : ∀ x t, Ux x t * star (Ux x t) = 1 ∧ star (Ux x t) * Ux x t = 1 :=
        fun x t ↦ by
        dsimp only [Ux]
        split_ifs with hx
        · exact fiberDelta_unitary hx t
        · simp
      have hx_s : ∀ x t, star (Ux x t) = Ux x (-t) := fun x t ↦ by
        dsimp only [Ux]
        split_ifs with hx
        · exact fiberDelta_star hx t
        · simp
      have hx_rep := haagerupDisint_crossedRep sk U_mod hU_unitary hU_star hU_comm
        Ux hx_u hx_s
        (fun g ↦ by
          filter_upwards [ae_disintOp_U_mod_real sk Ω hΩ_cyc hΩ_sep (dyadicToReal g)]
            with x ⟨hx_sa, hxg⟩
          change _ = (if hx : IsSelfAdjoint (disintOp sk H_mod x) then
            fiberDelta (disintOp sk H_mod x) hx else fun _ ↦ 1) (dyadicToReal g)
          split_ifs with h'
          · exact hxg
          · exact absurd hx_sa h')
        a ha_comm
      filter_upwards [haagerupDisint_mul sk (crossedRep U_mod hU_unitary hU_star a) (lpShift h)
          hrep_comm (fun i ↦ (lpShift_commute_ampliation h (sk.z i)).eq),
        hx_rep, haagerupDisint_lpShift sk h, disintOp_mem_fiberAlg sk a haN,
        ae_fiberDelta_eq_disintOp sk Ω hΩ_cyc hΩ_sep]
        with x hxmul hxrep hxsh hxa ⟨hx_sa, _⟩
      refine ⟨hx_sa, ?_⟩
      rw [hxmul, hxrep, hxsh]
      have hcr_eq : crossedRep (Ux x) (hx_u x) (hx_s x) (disintOp sk a x) =
          crossedRep (fiberDelta (disintOp sk H_mod x) hx_sa)
            (fun t ↦ fiberDelta_unitary hx_sa t)
            (fun t ↦ fiberDelta_star hx_sa t) (disintOp sk a x) := by
        ext1 ξ; apply lp.ext; funext g
        simp only [crossedRep_apply]
        change (Ux x (-dyadicToReal g) * disintOp sk a x * Ux x (dyadicToReal g)) (ξ g) = _
        dsimp only [Ux]
        split_ifs with h'
        · rfl
        · exact absurd hx_sa h'
      rw [hcr_eq]
      let Mx := crossedVNA (fiberAlg (sk := sk) x) (fiberDelta (disintOp sk H_mod x) hx_sa)
        (fun t ↦ fiberDelta_unitary hx_sa t) (fun t ↦ fiberDelta_star hx_sa t)
      exact Mx.mul_mem (crossedRep_mem_crossedVNA _ _ _ _ hxa) (lpShift_mem_crossedVNA _ _ _ _ h)
  | zero =>
      filter_upwards [ae_fiberDelta_eq_disintOp sk Ω hΩ_cyc hΩ_sep] with x ⟨hx_sa, _⟩
      exact ⟨hx_sa, by rw [haagerupDisint_zero]; exact zero_mem _⟩
  | add s₁ s₂ hs₁ hs₂ ih₁ ih₂ =>
      filter_upwards [ih₁, ih₂, haagerupDisint_add sk s₁ s₂
          (fun i ↦ hspan_comm s₁ hs₁ i) (fun i ↦ hspan_comm s₂ hs₂ i)]
        with x ⟨hx_sa, hx1⟩ ⟨_, hx2⟩ hxadd
      exact ⟨hx_sa, by rw [hxadd]; exact add_mem hx1 hx2⟩
  | smul c s₁ hs₁ ih =>
      filter_upwards [ih, haagerupDisint_smul sk c s₁ (fun i ↦ hspan_comm s₁ hs₁ i)]
        with x ⟨hx_sa, hx1⟩ hxsm
      exact ⟨hx_sa, by
        rw [hxsm]
        exact (crossedVNA (fiberAlg (sk := sk) x) (fiberDelta (disintOp sk H_mod x) hx_sa)
          _ _).smul_mem hx1 c⟩

private lemma exists_crossedSpan_fin_approx (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω)
    (y : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hy : y ∈ crossedVNA N (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep)
      (tomitaDeltaPow_unitary Ω hΩ_cyc hΩ_sep)
      (tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep))
    (enum : ℕ → DyadicG × ℕ) (j : ℕ) :
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    let hU_unitary := tomitaDeltaPow_unitary Ω hΩ_cyc hΩ_sep
    let hU_star := tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep
    let S₀ := StarAlgebra.adjoin ℂ (crossedGenSet N U_mod hU_unitary hU_star)
    ∃ w : HaagerupSpace K →L[ℂ] HaagerupSpace K,
      w ∈ S₀ ∧ ‖w‖ ≤ ‖y‖ + 1 ∧ ∀ i ≤ j,
        ‖(w - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2))‖ <
          (1 / 4 : ℝ) ^ j := by
  classical
  intro U_mod hU_unitary hU_star S₀
  let M_bd : ℝ := ‖y‖ + 1
  have hM_pos : 0 < M_bd := by positivity
  let y_scaled : HaagerupSpace K →L[ℂ] HaagerupSpace K := M_bd⁻¹ • y
  have hy_sc_mem :
      y_scaled ∈
        (S₀ : Set (HaagerupSpace K →L[ℂ] HaagerupSpace K)).centralizer.centralizer := by
    have hy' : y_scaled ∈ crossedVNA N U_mod hU_unitary hU_star :=
      (crossedVNA N U_mod hU_unitary hU_star).smul_mem hy _
    rw [crossedVNA_def, ← adjoin_starAlgebraAdjoin, ← SetLike.mem_coe,
      coe_adjoin_of_star_subset (StarMemClass.star_coe_eq _).subset] at hy'
    exact hy'
  have hy_sc_ball :
      y_scaled ∈ Metric.closedBall (0 : HaagerupSpace K →L[ℂ] HaagerupSpace K) 1 := by
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hM_pos.le]
    rw [inv_mul_le_one₀ hM_pos]; linarith
  have hy_cl := S₀.closure_image_toPointwiseConvergenceCLM_inter_closedBall
  let qCLM := ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ)
    (HaagerupSpace K) (HaagerupSpace K)
  have hy_in_cl : qCLM y_scaled ∈
      closure (qCLM '' ((S₀ : Set _) ∩ Metric.closedBall 0 1)) := by
    rw [hy_cl]; exact ⟨y_scaled, ⟨hy_sc_mem, hy_sc_ball⟩, rfl⟩
  let F_fin : Finset (HaagerupSpace K) :=
    (Finset.range (j + 1)).image fun i ↦
      lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2)
  let U_nbhd : Set (HaagerupSpace K →Lₚₜ[ℂ] HaagerupSpace K) :=
    ⋂ ξ : F_fin, {T : HaagerupSpace K →Lₚₜ[ℂ] HaagerupSpace K |
      ‖T ξ.val - y_scaled ξ.val‖ < M_bd⁻¹ * (1 / 4 : ℝ) ^ j}
  have hU_open : IsOpen U_nbhd :=
    isOpen_iInter_of_finite fun ξ ↦
      isOpen_lt ((continuous_eval_const ξ.val).sub continuous_const).norm
        continuous_const
  have hy_in_U : qCLM y_scaled ∈ U_nbhd := by
    simp only [U_nbhd, Set.mem_iInter, Set.mem_ofPred_eq]
    intro ξ; change ‖y_scaled ξ.val - y_scaled ξ.val‖ < _; rw [sub_self, norm_zero]; positivity
  obtain ⟨_, hw₀U, w₀, ⟨hw₀S, hw₀ball⟩, rfl⟩ :=
    mem_closure_iff.mp hy_in_cl U_nbhd hU_open hy_in_U
  refine ⟨M_bd • w₀, S₀.smul_mem hw₀S _, ?_, fun i hi ↦ ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right] at hw₀ball
    rw [norm_smul, Real.norm_of_nonneg hM_pos.le]
    exact (mul_le_mul_of_nonneg_left hw₀ball hM_pos.le).trans_eq (mul_one M_bd)
  · have hξ : lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2) ∈
        F_fin :=
      Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), rfl⟩
    have hw_lt :
        ‖w₀ (lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2)) -
          y_scaled (lp.single (E := fun _ : DyadicG ↦ K) 2 (enum i).1 (sk.v₀ (enum i).2))‖ <
        M_bd⁻¹ * (1 / 4 : ℝ) ^ j := by
      simp only [U_nbhd, Set.mem_iInter, Set.mem_ofPred_eq] at hw₀U
      exact hw₀U ⟨_, hξ⟩
    have hsub : M_bd • w₀ - y = M_bd • (w₀ - y_scaled) := by
      dsimp only [y_scaled]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hM_pos.ne', one_smul]
    rw [hsub, smul_apply, norm_smul, Real.norm_of_nonneg hM_pos.le, sub_apply]
    calc M_bd * ‖w₀ (lp.single 2 (enum i).1 (sk.v₀ (enum i).2)) -
            y_scaled (lp.single 2 (enum i).1 (sk.v₀ (enum i).2))‖
        < M_bd * (M_bd⁻¹ * (1 / 4 : ℝ) ^ j) := mul_lt_mul_of_pos_left hw_lt hM_pos
      _ = (1 / 4 : ℝ) ^ j := by rw [← mul_assoc, mul_inv_cancel₀ hM_pos.ne', one_mul]

private lemma exists_crossedSpan_sot_approx (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω)
    (y : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hy : y ∈ crossedVNA N (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep)
      (tomitaDeltaPow_unitary Ω hΩ_cyc hΩ_sep)
      (tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep)) :
    let U_mod := tomitaDeltaPow N Ω hΩ_cyc hΩ_sep
    let hU_unitary := tomitaDeltaPow_unitary Ω hΩ_cyc hΩ_sep
    let hU_star := tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep
    ∃ (w : ℕ → HaagerupSpace K →L[ℂ] HaagerupSpace K)
      (B : ℝ) (C : DyadicG → ℕ → ℝ),
      0 ≤ B ∧ (∀ g m, 0 ≤ C g m) ∧
      (∀ j, w j ∈ Submodule.span ℂ {T : HaagerupSpace K →L[ℂ] HaagerupSpace K |
        ∃ a ∈ N, ∃ h : DyadicG, T = crossedRep U_mod hU_unitary hU_star a * lpShift h}) ∧
      (∀ j, ‖w j‖ ≤ B) ∧
      (∀ (g : DyadicG) (m j : ℕ),
        ‖(w j - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2 ≤
          C g m * (1 / 16 : ℝ) ^ j) := by
  classical
  intro U_mod hU_unitary hU_star
  let hU_add : ∀ s t : ℝ, U_mod (s + t) = U_mod s * U_mod t :=
    tomitaDeltaPow_add N Ω hΩ_cyc hΩ_sep
  have hU_N : ∀ (t : ℝ) (a : K →L[ℂ] K), a ∈ N → U_mod t * a * U_mod (-t) ∈ N :=
    fun t _ ha ↦ tomita_modular_group_mem N Ω hΩ_cyc hΩ_sep t ha
  let M_bd : ℝ := ‖y‖ + 1
  have hM_pos : 0 < M_bd := by positivity
  have hcount : Countable (DyadicG × ℕ) := inferInstance
  let enum : ℕ → DyadicG × ℕ :=
    fun i ↦ (exists_surjective_nat (DyadicG × ℕ)).choose i
  have henum : Function.Surjective enum :=
    (exists_surjective_nat (DyadicG × ℕ)).choose_spec
  choose w hw_S hw_bd hw_lt using
    fun j ↦ exists_crossedSpan_fin_approx sk Ω hΩ_cyc hΩ_sep y hy enum j
  let C : DyadicG → ℕ → ℝ := fun g m ↦
    let i₀ := (henum (g, m)).choose
    max 1 ((16 : ℝ) ^ i₀ * (2 * M_bd * ‖sk.v₀ m‖) ^ 2)
  refine ⟨w, M_bd, C, hM_pos.le, fun g m ↦ le_trans zero_le_one (le_max_left _ _), fun j ↦ ?_,
    hw_bd, fun g m j ↦ ?_⟩
  · simpa only [exists_prop] using
      mem_starAlgebraAdjoin_crossedGenSet N U_mod hU_unitary hU_star hU_add hU_N (hw_S j)
  · let i₀ := (henum (g, m)).choose
    have hi₀ : enum i₀ = (g, m) := (henum (g, m)).choose_spec
    by_cases hle : i₀ ≤ j
    · have h1 := (hw_lt j i₀ hle).le
      rw [hi₀] at h1
      calc ‖(w j - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2
          ≤ ((1 / 4 : ℝ) ^ j) ^ 2 := by gcongr
        _ = 1 * (1 / 16 : ℝ) ^ j := by
            rw [one_mul, ← pow_mul, mul_comm j 2, pow_mul]; norm_num
        _ ≤ C g m * (1 / 16 : ℝ) ^ j := by gcongr; exact le_max_left _ _
    · have hlt : j ≤ i₀ := Nat.le_of_not_ge hle
      have hnorm_y : ‖y‖ ≤ M_bd := by dsimp only [M_bd]; linarith
      have hnorm : ‖w j - y‖ ≤ 2 * M_bd :=
        (norm_sub_le (w j) y).trans (by linarith [hw_bd j, hnorm_y])
      have hv : ‖(lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ = ‖sk.v₀ m‖ :=
        lp.norm_single (E := fun _ : DyadicG ↦ K) (p := 2) (by norm_num) g (sk.v₀ m)
      have hbd1 : ‖(w j - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ≤
          2 * M_bd * ‖sk.v₀ m‖ :=
        ((w j - y).le_opNorm _).trans (by
          rw [hv]; exact mul_le_mul_of_nonneg_right hnorm (norm_nonneg (sk.v₀ m)))
      have hsq : ‖(w j - y) (lp.single (E := fun _ : DyadicG ↦ K) 2 g (sk.v₀ m))‖ ^ 2 ≤
          (2 * M_bd * ‖sk.v₀ m‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hbd1 2
      have hpow : (1 / 16 : ℝ) ^ i₀ ≤ (1 / 16 : ℝ) ^ j :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
      have hid : (2 * M_bd * ‖sk.v₀ m‖) ^ 2 =
          ((16 : ℝ) ^ i₀ * (2 * M_bd * ‖sk.v₀ m‖) ^ 2) * (1 / 16 : ℝ) ^ i₀ := by
        rw [mul_comm ((16 : ℝ) ^ i₀) _, mul_assoc,
          mul_assoc _ ((16 : ℝ) ^ i₀) ((1 / 16 : ℝ) ^ i₀), ← mul_pow,
          show (16 : ℝ) * (1 / 16) = 1 by norm_num, one_pow, mul_one]
      have hleC : (16 : ℝ) ^ i₀ * (2 * M_bd * ‖sk.v₀ m‖) ^ 2 ≤ C g m := le_max_right _ _
      exact hsq.trans (hid.symm ▸ (mul_le_mul_of_nonneg_left hpow (by positivity)).trans
        (mul_le_mul_of_nonneg_right hleC (by positivity)))

lemma haagerupDisint_mem_crossedVNA (sk : CountableSkeleton K N) (Ω : K)
    (hΩ_cyc : N.IsCyclicVector Ω) (hΩ_sep : N.commutant.IsCyclicVector Ω)
    (y : HaagerupSpace K →L[ℂ] HaagerupSpace K)
    (hy : y ∈ crossedVNA N (tomitaDeltaPow N Ω hΩ_cyc hΩ_sep)
      (fun t ↦ ⟨by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_mul_neg ..,
        by rw [tomitaDeltaPow_star]; exact tomitaDeltaPow_neg_mul ..⟩)
      (tomitaDeltaPow_star N Ω hΩ_cyc hΩ_sep))
    (hy_comm : ∀ i,
      y * lp.ampliation DyadicG 2 (sk.z i) = lp.ampliation DyadicG 2 (sk.z i) * y) :
    let H_mod := tomitaH N Ω hΩ_cyc hΩ_sep
    ∀ᵐ x ∂skMeasure sk,
      ∃ hx_sa : IsSelfAdjoint (disintOp sk H_mod x),
        haagerupDisint sk y x ∈ crossedVNA (fiberAlg (sk := sk) x)
          (fiberDelta (disintOp sk H_mod x) hx_sa)
          (fun t ↦ fiberDelta_unitary hx_sa t)
          (fun t ↦ fiberDelta_star hx_sa t) := by
  intro H_mod
  obtain ⟨w, B, C, hB, hC, hw_span, hw_bd, hfast⟩ :=
    exists_crossedSpan_sot_approx sk Ω hΩ_cyc hΩ_sep y hy
  have hspan_comm := crossedSpan_comm_ampliation sk Ω hΩ_cyc hΩ_sep
  have hsot := ae_haagerupDisint_sot_tendsto sk w y (fun j i ↦ hspan_comm (w j) (hw_span j) i)
    hy_comm B hB hw_bd C hC hfast
  have hdis := fun j ↦ crossedSpan_disint_mem sk Ω hΩ_cyc hΩ_sep (w j) (hw_span j)
  filter_upwards [hsot, ae_all_iff.mpr hdis] with x hxsot hxw
  obtain ⟨hx_sa, _⟩ := hxw 0
  refine ⟨hx_sa, ?_⟩
  let Mx := crossedVNA (fiberAlg (sk := sk) x) (fiberDelta (disintOp sk H_mod x) hx_sa)
    (fun t ↦ fiberDelta_unitary hx_sa t) (fun t ↦ fiberDelta_star hx_sa t)
  change haagerupDisint sk y x ∈ Mx
  rw [← Mx.commutant_commutant, mem_commutant_iff]
  intro b hb
  ext1 u
  simp only [mul_apply_eq_comp]
  have h1 : Tendsto (fun j ↦ (haagerupDisint sk (w j) x) (b u)) atTop
      (𝓝 ((haagerupDisint sk y x) (b u))) := hxsot (b u)
  have h2 : Tendsto (fun j ↦ b ((haagerupDisint sk (w j) x) u)) atTop
      (𝓝 (b ((haagerupDisint sk y x) u))) :=
    b.continuous.continuousAt.tendsto.comp (hxsot u)
  have heq : ∀ j, (haagerupDisint sk (w j) x) (b u) = b ((haagerupDisint sk (w j) x) u) :=
    fun j ↦ by
      obtain ⟨_, hxwj⟩ := hxw j
      have hc := congrArg (fun T : HaagerupSpace (fiberSubspace sk x) →L[ℂ] _ ↦ T u)
        (mem_commutant_iff.mp hb (haagerupDisint sk (w j) x) hxwj)
      simpa only [mul_apply_eq_comp] using hc
  exact tendsto_nhds_unique h2 (h1.congr heq)

end HaagerupCrossedDisint

end VonNeumannAlgebra

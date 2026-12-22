module

public import PaperLib.Analysis.OperatorAlgebraClassification.KCETomitaConj

import TauCeti.Analysis.InnerProductSpace.ProjValMeasure.DominatedConvergence

/-!
# Tomita–Takesaki Key Resolvent Lemma and Exact Bounded Operator Equation

This module establishes the bounded Rieffel–van Daele resolvent lemma
(`VonNeumannAlgebra.exists_tomita_resolvent_element`) and the exact bounded operator equation
(`VonNeumannAlgebra.tomita_bounded_operator_eq`):
$$R (J a' J) R = \lambda H x_\lambda (2 - H) + \lambda^{-1} (2 - H) x_\lambda H.$$

## Main declarations

* `VonNeumannAlgebra.exists_tomita_resolvent_element`: existence of a bounded resolvent element
  `x ∈ M` with `‖x‖ ≤ (1 / 2) ‖y'‖` for `y' ∈ M'_sa` and `λ > 0`.
* `VonNeumannAlgebra.tomita_bounded_operator_eq`: exact bounded operator equation
  `R (J a' J) R = λ H x (2 - H) + λ⁻¹ (2 - H) x H`.
-/

@[expose] public section
noncomputable section

open scoped CStarAlgebra ComplexOrder InnerProductSpace Topology
open Filter MeasureTheory TauCeti

namespace VonNeumannAlgebra

variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Key Resolvent Lemma and Exact Bounded Operator Equation -/

section ResolventLemma

private lemma nonneg_spectrum_complex_re_nonneg {A : K →L[ℂ] K} (hA : 0 ≤ A)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) : z.im = 0 ∧ 0 ≤ z.re := by
  have hsa : IsSelfAdjoint A := hA.isSelfAdjoint
  have him : z.im = 0 := hsa.mem_spectrum_eq_re hz ▸ Complex.ofReal_im _
  have hre : (z.re : ℂ) = z := (hsa.mem_spectrum_eq_re hz).symm
  have hmem : z.re ∈ spectrum ℝ A := (spectrum.algebraMap_mem_iff ℝ).mp (hre.symm ▸ hz)
  exact ⟨him, spectrum_nonneg_of_nonneg (𝕜 := ℝ) hA hmem⟩

private lemma le_one_spectrum_complex_re_le {A : K →L[ℂ] K} (hA_nn : 0 ≤ A) (hA_le : A ≤ 1)
    {z : ℂ} (hz : z ∈ spectrum ℂ A) : z.re ≤ 1 := by
  have ⟨him, _⟩ := nonneg_spectrum_complex_re_nonneg hA_nn hz
  have _ : IsSelfAdjoint A := hA_nn.isSelfAdjoint
  have hz_re : z.re ∈ spectrum ℝ A := by
    have hz_eq : (z.re : ℂ) = z := Complex.ext rfl (by simp [him])
    exact (spectrum.algebraMap_mem_iff ℝ).mp (hz_eq.symm ▸ hz)
  have hcfc : cfc (fun t : ℝ ↦ 1 - t) A = (1 : K →L[ℂ] K) - A := by
    rw [cfc_sub (f := fun _ : ℝ ↦ (1 : ℝ)) (g := fun t : ℝ ↦ t) A, cfc_const (1 : ℝ) A,
      cfc_id' ℝ A, map_one]
  have hspec1 : 1 - z.re ∈ spectrum ℝ ((1 : K →L[ℂ] K) - A) := by
    rw [← hcfc, cfc_map_spectrum (f := fun t : ℝ ↦ 1 - t) (a := A)]
    exact ⟨z.re, hz_re, rfl⟩
  linarith [spectrum_nonneg_of_nonneg (𝕜 := ℝ) (sub_nonneg.mpr hA_le) hspec1]

private lemma borelCalculus_mem_vonNeumann {M : VonNeumannAlgebra K} {a : K →L[ℂ] K}
    [IsStarNormal a] (ha : a ∈ M) (f : BoundedBorelFunction (spectrum ℂ a)) :
    a.borelCalculus f ∈ M := by
  rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
  intro b' hb'
  have hcomm : Commute b' a := (M.mem_commutant_iff.mp hb' a ha).symm
  exact ((a.forall_commute_borelCalculus_iff b').mpr hcomm f).eq

private lemma tomita_resolvent_den_pos {lam : ℝ} (hlam : 0 < lam) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    0 < lam * (2 - t) + lam⁻¹ * t ∧ 0 < lam * t + lam⁻¹ * (2 - t) := by
  have hmin : 0 < min lam lam⁻¹ := lt_min hlam (inv_pos.mpr hlam)
  refine ⟨?_, ?_⟩
  · have h1 : min lam lam⁻¹ * (2 - t) ≤ lam * (2 - t) :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) (sub_nonneg.mpr ht.2)
    have h2 : min lam lam⁻¹ * t ≤ lam⁻¹ * t :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) ht.1
    linarith
  · have h1 : min lam lam⁻¹ * t ≤ lam * t :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1
    have h2 : min lam lam⁻¹ * (2 - t) ≤ lam⁻¹ * (2 - t) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr ht.2)
    linarith

private lemma tomita_resolvent_vectors (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)
    {y' : K →L[ℂ] K} (hy' : y' ∈ M.commutant) (hy'_sa : IsSelfAdjoint y')
    {lam : ℝ} (hlam : 0 < lam) :
    let H := tomitaH M Ω hΩ_cyc hΩ_sep
    let v_m : K := H (cfc (fun t : ℝ ↦ (lam * t + lam⁻¹ * (2 - t))⁻¹) H (y' Ω))
    let v_p : K := H (cfc (fun t : ℝ ↦ (lam * (2 - t) + lam⁻¹ * t)⁻¹) H (y' Ω))
    (∀ a' ∈ M.commutant, ⟪a' Ω, v_m⟫_ℂ = ⟪a' v_p, Ω⟫_ℂ) ∧
    (∀ b ∈ M, lam * ⟪v_m, (star b) Ω⟫_ℂ + lam⁻¹ * ⟪b Ω, v_p⟫_ℂ = ⟪b Ω, y' Ω⟫_ℂ) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let R := tomitaR M Ω hΩ_cyc hΩ_sep
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  let A_sq : K →L[ℂ] K := cfc Real.sqrt H
  let B_sq : K →L[ℂ] K := cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H)
  let fA : ℝ → ℝ := fun t ↦ (lam * (2 - t) + lam⁻¹ * t)⁻¹
  let fB : ℝ → ℝ := fun t ↦ (lam * t + lam⁻¹ * (2 - t))⁻¹
  let A_inv : K →L[ℂ] K := cfc fA H
  let B_inv : K →L[ℂ] K := cfc fB H
  let v_m : K := H (B_inv (y' Ω))
  let v_p : K := H (A_inv (y' Ω))
  have _ : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  have hcont_A_Icc : ContinuousOn fA (Set.Icc 0 2) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (tomita_resolvent_den_pos hlam ht).1.ne'
  have hcont_B_Icc : ContinuousOn fB (Set.Icc 0 2) :=
    ContinuousOn.inv₀ (by fun_prop) fun t ht ↦ (tomita_resolvent_den_pos hlam ht).2.ne'
  have hcont_A : ContinuousOn fA (spectrum ℝ H) :=
    hcont_A_Icc.mono fun t ht ↦ tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht
  have hcont_B : ContinuousOn fB (spectrum ℝ H) :=
    hcont_B_Icc.mono fun t ht ↦ tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht
  have h2H_cfc : (2 : ℝ) • (1 : K →L[ℂ] K) - H = cfc (fun t : ℝ ↦ 2 - t) H :=
    two_sub_tomitaH_eq_cfc M Ω hΩ_cyc hΩ_sep
  have hR_cfc : R = cfc (fun t : ℝ ↦ Real.sqrt (t * (2 - t))) H := by
    rw [show R = cfc Real.sqrt (H * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)) from rfl,
      tomitaH_mul_two_sub_eq_cfc, ← cfc_comp (g := Real.sqrt) (f := fun t : ℝ ↦ t * (2 - t)) H]
    rfl
  have hBsq_cfc : B_sq = cfc (fun t : ℝ ↦ Real.sqrt (2 - t)) H := by
    rw [show B_sq = cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H) from rfl, h2H_cfc,
      ← cfc_comp (g := Real.sqrt) (f := fun t : ℝ ↦ 2 - t) H]; rfl
  have hBA : B_sq * A_sq = R := by
    rw [hBsq_cfc, show A_sq = cfc Real.sqrt H from rfl, hR_cfc,
      ← cfc_mul (f := fun t : ℝ ↦ Real.sqrt (2 - t)) (g := Real.sqrt) H]
    exact cfc_congr fun t ht ↦ by
      rw [← Real.sqrt_mul (sub_nonneg.mpr (tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht).2),
        mul_comm]
  have hR_y' : R (y' Ω) = ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (J (y' Ω)) := by
    have h := tomita_sqrt_mem_commutant M Ω hΩ_cyc hΩ_sep hy'
    rw [hy'_sa.star_eq] at h
    have h2 := congrArg B_sq h
    have hL : B_sq (A_sq (y' Ω)) = R (y' Ω) := congr($hBA (y' Ω))
    have hR' : B_sq (B_sq (J (y' Ω))) = ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (J (y' Ω)) :=
      congr($(cfc_sqrt_two_sub_tomitaH_sq M Ω hΩ_cyc hΩ_sep) (J (y' Ω)))
    rw [← hL, ← hR']; exact h2
  have hJ_Ainv (u : K) : J (A_inv u) = B_inv (J u) := by
    change tomitaJ M Ω hΩ_cyc hΩ_sep (cfc fA H u) = cfc fB H (J u)
    rw [tomitaJ_cfc_H M Ω hΩ_cyc hΩ_sep fA hcont_A_Icc u, h2H_cfc,
      ← cfc_comp (g := fA) (f := fun t : ℝ ↦ 2 - t) H (hg := by
        refine hcont_A_Icc.mono fun s hs ↦ ?_
        rcases hs with ⟨t, ht, rfl⟩
        have ⟨h0, h2⟩ := tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht
        exact ⟨by linarith, by linarith⟩)]
    have heq : cfc (fA ∘ fun t : ℝ ↦ 2 - t) H = cfc fB H :=
      cfc_congr fun t _ ↦ by simp only [Function.comp_apply, fA, fB, sub_sub_cancel]
    rw [heq]
  have hJ_Binv (u : K) : J (B_inv u) = A_inv (J u) := by
    have h := congrArg J (hJ_Ainv (J u))
    simpa only [J, tomitaJ_involutive] using h.symm
  have hcfc_comm (f g : ℝ → ℝ) (hf : ContinuousOn f (spectrum ℝ H))
      (hg : ContinuousOn g (spectrum ℝ H)) : cfc f H * cfc g H = cfc g H * cfc f H := by
    rw [← cfc_mul (f := f) (g := g) H, ← cfc_mul (f := g) (g := f) H]
    exact cfc_congr fun _ _ ↦ mul_comm _ _
  have hJ_vp : J v_p = R (B_inv (y' Ω)) := by
    change tomitaJ M Ω hΩ_cyc hΩ_sep (H (A_inv (y' Ω))) = R (B_inv (y' Ω))
    rw [tomitaJ_H, hJ_Ainv]
    have hcomm1 : ((2 : ℝ) • (1 : K →L[ℂ] K) - H) * B_inv =
        B_inv * ((2 : ℝ) • (1 : K →L[ℂ] K) - H) := by
      rw [h2H_cfc]; exact hcfc_comm (fun t ↦ 2 - t) fB (by fun_prop) hcont_B
    have hcomm2 : B_inv * R = R * B_inv := by
      rw [hR_cfc]; exact hcfc_comm fB (fun t ↦ Real.sqrt (t * (2 - t))) hcont_B (by fun_prop)
    calc ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (B_inv (J (y' Ω)))
      _ = B_inv (((2 : ℝ) • (1 : K →L[ℂ] K) - H) (J (y' Ω))) := congr($hcomm1 (J (y' Ω)))
      _ = B_inv (R (y' Ω)) := by rw [← hR_y']
      _ = R (B_inv (y' Ω)) := congr($hcomm2 (y' Ω))
  have hJ_vm : J v_m = R (A_inv (y' Ω)) := by
    change tomitaJ M Ω hΩ_cyc hΩ_sep (H (B_inv (y' Ω))) = R (A_inv (y' Ω))
    rw [tomitaJ_H, hJ_Binv]
    have hcomm1 : ((2 : ℝ) • (1 : K →L[ℂ] K) - H) * A_inv =
        A_inv * ((2 : ℝ) • (1 : K →L[ℂ] K) - H) := by
      rw [h2H_cfc]; exact hcfc_comm (fun t ↦ 2 - t) fA (by fun_prop) hcont_A
    have hcomm2 : A_inv * R = R * A_inv := by
      rw [hR_cfc]; exact hcfc_comm fA (fun t ↦ Real.sqrt (t * (2 - t))) hcont_A (by fun_prop)
    calc ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (A_inv (J (y' Ω)))
      _ = A_inv (((2 : ℝ) • (1 : K →L[ℂ] K) - H) (J (y' Ω))) := congr($hcomm1 (J (y' Ω)))
      _ = A_inv (R (y' Ω)) := by rw [← hR_y']
      _ = R (A_inv (y' Ω)) := congr($hcomm2 (y' Ω))
  have hA_sa : IsSelfAdjoint A_sq := (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _).isSelfAdjoint
  have hB_sa : IsSelfAdjoint B_sq := (cfc_nonneg fun _ _ ↦ Real.sqrt_nonneg _).isSelfAdjoint
  refine ⟨fun a' ha' ↦ ?_, fun b hb ↦ ?_⟩
  · calc ⟪a' Ω, v_m⟫_ℂ
      _ = ⟪a' Ω, A_sq (A_sq (B_inv (y' Ω)))⟫_ℂ := by
          have hsq : A_sq * A_sq = H := cfc_sqrt_tomitaH_sq M Ω hΩ_cyc hΩ_sep
          change ⟪a' Ω, H (B_inv (y' Ω))⟫_ℂ = ⟪a' Ω, (A_sq * A_sq) (B_inv (y' Ω))⟫_ℂ
          rw [hsq]
      _ = ⟪A_sq (a' Ω), A_sq (B_inv (y' Ω))⟫_ℂ := (hA_sa.isSymmetric _ _).symm
      _ = ⟪B_sq (J ((star a') Ω)), A_sq (B_inv (y' Ω))⟫_ℂ := by
          rw [tomita_sqrt_mem_commutant M Ω hΩ_cyc hΩ_sep ha']
      _ = ⟪J ((star a') Ω), B_sq (A_sq (B_inv (y' Ω)))⟫_ℂ := hB_sa.isSymmetric _ _
      _ = ⟪J ((star a') Ω), R (B_inv (y' Ω))⟫_ℂ := by rw [← hBA]; rfl
      _ = ⟪J ((star a') Ω), J v_p⟫_ℂ := by rw [← hJ_vp]
      _ = ⟪v_p, (star a') Ω⟫_ℂ := tomitaJ_inner M Ω hΩ_cyc hΩ_sep _ _
      _ = ⟪a' v_p, Ω⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
  · have h1 : ⟪v_m, (star b) Ω⟫_ℂ = ⟪b Ω, ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (A_inv (y' Ω))⟫_ℂ := by
      calc ⟪v_m, (star b) Ω⟫_ℂ
        _ = ⟪J ((star b) Ω), J v_m⟫_ℂ := (tomitaJ_inner M Ω hΩ_cyc hΩ_sep _ _).symm
        _ = ⟪J ((star b) Ω), A_sq (B_sq (A_inv (y' Ω)))⟫_ℂ := by
            rw [hJ_vm]; change ⟪_, R (A_inv (y' Ω))⟫_ℂ = ⟪_, (A_sq * B_sq) (A_inv (y' Ω))⟫_ℂ
            dsimp only [R]; rw [tomitaR_eq_sqrt_mul]
        _ = ⟪A_sq (J ((star b) Ω)), B_sq (A_inv (y' Ω))⟫_ℂ := (hA_sa.isSymmetric _ _).symm
        _ = ⟪B_sq (b Ω), B_sq (A_inv (y' Ω))⟫_ℂ := by
            rw [← tomita_sqrt_mem M Ω hΩ_cyc hΩ_sep hb]
        _ = ⟪b Ω, B_sq (B_sq (A_inv (y' Ω)))⟫_ℂ := hB_sa.isSymmetric _ _
        _ = ⟪b Ω, ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (A_inv (y' Ω))⟫_ℂ := by
            have hsq : B_sq * B_sq = (2 : ℝ) • (1 : K →L[ℂ] K) - H :=
              cfc_sqrt_two_sub_tomitaH_sq M Ω hΩ_cyc hΩ_sep
            change ⟪b Ω, (B_sq * B_sq) (A_inv (y' Ω))⟫_ℂ = _
            rw [hsq]
    have hsum_A : (lam • ((2 : ℝ) • (1 : K →L[ℂ] K) - H) + lam⁻¹ • H) * A_inv = 1 := by
      have hL : lam • ((2 : ℝ) • (1 : K →L[ℂ] K) - H) + lam⁻¹ • H =
          cfc (fun t : ℝ ↦ lam * (2 - t) + lam⁻¹ * t) H := by
        rw [cfc_add (f := fun t : ℝ ↦ lam * (2 - t)) (g := fun t : ℝ ↦ lam⁻¹ * t) H,
          cfc_mul (f := fun _ : ℝ ↦ lam) (g := fun t : ℝ ↦ 2 - t) H, cfc_const lam H, ← h2H_cfc,
          cfc_mul (f := fun _ : ℝ ↦ lam⁻¹) (g := fun t : ℝ ↦ t) H, cfc_const lam⁻¹ H, cfc_id' ℝ H]
        simp [Algebra.algebraMap_eq_smul_one]
      rw [hL, show A_inv = cfc fA H from rfl,
        ← cfc_mul (f := fun t : ℝ ↦ lam * (2 - t) + lam⁻¹ * t) (g := fA) H]
      calc cfc (fun t : ℝ ↦ (lam * (2 - t) + lam⁻¹ * t) * fA t) H
        _ = cfc (fun _ : ℝ ↦ (1 : ℝ)) H := cfc_congr fun t ht ↦
            mul_inv_cancel₀ (tomita_resolvent_den_pos hlam
              (tomitaH_spectrum_subset M Ω hΩ_cyc hΩ_sep ht)).1.ne'
        _ = 1 := by rw [cfc_const (1 : ℝ) H, map_one]
    rw [h1]
    have h1' : (lam : ℂ) * ⟪b Ω, ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (A_inv (y' Ω))⟫_ℂ +
        ((lam⁻¹ : ℝ) : ℂ) * ⟪b Ω, H (A_inv (y' Ω))⟫_ℂ =
        ⟪b Ω, ((lam • ((2 : ℝ) • (1 : K →L[ℂ] K) - H) + lam⁻¹ • H) * A_inv) (y' Ω)⟫_ℂ := by
      rw [mul_apply_eq_comp, add_apply, smul_apply, smul_apply,
        show lam • ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (A_inv (y' Ω)) =
          (lam : ℂ) • ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (A_inv (y' Ω)) from rfl,
        show lam⁻¹ • H (A_inv (y' Ω)) = ((lam⁻¹ : ℝ) : ℂ) • H (A_inv (y' Ω)) from rfl,
        inner_add_right, inner_smul_right, inner_smul_right]
    change (lam : ℂ) * ⟪b Ω, ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (A_inv (y' Ω))⟫_ℂ +
      ((lam⁻¹ : ℝ) : ℂ) * ⟪b Ω, H (A_inv (y' Ω))⟫_ℂ = ⟪b Ω, y' Ω⟫_ℂ
    rw [h1', hsum_A, one_apply_eq_self]

private lemma tomita_resolvent_block (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_sep : M.commutant.IsCyclicVector Ω) (v_m v_p : K)
    (hid1 : ∀ a' ∈ M.commutant, ⟪a' Ω, v_m⟫_ℂ = ⟪a' v_p, Ω⟫_ℂ) :
    ∃ (f11 f12 : K →L[ℂ] K),
      f11 ∈ M ∧ f12 ∈ M ∧ IsSelfAdjoint f11 ∧ 0 ≤ f11 ∧ f11 ≤ 1 ∧
      f12 * star f12 = f11 * (1 - f11) ∧
      f11 Ω + f12 v_p = Ω ∧ f11 v_m = f12 Ω ∧ LinearMap.ker f11.toLinearMap = ⊥ := by
  let L0' : Submodule ℂ (WithLp 2 (K × K)) :=
    { carrier := {v | ∃ a' ∈ M.commutant, v = WithLp.toLp 2 (a' Ω, a' v_p)}
      add_mem' := by
        rintro _ _ ⟨a', ha', rfl⟩ ⟨b', hb', rfl⟩
        exact ⟨a' + b', M.commutant.add_mem ha' hb', by apply WithLp.ofLp_injective; simp⟩
      zero_mem' := ⟨0, M.commutant.zero_mem, by apply WithLp.ofLp_injective; rfl⟩
      smul_mem' := by
        rintro c _ ⟨a', ha', rfl⟩
        exact ⟨c • a', M.commutant.smul_mem ha' c, by apply WithLp.ofLp_injective; simp⟩ }
  let L' : Submodule ℂ (WithLp 2 (K × K)) := L0'.topologicalClosure
  have hinv' (a' : K →L[ℂ] K) (ha' : a' ∈ M.commutant) (v : WithLp 2 (K × K)) (hv : v ∈ L') :
      diagProdCLM a' v ∈ L' := by
    have hcl : IsClosed {w : WithLp 2 (K × K) | diagProdCLM a' w ∈ L'} :=
      isClosed_closure.preimage (diagProdCLM a').continuous
    have hv' : v ∈ closure (L0' : Set (WithLp 2 (K × K))) := hv
    refine closure_minimal ?_ hcl hv'
    rintro _ ⟨b', hb', rfl⟩
    exact Submodule.le_topologicalClosure _ ⟨a' * b', M.commutant.mul_mem ha' hb', rfl⟩
  obtain ⟨f11, f12, f22, hf11', hf12', -, hf11_sa, hf11_nn, hf11_le, -, -, -, hfmul,
    hmemL', horthL'⟩ := blockProj_mem_commutant M.commutant L' isClosed_closure hinv'
  have hf11 : f11 ∈ M := by rwa [M.commutant_commutant] at hf11'
  have hf12 : f12 ∈ M := by rwa [M.commutant_commutant] at hf12'
  have hf1 : f11 Ω + f12 v_p = Ω :=
    (hmemL' Ω v_p (Submodule.le_topologicalClosure _ ⟨1, M.commutant.one_mem, by simp⟩)).1
  have hf2 : f11 v_m = f12 Ω := by
    have h0 := (horthL' v_m (-Ω) (by
      rw [Submodule.mem_orthogonal]; intro v hv
      have hcl : IsClosed {w : WithLp 2 (K × K) | ⟪w, WithLp.toLp 2 (v_m, -Ω)⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hv' : v ∈ closure (L0' : Set (WithLp 2 (K × K))) := hv
      refine closure_minimal ?_ hcl hv'
      rintro _ ⟨a', ha', rfl⟩
      change ⟪WithLp.toLp 2 (a' Ω, a' v_p), WithLp.toLp 2 (v_m, -Ω)⟫_ℂ = 0
      rw [WithLp.prod_inner_apply]
      change ⟪a' Ω, v_m⟫_ℂ + ⟪a' v_p, -Ω⟫_ℂ = 0
      rw [inner_neg_right, hid1 a' ha']; ring)).1
    rw [map_neg, ← sub_eq_add_neg, sub_eq_zero] at h0; exact h0
  have hf11_ker_bot : LinearMap.ker f11.toLinearMap = ⊥ := by
    let p : K →L[ℂ] K := (LinearMap.ker f11.toLinearMap).starProjection
    have hp_mem : p ∈ M := by
      have h1p := M.starProjection_ker_orthogonal_mem hf11
      have hsum : p + (LinearMap.ker f11.toLinearMap)ᗮ.starProjection = 1 := by
        ext1 v; exact Submodule.starProjection_add_starProjection_orthogonal v
      rw [show p = 1 - (LinearMap.ker f11.toLinearMap)ᗮ.starProjection from eq_sub_of_add_eq hsum]
      exact M.sub_mem M.one_mem h1p
    have hp_f11 : p * f11 = 0 := by
      have hf11_p : f11 * p = 0 := by
        ext1 v
        exact LinearMap.mem_ker.mp
            ((LinearMap.ker f11.toLinearMap).orthogonalProjectionOnto v).property
      have hp_sa : IsSelfAdjoint p := by
        rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
        ext1 u; apply ext_inner_left ℂ; intro v
        rw [ContinuousLinearMap.adjoint_inner_right]
        exact (LinearMap.ker f11.toLinearMap).inner_starProjection_left_eq_right v u
      calc p * f11 = star (f11 * p) := by rw [star_mul, hp_sa.star_eq, hf11_sa.star_eq]
        _ = 0 := by rw [hf11_p, star_zero]
    have hp_f12 : p * f12 = 0 := by
      have h0 : p * f12 * star (p * f12) = 0 := by
        calc p * f12 * star (p * f12)
          _ = p * (f12 * star f12) * star p := by rw [star_mul]; noncomm_ring
          _ = p * (f11 * (1 - f11)) * star p := by rw [hfmul]
          _ = (p * f11) * (1 - f11) * star p := by noncomm_ring
          _ = 0 := by rw [hp_f11, zero_mul, zero_mul]
      have hnorm : ‖p * f12‖ * ‖p * f12‖ = 0 := by
        have h := CStarRing.norm_star_mul_self (x := star (p * f12))
        rw [star_star, h0, norm_zero, norm_star] at h; exact h.symm
      exact norm_eq_zero.mp (mul_self_eq_zero.mp hnorm)
    have hp_Ω : p Ω = 0 := by
      calc p Ω = p (f11 Ω + f12 v_p) := by rw [hf1]
        _ = (p * f11) Ω + (p * f12) v_p := by rw [map_add]; rfl
        _ = 0 := by rw [hp_f11, hp_f12]; simp
    have hp_zero : p = 0 :=
      (M.isSeparatingVector_iff_isCyclicVector_commutant.mpr hΩ_sep) hp_mem hp_Ω
    rw [Submodule.eq_bot_iff]; intro v hv
    have hpv : p v = v := (LinearMap.ker f11.toLinearMap).starProjection_eq_self_iff.mpr hv
    rw [hp_zero, zero_apply] at hpv; exact hpv.symm
  exact ⟨f11, f12, hf11, hf12, hf11_sa, hf11_nn, hf11_le, hfmul, hf1, hf2, hf11_ker_bot⟩

private lemma tomita_resolvent_lower_bound (Ω : K) {f11 : K →L[ℂ] K} [IsStarNormal f11]
    (hf11_nn : 0 ≤ f11) {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε)
    (hS : MeasurableSet ({z : spectrum ℂ f11 | δ ≤ z.val.re ∧ z.val.re ≤ ε}))
    (g_sym : BoundedBorelFunction (spectrum ℂ f11))
    (hg_sym : ∀ z : spectrum ℂ f11,
      g_sym z = if z ∈ ({z : spectrum ℂ f11 | δ ≤ z.val.re ∧ z.val.re ≤ ε}) then (z.val)⁻¹ else 0) :
    let S : Set (spectrum ℂ f11) := {z | δ ≤ z.val.re ∧ z.val.re ≤ ε}
    let e : K →L[ℂ] K := f11.spectralPVM.proj S hS
    let g : K →L[ℂ] K := f11.borelCalculus g_sym
    ((1 - ε) / ε) * ‖e Ω‖ ^ 2 ≤ (⟪Ω, (g * (1 - f11)) Ω⟫_ℂ).re := by
  let S : Set (spectrum ℂ f11) := {z | δ ≤ z.val.re ∧ z.val.re ≤ ε}
  let e : K →L[ℂ] K := f11.spectralPVM.proj S hS
  let g : K →L[ℂ] K := f11.borelCalculus g_sym
  have he_eq : e = f11.borelCalculus (BoundedBorelFunction.indicator S hS 1) :=
    (f11.borelCalculus_indicator hS).symm
  have he_sa : IsSelfAdjoint e := by
    rw [IsSelfAdjoint, he_eq, ← map_star]
    congr 1; ext z; by_cases hz : z ∈ S <;> simp [hz]
  have he_idem : e * e = e := by
    rw [he_eq, ← map_mul]; congr 1; ext z; by_cases hz : z ∈ S <;> simp [hz]
  let h_re : spectrum ℂ f11 → ℝ :=
    fun z ↦ if z ∈ S then (z.val.re)⁻¹ * (1 - z.val.re) - (1 - ε) / ε else 0
  have hh_nn (z : spectrum ℂ f11) : 0 ≤ h_re z := by
    dsimp only [h_re]; split_ifs with hz
    · have hz_pos : 0 < z.val.re := lt_of_lt_of_le hδ hz.1
      have hε_pos : 0 < ε := lt_of_lt_of_le hδ hδε
      have h1' : (1 - ε) * z.val.re ≤ (1 - z.val.re) * ε := by nlinarith [hz.2]
      rw [sub_nonneg, div_le_iff₀ hε_pos, ← div_eq_inv_mul, div_mul_eq_mul_div,
        le_div_iff₀ hz_pos]
      exact h1'
    · exact le_rfl
  have hmeas_re : Measurable h_re :=
    Measurable.ite hS (((measurable_inv.comp
      (Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable)).mul
      (measurable_const.sub
        (Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable))).sub
      measurable_const) measurable_const
  let sq_sym : BoundedBorelFunction (spectrum ℂ f11) :=
    BoundedBorelFunction.ofFunction (fun z ↦ (Real.sqrt (h_re z) : ℂ))
      (Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hmeas_re))
      ⟨Real.sqrt (δ⁻¹ + |(1 - ε) / ε|), Real.sqrt_nonneg _, fun z ↦ by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
        refine Real.sqrt_le_sqrt ?_
        dsimp only [h_re]; split_ifs with hz
        · have hz_pos : 0 < z.val.re := lt_of_lt_of_le hδ hz.1
          have h1z : 1 - z.val.re ≤ 1 := by linarith
          have hinv : (z.val.re)⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hz.1
          have hprod : (z.val.re)⁻¹ * (1 - z.val.re) ≤ δ⁻¹ :=
            (mul_le_mul_of_nonneg_left h1z (inv_nonneg.mpr hz_pos.le)).trans (by linarith)
          linarith [neg_abs_le ((1 - ε) / ε)]
        · positivity⟩
  have hdiff_eq : g * (1 - f11) - ((1 - ε) / ε : ℝ) • e =
      f11.borelCalculus (star sq_sym * sq_sym) := by
    have h1f : (1 : K →L[ℂ] K) - f11 = f11.borelCalculus (1 - f11.spectrumId) := by
      rw [map_sub f11.borelCalculus, map_one f11.borelCalculus, f11.borelCalculus_spectrumId]
    have hg1f : g * (1 - f11) = f11.borelCalculus (g_sym * (1 - f11.spectrumId)) := by
      rw [h1f, ← map_mul f11.borelCalculus]
    have hce : ((1 - ε) / ε : ℝ) • e =
        f11.borelCalculus ((((1 - ε) / ε : ℝ) : ℂ) • BoundedBorelFunction.indicator S hS 1) := by
      rw [map_smul f11.borelCalculus, ← he_eq]; rfl
    have hsym_eq : g_sym * (1 - f11.spectrumId) -
        (((1 - ε) / ε : ℝ) : ℂ) • BoundedBorelFunction.indicator S hS 1 =
        star sq_sym * sq_sym := by
      ext z
      simp only [sub_apply, mul_apply, smul_apply, BoundedBorelFunction.ofFunction_apply,
        ContinuousLinearMap.spectrumId_apply, BoundedBorelFunction.indicator_apply,
        one_apply, sq_sym, BoundedBorelFunction.star_apply, RCLike.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, Real.mul_self_sqrt (hh_nn z), h_re, hg_sym z]
      by_cases hz : z ∈ S
      · have him := (nonneg_spectrum_complex_re_nonneg hf11_nn z.property).1
        have hz_eq : (z.val.re : ℂ) = z.val := Complex.ext rfl (by simp [him])
        simp only [S, hz, ↓reduceIte, Set.indicator_of_mem, one_apply, smul_eq_mul, mul_one,
          Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_one, hz_eq]
      · simp [S, hz]
    calc g * (1 - f11) - ((1 - ε) / ε : ℝ) • e
      _ = f11.borelCalculus (g_sym * (1 - f11.spectrumId)) -
          f11.borelCalculus ((((1 - ε) / ε : ℝ) : ℂ) • BoundedBorelFunction.indicator S hS 1) :=
          congrArg₂ Sub.sub hg1f hce
      _ = f11.borelCalculus (g_sym * (1 - f11.spectrumId) -
          (((1 - ε) / ε : ℝ) : ℂ) • BoundedBorelFunction.indicator S hS 1) :=
          (map_sub f11.borelCalculus _ _).symm
      _ = f11.borelCalculus (star sq_sym * sq_sym) := congrArg f11.borelCalculus hsym_eq
  have hre_nn : 0 ≤ (⟪Ω, (g * (1 - f11) - ((1 - ε) / ε : ℝ) • e) Ω⟫_ℂ).re := by
    let T : K →L[ℂ] K := f11.borelCalculus sq_sym
    have hTT : g * (1 - f11) - ((1 - ε) / ε : ℝ) • e = star T * T := by
      rw [hdiff_eq, map_mul f11.borelCalculus, map_star f11.borelCalculus]
    have hinner : ⟪Ω, (g * (1 - f11) - ((1 - ε) / ε : ℝ) • e) Ω⟫_ℂ = ⟪T Ω, T Ω⟫_ℂ := by
      rw [hTT]; change ⟪Ω, (star T) (T Ω)⟫_ℂ = ⟪T Ω, T Ω⟫_ℂ
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    rw [hinner, inner_self_eq_norm_sq_to_K]
    simpa [sq, Complex.mul_re] using sq_nonneg ‖T Ω‖
  rw [sub_apply, smul_apply, inner_sub_right, show ((1 - ε) / ε : ℝ) • e Ω =
    (((1 - ε) / ε : ℝ) : ℂ) • e Ω from rfl, inner_smul_right,
    Complex.sub_re, Complex.re_ofReal_mul] at hre_nn
  have he_sq : (⟪Ω, e Ω⟫_ℂ).re = ‖e Ω‖ ^ 2 := by
    have : ⟪Ω, e Ω⟫_ℂ = ⟪e Ω, e Ω⟫_ℂ := by
      calc ⟪Ω, e Ω⟫_ℂ = ⟪Ω, (e * e) Ω⟫_ℂ := by rw [he_idem]
        _ = ⟪e Ω, e Ω⟫_ℂ := (he_sa.isSymmetric _ _).symm
    rw [this, inner_self_eq_norm_sq_to_K]; simp [sq, Complex.mul_re]
  rw [he_sq] at hre_nn; linarith

private lemma tomita_resolvent_no_mid (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_sep : M.commutant.IsCyclicVector Ω)
    {y' f11 f12 : K →L[ℂ] K} [IsStarNormal f11]
    (hy' : y' ∈ M.commutant) (hy'_sa : IsSelfAdjoint y')
    (hf11 : f11 ∈ M) (hf12 : f12 ∈ M) (hf11_nn : 0 ≤ f11)
    {v_m v_p : K} {lam : ℝ} (hlam : 0 < lam)
    (hf1 : f11 Ω + f12 v_p = Ω) (hf2 : f11 v_m = f12 Ω)
    (hid2 : ∀ b ∈ M, lam * ⟪v_m, (star b) Ω⟫_ℂ + lam⁻¹ * ⟪b Ω, v_p⟫_ℂ = ⟪b Ω, y' Ω⟫_ℂ)
    {δ ε : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) (hεc : ε < 4 / (4 + ‖y'‖ ^ 2))
    (hS : MeasurableSet ({z : spectrum ℂ f11 | δ ≤ z.val.re ∧ z.val.re ≤ ε})) :
    f11.spectralPVM.proj {z : spectrum ℂ f11 | δ ≤ z.val.re ∧ z.val.re ≤ ε} hS = 0 := by
  let S : Set (spectrum ℂ f11) := {z | δ ≤ z.val.re ∧ z.val.re ≤ ε}
  let e : K →L[ℂ] K := f11.spectralPVM.proj S hS
  have he_eq : e = f11.borelCalculus (BoundedBorelFunction.indicator S hS 1) :=
    (f11.borelCalculus_indicator hS).symm
  have he_mem : e ∈ M := by rw [he_eq]; exact borelCalculus_mem_vonNeumann hf11 _
  have hg_meas : Measurable (fun z : spectrum ℂ f11 ↦ if z ∈ S then (z.val)⁻¹ else (0 : ℂ)) :=
    Measurable.ite hS (measurable_inv.comp continuous_subtypeVal.measurable) measurable_const
  let g_sym : BoundedBorelFunction (spectrum ℂ f11) :=
    BoundedBorelFunction.ofFunction (fun z ↦ if z ∈ S then (z.val)⁻¹ else 0) hg_meas
      ⟨δ⁻¹, inv_nonneg.mpr hδ.le, fun z ↦ by
        split_ifs with hz
        · rw [norm_inv]; exact inv_anti₀ hδ (hz.1.trans (Complex.re_le_norm z.val))
        · simp [inv_nonneg.mpr hδ.le]⟩
  let g : K →L[ℂ] K := f11.borelCalculus g_sym
  have hg_mem : g ∈ M := borelCalculus_mem_vonNeumann hf11 g_sym
  have hg_sa : IsSelfAdjoint g := by
    rw [IsSelfAdjoint, ← map_star]; congr 1; ext z
    simp only [BoundedBorelFunction.star_apply, g_sym, BoundedBorelFunction.ofFunction_apply]
    split_ifs with hz
    · have him := (nonneg_spectrum_complex_re_nonneg hf11_nn z.property).1
      rw [star_inv₀, RCLike.star_def, Complex.conj_eq_iff_im.mpr him]
    · simp
  have hgf11 : g * f11 = e := by
    calc g * f11
      _ = f11.borelCalculus g_sym * f11.borelCalculus f11.spectrumId :=
          congrArg (g * ·) f11.borelCalculus_spectrumId.symm
      _ = f11.borelCalculus (g_sym * f11.spectrumId) := (map_mul _ _ _).symm
      _ = f11.borelCalculus (BoundedBorelFunction.indicator S hS 1) := by
          congr 1; ext z
          simp only [mul_apply, g_sym, ContinuousLinearMap.spectrumId_apply,
            BoundedBorelFunction.indicator_apply]
          by_cases hz : z ∈ S
          · have hne : z.val ≠ 0 := fun h0 ↦ by
              have := hz.1; rw [h0, Complex.zero_re] at this; linarith
            simp [hz, inv_mul_cancel₀ hne]
          · simp [hz]
      _ = e := he_eq.symm
  have he_sa : IsSelfAdjoint e := by
    rw [IsSelfAdjoint, he_eq, ← map_star]
    congr 1; ext z; by_cases hz : z ∈ S <;> simp [hz]
  have he_idem : e * e = e := by
    rw [he_eq, ← map_mul]; congr 1; ext z; by_cases hz : z ∈ S <;> simp [hz]
  let x₀ : K →L[ℂ] K := star f12 * g
  have hx₀_mem : x₀ ∈ M := M.mul_mem (M.star_mem' hf12) hg_mem
  have hx₀_star : star x₀ = g * f12 := by rw [star_mul, star_star, hg_sa.star_eq]
  have hx₀_star_Ω : (star x₀) Ω = e v_m := by
    rw [hx₀_star]; change g (f12 Ω) = e v_m; rw [← hf2]; exact congr($hgf11 v_m)
  have h1 : ⟪v_m, (star x₀) Ω⟫_ℂ = ((‖e v_m‖ ^ 2 : ℝ) : ℂ) := by
    rw [hx₀_star_Ω]
    calc ⟪v_m, e v_m⟫_ℂ = ⟪v_m, (e * e) v_m⟫_ℂ := by rw [he_idem]
      _ = ⟪e v_m, e v_m⟫_ℂ := (he_sa.isSymmetric _ _).symm
      _ = ((‖e v_m‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K]; simp [sq]
  have h2 : ⟪x₀ Ω, v_p⟫_ℂ = ⟪Ω, (g * (1 - f11)) Ω⟫_ℂ := by
    calc ⟪x₀ Ω, v_p⟫_ℂ
      _ = ⟪(star f12) (g Ω), v_p⟫_ℂ := rfl
      _ = ⟪g Ω, f12 v_p⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      _ = ⟪g Ω, (1 - f11) Ω⟫_ℂ := by rw [sub_apply, one_apply_eq_self, eq_sub_of_add_eq' hf1]
      _ = ⟪Ω, (g * (1 - f11)) Ω⟫_ℂ := hg_sa.isSymmetric _ _
  have h3 : ⟪x₀ Ω, y' Ω⟫_ℂ = ⟪y' (e Ω), e v_m⟫_ℂ := by
    have hcomm_ey : e * y' = y' * e := M.mem_commutant_iff.mp hy' e he_mem
    have hcomm_x : star x₀ * y' = y' * star x₀ :=
      M.mem_commutant_iff.mp hy' (star x₀) (M.star_mem' hx₀_mem)
    calc ⟪x₀ Ω, y' Ω⟫_ℂ
      _ = ⟪Ω, (star x₀) (y' Ω)⟫_ℂ := by
          rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
      _ = ⟪Ω, y' ((star x₀) Ω)⟫_ℂ := congrArg (fun w ↦ ⟪Ω, w⟫_ℂ) (congr($hcomm_x Ω))
      _ = ⟪y' Ω, e v_m⟫_ℂ := by rw [hx₀_star_Ω]; exact (hy'_sa.isSymmetric _ _).symm
      _ = ⟪y' Ω, (e * e) v_m⟫_ℂ := by rw [he_idem]
      _ = ⟪e (y' Ω), e v_m⟫_ℂ := (he_sa.isSymmetric _ _).symm
      _ = ⟪y' (e Ω), e v_m⟫_ℂ := congrArg (fun w ↦ ⟪w, e v_m⟫_ℂ) (congr($hcomm_ey Ω))
  have hmain := hid2 x₀ hx₀_mem
  rw [h1, h2, h3] at hmain
  have hre_main : lam * ‖e v_m‖ ^ 2 + lam⁻¹ * (⟪Ω, (g * (1 - f11)) Ω⟫_ℂ).re =
      (⟪y' (e Ω), e v_m⟫_ℂ).re := by
    have hr := congrArg Complex.re hmain
    simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero] at hr
    exact hr
  have hcs : (⟪y' (e Ω), e v_m⟫_ℂ).re ≤ ‖y'‖ * ‖e Ω‖ * ‖e v_m‖ := by
    calc (⟪y' (e Ω), e v_m⟫_ℂ).re
      _ ≤ ‖⟪y' (e Ω), e v_m⟫_ℂ‖ := Complex.re_le_norm _
      _ ≤ ‖y' (e Ω)‖ * ‖e v_m‖ := norm_inner_le_norm _ _
      _ ≤ ‖y'‖ * ‖e Ω‖ * ‖e v_m‖ := mul_le_mul_of_nonneg_right (y'.le_opNorm _) (norm_nonneg _)
  have hamgm : ‖y'‖ * ‖e Ω‖ * ‖e v_m‖ ≤
      lam * ‖e v_m‖ ^ 2 + (4 * lam)⁻¹ * (‖y'‖ * ‖e Ω‖) ^ 2 := by
    have hsq : 0 ≤ (Real.sqrt lam * ‖e v_m‖ - (2 * Real.sqrt lam)⁻¹ * (‖y'‖ * ‖e Ω‖)) ^ 2 :=
      sq_nonneg _
    have hs : Real.sqrt lam ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
    have h1' : (Real.sqrt lam) ^ 2 = lam := Real.sq_sqrt hlam.le
    have hsq' : (Real.sqrt lam * ‖e v_m‖ - (2 * Real.sqrt lam)⁻¹ * (‖y'‖ * ‖e Ω‖)) ^ 2 =
        lam * ‖e v_m‖ ^ 2 - ‖y'‖ * ‖e Ω‖ * ‖e v_m‖ + (4 * lam)⁻¹ * (‖y'‖ * ‖e Ω‖) ^ 2 := by
      have h2' : ((2 * Real.sqrt lam)⁻¹) ^ 2 = (4 * lam)⁻¹ := by
        rw [inv_pow, mul_pow, h1']; norm_num
      have h3' : 2 * (Real.sqrt lam * ‖e v_m‖) * ((2 * Real.sqrt lam)⁻¹ * (‖y'‖ * ‖e Ω‖)) =
          ‖y'‖ * ‖e Ω‖ * ‖e v_m‖ := by field_simp
      calc (Real.sqrt lam * ‖e v_m‖ - (2 * Real.sqrt lam)⁻¹ * (‖y'‖ * ‖e Ω‖)) ^ 2
        _ = (Real.sqrt lam) ^ 2 * ‖e v_m‖ ^ 2 -
            2 * (Real.sqrt lam * ‖e v_m‖) * ((2 * Real.sqrt lam)⁻¹ * (‖y'‖ * ‖e Ω‖)) +
            ((2 * Real.sqrt lam)⁻¹) ^ 2 * (‖y'‖ * ‖e Ω‖) ^ 2 := by ring
        _ = lam * ‖e v_m‖ ^ 2 - ‖y'‖ * ‖e Ω‖ * ‖e v_m‖ + (4 * lam)⁻¹ * (‖y'‖ * ‖e Ω‖) ^ 2 := by
            rw [h1', h2', h3']
    linarith
  have hlow : ((1 - ε) / ε) * ‖e Ω‖ ^ 2 ≤ (⟪Ω, (g * (1 - f11)) Ω⟫_ℂ).re :=
    tomita_resolvent_lower_bound Ω hf11_nn hδ hδε hS g_sym fun z ↦
      BoundedBorelFunction.ofFunction_apply _ _ _ z
  have hbound : ((1 - ε) / ε) * ‖e Ω‖ ^ 2 ≤ (1 / 4 : ℝ) * ‖y'‖ ^ 2 * ‖e Ω‖ ^ 2 := by
    have hstep : lam⁻¹ * (⟪Ω, (g * (1 - f11)) Ω⟫_ℂ).re ≤
        (4 * lam)⁻¹ * (‖y'‖ * ‖e Ω‖) ^ 2 := by linarith
    have hmul_lam := mul_le_mul_of_nonneg_left hstep hlam.le
    have hL : lam * (lam⁻¹ * (⟪Ω, (g * (1 - f11)) Ω⟫_ℂ).re) =
        (⟪Ω, (g * (1 - f11)) Ω⟫_ℂ).re := by field_simp
    have hR : lam * ((4 * lam)⁻¹ * (‖y'‖ * ‖e Ω‖) ^ 2) =
        (1 / 4 : ℝ) * ‖y'‖ ^ 2 * ‖e Ω‖ ^ 2 := by field_simp
    linarith
  have hstrict : (1 / 4 : ℝ) * ‖y'‖ ^ 2 < (1 - ε) / ε := by
    have hε_pos : 0 < ε := lt_of_lt_of_le hδ hδε
    have hden_pos : 0 < 4 + ‖y'‖ ^ 2 := by positivity
    rw [lt_div_iff₀ hε_pos]
    have h1' : ε * (4 + ‖y'‖ ^ 2) < 4 := (lt_div_iff₀ hden_pos).mp hεc
    linarith
  have heΩ0 : e Ω = 0 := by
    have hsq0 : ‖e Ω‖ ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < ‖e Ω‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hne)
      exact not_lt.mpr hbound (mul_lt_mul_of_pos_right hstrict hpos)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have he0 : e = 0 := (M.isSeparatingVector_iff_isCyclicVector_commutant.mpr hΩ_sep) he_mem heΩ0
  exact he0

/-- **Key Bounded Resolvent Lemma**: for `y' ∈ M'_sa` and `λ > 0`, there exists `x ∈ M` with
`‖x‖ ≤ (1/2) ‖y'‖` satisfying the bounded resolvent identities for `y' Ω`. -/
theorem exists_tomita_resolvent_element (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)
    {y' : K →L[ℂ] K} (hy' : y' ∈ M.commutant) (hy'_sa : IsSelfAdjoint y')
    {lam : ℝ} (hlam : 0 < lam) :
    ∃ (x : K →L[ℂ] K),
      x ∈ M ∧ ‖x‖ ≤ (1 / 2 : ℝ) * ‖y'‖ ∧
      x Ω = tomitaH M Ω hΩ_cyc hΩ_sep
        (cfc (fun t : ℝ ↦ (lam * t + lam⁻¹ * (2 - t))⁻¹) (tomitaH M Ω hΩ_cyc hΩ_sep) (y' Ω)) ∧
      (star x) Ω = tomitaH M Ω hΩ_cyc hΩ_sep
        (cfc (fun t : ℝ ↦ (lam * (2 - t) + lam⁻¹ * t)⁻¹) (tomitaH M Ω hΩ_cyc hΩ_sep) (y' Ω)) ∧
      (∀ b ∈ M,
        lam * ⟪x Ω, (star b) Ω⟫_ℂ + lam⁻¹ * ⟪b Ω, (star x) Ω⟫_ℂ = ⟪b Ω, y' Ω⟫_ℂ) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let v_m : K := H (cfc (fun t : ℝ ↦ (lam * t + lam⁻¹ * (2 - t))⁻¹) H (y' Ω))
  let v_p : K := H (cfc (fun t : ℝ ↦ (lam * (2 - t) + lam⁻¹ * t)⁻¹) H (y' Ω))
  obtain ⟨hid1, hid2⟩ := tomita_resolvent_vectors M Ω hΩ_cyc hΩ_sep hy' hy'_sa hlam
  obtain ⟨f11, f12, hf11, hf12, hf11_sa, hf11_nn, hf11_le, hfmul, hf1, hf2, hf11_ker_bot⟩ :=
    tomita_resolvent_block M Ω hΩ_sep v_m v_p hid1
  have _ : IsStarNormal f11 := hf11_sa.isStarNormal
  let c₀ : ℝ := 4 / (4 + ‖y'‖ ^ 2)
  have hc₀_pos : 0 < c₀ := by positivity
  have hno_open (w : spectrum ℂ f11) (hwpos : 0 < w.val.re) (hwlt : w.val.re < c₀) : False := by
    let δ := w.val.re / 2
    let ε := (w.val.re + c₀) / 2
    let V : Set (spectrum ℂ f11) := {u | δ < u.val.re ∧ u.val.re < ε}
    have hV_open : IsOpen V :=
      (isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtypeVal)).inter
        (isOpen_lt (Complex.continuous_re.comp continuous_subtypeVal) continuous_const)
    let S : Set (spectrum ℂ f11) := {u | δ ≤ u.val.re ∧ u.val.re ≤ ε}
    have hS_meas : MeasurableSet S :=
      (measurableSet_le measurable_const
        (Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable)).inter
      (measurableSet_le
        (Complex.continuous_re.measurable.comp continuous_subtypeVal.measurable) measurable_const)
    have hS0 : f11.spectralPVM.proj S hS_meas = 0 :=
      tomita_resolvent_no_mid M Ω hΩ_sep hy' hy'_sa hf11 hf12 hf11_nn hlam hf1 hf2 hid2
        (by dsimp only [δ]; linarith) (by dsimp only [δ, ε]; linarith) (by dsimp only [ε]; linarith)
        hS_meas
    have hV0 : f11.spectralPVM.proj V hV_open.measurableSet = 0 := by
      have hmul : f11.spectralPVM.proj V hV_open.measurableSet * f11.spectralPVM.proj S hS_meas =
          f11.spectralPVM.proj V hV_open.measurableSet := by
        rw [← f11.borelCalculus_indicator hV_open.measurableSet,
          ← f11.borelCalculus_indicator hS_meas, ← map_mul]
        congr 1; ext u; by_cases hu : u ∈ V
        · have huS : u ∈ S := ⟨hu.1.le, hu.2.le⟩; simp [hu, huS]
        · simp [hu]
      rw [← hmul, hS0, mul_zero]
    exact f11.spectralPVM_proj_ne_zero hV_open
      ⟨w, by dsimp only [V, δ]; linarith, by dsimp only [V, ε]; linarith⟩ hV0
  have hspec_ge : ∀ z : spectrum ℂ f11, c₀ ≤ z.val.re := by
    intro z; by_contra hlt; push Not at hlt
    have ⟨_, hre_nn⟩ := nonneg_spectrum_complex_re_nonneg hf11_nn z.property
    by_cases hz0 : z.val.re = 0
    · let U : Set (spectrum ℂ f11) := {w | w.val.re < c₀}
      have hU_open : IsOpen U :=
        isOpen_lt (Complex.continuous_re.comp continuous_subtypeVal) continuous_const
      have hU_sub : ∀ w ∈ U, w.val = 0 := fun w hw ↦ by
        have ⟨hwim, hwnn⟩ := nonneg_spectrum_complex_re_nonneg hf11_nn w.property
        have hwre0 : w.val.re = 0 := by
          by_contra hne
          exact hno_open w (lt_of_le_of_ne hwnn (Ne.symm hne)) hw
        exact Complex.ext hwre0 hwim
      have hPU_ne : f11.spectralPVM.proj U hU_open.measurableSet ≠ 0 :=
        f11.spectralPVM_proj_ne_zero hU_open ⟨z, hlt⟩
      have hfPU : f11 * f11.spectralPVM.proj U hU_open.measurableSet = 0 := by
        calc f11 * f11.spectralPVM.proj U hU_open.measurableSet
          _ = f11.borelCalculus f11.spectrumId *
              f11.borelCalculus (BoundedBorelFunction.indicator U hU_open.measurableSet 1) := by
              rw [f11.borelCalculus_spectrumId, f11.borelCalculus_indicator hU_open.measurableSet]
          _ = f11.borelCalculus (f11.spectrumId *
                BoundedBorelFunction.indicator U hU_open.measurableSet 1) := (map_mul _ _ _).symm
          _ = f11.borelCalculus 0 := by
              congr 1; ext w; by_cases hw : w ∈ U
              · simp [hw, hU_sub w hw]
              · simp [hw]
          _ = 0 := map_zero _
      apply hPU_ne; ext1 v
      have hv_ker :
          f11.spectralPVM.proj U hU_open.measurableSet v ∈ LinearMap.ker f11.toLinearMap :=
        congr($hfPU v)
      rw [hf11_ker_bot, Submodule.mem_bot] at hv_ker; exact hv_ker
    · exact hno_open z (lt_of_le_of_ne hre_nn (Ne.symm hz0)) hlt
  let f11_inv_sym : BoundedBorelFunction (spectrum ℂ f11) :=
    BoundedBorelFunction.ofFunction (fun z ↦ (z.val)⁻¹)
      (measurable_inv.comp continuous_subtypeVal.measurable)
      ⟨c₀⁻¹, inv_nonneg.mpr hc₀_pos.le, fun z ↦ by
        rw [norm_inv]; exact inv_anti₀ hc₀_pos ((hspec_ge z).trans (Complex.re_le_norm z.val))⟩
  let f11_inv : K →L[ℂ] K := f11.borelCalculus f11_inv_sym
  have hf11_inv_mem : f11_inv ∈ M := borelCalculus_mem_vonNeumann hf11 f11_inv_sym
  have hf11_inv_sa : IsSelfAdjoint f11_inv := by
    rw [IsSelfAdjoint, ← map_star]; congr 1; ext z
    have him := (nonneg_spectrum_complex_re_nonneg hf11_nn z.property).1
    simp [f11_inv_sym, star_inv₀, RCLike.star_def, Complex.conj_eq_iff_im.mpr him]
  have hf11_inv_mul : f11_inv * f11 = 1 := by
    calc f11_inv * f11
      _ = f11.borelCalculus f11_inv_sym * f11.borelCalculus f11.spectrumId :=
          congrArg (f11_inv * ·) f11.borelCalculus_spectrumId.symm
      _ = f11.borelCalculus (f11_inv_sym * f11.spectrumId) := (map_mul _ _ _).symm
      _ = f11.borelCalculus 1 := by
          congr 1; ext z
          have hne : z.val ≠ 0 := fun h0 ↦ by
            have := hspec_ge z; rw [h0, Complex.zero_re] at this; linarith
          simp [f11_inv_sym, inv_mul_cancel₀ hne]
      _ = 1 := map_one _
  have hf11_mul_inv : f11 * f11_inv = 1 := by
    calc f11 * f11_inv
      _ = f11.borelCalculus f11.spectrumId * f11.borelCalculus f11_inv_sym :=
          congrArg (· * f11_inv) f11.borelCalculus_spectrumId.symm
      _ = f11.borelCalculus (f11.spectrumId * f11_inv_sym) := (map_mul _ _ _).symm
      _ = f11.borelCalculus 1 := by
          congr 1; ext z
          have hne : z.val ≠ 0 := fun h0 ↦ by
            have := hspec_ge z; rw [h0, Complex.zero_re] at this; linarith
          simp [f11_inv_sym, mul_inv_cancel₀ hne]
      _ = 1 := map_one _
  let x : K →L[ℂ] K := f11_inv * f12
  have hx_mem : x ∈ M := M.mul_mem hf11_inv_mem hf12
  have hx_mul_star : x * star x = f11_inv - 1 := by
    calc x * star x
      _ = f11_inv * (f12 * star f12) * f11_inv := by
          simp only [x, star_mul, hf11_inv_sa.star_eq]; noncomm_ring
      _ = f11_inv * (f11 * (1 - f11)) * f11_inv := by rw [hfmul]
      _ = (f11_inv * f11) * (1 - f11) * f11_inv := by noncomm_ring
      _ = (1 - f11) * f11_inv := by rw [hf11_inv_mul, one_mul]
      _ = f11_inv - 1 := by rw [sub_mul, one_mul, hf11_mul_inv]
  have hx_norm : ‖x‖ ≤ (1 / 2 : ℝ) * ‖y'‖ := by
    have hnorm_diff : ‖f11_inv - 1‖ ≤ (1 / 4 : ℝ) * ‖y'‖ ^ 2 := by
      rw [← map_one f11.borelCalculus, ← map_sub]
      refine f11.norm_borelCalculus_le (by positivity) fun z ↦ ?_
      have ⟨him, _⟩ := nonneg_spectrum_complex_re_nonneg hf11_nn z.property
      have hge := hspec_ge z
      have hle1 := le_one_spectrum_complex_re_le hf11_nn hf11_le z.property
      have hz_eq : (z.val.re : ℂ) = z.val := Complex.ext rfl (by simp [him])
      have hval : (f11_inv_sym - 1) z = (((z.val.re)⁻¹ - 1 : ℝ) : ℂ) := by
        simp only [sub_apply, one_apply, f11_inv_sym, BoundedBorelFunction.ofFunction_apply,
          Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_one, hz_eq]
      rw [hval, Complex.norm_real, Real.norm_of_nonneg (by
        have hpos : 0 < z.val.re := lt_of_lt_of_le hc₀_pos hge
        rw [sub_nonneg]; exact one_le_inv₀ hpos |>.mpr hle1)]
      have hinv_le : (z.val.re)⁻¹ ≤ c₀⁻¹ := inv_anti₀ hc₀_pos hge
      have hc0_inv : c₀⁻¹ = 1 + (1 / 4 : ℝ) * ‖y'‖ ^ 2 := by dsimp only [c₀]; field_simp
      linarith
    have hsq : ‖x‖ ^ 2 ≤ ((1 / 2 : ℝ) * ‖y'‖) ^ 2 := by
      have hcstar : ‖x * star x‖ = ‖x‖ ^ 2 := by
        have h := CStarRing.norm_star_mul_self (x := star x)
        rw [star_star, norm_star, ← sq] at h; exact h
      rw [← hcstar, hx_mul_star]
      calc ‖f11_inv - 1‖ ≤ (1 / 4 : ℝ) * ‖y'‖ ^ 2 := hnorm_diff
        _ = ((1 / 2 : ℝ) * ‖y'‖) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hx_Ω : x Ω = v_m := by
    calc x Ω = f11_inv (f12 Ω) := rfl
      _ = f11_inv (f11 v_m) := by rw [← hf2]
      _ = (f11_inv * f11) v_m := rfl
      _ = v_m := by rw [hf11_inv_mul, one_apply_eq_self]
  have hx_star_Ω : (star x) Ω = v_p := by
    have hperp : (star x) Ω - v_p ∈ (M.commutant.cyclicSubspace Ω)ᗮ := by
      rw [Submodule.mem_orthogonal]; intro v hv
      have hcl : IsClosed {w : K | ⟪w, (star x) Ω - v_p⟫_ℂ = 0} :=
        isClosed_eq (continuous_id.inner continuous_const) continuous_const
      have hv' : v ∈ (M.commutant.cyclicSubspace Ω : Set K) := hv
      rw [M.commutant.coe_cyclicSubspace] at hv'
      refine (closure_minimal ?_ hcl) hv'
      rintro _ ⟨a', ha', rfl⟩
      change ⟪a' Ω, (star x) Ω - v_p⟫_ℂ = 0
      rw [inner_sub_right, sub_eq_zero]
      have h1 : ⟪a' Ω, (star x) Ω⟫_ℂ = (starRingEnd ℂ) ⟪(star a') Ω, x Ω⟫_ℂ := by
        rw [← inner_conj_symm]
        congr 1
        have hc := M.mem_commutant_iff.mp ha' x hx_mem
        calc ⟪(star x) Ω, a' Ω⟫_ℂ
          _ = ⟪Ω, x (a' Ω)⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
          _ = ⟪Ω, a' (x Ω)⟫_ℂ := congrArg (fun w ↦ ⟪Ω, w⟫_ℂ) (congr($hc Ω))
          _ = ⟪(star a') Ω, x Ω⟫_ℂ := by
              rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      have h2 : ⟪a' Ω, v_p⟫_ℂ = (starRingEnd ℂ) ⟪(star a') Ω, v_m⟫_ℂ := by
        rw [← inner_conj_symm, hid1 (star a') (M.commutant.star_mem' ha'),
          ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
      rw [h1, h2, hx_Ω]
    rw [hΩ_sep, Submodule.top_orthogonal_eq_bot, Submodule.mem_bot] at hperp
    exact sub_eq_zero.mp hperp
  refine ⟨x, hx_mem, hx_norm, hx_Ω, hx_star_Ω, fun b hb ↦ ?_⟩
  rw [hx_Ω, hx_star_Ω]; exact hid2 b hb

/-- **Exact Bounded Operator Equation**: for `a' ∈ M'_sa`, `λ : ℝ`, and any `x ∈ M` satisfying the
bounded resolvent identity `∀ b ∈ M, λ ⟪x Ω, b* Ω⟫ + λ⁻¹ ⟪b Ω, x* Ω⟫ = ⟪b Ω, a' Ω⟫`,
`R (J a' J) R = λ H x (2 - H) + λ⁻¹ (2 - H) x H`. -/
theorem tomita_bounded_operator_eq (M : VonNeumannAlgebra K) (Ω : K)
    (hΩ_cyc : M.IsCyclicVector Ω) (hΩ_sep : M.commutant.IsCyclicVector Ω)
    {a' : K →L[ℂ] K} (ha' : a' ∈ M.commutant) (ha'_sa : IsSelfAdjoint a')
    {lam : ℝ} {x : K →L[ℂ] K} (hx : x ∈ M)
    (hid : ∀ b ∈ M, lam * ⟪x Ω, (star b) Ω⟫_ℂ + lam⁻¹ * ⟪b Ω, (star x) Ω⟫_ℂ = ⟪b Ω, a' Ω⟫_ℂ) :
    tomitaR M Ω hΩ_cyc hΩ_sep * tomitaConjByJ M Ω hΩ_cyc hΩ_sep a' * tomitaR M Ω hΩ_cyc hΩ_sep =
      lam • (tomitaH M Ω hΩ_cyc hΩ_sep * x *
          ((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep)) +
        lam⁻¹ • (((2 : ℝ) • (1 : K →L[ℂ] K) - tomitaH M Ω hΩ_cyc hΩ_sep) * x *
          tomitaH M Ω hΩ_cyc hΩ_sep) := by
  let H := tomitaH M Ω hΩ_cyc hΩ_sep
  let R := tomitaR M Ω hΩ_cyc hΩ_sep
  let J := tomitaJ M Ω hΩ_cyc hΩ_sep
  let A_op := tomitaConjByJ M Ω hΩ_cyc hΩ_sep a'
  have _ : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  have hH_sa : IsSelfAdjoint H := tomitaH_isSelfAdjoint M Ω hΩ_cyc hΩ_sep
  have h2H_sa : IsSelfAdjoint ((2 : ℝ) • (1 : K →L[ℂ] K) - H) := by
    have hsa2 : IsSelfAdjoint ((2 : ℝ) • (1 : K →L[ℂ] K)) := by
      rw [IsSelfAdjoint, star_smul, star_trivial, star_one]
    exact IsSelfAdjoint.sub hsa2 hH_sa
  have hR_sa : IsSelfAdjoint R := (tomitaR_nonneg M Ω hΩ_cyc hΩ_sep).isSelfAdjoint
  have hA_sa : IsSelfAdjoint A_op := by
    rw [IsSelfAdjoint, ← map_star, ha'_sa.star_eq]
  have hlam1 (y' : K →L[ℂ] K) (hy' : y' ∈ M.commutant) (hy'_sa : IsSelfAdjoint y') :
      ∃ b : K →L[ℂ] K, b ∈ M ∧ IsSelfAdjoint b ∧
        (2 : ℝ) • b Ω = H (y' Ω) ∧
        (2 : ℝ) • (y' Ω - b Ω) = ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (y' Ω) ∧
        (2 : ℝ) • J (b Ω) = R (y' Ω) ∧
        (∀ u ∈ M, ⟪u Ω, y' Ω⟫_ℂ = ⟪b Ω, (star u) Ω⟫_ℂ + ⟪u Ω, b Ω⟫_ℂ) := by
    obtain ⟨b, hb, -, hb_Ω, hb_star_Ω, hbid⟩ :=
      exists_tomita_resolvent_element M Ω hΩ_cyc hΩ_sep hy' hy'_sa zero_lt_one
    have hcfc_half : cfc (fun t : ℝ ↦ ((1 : ℝ) * t + (1 : ℝ)⁻¹ * (2 - t))⁻¹) H =
        ((2 : ℝ)⁻¹) • (1 : K →L[ℂ] K) := by
      have h1 : cfc (fun t : ℝ ↦ ((1 : ℝ) * t + (1 : ℝ)⁻¹ * (2 - t))⁻¹) H =
          cfc (fun _ : ℝ ↦ (2 : ℝ)⁻¹) H := cfc_congr fun t _ ↦ by norm_num
      rw [h1, cfc_const (2 : ℝ)⁻¹ H, Algebra.algebraMap_eq_smul_one]
    have hcfc_half2 : cfc (fun t : ℝ ↦ ((1 : ℝ) * (2 - t) + (1 : ℝ)⁻¹ * t)⁻¹) H =
        ((2 : ℝ)⁻¹) • (1 : K →L[ℂ] K) := by
      have h1 : cfc (fun t : ℝ ↦ ((1 : ℝ) * (2 - t) + (1 : ℝ)⁻¹ * t)⁻¹) H =
          cfc (fun _ : ℝ ↦ (2 : ℝ)⁻¹) H := cfc_congr fun t _ ↦ by norm_num
      rw [h1, cfc_const (2 : ℝ)⁻¹ H, Algebra.algebraMap_eq_smul_one]
    rw [hcfc_half, smul_apply, one_apply_eq_self,
      show (2 : ℝ)⁻¹ • y' Ω = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • y' Ω from rfl, map_smul] at hb_Ω
    rw [hcfc_half2, smul_apply, one_apply_eq_self,
      show (2 : ℝ)⁻¹ • y' Ω = (((2 : ℝ)⁻¹ : ℝ) : ℂ) • y' Ω from rfl, map_smul] at hb_star_Ω
    have hb_sa : IsSelfAdjoint b := by
      rw [IsSelfAdjoint]
      have hdiff : (star b - b) Ω = 0 := by rw [sub_apply, hb_star_Ω, hb_Ω, sub_self]
      exact sub_eq_zero.mp ((M.isSeparatingVector_iff_isCyclicVector_commutant.mpr hΩ_sep)
        (M.sub_mem (M.star_mem' hb) hb) hdiff)
    have h2b : (2 : ℝ) • b Ω = H (y' Ω) := by
      rw [hb_Ω, ← Complex.coe_smul, smul_smul]; norm_num; rfl
    have h2sub : (2 : ℝ) • (y' Ω - b Ω) = ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (y' Ω) := by
      rw [smul_sub, h2b, sub_apply, smul_apply, one_apply_eq_self]
    have h2J : (2 : ℝ) • J (b Ω) = R (y' Ω) := by
      rw [← map_smul, h2b, tomitaJ_H]
      have h := tomita_sqrt_mem_commutant M Ω hΩ_cyc hΩ_sep hy'
      rw [hy'_sa.star_eq] at h
      have h2 := congrArg (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H) : K →L[ℂ] K) h
      have hL : cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (cfc Real.sqrt H (y' Ω)) =
          R (y' Ω) := by
        have hBA : (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H) : K →L[ℂ] K) *
            cfc Real.sqrt H = R := by
          dsimp only [R]
          rw [tomitaR_eq_sqrt_mul, two_sub_tomitaH_eq_cfc,
            ← cfc_comp (g := Real.sqrt) (f := fun t : ℝ ↦ 2 - t) H]
          change cfc (Real.sqrt ∘ fun t : ℝ ↦ 2 - t) H * cfc Real.sqrt H =
            cfc Real.sqrt H * cfc (Real.sqrt ∘ fun t : ℝ ↦ 2 - t) H
          rw [← cfc_mul (f := Real.sqrt ∘ fun t : ℝ ↦ 2 - t) (g := Real.sqrt) H,
            ← cfc_mul (f := Real.sqrt) (g := Real.sqrt ∘ fun t : ℝ ↦ 2 - t) H]
          exact cfc_congr fun _ _ ↦ mul_comm _ _
        exact congr($hBA (y' Ω))
      have hR' : cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H)
          (cfc Real.sqrt ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (J (y' Ω))) =
          ((2 : ℝ) • (1 : K →L[ℂ] K) - H) (J (y' Ω)) :=
        congr($(cfc_sqrt_two_sub_tomitaH_sq M Ω hΩ_cyc hΩ_sep) (J (y' Ω)))
      rw [← hL, ← hR']; exact h2.symm
    refine ⟨b, hb, hb_sa, h2b, h2sub, h2J, fun u hu ↦ ?_⟩
    have h := hbid u hu
    rw [hb_sa.star_eq] at h
    simpa using h.symm
  let RHS_adj : K →L[ℂ] K :=
    lam • (((2 : ℝ) • (1 : K →L[ℂ] K) - H) * star x * H) +
      lam⁻¹ • (H * star x * ((2 : ℝ) • (1 : K →L[ℂ] K) - H))
  have hinner_sa (b' c' : K →L[ℂ] K) (hb' : b' ∈ M.commutant) (hb'_sa : IsSelfAdjoint b')
      (hc' : c' ∈ M.commutant) (hc'_sa : IsSelfAdjoint c') :
      ⟪b' Ω, (R * A_op * R) (c' Ω)⟫_ℂ = ⟪b' Ω, RHS_adj (c' Ω)⟫_ℂ := by
    obtain ⟨b, hb, hb_sa, h2b, h2b_sub, h2bJ, hbid⟩ := hlam1 b' hb' hb'_sa
    obtain ⟨c, hc, hc_sa, h2c, h2c_sub, h2cJ, hcid⟩ := hlam1 c' hc' hc'_sa
    have hLHS : ⟪b' Ω, (R * A_op * R) (c' Ω)⟫_ℂ = (4 : ℂ) * ⟪(b * c) Ω, a' Ω⟫_ℂ := by
      have h1 : ⟪b' Ω, (R * A_op * R) (c' Ω)⟫_ℂ = ⟪R (b' Ω), A_op (R (c' Ω))⟫_ℂ := by
        change ⟪b' Ω, R (A_op (R (c' Ω)))⟫_ℂ = _; exact (hR_sa.isSymmetric _ _).symm
      rw [h1, ← h2bJ, ← h2cJ,
        show (2 : ℝ) • J (b Ω) = ((2 : ℝ) : ℂ) • J (b Ω) from rfl,
        show (2 : ℝ) • J (c Ω) = ((2 : ℝ) : ℂ) • J (c Ω) from rfl,
        map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have h2 : ⟪J (b Ω), A_op (J (c Ω))⟫_ℂ = ⟪(b * c) Ω, a' Ω⟫_ℂ := by
        rw [tomitaConjByJ_apply, tomitaJ_involutive, tomitaJ_inner]
        have ha_symm : ⟪a' (c Ω), b Ω⟫_ℂ = ⟪c Ω, a' (b Ω)⟫_ℂ := ha'_sa.isSymmetric (c Ω) (b Ω)
        rw [ha_symm]
        have hcomm_ab : a' * b = b * a' := (M.mem_commutant_iff.mp ha' b hb).symm
        change ⟪c Ω, (a' * b) Ω⟫_ℂ = ⟪b (c Ω), a' Ω⟫_ℂ
        rw [hcomm_ab]; change ⟪c Ω, b (a' Ω)⟫_ℂ = ⟪b (c Ω), a' Ω⟫_ℂ
        exact (hb_sa.isSymmetric (c Ω) (a' Ω)).symm
      rw [h2]; push_cast; ring
    have hbc_id : ⟪(b * c) Ω, a' Ω⟫_ℂ =
        (lam : ℂ) * ⟪c (x Ω), b Ω⟫_ℂ + ((lam⁻¹ : ℝ) : ℂ) * ⟪c Ω, b ((star x) Ω)⟫_ℂ := by
      have h := hid (b * c) (M.mul_mem hb hc)
      rw [star_mul, hb_sa.star_eq, hc_sa.star_eq] at h
      have h_a : ⟪x Ω, (c * b) Ω⟫_ℂ = ⟪c (x Ω), b Ω⟫_ℂ := (hc_sa.isSymmetric _ _).symm
      have h_b : ⟪(b * c) Ω, (star x) Ω⟫_ℂ = ⟪c Ω, b ((star x) Ω)⟫_ℂ := hb_sa.isSymmetric _ _
      rw [← h, h_a, h_b]
    have hterm1 : ⟪c (x Ω), b Ω⟫_ℂ = ⟪b' Ω - b Ω, (star x) (c Ω)⟫_ℂ := by
      have h := hbid (star x * c) (M.mul_mem (M.star_mem' hx) hc)
      rw [star_mul, star_star, hc_sa.star_eq] at h
      have hdiff : ⟪b Ω, (c * x) Ω⟫_ℂ = ⟪(star x * c) Ω, b' Ω - b Ω⟫_ℂ := by
        rw [inner_sub_right]; exact eq_sub_of_add_eq h.symm
      calc ⟪c (x Ω), b Ω⟫_ℂ
        _ = (starRingEnd ℂ) ⟪b Ω, (c * x) Ω⟫_ℂ := (inner_conj_symm _ _).symm
        _ = (starRingEnd ℂ) ⟪(star x * c) Ω, b' Ω - b Ω⟫_ℂ := by rw [hdiff]
        _ = ⟪b' Ω - b Ω, (star x) (c Ω)⟫_ℂ := inner_conj_symm _ _
    have hterm2 : ⟪c Ω, b ((star x) Ω)⟫_ℂ = ⟪b Ω, (star x) (c' Ω - c Ω)⟫_ℂ := by
      have h := hcid (x * b) (M.mul_mem hx hb)
      rw [star_mul, hb_sa.star_eq] at h
      have hdiff : ⟪c Ω, (b * star x) Ω⟫_ℂ = ⟪(x * b) Ω, c' Ω - c Ω⟫_ℂ := by
        rw [inner_sub_right]; exact eq_sub_of_add_eq h.symm
      calc ⟪c Ω, b ((star x) Ω)⟫_ℂ
        _ = ⟪(x * b) Ω, c' Ω - c Ω⟫_ℂ := hdiff
        _ = ⟪b Ω, (star x) (c' Ω - c Ω)⟫_ℂ := by
            change ⟪x (b Ω), c' Ω - c Ω⟫_ℂ = _
            rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hRHS : ⟪b' Ω, RHS_adj (c' Ω)⟫_ℂ =
        (4 : ℂ) * ((lam : ℂ) * ⟪b' Ω - b Ω, (star x) (c Ω)⟫_ℂ +
          ((lam⁻¹ : ℝ) : ℂ) * ⟪b Ω, (star x) (c' Ω - c Ω)⟫_ℂ) := by
      have ht1 : ⟪b' Ω, (((2 : ℝ) • (1 : K →L[ℂ] K) - H) * star x * H) (c' Ω)⟫_ℂ =
          (4 : ℂ) * ⟪b' Ω - b Ω, (star x) (c Ω)⟫_ℂ := by
        have hsym : ⟪b' Ω, ((2 : ℝ) • (1 : K →L[ℂ] K) - H) ((star x) (H (c' Ω)))⟫_ℂ =
            ⟪((2 : ℝ) • (1 : K →L[ℂ] K) - H) (b' Ω), (star x) (H (c' Ω))⟫_ℂ :=
          (h2H_sa.isSymmetric _ _).symm
        change ⟪b' Ω, ((2 : ℝ) • (1 : K →L[ℂ] K) - H) ((star x) (H (c' Ω)))⟫_ℂ = _
        rw [hsym, ← h2b_sub, ← h2c,
          show (2 : ℝ) • (b' Ω - b Ω) = ((2 : ℝ) : ℂ) • (b' Ω - b Ω) from rfl,
          show (2 : ℝ) • c Ω = ((2 : ℝ) : ℂ) • c Ω from rfl,
          map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        push_cast; ring
      have ht2 : ⟪b' Ω, (H * star x * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)) (c' Ω)⟫_ℂ =
          (4 : ℂ) * ⟪b Ω, (star x) (c' Ω - c Ω)⟫_ℂ := by
        have hsym : ⟪b' Ω, H ((star x) (((2 : ℝ) • (1 : K →L[ℂ] K) - H) (c' Ω)))⟫_ℂ =
            ⟪H (b' Ω), (star x) (((2 : ℝ) • (1 : K →L[ℂ] K) - H) (c' Ω))⟫_ℂ :=
          (hH_sa.isSymmetric _ _).symm
        change ⟪b' Ω, H ((star x) (((2 : ℝ) • (1 : K →L[ℂ] K) - H) (c' Ω)))⟫_ℂ = _
        rw [hsym, ← h2b, ← h2c_sub,
          show (2 : ℝ) • b Ω = ((2 : ℝ) : ℂ) • b Ω from rfl,
          show (2 : ℝ) • (c' Ω - c Ω) = ((2 : ℝ) : ℂ) • (c' Ω - c Ω) from rfl,
          map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
        push_cast; ring
      dsimp only [RHS_adj]
      rw [add_apply, smul_apply, smul_apply,
        show lam • (((2 : ℝ) • (1 : K →L[ℂ] K) - H) * star x * H) (c' Ω) =
          (lam : ℂ) • (((2 : ℝ) • (1 : K →L[ℂ] K) - H) * star x * H) (c' Ω) from rfl,
        show lam⁻¹ • (H * star x * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)) (c' Ω) =
          ((lam⁻¹ : ℝ) : ℂ) • (H * star x * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)) (c' Ω) from rfl,
        inner_add_right, inner_smul_right, inner_smul_right, ht1, ht2]
      ring
    rw [hLHS, hbc_id, hterm1, hterm2, hRHS]
  have hinner_all (u v : K) : ⟪u, (R * A_op * R) v⟫_ℂ = ⟪u, RHS_adj v⟫_ℂ := by
    have hinner_M' (b' c' : K →L[ℂ] K) (hb' : b' ∈ M.commutant) (hc' : c' ∈ M.commutant) :
        ⟪b' Ω, (R * A_op * R) (c' Ω)⟫_ℂ = ⟪b' Ω, RHS_adj (c' Ω)⟫_ℂ := by
      obtain ⟨b₁, b₂, hb₁, hb₂, hsb₁, hsb₂, rfl, -⟩ := sa_decomp M.commutant hb'
      obtain ⟨c₁, c₂, hc₁, hc₂, hsc₁, hsc₂, rfl, -⟩ := sa_decomp M.commutant hc'
      simp only [add_apply, smul_apply, map_add, map_smul,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        hinner_sa b₁ c₁ hb₁ hsb₁ hc₁ hsc₁, hinner_sa b₁ c₂ hb₁ hsb₁ hc₂ hsc₂,
        hinner_sa b₂ c₁ hb₂ hsb₂ hc₁ hsc₁, hinner_sa b₂ c₂ hb₂ hsb₂ hc₂ hsc₂]
    have hfix_b (b' : K →L[ℂ] K) (hb' : b' ∈ M.commutant) :
        ⟪b' Ω, (R * A_op * R) v⟫_ℂ = ⟪b' Ω, RHS_adj v⟫_ℂ := by
      have hcl : IsClosed {w : K | ⟪b' Ω, (R * A_op * R) w⟫_ℂ = ⟪b' Ω, RHS_adj w⟫_ℂ} :=
        isClosed_eq (continuous_const.inner (R * A_op * R).continuous)
          (continuous_const.inner RHS_adj.continuous)
      have hv : v ∈ (M.commutant.cyclicSubspace Ω : Set K) := by rw [hΩ_sep]; trivial
      rw [M.commutant.coe_cyclicSubspace] at hv
      exact (closure_minimal (by rintro _ ⟨c', hc', rfl⟩; exact hinner_M' b' c' hb' hc') hcl) hv
    have hcl : IsClosed {w : K | ⟪w, (R * A_op * R) v⟫_ℂ = ⟪w, RHS_adj v⟫_ℂ} :=
      isClosed_eq (continuous_id.inner continuous_const) (continuous_id.inner continuous_const)
    have hu : u ∈ (M.commutant.cyclicSubspace Ω : Set K) := by rw [hΩ_sep]; trivial
    rw [M.commutant.coe_cyclicSubspace] at hu
    exact (closure_minimal (by rintro _ ⟨b', hb', rfl⟩; exact hfix_b b' hb') hcl) hu
  have heq_adj : R * A_op * R = RHS_adj := by
    ext1 v; apply ext_inner_left ℂ; intro u; exact hinner_all u v
  have hstar_eq := congrArg star heq_adj
  have hL_star : star (R * A_op * R) = R * A_op * R := by
    rw [star_mul, star_mul, hR_sa.star_eq, hA_sa.star_eq, mul_assoc]
  have hR_star : star RHS_adj =
      lam • (H * x * ((2 : ℝ) • (1 : K →L[ℂ] K) - H)) +
        lam⁻¹ • (((2 : ℝ) • (1 : K →L[ℂ] K) - H) * x * H) := by
    simp only [RHS_adj, star_add, star_smul, star_mul, star_star, hH_sa.star_eq, h2H_sa.star_eq,
      star_trivial, mul_assoc]
  rw [hL_star, hR_star] at hstar_eq
  exact hstar_eq

end ResolventLemma

end VonNeumannAlgebra

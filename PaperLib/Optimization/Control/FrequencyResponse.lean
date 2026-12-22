/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Observability
public import PaperLib.Optimization.Control.TransferFunction
public import Mathlib.Analysis.Complex.Basic

import PaperLib.Optimization.Control.Riccati.ContinuousExistence
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Imaginary-Axis SISO Frequency Response and Uniform Frequency Margins

This module develops the imaginary-axis SISO frequency response `Matrix.sisoFreqResp` for real
state-space triples `(A, B, C)` and proves uniform strict frequency-domain margin and Hurwitz
perturbation lemmas:

1. **Imaginary-axis SISO frequency response**: `Matrix.sisoFreqResp`, `Matrix.sisoFreqResp_def`,
   bridge `Matrix.sisoFreqResp_eq_sisoTransferFun` to `Matrix.sisoTransferFun`, and Hermitian
   conjugate symmetry `Matrix.sisoFreqResp_neg_eq_star` / `Matrix.re_sisoFreqResp_neg`.
2. **Continuity, high-frequency decay, and uniform frequency margin**: continuity along `jℝ` for
   Hurwitz-stable `A` (`Matrix.continuous_sisoFreqResp_of_isHurwitzStable`), cobounded and
   imaginary-axis decay to `0` (`Matrix.tendsto_sisoFreqResp_atTop_zero`,
   `Matrix.tendsto_sisoFreqResp_atBot_zero`), uniform strict upper bound
   `Matrix.exists_lt_of_isHurwitzStable_forall_re_lt`, and Hurwitz spectral-shift preservation
   `Matrix.exists_pos_hurwitz_add_smul_and_re_lt`.

## Main declarations

* `Matrix.sisoFreqResp`, `Matrix.sisoFreqResp_def`, `Matrix.sisoFreqResp_eq_sisoTransferFun`,
  `Matrix.sisoFreqResp_neg_eq_star`, `Matrix.re_sisoFreqResp_neg`.
* `Matrix.continuous_sisoFreqResp_of_isHurwitzStable`,
  `Matrix.tendsto_sisoFreqResp_atTop_zero`, `Matrix.tendsto_sisoFreqResp_atBot_zero`,
  `Matrix.exists_lt_of_isHurwitzStable_forall_re_lt`,
  `Matrix.exists_pos_hurwitz_add_smul_and_re_lt`.

## References

* Nikita Savin, Elena Ambrosovskaya, Dmitry Romaev, Anton Proskurnikov, *Assessing Linear
  Control Strategies for Zero-Speed Fin Roll Damping*, arXiv:2507.05867 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Asymptotics Bornology Filter Matrix Metric Polynomial Set Topology

namespace Matrix

section FrequencyResponse

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Imaginary-axis SISO frequency response `C · ((jω I - A)⁻¹ B)` for real `(A, B, C)`. -/
noncomputable def sisoFreqResp (A : Matrix n n ℝ) (B C : n → ℝ) (ω : ℝ) : ℂ :=
  dotProduct (Complex.ofReal ∘ C)
    (((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
      (Complex.ofReal ∘ B))

/-- Definitional expansion of `Matrix.sisoFreqResp`. -/
theorem sisoFreqResp_def (A : Matrix n n ℝ) (B C : n → ℝ) (ω : ℝ) :
    sisoFreqResp A B C ω =
      dotProduct (Complex.ofReal ∘ C)
        (((Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) - A.map Complex.ofReal)⁻¹ *ᵥ
          (Complex.ofReal ∘ B)) := rfl

/-- Bridge expressing `Matrix.sisoFreqResp` via `Matrix.sisoTransferFun` at `s = jω`. -/
theorem sisoFreqResp_eq_sisoTransferFun (A : Matrix n n ℝ) (B C : n → ℝ) (ω : ℝ) :
    sisoFreqResp A B C ω =
      sisoTransferFun (A.map Complex.ofReal) (Complex.ofReal ∘ B) (Complex.ofReal ∘ C)
        (Complex.I * (ω : ℂ)) :=
  rfl

/-- Nonvanishing of `sisoDenomPoly (A.map Complex.ofReal)` along the imaginary axis `jℝ` for
Hurwitz-stable `A`. -/
theorem sisoDenomPoly_imag_ne_zero_of_isHurwitzStable {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (ω : ℝ) :
    (sisoDenomPoly (A.map Complex.ofReal)).eval (Complex.I * (ω : ℂ)) ≠ 0 := by
  intro hroot
  have hmap : aeval (Complex.I * (ω : ℂ)) A.charpoly = 0 := by
    rw [Polynomial.aeval_def, ← Polynomial.eval_map, ← sisoDenomPoly_def, ← sisoDenomPoly_map]
    exact hroot
  have hre : (Complex.I * (ω : ℂ)).re < 0 := isHurwitzStable_iff.mp hA _ hmap
  simp at hre

private lemma sisoTransferFun_conj_imag (A : Matrix n n ℝ) (B C : n → ℝ) (ω : ℝ) :
    star (sisoTransferFun (A.map Complex.ofReal) (Complex.ofReal ∘ B) (Complex.ofReal ∘ C)
      (Complex.I * (ω : ℂ))) =
      sisoTransferFun (A.map Complex.ofReal) (Complex.ofReal ∘ B) (Complex.ofReal ∘ C)
        (Complex.I * ((-ω : ℝ) : ℂ)) := by
  set Ac := A.map Complex.ofReal
  set Bc := Complex.ofReal ∘ B
  set Cc := Complex.ofReal ∘ C
  have hstar : (starRingEnd ℂ) (Complex.I * (ω : ℂ)) = Complex.I * ((-ω : ℝ) : ℂ) := by
    simp [mul_comm]
  have hmap := sisoTransferFun_map (starRingEnd ℂ) Ac Bc Cc (Complex.I * (ω : ℂ))
  have hAc : Ac.map (starRingEnd ℂ) = Ac := by ext i j; simp [Ac]
  have hBc : (starRingEnd ℂ) ∘ Bc = Bc := by ext i; simp [Bc]
  have hCc : (starRingEnd ℂ) ∘ Cc = Cc := by ext i; simp [Cc]
  rw [hAc, hBc, hCc, hstar] at hmap
  exact hmap.symm

/-- Hermitian conjugate symmetry `W(-jω) = conj (W(jω))` of `Matrix.sisoFreqResp`. -/
@[simp, grind =]
theorem sisoFreqResp_neg_eq_star (A : Matrix n n ℝ) (B C : n → ℝ) (ω : ℝ) :
    sisoFreqResp A B C (-ω) = star (sisoFreqResp A B C ω) := by
  simpa only [sisoFreqResp_eq_sisoTransferFun] using (sisoTransferFun_conj_imag A B C ω).symm

/-- Evenness `Re W(-jω) = Re W(jω)` of the real part of `Matrix.sisoFreqResp`. -/
@[grind =]
theorem re_sisoFreqResp_neg (A : Matrix n n ℝ) (B C : n → ℝ) (ω : ℝ) :
    (sisoFreqResp A B C (-ω)).re = (sisoFreqResp A B C ω).re := by
  rw [sisoFreqResp_neg_eq_star, Complex.star_def, Complex.conj_re]

/-- Continuity of `ω ↦ sisoFreqResp A B C ω` along the imaginary axis when `A` is Hurwitz. -/
theorem continuous_sisoFreqResp_of_isHurwitzStable {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B C : n → ℝ) :
    Continuous (sisoFreqResp A B C) := by
  have heq : sisoFreqResp A B C = fun ω : ℝ ↦
      (sisoNumerPoly (A.map Complex.ofReal) (Complex.ofReal ∘ B) (Complex.ofReal ∘ C)).eval
        (Complex.I * (ω : ℂ)) /
      (sisoDenomPoly (A.map Complex.ofReal)).eval (Complex.I * (ω : ℂ)) := by
    ext ω
    rw [sisoFreqResp_eq_sisoTransferFun,
      sisoTransferFun_eq_div _ _ _ (sisoDenomPoly_imag_ne_zero_of_isHurwitzStable hA ω)]
  rw [heq]
  exact ((Polynomial.continuous _).comp (continuous_const.mul Complex.continuous_ofReal)).div
    ((Polynomial.continuous _).comp (continuous_const.mul Complex.continuous_ofReal))
    fun ω ↦ sisoDenomPoly_imag_ne_zero_of_isHurwitzStable hA ω

private lemma tendsto_sisoTransferFun_cobounded_zero (A : Matrix n n ℝ) (B C : n → ℝ) :
    Tendsto (sisoTransferFun (A.map Complex.ofReal) (Complex.ofReal ∘ B) (Complex.ofReal ∘ C))
      (cobounded ℂ) (𝓝 0) := by
  by_cases hn : IsEmpty n
  · have hzero : sisoTransferFun (A.map Complex.ofReal) (Complex.ofReal ∘ B)
        (Complex.ofReal ∘ C) = fun _ ↦ 0 := by
      ext s; simp [sisoTransferFun_def, dotProduct]
    rw [hzero]
    exact tendsto_const_nhds
  · rw [not_isEmpty_iff] at hn
    set Ac := A.map Complex.ofReal
    set Bc := Complex.ofReal ∘ B
    set Cc := Complex.ofReal ∘ C
    have hdeg : (sisoNumerPoly Ac Bc Cc).degree < (sisoDenomPoly Ac).degree := by
      rw [Polynomial.degree_eq_natDegree (sisoDenomPoly_monic Ac).ne_zero,
        sisoDenomPoly_natDegree Ac]
      by_cases hN0 : sisoNumerPoly Ac Bc Cc = 0
      · rw [hN0, Polynomial.degree_zero]
        exact WithBot.bot_lt_coe _
      · rw [Polynomial.degree_eq_natDegree hN0]
        exact WithBot.coe_lt_coe.mpr (lt_of_not_ge fun hle ↦
          (Polynomial.leadingCoeff_ne_zero.mpr hN0) (by
            rw [Polynomial.leadingCoeff]
            exact coeff_sisoNumerPoly_eq_zero_of_card_le Ac Bc Cc hle))
    have hev : (fun s : ℂ ↦ (sisoNumerPoly Ac Bc Cc).eval s / (sisoDenomPoly Ac).eval s) =ᶠ[
        cobounded ℂ] sisoTransferFun Ac Bc Cc := by
      have hne : ∀ᶠ s : ℂ in cobounded ℂ, (sisoDenomPoly Ac).eval s ≠ 0 :=
        isBounded_compl_iff.mp <| by
          simpa [Set.compl_ofPred] using
            ((sisoDenomPoly Ac).roots.toFinset.finite_toSet.subset fun s hs ↦ by
              simpa [Polynomial.mem_roots (sisoDenomPoly_monic Ac).ne_zero,
                Polynomial.IsRoot.def] using hs).isBounded
      exact hne.mono fun s hs ↦ (sisoTransferFun_eq_div Ac Bc Cc hs).symm
    exact ((Polynomial.isLittleO_cobounded_of_degree_lt hdeg).tendsto_div_nhds_zero).congr' hev

/-- High-frequency decay `sisoFreqResp A B C ω → 0` as `ω → +∞`. -/
theorem tendsto_sisoFreqResp_atTop_zero (A : Matrix n n ℝ) (B C : n → ℝ) :
    Tendsto (sisoFreqResp A B C) atTop (𝓝 0) := by
  have himag : Tendsto (fun ω : ℝ ↦ Complex.I * (ω : ℂ)) atTop (cobounded ℂ) := by
    rw [← tendsto_norm_atTop_iff_cobounded]
    exact tendsto_id.congr' <|
      (eventually_ge_atTop (0 : ℝ)).mono fun ω hω ↦ by simp [abs_of_nonneg hω]
  exact (tendsto_sisoTransferFun_cobounded_zero A B C).comp himag

/-- High-frequency decay `sisoFreqResp A B C ω → 0` as `ω → -∞`. -/
theorem tendsto_sisoFreqResp_atBot_zero (A : Matrix n n ℝ) (B C : n → ℝ) :
    Tendsto (sisoFreqResp A B C) atBot (𝓝 0) := by
  have hneg : Tendsto (fun ω : ℝ ↦ -ω) atBot atTop := tendsto_neg_atBot_atTop
  have hcomp := ((tendsto_sisoFreqResp_atTop_zero A B C).comp hneg).star
  rw [star_zero] at hcomp
  refine hcomp.congr' (.of_forall fun ω ↦ ?_)
  dsimp only [Function.comp_def]
  rw [sisoFreqResp_neg_eq_star, star_star]

/-- Uniform strict upper bound along `jℝ`: for Hurwitz `A` and `γ > 0`, pointwise
`∀ ω, Re W(jω) < γ` implies `∃ γ₀ < γ, ∀ ω, Re W(jω) ≤ γ₀`. -/
theorem exists_lt_of_isHurwitzStable_forall_re_lt {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B C : n → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hfreq : ∀ ω : ℝ, (sisoFreqResp A B C ω).re < γ) :
    ∃ γ₀ : ℝ, γ₀ < γ ∧ ∀ ω : ℝ, (sisoFreqResp A B C ω).re ≤ γ₀ := by
  have hre_lim : Tendsto (fun ω : ℝ ↦ (sisoFreqResp A B C ω).re) atTop (𝓝 0) :=
    Complex.continuous_re.continuousAt.tendsto.comp (tendsto_sisoFreqResp_atTop_zero A B C)
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp (hre_lim.eventually (Iic_mem_nhds (half_pos hγ)))
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hcont : ContinuousOn (fun ω : ℝ ↦ (sisoFreqResp A B C ω).re) (Icc (-M) M) :=
    Complex.continuous_re.comp (continuous_sisoFreqResp_of_isHurwitzStable hA B C) |>.continuousOn
  obtain ⟨ω₀, _, hω₀_max⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, ⟨neg_nonpos.mpr hM_nonneg, hM_nonneg⟩⟩ hcont
  set γ₀ : ℝ := max ((sisoFreqResp A B C ω₀).re) (γ / 2)
  refine ⟨γ₀, max_lt (hfreq ω₀) (half_lt_self hγ), fun ω ↦ ?_⟩
  rcases le_total |ω| M with hle | hgt
  · exact (hω₀_max (abs_le.mp hle)).trans (le_max_left _ _)
  · have hpos : M₀ ≤ |ω| := (le_max_left M₀ 0).trans hgt
    have habs : (sisoFreqResp A B C |ω|).re ≤ γ / 2 := hM₀ |ω| hpos
    rcases le_total 0 ω with h0 | h0
    · rw [abs_of_nonneg h0] at habs
      exact habs.trans (le_max_right _ _)
    · rw [abs_of_nonpos h0, re_sisoFreqResp_neg] at habs
      exact habs.trans (le_max_right _ _)

/-- Perturbation of Hurwitz stability and strict Nyquist margin: for Hurwitz `A` and `γ > 0`
satisfying `∀ ω, Re W(jω) < γ`, there exists `ε > 0` such that `A + (ε / 2) • 1` remains Hurwitz
and `∀ ω, Re W_{A + (ε / 2) • 1}(jω) < γ`. -/
theorem exists_pos_hurwitz_add_smul_and_re_lt {A : Matrix n n ℝ}
    (hA : A.IsHurwitzStable) (B C : n → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hfreq : ∀ ω : ℝ, (sisoFreqResp A B C ω).re < γ) :
    ∃ ε : ℝ, 0 < ε ∧ (A + (ε / 2) • (1 : Matrix n n ℝ)).IsHurwitzStable ∧
      ∀ ω : ℝ, (sisoFreqResp (A + (ε / 2) • (1 : Matrix n n ℝ)) B C ω).re < γ := by
  by_cases hn : IsEmpty n
  · set A1 := A + ((1 : ℝ) / 2) • (1 : Matrix n n ℝ)
    refine ⟨1, zero_lt_one, isHurwitzStable_iff.mpr fun z hz ↦ ?_, fun ω ↦ ?_⟩
    · have h1 : A1.charpoly = 1 := by
        simp [Matrix.charpoly, Matrix.det_apply]
      rw [h1, map_one] at hz
      exact absurd hz one_ne_zero
    · have hzero : sisoFreqResp A1 B C ω = 0 := by
        simp [sisoFreqResp_def, dotProduct]
      rw [hzero, Complex.zero_re]
      exact hγ
  · rw [not_isEmpty_iff] at hn
    set Ac := A.map Complex.ofReal
    set Bc := Complex.ofReal ∘ B
    set Cc := Complex.ofReal ∘ C
    have hcob : Tendsto (fun s : ℂ ↦ ‖sisoTransferFun Ac Bc Cc s‖) (cobounded ℂ) (𝓝 0) := by
      simpa only [norm_zero] using (tendsto_sisoTransferFun_cobounded_zero A B C).norm
    obtain ⟨M₀, -, hM₀⟩ :=
      (Filter.hasBasis_cobounded_norm.tendsto_left_iff.mp hcob)
        (Iic (γ / 2)) (Iic_mem_nhds (half_pos hγ))
    set M : ℝ := max M₀ 0
    have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
    set L : Set ℂ := (fun ω : ℝ ↦ Complex.I * (ω : ℂ)) '' Icc (-M) M
    have hL_comp : IsCompact L :=
      isCompact_Icc.image (continuous_const.mul Complex.continuous_ofReal)
    set U : Set ℂ := {s : ℂ | (sisoDenomPoly Ac).eval s ≠ 0 ∧
      ((sisoNumerPoly Ac Bc Cc).eval s / (sisoDenomPoly Ac).eval s).re < γ}
    have hU_open : IsOpen U := by
      have hU1 : IsOpen {s : ℂ | (sisoDenomPoly Ac).eval s ≠ 0} :=
        isOpen_ne.preimage (Polynomial.continuous _)
      have hcont_on : ContinuousOn (fun s : ℂ ↦
          ((sisoNumerPoly Ac Bc Cc).eval s / (sisoDenomPoly Ac).eval s).re)
          {s : ℂ | (sisoDenomPoly Ac).eval s ≠ 0} :=
        Complex.continuous_re.comp_continuousOn
          ((Polynomial.continuous _).continuousOn.div
            (Polynomial.continuous _).continuousOn fun s hs ↦ hs)
      have hU2 := hcont_on.isOpen_inter_preimage hU1 (isOpen_Iio (a := γ))
      have hsub : U = {s : ℂ | (sisoDenomPoly Ac).eval s ≠ 0} ∩
          ({s : ℂ | (sisoDenomPoly Ac).eval s ≠ 0} ∩
            (fun s : ℂ ↦ ((sisoNumerPoly Ac Bc Cc).eval s /
              (sisoDenomPoly Ac).eval s).re) ⁻¹' Iio γ) := by
        ext s; simp only [U, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iio,
          Set.mem_ofPred_eq]; tauto
      rw [hsub]
      exact hU1.inter hU2
    have hLU : L ⊆ U := by
      rintro s ⟨ω, _, rfl⟩
      refine ⟨sisoDenomPoly_imag_ne_zero_of_isHurwitzStable hA ω, ?_⟩
      rw [← sisoTransferFun_eq_div Ac Bc Cc (sisoDenomPoly_imag_ne_zero_of_isHurwitzStable hA ω),
        ← sisoFreqResp_eq_sisoTransferFun]
      exact hfreq ω
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hL_comp.exists_cthickening_subset_open hU_open hLU
    set rootsFin : Finset ℂ := (A.charpoly.map (algebraMap ℝ ℂ)).roots.toFinset
    have hroots_neg : ∀ μ ∈ rootsFin, μ.re < 0 := fun μ hμ ↦
      isHurwitzStable_iff.mp hA μ (by
        have hmem := Multiset.mem_toFinset.mp hμ
        rw [Polynomial.mem_roots (Polynomial.map_monic_ne_zero (Matrix.charpoly_monic A)),
          Polynomial.IsRoot.def, Polynomial.eval_map, ← Polynomial.aeval_def] at hmem
        exact hmem)
    let σ₀ : ℝ := if hne : rootsFin.Nonempty then
      -(rootsFin.sup' hne Complex.re) else 1
    have hσ₀_pos : 0 < σ₀ := by
      dsimp only [σ₀]
      split_ifs with hne
      · obtain ⟨μ₀, hμ₀_mem, hμ₀_eq⟩ := Finset.exists_mem_eq_sup' hne Complex.re
        rw [hμ₀_eq]
        exact neg_pos.mpr (hroots_neg μ₀ hμ₀_mem)
      · exact zero_lt_one
    set ε : ℝ := min σ₀ (min δ 1)
    have hε_pos : 0 < ε := lt_min hσ₀_pos (lt_min hδ_pos zero_lt_one)
    refine ⟨ε, hε_pos, isHurwitzStable_add_smul_one_of_lt (r := -σ₀) (fun μ v hv hAv ↦ ?_)
      (by linarith [min_le_left σ₀ (min δ 1)]), fun ω ↦ ?_⟩
    · have hAv' : Ac *ᵥ v = μ • v := hAv
      have hdet0 : (μ • (1 : Matrix n n ℂ) - Ac).det = 0 := by
        apply Matrix.exists_mulVec_eq_zero_iff.mp
        refine ⟨v, hv, ?_⟩
        rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hAv', sub_self]
      have hroot : μ ∈ rootsFin := by
        have heval0 : (sisoDenomPoly Ac).eval μ = 0 := by simpa [sisoDenomPoly_eval] using hdet0
        have hmap0 : (A.charpoly.map (algebraMap ℝ ℂ)).eval μ = 0 := by
          change (sisoDenomPoly (A.map (algebraMap ℝ ℂ))).eval μ = 0 at heval0
          rwa [sisoDenomPoly_map, sisoDenomPoly_def] at heval0
        rw [Multiset.mem_toFinset, Polynomial.mem_roots
          (Polynomial.map_monic_ne_zero (Matrix.charpoly_monic A)), Polynomial.IsRoot.def]
        exact hmap0
      dsimp only [σ₀]
      split_ifs with hne
      · have hle : μ.re ≤ rootsFin.sup' hne Complex.re := Finset.le_sup' Complex.re hroot
        linarith
      · exact absurd ⟨μ, hroot⟩ hne
    · set s : ℂ := (-(ε / 2) : ℝ) + Complex.I * (ω : ℂ)
      have hmat : (Complex.I * (ω : ℂ)) • (1 : Matrix n n ℂ) -
          (A + (ε / 2) • (1 : Matrix n n ℝ)).map Complex.ofReal =
          s • (1 : Matrix n n ℂ) - Ac := by
        ext i j
        by_cases hij : i = j
        · simp [s, Ac, hij, sub_eq_add_neg]; ring
        · simp [s, Ac, hij]
      have hs_eq : sisoFreqResp (A + (ε / 2) • (1 : Matrix n n ℝ)) B C ω =
          sisoTransferFun Ac Bc Cc s := by
        rw [sisoFreqResp_def, sisoTransferFun_def, hmat]
      rw [hs_eq]
      rcases le_total |ω| M with hle | hgt
      · have hs_thick : s ∈ cthickening (ε / 2) L := by
          rw [mem_cthickening_iff]
          have hmemL : Complex.I * (ω : ℂ) ∈ L := ⟨ω, abs_le.mp hle, rfl⟩
          refine (Metric.infEDist_le_edist_of_mem hmemL).trans_eq ?_
          rw [edist_dist, Complex.dist_eq,
            show s - Complex.I * (ω : ℂ) = (-(ε / 2) : ℝ) by simp [s],
            Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_pos (half_pos hε_pos)]
        have hs_U : s ∈ U := hδ_sub (cthickening_mono
          (by linarith [min_le_right σ₀ (min δ 1), min_le_left δ (1 : ℝ)]) L hs_thick)
        rw [sisoTransferFun_eq_div Ac Bc Cc hs_U.1]
        exact hs_U.2
      · have hs_norm : M₀ ≤ ‖s‖ := by
          have him : |ω| ≤ ‖s‖ := by
            simpa [s] using Complex.abs_im_le_norm s
          exact (le_max_left M₀ 0).trans (hgt.trans him)
        have hlt : ‖sisoTransferFun Ac Bc Cc s‖ < γ :=
          lt_of_le_of_lt (hM₀ hs_norm) (half_lt_self hγ)
        exact (Complex.re_le_norm _).trans_lt hlt

end FrequencyResponse

end Matrix

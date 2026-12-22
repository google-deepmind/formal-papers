module

public import PaperLib.Analysis.NonlinearPotentialPDE.PHarmonicBoundary

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.LocallyConvex.Mazur
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.DiagonalNet
import TauCeti.Topology.Algebra.Module.WeakSpace.GammaConvergence
import TauCeti.Topology.Algebra.Module.WeakSpace.Semicontinuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import PaperLib.Analysis.Sobolev.Duality.Basic

/-!
# Regularized Approximation for Weak `p`-Harmonic Functions

This module constructs sequences of classical `C²(B)` solutions of uniformly elliptic radial
problems (`superquadWeight` for `2 ≤ p`, `subquadWeight` for `1 < p ≤ 2`) that approximate a
weak `p`-harmonic function `h ∈ W^{1,p}(ball x₀ r)` with smooth boundary data `φ : 𝓓(⊤, ℝ)`.
Both theorems deliver weak gradient convergence against bounded measurable test vector fields
and exact convergence of Dirichlet energies.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

namespace TauCeti.PDE

section GenericHelpers

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] [BorelSpace E] [m.IsAddHaarMeasure] in
private lemma tendsto_integral_inner_of_tendsto_toWeakSpace_Lp {B : Opens E} {q : ℝ≥0∞}
    [Fact (1 ≤ q)] (hq0 : q ≠ 0) (hq_top : q ≠ ∞) [IsFiniteMeasure (m.restrict (B : Set E))]
    {f : ℕ → Lp E q (m.restrict (B : Set E))} {f0 : Lp E q (m.restrict (B : Set E))}
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ (Lp E q (m.restrict (B : Set E))) (f k)) atTop
      (𝓝 (toWeakSpace ℝ (Lp E q (m.restrict (B : Set E))) f0)))
    {G : E → E} (hGm : AEStronglyMeasurable G (m.restrict (B : Set E)))
    {C : ℝ} (hGC : ∀ᵐ x ∂m.restrict (B : Set E), ‖G x‖ ≤ C) :
    Tendsto (fun k ↦ ∫ x in (B : Set E), ⟪f k x, G x⟫_ℝ ∂m) atTop
      (𝓝 (∫ x in (B : Set E), ⟪f0 x, G x⟫_ℝ ∂m)) := by
  let μ : Measure E := m.restrict (B : Set E)
  let M : ℝ := max C 0
  have hM0 : 0 ≤ M := le_max_right _ _
  have hGM : ∀ᵐ x ∂μ, ‖G x‖ ≤ M := hGC.mono fun x hx ↦ hx.trans (le_max_left _ _)
  have hint : ∀ u : Lp E q μ, Integrable (fun x ↦ ⟪u x, G x⟫_ℝ) μ := fun u ↦ by
    have hu1 : Integrable (fun x ↦ M * ‖u x‖) μ :=
      ((Lp.memLp u).integrable (Fact.out : 1 ≤ q)).norm.const_mul M
    refine hu1.mono' ((Lp.aestronglyMeasurable u).inner hGm) (hGM.mono fun x hx ↦ ?_)
    calc ‖⟪u x, G x⟫_ℝ‖ ≤ ‖u x‖ * ‖G x‖ := norm_inner_le_norm _ _
      _ ≤ ‖u x‖ * M := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = M * ‖u x‖ := mul_comm _ _
  let Llin : Lp E q μ →ₗ[ℝ] ℝ :=
    { toFun := fun u ↦ ∫ x, ⟪u x, G x⟫_ℝ ∂μ
      map_add' := fun u v ↦ by
        rw [← integral_add (hint u) (hint v)]
        exact integral_congr_ae ((Lp.coeFn_add u v).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.add_apply, inner_add_left])
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        exact integral_congr_ae ((Lp.coeFn_smul c u).mono fun x hx ↦ by
          dsimp only; rw [hx, Pi.smul_apply, real_inner_smul_left]) }
  let K : ℝ := M * (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)).toReal
  let L : Lp E q μ →L[ℝ] ℝ := Llin.mkContinuous K fun u ↦ by
    have h1 : ‖∫ x, ⟪u x, G x⟫_ℝ ∂μ‖ ≤ M * ∫ x, ‖u x‖ ∂μ := by
      rw [← integral_const_mul]
      refine (norm_integral_le_integral_norm _).trans (integral_mono_ae (hint u).norm
        (((Lp.memLp u).integrable (Fact.out : 1 ≤ q)).norm.const_mul M) (hGM.mono fun x hx ↦ ?_))
      calc ‖⟪u x, G x⟫_ℝ‖ ≤ ‖u x‖ * ‖G x‖ := norm_inner_le_norm _ _
        _ ≤ ‖u x‖ * M := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
        _ = M * ‖u x‖ := mul_comm _ _
    have h2 : ∫ x, ‖u x‖ ∂μ = (eLpNorm (u : E → E) 1 μ).toReal := by
      rw [eLpNorm_one_eq_lintegral_eNorm,
        ← ofReal_integral_norm_eq_lintegral_eNorm ((Lp.memLp u).integrable (Fact.out : 1 ≤ q)),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]
      exact Lp.aestronglyMeasurable u
    have h3 : eLpNorm (u : E → E) 1 μ ≤
        eLpNorm (u : E → E) q μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) :=
      eLpNorm_le_eLpNorm_mul_rpow_measure_univ (Fact.out : 1 ≤ q) (Lp.aestronglyMeasurable u)
    have hfin : eLpNorm (u : E → E) q μ * μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal) ≠ ⊤ :=
      ENNReal.mul_ne_top (Lp.eLpNorm_ne_top u)
        (ENNReal.rpow_ne_top_of_nonneg (by
          have hq1 : (1 : ℝ) ≤ q.toReal := by
            simpa using ENNReal.toReal_mono hq_top (Fact.out : 1 ≤ q)
          have hinv : q.toReal⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq1
          simp; linarith) (measure_ne_top μ Set.univ))
    have h4 : (eLpNorm (u : E → E) 1 μ).toReal ≤
        ‖u‖ * (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)).toReal := by
      have := ENNReal.toReal_mono hfin h3
      rwa [ENNReal.toReal_mul, ← Lp.norm_def] at this
    calc ‖Llin u‖ ≤ M * ∫ x, ‖u x‖ ∂μ := h1
      _ = M * (eLpNorm (u : E → E) 1 μ).toReal := by rw [h2]
      _ ≤ M * (‖u‖ * (μ Set.univ ^ (1 / (1 : ℝ≥0∞).toReal - 1 / q.toReal)).toReal) :=
          mul_le_mul_of_nonneg_left h4 hM0
      _ = K * ‖u‖ := by dsimp [K]; ring
  have _ := hq0
  exact TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto.mp hlim L

omit [FiniteDimensional ℝ E] in
private lemma ae_abs_value_le_of_tendsto_toWeakSpace {Ω : Opens E} {u : ℕ → W1p m Ω 2}
    {v : W1p m Ω 2} {M : ℝ}
    (hbd : ∀ k, ∀ᵐ x ∂m.restrict (Ω : Set E), |W1p.value (u k) x| ≤ M)
    (hlim : Tendsto (fun k ↦ toWeakSpace ℝ (W1p m Ω 2) (u k)) atTop
      (𝓝 (toWeakSpace ℝ (W1p m Ω 2) v))) :
    ∀ᵐ x ∂m.restrict (Ω : Set E), |W1p.value v x| ≤ M := by
  let S : Set (W1p m Ω 2) := {w | ∀ᵐ x ∂m.restrict (Ω : Set E), |W1p.value w x| ≤ M}
  have hS_conv : Convex ℝ S := fun w₁ hw₁ w₂ hw₂ a b ha hb hab ↦ by
    change ∀ᵐ x ∂m.restrict (Ω : Set E), |W1p.value (a • w₁ + b • w₂) x| ≤ M
    filter_upwards [W1p.value_add_ae (a • w₁) (b • w₂), W1p.value_smul_ae a w₁,
      W1p.value_smul_ae b w₂, hw₁, hw₂] with x hadd ha1 hb1 h1 h2
    rw [hadd, Pi.add_apply, ha1, hb1, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    calc |a * W1p.value w₁ x + b * W1p.value w₂ x|
        ≤ |a * W1p.value w₁ x| + |b * W1p.value w₂ x| := abs_add_le _ _
      _ = a * |W1p.value w₁ x| + b * |W1p.value w₂ x| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M := add_le_add (mul_le_mul_of_nonneg_left h1 ha)
          (mul_le_mul_of_nonneg_left h2 hb)
      _ = M := by rw [← add_mul, hab, one_mul]
  have hS_closed : IsClosed S := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq w hseq hlim_s
    change ∀ᵐ x ∂m.restrict (Ω : Set E), |W1p.value w x| ≤ M
    have hv_lim : Tendsto (fun k ↦ W1p.value (seq k)) atTop (𝓝 (W1p.value w)) :=
      ((W1p.value (mu := m) (Omega := Ω) (p := 2)).continuous.tendsto w).comp hlim_s
    have hmeas : TendstoInMeasure (m.restrict (Ω : Set E)) (fun k ↦ (W1p.value (seq k) : E → ℝ))
        atTop (W1p.value w : E → ℝ) := tendstoInMeasure_of_tendsto_Lp hv_lim
    obtain ⟨ns, -, hns_ae⟩ := hmeas.exists_seq_tendsto_ae
    filter_upwards [hns_ae, ae_all_iff.mpr (fun j ↦ hseq (ns j))] with x hx hxj
    exact le_of_tendsto hx.abs (Eventually.of_forall hxj)
  exact hS_conv.mem_of_tendsto_weak hS_closed hbd hlim

private lemma ofExponentLE_restrictL_ofTestFunctionₗ_top {B : Opens E}
    [IsFiniteMeasure (m.restrict (B : Set E))] {p q : ℝ≥0∞} [Fact (1 ≤ p)] [Fact (1 ≤ q)]
    (hpq : p ≤ q) (φ : 𝓓((⊤ : Opens E), ℝ)) :
    W1p.ofExponentLE hpq (W1p.restrictL (U := B) le_top (W1p.ofTestFunctionₗ m ⊤ q φ)) =
      W1p.restrictL (U := B) le_top (W1p.ofTestFunctionₗ m ⊤ p φ) := by
  apply W1p.ext_value; apply Lp.ext
  rw [W1p.coeFn_value_ofExponentLE]
  exact (W1p.value_restrictL_ofTestFunctionₗ_ae (U := B) (p := q) le_top φ).trans
    (W1p.value_restrictL_ofTestFunctionₗ_ae (U := B) (p := p) le_top φ).symm

end GenericHelpers

section SuperquadAlgebra

private lemma superquadWeight_norm_sq_le_energy {E : Type*} [NormedAddCommGroup E]
    {p ε K : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 < K) (ξ : E) :
    ‖ξ‖ ^ 2 ≤ 4 + (8 / 3 : ℝ) * (2 : ℝ) ^ ((p - 2) / 2) *
      (superquadWeight hp hε hε1 hK).energy ξ := by
  have he_nonneg : 0 ≤ (superquadWeight hp hε hε1 hK).energy ξ :=
    (superquadWeight hp hε hε1 hK).energy_nonneg ξ
  rcases le_or_gt (‖ξ‖ ^ 2) 4 with hle | hgt
  · linarith [show 0 ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ ((p - 2) / 2) *
      (superquadWeight hp hε hε1 hK).energy ξ by positivity]
  · have hμ_low : ∀ s ∈ Icc (1 : ℝ) (‖ξ‖ ^ 2),
        (2 : ℝ) ^ (-(p - 2) / 2) ≤ (superquadWeight hp hε hε1 hK).μ s := fun s hs ↦ by
      rw [superquadWeight_μ]
      have hden : 0 < 1 + K⁻¹ ^ 2 * s := by
        have : 0 ≤ K⁻¹ ^ 2 * s := mul_nonneg (sq_nonneg _) (by linarith [hs.1])
        linarith
      have hfrac : (2 : ℝ)⁻¹ ≤ (ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s) := by
        rw [le_div_iff₀ hden]
        have hK1 : K⁻¹ ^ 2 ≤ 1 := by
          rw [inv_pow]
          exact inv_le_one_of_one_le₀ (one_le_pow₀ hK.le)
        nlinarith [sq_nonneg ε, hs.1]
      have h2 : (2 : ℝ) ^ (-(p - 2) / 2) = (2 : ℝ)⁻¹ ^ ((p - 2) / 2) := by
        rw [Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 1; ring
      rw [h2]
      exact Real.rpow_le_rpow (by positivity) hfrac (by linarith)
    have hint : IntervalIntegrable (superquadWeight hp hε hε1 hK).μ volume 0 (‖ξ‖ ^ 2) :=
      ((superquadWeight hp hε hε1 hK).continuousOn_μ_Ici.mono
        Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
    have hint01 : IntervalIntegrable (superquadWeight hp hε hε1 hK).μ volume 0 1 :=
      hint.mono_set (uIcc_subset_uIcc_left (by
        rw [uIcc_of_le (sq_nonneg _)]; exact ⟨zero_le_one, by linarith⟩))
    have hint1 : IntervalIntegrable (superquadWeight hp hε hε1 hK).μ volume 1 (‖ξ‖ ^ 2) :=
      hint.mono_set (uIcc_subset_uIcc_right (by
        rw [uIcc_of_le (sq_nonneg _)]; exact ⟨zero_le_one, by linarith⟩))
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint01 hint1).symm
    have h01_nonneg : 0 ≤ ∫ s in (0 : ℝ)..1, (superquadWeight hp hε hε1 hK).μ s :=
      intervalIntegral.integral_nonneg zero_le_one fun s hs ↦
        (superquadWeight hp hε hε1 hK).μ_pos hs.1 |>.le
    have h1_ge : (2 : ℝ) ^ (-(p - 2) / 2) * (‖ξ‖ ^ 2 - 1) ≤
        ∫ s in (1 : ℝ)..‖ξ‖ ^ 2, (superquadWeight hp hε hε1 hK).μ s := by
      have hconst := intervalIntegral.integral_mono_on (by linarith : (1 : ℝ) ≤ ‖ξ‖ ^ 2)
        intervalIntegrable_const hint1 hμ_low
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using hconst
    have he_ge : (1 / 2 : ℝ) * (2 : ℝ) ^ (-(p - 2) / 2) * (‖ξ‖ ^ 2 - 1) ≤
        (superquadWeight hp hε hε1 hK).energy ξ := by
      rw [RadialEllipticWeight.energy_def, hsplit]; linarith
    have hcancel : (2 : ℝ) ^ ((p - 2) / 2) * (2 : ℝ) ^ (-(p - 2) / 2) = 1 := by
      rw [← Real.rpow_add two_pos, show (p - 2) / 2 + -(p - 2) / 2 = 0 by ring, Real.rpow_zero]
    have hmul : (4 / 3 : ℝ) * (‖ξ‖ ^ 2 - 1) ≤
        (8 / 3 : ℝ) * (2 : ℝ) ^ ((p - 2) / 2) * (superquadWeight hp hε hε1 hK).energy ξ := by
      have := mul_le_mul_of_nonneg_left he_ge
        (show 0 ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ ((p - 2) / 2) by positivity)
      calc (4 / 3 : ℝ) * (‖ξ‖ ^ 2 - 1)
          = (8 / 3 : ℝ) * (2 : ℝ) ^ ((p - 2) / 2) *
              ((1 / 2 : ℝ) * (2 : ℝ) ^ (-(p - 2) / 2) * (‖ξ‖ ^ 2 - 1)) := by
            linear_combination -(4 / 3 : ℝ) * (‖ξ‖ ^ 2 - 1) * hcancel
        _ ≤ (8 / 3 : ℝ) * (2 : ℝ) ^ ((p - 2) / 2) *
              (superquadWeight hp hε hε1 hK).energy ξ := this
    linarith

private lemma superquadWeight_energy_compare {E : Type*} [NormedAddCommGroup E]
    {p ε K η L δ : ℝ} (hp : 2 ≤ p) (hε : 0 < ε) (hε1 : ε ≤ 1) (hK : 1 < K)
    (hη : 0 < η) (hη1 : η ≤ 1) (hL : 1 < L) (hLK : L ≤ K) (hδ : 0 < δ) (ξ : E) :
    (superquadWeight hp hη hη1 hL).energy ξ ≤
      (1 + δ) ^ ((p - 2) / 2) * (superquadWeight hp hε hε1 hK).energy ξ +
        (1 / 2 : ℝ) * (η ^ 2 / δ) * (η ^ 2 * (1 + δ⁻¹)) ^ ((p - 2) / 2) := by
  have hp2 : 0 ≤ (p - 2) / 2 := by linarith
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hKL_inv : K⁻¹ ^ 2 ≤ L⁻¹ ^ 2 := by
    rw [inv_pow, inv_pow]
    exact inv_anti₀ (sq_pos_of_pos hLpos) (sq_le_sq' (by linarith) hLK)
  let c₀ : ℝ := (η ^ 2 * (1 + δ⁻¹)) ^ ((p - 2) / 2)
  have hpt : ∀ s : ℝ, 0 ≤ s →
      (superquadWeight hp hη hη1 hL).μ s ≤
        (1 + δ) ^ ((p - 2) / 2) * (superquadWeight hp hε hε1 hK).μ s +
          if s ≤ η ^ 2 / δ then c₀ else 0 := fun s hs ↦ by
    rw [superquadWeight_μ, superquadWeight_μ]
    by_cases hs_le : s ≤ η ^ 2 / δ
    · simp only [hs_le, ↓reduceIte]
      have h1 : (η ^ 2 + s) / (1 + L⁻¹ ^ 2 * s) ≤ η ^ 2 * (1 + δ⁻¹) := by
        have hden : 1 ≤ 1 + L⁻¹ ^ 2 * s := by linarith [mul_nonneg (sq_nonneg L⁻¹) hs]
        calc (η ^ 2 + s) / (1 + L⁻¹ ^ 2 * s)
            ≤ η ^ 2 + s := div_le_self (by positivity) hden
          _ ≤ η ^ 2 + η ^ 2 / δ := by linarith
          _ = η ^ 2 * (1 + δ⁻¹) := by rw [div_eq_mul_inv]; ring
      have h2 : ((η ^ 2 + s) / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) ≤ c₀ :=
        Real.rpow_le_rpow (by positivity) h1 hp2
      have hnonneg : 0 ≤ (1 + δ) ^ ((p - 2) / 2) *
          ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) := by positivity
      linarith
    · simp only [hs_le, ↓reduceIte, add_zero]
      push Not at hs_le
      have hη_le : η ^ 2 ≤ δ * s := by linarith [(div_lt_iff₀ hδ).mp hs_le]
      have hnum : η ^ 2 + s ≤ (1 + δ) * (ε ^ 2 + s) := by nlinarith [sq_nonneg ε]
      have hden_le : 1 + K⁻¹ ^ 2 * s ≤ 1 + L⁻¹ ^ 2 * s := by nlinarith
      have hden_pos : 0 < 1 + K⁻¹ ^ 2 * s := by positivity
      have hfrac : (η ^ 2 + s) / (1 + L⁻¹ ^ 2 * s) ≤
          (1 + δ) * ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) := by
        calc (η ^ 2 + s) / (1 + L⁻¹ ^ 2 * s)
            ≤ (η ^ 2 + s) / (1 + K⁻¹ ^ 2 * s) :=
              div_le_div_of_nonneg_left (by positivity) hden_pos hden_le
          _ ≤ ((1 + δ) * (ε ^ 2 + s)) / (1 + K⁻¹ ^ 2 * s) :=
              div_le_div_of_nonneg_right hnum hden_pos.le
          _ = (1 + δ) * ((ε ^ 2 + s) / (1 + K⁻¹ ^ 2 * s)) := by ring
      rw [← Real.mul_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) hfrac hp2
  have hint_L : IntervalIntegrable (superquadWeight hp hη hη1 hL).μ volume 0 (‖ξ‖ ^ 2) :=
    ((superquadWeight hp hη hη1 hL).continuousOn_μ_Ici.mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
  have hint_K : IntervalIntegrable (superquadWeight hp hε hε1 hK).μ volume 0 (‖ξ‖ ^ 2) :=
    ((superquadWeight hp hε hε1 hK).continuousOn_μ_Ici.mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
  let a : ℝ := min (‖ξ‖ ^ 2) (η ^ 2 / δ)
  have ha0 : 0 ≤ a := le_min (sq_nonneg _) (by positivity)
  have ha_le : a ≤ ‖ξ‖ ^ 2 := min_le_left _ _
  have hint_ind : IntervalIntegrable (fun s : ℝ ↦ if s ≤ η ^ 2 / δ then c₀ else 0)
      volume 0 (‖ξ‖ ^ 2) := by
    have hsub1 : IntervalIntegrable (fun s : ℝ ↦ if s ≤ η ^ 2 / δ then c₀ else 0) volume 0 a :=
      (intervalIntegrable_const (c := c₀)).congr fun s hs ↦ by
        rw [uIoc_of_le ha0] at hs
        have hle : s ≤ η ^ 2 / δ := hs.2.trans (min_le_right _ _)
        simp only [hle, ↓reduceIte]
    have hsub2 : IntervalIntegrable (fun s : ℝ ↦ if s ≤ η ^ 2 / δ then c₀ else 0)
        volume a (‖ξ‖ ^ 2) :=
      (intervalIntegrable_const (c := (0 : ℝ))).congr fun s hs ↦ by
        rw [uIoc_of_le ha_le] at hs
        have hgt : η ^ 2 / δ < s := by
          rcases le_total (‖ξ‖ ^ 2) (η ^ 2 / δ) with hle | hgt'
          · exfalso; have : a = ‖ξ‖ ^ 2 := min_eq_left hle; linarith [hs.1, hs.2]
          · have : a = η ^ 2 / δ := min_eq_right hgt'; linarith [hs.1]
        have hnot : ¬ s ≤ η ^ 2 / δ := not_le.mpr hgt
        simp only [hnot, ↓reduceIte]
    exact hsub1.trans hsub2
  have hind_le : ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (if s ≤ η ^ 2 / δ then c₀ else 0) ≤
      (η ^ 2 / δ) * c₀ := by
    have h1 : ∫ s in (0 : ℝ)..a, (if s ≤ η ^ 2 / δ then c₀ else 0) = a * c₀ := by
      have heq : ∫ s in (0 : ℝ)..a, (if s ≤ η ^ 2 / δ then c₀ else 0) =
          ∫ _s in (0 : ℝ)..a, c₀ :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ha0] at hs
          have hle : s ≤ η ^ 2 / δ := hs.2.trans (min_le_right _ _)
          simp only [hle, ↓reduceIte])
      rw [heq, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    have h2 : ∫ s in a..‖ξ‖ ^ 2, (if s ≤ η ^ 2 / δ then c₀ else 0) = 0 := by
      have heq : ∫ s in a..‖ξ‖ ^ 2, (if s ≤ η ^ 2 / δ then c₀ else 0) =
          ∫ _s in a..‖ξ‖ ^ 2, (0 : ℝ) :=
        intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ by
          rw [uIoc_of_le ha_le] at hs
          have hgt : η ^ 2 / δ < s := by
            rcases le_total (‖ξ‖ ^ 2) (η ^ 2 / δ) with hle | hgt'
            · exfalso; have : a = ‖ξ‖ ^ 2 := min_eq_left hle; linarith [hs.1, hs.2]
            · have : a = η ^ 2 / δ := min_eq_right hgt'; linarith [hs.1]
          have hnot : ¬ s ≤ η ^ 2 / δ := not_le.mpr hgt
          simp only [hnot, ↓reduceIte])
      rw [heq, intervalIntegral.integral_zero]
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hint_ind.mono_set (uIcc_subset_uIcc_left (by
          rw [uIcc_of_le (sq_nonneg _)]; exact ⟨ha0, ha_le⟩)))
        (hint_ind.mono_set (uIcc_subset_uIcc_right (by
          rw [uIcc_of_le (sq_nonneg _)]; exact ⟨ha0, ha_le⟩))),
      h1, h2, add_zero]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
  have hint_le := intervalIntegral.integral_mono_on (sq_nonneg _) hint_L
    ((hint_K.const_mul _).add hint_ind) fun s hs ↦ hpt s hs.1
  rw [intervalIntegral.integral_add (hint_K.const_mul _) hint_ind,
    intervalIntegral.integral_const_mul] at hint_le
  rw [RadialEllipticWeight.energy_def, RadialEllipticWeight.energy_def]
  linarith

private lemma superquadWeight_energy_ge_truncated {E : Type*} [NormedAddCommGroup E]
    {p η L : ℝ} (hp : 2 ≤ p) (hη : 0 < η) (hη1 : η ≤ 1) (hL : 1 < L) (ξ : E) :
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (s / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2) ≤
      (superquadWeight hp hη hη1 hL).energy ξ := by
  have hint_lo : IntervalIntegrable (fun s : ℝ ↦ (s / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2))
      volume 0 (‖ξ‖ ^ 2) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (sq_nonneg _)
    have hcont : ContinuousOn (fun s : ℝ ↦ s / (1 + L⁻¹ ^ 2 * s)) (Icc 0 (‖ξ‖ ^ 2)) :=
      continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs ↦ by linarith [mul_nonneg (sq_nonneg L⁻¹) hs.1]
    exact hcont.rpow_const fun _ _ ↦ Or.inr (by linarith)
  have hint_hi : IntervalIntegrable (superquadWeight hp hη hη1 hL).μ volume 0 (‖ξ‖ ^ 2) :=
    ((superquadWeight hp hη hη1 hL).continuousOn_μ_Ici.mono
      Icc_subset_Ici_self).intervalIntegrable_of_Icc (sq_nonneg _)
  rw [RadialEllipticWeight.energy_def]
  gcongr
  refine intervalIntegral.integral_mono_on (sq_nonneg _) hint_lo hint_hi fun s hs ↦ ?_
  rw [superquadWeight_μ]
  have hden : 0 < 1 + L⁻¹ ^ 2 * s := by linarith [mul_nonneg (sq_nonneg L⁻¹) hs.1]
  exact Real.rpow_le_rpow (div_nonneg hs.1 hden.le)
    (div_le_div_of_nonneg_right (by linarith [sq_nonneg η]) hden.le) (by linarith)

private lemma continuous_truncatedEnergy {E : Type*} [NormedAddCommGroup E]
    {p L : ℝ} (hp : 2 ≤ p) :
    Continuous (fun ξ : E ↦
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (s / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)) := by
  let g : ℝ → ℝ := fun s ↦ (max s 0 / (1 + L⁻¹ ^ 2 * max s 0)) ^ ((p - 2) / 2)
  have hg_cont : Continuous g := by
    have hden : ∀ s : ℝ, 1 + L⁻¹ ^ 2 * max s 0 ≠ 0 := fun s ↦ by
      linarith [mul_nonneg (sq_nonneg L⁻¹) (le_max_right s 0)]
    have hq : Continuous (fun s : ℝ ↦ max s 0 / (1 + L⁻¹ ^ 2 * max s 0)) :=
      (continuous_id.max continuous_const).div
        (continuous_const.add (continuous_const.mul (continuous_id.max continuous_const))) hden
    exact hq.rpow_const fun _ ↦ Or.inr (by linarith)
  have hct : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
  have heq : (fun ξ : E ↦
      (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, (s / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)) =
      fun ξ : E ↦ (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖ξ‖ ^ 2, g s := funext fun ξ ↦ by
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (sq_nonneg _)] at hs
    simp [g, max_eq_left hs.1]
  rw [heq]
  exact continuous_const.mul (hct.comp (continuous_norm.pow 2))

end SuperquadAlgebra

section SuperquadGeneric

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

omit [FiniteDimensional ℝ E] in
private lemma superquad_top_energy_lim {B : Opens E} [IsFiniteMeasure (m.restrict (B : Set E))]
    {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    (h : W1p m B (ENNReal.ofReal p)) :
    let ε0 : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
    Tendsto (fun k ↦ ∫ x in (B : Set E),
      ((ε0 k) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2) / p ∂m) atTop (𝓝 (pDirichletEnergy h)) ∧
    ∀ k, Integrable (fun x ↦ ((ε0 k) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2) / p)
      (m.restrict (B : Set E)) := by
  intro ε0
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hp_pos : 0 < p := by linarith
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hε0 : ∀ k, 0 < ε0 k := fun k ↦ by dsimp [ε0]; positivity
  have hε01 : ∀ k, ε0 k ≤ 1 := fun k ↦ by
    dsimp [ε0]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hgp : Integrable (fun x ↦ ‖W1p.gradient h x‖ ^ p) (m.restrict (B : Set E)) := by
    simpa only [q, ENNReal.toReal_ofReal hp_pos.le] using
      (Lp.memLp (W1p.gradient h)).integrable_norm_rpow hq0 hq_top
  have hdom : Integrable (fun x ↦ (2 : ℝ) ^ (p / 2) * (1 + ‖W1p.gradient h x‖ ^ p) / p)
      (m.restrict (B : Set E)) :=
    (((integrable_const (1 : ℝ)).add hgp).const_mul _).div_const p
  have hmeas : ∀ k, AEStronglyMeasurable
      (fun x ↦ ((ε0 k) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2) / p) (m.restrict (B : Set E)) :=
    fun k ↦ (continuous_id.div_const p).comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.add
        ((Lp.aestronglyMeasurable (W1p.gradient h)).norm.pow 2)).aemeasurable.pow_const
          (p / 2)).aestronglyMeasurable
  have hbd : ∀ k x, ‖((ε0 k) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2) / p‖ ≤
      (2 : ℝ) ^ (p / 2) * (1 + ‖W1p.gradient h x‖ ^ p) / p := fun k x ↦ by
    rw [Real.norm_of_nonneg (by positivity)]
    refine div_le_div_of_nonneg_right ?_ hp_pos.le
    have hεs : (ε0 k) ^ 2 ≤ 1 := by nlinarith [hε0 k, hε01 k]
    have hmax : (ε0 k) ^ 2 + ‖W1p.gradient h x‖ ^ 2 ≤ 2 * max 1 (‖W1p.gradient h x‖ ^ 2) := by
      linarith [le_max_left (1 : ℝ) (‖W1p.gradient h x‖ ^ 2),
        le_max_right (1 : ℝ) (‖W1p.gradient h x‖ ^ 2)]
    calc ((ε0 k) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2)
        ≤ (2 * max 1 (‖W1p.gradient h x‖ ^ 2)) ^ (p / 2) :=
          Real.rpow_le_rpow (by positivity) hmax (by positivity)
      _ = (2 : ℝ) ^ (p / 2) * (max 1 (‖W1p.gradient h x‖ ^ 2)) ^ (p / 2) :=
          Real.mul_rpow zero_le_two (by positivity)
      _ ≤ (2 : ℝ) ^ (p / 2) * (1 + ‖W1p.gradient h x‖ ^ p) := by
          gcongr
          rcases le_total 1 (‖W1p.gradient h x‖ ^ 2) with hle | hge
          · rw [max_eq_right hle, ← Real.rpow_natCast ‖W1p.gradient h x‖ 2,
              ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (p / 2) = p by norm_num; ring]
            linarith
          · rw [max_eq_left hge, Real.one_rpow]
            linarith [Real.rpow_nonneg (norm_nonneg (W1p.gradient h x)) p]
  refine ⟨?_, fun k ↦ hdom.mono' (hmeas k) (Eventually.of_forall (hbd k))⟩
  have heq_target : pDirichletEnergy h = ∫ x in (B : Set E), ‖W1p.gradient h x‖ ^ p / p ∂m := by
    rw [pDirichletEnergy_eq_integral hq_top, integral_div, ENNReal.toReal_ofReal hp_pos.le]
  rw [heq_target]
  refine tendsto_integral_of_dominated_convergence
    (fun x ↦ (2 : ℝ) ^ (p / 2) * (1 + ‖W1p.gradient h x‖ ^ p) / p) hmeas hdom
    (fun k ↦ Eventually.of_forall (hbd k)) (Eventually.of_forall fun x ↦ ?_)
  have hε_lim : Tendsto ε0 atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have h1 := (((hε_lim.pow 2).add (tendsto_const_nhds (x := ‖W1p.gradient h x‖ ^ 2))).rpow_const
    (p := p / 2) (Or.inr (by positivity))).div_const p
  have hpow : ((0 : ℝ) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2) / p =
      ‖W1p.gradient h x‖ ^ p / p := by
    rw [zero_pow two_ne_zero, zero_add, ← Real.rpow_natCast ‖W1p.gradient h x‖ 2,
      ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (p / 2) = p by norm_num; ring]
  rwa [hpow] at h1

omit [FiniteDimensional ℝ E] in
private lemma dirichletEnergy_le_liminf_of_tendsto_toWeakSpace {B : Opens E}
    (w : RadialEllipticWeight) {u : ℕ → W1p m B 2} {v : W1p m B 2}
    (hweak : Tendsto (fun j ↦ toWeakSpace ℝ (W1p m B 2) (u j)) atTop
      (𝓝 (toWeakSpace ℝ (W1p m B 2) v)))
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ w.dirichletEnergy (u j))) :
    w.dirichletEnergy v ≤ liminf (fun j ↦ w.dirichletEnergy (u j)) atTop :=
  (w.convexOn_dirichletEnergy (m := m) (Ω := B)).le_liminf_of_tendsto_toWeakSpace
    (w.continuous_dirichletEnergy (m := m) (Ω := B)).continuousOn.lowerSemicontinuousOn
    (mem_univ v) (fun _ ↦ mem_univ _) hweak hbdd.isCoboundedUnder_ge

omit [FiniteDimensional ℝ E] in
private lemma superquad_liminf_lintegral_le {B : Opens E} [IsFiniteMeasure (m.restrict (B : Set E))]
    {p : ℝ} (hp : 2 ≤ p) {ε0 K0 : ℕ → ℝ} (hε0 : ∀ k, 0 < ε0 k) (hε01 : ∀ k, ε0 k ≤ 1)
    (hK0 : ∀ k, 1 < K0 k) (hK0_top : Tendsto K0 atTop atTop)
    {u0 : ℕ → W1p m B 2} {v : W1p m B 2} {ns : ℕ → ℕ} (hns_mono : StrictMono ns)
    (hv_weak : Tendsto (fun j ↦ toWeakSpace ℝ (W1p m B 2) (u0 (ns j))) atTop
      (𝓝 (toWeakSpace ℝ (W1p m B 2) v)))
    {E_bd : ℝ} (hu0_en_bd : ∀ k, (superquadWeight hp (hε0 k) (hε01 k) (hK0 k)).dirichletEnergy
      (u0 k) ≤ E_bd) :
    ∫⁻ x in (B : Set E), ENNReal.ofReal (‖W1p.gradient v x‖ ^ p / p) ∂m ≤
      ENNReal.ofReal (liminf (fun j ↦
        (superquadWeight hp (hε0 (ns j)) (hε01 (ns j)) (hK0 (ns j))).dirichletEnergy (u0 (ns j)))
        atTop) := by
  let w0 : ℕ → RadialEllipticWeight := fun k ↦ superquadWeight hp (hε0 k) (hε01 k) (hK0 k)
  let seqE : ℕ → ℝ := fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))
  have hp_pos : 0 < p := by linarith
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop seqE :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun j ↦ by
      dsimp only [seqE]; rw [RadialEllipticWeight.dirichletEnergy_def]
      exact integral_nonneg fun x ↦ (w0 (ns j)).energy_nonneg _)⟩
  have hbdd_up : IsBoundedUnder (· ≤ ·) atTop seqE :=
    ⟨E_bd, eventually_map.mpr (Eventually.of_forall fun j ↦ hu0_en_bd (ns j))⟩
  have hL_bound : ∀ L : ℝ, 1 < L →
      ∫ x in (B : Set E), ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2,
          (s / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)) ∂m ≤ liminf seqE atTop := by
    intro L hL
    have hδη : ∀ δ > 0, ∀ η > 0, η ≤ 1 →
        ∫ x in (B : Set E), ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2,
            (s / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)) ∂m ≤
          (1 + δ) ^ ((p - 2) / 2) * liminf seqE atTop +
            (1 / 2 : ℝ) * (η ^ 2 / δ) * (η ^ 2 * (1 + δ⁻¹)) ^ ((p - 2) / 2) *
              m.real (B : Set E) := by
      intro δ hδ η hη hη1
      let wηL := superquadWeight hp hη hη1 hL
      have h1 : ∫ x in (B : Set E), ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2,
            (s / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)) ∂m ≤ wηL.dirichletEnergy v := by
        rw [RadialEllipticWeight.dirichletEnergy_def]
        have hint_lhs : Integrable (fun x ↦
            (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2,
              (s / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)) (m.restrict (B : Set E)) := by
          refine (wηL.integrable_energy_gradient v).mono'
            ((continuous_truncatedEnergy (L := L) hp).comp_aestronglyMeasurable
              (Lp.aestronglyMeasurable (W1p.gradient v)))
            (Eventually.of_forall fun x ↦ ?_)
          rw [Real.norm_of_nonneg (mul_nonneg (by positivity)
            (intervalIntegral.integral_nonneg (sq_nonneg _) fun s hs ↦ by
              have hden : 0 < 1 + L⁻¹ ^ 2 * s := by linarith [mul_nonneg (sq_nonneg L⁻¹) hs.1]
              exact Real.rpow_nonneg (div_nonneg hs.1 hden.le) _))]
          exact superquadWeight_energy_ge_truncated hp hη hη1 hL _
        exact integral_mono hint_lhs (wηL.integrable_energy_gradient v)
          (fun x ↦ superquadWeight_energy_ge_truncated hp hη hη1 hL _)
      have hK_ev : ∀ᶠ j in atTop, L ≤ K0 (ns j) :=
        (hK0_top.comp hns_mono.tendsto_atTop).eventually_ge_atTop L
      have hev_le : ∀ᶠ j in atTop, wηL.dirichletEnergy (u0 (ns j)) ≤
          (1 + δ) ^ ((p - 2) / 2) * seqE j +
            (1 / 2 : ℝ) * (η ^ 2 / δ) * (η ^ 2 * (1 + δ⁻¹)) ^ ((p - 2) / 2) *
              m.real (B : Set E) := hK_ev.mono fun j hj ↦ by
        dsimp only [seqE]
        rw [RadialEllipticWeight.dirichletEnergy_def, RadialEllipticWeight.dirichletEnergy_def]
        have hint_rhs : Integrable (fun x ↦
            (1 + δ) ^ ((p - 2) / 2) * (w0 (ns j)).energy (W1p.gradient (u0 (ns j)) x) +
              (1 / 2 : ℝ) * (η ^ 2 / δ) * (η ^ 2 * (1 + δ⁻¹)) ^ ((p - 2) / 2))
            (m.restrict (B : Set E)) :=
          (((w0 (ns j)).integrable_energy_gradient (u0 (ns j))).const_mul _).add
            (integrable_const _)
        have h2 := integral_mono (wηL.integrable_energy_gradient (u0 (ns j))) hint_rhs
          (fun x ↦ superquadWeight_energy_compare hp (hε0 (ns j)) (hε01 (ns j)) (hK0 (ns j))
            hη hη1 hL hj hδ _)
        rw [integral_add (((w0 (ns j)).integrable_energy_gradient (u0 (ns j))).const_mul _)
            (integrable_const _),
          integral_const_mul, setIntegral_const, smul_eq_mul, mul_comm (m.real (B : Set E))] at h2
        exact h2
      have hbdd_ηL_up : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ wηL.dirichletEnergy (u0 (ns j))) :=
        ⟨(1 + δ) ^ ((p - 2) / 2) * E_bd +
            (1 / 2 : ℝ) * (η ^ 2 / δ) * (η ^ 2 * (1 + δ⁻¹)) ^ ((p - 2) / 2) * m.real (B : Set E),
          eventually_map.mpr (hev_le.mono fun j hj ↦ hj.trans (by
            have hEj : seqE j ≤ E_bd := hu0_en_bd (ns j)
            gcongr))⟩
      have hbdd_ηL_lo : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ wηL.dirichletEnergy (u0 (ns j))) :=
        ⟨0, eventually_map.mpr (Eventually.of_forall fun j ↦ by
          rw [RadialEllipticWeight.dirichletEnergy_def]
          exact integral_nonneg fun x ↦ wηL.energy_nonneg _)⟩
      have hlsc := dirichletEnergy_le_liminf_of_tendsto_toWeakSpace wηL hv_weak hbdd_ηL_up
      have hlim_le : liminf (fun j ↦ wηL.dirichletEnergy (u0 (ns j))) atTop ≤
          (1 + δ) ^ ((p - 2) / 2) * liminf seqE atTop +
            (1 / 2 : ℝ) * (η ^ 2 / δ) * (η ^ 2 * (1 + δ⁻¹)) ^ ((p - 2) / 2) *
              m.real (B : Set E) := by
        let faff : ℝ → ℝ := fun t ↦ (1 + δ) ^ ((p - 2) / 2) * t +
          (1 / 2 : ℝ) * (η ^ 2 / δ) * (η ^ 2 * (1 + δ⁻¹)) ^ ((p - 2) / 2) * m.real (B : Set E)
        have hmono : Monotone faff := fun a b hab ↦ by dsimp [faff]; gcongr
        have hcont : Continuous faff :=
          (continuous_const.mul continuous_id).add continuous_const
        have hbdd_faff : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ faff (seqE j)) :=
          ⟨faff E_bd, eventually_map.mpr (Eventually.of_forall fun j ↦ hmono (hu0_en_bd (ns j)))⟩
        have hstep := liminf_le_liminf hev_le hbdd_ηL_lo hbdd_faff.isCoboundedUnder_ge
        have hmul_lim : liminf (fun j ↦ faff (seqE j)) atTop = faff (liminf seqE atTop) :=
          (hmono.map_liminf_of_continuousAt seqE hcont.continuousAt
            hbdd_up.isCoboundedUnder_ge hbdd_lo).symm
        exact hstep.trans_eq hmul_lim
      exact h1.trans (hlsc.trans hlim_le)
    let tseq : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
    have ht0 : Tendsto tseq atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hδ_only : ∀ δ > 0,
        ∫ x in (B : Set E), ((1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2,
            (s / (1 + L⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)) ∂m ≤
          (1 + δ) ^ ((p - 2) / 2) * liminf seqE atTop := fun δ hδ ↦ by
      have ht_sq : Tendsto (fun k ↦ (tseq k) ^ 2) atTop (𝓝 0) := by simpa using ht0.pow 2
      have ht_err : Tendsto (fun k ↦ (1 / 2 : ℝ) * ((tseq k) ^ 2 / δ) *
          ((tseq k) ^ 2 * (1 + δ⁻¹)) ^ ((p - 2) / 2) * m.real (B : Set E)) atTop (𝓝 0) := by
        have h2 := ((((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (ht_sq.div_const δ)).mul
          ((ht_sq.mul (tendsto_const_nhds (x := 1 + δ⁻¹))).rpow_const (p := (p - 2) / 2)
            (Or.inr (by linarith)))).mul (tendsto_const_nhds (x := m.real (B : Set E))))
        simpa [zero_div, mul_zero, zero_mul] using h2
      have ht_rhs := (tendsto_const_nhds (x := (1 + δ) ^ ((p - 2) / 2) *
        liminf seqE atTop)).add ht_err
      rw [add_zero] at ht_rhs
      exact ge_of_tendsto ht_rhs (Eventually.of_forall fun k ↦
        hδη δ hδ (tseq k) (by dsimp [tseq]; positivity)
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])))
    have hδ_lim : Tendsto (fun k ↦ (1 + tseq k) ^ ((p - 2) / 2) * liminf seqE atTop) atTop
        (𝓝 (liminf seqE atTop)) := by
      have h1 := (((tendsto_const_nhds (x := (1 : ℝ))).add ht0).rpow_const (p := (p - 2) / 2)
        (Or.inr (by linarith))).mul (tendsto_const_nhds (x := liminf seqE atTop))
      simpa using h1
    exact ge_of_tendsto hδ_lim (Eventually.of_forall fun k ↦
      hδ_only (tseq k) (by dsimp [tseq]; positivity))
  let fL : ℕ → E → ℝ := fun k x ↦
    (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2,
      (s / (1 + ((k : ℝ) + 2)⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)
  have hfL_nonneg : ∀ k x, 0 ≤ fL k x := fun k x ↦
    mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (sq_nonneg _) fun s hs ↦ by
      have hden : 0 < 1 + ((k : ℝ) + 2)⁻¹ ^ 2 * s := by
        linarith [mul_nonneg (sq_nonneg ((k : ℝ) + 2)⁻¹) hs.1]
      exact Real.rpow_nonneg (div_nonneg hs.1 hden.le) _)
  have hfL_mono : ∀ x, Monotone (fun k ↦ fL k x) := fun x k₁ k₂ hk ↦ by
    dsimp [fL]
    gcongr
    have h1 : ((k₂ : ℝ) + 2)⁻¹ ^ 2 ≤ ((k₁ : ℝ) + 2)⁻¹ ^ 2 := by
      rw [inv_pow, inv_pow]
      refine inv_anti₀ (by positivity) ?_
      have : (k₁ : ℝ) + 2 ≤ (k₂ : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hk 2
      exact sq_le_sq' (by linarith) this
    refine intervalIntegral.integral_mono_on (sq_nonneg _) ?_ ?_ fun s hs ↦ ?_
    · apply ContinuousOn.intervalIntegrable_of_Icc (sq_nonneg _)
      exact (continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
          linarith [mul_nonneg (sq_nonneg ((k₁ : ℝ) + 2)⁻¹) hs.1]).rpow_const
        fun _ _ ↦ Or.inr (by linarith)
    · apply ContinuousOn.intervalIntegrable_of_Icc (sq_nonneg _)
      exact (continuousOn_id.div (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
        fun s hs ↦ by
          dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
          linarith [mul_nonneg (sq_nonneg ((k₂ : ℝ) + 2)⁻¹) hs.1]).rpow_const
        fun _ _ ↦ Or.inr (by linarith)
    · have hden2 : 0 < 1 + ((k₂ : ℝ) + 2)⁻¹ ^ 2 * s := by
        linarith [mul_nonneg (sq_nonneg ((k₂ : ℝ) + 2)⁻¹) hs.1]
      exact Real.rpow_le_rpow
        (div_nonneg hs.1 (by linarith [mul_nonneg (sq_nonneg ((k₁ : ℝ) + 2)⁻¹) hs.1]))
        (div_le_div_of_nonneg_left hs.1 hden2
          (by linarith [mul_le_mul_of_nonneg_right h1 hs.1])) (by linarith)
  have hfL_tendsto : ∀ x, Tendsto (fun k ↦ fL k x) atTop (𝓝 (‖W1p.gradient v x‖ ^ p / p)) := by
    intro x
    have hlim_int : Tendsto (fun k : ℕ ↦ ∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2,
          (s / (1 + ((k : ℝ) + 2)⁻¹ ^ 2 * s)) ^ ((p - 2) / 2)) atTop
        (𝓝 (∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2, s ^ ((p - 2) / 2))) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (bound := fun _ ↦ (‖W1p.gradient v x‖ ^ 2) ^ ((p - 2) / 2))
        (Eventually.of_forall fun k : ℕ ↦ ?_)
        (Eventually.of_forall fun k : ℕ ↦ Eventually.of_forall fun s hs ↦ ?_)
        intervalIntegrable_const (Eventually.of_forall fun s hs ↦ ?_)
      · exact ((continuousOn_id.div (continuousOn_const.add
            (continuousOn_const.mul continuousOn_id))
          fun s hs ↦ by
            rw [uIoc_of_le (sq_nonneg _)] at hs
            dsimp only [Pi.add_apply, Pi.mul_apply, id_eq]
            linarith [mul_nonneg (sq_nonneg ((k : ℝ) + 2)⁻¹) hs.1.le]).rpow_const
          fun _ _ ↦ Or.inr (by linarith)).aestronglyMeasurable measurableSet_uIoc
      · rw [uIoc_of_le (sq_nonneg _)] at hs
        have hden : 1 ≤ 1 + ((k : ℝ) + 2)⁻¹ ^ 2 * s := by
          linarith [mul_nonneg (sq_nonneg ((k : ℝ) + 2)⁻¹) hs.1.le]
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (div_nonneg hs.1.le (by linarith)) _)]
        exact Real.rpow_le_rpow (div_nonneg hs.1.le (by linarith))
          ((div_le_self hs.1.le hden).trans hs.2) (by linarith)
      · rw [uIoc_of_le (sq_nonneg _)] at hs
        have h0 : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹ ^ 2) atTop (𝓝 0) := by
          simpa using (tendsto_inv_atTop_zero.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))).pow 2
        have h1 := ((tendsto_const_nhds (x := s)).div
          ((tendsto_const_nhds (x := (1 : ℝ))).add (h0.mul (tendsto_const_nhds (x := s))))
          (by norm_num)).rpow_const (p := (p - 2) / 2) (Or.inr (by linarith))
        simpa using h1
    have heval : (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2, s ^ ((p - 2) / 2) =
        ‖W1p.gradient v x‖ ^ p / p := by
      have hftc : ∫ s in (0 : ℝ)..‖W1p.gradient v x‖ ^ 2, s ^ ((p - 2) / 2) =
          (‖W1p.gradient v x‖ ^ 2) ^ (p / 2) / (p / 2) - (0 : ℝ) ^ (p / 2) / (p / 2) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ s ^ (p / 2) / (p / 2)) (fun s _ ↦ ?_)
          ((continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by linarith)).intervalIntegrable)
        have hd := (Real.hasDerivAt_rpow_const (x := s) (p := p / 2)
          (Or.inr (by linarith))).div_const (p / 2)
        have hsimpl : (p / 2) * s ^ (p / 2 - 1) / (p / 2) = s ^ ((p - 2) / 2) := by
          rw [mul_div_cancel_left₀ _ (by linarith), show p / 2 - 1 = (p - 2) / 2 by ring]
        rwa [hsimpl] at hd
      rw [hftc, Real.zero_rpow (by linarith), zero_div, sub_zero,
        ← Real.rpow_natCast ‖W1p.gradient v x‖ 2, ← Real.rpow_mul (norm_nonneg _),
        show (2 : ℕ) * (p / 2) = p by norm_num; ring]
      field_simp [hp_pos.ne']
    rw [← heval]
    exact (tendsto_const_nhds (x := (1 / 2 : ℝ))).mul hlim_int
  have hsup : (fun x ↦ ENNReal.ofReal (‖W1p.gradient v x‖ ^ p / p)) =
      fun x ↦ ⨆ k : ℕ, ENNReal.ofReal (fL k x) := funext fun x ↦ by
    have ht := (ENNReal.continuous_ofReal.tendsto _).comp (hfL_tendsto x)
    have hmono_e : Monotone (fun k ↦ ENNReal.ofReal (fL k x)) := fun a b hab ↦
      ENNReal.ofReal_le_ofReal (hfL_mono x hab)
    exact tendsto_nhds_unique ht (tendsto_atTop_iSup hmono_e)
  have hfL_aesm : ∀ k, AEStronglyMeasurable (fL k) (m.restrict (B : Set E)) := fun k ↦
    (continuous_truncatedEnergy (L := (k : ℝ) + 2) hp).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable (W1p.gradient v))
  have hfL_meas : ∀ k, AEMeasurable (fun x ↦ ENNReal.ofReal (fL k x))
      (m.restrict (B : Set E)) := fun k ↦
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable (hfL_aesm k).aemeasurable
  rw [hsup, lintegral_iSup' hfL_meas
    (Eventually.of_forall fun x a b hab ↦ ENNReal.ofReal_le_ofReal (hfL_mono x hab))]
  refine iSup_le fun k ↦ ?_
  have hLk : (1 : ℝ) < (k : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hm_int : Integrable (fL k) (m.restrict (B : Set E)) := by
    let w1 := superquadWeight hp one_pos le_rfl hLk
    refine (w1.integrable_energy_gradient v).mono' (hfL_aesm k) (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (hfL_nonneg k x)]
    exact superquadWeight_energy_ge_truncated hp one_pos le_rfl hLk _
  rw [← ofReal_integral_eq_lintegral_ofReal hm_int (Eventually.of_forall (hfL_nonneg k))]
  exact ENNReal.ofReal_le_ofReal (hL_bound ((k : ℝ) + 2) hLk)

private lemma superquad_approx_generic {p : ℝ} (hp : 2 ≤ p) [Fact (1 ≤ ENNReal.ofReal p)]
    {x₀ : E} {r C2 Cp : ℝ} (hr : 0 < r) (hC2 : 0 ≤ C2)
    [IsFiniteMeasure (m.restrict ((⟨ball x₀ r, isOpen_ball⟩ : Opens E) : Set E))]
    (hP2 : SupportsPPoincare m ⟨ball x₀ r, isOpen_ball⟩ 2 C2)
    (hPp : SupportsPPoincare m ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p) Cp)
    (φ : 𝓓((⊤ : Opens E), ℝ))
    {h : W1p m ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hh : IsWeakPLaplaceDirichletSol
      (W1p.restrictL (U := ⟨ball x₀ r, isOpen_ball⟩) le_top
        (W1p.ofTestFunctionₗ m ⊤ (ENNReal.ofReal p) φ)) 0 h) :
    ∃ (ε K : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1) (hK : ∀ k, 1 < K k)
      (hSeq : ℕ → W1p m ⟨ball x₀ r, isOpen_ball⟩ 2),
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto K atTop atTop ∧
      (∀ k, (superquadWeight hp (hε k) (hε1 k) (hK k)).IsWeakSol (hSeq k)) ∧
      (∀ G : E → E, AEStronglyMeasurable G (m.restrict (ball x₀ r)) →
        (∃ C, ∀ᵐ x ∂m.restrict (ball x₀ r), ‖G x‖ ≤ C) →
        Tendsto (fun k ↦ ∫ x in ball x₀ r, ⟪W1p.gradient (hSeq k) x, G x⟫_ℝ ∂m) atTop
          (𝓝 (∫ x in ball x₀ r, ⟪W1p.gradient h x, G x⟫_ℝ ∂m))) ∧
      Tendsto (fun k ↦ (superquadWeight hp (hε k) (hε1 k) (hK k)).dirichletEnergy (hSeq k))
        atTop (𝓝 (pDirichletEnergy h)) := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  let B : Opens E := ⟨ball x₀ r, isOpen_ball⟩
  have h2q : (2 : ℝ≥0∞) ≤ q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hp
  have hq1 : 1 < q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_pos : 0 < p := by linarith
  let g_p : W1p m B q := W1p.restrictL (U := B) le_top (W1p.ofTestFunctionₗ m ⊤ q φ)
  let g_2 : W1p m B 2 := W1p.restrictL (U := B) le_top (W1p.ofTestFunctionₗ m ⊤ 2 φ)
  let h_2 : W1p m B 2 := W1p.ofExponentLE h2q h
  have hh2_bdry : h_2 - g_2 ∈ w1p0Submodule m B 2 := by
    have h1 := W1p.ofExponentLE_mem_w1p0Submodule h2q hh.sub_mem
    rw [← W1p.ofExponentLEL_apply, map_sub, W1p.ofExponentLEL_apply, W1p.ofExponentLEL_apply,
      ofExponentLE_restrictL_ofTestFunctionₗ_top] at h1
    exact h1
  let ε0 : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  let K0 : ℕ → ℝ := fun k ↦ (k : ℝ) + 2
  have hε0 : ∀ k, 0 < ε0 k := fun k ↦ by dsimp [ε0]; positivity
  have hε01 : ∀ k, ε0 k ≤ 1 := fun k ↦ by
    dsimp [ε0]; exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hK0 : ∀ k, 1 < K0 k := fun k ↦ by dsimp [K0]; linarith [Nat.cast_nonneg (α := ℝ) k]
  let w0 : ℕ → RadialEllipticWeight := fun k ↦ superquadWeight hp (hε0 k) (hε01 k) (hK0 k)
  have hsol_ex : ∀ k, ∃ hk : W1p m B 2,
      hk - g_2 ∈ w1p0Submodule m B 2 ∧ (w0 k).IsWeakSol hk ∧
      ∀ v : W1p m B 2, v - g_2 ∈ w1p0Submodule m B 2 →
        (w0 k).dirichletEnergy hk ≤ (w0 k).dirichletEnergy v := fun k ↦
    ((w0 k).existsUnique_dirichletMin hP2 g_2).exists
  choose u0 hu0_bdry hu0_sol hu0_min using hsol_ex
  obtain ⟨htop_lim, hint_top⟩ := superquad_top_energy_lim hp h
  have hu0_en_le : ∀ k, (w0 k).dirichletEnergy (u0 k) ≤
      ∫ x in (B : Set E), ((ε0 k) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2) / p ∂m := fun k ↦ by
    refine (hu0_min k h_2 hh2_bdry).trans ?_
    rw [RadialEllipticWeight.dirichletEnergy_def]
    refine integral_mono ((w0 k).integrable_energy_gradient h_2) (hint_top k) fun x ↦ ?_
    dsimp only [h_2]
    rw [W1p.coeFn_gradient_ofExponentLE]
    exact superquadWeight_energy_le hp (hε0 k) (hε01 k) (hK0 k) (W1p.gradient h x)
  obtain ⟨E_max, hE_max⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ htop_lim)
  have hu0_en_bd : ∀ k, (w0 k).dirichletEnergy (u0 k) ≤ max E_max 0 := fun k ↦ by
    have hk : ∫ x in (B : Set E), ((ε0 k) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2) / p ∂m ≤
        E_max := (le_abs_self _).trans (by
      have := hE_max _ ⟨k, rfl⟩
      rwa [Real.norm_eq_abs] at this)
    exact (hu0_en_le k).trans (hk.trans (le_max_left _ _))
  have hu0_bdd : Bornology.IsBounded (range u0) := by
    rw [isBounded_iff_forall_norm_le]
    let Cg : ℝ := Real.sqrt (4 * m.real (B : Set E) +
      (8 / 3 : ℝ) * (2 : ℝ) ^ ((p - 2) / 2) * max E_max 0)
    refine ⟨(1 + C2) * (Cg + ‖W1p.gradient g_2‖) + ‖g_2‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hg_sq : ‖W1p.gradient (u0 k)‖ ^ 2 ≤ Cg ^ 2 := by
      rw [Real.sq_sqrt (by positivity), ← W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
      have h1 : ∫ x in (B : Set E), ‖W1p.gradient (u0 k) x‖ ^ 2 ∂m ≤
          ∫ x in (B : Set E), (4 + (8 / 3 : ℝ) * (2 : ℝ) ^ ((p - 2) / 2) *
            (w0 k).energy (W1p.gradient (u0 k) x)) ∂m :=
        integral_mono (Lp.memLp (W1p.gradient (u0 k))).norm.integrable_sq
          ((integrable_const (4 : ℝ)).add
            (((w0 k).integrable_energy_gradient (u0 k)).const_mul _))
          (fun x ↦ superquadWeight_norm_sq_le_energy hp (hε0 k) (hε01 k) (hK0 k) _)
      rw [integral_add (integrable_const (4 : ℝ))
          (((w0 k).integrable_energy_gradient (u0 k)).const_mul _),
        setIntegral_const, smul_eq_mul, mul_comm _ (4 : ℝ), integral_const_mul,
        ← RadialEllipticWeight.dirichletEnergy_def] at h1
      exact h1.trans (by gcongr; exact hu0_en_bd k)
    have hg_le : ‖W1p.gradient (u0 k)‖ ≤ Cg :=
      (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp hg_sq
    have hdiff := hP2.norm_le_one_add_mul_norm_gradient (hu0_bdry k)
    have hdg : ‖W1p.gradient (u0 k - g_2)‖ ≤ Cg + ‖W1p.gradient g_2‖ := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add hg_le le_rfl)
    have hC2_nonneg : 0 ≤ 1 + C2 := by linarith
    calc ‖u0 k‖ = ‖(u0 k - g_2) + g_2‖ := by rw [sub_add_cancel]
      _ ≤ ‖u0 k - g_2‖ + ‖g_2‖ := norm_add_le _ _
      _ ≤ (1 + C2) * ‖W1p.gradient (u0 k - g_2)‖ + ‖g_2‖ := add_le_add hdiff le_rfl
      _ ≤ (1 + C2) * (Cg + ‖W1p.gradient g_2‖) + ‖g_2‖ := by gcongr
  have hrefl2 : Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p m B 2)) :=
    W1p.surjective_inclusionInDoubleDual (p := 2) (by norm_num) (by norm_num)
  obtain ⟨v, ns, hns_mono, hv_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hrefl2 hu0_bdd) (fun k ↦ mem_range_self k)
  have hv_bdry2 : v - g_2 ∈ w1p0Submodule m B 2 :=
    (convex_affineDirichletSet g_2).mem_of_tendsto_weak (isClosed_affineDirichletSet g_2)
      (fun j ↦ hu0_bdry (ns j)) hv_weak
  obtain ⟨Mφ, hMφ⟩ := φ.hasCompactSupport.exists_bound_of_continuous φ.contDiff.continuous
  have hMφ0 : 0 ≤ max Mφ 0 := le_max_right _ _
  have hg2_abs : ∀ᵐ x ∂m.restrict (B : Set E), |W1p.value g_2 x| ≤ max Mφ 0 := by
    filter_upwards [W1p.value_restrictL_ofTestFunctionₗ_ae (U := B) (p := 2) le_top φ] with x hx
    rw [hx]
    exact (by simpa [Real.norm_eq_abs] using hMφ x : |(φ : E → ℝ) x| ≤ Mφ).trans (le_max_left _ _)
  have hv_abs : ∀ᵐ x ∂m.restrict (B : Set E), |W1p.value v x| ≤ max Mφ 0 :=
    ae_abs_value_le_of_tendsto_toWeakSpace
      (fun j ↦ (w0 (ns j)).ae_abs_le_of_isWeakSol hP2 (hu0_sol (ns j)) (hu0_bdry (ns j))
        hMφ0 hg2_abs) hv_weak
  have hK0_top : Tendsto K0 atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
  have hlintegral_le := superquad_liminf_lintegral_le hp hε0 hε01 hK0 hK0_top hns_mono hv_weak
    hu0_en_bd
  have hbdd_lo : IsBoundedUnder (· ≥ ·) atTop
      (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun j ↦ by
      rw [RadialEllipticWeight.dirichletEnergy_def]
      exact integral_nonneg fun x ↦ (w0 (ns j)).energy_nonneg _)⟩
  have hbdd_up : IsBoundedUnder (· ≤ ·) atTop
      (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) :=
    ⟨max E_max 0, eventually_map.mpr (Eventually.of_forall fun j ↦ hu0_en_bd (ns j))⟩
  have hliminf_le_h : liminf (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop ≤
      pDirichletEnergy h := by
    have hsub_lim : Tendsto (fun j ↦ ∫ x in (B : Set E),
        ((ε0 (ns j)) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2) / p ∂m) atTop
        (𝓝 (pDirichletEnergy h)) := htop_lim.comp hns_mono.tendsto_atTop
    have := liminf_le_liminf (Eventually.of_forall fun j ↦ hu0_en_le (ns j)) hbdd_lo
      hsub_lim.isBoundedUnder_le.isCoboundedUnder_ge
    rwa [hsub_lim.liminf_eq] at this
  have hliminf_nonneg : 0 ≤ liminf (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop :=
    le_liminf_of_le hbdd_up.isCoboundedUnder_ge (Eventually.of_forall fun j ↦ by
      rw [RadialEllipticWeight.dirichletEnergy_def]
      exact integral_nonneg fun x ↦ (w0 (ns j)).energy_nonneg _)
  have hv_val_p : MemLp (W1p.value v : E → ℝ) q (m.restrict (B : Set E)) :=
    (memLp_const (max Mφ 0)).mono' (Lp.aestronglyMeasurable (W1p.value v))
      (hv_abs.mono fun x hx ↦ by simpa [Real.norm_eq_abs] using hx)
  have hv_grad_p : MemLp (W1p.gradient v : E → E) q (m.restrict (B : Set E)) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top hq0 hq_top
      (Lp.aestronglyMeasurable (W1p.gradient v)), ENNReal.toReal_ofReal hp_pos.le]
    have heq : (fun x ↦ ‖W1p.gradient v x‖ₑ ^ p) =
        fun x ↦ ENNReal.ofReal p * ENNReal.ofReal (‖W1p.gradient v x‖ ^ p / p) :=
      funext fun x ↦ by
        rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp_pos.le,
          ← ENNReal.ofReal_mul hp_pos.le, mul_div_cancel₀ _ hp_pos.ne']
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hlintegral_le.trans_lt ENNReal.ofReal_lt_top)
  have hwd_vp : HasWeakFDerivOn m B (hv_val_p.toLp _)
      (fun x ↦ innerSL ℝ (hv_grad_p.toLp _ x)) :=
    ((W1p.hasWeakFDerivOn v).congr_ae hv_val_p.coeFn_toLp.symm).congr_ae_deriv
      (hv_grad_p.coeFn_toLp.symm.mono fun x hx ↦ by dsimp only; rw [hx])
  let v_p : W1p m B q := W1p.mk (hv_val_p.toLp _) (hv_grad_p.toLp _) hwd_vp
  have hv_p_bdry : v_p - g_p ∈ w1p0Submodule m B q := by
    refine W1p.mem_w1p0Submodule_ball_of_mem_w1p0Submodule_two hq_top hr hv_bdry2 ?_
    filter_upwards [W1p.value_sub_ae v_p g_p, W1p.value_sub_ae v g_2,
      W1p.value_mk (hv_val_p.toLp _) (hv_grad_p.toLp _) hwd_vp ▸ hv_val_p.coeFn_toLp,
      W1p.value_restrictL_ofTestFunctionₗ_ae (U := B) (p := q) le_top φ,
      W1p.value_restrictL_ofTestFunctionₗ_ae (U := B) (p := 2) le_top φ] with x h1 h2 h3 h4 h5
    rw [h1, h2, Pi.sub_apply, Pi.sub_apply, h3, h4, h5]
  have hv_p_en_le : pDirichletEnergy v_p ≤
      liminf (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop := by
    rw [pDirichletEnergy_eq_integral hq_top, ENNReal.toReal_ofReal hp_pos.le]
    have hint_vp : Integrable (fun x ↦ ‖W1p.gradient v x‖ ^ p / p) (m.restrict (B : Set E)) :=
      ((hv_grad_p.integrable_norm_rpow hq0 hq_top).congr
        (Eventually.of_forall fun _ ↦ by rw [ENNReal.toReal_ofReal hp_pos.le])).div_const p
    have heq_int : (∫ x in (B : Set E), ‖W1p.gradient v_p x‖ ^ p ∂m) / p =
        ∫ x in (B : Set E), ‖W1p.gradient v x‖ ^ p / p ∂m := by
      rw [← integral_div]
      refine integral_congr_ae ?_
      filter_upwards [W1p.gradient_mk (hv_val_p.toLp _) (hv_grad_p.toLp _) hwd_vp ▸
        hv_grad_p.coeFn_toLp] with x hx
      rw [hx]
    rw [heq_int]
    have hof := ofReal_integral_eq_lintegral_ofReal hint_vp
      (Eventually.of_forall fun x ↦ by positivity)
    exact (ENNReal.ofReal_le_ofReal_iff hliminf_nonneg).mp (hof.symm ▸ hlintegral_le)
  have hvp_eq_h : v_p = h := by
    have hmin_h := (isWeakPLaplaceDirichletSol_iff_forall_le hq1 hq_top).mp hh
    have hmin_vp : IsWeakPLaplaceDirichletSol g_p 0 v_p := by
      refine (isWeakPLaplaceDirichletSol_iff_forall_le hq1 hq_top).mpr ⟨hv_p_bdry, fun w hw ↦ ?_⟩
      simp only [pDirichletAction_def, zero_apply, sub_zero]
      have h1 := hmin_h.2 w hw
      simp only [pDirichletAction_def, zero_apply, sub_zero] at h1
      exact (hv_p_en_le.trans hliminf_le_h).trans h1
    exact (existsUnique_isWeakPLaplaceDirichletSol hq1 hq_top hPp g_p 0).unique hmin_vp hh
  have hv_eq_h2 : v = h_2 := by
    apply W1p.ext_value; apply Lp.ext
    dsimp only [h_2]
    rw [W1p.coeFn_value_ofExponentLE, ← hvp_eq_h]
    filter_upwards [W1p.value_mk (hv_val_p.toLp _) (hv_grad_p.toLp _) hwd_vp ▸
      hv_val_p.coeFn_toLp] with x hx
    exact hx.symm
  have hen_lim : Tendsto (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop
      (𝓝 (pDirichletEnergy h)) := by
    have hlimsup_le : limsup (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop ≤
        pDirichletEnergy h := by
      have hsub_lim : Tendsto (fun j ↦ ∫ x in (B : Set E),
          ((ε0 (ns j)) ^ 2 + ‖W1p.gradient h x‖ ^ 2) ^ (p / 2) / p ∂m) atTop
          (𝓝 (pDirichletEnergy h)) := htop_lim.comp hns_mono.tendsto_atTop
      have := limsup_le_limsup (Eventually.of_forall fun j ↦ hu0_en_le (ns j))
        hbdd_lo.isCoboundedUnder_le hsub_lim.isBoundedUnder_le
      rwa [hsub_lim.limsup_eq] at this
    exact tendsto_of_le_liminf_of_limsup_le (hvp_eq_h ▸ hv_p_en_le) hlimsup_le hbdd_up hbdd_lo
  refine ⟨fun j ↦ ε0 (ns j), fun j ↦ K0 (ns j), fun j ↦ hε0 (ns j), fun j ↦ hε01 (ns j),
    fun j ↦ hK0 (ns j), fun j ↦ u0 (ns j),
    (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
      hns_mono.tendsto_atTop,
    hK0_top.comp hns_mono.tendsto_atTop, fun j ↦ hu0_sol (ns j), ?_, hen_lim⟩
  intro G hGm ⟨C, hGC⟩
  have hgweak : Tendsto (fun j ↦ toWeakSpace ℝ _ (W1p.gradient (u0 (ns j)))) atTop
      (𝓝 (toWeakSpace ℝ _ (W1p.gradient h_2))) := by
    rw [← hv_eq_h2]
    exact (W1p.gradient (mu := m) (Omega := B) (p := 2)).tendsto_toWeakSpace_comp hv_weak
  have ht := tendsto_integral_inner_of_tendsto_toWeakSpace_Lp (q := 2) (by norm_num) (by norm_num)
    hgweak hGm hGC
  have heq_rhs : ∫ x in (B : Set E), ⟪W1p.gradient h_2 x, G x⟫_ℝ ∂m =
      ∫ x in (B : Set E), ⟪W1p.gradient h x, G x⟫_ℝ ∂m := by
    dsimp only [h_2]; rw [W1p.coeFn_gradient_ofExponentLE]
  rwa [heq_rhs] at ht

end SuperquadGeneric

section SubquadGeneric

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E] {m : Measure E} [m.IsAddHaarMeasure]

private lemma subquad_comp_energy_lim {B : Opens E} [IsFiniteMeasure (m.restrict (B : Set E))]
    {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2) [Fact (1 ≤ ENNReal.ofReal p)]
    (φ : 𝓓((⊤ : Opens E), ℝ)) (ψ : 𝓓(B, ℝ)) :
    let q : ℝ≥0∞ := ENNReal.ofReal p
    let ε0 : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
    let g_p : W1p m B q := W1p.restrictL (U := B) le_top (W1p.ofTestFunctionₗ m ⊤ q φ)
    let g_2 : W1p m B 2 := W1p.restrictL (U := B) le_top (W1p.ofTestFunctionₗ m ⊤ 2 φ)
    Tendsto (fun k ↦ (subquadWeight hp1 hp2 (by dsimp [ε0]; positivity : 0 < ε0 k)
        (by dsimp [ε0]; positivity : 0 < ε0 k)).dirichletEnergy
          (g_2 + W1p.ofTestFunctionₗ m B 2 ψ))
      atTop (𝓝 (pDirichletEnergy (g_p + W1p.ofTestFunctionₗ m B q ψ))) := by
  intro q ε0 g_p g_2
  have hq2 : q ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hp2
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  have hq0 : q ≠ 0 := (ENNReal.ofReal_pos.mpr hp_pos).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hε0 : ∀ k, 0 < ε0 k := fun k ↦ by dsimp [ε0]; positivity
  have hε0_lim : Tendsto ε0 atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let w0 : ℕ → RadialEllipticWeight := fun k ↦ subquadWeight hp1 hp2 (hε0 k) (hε0 k)
  let v2 : W1p m B 2 := g_2 + W1p.ofTestFunctionₗ m B 2 ψ
  let vp : W1p m B q := g_p + W1p.ofTestFunctionₗ m B q ψ
  have hv_eq : W1p.ofExponentLE hq2 v2 = vp := by
    dsimp only [v2, vp, g_2, g_p]
    rw [W1p.ofExponentLE_add, ofExponentLE_restrictL_ofTestFunctionₗ_top,
      W1p.ofExponentLE_ofTestFunctionₗ]
  have hgrad_eq : (W1p.gradient v2 : E → E) =ᵐ[m.restrict (B : Set E)] (W1p.gradient vp : E → E) :=
    Filter.EventuallyEq.of_eq (by rw [← hv_eq, W1p.coeFn_gradient_ofExponentLE])
  have hgp : Integrable (fun x ↦ ‖W1p.gradient vp x‖ ^ p) (m.restrict (B : Set E)) := by
    simpa only [q, ENNReal.toReal_ofReal hp_pos.le] using
      (Lp.memLp (W1p.gradient vp)).integrable_norm_rpow hq0 hq_top
  have hmeas : ∀ k, AEStronglyMeasurable
      (fun x ↦ ((ε0 k) ^ 2 + ‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) / p) (m.restrict (B : Set E)) :=
    fun k ↦ (continuous_id.div_const p).comp_aestronglyMeasurable
      ((aestronglyMeasurable_const.add
        (((Lp.aestronglyMeasurable (W1p.gradient vp)).norm).pow 2)).aemeasurable.pow_const
          (p / 2)).aestronglyMeasurable
  have hpt_bd : ∀ k x, ((ε0 k) ^ 2 + ‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) ≤
      (ε0 k) ^ p + ‖W1p.gradient vp x‖ ^ p := fun k x ↦ by
    have h1 := Real.rpow_add_le_add_rpow (sq_nonneg (ε0 k)) (sq_nonneg ‖W1p.gradient vp x‖)
      (by positivity : 0 ≤ p / 2) (by linarith : p / 2 ≤ 1)
    have ha : ((ε0 k) ^ 2) ^ (p / 2) = (ε0 k) ^ p := by
      rw [← Real.rpow_natCast (ε0 k) 2, ← Real.rpow_mul (hε0 k).le]; congr 1; norm_num; ring
    have hb : (‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) = ‖W1p.gradient vp x‖ ^ p := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; norm_num; ring
    rwa [ha, hb] at h1
  have heq_k : ∀ k, (w0 k).dirichletEnergy v2 =
      (∫ x in (B : Set E), ((ε0 k) ^ 2 + ‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) / p ∂m) -
        (ε0 k) ^ p / p * m.real (B : Set E) + (ε0 k / 2) * ‖W1p.gradient v2‖ ^ 2 := fun k ↦ by
    rw [RadialEllipticWeight.dirichletEnergy_def]
    have hsub : ∀ᵐ x ∂m.restrict (B : Set E),
        (w0 k).energy (W1p.gradient v2 x) =
          ((ε0 k) ^ 2 + ‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) / p - (ε0 k) ^ p / p +
            (ε0 k / 2) * ‖W1p.gradient v2 x‖ ^ 2 :=
      hgrad_eq.mono fun x hx ↦ by
        rw [subquadWeight_energy_eq hp1 hp2 (hε0 k) (hε0 k), hx]; ring
    have hint1 : Integrable (fun x ↦ ((ε0 k) ^ 2 + ‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) / p)
        (m.restrict (B : Set E)) :=
      (((integrable_const ((ε0 k) ^ p)).add hgp).div_const p).mono' (hmeas k)
        (Eventually.of_forall fun x ↦ by
          rw [Real.norm_of_nonneg (by positivity)]
          exact div_le_div_of_nonneg_right (hpt_bd k x) hp_pos.le)
    have hint2 : Integrable (fun _ : E ↦ (ε0 k) ^ p / p) (m.restrict (B : Set E)) :=
      integrable_const _
    have hint12 : Integrable (fun x ↦ ((ε0 k) ^ 2 + ‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) / p -
        (ε0 k) ^ p / p) (m.restrict (B : Set E)) := hint1.sub hint2
    have hint3 : Integrable (fun x ↦ (ε0 k / 2) * ‖W1p.gradient v2 x‖ ^ 2)
        (m.restrict (B : Set E)) :=
      (Lp.memLp (W1p.gradient v2)).norm.integrable_sq.const_mul _
    rw [integral_congr_ae hsub, integral_add hint12 hint3, integral_sub hint1 hint2,
      setIntegral_const, smul_eq_mul, mul_comm (m.real (B : Set E)), integral_const_mul,
      W1p.integral_norm_gradient_sq_eq_norm_gradient_sq]
  have hfn_eq : (fun k ↦ (w0 k).dirichletEnergy v2) = fun k ↦
      (∫ x in (B : Set E), ((ε0 k) ^ 2 + ‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) / p ∂m) -
        (ε0 k) ^ p / p * m.real (B : Set E) + (ε0 k / 2) * ‖W1p.gradient v2‖ ^ 2 :=
    funext heq_k
  rw [hfn_eq]
  have ht1 : Tendsto (fun k ↦ ∫ x in (B : Set E),
      ((ε0 k) ^ 2 + ‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) / p ∂m) atTop (𝓝 (pDirichletEnergy vp)) := by
    have hdom : Integrable (fun x ↦ (1 + ‖W1p.gradient vp x‖ ^ p) / p) (m.restrict (B : Set E)) :=
      ((integrable_const (1 : ℝ)).add hgp).div_const p
    rw [pDirichletEnergy_eq_integral hq_top, ← integral_div, ENNReal.toReal_ofReal hp_pos.le]
    refine tendsto_integral_of_dominated_convergence (fun x ↦ (1 + ‖W1p.gradient vp x‖ ^ p) / p)
      hmeas hdom (fun k ↦ Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (by positivity)]
        refine div_le_div_of_nonneg_right ?_ hp_pos.le
        have hεp1 : (ε0 k) ^ p ≤ 1 :=
          Real.rpow_le_one (hε0 k).le
            (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp_pos.le
        linarith [hpt_bd k x])
      (Eventually.of_forall fun x ↦ ?_)
    have h1 := (((hε0_lim.pow 2).add (tendsto_const_nhds (x := ‖W1p.gradient vp x‖ ^ 2))).rpow_const
      (p := p / 2) (Or.inr (by positivity))).div_const p
    have hpow : ((0 : ℝ) ^ 2 + ‖W1p.gradient vp x‖ ^ 2) ^ (p / 2) / p =
        ‖W1p.gradient vp x‖ ^ p / p := by
      rw [zero_pow two_ne_zero, zero_add, ← Real.rpow_natCast ‖W1p.gradient vp x‖ 2,
        ← Real.rpow_mul (norm_nonneg _), show (2 : ℕ) * (p / 2) = p by norm_num; ring]
    rwa [hpow] at h1
  have ht2 : Tendsto (fun k ↦ (ε0 k) ^ p / p * m.real (B : Set E)) atTop (𝓝 0) := by
    have h1 := ((hε0_lim.rpow_const (p := p) (Or.inr hp_pos.le)).div_const p).mul
      (tendsto_const_nhds (x := m.real (B : Set E)))
    simpa [Real.zero_rpow hp_pos.ne'] using h1
  have ht3 : Tendsto (fun k ↦ (ε0 k / 2) * ‖W1p.gradient v2‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hε0_lim.div_const 2).mul (tendsto_const_nhds (x := ‖W1p.gradient v2‖ ^ 2))
  simpa using (ht1.sub ht2).add ht3

private lemma subquad_approx_generic {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] {B : Opens E} [IsFiniteMeasure (m.restrict (B : Set E))]
    {C2 Cp : ℝ} (hCp : 0 ≤ Cp) (hP2 : SupportsPPoincare m B 2 C2)
    (hPp : SupportsPPoincare m B (ENNReal.ofReal p) Cp)
    (φ : 𝓓((⊤ : Opens E), ℝ))
    {h : W1p m B (ENNReal.ofReal p)}
    (hh : IsWeakPLaplaceDirichletSol
      (W1p.restrictL (U := B) le_top (W1p.ofTestFunctionₗ m ⊤ (ENNReal.ofReal p) φ)) 0 h) :
    ∃ (ε δ : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hδ : ∀ k, 0 < δ k) (hSeq : ℕ → W1p m B 2),
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ k, (subquadWeight hp1 hp2 (hε k) (hδ k)).IsWeakSol (hSeq k)) ∧
      (∀ G : E → E, AEStronglyMeasurable G (m.restrict (B : Set E)) →
        (∃ C, ∀ᵐ x ∂m.restrict (B : Set E), ‖G x‖ ≤ C) →
        Tendsto (fun k ↦ ∫ x in (B : Set E), ⟪W1p.gradient (hSeq k) x, G x⟫_ℝ ∂m) atTop
          (𝓝 (∫ x in (B : Set E), ⟪W1p.gradient h x, G x⟫_ℝ ∂m))) ∧
      Tendsto (fun k ↦ (subquadWeight hp1 hp2 (hε k) (hδ k)).dirichletEnergy (hSeq k))
        atTop (𝓝 (pDirichletEnergy h)) := by
  let q : ℝ≥0∞ := ENNReal.ofReal p
  have hq2 : q ≤ 2 := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]; exact ENNReal.ofReal_le_ofReal hp2
  have hq1 : 1 < q := by
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp]
    exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hp1)).mpr hp1
  have hq0 : q ≠ 0 := (zero_lt_one.trans hq1).ne'
  have hq_top : q ≠ ∞ := ENNReal.ofReal_ne_top
  have hp_pos : 0 < p := zero_lt_one.trans hp1
  let g_p : W1p m B q := W1p.restrictL (U := B) le_top (W1p.ofTestFunctionₗ m ⊤ q φ)
  let g_2 : W1p m B 2 := W1p.restrictL (U := B) le_top (W1p.ofTestFunctionₗ m ⊤ 2 φ)
  let ε0 : ℕ → ℝ := fun k ↦ ((k : ℝ) + 2)⁻¹
  have hε0 : ∀ k, 0 < ε0 k := fun k ↦ by dsimp [ε0]; positivity
  have hε0_lim : Tendsto ε0 atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  let w0 : ℕ → RadialEllipticWeight := fun k ↦ subquadWeight hp1 hp2 (hε0 k) (hε0 k)
  have hsol_ex : ∀ k, ∃ hk : W1p m B 2,
      hk - g_2 ∈ w1p0Submodule m B 2 ∧ (w0 k).IsWeakSol hk ∧
      ∀ v : W1p m B 2, v - g_2 ∈ w1p0Submodule m B 2 →
        (w0 k).dirichletEnergy hk ≤ (w0 k).dirichletEnergy v := fun k ↦
    ((w0 k).existsUnique_dirichletMin hP2 g_2).exists
  choose u0 hu0_bdry hu0_sol hu0_min using hsol_ex
  have hcomp_lim : ∀ ψ : 𝓓(B, ℝ),
      Tendsto (fun k ↦ (w0 k).dirichletEnergy (g_2 + W1p.ofTestFunctionₗ m B 2 ψ))
        atTop (𝓝 (pDirichletEnergy (g_p + W1p.ofTestFunctionₗ m B q ψ))) :=
    fun ψ ↦ subquad_comp_energy_lim hp1 hp2 φ ψ
  have hu0_en_le_ψ : ∀ (ψ : 𝓓(B, ℝ)) (k : ℕ),
      (w0 k).dirichletEnergy (u0 k) ≤
        (w0 k).dirichletEnergy (g_2 + W1p.ofTestFunctionₗ m B 2 ψ) := fun ψ k ↦
    hu0_min k _ (by
      rw [add_sub_cancel_left]
      exact W1p.ofTestFunctionₗ_mem_w1p0Submodule ψ)
  have hg2_lim := hcomp_lim 0
  obtain ⟨E_max, hE_max⟩ := isBounded_iff_forall_norm_le.mp (isBounded_range_of_tendsto _ hg2_lim)
  have hu0_en_bd : ∀ k, (w0 k).dirichletEnergy (u0 k) ≤ max E_max 0 := fun k ↦
    (hu0_en_le_ψ 0 k).trans ((le_abs_self _).trans
      ((by simpa [Real.norm_eq_abs] using hE_max _ ⟨k, rfl⟩ : |_| ≤ E_max).trans (le_max_left _ _)))
  let u0_p : ℕ → W1p m B q := fun k ↦ W1p.ofExponentLE hq2 (u0 k)
  have hu0_p_bdry : ∀ k, u0_p k - g_p ∈ w1p0Submodule m B q := fun k ↦ by
    have h1 := W1p.ofExponentLE_mem_w1p0Submodule hq2 (hu0_bdry k)
    rw [← W1p.ofExponentLEL_apply, map_sub, W1p.ofExponentLEL_apply, W1p.ofExponentLEL_apply,
      ofExponentLE_restrictL_ofTestFunctionₗ_top] at h1
    exact h1
  have hu0_p_en_le : ∀ k, pDirichletEnergy (u0_p k) ≤
      (w0 k).dirichletEnergy (u0 k) + (ε0 k) ^ p / p * m.real (B : Set E) := fun k ↦ by
    rw [pDirichletEnergy_eq_integral hq_top, ← integral_div, ENNReal.toReal_ofReal hp_pos.le,
      RadialEllipticWeight.dirichletEnergy_def]
    have hgp : Integrable (fun x ↦ ‖W1p.gradient (u0_p k) x‖ ^ p / p) (m.restrict (B : Set E)) := by
      have h1 := (Lp.memLp (W1p.gradient (u0_p k))).integrable_norm_rpow hq0 hq_top
      exact (h1.congr (Eventually.of_forall fun _ ↦ by
        rw [ENNReal.toReal_ofReal hp_pos.le])).div_const p
    have h1 : ∫ x in (B : Set E), ‖W1p.gradient (u0_p k) x‖ ^ p / p ∂m ≤
        ∫ x in (B : Set E), ((w0 k).energy (W1p.gradient (u0 k) x) + (ε0 k) ^ p / p) ∂m := by
      refine integral_mono hgp
        (((w0 k).integrable_energy_gradient (u0 k)).add (integrable_const _)) fun x ↦ ?_
      dsimp only [u0_p]
      rw [W1p.coeFn_gradient_ofExponentLE, subquadWeight_energy_eq hp1 hp2 (hε0 k) (hε0 k)]
      have hpow : ‖W1p.gradient (u0 k) x‖ ^ p ≤
          ((ε0 k) ^ 2 + ‖W1p.gradient (u0 k) x‖ ^ 2) ^ (p / 2) := by
        have heq : ‖W1p.gradient (u0 k) x‖ ^ p = (‖W1p.gradient (u0 k) x‖ ^ 2) ^ (p / 2) := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (norm_nonneg _)]; congr 1; norm_num; ring
        rw [heq]
        exact Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg (ε0 k)]) (by positivity)
      have hterm : 0 ≤ (ε0 k / 2) * ‖W1p.gradient (u0 k) x‖ ^ 2 := by positivity
      rw [sub_div]
      linarith [div_le_div_of_nonneg_right hpow hp_pos.le]
    rw [integral_add ((w0 k).integrable_energy_gradient (u0 k)) (integrable_const _),
      setIntegral_const, smul_eq_mul, mul_comm (m.real (B : Set E))] at h1
    exact h1
  have hu0_p_bdd : Bornology.IsBounded (range u0_p) := by
    rw [isBounded_iff_forall_norm_le]
    let Cg : ℝ := (p * (max E_max 0 + 1 / p * m.real (B : Set E))) ^ p⁻¹
    refine ⟨(1 + Cp) * (Cg + ‖W1p.gradient g_p‖) + ‖g_p‖, ?_⟩
    rintro _ ⟨k, rfl⟩
    have hεp1 : (ε0 k) ^ p ≤ 1 :=
      Real.rpow_le_one (hε0 k).le
        (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])) hp_pos.le
    have hgp_le : ‖W1p.gradient (u0_p k)‖ ^ p ≤
        p * (max E_max 0 + 1 / p * m.real (B : Set E)) := by
      have h1 := hu0_p_en_le k
      rw [pDirichletEnergy_def, ENNReal.toReal_ofReal hp_pos.le, div_le_iff₀ hp_pos] at h1
      have h2 := hu0_en_bd k
      have h3 : (ε0 k) ^ p / p * m.real (B : Set E) ≤ 1 / p * m.real (B : Set E) := by gcongr
      nlinarith
    have hg_le : ‖W1p.gradient (u0_p k)‖ ≤ Cg := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hgp_le
        (inv_nonneg.mpr hp_pos.le)
      rwa [← Real.rpow_mul (norm_nonneg _), mul_inv_cancel₀ hp_pos.ne', Real.rpow_one] at this
    have hdiff := hPp.norm_le_one_add_mul_norm_gradient (hu0_p_bdry k)
    have hdg : ‖W1p.gradient (u0_p k - g_p)‖ ≤ Cg + ‖W1p.gradient g_p‖ := by
      rw [map_sub]
      exact (norm_sub_le _ _).trans (add_le_add hg_le le_rfl)
    have hCp_nonneg : 0 ≤ 1 + Cp := by linarith
    calc ‖u0_p k‖ = ‖(u0_p k - g_p) + g_p‖ := by rw [sub_add_cancel]
      _ ≤ ‖u0_p k - g_p‖ + ‖g_p‖ := norm_add_le _ _
      _ ≤ (1 + Cp) * ‖W1p.gradient (u0_p k - g_p)‖ + ‖g_p‖ := add_le_add hdiff le_rfl
      _ ≤ (1 + Cp) * (Cg + ‖W1p.gradient g_p‖) + ‖g_p‖ := by gcongr
  have hreflp : Surjective (NormedSpace.inclusionInDoubleDual ℝ (W1p m B q)) :=
    W1p.surjective_inclusionInDoubleDual hq1 hq_top
  obtain ⟨v, ns, hns_mono, hv_weak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded hreflp hu0_p_bdd) (fun k ↦ mem_range_self k)
  have hv_bdry : v - g_p ∈ w1p0Submodule m B q :=
    (convex_affineDirichletSet g_p).mem_of_tendsto_weak (isClosed_affineDirichletSet g_p)
      (fun j ↦ hu0_p_bdry (ns j)) hv_weak
  have hbdd_en_lo : IsBoundedUnder (· ≥ ·) atTop
      (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) :=
    ⟨0, eventually_map.mpr (Eventually.of_forall fun j ↦ by
      rw [RadialEllipticWeight.dirichletEnergy_def]
      exact integral_nonneg fun x ↦ (w0 (ns j)).energy_nonneg _)⟩
  have hbdd_en : IsBoundedUnder (· ≤ ·) atTop
      (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) :=
    ⟨max E_max 0, eventually_map.mpr (Eventually.of_forall fun j ↦ hu0_en_bd (ns j))⟩
  have hlimsup_le_h : limsup (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop ≤
      pDirichletEnergy h := by
    refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
    have hcont := (continuous_pDirichletEnergy (m := m) (Ω := B) hq_top).continuousAt (x := h)
    obtain ⟨δ', hδ', hball_cont⟩ := Metric.continuousAt_iff.mp hcont ε' hε'
    have hmem : h - g_p ∈ closure (range (W1p.ofTestFunctionₗ m B q)) := by
      rw [← coe_w1p0Submodule]; exact hh.sub_mem
    obtain ⟨ψ, hψ⟩ := Metric.mem_closure_range_iff.mp hmem δ' hδ'
    have hdist : dist (g_p + W1p.ofTestFunctionₗ m B q ψ) h < δ' := by
      rw [dist_eq_norm, show g_p + W1p.ofTestFunctionₗ m B q ψ - h =
        W1p.ofTestFunctionₗ m B q ψ - (h - g_p) by abel, norm_sub_rev]
      simpa [dist_eq_norm] using hψ
    have hclose : pDirichletEnergy (g_p + W1p.ofTestFunctionₗ m B q ψ) ≤
        pDirichletEnergy h + ε' := by
      have := hball_cont hdist
      rw [Real.dist_eq] at this; linarith [(le_abs_self _).trans this.le]
    have hsub_lim : Tendsto (fun j ↦ (w0 (ns j)).dirichletEnergy
        (g_2 + W1p.ofTestFunctionₗ m B 2 ψ)) atTop
        (𝓝 (pDirichletEnergy (g_p + W1p.ofTestFunctionₗ m B q ψ))) :=
      (hcomp_lim ψ).comp hns_mono.tendsto_atTop
    have hstep := limsup_le_limsup (Eventually.of_forall fun j ↦ hu0_en_le_ψ ψ (ns j))
      hbdd_en_lo.isCoboundedUnder_le hsub_lim.isBoundedUnder_le
    rw [hsub_lim.limsup_eq] at hstep
    exact hstep.trans hclose
  have hliminf_ge_v : pDirichletEnergy v ≤
      liminf (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop := by
    have hbdd_vp_lo : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ pDirichletEnergy (u0_p (ns j))) :=
      ⟨0, eventually_map.mpr (Eventually.of_forall fun j ↦ pDirichletEnergy_nonneg _)⟩
    have hbdd_vp_up : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ pDirichletEnergy (u0_p (ns j))) :=
      ⟨max E_max 0 + 1 / p * m.real (B : Set E),
        eventually_map.mpr (Eventually.of_forall fun j ↦ by
          have hεp1 : (ε0 (ns j)) ^ p ≤ 1 :=
            Real.rpow_le_one (hε0 (ns j)).le
              (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns j)])) hp_pos.le
          have h3 : (ε0 (ns j)) ^ p / p * m.real (B : Set E) ≤ 1 / p * m.real (B : Set E) := by
            gcongr
          linarith [hu0_p_en_le (ns j), hu0_en_bd (ns j)])⟩
    have hlsc :=
      (convexOn_univ_pDirichletEnergy (m := m) (Ω := B) hq_top).le_liminf_of_tendsto_toWeakSpace
        (continuous_pDirichletEnergy hq_top).continuousOn.lowerSemicontinuousOn
        (mem_univ v) (fun _ ↦ mem_univ _) hv_weak hbdd_vp_up.isCoboundedUnder_ge
    have hrem_lim : Tendsto (fun j ↦ (ε0 (ns j)) ^ p / p * m.real (B : Set E)) atTop (𝓝 0) := by
      have h1 := (((hε0_lim.comp hns_mono.tendsto_atTop).rpow_const (p := p)
        (Or.inr hp_pos.le)).div_const p).mul (tendsto_const_nhds (x := m.real (B : Set E)))
      simpa [Real.zero_rpow hp_pos.ne'] using h1
    have hbdd_sum_up : IsBoundedUnder (· ≤ ·) atTop (fun j ↦
        (w0 (ns j)).dirichletEnergy (u0 (ns j)) + (ε0 (ns j)) ^ p / p * m.real (B : Set E)) :=
      ⟨max E_max 0 + 1 / p * m.real (B : Set E), eventually_map.mpr (Eventually.of_forall fun j ↦ by
        have hεp1 : (ε0 (ns j)) ^ p ≤ 1 :=
          Real.rpow_le_one (hε0 (ns j)).le
            (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) (ns j)])) hp_pos.le
        have h3 : (ε0 (ns j)) ^ p / p * m.real (B : Set E) ≤ 1 / p * m.real (B : Set E) := by
          gcongr
        linarith [hu0_en_bd (ns j)])⟩
    have hstep : liminf (fun j ↦ pDirichletEnergy (u0_p (ns j))) atTop ≤
        liminf (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j)) +
          (ε0 (ns j)) ^ p / p * m.real (B : Set E)) atTop :=
      liminf_le_liminf (Eventually.of_forall fun j ↦ hu0_p_en_le (ns j)) hbdd_vp_lo
        hbdd_sum_up.isCoboundedUnder_ge
    have hadd_lim : liminf (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j)) +
          (ε0 (ns j)) ^ p / p * m.real (B : Set E)) atTop ≤
        liminf (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop := by
      refine le_of_forall_pos_le_add fun ε' hε' ↦ ?_
      have hev : ∀ᶠ j in atTop, (w0 (ns j)).dirichletEnergy (u0 (ns j)) +
          (ε0 (ns j)) ^ p / p * m.real (B : Set E) ≤
          (w0 (ns j)).dirichletEnergy (u0 (ns j)) + ε' :=
        (hrem_lim.eventually (gt_mem_nhds hε')).mono fun j hj ↦ by linarith
      have hbdd_shift_up : IsBoundedUnder (· ≤ ·) atTop
          (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j)) + ε') :=
        ⟨max E_max 0 + ε', eventually_map.mpr (Eventually.of_forall fun j ↦ by
          linarith [hu0_en_bd (ns j)])⟩
      have h1 := liminf_le_liminf hev
        ⟨0, eventually_map.mpr (Eventually.of_forall fun j ↦ by
          have : 0 ≤ (w0 (ns j)).dirichletEnergy (u0 (ns j)) := by
            rw [RadialEllipticWeight.dirichletEnergy_def]
            exact integral_nonneg fun x ↦ (w0 (ns j)).energy_nonneg _
          positivity)⟩
        hbdd_shift_up.isCoboundedUnder_ge
      have h2 : liminf (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j)) + ε') atTop =
          liminf (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop + ε' :=
        ((monotone_id.add_const ε').map_liminf_of_continuousAt
          (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j)))
          (continuous_id.add continuous_const).continuousAt
          hbdd_en.isCoboundedUnder_ge hbdd_en_lo).symm
      exact h1.trans_eq h2
    exact hlsc.trans (hstep.trans hadd_lim)
  have hv_eq_h : v = h := by
    have hmin_h := (isWeakPLaplaceDirichletSol_iff_forall_le hq1 hq_top).mp hh
    have hmin_v : IsWeakPLaplaceDirichletSol g_p 0 v := by
      refine (isWeakPLaplaceDirichletSol_iff_forall_le hq1 hq_top).mpr ⟨hv_bdry, fun w hw ↦ ?_⟩
      simp only [pDirichletAction_def, zero_apply, sub_zero]
      have h1 := hmin_h.2 w hw
      simp only [pDirichletAction_def, zero_apply, sub_zero] at h1
      exact (hliminf_ge_v.trans
        ((liminf_le_limsup hbdd_en hbdd_en_lo).trans hlimsup_le_h)).trans h1
    exact (existsUnique_isWeakPLaplaceDirichletSol hq1 hq_top hPp g_p 0).unique hmin_v hh
  have hen_lim : Tendsto (fun j ↦ (w0 (ns j)).dirichletEnergy (u0 (ns j))) atTop
      (𝓝 (pDirichletEnergy h)) :=
    tendsto_of_le_liminf_of_limsup_le (hv_eq_h ▸ hliminf_ge_v) hlimsup_le_h hbdd_en hbdd_en_lo
  refine ⟨fun j ↦ ε0 (ns j), fun j ↦ ε0 (ns j), fun j ↦ hε0 (ns j), fun j ↦ hε0 (ns j),
    fun j ↦ u0 (ns j), hε0_lim.comp hns_mono.tendsto_atTop, hε0_lim.comp hns_mono.tendsto_atTop,
    fun j ↦ hu0_sol (ns j), ?_, hen_lim⟩
  intro G hGm ⟨C, hGC⟩
  have hgweak : Tendsto (fun j ↦ toWeakSpace ℝ _ (W1p.gradient (u0_p (ns j)))) atTop
      (𝓝 (toWeakSpace ℝ _ (W1p.gradient h))) := by
    rw [← hv_eq_h]
    exact (W1p.gradient (mu := m) (Omega := B) (p := q)).tendsto_toWeakSpace_comp hv_weak
  have ht := tendsto_integral_inner_of_tendsto_toWeakSpace_Lp hq0 hq_top hgweak hGm hGC
  have heq_seq : (fun j ↦ ∫ x in (B : Set E), ⟪W1p.gradient (u0 (ns j)) x, G x⟫_ℝ ∂m) =
      fun j ↦ ∫ x in (B : Set E), ⟪W1p.gradient (u0_p (ns j)) x, G x⟫_ℝ ∂m := funext fun j ↦ by
    dsimp only [u0_p]; rw [W1p.coeFn_gradient_ofExponentLE]
  rwa [heq_seq]

end SubquadGeneric

section RegularizedApprox

variable {n : ℕ}

/-- **Regularized approximation for superquadratic `p`-harmonic functions (`2 ≤ p`).**
For smooth boundary data `φ : 𝓓(⊤, ℝ)` on `B = ball x₀ r`, the unique weak `p`-harmonic solution
`h ∈ W^{1,p}(B)` is approximated by classical `C²(B)` solutions `hcl k` of `superquadWeight`
problems (`ε_k → 0`, `K_k → ∞`) with weak gradient convergence against bounded measurable vector
fields and exact convergence of Dirichlet energies. -/
theorem exists_superquad_approx_of_pHarmonic {p : ℝ} (hp : 2 ≤ p)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ))
    {h : W1p volume ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hh : IsWeakPLaplaceDirichletSol
      (W1p.restrictL (U := ⟨ball x₀ r, isOpen_ball⟩) le_top
        (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)) 0 h) :
    ∃ (ε K : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k ≤ 1) (hK : ∀ k, 1 < K k)
      (hSeq : ℕ → W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2)
      (hcl : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto K atTop atTop ∧
      (∀ k, (superquadWeight hp (hε k) (hε1 k) (hK k)).IsWeakSol (hSeq k) ∧
        ContDiffOn ℝ 2 (hcl k) (ball x₀ r) ∧
        W1p.value (hSeq k) =ᵐ[volume.restrict (ball x₀ r)] hcl k ∧
        (W1p.gradient (hSeq k) : _ → EuclideanSpace ℝ (Fin (n + 1)))
          =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ ∇ (hcl k) x) ∧
      (∀ G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        AEStronglyMeasurable G (volume.restrict (ball x₀ r)) →
        (∃ C, ∀ᵐ x ∂volume.restrict (ball x₀ r), ‖G x‖ ≤ C) →
        Tendsto (fun k ↦ ∫ x in ball x₀ r, ⟪∇ (hcl k) x, G x⟫_ℝ) atTop
          (𝓝 (∫ x in ball x₀ r, ⟪W1p.gradient h x, G x⟫_ℝ))) ∧
      Tendsto (fun k ↦ (superquadWeight hp (hε k) (hε1 k) (hK k)).dirichletEnergy (hSeq k))
        atTop (𝓝 (pDirichletEnergy h)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := volume) (x := x₀) (r := r)).ne
  obtain ⟨ε, K, hε, hε1, hK, hSeq, hε_lim, hK_lim, hsol, hweak, hen⟩ :=
    superquad_approx_generic hp hr (by positivity : 0 ≤ 2 * r)
      (supportsPPoincare_of_subset_ball hr.le subset_rfl)
      (supportsPPoincare_of_subset_ball hr.le subset_rfl) φ hh
  have hcl_ex : ∀ k, ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 2 f (ball x₀ r) ∧
      W1p.value (hSeq k) =ᵐ[volume.restrict (ball x₀ r)] f ∧
      (W1p.gradient (hSeq k) : _ → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ ∇ f x := fun k ↦
    (superquadWeight hp (hε k) (hε1 k) (hK k)).exists_contDiffOn_two_of_isWeakSol (hsol k)
  choose hcl hhcl using hcl_ex
  refine ⟨ε, K, hε, hε1, hK, hSeq, hcl, hε_lim, hK_lim, fun k ↦ ⟨hsol k, hhcl k⟩, ?_, hen⟩
  intro G hGm hGC
  have ht := hweak G hGm hGC
  have heq : (fun k ↦ ∫ x in ball x₀ r, ⟪∇ (hcl k) x, G x⟫_ℝ) =
      fun k ↦ ∫ x in ball x₀ r, ⟪W1p.gradient (hSeq k) x, G x⟫_ℝ := funext fun k ↦
    integral_congr_ae ((hhcl k).2.2.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rwa [heq]

/-- **Regularized approximation for subquadratic `p`-harmonic functions (`1 < p ≤ 2`).**
For smooth boundary data `φ : 𝓓(⊤, ℝ)` on `B = ball x₀ r`, the unique weak `p`-harmonic solution
`h ∈ W^{1,p}(B)` is approximated by classical `C²(B)` solutions `hcl k` of `subquadWeight`
problems (`ε_k → 0`, `δ_k → 0`) with weak gradient convergence against bounded measurable vector
fields and exact convergence of Dirichlet energies. -/
theorem exists_subquad_approx_of_pHarmonic {p : ℝ} (hp1 : 1 < p) (hp2 : p ≤ 2)
    [Fact (1 ≤ ENNReal.ofReal p)] {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {r : ℝ} (hr : 0 < r)
    (φ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (n + 1)))), ℝ))
    {h : W1p volume ⟨ball x₀ r, isOpen_ball⟩ (ENNReal.ofReal p)}
    (hh : IsWeakPLaplaceDirichletSol
      (W1p.restrictL (U := ⟨ball x₀ r, isOpen_ball⟩) le_top
        (W1p.ofTestFunctionₗ volume ⊤ (ENNReal.ofReal p) φ)) 0 h) :
    ∃ (ε δ : ℕ → ℝ) (hε : ∀ k, 0 < ε k) (hδ : ∀ k, 0 < δ k)
      (hSeq : ℕ → W1p volume ⟨ball x₀ r, isOpen_ball⟩ 2)
      (hcl : ℕ → EuclideanSpace ℝ (Fin (n + 1)) → ℝ),
      Tendsto ε atTop (𝓝 0) ∧
      Tendsto δ atTop (𝓝 0) ∧
      (∀ k, (subquadWeight hp1 hp2 (hε k) (hδ k)).IsWeakSol (hSeq k) ∧
        ContDiffOn ℝ 2 (hcl k) (ball x₀ r) ∧
        W1p.value (hSeq k) =ᵐ[volume.restrict (ball x₀ r)] hcl k ∧
        (W1p.gradient (hSeq k) : _ → EuclideanSpace ℝ (Fin (n + 1)))
          =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ ∇ (hcl k) x) ∧
      (∀ G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 1)),
        AEStronglyMeasurable G (volume.restrict (ball x₀ r)) →
        (∃ C, ∀ᵐ x ∂volume.restrict (ball x₀ r), ‖G x‖ ≤ C) →
        Tendsto (fun k ↦ ∫ x in ball x₀ r, ⟪∇ (hcl k) x, G x⟫_ℝ) atTop
          (𝓝 (∫ x in ball x₀ r, ⟪W1p.gradient h x, G x⟫_ℝ))) ∧
      Tendsto (fun k ↦ (subquadWeight hp1 hp2 (hε k) (hδ k)).dirichletEnergy (hSeq k))
        atTop (𝓝 (pDirichletEnergy h)) := by
  have : IsFiniteMeasure (volume.restrict (ball x₀ r)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ := volume) (x := x₀) (r := r)).ne
  obtain ⟨ε, δ, hε, hδ, hSeq, hε_lim, hδ_lim, hsol, hweak, hen⟩ :=
    subquad_approx_generic hp1 hp2 (by positivity : 0 ≤ 2 * r)
      (supportsPPoincare_of_subset_ball hr.le subset_rfl)
      (supportsPPoincare_of_subset_ball hr.le subset_rfl) φ hh
  have hcl_ex : ∀ k, ∃ f : EuclideanSpace ℝ (Fin (n + 1)) → ℝ,
      ContDiffOn ℝ 2 f (ball x₀ r) ∧
      W1p.value (hSeq k) =ᵐ[volume.restrict (ball x₀ r)] f ∧
      (W1p.gradient (hSeq k) : _ → EuclideanSpace ℝ (Fin (n + 1)))
        =ᵐ[volume.restrict (ball x₀ r)] fun x ↦ ∇ f x := fun k ↦
    (subquadWeight hp1 hp2 (hε k) (hδ k)).exists_contDiffOn_two_of_isWeakSol (hsol k)
  choose hcl hhcl using hcl_ex
  refine ⟨ε, δ, hε, hδ, hSeq, hcl, hε_lim, hδ_lim, fun k ↦ ⟨hsol k, hhcl k⟩, ?_, hen⟩
  intro G hGm hGC
  have ht := hweak G hGm hGC
  have heq : (fun k ↦ ∫ x in ball x₀ r, ⟪∇ (hcl k) x, G x⟫_ℝ) =
      fun k ↦ ∫ x in ball x₀ r, ⟪W1p.gradient (hSeq k) x, G x⟫_ℝ := funext fun k ↦
    integral_congr_ae ((hhcl k).2.2.symm.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx])
  rwa [heq]

end RegularizedApprox

end TauCeti.PDE

end

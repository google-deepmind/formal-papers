module

public import PaperLib.Statistics.TimeSeries.SchurMasks
public import PaperLib.Statistics.TimeSeries.WeightedLLN
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Bilinear, Subdiagonal Schur, and Stationary Shift Bounds for Quadratic Forms

This module provides reusable $L^1$ and $L^2$ bounds for finite-dimensional quadratic and
bilinear forms evaluated on stationary time series, including shifted conditional-expectation
orthogonality on strict subdiagonal masks, banded diagonal laws of large numbers, and
Fejér residual bounds.

## References

* Yifu Tang, Claudia Kirch, Jeong Eun Lee, Renate Meyer, *Posterior consistency for the spectral
  density of non-Gaussian stationary time series*, arXiv:2103.01357 (2021) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory
open scoped ENNReal Matrix NNReal ProbabilityTheory RealInnerProductSpace Topology
open scoped Matrix.Norms.L2Operator

namespace ProbabilityTheory

lemma identDistrib_of_isTwoSidedStationary {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : ℤ → Ω → ℝ} (hX : IsTwoSidedStationary X P) (k : ℤ) :
    IdentDistrib (X k) (X 0) P P := by
  refine ⟨(hX.1 k).aemeasurable, (hX.1 0).aemeasurable, ?_⟩
  have hev : Measurable (fun x : ℤ → ℝ ↦ x 0) := measurable_pi_apply 0
  have h1 : X k = (fun x : ℤ → ℝ ↦ x 0) ∘ (fun ω s ↦ X (s + k) ω) := by
    funext ω; simp
  have h2 : X 0 = (fun x : ℤ → ℝ ↦ x 0) ∘ (fun ω s ↦ X s ω) := rfl
  rw [h1, h2,
    ← Measure.map_map hev (Measurable.of_eval fun s ↦ hX.1 (s + k)),
    ← Measure.map_map hev hX.measurable_path, hX.2 k]

private lemma comap_equiv_eq_map_symm' {α β : Type*} (e : α ≃ β) (m : MeasurableSpace β) :
    MeasurableSpace.comap e m = MeasurableSpace.map e.symm m := by
  ext s
  simp only [MeasurableSpace.measurableSet_comap, MeasurableSpace.map_def]
  exact ⟨fun ⟨t, ht, h⟩ ↦ by subst h; simpa using ht,
    fun hs ↦ ⟨e.symm ⁻¹' s, hs, by ext x; simp⟩⟩

private lemma comap_iInf_antitone {α β : Type*} (g : α → β)
    (ℱ : ℕ → MeasurableSpace β) (hℱ : Antitone ℱ) :
    MeasurableSpace.comap g (⨅ n : ℕ, ℱ n) = ⨅ n : ℕ, MeasurableSpace.comap g (ℱ n) := by
  refine le_antisymm (le_iInf fun n ↦ MeasurableSpace.comap_mono (iInf_le ℱ n)) ?_
  intro s hs
  rw [MeasurableSpace.measurableSet_iInf] at hs
  choose B hBm hBg using fun n : ℕ ↦ (MeasurableSpace.measurableSet_comap.mp (hs n))
  refine ⟨⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), B n, ?_, ?_⟩
  · rw [MeasurableSpace.measurableSet_iInf]
    intro k
    have heq : (⋂ N : ℕ, ⋃ n : ℕ, ⋃ (_ : N ≤ n), B n) =
        ⋂ N : ℕ, ⋂ (_ : k ≤ N), ⋃ n : ℕ, ⋃ (_ : N ≤ n), B n := by
      ext y
      simp only [Set.mem_iInter, Set.mem_iUnion, exists_prop]
      exact ⟨fun h N _ ↦ h N, fun h N ↦ by
        obtain ⟨n, hn1, hn2⟩ := h (max k N) (le_max_left _ _)
        exact ⟨n, (le_max_right _ _).trans hn1, hn2⟩⟩
    rw [heq]
    refine MeasurableSet.iInter fun N ↦ MeasurableSet.iInter fun hkN ↦
      MeasurableSet.iUnion fun n ↦ MeasurableSet.iUnion fun hNn ↦
        (hℱ (hkN.trans hNn)) (B n) (hBm n)
  · ext x
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_iUnion, exists_prop]
    constructor
    · intro h
      obtain ⟨n, _, hn⟩ := h 0
      rw [← Set.mem_preimage, hBg n] at hn
      exact hn
    · intro hx N
      refine ⟨N, le_rfl, ?_⟩
      rw [← Set.mem_preimage, hBg N]
      exact hx

lemma pastSigmaInt_eq_comap_shift {Ω : Type*} (X : ℤ → Ω → ℝ) (k r : ℤ) :
    pastSigmaInt X (k - r) =
      MeasurableSpace.comap (fun ω s ↦ X (s + k) ω)
        (pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-r)) := by
  let e : {i : ℤ // i ≤ -r} ≃ {i : ℤ // i ≤ k - r} :=
    { toFun := fun s ↦ ⟨s.val + k, by have := s.property; omega⟩
      invFun := fun t ↦ ⟨t.val - k, by have := t.property; omega⟩
      left_inv := fun s ↦ Subtype.ext (add_sub_cancel_right s.val k)
      right_inv := fun t ↦ Subtype.ext (sub_add_cancel t.val k) }
  let φ : ({i : ℤ // i ≤ k - r} → ℝ) ≃ ({i : ℤ // i ≤ -r} → ℝ) :=
    { toFun := fun f s ↦ f (e s)
      invFun := fun g t ↦ g (e.symm t)
      left_inv := fun f ↦ by ext t; simp
      right_inv := fun g ↦ by ext s; simp }
  have hφ : Measurable φ := Measurable.of_eval fun s ↦ measurable_pi_apply (e s)
  have hψ : Measurable φ.symm := Measurable.of_eval fun t ↦ measurable_pi_apply (e.symm t)
  have hres : MeasurableSpace.comap φ MeasurableSpace.pi = MeasurableSpace.pi := by
    refine le_antisymm hφ.comap_le ?_
    intro s hs
    refine ⟨φ.symm ⁻¹' s, hψ hs, ?_⟩
    ext f
    simp
  rw [pastSigmaInt_def, pastSigmaInt_def, MeasurableSpace.comap_comp, ← hres,
    MeasurableSpace.comap_comp]
  rfl

lemma pastTailSigma_eq_comap_shift {Ω : Type*} (X : ℤ → Ω → ℝ) (k : ℤ) :
    pastTailSigma X =
      MeasurableSpace.comap (fun ω s ↦ X (s + k) ω)
        (pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)) := by
  let π : Ω → (ℤ → ℝ) := fun ω s ↦ X (s + k) ω
  have hanti : Antitone fun N : ℕ ↦ pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-(N : ℤ)) :=
    fun a b hab ↦ pastSigmaInt_mono _ (by omega)
  have htail_id : pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j) =
      ⨅ N : ℕ, pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-(N : ℤ)) := by
    simpa [zero_sub] using (pastTailSigma_eq_iInf_sub (fun j (x : ℤ → ℝ) ↦ x j) 0).symm
  rw [← pastTailSigma_eq_iInf_sub X k, htail_id, comap_iInf_antitone π _ hanti]
  refine iInf_congr fun N ↦ ?_
  exact pastSigmaInt_eq_comap_shift X k (N : ℤ)

lemma condExp_tail_shift_eq_const {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsTwoSidedStationary X P)
    {Φ : (ℤ → ℝ) → ℝ} (hΦ_meas : Measurable Φ)
    (hΦ_int : Integrable (fun ω ↦ Φ (fun s ↦ X s ω)) P)
    (hΦ_cond : P[fun ω ↦ Φ (fun s ↦ X s ω) | pastTailSigma X] =ᵐ[P]
      fun _ ↦ ∫ ω', Φ (fun s ↦ X s ω') ∂P)
    (k : ℤ) :
    P[fun ω ↦ Φ (fun s ↦ X (s + k) ω) | pastTailSigma X] =ᵐ[P]
      fun _ ↦ ∫ ω', Φ (fun s ↦ X s ω') ∂P := by
  let π₁ : Ω → (ℤ → ℝ) := fun ω s ↦ X s ω
  let π₂ : Ω → (ℤ → ℝ) := fun ω s ↦ X (s + k) ω
  have hπ₁ : Measurable π₁ := hX.measurable_path
  have hπ₂ : Measurable π₂ := Measurable.of_eval fun s ↦ hX.1 (s + k)
  have hm₀ : pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j) ≤ MeasurableSpace.pi :=
    pastTailSigma_le MeasurableSpace.pi _ fun j ↦ measurable_pi_apply j
  have hΦ_int₁ : Integrable Φ (P.map π₁) :=
    (integrable_map_measure hΦ_meas.aestronglyMeasurable hπ₁.aemeasurable).mpr hΦ_int
  have hΦ_int₂ : Integrable Φ (P.map π₂) := by
    rw [show P.map π₂ = P.map π₁ from hX.2 k]; exact hΦ_int₁
  have hcomap₁ : pastTailSigma X =
      MeasurableSpace.comap π₁ (pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)) := by
    simpa [π₁] using pastTailSigma_eq_comap_shift X 0
  have hcomap₂ : pastTailSigma X =
      MeasurableSpace.comap π₂ (pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)) :=
    pastTailSigma_eq_comap_shift X k
  have hae₁ : P[Φ ∘ π₁ | pastTailSigma X] =ᵐ[P]
      ((P.map π₁)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)]) ∘ π₁ := by
    rw [hcomap₁]; exact condExp_comap_ae_eq hπ₁ hm₀ hΦ_int₁
  have hae₂ : P[Φ ∘ π₂ | pastTailSigma X] =ᵐ[P]
      ((P.map π₂)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)]) ∘ π₂ := by
    rw [hcomap₂]; exact condExp_comap_ae_eq hπ₂ hm₀ hΦ_int₂
  let c : ℝ := ∫ ω', Φ (fun s ↦ X s ω') ∂P
  have hmap_const : (P.map π₁)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)] =ᵐ[P.map π₁]
      fun _ ↦ c := by
    have hsm : StronglyMeasurable[pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)]
        ((P.map π₁)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)]) :=
      stronglyMeasurable_condExp
    have hmeas_lhs : AEStronglyMeasurable
        (fun x : ℤ → ℝ ↦
          |(P.map π₁)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)] x - c|) (P.map π₁) :=
      (continuous_abs.comp_stronglyMeasurable
        ((hsm.mono hm₀).sub stronglyMeasurable_const)).aestronglyMeasurable
    have hint0 : ∫ x, |(P.map π₁)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)] x - c|
        ∂(P.map π₁) = 0 := by
      rw [integral_map hπ₁.aemeasurable hmeas_lhs]
      have hae_diff : (fun ω ↦
          |(P.map π₁)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)] (π₁ ω) - c|) =ᵐ[P]
          fun _ ↦ (0 : ℝ) := by
        filter_upwards [hae₁, hΦ_cond] with ω h1 h2
        have h1' : ((P.map π₁)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)]) (π₁ ω) =
            P[Φ ∘ π₁ | pastTailSigma X] ω := h1.symm
        have h2' : P[Φ ∘ π₁ | pastTailSigma X] ω = c := h2
        rw [h1', h2', sub_self, abs_zero]
      rw [integral_congr_ae hae_diff, integral_zero]
    have hae_eq0 : (fun x : ℤ → ℝ ↦
        |(P.map π₁)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)] x - c|) =ᵐ[P.map π₁] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ abs_nonneg _)
        ((integrable_condExp.sub (integrable_const c)).abs)).mp hint0
    filter_upwards [hae_eq0] with x hx
    simp only [Pi.zero_apply, abs_eq_zero, sub_eq_zero] at hx
    exact hx
  have hae₂' : ((P.map π₂)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)]) ∘ π₂ =ᵐ[P]
      fun _ ↦ c := by
    have hmap_eq : P.map π₂ = P.map π₁ := hX.2 k
    have hae_x : ∀ᵐ x ∂(P.map π₂),
        (P.map π₂)[Φ | pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)] x = c := by
      rw [hmap_eq]; exact hmap_const
    exact ae_of_ae_map hπ₂.aemeasurable hae_x
  exact hae₂.trans hae₂'

lemma integral_sq_condExp_shift_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : ℤ → Ω → ℝ}
    (hX : IsTwoSidedStationary X P) {Φ : ℝ → ℝ} (hΦ_meas : Measurable Φ)
    {C : ℝ} (hΦ_bd : ∀ x, |Φ x| ≤ C) (k r : ℤ) :
    ∫ ω, (P[fun ω' ↦ Φ (X k ω') | pastSigmaInt X (k - r)] ω) ^ 2 ∂P =
      ∫ ω, (P[fun ω' ↦ Φ (X 0 ω') | pastSigmaInt X (-r)] ω) ^ 2 ∂P := by
  let π₁ : Ω → (ℤ → ℝ) := fun ω s ↦ X s ω
  let π₂ : Ω → (ℤ → ℝ) := fun ω s ↦ X (s + k) ω
  have hπ₁ : Measurable π₁ := hX.measurable_path
  have hπ₂ : Measurable π₂ := Measurable.of_eval fun s ↦ hX.1 (s + k)
  have hm₀ : pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-r) ≤ MeasurableSpace.pi :=
    pastSigmaInt_le MeasurableSpace.pi (fun j (x : ℤ → ℝ) ↦ x j)
      (fun j ↦ measurable_pi_apply j) (-r)
  let g : (ℤ → ℝ) → ℝ := fun x ↦ Φ (x 0)
  have hg_meas : Measurable g := hΦ_meas.comp (measurable_pi_apply (0 : ℤ))
  have hg_int₁ : Integrable g (P.map π₁) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (ae_of_all _ fun x ↦ hΦ_bd (x 0))
  have hg_int₂ : Integrable g (P.map π₂) :=
    Integrable.of_bound hg_meas.aestronglyMeasurable C (ae_of_all _ fun x ↦ hΦ_bd (x 0))
  have hcomap₁ : pastSigmaInt X (-r) =
      MeasurableSpace.comap π₁ (pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-r)) :=
    pastSigmaInt_eq_comap_path X (-r)
  have hcomap₂ : pastSigmaInt X (k - r) =
      MeasurableSpace.comap π₂ (pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-r)) :=
    pastSigmaInt_eq_comap_shift X k r
  have hae₁ : P[fun ω ↦ Φ (X 0 ω) | pastSigmaInt X (-r)] =ᵐ[P]
      ((P.map π₁)[g | pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-r)]) ∘ π₁ := by
    rw [hcomap₁]; exact condExp_comap_ae_eq hπ₁ hm₀ hg_int₁
  have hae₂ : P[fun ω ↦ Φ (X k ω) | pastSigmaInt X (k - r)] =ᵐ[P]
      ((P.map π₂)[g | pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-r)]) ∘ π₂ := by
    rw [hcomap₂]
    have hcomp : (fun ω ↦ Φ (X k ω)) = g ∘ π₂ := by funext ω; simp [g, π₂]
    rw [hcomp]
    exact condExp_comap_ae_eq hπ₂ hm₀ hg_int₂
  let h : (ℤ → ℝ) → ℝ := (P.map π₁)[g | pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-r)]
  have hh_meas : Measurable h :=
    (stronglyMeasurable_condExp (μ := P.map π₁)
      (m := pastSigmaInt (fun j (x : ℤ → ℝ) ↦ x j) (-r)) (f := g)).mono hm₀ |>.measurable
  have hae₂' : P[fun ω ↦ Φ (X k ω) | pastSigmaInt X (k - r)] =ᵐ[P] h ∘ π₂ := by
    have hmap_eq : P.map π₂ = P.map π₁ := hX.2 k
    exact hae₂.trans (Eventually.of_forall fun ω ↦ by simp [h, hmap_eq])
  rw [integral_congr_ae (hae₂'.mono fun ω hω ↦ congrArg (· ^ 2) hω),
    integral_congr_ae (hae₁.mono fun ω hω ↦ congrArg (· ^ 2) hω)]
  change (∫ ω, (fun x : ℤ → ℝ ↦ h x ^ 2) (π₂ ω) ∂P) =
    ∫ ω, (fun x : ℤ → ℝ ↦ h x ^ 2) (π₁ ω) ∂P
  rw [← integral_map hπ₂.aemeasurable (hh_meas.pow_const 2).aestronglyMeasurable,
    ← integral_map hπ₁.aemeasurable (hh_meas.pow_const 2).aestronglyMeasurable, hX.2 k]

lemma ae_abs_condExp_le_const {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (hm : m ≤ mΩ)
    {f : Ω → ℝ} {R : ℝ} (hf_meas : AEStronglyMeasurable f P) (hf : ∀ ω, |f ω| ≤ R) :
    ∀ᵐ ω ∂P, |P[f | m] ω| ≤ R :=
  ae_abs_condExp_le_of_forall_le hm hf_meas hf

lemma nat_cube_le_six_two_pow (t : ℕ) : t ^ 3 ≤ 6 * 2 ^ t := by
  induction t with
  | zero => decide
  | succ t ih =>
      rcases le_or_gt t 5 with ht | ht
      · interval_cases t <;> decide
      · have hcube : (t + 1) ^ 3 ≤ 2 * t ^ 3 := by
          have h0 : 0 ≤ (t - 6) * (t * t + 3 * t + 12) + 29 := by positivity
          nlinarith
        calc (t + 1) ^ 3 ≤ 2 * t ^ 3 := hcube
          _ ≤ 2 * (6 * 2 ^ t) := Nat.mul_le_mul_left 2 ih
          _ = 6 * 2 ^ (t + 1) := by ring

lemma tendsto_nat_log_sq_div_atTop (m : ℕ) :
    Tendsto (fun n : ℕ ↦ ((Nat.log 2 (2 * n + 2 * m + 1) + 1 : ℕ) : ℝ) ^ 2 / (n : ℝ))
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (by positivity : 0 < ε / (12 * (2 * (m : ℝ) + 3)))
  refine ⟨max 1 (2 ^ K), fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn
  have hnK : 2 ^ K ≤ n := le_trans (le_max_right _ _) hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  set t : ℕ := Nat.log 2 (2 * n + 2 * m + 1) + 1
  have ht_pos : 1 ≤ t := Nat.succ_pos _
  have ht_ge : K + 1 ≤ t := by
    have hpow : 2 ^ K ≤ 2 * n + 2 * m + 1 := by omega
    exact Nat.succ_le_succ (Nat.le_log_of_pow_le (by norm_num) hpow)
  have hlog_le : 2 ^ Nat.log 2 (2 * n + 2 * m + 1) ≤ 2 * n + 2 * m + 1 :=
    Nat.pow_log_le_self 2 (by omega)
  have h2t_le : 2 ^ t ≤ 2 * (2 * n + 2 * m + 1) := by
    rw [pow_succ']
    exact Nat.mul_le_mul_left 2 hlog_le
  have hcube_le : t ^ 3 ≤ 12 * (2 * m + 3) * n := by
    calc t ^ 3 ≤ 6 * 2 ^ t := nat_cube_le_six_two_pow t
      _ ≤ 6 * (2 * (2 * n + 2 * m + 1)) := Nat.mul_le_mul_left 6 h2t_le
      _ ≤ 12 * (2 * m + 3) * n := by nlinarith
  have hcube_real : (t : ℝ) ^ 3 ≤ 12 * (2 * (m : ℝ) + 3) * (n : ℝ) := by
    exact_mod_cast hcube_le
  have hsq_le : (t : ℝ) ^ 2 / (n : ℝ) ≤ 12 * (2 * (m : ℝ) + 3) / ((K + 1 : ℕ) : ℝ) := by
    have ht_real : ((K + 1 : ℕ) : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht_ge
    have ht_posR : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht_pos
    have hK_posR : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hn_pos hK_posR]
    calc (t : ℝ) ^ 2 * ((K + 1 : ℕ) : ℝ)
        ≤ (t : ℝ) ^ 2 * (t : ℝ) := mul_le_mul_of_nonneg_left ht_real (sq_nonneg _)
      _ = (t : ℝ) ^ 3 := by ring
      _ ≤ 12 * (2 * (m : ℝ) + 3) * (n : ℝ) := hcube_real
  have hK_lt : 12 * (2 * (m : ℝ) + 3) / ((K + 1 : ℕ) : ℝ) < ε := by
    have hK' : 1 / ((K + 1 : ℕ) : ℝ) < ε / (12 * (2 * (m : ℝ) + 3)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hK
    have hc : (0 : ℝ) < 12 * (2 * (m : ℝ) + 3) := by positivity
    rw [div_lt_div_iff₀ (by positivity) hc] at hK'
    rw [div_lt_iff₀ (by positivity)]
    linarith
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact hsq_le.trans_lt hK_lt

lemma condExp_mul_zero_of_stronglyMeasurable {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {g f : Ω → ℝ} (hg : StronglyMeasurable[m] g)
    (hf_int : Integrable f P) (hgf_int : Integrable (g * f) P)
    (hf0 : P[f | m] =ᵐ[P] 0) :
    ∫ ω, g ω * f ω ∂P = 0 := by
  have hp : P[g * f | m] =ᵐ[P] g * P[f | m] :=
    condExp_mul_of_stronglyMeasurable_left hg hgf_int hf_int
  have hz : P[g * f | m] =ᵐ[P] 0 := by
    filter_upwards [hp, hf0] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2 ⊢
    rw [h1, h2, mul_zero]
  calc ∫ ω, g ω * f ω ∂P = ∫ ω, (g * f) ω ∂P := rfl
    _ = ∫ ω, P[g * f | m] ω ∂P := (integral_condExp (μ := P) (m := m) hm).symm
    _ = ∫ _ω, (0 : ℝ) ∂P := integral_congr_ae hz
    _ = 0 := integral_zero (α := Ω) (G := ℝ) (μ := P)

lemma martingaleDiff_strictSubDiag_l2_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℤ → MeasurableSpace Ω} (hF_le : ∀ k, F k ≤ mΩ) (hF_mono : Monotone F)
    (n m : ℕ) (s s' : Fin m) (M : Matrix (Fin n) (Fin n) ℝ)
    {d : Fin m → Fin n → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd_sm : ∀ r : Fin m, ∀ i : Fin n, StronglyMeasurable[F ((i.val : ℤ) - r.val)] (d r i))
    (hd_bound : ∀ r : Fin m, ∀ i ω, |d r i ω| ≤ C)
    (hd_cond : ∀ r : Fin m, ∀ i : Fin n, P[d r i | F ((i.val : ℤ) - r.val - 1)] =ᵐ[P] 0) :
    ∫ ω, (∑ i : Fin n,
        (∑ j : Fin n, (M ⊙ strictSubDiagMask n (m : ℤ)) i j * d s' j ω) * d s i ω) ^ 2 ∂P ≤
      (n : ℝ) * C ^ 4 * ‖M ⊙ strictSubDiagMask n (m : ℤ)‖ ^ 2 := by
  let L : Matrix (Fin n) (Fin n) ℝ := M ⊙ strictSubDiagMask n (m : ℤ)
  let S : Fin n → Ω → ℝ := fun i ω ↦ ∑ j : Fin n, L i j * d s' j ω
  let Z : Fin n → Ω → ℝ := fun i ω ↦ S i ω * d s i ω
  have hS_sm : ∀ i : Fin n, StronglyMeasurable[F ((i.val : ℤ) - s.val - 1)] (S i) := by
    intro i
    refine Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ ?_
    by_cases hij : (j.val : ℤ) + (m : ℤ) < (i.val : ℤ)
    · have hle : (j.val : ℤ) - (s'.val : ℤ) ≤ (i.val : ℤ) - (s.val : ℤ) - 1 := by omega
      exact (stronglyMeasurable_const.mul (hd_sm s' j)).mono (hF_mono hle)
    · have hzero : L i j = 0 := by
        simp [L, Matrix.hadamard_apply, strictSubDiagMask_apply, hij]
      simp only [hzero, zero_mul]
      exact stronglyMeasurable_const
  have hd_amb : ∀ i : Fin n, StronglyMeasurable (d s i) :=
    fun i ↦ (hd_sm s i).mono (hF_le _)
  have hS_amb : ∀ i : Fin n, StronglyMeasurable (S i) :=
    fun i ↦ (hS_sm i).mono (hF_le _)
  have hZ_amb : ∀ i : Fin n, StronglyMeasurable (Z i) :=
    fun i ↦ (hS_amb i).mul (hd_amb i)
  have hS_bd : ∀ i : Fin n, ∃ B : ℝ, ∀ ω, |S i ω| ≤ B := by
    intro i
    refine ⟨∑ j : Fin n, |L i j| * C, fun ω ↦ ?_⟩
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hd_bound s' j ω) (abs_nonneg _)
  have hZ_bd : ∀ i : Fin n, ∃ B : ℝ, ∀ ω, |Z i ω| ≤ B := by
    intro i
    obtain ⟨Bs, hBs⟩ := hS_bd i
    refine ⟨Bs * C, fun ω ↦ ?_⟩
    rw [abs_mul]
    exact mul_le_mul (hBs ω) (hd_bound s i ω) (abs_nonneg _)
      ((abs_nonneg _).trans (hBs ω))
  have hZ_mul_int : ∀ i i' : Fin n, Integrable (fun ω ↦ Z i ω * Z i' ω) P := by
    intro i i'
    obtain ⟨B1, hB1⟩ := hZ_bd i
    obtain ⟨B2, hB2⟩ := hZ_bd i'
    refine Integrable.of_bound ((hZ_amb i).mul (hZ_amb i')).aestronglyMeasurable
      (B1 * B2) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul (hB1 ω) (hB2 ω) (abs_nonneg _) ((abs_nonneg _).trans (hB1 ω))
  have h_orth : ∀ i i' : Fin n, i ≠ i' → ∫ ω, Z i' ω * Z i ω ∂P = 0 := by
    intro i i' hne
    wlog hlt : i' < i
    · have hlt' : i < i' := lt_of_le_of_ne (le_of_not_gt hlt) hne
      have hswap : (fun ω ↦ Z i' ω * Z i ω) = fun ω ↦ Z i ω * Z i' ω := by
        funext ω; ring
      rw [hswap]
      exact this hF_le hF_mono n m s s' M hC hd_sm hd_bound hd_cond hS_sm hd_amb hS_amb
        hZ_amb hS_bd hZ_bd hZ_mul_int i' i hne.symm hlt'
    let g : Ω → ℝ := fun ω ↦ Z i' ω * S i ω
    have hg_sm : StronglyMeasurable[F ((i.val : ℤ) - s.val - 1)] g := by
      have hle1 : (i'.val : ℤ) - (s.val : ℤ) - 1 ≤ (i.val : ℤ) - (s.val : ℤ) - 1 := by omega
      have hle2 : (i'.val : ℤ) - (s.val : ℤ) ≤ (i.val : ℤ) - (s.val : ℤ) - 1 := by omega
      exact (((hS_sm i').mono (hF_mono hle1)).mul ((hd_sm s i').mono (hF_mono hle2))).mul
        (hS_sm i)
    have hd_int : Integrable (d s i) P :=
      Integrable.of_bound (hd_amb i).aestronglyMeasurable C (ae_of_all _ (hd_bound s i))
    have hgf_int : Integrable (g * d s i) P := by
      have heq : g * d s i = fun ω ↦ Z i' ω * Z i ω := by
        funext ω; simp [g, Z, mul_assoc]
      rw [heq]
      exact hZ_mul_int i' i
    have hmul_eq : (fun ω ↦ Z i' ω * Z i ω) = fun ω ↦ g ω * d s i ω := by
      funext ω; simp [g, Z, mul_assoc]
    rw [hmul_eq]
    exact condExp_mul_zero_of_stronglyMeasurable (hF_le _) hg_sm hd_int hgf_int (hd_cond s i)
  have hpw_sq : ∀ ω : Ω, (∑ i : Fin n, Z i ω) ^ 2 =
      ∑ i : Fin n, Z i ω ^ 2 +
        ∑ i : Fin n, ∑ i' ∈ Finset.univ.erase i, Z i ω * Z i' ω := by
    intro ω
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.add_sum_erase Finset.univ (fun i' ↦ Z i ω * Z i' ω) (Finset.mem_univ i), sq]
  have hint_expand : ∫ ω, (∑ i : Fin n, Z i ω) ^ 2 ∂P = ∑ i : Fin n, ∫ ω, Z i ω ^ 2 ∂P := by
    simp_rw [hpw_sq]
    have hi1 : Integrable (fun ω ↦ ∑ i : Fin n, Z i ω ^ 2) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ by
        simpa only [sq] using hZ_mul_int i i
    have hi2 : Integrable (fun ω ↦ ∑ i : Fin n, ∑ i' ∈ Finset.univ.erase i, Z i ω * Z i' ω) P :=
      integrable_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum _ fun i' _ ↦ hZ_mul_int i i'
    rw [integral_add hi1 hi2, integral_finsetSum Finset.univ fun i _ ↦ by
      simpa only [sq] using hZ_mul_int i i]
    have hzero : ∫ ω, ∑ i : Fin n, ∑ i' ∈ Finset.univ.erase i, Z i ω * Z i' ω ∂P = 0 := by
      rw [integral_finsetSum Finset.univ fun i _ ↦
        integrable_finsetSum _ fun i' _ ↦ hZ_mul_int i i']
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [integral_finsetSum _ fun i' _ ↦ hZ_mul_int i i']
      refine Finset.sum_eq_zero fun i' hi' ↦ ?_
      exact h_orth i' i (Finset.ne_of_mem_erase hi')
    rw [hzero, add_zero]
  have hpw_bound : ∀ ω : Ω, ∑ i : Fin n, Z i ω ^ 2 ≤ (n : ℝ) * C ^ 4 * ‖L‖ ^ 2 := by
    intro ω
    let v : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun j : Fin n ↦ d s' j ω
    have hv_sq : ‖v‖ ^ 2 ≤ (n : ℝ) * C ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      calc ∑ j : Fin n, ‖v j‖ ^ 2
          = ∑ j : Fin n, d s' j ω ^ 2 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            simp [v, Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ _j : Fin n, C ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [← sq_abs (d s' j ω)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hd_bound s' j ω) 2
        _ = (n : ℝ) * C ^ 2 := by simp [Finset.sum_const]
    have hS_sq : ∑ i : Fin n, S i ω ^ 2 ≤ ‖L‖ ^ 2 * ‖v‖ ^ 2 := by
      have hop := (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) L).le_opNorm v
      rw [← Matrix.cstar_norm_def L] at hop
      have hsq1 : (‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) L v‖) ^ 2 ≤
          (‖L‖ * ‖v‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hop 2
      have hnorm_S : ∑ i : Fin n, S i ω ^ 2 =
          ‖Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) L v‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp [S, v, Matrix.mulVec, dotProduct, Real.norm_eq_abs, sq_abs]
      rw [hnorm_S]
      exact hsq1.trans_eq (by ring)
    calc ∑ i : Fin n, Z i ω ^ 2
        = ∑ i : Fin n, S i ω ^ 2 * d s i ω ^ 2 := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          simp only [Z]; ring
      _ ≤ ∑ i : Fin n, S i ω ^ 2 * C ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
            (by rw [← sq_abs (d s i ω)]; exact pow_le_pow_left₀ (abs_nonneg _) (hd_bound s i ω) 2)
            (sq_nonneg _)
      _ = C ^ 2 * ∑ i : Fin n, S i ω ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
      _ ≤ C ^ 2 * (‖L‖ ^ 2 * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hS_sq (sq_nonneg C)
      _ ≤ C ^ 2 * (‖L‖ ^ 2 * ((n : ℝ) * C ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv_sq (sq_nonneg _)) (sq_nonneg C)
      _ = (n : ℝ) * C ^ 4 * ‖L‖ ^ 2 := by ring
  rw [hint_expand, ← integral_finsetSum Finset.univ fun i _ ↦ by
    simpa only [sq] using hZ_mul_int i i]
  calc ∫ ω, ∑ i : Fin n, Z i ω ^ 2 ∂P
      ≤ ∫ _ω, ((n : ℝ) * C ^ 4 * ‖L‖ ^ 2) ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun ω ↦ Finset.sum_nonneg fun i _ ↦
          sq_nonneg _) (integrable_const _) (ae_of_all _ hpw_bound)
    _ = (n : ℝ) * C ^ 4 * ‖L‖ ^ 2 := by simp

private lemma tendsto_l1_diag_offset_nonneg_lln {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hX : IsTwoSidedStationary X P)
    (hX_L2 : MemLp (X 0) 2 P)
    (hX_cov : ∀ k : ℤ, P[fun ω ↦ X 0 ω * X k ω | pastTailSigma X] =ᵐ[P]
      fun _ ↦ ∫ ω, X 0 ω * X k ω ∂P)
    {C : ℝ} (hC : 0 ≤ C) (W : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ n i j, |W n i j| ≤ C) {k : ℤ} (_hk : 0 ≤ k) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, |∑ i : Fin n, ∑ j : Fin n,
      (if (j.val : ℤ) - (i.val : ℤ) = k then W n i j else 0) *
        (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P)| ∂P)
      atTop (𝓝 0) := by
  let γ : ℝ := ∫ ω', X 0 ω' * X k ω' ∂P
  let X' : ℤ → Ω → ℝ := fun s ω ↦ X (s - 1) ω
  let V : ℤ → Ω → ℝ := fun t ω ↦ X' (t - k) ω * X' t ω - γ
  have hX'_meas : ∀ s : ℤ, Measurable (X' s) := fun s ↦ hX.1 (s - 1)
  have hX'_stat : IsTwoSidedStationary X' P := by
    refine ⟨hX'_meas, fun m ↦ ?_⟩
    have hshift : Measurable (fun (x : ℤ → ℝ) s ↦ x (s - 1)) :=
      Measurable.of_eval fun s ↦ measurable_pi_apply (s - 1)
    rw [show (fun ω s ↦ X' (s + m) ω) =
        (fun (x : ℤ → ℝ) s ↦ x (s - 1)) ∘ (fun ω s ↦ X (s + m) ω) by
          funext ω s; simp [X', add_sub_right_comm],
      show (fun ω s ↦ X' s ω) =
        (fun (x : ℤ → ℝ) s ↦ x (s - 1)) ∘ (fun ω s ↦ X s ω) from rfl,
      ← Measure.map_map hshift (Measurable.of_eval fun s ↦ hX.1 (s + m)),
      ← Measure.map_map hshift hX.measurable_path, hX.2 m]
  have hX_memLp : ∀ m : ℤ, MemLp (X m) 2 P := fun m ↦
    (identDistrib_of_isTwoSidedStationary hX m).symm.memLp_snd hX_L2
  have hV_stat : IsTwoSidedStationary V P := by
    refine ⟨fun t ↦ ((hX'_meas (t - k)).mul (hX'_meas t)).sub_const γ, fun m ↦ ?_⟩
    have hΦ : Measurable (fun (x : ℤ → ℝ) t ↦ x (t - k) * x t - γ) :=
      Measurable.of_eval fun t ↦
        ((measurable_pi_apply (X := fun _ : ℤ ↦ ℝ) (t - k)).mul
          (measurable_pi_apply (X := fun _ : ℤ ↦ ℝ) t)).sub_const γ
    rw [show (fun ω t ↦ V (t + m) ω) =
        (fun (x : ℤ → ℝ) t ↦ x (t - k) * x t - γ) ∘ (fun ω t ↦ X' (t + m) ω) by
          funext ω t; simp [V, add_sub_right_comm],
      show (fun ω t ↦ V t ω) =
        (fun (x : ℤ → ℝ) t ↦ x (t - k) * x t - γ) ∘ (fun ω t ↦ X' t ω) from rfl,
      ← Measure.map_map hΦ (Measurable.of_eval fun t ↦ hX'_meas (t + m)),
      ← Measure.map_map hΦ hX'_stat.measurable_path, hX'_stat.2 m]
  have hV_int : Integrable (V 0) P := by
    have hV0_eq : V 0 = fun ω ↦ X (-k - 1) ω * X (-1) ω - γ := by
      funext ω; simp [V, X']
    rw [hV0_eq]
    exact ((hX_memLp (-k - 1)).integrable_mul (hX_memLp (-1))).sub (integrable_const γ)
  have hV_adapt : ∀ t : ℤ, Measurable[pastSigmaInt X' t] (V t) := fun t ↦
    ((measurable_pastSigmaInt_of_le X' (by omega : t - k ≤ t)).mul
      (measurable_pastSigmaInt_of_le X' le_rfl)).sub_const γ
  have htail_eq : pastTailSigma X' = pastTailSigma X := by
    have h1 : pastTailSigma X' = MeasurableSpace.comap (fun ω s ↦ X (s + (-1)) ω)
        (pastTailSigma (fun j (x : ℤ → ℝ) ↦ x j)) := by
      simpa [X', sub_eq_add_neg] using pastTailSigma_eq_comap_shift X' 0
    exact h1.trans (pastTailSigma_eq_comap_shift X (-1)).symm
  have hV_tail : P[V 0 | pastTailSigma X'] =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    let Φ : (ℤ → ℝ) → ℝ := fun x ↦ x 0 * x k
    have hΦ_meas : Measurable Φ :=
      (measurable_pi_apply (0 : ℤ)).mul (measurable_pi_apply k)
    have hΦ_int : Integrable (fun ω ↦ Φ (fun s ↦ X s ω)) P :=
      (hX_memLp 0).integrable_mul (hX_memLp k)
    have hshift := condExp_tail_shift_eq_const hX hΦ_meas hΦ_int (hX_cov k) (-k - 1)
    have hV0_eq : V 0 = fun ω ↦ X (-k - 1) ω * X (-1) ω - γ := by
      funext ω; simp [V, X']
    have hidx : (fun ω ↦ Φ (fun s ↦ X (s + (-k - 1)) ω)) = X (-k - 1) * X (-1) := by
      funext ω
      simp only [Φ, Pi.mul_apply, zero_add]
      rw [show k + (-k - 1) = (-1 : ℤ) by omega]
    rw [hidx] at hshift
    rw [htail_eq, hV0_eq]
    have hsub := condExp_sub ((hX_memLp (-k - 1)).integrable_mul (hX_memLp (-1)))
      (integrable_const γ) (pastTailSigma X)
    have hconst := condExp_const (μ := P) (pastTailSigma_le _ X hX.1) γ
    filter_upwards [hsub, hshift] with ω h1 h2
    have h1' : P[X (-k - 1) * X (-1) - fun _ ↦ γ | pastTailSigma X] ω =
        P[X (-k - 1) * X (-1) | pastTailSigma X] ω - P[fun _ ↦ γ | pastTailSigma X] ω := h1
    change P[X (-k - 1) * X (-1) - fun _ ↦ γ | pastTailSigma X] ω = 0
    rw [h1', h2, hconst]
    simp only [γ, Φ, sub_self]
  let w : ℕ → ℕ → ℝ := fun n j ↦
    if h1 : (k : ℤ) ≤ (j : ℤ) then
      if h2 : j < n then W n ⟨((j : ℤ) - k).toNat, by omega⟩ ⟨j, h2⟩ else 0
    else 0
  have hw : ∀ n j, |w n j| ≤ C := fun n j ↦ by
    dsimp only [w]
    split_ifs
    · exact hW n _ _
    all_goals simp [hC]
  have hmain := tendsto_integral_abs_weighted_sum_of_condExp_tail_eq hX'_meas hV_stat hV_adapt
    (memLp_one_iff_integrable.mpr hV_int) hV_tail (w := w) (C := C) hw
  have hrew : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, |∑ i : Fin n, ∑ j : Fin n,
        (if (j.val : ℤ) - (i.val : ℤ) = k then W n i j else 0) *
          (X (i.val : ℤ) ω * X (j.val : ℤ) ω - γ)| ∂P) =
      (fun n : ℕ ↦ ∫ ω, |(1 / (n : ℝ)) *
        ∑ m : Fin n, w n m.val * (V (m.val + 1) ω - 0)| ∂P) := by
    funext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      conv_lhs => rw [← abs_of_pos (inv_pos.mpr hn_pos), ← abs_mul, ← one_div]
      congr 2
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hV_val : V ((j.val : ℤ) + 1) ω - 0 = X ((j.val : ℤ) - k) ω * X (j.val : ℤ) ω - γ := by
        dsimp only [V, X']
        rw [show (j.val : ℤ) + 1 - k - 1 = (j.val : ℤ) - k by omega, add_sub_cancel_right, sub_zero]
      rw [hV_val]
      by_cases hj : (k : ℤ) ≤ (j.val : ℤ)
      · have hwj : w n j.val = W n ⟨((j.val : ℤ) - k).toNat, by omega⟩ j := by
          dsimp only [w]
          rw [dite_eq_left hj, dite_eq_left j.isLt]
        rw [hwj]
        let i₀ : Fin n := ⟨((j.val : ℤ) - k).toNat, by omega⟩
        rw [Finset.sum_eq_single i₀]
        · have hi₀ : (i₀.val : ℤ) = (j.val : ℤ) - k := by dsimp [i₀]; omega
          simp [i₀, hi₀]
        · intro i _ hne
          have hj_ne : (j.val : ℤ) - (i.val : ℤ) ≠ k :=
            fun heq ↦ hne (Fin.ext (by dsimp [i₀]; omega))
          simp [hj_ne]
        · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
      · have hwj : w n j.val = 0 := by dsimp only [w]; rw [dite_eq_right hj]
        rw [hwj, zero_mul]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hj_ne : (j.val : ℤ) - (i.val : ℤ) ≠ k := by omega
        simp [hj_ne]
  rw [hrew]
  exact hmain

lemma tendsto_l1_diag_offset_lln {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℤ → Ω → ℝ} (hX : IsTwoSidedStationary X P)
    (hX_L2 : MemLp (X 0) 2 P)
    (hX_cov : ∀ k : ℤ, P[fun ω ↦ X 0 ω * X k ω | pastTailSigma X] =ᵐ[P]
      fun _ ↦ ∫ ω, X 0 ω * X k ω ∂P)
    {C : ℝ} (hC : 0 ≤ C) (W : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ)
    (hW : ∀ n i j, |W n i j| ≤ C) (k : ℤ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, |∑ i : Fin n, ∑ j : Fin n,
      (if (j.val : ℤ) - (i.val : ℤ) = k then W n i j else 0) *
        (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P)| ∂P)
      atTop (𝓝 0) := by
  rcases le_total 0 k with hk | hk
  · exact tendsto_l1_diag_offset_nonneg_lln hX hX_L2 hX_cov hC W hW hk
  · have hnk : 0 ≤ -k := by omega
    let Wt : ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ := fun n ↦ (W n)ᵀ
    have hWt : ∀ n i j, |Wt n i j| ≤ C := fun n i j ↦ hW n j i
    have hmain := tendsto_l1_diag_offset_nonneg_lln hX hX_L2 hX_cov hC Wt hWt hnk
    have hgamma : ∫ ω', X 0 ω' * X k ω' ∂P = ∫ ω', X 0 ω' * X (-k) ω' ∂P := by
      let π₁ : Ω → (ℤ → ℝ) := fun ω s ↦ X s ω
      let π₂ : Ω → (ℤ → ℝ) := fun ω s ↦ X (s + k) ω
      have hπ₁ : Measurable π₁ := hX.measurable_path
      have hπ₂ : Measurable π₂ := Measurable.of_eval fun s ↦ hX.1 (s + k)
      let Φ : (ℤ → ℝ) → ℝ := fun x ↦ x 0 * x (-k)
      have hΦ_meas : Measurable Φ := (measurable_pi_apply 0).mul (measurable_pi_apply (-k))
      have hcomp₁ : (fun ω ↦ X 0 ω * X (-k) ω) = Φ ∘ π₁ := by funext ω; simp [Φ, π₁]
      have hcomp₂ : (fun ω ↦ X 0 ω * X k ω) = Φ ∘ π₂ := by
        funext ω
        simp only [Function.comp_apply, Φ, π₂, zero_add]
        rw [show -k + k = (0 : ℤ) by omega, mul_comm]
      rw [hcomp₂, hcomp₁]
      change (∫ ω, Φ (π₂ ω) ∂P) = ∫ ω, Φ (π₁ ω) ∂P
      rw [← integral_map hπ₂.aemeasurable hΦ_meas.aestronglyMeasurable,
        ← integral_map hπ₁.aemeasurable hΦ_meas.aestronglyMeasurable, hX.2 k]
    have hrew : (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, |∑ i : Fin n, ∑ j : Fin n,
          (if (j.val : ℤ) - (i.val : ℤ) = k then W n i j else 0) *
            (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X k ω' ∂P)| ∂P) =
        (fun n : ℕ ↦ (n : ℝ)⁻¹ * ∫ ω, |∑ i : Fin n, ∑ j : Fin n,
          (if (j.val : ℤ) - (i.val : ℤ) = -k then Wt n i j else 0) *
            (X (i.val : ℤ) ω * X (j.val : ℤ) ω - ∫ ω', X 0 ω' * X (-k) ω' ∂P)| ∂P) := by
      funext n
      congr 1
      refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
      dsimp only
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      have heq_iff : ((j.val : ℤ) - (i.val : ℤ) = k) ↔ ((i.val : ℤ) - (j.val : ℤ) = -k) := by omega
      simp only [Wt, Matrix.transpose_apply, heq_iff, hgamma]
      ring
    rw [hrew]
    exact hmain

lemma abs_min_max_le {R : ℝ} (hR : 0 ≤ R) (x : ℝ) :
    |min R (max (-R) x)| ≤ R := by
  rw [abs_le]
  exact ⟨le_min (by linarith) (le_max_left _ _), min_le_left _ _⟩

lemma min_max_eq_of_abs_le {R x : ℝ} (hx : |x| ≤ R) :
    min R (max (-R) x) = x := by
  rw [abs_le] at hx
  rw [max_eq_right hx.1, min_eq_right hx.2]

lemma integral_sq_condExp_le_integral_sq {Ω : Type*} {m : MeasurableSpace Ω}
    [mΩ : MeasurableSpace Ω] {P : Measure Ω} (_hm : m ≤ mΩ)
    {f : Ω → ℝ} (hf : MemLp f 2 P) :
    ∫ ω, P[f | m] ω ^ 2 ∂P ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hcond : MemLp (P[f | m]) 2 P := hf.condExp one_le_two
  have hnorm : eLpNorm (P[f | m]) 2 P ≤ eLpNorm f 2 P :=
    eLpNorm_condExp_le_eLpNorm (μ := P) (m := m) (m0 := mΩ) f one_le_two
  have hreal : (eLpNorm (P[f | m]) 2 P).toReal ≤ (eLpNorm f 2 P).toReal :=
    ENNReal.toReal_mono hf.eLpNorm_ne_top hnorm
  have hsq1 : ∫ ω, P[f | m] ω ^ 2 ∂P = ((eLpNorm (P[f | m]) 2 P).toReal) ^ 2 := by
    rw [← Lp.norm_toLp _ hcond, hcond.norm_toLp_sq]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  have hsq2 : ∫ ω, f ω ^ 2 ∂P = ((eLpNorm f 2 P).toReal) ^ 2 := by
    rw [← Lp.norm_toLp _ hf, hf.norm_toLp_sq]
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs, sq_abs])
  rw [hsq1, hsq2]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg hreal 2

lemma integrable_realQuadForm_of_memLp {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) {U : Fin n → Ω → ℝ} (hU : ∀ i, MemLp (U i) 2 P) :
    Integrable (fun ω ↦ realQuadForm M (fun i ↦ U i ω)) P := by
  simp_rw [realQuadForm_apply]
  exact integrable_finsetSum Finset.univ fun i _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (((hU i).integrable_mul (hU j)).const_mul (M i j)).congr
        (ae_of_all _ fun ω ↦ by simp [mul_assoc])

lemma l1_bilinearForm_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (U V : Fin n → Ω → ℝ) (BU BV : ℝ)
    (hBU0 : 0 ≤ BU) (hBV0 : 0 ≤ BV)
    (hU : ∀ i, MemLp (U i) 2 P) (hV : ∀ i, MemLp (V i) 2 P)
    (hBU : ∀ i, ∫ ω, U i ω ^ 2 ∂P ≤ BU ^ 2)
    (hBV : ∀ i, ∫ ω, V i ω ^ 2 ∂P ≤ BV ^ 2) :
    ∫ ω, |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω * V j ω| ∂P ≤
      (n : ℝ) * ‖M‖ * BU * BV := by
  have hint1 : Integrable (fun ω ↦ |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω * V j ω|) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (((hU i).integrable_mul (hV j)).const_mul (M i j)).congr
        (ae_of_all _ fun ω ↦ by simp [mul_assoc])).abs
  have hsumU : Integrable (fun ω ↦ ∑ i : Fin n, U i ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hU i).integrable_sq
  have hsumV : Integrable (fun ω ↦ ∑ i : Fin n, V i ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun i _ ↦ (hV i).integrable_sq
  have hbound_t : ∀ t : ℝ, t ≠ 0 →
      ∫ ω, |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω * V j ω| ∂P ≤
        ‖M‖ * ((t ^ 2 / 2) * ((n : ℝ) * BU ^ 2) + ((t ^ 2)⁻¹ / 2) * ((n : ℝ) * BV ^ 2)) := by
    intro t ht
    let rhs : Ω → ℝ := fun ω ↦
      ‖M‖ * ((t ^ 2 / 2) * ∑ i : Fin n, U i ω ^ 2 + ((t ^ 2)⁻¹ / 2) * ∑ i : Fin n, V i ω ^ 2)
    have hrhs_int : Integrable rhs P :=
      ((hsumU.const_mul (t ^ 2 / 2)).add (hsumV.const_mul ((t ^ 2)⁻¹ / 2))).const_mul ‖M‖
    have hpw : ∀ ω : Ω, |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω * V j ω| ≤ rhs ω := by
      intro ω
      let a : ℝ := Real.sqrt (∑ i : Fin n, U i ω ^ 2)
      let b : ℝ := Real.sqrt (∑ i : Fin n, V i ω ^ 2)
      have ha_sq : a ^ 2 = ∑ i : Fin n, U i ω ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hb_sq : b ^ 2 = ∑ i : Fin n, V i ω ^ 2 :=
        Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hab : a * b ≤ (t ^ 2 / 2) * a ^ 2 + ((t ^ 2)⁻¹ / 2) * b ^ 2 := by
        have hsq' : t ^ 2 / 2 * a ^ 2 + (t ^ 2)⁻¹ / 2 * b ^ 2 - a * b =
            (t * a - t⁻¹ * b) ^ 2 / 2 := by
          field_simp; ring
        linarith [sq_nonneg (t * a - t⁻¹ * b)]
      rw [ha_sq, hb_sq] at hab
      exact (abs_bilinearForm_le M (U · ω) (V · ω)).trans
        (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hab (norm_nonneg M))
    have hint_rhs : ∫ ω, rhs ω ∂P ≤
        ‖M‖ * ((t ^ 2 / 2) * ((n : ℝ) * BU ^ 2) + ((t ^ 2)⁻¹ / 2) * ((n : ℝ) * BV ^ 2)) := by
      have hrhs_eq : ∫ ω, rhs ω ∂P =
          ‖M‖ * ((t ^ 2 / 2) * (∑ i : Fin n, ∫ ω, U i ω ^ 2 ∂P) +
            ((t ^ 2)⁻¹ / 2) * (∑ i : Fin n, ∫ ω, V i ω ^ 2 ∂P)) := by
        dsimp only [rhs]
        rw [integral_const_mul, integral_add (hsumU.const_mul _) (hsumV.const_mul _),
          integral_const_mul, integral_const_mul,
          integral_finsetSum Finset.univ fun i _ ↦ (hU i).integrable_sq,
          integral_finsetSum Finset.univ fun i _ ↦ (hV i).integrable_sq]
      rw [hrhs_eq]
      refine mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hBU i).trans_eq
          (by simp [Finset.sum_const])) (by positivity))
        (mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun i _ ↦ hBV i).trans_eq
          (by simp [Finset.sum_const])) (by positivity))) (norm_nonneg M)
    exact (integral_mono hint1 hrhs_int hpw).trans hint_rhs
  rcases eq_or_lt_of_le hBU0 with rfl | hBU_pos
  · have hU_ae0 : ∀ i : Fin n, U i =ᵐ[P] 0 := by
      intro i
      have hsq0 : ∫ ω, U i ω ^ 2 ∂P = 0 :=
        le_antisymm (by simpa using hBU i) (integral_nonneg fun _ ↦ sq_nonneg _)
      have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (hU i).integrable_sq).mp hsq0
      filter_upwards [hae] with ω hω
      simpa using hω
    have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, U i ω = 0 := ae_all_iff.mpr hU_ae0
    have hz : ∫ ω, |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω * V j ω| ∂P = 0 := by
      have hae0 : (fun ω ↦ |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω * V j ω|) =ᵐ[P] 0 := by
        filter_upwards [hall] with ω hω
        simp [hω]
      rw [integral_congr_ae hae0]
      simp
    rw [hz]
    simp
  · rcases eq_or_lt_of_le hBV0 with rfl | hBV_pos
    · have hV_ae0 : ∀ i : Fin n, V i =ᵐ[P] 0 := by
        intro i
        have hsq0 : ∫ ω, V i ω ^ 2 ∂P = 0 :=
          le_antisymm (by simpa using hBV i) (integral_nonneg fun _ ↦ sq_nonneg _)
        have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
          (hV i).integrable_sq).mp hsq0
        filter_upwards [hae] with ω hω
        simpa using hω
      have hall : ∀ᵐ ω ∂P, ∀ i : Fin n, V i ω = 0 := ae_all_iff.mpr hV_ae0
      have hz : ∫ ω, |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω * V j ω| ∂P = 0 := by
        have hae0 : (fun ω ↦ |∑ i : Fin n, ∑ j : Fin n, M i j * U i ω * V j ω|) =ᵐ[P] 0 := by
          filter_upwards [hall] with ω hω
          simp [hω]
        rw [integral_congr_ae hae0]
        simp
      rw [hz]
      simp
    · let t : ℝ := Real.sqrt (BV / BU)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hBV_pos hBU_pos)
      have ht_sq : t ^ 2 = BV / BU := Real.sq_sqrt (div_pos hBV_pos hBU_pos).le
      have h1 := hbound_t t ht_pos.ne'
      rw [ht_sq] at h1
      refine h1.trans_eq ?_
      field_simp [hBU_pos.ne', hBV_pos.ne']
      ring

lemma l1_realQuadForm_sub_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n : ℕ}
    (M : Matrix (Fin n) (Fin n) ℝ) (U V : Fin n → Ω → ℝ) (BU BV Bdiff : ℝ)
    (hBU0 : 0 ≤ BU) (hBV0 : 0 ≤ BV) (hBdiff0 : 0 ≤ Bdiff)
    (hU : ∀ i, MemLp (U i) 2 P) (hV : ∀ i, MemLp (V i) 2 P)
    (hBU : ∀ i, ∫ ω, U i ω ^ 2 ∂P ≤ BU ^ 2)
    (hBV : ∀ i, ∫ ω, V i ω ^ 2 ∂P ≤ BV ^ 2)
    (hdiff : ∀ i, ∫ ω, (U i ω - V i ω) ^ 2 ∂P ≤ Bdiff ^ 2) :
    ∫ ω, |realQuadForm M (fun i ↦ U i ω) - realQuadForm M (fun i ↦ V i ω)| ∂P ≤
      (n : ℝ) * ‖M‖ * Bdiff * (BU + BV) := by
  let D : Fin n → Ω → ℝ := fun i ω ↦ U i ω - V i ω
  have hD : ∀ i, MemLp (D i) 2 P := fun i ↦ (hU i).sub (hV i)
  have h1 := l1_bilinearForm_le M D U Bdiff BU hBdiff0 hBU0 hD hU hdiff hBU
  have h2 := l1_bilinearForm_le M V D BV Bdiff hBV0 hBdiff0 hV hD hBV hdiff
  have hint1 : Integrable (fun ω ↦ |∑ i : Fin n, ∑ j : Fin n, M i j * D i ω * U j ω|) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (((hD i).integrable_mul (hU j)).const_mul (M i j)).congr
        (ae_of_all _ fun ω ↦ by simp [mul_assoc])).abs
  have hint2 : Integrable (fun ω ↦ |∑ i : Fin n, ∑ j : Fin n, M i j * V i ω * D j ω|) P :=
    (integrable_finsetSum Finset.univ fun i _ ↦ integrable_finsetSum Finset.univ fun j _ ↦
      (((hV i).integrable_mul (hD j)).const_mul (M i j)).congr
        (ae_of_all _ fun ω ↦ by simp [mul_assoc])).abs
  have hsplit : (fun ω ↦ |realQuadForm M (fun i ↦ U i ω) - realQuadForm M (fun i ↦ V i ω)|) =
      fun ω ↦ |(∑ i : Fin n, ∑ j : Fin n, M i j * D i ω * U j ω) +
        (∑ i : Fin n, ∑ j : Fin n, M i j * V i ω * D j ω)| := by
    funext ω
    congr 1
    simp only [realQuadForm_apply, D, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsplit]
  calc ∫ ω, |(∑ i : Fin n, ∑ j : Fin n, M i j * D i ω * U j ω) +
          (∑ i : Fin n, ∑ j : Fin n, M i j * V i ω * D j ω)| ∂P
      ≤ ∫ ω, (|∑ i : Fin n, ∑ j : Fin n, M i j * D i ω * U j ω| +
          |∑ i : Fin n, ∑ j : Fin n, M i j * V i ω * D j ω|) ∂P :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (hint1.add hint2) (ae_of_all _ fun ω ↦ abs_add_le _ _)
    _ = (∫ ω, |∑ i : Fin n, ∑ j : Fin n, M i j * D i ω * U j ω| ∂P) +
          (∫ ω, |∑ i : Fin n, ∑ j : Fin n, M i j * V i ω * D j ω| ∂P) :=
        integral_add hint1 hint2
    _ ≤ (n : ℝ) * ‖M‖ * Bdiff * BU + (n : ℝ) * ‖M‖ * BV * Bdiff := add_le_add h1 h2
    _ = (n : ℝ) * ‖M‖ * Bdiff * (BU + BV) := by ring

lemma nearDiag_Emat_realQuadForm_abs_le {n q m₀ : ℕ} (hq : 0 < q) (hm₀ : m₀ ≤ q)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : ‖A‖ ≤ 1)
    {V : Fin n → ℝ} {CV : ℝ} (hCV : 0 ≤ CV) (hV : ∀ i, |V i| ≤ CV) :
    |realQuadForm (Matrix.of fun i j : Fin n ↦
        if Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) ≤ m₀ then
          (A - A ⊙ blockAvgMask q n) i j
        else 0) V| ≤
      (n : ℝ) * (2 * (m₀ : ℝ) + 1) * ((m₀ : ℝ) / q) * CV ^ 2 := by
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j : Fin n ↦
    if Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) ≤ m₀ then (A - A ⊙ blockAvgMask q n) i j else 0
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hM_bd : ∀ i j : Fin n, |M i j| ≤ (m₀ : ℝ) / q := by
    intro i j
    dsimp only [M, Matrix.of_apply]
    split_ifs with hij
    · have hA_ij : |A i j| ≤ 1 := (abs_apply_le_l2OpNorm A i j).trans hA
      have hmask : |1 - blockAvgMask q n i j| ≤ (m₀ : ℝ) / q := by
        simp only [blockAvgMask_apply, hq.ne', ↓reduceIte]
        have hij_abs : |(i.val : ℤ) - (j.val : ℤ)| ≤ (m₀ : ℤ) := by
          rw [abs_sub_comm, Int.abs_eq_natAbs]
          exact Int.ofNat_le.mpr hij
        have hq_abs : |(i.val : ℤ) - (j.val : ℤ)| ≤ (q : ℤ) := hij_abs.trans (Int.ofNat_le.mpr hm₀)
        have hdiv_le : (|(i.val : ℤ) - (j.val : ℤ)| : ℝ) / q ≤ 1 := by
          rw [div_le_one hq_pos]
          exact_mod_cast hq_abs
        have hnn : 0 ≤ 1 - (|(i.val : ℤ) - (j.val : ℤ)| : ℝ) / q := sub_nonneg.mpr hdiv_le
        rw [max_eq_left hnn, sub_sub_cancel, abs_div, abs_abs, abs_of_pos hq_pos]
        have habs_le : (|(i.val : ℤ) - (j.val : ℤ)| : ℝ) ≤ m₀ := by exact_mod_cast hij_abs
        exact div_le_div_of_nonneg_right habs_le hq_pos.le
      rw [Matrix.sub_apply, Matrix.hadamard_apply,
        show A i j - A i j * blockAvgMask q n i j = A i j * (1 - blockAvgMask q n i j) by ring,
        abs_mul]
      exact (mul_le_mul hA_ij hmask (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    · rw [abs_zero]; positivity
  rw [realQuadForm_apply]
  calc |∑ i : Fin n, ∑ j : Fin n, M i j * V i * V j|
      ≤ ∑ i : Fin n, |∑ j : Fin n, M i j * V i * V j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, |M i j * V i * V j| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin n, (2 * (m₀ : ℝ) + 1) * ((m₀ : ℝ) / q) * CV ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        let Si : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦
          Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) ≤ m₀
        have hsplit : ∑ j : Fin n, |M i j * V i * V j| = ∑ j ∈ Si, |M i j * V i * V j| := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun j : Fin n ↦ Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) ≤ m₀)]
          have hz : ∑ j ∈ Finset.univ.filter (fun j : Fin n ↦
              ¬ Int.natAbs ((j.val : ℤ) - (i.val : ℤ)) ≤ m₀), |M i j * V i * V j| = 0 :=
            Finset.sum_eq_zero fun j hj ↦ by
              have hnot := (Finset.mem_filter.mp hj).2
              simp [M, hnot]
          rw [hz, add_zero]
        have hSi_bounds : ∀ j ∈ Si,
            0 ≤ (j.val : ℤ) - (i.val : ℤ) + (m₀ : ℤ) ∧
              (j.val : ℤ) - (i.val : ℤ) + (m₀ : ℤ) ≤ 2 * (m₀ : ℤ) := by
          intro j hj
          have habs : |(j.val : ℤ) - (i.val : ℤ)| ≤ (m₀ : ℤ) := by
            rw [Int.abs_eq_natAbs]
            exact Int.ofNat_le.mpr (Finset.mem_filter.mp hj).2
          rw [abs_le] at habs
          exact ⟨by omega, by omega⟩
        have hcard : Si.card ≤ 2 * m₀ + 1 := by
          have hinj : Si.card ≤ (Finset.univ : Finset (Fin (2 * m₀ + 1))).card := by
            refine Finset.card_le_card_of_injOn
              (fun j : Fin n ↦ if hj : j ∈ Si then
                ⟨((j.val : ℤ) - (i.val : ℤ) + (m₀ : ℤ)).toNat, by
                  obtain ⟨h1, h2⟩ := hSi_bounds j hj; omega⟩
                else ⟨0, by omega⟩)
              (fun _ _ ↦ Finset.mem_univ _) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
            have hj₁' : j₁ ∈ Si := hj₁
            have hj₂' : j₂ ∈ Si := hj₂
            simp only [hj₁', ↓reduceDIte, hj₂'] at h
            obtain ⟨h1a, _⟩ := hSi_bounds j₁ hj₁'
            obtain ⟨h1b, _⟩ := hSi_bounds j₂ hj₂'
            have hval : ((j₁.val : ℤ) - (i.val : ℤ) + (m₀ : ℤ)).toNat =
                ((j₂.val : ℤ) - (i.val : ℤ) + (m₀ : ℤ)).toNat := Fin.val_eq_of_eq h
            exact Fin.ext (by omega)
          simpa using hinj
        rw [hsplit]
        calc ∑ j ∈ Si, |M i j * V i * V j|
            ≤ ∑ _j ∈ Si, ((m₀ : ℝ) / q) * CV ^ 2 := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul, sq, ← mul_assoc]
              have hmq : (0 : ℝ) ≤ (m₀ : ℝ) / q := by positivity
              exact mul_le_mul (mul_le_mul (hM_bd i j) (hV i) (abs_nonneg _) hmq)
                (hV j) (abs_nonneg _) (by positivity)
          _ = (Si.card : ℝ) * (((m₀ : ℝ) / q) * CV ^ 2) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (2 * (m₀ : ℝ) + 1) * (((m₀ : ℝ) / q) * CV ^ 2) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast hcard
          _ = (2 * (m₀ : ℝ) + 1) * ((m₀ : ℝ) / q) * CV ^ 2 := by ring
    _ = (n : ℝ) * (2 * (m₀ : ℝ) + 1) * ((m₀ : ℝ) / q) * CV ^ 2 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring

lemma eLpNorm_realQuadForm_strictSubDiag_le {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : ℤ → MeasurableSpace Ω} (hF_le : ∀ k, F k ≤ mΩ) (hF_mono : Monotone F)
    {n m : ℕ} (M : Matrix (Fin n) (Fin n) ℝ)
    {d : Fin m → Fin n → Ω → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hd_sm : ∀ s : Fin m, ∀ i : Fin n, StronglyMeasurable[F ((i.val : ℤ) - s.val)] (d s i))
    (hd_bound : ∀ s : Fin m, ∀ i ω, |d s i ω| ≤ C)
    (hd_cond : ∀ s : Fin m, ∀ i : Fin n, P[d s i | F ((i.val : ℤ) - s.val - 1)] =ᵐ[P] 0) :
    ∫ ω, |∑ i : Fin n, ∑ j : Fin n,
        (M ⊙ strictSubDiagMask n (m : ℤ)) i j *
          (∑ s : Fin m, d s i ω) * (∑ s' : Fin m, d s' j ω)| ∂P ≤
      (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C ^ 2 *
        ((Nat.log 2 (2 * n + 2 * m + 1) + 1 : ℕ) : ℝ) * ‖M‖ := by
  let L : Matrix (Fin n) (Fin n) ℝ := M ⊙ strictSubDiagMask n (m : ℤ)
  have hdecomp : ∀ ω : Ω,
      (∑ i : Fin n, ∑ j : Fin n, L i j * (∑ s : Fin m, d s i ω) * (∑ s' : Fin m, d s' j ω)) =
        ∑ s : Fin m, ∑ s' : Fin m, ∑ i : Fin n, (∑ j : Fin n, L i j * d s' j ω) * d s i ω := by
    intro ω
    calc ∑ i : Fin n, ∑ j : Fin n, L i j * (∑ s : Fin m, d s i ω) * (∑ s' : Fin m, d s' j ω)
        = ∑ i : Fin n, ∑ j : Fin n, ∑ s : Fin m, ∑ s' : Fin m,
            L i j * d s i ω * d s' j ω := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
      _ = ∑ i : Fin n, ∑ s : Fin m, ∑ s' : Fin m, ∑ j : Fin n,
            L i j * d s i ω * d s' j ω := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun s _ ↦ Finset.sum_comm
      _ = ∑ s : Fin m, ∑ s' : Fin m, ∑ i : Fin n,
            (∑ j : Fin n, L i j * d s' j ω) * d s i ω := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s' _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hterm : ∀ s s' : Fin m,
      ∫ ω, |∑ i : Fin n, (∑ j : Fin n, L i j * d s' j ω) * d s i ω| ∂P ≤
        Real.sqrt (n : ℝ) * C ^ 2 * ‖L‖ := by
    intro s s'
    let W : Ω → ℝ := fun ω ↦ ∑ i : Fin n, (∑ j : Fin n, L i j * d s' j ω) * d s i ω
    have hW_meas : Measurable W := by
      refine Finset.measurable_sum Finset.univ fun i _ ↦
        (Finset.measurable_sum Finset.univ fun j _ ↦
          measurable_const.mul ((hd_sm s' j).mono (hF_le _)).measurable).mul
          ((hd_sm s i).mono (hF_le _)).measurable
    obtain ⟨B, hB⟩ : ∃ B : ℝ, ∀ ω, |W ω| ≤ B := by
      refine ⟨∑ i : Fin n, (∑ j : Fin n, |L i j| * C) * C, fun ω ↦ ?_⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      rw [abs_mul]
      refine mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hd_bound s' j ω) (abs_nonneg _)))
        (hd_bound s i ω) (abs_nonneg _) (Finset.sum_nonneg fun j _ ↦ by positivity)
    have hW_L2 : MemLp W 2 P := MemLp.of_bound hW_meas.aestronglyMeasurable B (ae_of_all _ hB)
    have hl1_l2 : ∫ ω, |W ω| ∂P ≤ Real.sqrt (∫ ω, W ω ^ 2 ∂P) := by
      simpa only [pow_one, mul_one, Real.norm_eq_abs, sq_abs] using
        (hW_L2.integrable_norm_pow
          two_ne_zero).integral_norm_pow_le_sqrt_integral_norm_pow_two_mul (k := 1) (by simp)
    have hl2 := martingaleDiff_strictSubDiag_l2_le hF_le hF_mono n m s s' M hC hd_sm
      hd_bound hd_cond
    calc ∫ ω, |W ω| ∂P
        ≤ Real.sqrt (∫ ω, W ω ^ 2 ∂P) := hl1_l2
      _ ≤ Real.sqrt ((n : ℝ) * C ^ 4 * ‖L‖ ^ 2) := Real.sqrt_le_sqrt hl2
      _ = Real.sqrt (n : ℝ) * C ^ 2 * ‖L‖ := by
          rw [Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hC 4)),
            Real.sqrt_mul (Nat.cast_nonneg n),
            show C ^ 4 = (C ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg C),
            Real.sqrt_sq (norm_nonneg L)]
  have hL_norm : ‖L‖ ≤ ((Nat.log 2 (2 * n + 2 * m + 1) + 1 : ℕ) : ℝ) * ‖M‖ := by
    simpa [L, Int.natAbs_natCast] using l2OpNorm_hadamard_strictSubDiagMask_le n (m : ℤ) M
  have hsum_int : ∀ s s' : Fin m,
      Integrable (fun ω ↦ |∑ i : Fin n, (∑ j : Fin n, L i j * d s' j ω) * d s i ω|) P := by
    intro s s'
    have heq : (fun ω ↦ |∑ i : Fin n, (∑ j : Fin n, L i j * d s' j ω) * d s i ω|) =
        fun ω ↦ |∑ i : Fin n, ∑ j : Fin n, L i j * d s' j ω * d s i ω| := by
      funext ω
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    rw [heq]
    exact (integrable_finsetSum Finset.univ fun i _ ↦
      integrable_finsetSum Finset.univ fun j _ ↦
        (((MemLp.of_bound (p := 2) ((hd_sm s' j).mono (hF_le _)).aestronglyMeasurable C
          (ae_of_all _ (hd_bound s' j))).integrable_mul
          (MemLp.of_bound (p := 2) ((hd_sm s i).mono (hF_le _)).aestronglyMeasurable C
            (ae_of_all _ (hd_bound s i)))).const_mul (L i j)).congr
          (ae_of_all _ fun ω ↦ by simp only [Pi.mul_apply]; ring)).abs
  calc ∫ ω, |∑ i : Fin n, ∑ j : Fin n, L i j * (∑ s : Fin m, d s i ω) * (∑ s' : Fin m, d s' j ω)| ∂P
      = ∫ ω, |∑ s : Fin m, ∑ s' : Fin m, ∑ i : Fin n,
          (∑ j : Fin n, L i j * d s' j ω) * d s i ω| ∂P := by
        simp_rw [hdecomp]
    _ ≤ ∫ ω, ∑ s : Fin m, ∑ s' : Fin m,
          |∑ i : Fin n, (∑ j : Fin n, L i j * d s' j ω) * d s i ω| ∂P := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ abs_nonneg _)
          (integrable_finsetSum Finset.univ fun s _ ↦
            integrable_finsetSum Finset.univ fun s' _ ↦ hsum_int s s')
          (ae_of_all _ fun ω ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun s _ ↦ Finset.abs_sum_le_sum_abs _ _))
    _ = ∑ s : Fin m, ∑ s' : Fin m,
          ∫ ω, |∑ i : Fin n, (∑ j : Fin n, L i j * d s' j ω) * d s i ω| ∂P := by
        rw [integral_finsetSum Finset.univ fun s _ ↦
          integrable_finsetSum Finset.univ fun s' _ ↦ hsum_int s s']
        refine Finset.sum_congr rfl fun s _ ↦
          integral_finsetSum Finset.univ fun s' _ ↦ hsum_int s s'
    _ ≤ ∑ _s : Fin m, ∑ _s' : Fin m, (Real.sqrt (n : ℝ) * C ^ 2 * ‖L‖) :=
        Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun s' _ ↦ hterm s s'
    _ = (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C ^ 2 * ‖L‖ := by
        simp [Finset.sum_const]; ring
    _ ≤ (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C ^ 2 *
          (((Nat.log 2 (2 * n + 2 * m + 1) + 1 : ℕ) : ℝ) * ‖M‖) :=
        mul_le_mul_of_nonneg_left hL_norm (by positivity)
    _ = (m : ℝ) ^ 2 * Real.sqrt (n : ℝ) * C ^ 2 *
          ((Nat.log 2 (2 * n + 2 * m + 1) + 1 : ℕ) : ℝ) * ‖M‖ := by ring

end ProbabilityTheory

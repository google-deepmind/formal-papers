module

public import PaperLib.Analysis.Sobolev.PeriodicEuclideanBox
public import PaperLib.Analysis.Sobolev.PeriodicIteratedDerivative
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

import PaperLib.Analysis.Sobolev.KatoPonce
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Periodic Coordinate `L^{2p}` Integration by Parts and `L^{2n/k}` Derivative Interpolation

This module establishes the periodic coordinate `L^{2p}` integration-by-parts inequality on
`unitPeriodicBox d` (`p ≥ 1`) and the scalar and vector-valued periodic `L^{2n/k}`
Gagliardo–Nirenberg derivative interpolations (`1 ≤ k < n`) bounding `‖|∇^k f|_{HS}‖_{L^{2n/k}}`
by `(H_n(f)^{1/2})^{k/n} ‖f‖_{L^∞}^{1 - k/n}` in arbitrary spatial dimension `d`.

## Main declarations

* `PeriodicBox.setIntegral_abs_coordPartial_rpow_le`.
* `PeriodicBox.exists_unitLpNorm_iteratedGrad_scalar_le_gn`,
  `PeriodicBox.exists_unitLpNorm_iteratedGrad_le_gn`.

## References

* John D. Gibbon, Kolluru Venkata Kiran, Nadia Bihari Padhan, Rahul Pandit, *An analytical and
  computational study of the incompressible Toner-Tu Equations*, arXiv:2206.00414 (2022) (source
  licensed under CC BY 4.0).
-/

public section

noncomputable section

namespace PeriodicBox

open Filter InnerProductSpace MeasureTheory Metric Module Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal Pointwise Real

/-! ### 1. Compact-Set Hölder, Norm Summation, and Coordinate Slice Helpers -/

section Helpers

private lemma setIntegral_rpow_mul_rpow_le_of_isCompact {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] {K : Set α} (hK : IsCompact K)
    {f g : α → ℝ} (hf_c : ContinuousOn f K) (hg_c : ContinuousOn g K)
    (hf_nn : ∀ x ∈ K, 0 ≤ f x) (hg_nn : ∀ x ∈ K, 0 ≤ g x)
    {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1) :
    ∫ x in K, f x ^ p * g x ^ q ∂μ ≤
      (∫ x in K, f x ∂μ) ^ p * (∫ x in K, g x ∂μ) ^ q := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  have hf_int : IntegrableOn f K μ := hf_c.integrableOn_compact hK
  have hg_int : IntegrableOn g K μ := hg_c.integrableOn_compact hK
  have hfg_int : IntegrableOn (fun x ↦ f x ^ p * g x ^ q) K μ :=
    ((hf_c.rpow_const fun _ _ ↦ Or.inr hp).mul
      (hg_c.rpow_const fun _ _ ↦ Or.inr hq)).integrableOn_compact hK
  have hI_f_nn : 0 ≤ ∫ x in K, f x ∂μ := setIntegral_nonneg hKm hf_nn
  have hI_g_nn : 0 ≤ ∫ x in K, g x ∂μ := setIntegral_nonneg hKm hg_nn
  have hlhs : ENNReal.ofReal (∫ x in K, f x ^ p * g x ^ q ∂μ) =
      ∫⁻ x in K, ENNReal.ofReal (f x) ^ p * ENNReal.ofReal (g x) ^ q ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hfg_int (ae_restrict_of_forall_mem hKm fun x hx ↦
      mul_nonneg (Real.rpow_nonneg (hf_nn x hx) p) (Real.rpow_nonneg (hg_nn x hx) q))]
    exact setLIntegral_congr_fun hKm fun x hx ↦ by
      rw [ENNReal.ofReal_mul (Real.rpow_nonneg (hf_nn x hx) p),
        ENNReal.ofReal_rpow_of_nonneg (hf_nn x hx) hp,
        ENNReal.ofReal_rpow_of_nonneg (hg_nn x hx) hq]
  have hrhs : (∫⁻ x in K, ENNReal.ofReal (f x) ∂μ) ^ p *
        (∫⁻ x in K, ENNReal.ofReal (g x) ∂μ) ^ q =
      ENNReal.ofReal ((∫ x in K, f x ∂μ) ^ p * (∫ x in K, g x ∂μ) ^ q) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_restrict_of_forall_mem hKm hf_nn),
      ← ofReal_integral_eq_lintegral_ofReal hg_int (ae_restrict_of_forall_mem hKm hg_nn),
      ENNReal.ofReal_mul (Real.rpow_nonneg hI_f_nn p),
      ENNReal.ofReal_rpow_of_nonneg hI_f_nn hp, ENNReal.ofReal_rpow_of_nonneg hI_g_nn hq]
  have hle := ENNReal.lintegral_mul_norm_pow_le (μ := μ.restrict K)
    hf_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal
    hg_int.aestronglyMeasurable.aemeasurable.ennreal_ofReal hp hq hpq
  rw [← hlhs, hrhs] at hle
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle

private lemma setIntegral_three_rpow_le_of_isCompact {α : Type*} [TopologicalSpace α]
    [T2Space α] [MeasurableSpace α] [OpensMeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasureOnCompacts μ] {K : Set α} (hK : IsCompact K)
    {f₁ f₂ f₃ : α → ℝ} (hf₁ : ContinuousOn f₁ K) (hf₂ : ContinuousOn f₂ K)
    (hf₃ : ContinuousOn f₃ K) (h₁ : ∀ x ∈ K, 0 ≤ f₁ x) (h₂ : ∀ x ∈ K, 0 ≤ f₂ x)
    (h₃ : ∀ x ∈ K, 0 ≤ f₃ x) {p₁ p₂ p₃ : ℝ} (hp₁ : 0 ≤ p₁) (hp₂ : 0 ≤ p₂) (hp₃ : 0 ≤ p₃)
    (hsum : p₁ + p₂ + p₃ = 1) :
    ∫ x in K, f₁ x ^ p₁ * f₂ x ^ p₂ * f₃ x ^ p₃ ∂μ ≤
      (∫ x in K, f₁ x ∂μ) ^ p₁ * (∫ x in K, f₂ x ∂μ) ^ p₂ * (∫ x in K, f₃ x ∂μ) ^ p₃ := by
  have hKm : MeasurableSet K := hK.isClosed.measurableSet
  rcases eq_or_lt_of_le (add_nonneg hp₁ hp₂) with h12_zero | h12_pos
  · obtain ⟨rfl, rfl, rfl⟩ : p₁ = 0 ∧ p₂ = 0 ∧ p₃ = 1 := ⟨by linarith, by linarith, by linarith⟩
    simp
  · set s := p₁ + p₂
    have hstep1 := setIntegral_rpow_mul_rpow_le_of_isCompact μ hK
      (f := fun x ↦ f₁ x ^ (p₁ / s) * f₂ x ^ (p₂ / s))
      ((hf₁.rpow_const fun _ _ ↦ Or.inr (div_nonneg hp₁ h12_pos.le)).mul
        (hf₂.rpow_const fun _ _ ↦ Or.inr (div_nonneg hp₂ h12_pos.le))) hf₃
      (fun x hx ↦ mul_nonneg (Real.rpow_nonneg (h₁ x hx) _) (Real.rpow_nonneg (h₂ x hx) _))
      h₃ (p := s) (q := p₃) h12_pos.le hp₃ hsum
    have hcongr : ∫ x in K, (f₁ x ^ (p₁ / s) * f₂ x ^ (p₂ / s)) ^ s * f₃ x ^ p₃ ∂μ =
        ∫ x in K, f₁ x ^ p₁ * f₂ x ^ p₂ * f₃ x ^ p₃ ∂μ :=
      setIntegral_congr_fun hKm fun x hx ↦ by
        rw [Real.mul_rpow (Real.rpow_nonneg (h₁ x hx) _) (Real.rpow_nonneg (h₂ x hx) _),
          ← Real.rpow_mul (h₁ x hx), ← Real.rpow_mul (h₂ x hx),
          div_mul_cancel₀ _ h12_pos.ne', div_mul_cancel₀ _ h12_pos.ne']
    have hstep2 := setIntegral_rpow_mul_rpow_le_of_isCompact μ hK hf₁ hf₂ h₁ h₂
      (p := p₁ / s) (q := p₂ / s) (div_nonneg hp₁ h12_pos.le) (div_nonneg hp₂ h12_pos.le)
      (by dsimp [s]; rw [← add_div, div_self h12_pos.ne'])
    have hpow2 : (∫ x in K, f₁ x ^ (p₁ / s) * f₂ x ^ (p₂ / s) ∂μ) ^ s ≤
        (∫ x in K, f₁ x ∂μ) ^ p₁ * (∫ x in K, f₂ x ∂μ) ^ p₂ :=
      (Real.rpow_le_rpow (setIntegral_nonneg hKm fun x hx ↦ mul_nonneg
        (Real.rpow_nonneg (h₁ x hx) _) (Real.rpow_nonneg (h₂ x hx) _)) hstep2 h12_pos.le).trans_eq
        (by rw [Real.mul_rpow (Real.rpow_nonneg (setIntegral_nonneg hKm h₁) _)
              (Real.rpow_nonneg (setIntegral_nonneg hKm h₂) _),
              ← Real.rpow_mul (setIntegral_nonneg hKm h₁),
              ← Real.rpow_mul (setIntegral_nonneg hKm h₂),
              div_mul_cancel₀ _ h12_pos.ne', div_mul_cancel₀ _ h12_pos.ne'])
    rw [hcongr] at hstep1
    exact hstep1.trans (mul_le_mul_of_nonneg_right hpow2
      (Real.rpow_nonneg (setIntegral_nonneg hKm h₃) _))

private lemma sum_rpow_le_card_rpow_mul_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) {p : ℝ} (hp : 0 < p) :
    (∑ i ∈ s, a i) ^ p ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, a i ^ p := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Real.zero_rpow hp.ne']
  obtain ⟨j, hj, hmax⟩ := s.exists_max_image a hs
  calc (∑ i ∈ s, a i) ^ p
      ≤ ((s.card : ℝ) * a j) ^ p :=
        Real.rpow_le_rpow (Finset.sum_nonneg ha) ((Finset.sum_le_sum hmax).trans_eq (by simp)) hp.le
    _ = (s.card : ℝ) ^ p * a j ^ p := Real.mul_rpow (Nat.cast_nonneg _) (ha j hj)
    _ ≤ (s.card : ℝ) ^ p * ∑ i ∈ s, a i ^ p :=
        mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i hi ↦ Real.rpow_nonneg (ha i hi) p) hj) (by positivity)

private lemma sqrt_sum_sq_le_sum {ι : Type*} (s : Finset ι) {a : ι → ℝ}
    (ha : ∀ i ∈ s, 0 ≤ a i) :
    Real.sqrt (∑ i ∈ s, a i ^ 2) ≤ ∑ i ∈ s, a i := by
  classical
  refine Real.sqrt_le_iff.mpr ⟨Finset.sum_nonneg ha, ?_⟩
  induction s using Finset.induction with
  | empty => simp
  | insert j t hjt ih =>
    have hat : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)
    have haj : 0 ≤ a j := ha j (Finset.mem_insert_self j t)
    simp only [Finset.sum_insert hjt]
    nlinarith [ih hat, Finset.sum_nonneg hat]

private lemma iteratedGradHSNorm_le_sum {d n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (u : EuclideanSpace ℝ (Fin d) → E)
    (x : EuclideanSpace ℝ (Fin d)) :
    iteratedGradHSNorm n u x ≤ ∑ α : Fin n → Fin d, ‖multiPartialDeriv α u x‖ := by
  rw [iteratedGradHSNorm_def, iteratedGradHSNormSq_def]
  exact sqrt_sum_sq_le_sum Finset.univ fun _ _ ↦ norm_nonneg _

private lemma unitLpNorm_le_card_sq_mul_sum {d : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] {ι : Type*} (s : Finset ι)
    {p : ℝ} (hp : 1 ≤ p) {u : EuclideanSpace ℝ (Fin d) → E} (hu : Continuous u)
    {g : ι → EuclideanSpace ℝ (Fin d) → F} (hg : ∀ i ∈ s, Continuous (g i))
    (hpt : ∀ x ∈ unitPeriodicBox d, ‖u x‖ ≤ ∑ i ∈ s, ‖g i x‖) :
    unitLpNorm p u ≤ (s.card : ℝ) ^ 2 * ∑ i ∈ s, unitLpNorm p (g i) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rcases s.eq_empty_or_nonempty with rfl | hs
  · have h0 : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hx0 : ‖u x‖ = 0 := le_antisymm (by simpa using hpt x hx) (norm_nonneg _)
        rw [hx0, Real.zero_rpow hp0.ne']
    rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one, h0,
      Real.zero_rpow (one_div_pos.mpr hp0).ne']
    simp
  · have hcard1 : (1 : ℝ) ≤ s.card := by exact_mod_cast hs.card_pos
    set S := ∑ i ∈ s, unitLpNorm p (g i)
    have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ unitLpNorm_nonneg _ _
    have hint_le : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p ≤
        (s.card : ℝ) ^ p * ∑ i ∈ s, unitLpNorm p (g i) ^ p := by
      have hdom : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p ≤
          ∫ x in unitPeriodicBox d, (s.card : ℝ) ^ p * ∑ i ∈ s, ‖g i x‖ ^ p :=
        setIntegral_mono_on
          ((hu.norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
            (isCompact_unitPeriodicBox d))
          ((continuous_const.mul (continuous_finsetSum s fun i hi ↦
            (hg i hi).norm.rpow_const fun _ ↦ Or.inr hp0.le)).continuousOn.integrableOn_compact
              (isCompact_unitPeriodicBox d))
          (measurableSet_unitPeriodicBox d) fun x hx ↦
            (Real.rpow_le_rpow (norm_nonneg _) (hpt x hx) hp0.le).trans
              (sum_rpow_le_card_rpow_mul_sum s (fun _ _ ↦ norm_nonneg _) hp0)
      refine hdom.trans_eq ?_
      rw [integral_const_mul, integral_finsetSum s fun i hi ↦
        ((hg i hi).norm.rpow_const fun _ ↦ Or.inr hp0.le).continuousOn.integrableOn_compact
          (isCompact_unitPeriodicBox d)]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ (unitLpNorm_rpow hp0 (g i)).symm
    have hsum_S : ∑ i ∈ s, unitLpNorm p (g i) ^ p ≤ (s.card : ℝ) ^ p * S ^ p := by
      calc ∑ i ∈ s, unitLpNorm p (g i) ^ p
          ≤ ∑ _i ∈ s, S ^ p := Finset.sum_le_sum fun i hi ↦
            Real.rpow_le_rpow (unitLpNorm_nonneg _ _)
              (Finset.single_le_sum (fun _ _ ↦ unitLpNorm_nonneg _ _) hi) hp0.le
        _ = (s.card : ℝ) * S ^ p := by simp
        _ ≤ (s.card : ℝ) ^ p * S ^ p := mul_le_mul_of_nonneg_right
            (by simpa using Real.rpow_le_rpow_of_exponent_le hcard1 hp) (by positivity)
    have hall : ∫ x in unitPeriodicBox d, ‖u x‖ ^ p ≤ ((s.card : ℝ) ^ 2 * S) ^ p := by
      refine (hint_le.trans (mul_le_mul_of_nonneg_left hsum_S (by positivity))).trans_eq ?_
      rw [Real.mul_rpow (by positivity) hS_nn, ← Real.rpow_natCast _ 2,
        ← Real.rpow_mul (Nat.cast_nonneg _), Nat.cast_ofNat, show (2 : ℝ) * p = p + p by ring,
        Real.rpow_add (by positivity), mul_assoc]
    rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
    refine (Real.rpow_le_rpow (integral_nonneg fun _ ↦ by positivity) hall
      (by positivity)).trans_eq ?_
    rw [← Real.rpow_mul (by positivity), mul_one_div_cancel hp0.ne', Real.rpow_one]

private lemma hasDerivAt_coord_line {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : EuclideanSpace ℝ (Fin d) → E} (hf : Differentiable ℝ f)
    (x₀ : EuclideanSpace ℝ (Fin d)) (j : Fin d) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ f (x₀ + s • EuclideanSpace.single j (1 : ℝ)))
      (coordPartial j f (x₀ + t • EuclideanSpace.single j (1 : ℝ))) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ x₀ + s • EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)) t := by
    simpa using ((hasDerivAt_id' t).smul_const (EuclideanSpace.single j (1 : ℝ))).const_add x₀
  simpa only [coordPartial_apply, Function.comp_def] using
    (hf _).hasFDerivAt.comp_hasDerivAt t hlin

private lemma setIntegral_slice_coord {d : ℕ} (a b : ℝ) (hab : a ≤ b) (j : Fin d) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : T2Space Y) (_ : MeasurableSpace Y)
      (_ : OpensMeasurableSpace Y) (ν : Measure Y) (_ : IsFiniteMeasureOnCompacts ν)
      (Q : Set Y) (emb : ℝ → Y → EuclideanSpace ℝ (Fin d)),
      IsCompact Q ∧
        (∀ y t, emb t y = emb 0 y + t • EuclideanSpace.single j (1 : ℝ)) ∧
        (∀ h : EuclideanSpace ℝ (Fin d) → ℝ, Continuous h →
          IntegrableOn (fun y ↦ ∫ t in Set.Icc a b, h (emb t y)) Q ν ∧
            ∫ x in {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc a b}, h x =
              ∫ y in Q, (∫ t in Set.Icc a b, h (emb t y)) ∂ν) := by
  cases d with
  | zero => exact Fin.elim0 j
  | succ n =>
    let e : EuclideanSpace ℝ (Fin (n + 1)) ≃ᵐ ℝ × (Fin n → ℝ) :=
      (MeasurableEquiv.toLp 2 (Fin (n + 1) → ℝ)).symm.trans
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j)
    have hmp : MeasurePreserving e volume volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j).comp
        (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (n + 1)))
    let Q : Set (Fin n → ℝ) := Set.univ.pi fun _ : Fin n ↦ Set.Icc a b
    have hQ_comp : IsCompact Q := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hpre : e ⁻¹' (Set.Icc a b ×ˢ Q) =
        {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i : Fin (n + 1), x i ∈ Set.Icc a b} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, Set.mem_ofPred_eq, Q, e,
        MeasurableEquiv.trans_apply, MeasurableEquiv.piFinSuccAbove_apply]
      refine ⟨fun ⟨hj, hrest⟩ i ↦ ?_, fun hx ↦ ⟨hx j, fun l ↦ hx (j.succAbove l)⟩⟩
      rcases eq_or_ne i j with rfl | hij
      · exact hj
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij; exact hrest l
    have hsymm_cont : Continuous (e.symm : ℝ × (Fin n → ℝ) → EuclideanSpace ℝ (Fin (n + 1))) := by
      have h1 : Continuous (fun p : ℝ × (Fin n → ℝ) ↦ j.insertNth (α := fun _ ↦ ℝ) p.1 p.2) :=
        continuous_pi fun i ↦ by
          rcases eq_or_ne i j with rfl | hij
          · simpa using continuous_fst
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
            simp only [Fin.insertNth_apply_succAbove]
            exact (continuous_apply l).comp continuous_snd
      exact (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp h1
    refine ⟨Fin n → ℝ, inferInstance, inferInstance, inferInstance, inferInstance, volume,
      inferInstance, Q, fun t y ↦ e.symm (t, y), hQ_comp, ?_, ?_⟩
    · intro y t; ext i
      change j.insertNth (α := fun _ ↦ ℝ) t y i =
        j.insertNth (α := fun _ ↦ ℝ) 0 y i + t * (EuclideanSpace.single j 1) i
      rcases eq_or_ne i j with rfl | hij
      · simp [EuclideanSpace.single]
      · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
        simp [EuclideanSpace.single, Fin.succAbove_ne j l]
    · intro h hh
      refine ⟨?_, ?_⟩
      · have hcur : Continuous (fun p : (Fin n → ℝ) × ℝ ↦ h (e.symm (p.2, p.1))) :=
          hh.comp (hsymm_cont.comp (continuous_snd.prodMk continuous_fst))
        have hc : Continuous (fun y : Fin n → ℝ ↦ ∫ t in Set.Icc a b, h (e.symm (t, y))) := by
          simpa only [← setIntegral_congr_set Ioc_ae_eq_Icc,
            ← intervalIntegral.integral_of_le hab] using
            intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hcur a b
        exact hc.continuousOn.integrableOn_compact hQ_comp
      · have hcomp_eq :
            ∫ x in {x : EuclideanSpace ℝ (Fin (n + 1)) | ∀ i, x i ∈ Set.Icc a b}, h x =
              ∫ p in Set.Icc a b ×ˢ Q, h (e.symm p) := by
          simpa only [hpre, Function.comp_apply, MeasurableEquiv.symm_apply_apply] using
            hmp.setIntegral_preimage_emb e.measurableEmbedding (h ∘ e.symm) (Set.Icc a b ×ˢ Q)
        have hint : IntegrableOn (fun p ↦ h (e.symm p)) (Set.Icc a b ×ˢ Q) volume :=
          (hh.comp hsymm_cont).continuousOn.integrableOn_compact (isCompact_Icc.prod hQ_comp)
        rw [hcomp_eq, Measure.volume_eq_prod, ← Measure.prod_restrict]
        rw [Measure.volume_eq_prod, IntegrableOn, ← Measure.prod_restrict] at hint
        exact integral_prod_symm _ hint

end Helpers

/-! ### 2. Periodic Coordinate `L^{2p}` Integration by Parts and `L^{2n/k}` Interpolation -/

section DerivativeInterp

/-- Periodic coordinate `L^{2p}` integration-by-parts bound on `unitPeriodicBox d`:
for real `p ≥ 1`, spatially `1`-periodic `g ∈ C²(ℝ^d, ℝ)`, and `j : Fin d`,
`∫_{V_d} |∂_j g|^{2p} ≤ (2p - 1) ∫_{V_d} |g| |∂_j g|^{2p - 2} |∂_j² g|`. -/
theorem setIntegral_abs_coordPartial_rpow_le {d : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg_per : IsSpatiallyPeriodic 1 g)
    (hg_cd : ContDiff ℝ 2 g) (j : Fin d) :
    ∫ x in unitPeriodicBox d, |coordPartial j g x| ^ (2 * p) ≤
      (2 * p - 1) * ∫ x in unitPeriodicBox d,
        |g x| * |coordPartial j g x| ^ (2 * p - 2) * |coordPartial j (coordPartial j g) x| := by
  have hg1 : ContDiff ℝ 1 (coordPartial j g) := hg_cd.coordPartial (m := 1) (by norm_num) j
  have hg2 : ContDiff ℝ 0 (coordPartial j (coordPartial j g)) := hg1.coordPartial (m := 0) le_rfl j
  have hp2 : (2 : ℝ) ≤ 2 * p := by linarith
  have hp2_nn : 0 ≤ 2 * p - 2 := by linarith
  obtain ⟨Y, _, _, _, _, ν, _, Q, emb, hQ_comp, hemb_add, hFub⟩ :=
    setIntegral_slice_coord (d := d) 0 1 zero_le_one j
  have hcont_lhs : Continuous (fun x ↦ |coordPartial j g x| ^ (2 * p)) :=
    hg1.continuous.abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have hcont_rhs : Continuous (fun x ↦
      |g x| * |coordPartial j g x| ^ (2 * p - 2) * |coordPartial j (coordPartial j g) x|) :=
    (hg_cd.continuous.abs.mul (hg1.continuous.abs.rpow_const fun _ ↦ Or.inr hp2_nn)).mul
      hg2.continuous.abs
  obtain ⟨hiL, hfL⟩ := hFub _ hcont_lhs
  obtain ⟨hiR, hfR⟩ := hFub _ hcont_rhs
  have hV_eq : unitPeriodicBox d =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by
    ext x; rw [← periodicBox_one, mem_periodicBox_iff, Set.mem_ofPred_eq]
  rw [hV_eq, hfL, hfR, ← integral_const_mul]
  refine setIntegral_mono_on hiL (hiR.const_mul (2 * p - 1))
    hQ_comp.isClosed.measurableSet fun y _ ↦ ?_
  let φ : ℝ → ℝ := fun t ↦ g (emb t y)
  let φ' : ℝ → ℝ := fun t ↦ coordPartial j g (emb t y)
  let φ'' : ℝ → ℝ := fun t ↦ coordPartial j (coordPartial j g) (emb t y)
  have hφ_d : ∀ t : ℝ, HasDerivAt φ (φ' t) t := fun t ↦ by
    have h := hasDerivAt_coord_line ((hg_cd.of_le one_le_two).differentiable one_ne_zero)
      (emb 0 y) j t
    simpa only [φ, φ', ← hemb_add y] using h
  have hφ'_d : ∀ t : ℝ, HasDerivAt φ' (φ'' t) t := fun t ↦ by
    have h := hasDerivAt_coord_line (hg1.differentiable one_ne_zero) (emb 0 y) j t
    simpa only [φ', φ'', ← hemb_add y] using h
  let F : ℝ → ℝ := fun t ↦ φ t * (|φ' t| ^ (2 * p - 2) * φ' t)
  let F' : ℝ → ℝ := fun t ↦ |φ' t| ^ (2 * p) +
    (2 * p - 1) * (φ t * |φ' t| ^ (2 * p - 2) * φ'' t)
  have hF_d : ∀ t : ℝ, HasDerivAt F (F' t) t := fun t ↦ by
    have hpsi := (TauCeti.hasDerivAt_abs_rpow_mul_self hp2 (φ' t)).comp t (hφ'_d t)
    have hmul := (hφ_d t).mul hpsi
    have heq : φ' t * (|φ' t| ^ (2 * p - 2) * φ' t) +
        φ t * ((2 * p - 1) * |φ' t| ^ (2 * p - 2) * φ'' t) = F' t := by
      have h1 : φ' t * (|φ' t| ^ (2 * p - 2) * φ' t) = |φ' t| ^ (2 * p) := by
        rw [show φ' t * (|φ' t| ^ (2 * p - 2) * φ' t) = |φ' t| ^ (2 * p - 2) * (φ' t) ^ 2 by ring,
          ← sq_abs (φ' t), ← Real.rpow_two |φ' t|,
          ← Real.rpow_add_of_nonneg (abs_nonneg _) hp2_nn zero_le_two,
          show 2 * p - 2 + 2 = 2 * p by ring]
      dsimp [F']; linarith
    exact heq ▸ hmul
  have hF_per : F 1 = F 0 := by
    have he1 : emb 1 y = emb 0 y + (1 : ℝ) • EuclideanSpace.single j (1 : ℝ) := hemb_add y 1
    have hg_eq : g (emb 1 y) = g (emb 0 y) := by rw [he1]; exact hg_per (emb 0 y) j
    have hg1_eq : coordPartial j g (emb 1 y) = coordPartial j g (emb 0 y) := by
      rw [he1]; exact (hg_per.coordPartial j) (emb 0 y) j
    simp only [F, φ, φ', hg_eq, hg1_eq]
  have hφ_c : Continuous φ :=
    hg_cd.continuous.comp (by
      have hlin : Continuous (fun t : ℝ ↦ emb 0 y + t • EuclideanSpace.single j (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [← hemb_add y] using hlin)
  have hφ'_c : Continuous φ' :=
    hg1.continuous.comp (by
      have hlin : Continuous (fun t : ℝ ↦ emb 0 y + t • EuclideanSpace.single j (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [← hemb_add y] using hlin)
  have hφ''_c : Continuous φ'' :=
    hg2.continuous.comp (by
      have hlin : Continuous (fun t : ℝ ↦ emb 0 y + t • EuclideanSpace.single j (1 : ℝ)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa only [← hemb_add y] using hlin)
  have h1_c : Continuous (fun t ↦ |φ' t| ^ (2 * p)) :=
    hφ'_c.abs.rpow_const fun _ ↦ Or.inr (by linarith)
  have h2_c : Continuous (fun t ↦ φ t * |φ' t| ^ (2 * p - 2) * φ'' t) :=
    (hφ_c.mul (hφ'_c.abs.rpow_const fun _ ↦ Or.inr hp2_nn)).mul hφ''_c
  have hF'_c : Continuous F' := h1_c.add (continuous_const.mul h2_c)
  have hftc : ∫ t in Set.Icc (0 : ℝ) 1, F' t = 0 := by
    rw [← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hF_d t)
        (hF'_c.intervalIntegrable 0 1), hF_per, sub_self]
  have hi1 : IntegrableOn (fun t ↦ |φ' t| ^ (2 * p)) (Set.Icc (0 : ℝ) 1) volume :=
    h1_c.continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun t ↦ φ t * |φ' t| ^ (2 * p - 2) * φ'' t)
      (Set.Icc (0 : ℝ) 1) volume :=
    h2_c.continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add hi1 (hi2.const_mul (2 * p - 1)), integral_const_mul] at hftc
  have heq_neg : ∫ t in Set.Icc (0 : ℝ) 1, |φ' t| ^ (2 * p) =
      (2 * p - 1) * (-(∫ t in Set.Icc (0 : ℝ) 1, φ t * |φ' t| ^ (2 * p - 2) * φ'' t)) := by
    linarith
  have habs : -(∫ t in Set.Icc (0 : ℝ) 1, φ t * |φ' t| ^ (2 * p - 2) * φ'' t) ≤
      ∫ t in Set.Icc (0 : ℝ) 1, |φ t| * |φ' t| ^ (2 * p - 2) * |φ'' t| := by
    have hnorm : |∫ t in Set.Icc (0 : ℝ) 1, φ t * |φ' t| ^ (2 * p - 2) * φ'' t| ≤
        ∫ t in Set.Icc (0 : ℝ) 1, ‖φ t * |φ' t| ^ (2 * p - 2) * φ'' t‖ := by
      rw [← Real.norm_eq_abs]
      exact norm_integral_le_integral_norm _
    refine ((neg_le_abs _).trans hnorm).trans_eq
      (setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  calc ∫ t in Set.Icc (0 : ℝ) 1, |φ' t| ^ (2 * p)
      = (2 * p - 1) * (-(∫ t in Set.Icc (0 : ℝ) 1, φ t * |φ' t| ^ (2 * p - 2) * φ'' t)) := heq_neg
    _ ≤ (2 * p - 1) * ∫ t in Set.Icc (0 : ℝ) 1, |φ t| * |φ' t| ^ (2 * p - 2) * |φ'' t| :=
        mul_le_mul_of_nonneg_left habs (by linarith)

/-- Scalar periodic `L^{2n/k}` Gagliardo–Nirenberg interpolation on `unitPeriodicBox d`:
for `1 ≤ k < n` and spatially `1`-periodic `f ∈ C^n(ℝ^d, ℝ)`,
`unitLpNorm (2 * n / k) (iteratedGradHSNorm k f) ≤ C * (H_n(f)^{1/2})^{k/n} * ‖f‖_∞^{1 - k/n}`. -/
theorem exists_unitLpNorm_iteratedGrad_scalar_le_gn {d k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ C > 0, ∀ f : EuclideanSpace ℝ (Fin d) → ℝ,
      IsSpatiallyPeriodic 1 f → ContDiff ℝ n f →
        unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f) ≤
          C * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / (n : ℝ)) *
            unitSupNorm f ^ (1 - (k : ℝ) / (n : ℝ)) := by
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk1)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le zero_lt_one (by omega : 1 ≤ n))
  have h2nk_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn
    linarith
  cases d with
  | zero =>
    refine ⟨1, zero_lt_one, fun f _ _ ↦ ?_⟩
    have hempty : IsEmpty (Fin k → Fin 0) :=
      ⟨fun α ↦ Fin.elim0 (α ⟨0, lt_of_lt_of_le zero_lt_one hk1⟩)⟩
    have h0 : iteratedGradHSNorm k f = 0 := by
      ext x; simp [iteratedGradHSNorm_def, iteratedGradHSNormSq_def]
    rw [h0, unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
    have hint0 : ∫ _x in unitPeriodicBox 0, (‖(0 : ℝ)‖) ^ (2 * (n : ℝ) / (k : ℝ)) = 0 := by
      simp [Real.zero_rpow (by positivity : 2 * (n : ℝ) / (k : ℝ) ≠ 0)]
    rw [show (∫ x in unitPeriodicBox 0, ‖(0 : EuclideanSpace ℝ (Fin 0) → ℝ) x‖ ^
        (2 * (n : ℝ) / (k : ℝ))) = 0 from hint0,
      Real.zero_rpow (by positivity : 1 / (2 * (n : ℝ) / (k : ℝ)) ≠ 0)]
    exact mul_nonneg (mul_nonneg zero_le_one (Real.rpow_nonneg
      (Real.rpow_nonneg (unitSobolevEnergy_nonneg n f) _) _))
      (Real.rpow_nonneg (unitSupNorm_nonneg f) _)
  | succ d' =>
    let d := d' + 1
    let C : ℝ := (Fintype.card (Fin k → Fin d) : ℝ) ^ 3 * TauCeti.gnConst1D n k + 1
    refine ⟨C, by positivity [TauCeti.gnConst1D_pos n k], fun f hf_per hf_cd ↦ ?_⟩
    let a : ℕ → ℝ := fun r ↦
      if r = 0 then unitSupNorm f
      else (Finset.univ : Finset (Fin r → Fin d)).sup' Finset.univ_nonempty fun β ↦
        unitLpNorm (2 * (n : ℝ) / (r : ℝ)) (multiPartialDeriv β f)
    have ha_nn : ∀ r ≤ n, 0 ≤ a r := fun r _ ↦ by
      dsimp [a]; split_ifs
      · exact unitSupNorm_nonneg f
      · exact le_trans (unitLpNorm_nonneg _ _)
          (Finset.le_sup' (s := (Finset.univ : Finset (Fin r → Fin d)))
            (f := fun β : Fin r → Fin d ↦
              unitLpNorm (2 * (n : ℝ) / (r : ℝ)) (multiPartialDeriv β f))
            (Finset.mem_univ (fun _ : Fin r ↦ (0 : Fin d))))
    have ha_le : ∀ {r : ℕ}, 1 ≤ r → ∀ β : Fin r → Fin d,
        unitLpNorm (2 * (n : ℝ) / (r : ℝ)) (multiPartialDeriv β f) ≤ a r := fun {r} hr β ↦ by
      dsimp [a]; rw [ite_eq_right (by omega : r ≠ 0)]
      exact Finset.le_sup' (s := (Finset.univ : Finset (Fin r → Fin d)))
        (f := fun γ : Fin r → Fin d ↦
          unitLpNorm (2 * (n : ℝ) / (r : ℝ)) (multiPartialDeriv γ f)) (Finset.mem_univ β)
    have ha_rec : ∀ r, 1 ≤ r → r < n →
        a r ^ 2 ≤ (2 * (n : ℝ) / (r : ℝ) - 1) * a (r - 1) * a (r + 1) := by
      intro r hr1 hrn
      have hr_pos : (0 : ℝ) < r := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hr1)
      have hq_ge2 : (2 : ℝ) ≤ 2 * (n : ℝ) / (r : ℝ) := by
        rw [le_div_iff₀ hr_pos]
        have hrn' : (r : ℝ) < n := Nat.cast_lt.mpr hrn
        linarith
      have hc_nn : 0 ≤ 2 * (n : ℝ) / (r : ℝ) - 1 := by linarith
      dsimp only [a]; rw [ite_eq_right (by omega : r ≠ 0)]
      have hsup_le : ∀ β : Fin r → Fin d,
          unitLpNorm (2 * (n : ℝ) / (r : ℝ)) (multiPartialDeriv β f) ^ 2 ≤
            (2 * (n : ℝ) / (r : ℝ) - 1) * a (r - 1) * a (r + 1) := by
        intro β
        obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
        set q : ℝ := 2 * (n : ℝ) / ((r' + 1 : ℕ) : ℝ)
        have hq_pos : 0 < q := by positivity
        have hp_ge1 : (1 : ℝ) ≤ (n : ℝ) / ((r' + 1 : ℕ) : ℝ) := by
          rw [one_le_div hr_pos]; exact_mod_cast hrn.le
        let g := multiPartialDeriv (Fin.tail β) f
        have hg_per : IsSpatiallyPeriodic 1 g := hf_per.multiPartialDeriv (Fin.tail β)
        have hg_cd : ContDiff ℝ 2 g :=
          (hf_cd.of_le (by
            have hle : ((2 + r' : ℕ) : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) :=
              Nat.cast_le.mpr (by omega)
            simpa only [Nat.cast_add, Nat.cast_ofNat] using hle)).boxMultiPartialDeriv (Fin.tail β)
        have hg1 : ContDiff ℝ 1 (coordPartial (β 0) g) :=
          hg_cd.coordPartial (m := 1) (by norm_num) _
        have hg2 : ContDiff ℝ 0 (coordPartial (β 0) (coordPartial (β 0) g)) :=
          hg1.coordPartial (m := 0) le_rfl _
        have hβ_eq : multiPartialDeriv β f = coordPartial (β 0) g :=
          funext fun x ↦ multiPartialDeriv_succ β f x
        have hβ2_eq : coordPartial (β 0) (coordPartial (β 0) g) =
            multiPartialDeriv (Fin.cons (β 0) β) f := by
          ext x; rw [multiPartialDeriv_succ, Fin.cons_zero, Fin.tail_cons, hβ_eq]
        have hibp := setIntegral_abs_coordPartial_rpow_le (p := (n : ℝ) / ((r' + 1 : ℕ) : ℝ))
          hp_ge1 hg_per hg_cd (β 0)
        rw [show 2 * ((n : ℝ) / ((r' + 1 : ℕ) : ℝ)) = q by dsimp [q]; ring] at hibp
        have hI_lhs : ∫ x in unitPeriodicBox d, |coordPartial (β 0) g x| ^ q =
            unitLpNorm q (multiPartialDeriv β f) ^ q := by
          rw [unitLpNorm_rpow hq_pos, hβ_eq]
          exact setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ by
            rw [Real.norm_eq_abs]
        have hrhs_lp : ∫ x in unitPeriodicBox d,
              |g x| * |coordPartial (β 0) g x| ^ (q - 2) *
                |coordPartial (β 0) (coordPartial (β 0) g) x| ≤
            a r' * unitLpNorm q (multiPartialDeriv β f) ^ (q - 2) * a (r' + 2) := by
          have hq2_pos : (0 : ℝ) < 2 * (n : ℝ) / ((r' + 2 : ℕ) : ℝ) := by positivity
          have ha2_le : unitLpNorm (2 * (n : ℝ) / ((r' + 2 : ℕ) : ℝ))
              (coordPartial (β 0) (coordPartial (β 0) g)) ≤ a (r' + 2) := by
            rw [hβ2_eq]; exact ha_le (by omega) (Fin.cons (β 0) β)
          cases r' with
          | zero =>
            have hg_sup : ∀ x ∈ unitPeriodicBox d, |g x| ≤ a 0 := fun x hx ↦ by
              have h0 : g = f := funext fun y ↦ multiPartialDeriv_zero (Fin.tail β) f y
              change |g x| ≤ unitSupNorm f
              rw [h0, ← Real.norm_eq_abs]
              simpa only [periodicSupNorm_one, periodicBox_one] using
                norm_le_periodicSupNorm_of_mem hf_cd.continuous hx
            have hq_val : q = 2 * (n : ℝ) := by dsimp [q]; simp
            have hq2_val : 2 * (n : ℝ) / ((0 + 2 : ℕ) : ℝ) = (n : ℝ) := by push_cast; ring
            have h1n_nn : 0 ≤ 1 - 1 / (n : ℝ) := by
              rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast (by omega : 1 ≤ n)
            have hdom : ∫ x in unitPeriodicBox d,
                  |g x| * |coordPartial (β 0) g x| ^ (q - 2) *
                    |coordPartial (β 0) (coordPartial (β 0) g) x| ≤
                a 0 * ∫ x in unitPeriodicBox d,
                  (|coordPartial (β 0) g x| ^ q) ^ (1 - 1 / (n : ℝ)) *
                    (|coordPartial (β 0) (coordPartial (β 0) g) x| ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
              rw [← integral_const_mul]
              have hc_r1 : Continuous (fun x ↦
                  (|coordPartial (β 0) g x| ^ q) ^ (1 - 1 / (n : ℝ))) :=
                (hg1.continuous.abs.rpow_const fun _ ↦ Or.inr hq_pos.le).rpow_const
                  fun _ ↦ Or.inr h1n_nn
              have hc_r2 : Continuous (fun x ↦
                  (|coordPartial (β 0) (coordPartial (β 0) g) x| ^ (n : ℝ)) ^ (1 / (n : ℝ))) :=
                (hg2.continuous.abs.rpow_const fun _ ↦ Or.inr hn_pos.le).rpow_const
                  fun _ ↦ Or.inr (by positivity)
              refine setIntegral_mono_on
                (((hg_cd.continuous.abs.mul (hg1.continuous.abs.rpow_const fun _ ↦
                    Or.inr (by linarith))).mul hg2.continuous.abs).continuousOn
                  |>.integrableOn_compact (isCompact_unitPeriodicBox d))
                ((continuous_const.mul (hc_r1.mul hc_r2)).continuousOn
                  |>.integrableOn_compact (isCompact_unitPeriodicBox d))
                (measurableSet_unitPeriodicBox d) fun x hx ↦ ?_
              rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
                mul_one_div_cancel hn_pos.ne', Real.rpow_one,
                show q * (1 - 1 / (n : ℝ)) = q - 2 by rw [hq_val]; field_simp,
                ← mul_assoc]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (hg_sup x hx) (by positivity)) (abs_nonneg _)
            have hhol := setIntegral_rpow_mul_rpow_le_of_isCompact volume
              (isCompact_unitPeriodicBox d)
              (f := fun x ↦ |coordPartial (β 0) g x| ^ q)
              (g := fun x ↦ |coordPartial (β 0) (coordPartial (β 0) g) x| ^ (n : ℝ))
              ((hg1.continuous.abs.rpow_const fun _ ↦ Or.inr hq_pos.le).continuousOn)
              ((hg2.continuous.abs.rpow_const fun _ ↦ Or.inr hn_pos.le).continuousOn)
              (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
              (p := 1 - 1 / (n : ℝ)) (q := 1 / (n : ℝ)) h1n_nn (by positivity) (by ring)
            have hI2 : (∫ x in unitPeriodicBox d,
                |coordPartial (β 0) (coordPartial (β 0) g) x| ^ (n : ℝ)) ^ (1 / (n : ℝ)) ≤ a 2 := by
              have hlp2 : unitLpNorm (n : ℝ) (coordPartial (β 0) (coordPartial (β 0) g)) =
                  (∫ x in unitPeriodicBox d,
                    |coordPartial (β 0) (coordPartial (β 0) g) x| ^ (n : ℝ)) ^ (1 / (n : ℝ)) := by
                rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
                simp_rw [Real.norm_eq_abs]
              rw [← hlp2, ← hq2_val]; exact ha2_le
            have hI1 : (∫ x in unitPeriodicBox d, |coordPartial (β 0) g x| ^ q) ^
                (1 - 1 / (n : ℝ)) = unitLpNorm q (multiPartialDeriv β f) ^ (q - 2) := by
              rw [hI_lhs, ← Real.rpow_mul (unitLpNorm_nonneg _ _),
                show q * (1 - 1 / (n : ℝ)) = q - 2 by rw [hq_val]; field_simp]
            calc ∫ x in unitPeriodicBox d,
                  |g x| * |coordPartial (β 0) g x| ^ (q - 2) *
                    |coordPartial (β 0) (coordPartial (β 0) g) x|
                ≤ a 0 * ((∫ x in unitPeriodicBox d, |coordPartial (β 0) g x| ^ q) ^
                    (1 - 1 / (n : ℝ)) *
                    (∫ x in unitPeriodicBox d,
                      |coordPartial (β 0) (coordPartial (β 0) g) x| ^ (n : ℝ)) ^ (1 / (n : ℝ))) :=
                  hdom.trans (mul_le_mul_of_nonneg_left hhol (ha_nn 0 (Nat.zero_le n)))
              _ ≤ a 0 * (unitLpNorm q (multiPartialDeriv β f) ^ (q - 2) * a 2) := by
                  rw [hI1]
                  exact mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_left hI2 (Real.rpow_nonneg (unitLpNorm_nonneg _ _) _))
                    (ha_nn 0 (Nat.zero_le n))
              _ = a 0 * unitLpNorm q (multiPartialDeriv β f) ^ (q - 2) * a 2 := by ring
          | succ r'' =>
            set p₁ : ℝ := 2 * (n : ℝ) / ((r'' + 1 : ℕ) : ℝ)
            set p₃ : ℝ := 2 * (n : ℝ) / ((r'' + 3 : ℕ) : ℝ)
            have hp₁_pos : 0 < p₁ := by positivity
            have hp₃_pos : 0 < p₃ := by positivity
            set θ₁ : ℝ := 1 / p₁
            set θ₂ : ℝ := (q - 2) / q
            set θ₃ : ℝ := 1 / p₃
            have hθsum : θ₁ + θ₂ + θ₃ = 1 := by
              dsimp [θ₁, θ₂, θ₃, p₁, p₃, q]; push_cast; field_simp; ring
            have hhol := setIntegral_three_rpow_le_of_isCompact volume (isCompact_unitPeriodicBox d)
              (f₁ := fun x ↦ |g x| ^ p₁) (f₂ := fun x ↦ |coordPartial (β 0) g x| ^ q)
              (f₃ := fun x ↦ |coordPartial (β 0) (coordPartial (β 0) g) x| ^ p₃)
              ((hg_cd.continuous.abs.rpow_const fun _ ↦ Or.inr hp₁_pos.le).continuousOn)
              ((hg1.continuous.abs.rpow_const fun _ ↦ Or.inr hq_pos.le).continuousOn)
              ((hg2.continuous.abs.rpow_const fun _ ↦ Or.inr hp₃_pos.le).continuousOn)
              (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity) (fun _ _ ↦ by positivity)
              (p₁ := θ₁) (p₂ := θ₂) (p₃ := θ₃)
              (by positivity) (div_nonneg (by linarith) hq_pos.le) (by positivity) hθsum
            have hcongr : ∫ x in unitPeriodicBox d,
                  (|g x| ^ p₁) ^ θ₁ * (|coordPartial (β 0) g x| ^ q) ^ θ₂ *
                    (|coordPartial (β 0) (coordPartial (β 0) g) x| ^ p₃) ^ θ₃ =
                ∫ x in unitPeriodicBox d,
                  |g x| * |coordPartial (β 0) g x| ^ (q - 2) *
                    |coordPartial (β 0) (coordPartial (β 0) g) x| :=
              setIntegral_congr_fun (measurableSet_unitPeriodicBox d) fun x _ ↦ by
                rw [← Real.rpow_mul (abs_nonneg _), ← Real.rpow_mul (abs_nonneg _),
                  ← Real.rpow_mul (abs_nonneg _),
                  show p₁ * θ₁ = 1 by dsimp [θ₁]; field_simp,
                  show q * θ₂ = q - 2 by dsimp [θ₂]; field_simp,
                  show p₃ * θ₃ = 1 by dsimp [θ₃]; field_simp, Real.rpow_one, Real.rpow_one]
            rw [hcongr] at hhol
            have h1_le : (∫ x in unitPeriodicBox d, |g x| ^ p₁) ^ θ₁ ≤ a (r'' + 1) := by
              have hlp : unitLpNorm p₁ g = (∫ x in unitPeriodicBox d, |g x| ^ p₁) ^ θ₁ := by
                rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
                simp_rw [Real.norm_eq_abs]; rfl
              rw [← hlp]; exact ha_le (by omega) (Fin.tail β)
            have h2_eq : (∫ x in unitPeriodicBox d, |coordPartial (β 0) g x| ^ q) ^ θ₂ =
                unitLpNorm q (multiPartialDeriv β f) ^ (q - 2) := by
              rw [hI_lhs, ← Real.rpow_mul (unitLpNorm_nonneg _ _),
                show q * θ₂ = q - 2 by dsimp [θ₂]; field_simp]
            have h3_le : (∫ x in unitPeriodicBox d,
                |coordPartial (β 0) (coordPartial (β 0) g) x| ^ p₃) ^ θ₃ ≤ a (r'' + 3) := by
              have hlp : unitLpNorm p₃ (coordPartial (β 0) (coordPartial (β 0) g)) =
                  (∫ x in unitPeriodicBox d,
                    |coordPartial (β 0) (coordPartial (β 0) g) x| ^ p₃) ^ θ₃ := by
                rw [unitLpNorm_def, periodicLpNorm_def, periodicBox_one]
                simp_rw [Real.norm_eq_abs]; rfl
              rw [← hlp]; exact ha2_le
            rw [h2_eq] at hhol
            have h2_nn : 0 ≤ unitLpNorm q (multiPartialDeriv β f) ^ (q - 2) :=
              Real.rpow_nonneg (unitLpNorm_nonneg _ _) _
            exact hhol.trans (mul_le_mul (mul_le_mul_of_nonneg_right h1_le h2_nn) h3_le
              (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
              (mul_nonneg (ha_nn (r'' + 1) (by omega)) h2_nn))
        have hmain : unitLpNorm q (multiPartialDeriv β f) ^ q ≤
            (q - 1) * a r' * a (r' + 2) * unitLpNorm q (multiPartialDeriv β f) ^ (q - 2) := by
          have h1 := (hI_lhs ▸ hibp).trans (mul_le_mul_of_nonneg_left hrhs_lp hc_nn)
          linarith
        by_cases hz : unitLpNorm q (multiPartialDeriv β f) = 0
        · rw [hz, zero_pow two_ne_zero]
          exact mul_nonneg (mul_nonneg hc_nn (ha_nn r' (by omega))) (ha_nn (r' + 2) (by omega))
        · have hpos : 0 < unitLpNorm q (multiPartialDeriv β f) :=
            lt_of_le_of_ne (unitLpNorm_nonneg _ _) (Ne.symm hz)
          have hsplit : unitLpNorm q (multiPartialDeriv β f) ^ q =
              unitLpNorm q (multiPartialDeriv β f) ^ 2 *
                unitLpNorm q (multiPartialDeriv β f) ^ (q - 2) := by
            rw [← Real.rpow_two, ← Real.rpow_add hpos, show (2 : ℝ) + (q - 2) = q by ring]
          rw [hsplit] at hmain
          exact le_of_mul_le_mul_right hmain (Real.rpow_pos_of_pos hpos (q - 2))
      have hsup_nn : 0 ≤ (Finset.univ : Finset (Fin r → Fin d)).sup' Finset.univ_nonempty
          fun β ↦ unitLpNorm (2 * (n : ℝ) / (r : ℝ)) (multiPartialDeriv β f) :=
        le_trans (unitLpNorm_nonneg _ _)
          (Finset.le_sup' (s := (Finset.univ : Finset (Fin r → Fin d)))
            (f := fun β : Fin r → Fin d ↦
              unitLpNorm (2 * (n : ℝ) / (r : ℝ)) (multiPartialDeriv β f))
            (Finset.mem_univ (fun _ : Fin r ↦ (0 : Fin d))))
      have hsup_le_sqrt : (Finset.univ : Finset (Fin r → Fin d)).sup' Finset.univ_nonempty
          (fun β ↦ unitLpNorm (2 * (n : ℝ) / (r : ℝ)) (multiPartialDeriv β f)) ≤
          Real.sqrt ((2 * (n : ℝ) / (r : ℝ) - 1) * a (r - 1) * a (r + 1)) :=
        Finset.sup'_le _ _ fun β _ ↦ Real.le_sqrt_of_sq_le (hsup_le β)
      have hrhs_nn : 0 ≤ (2 * (n : ℝ) / (r : ℝ) - 1) * a (r - 1) * a (r + 1) :=
        mul_nonneg (mul_nonneg hc_nn (ha_nn (r - 1) (by omega))) (ha_nn (r + 1) (by omega))
      exact (pow_le_pow_left₀ hsup_nn hsup_le_sqrt 2).trans_eq (Real.sq_sqrt hrhs_nn)
    have hgn_pow := TauCeti.pow_le_prod_mul_endpoint_of_sq_le (m := n) (k := k) hk1 hkn
      (a := a) (c := fun j ↦ 2 * (n : ℝ) / (j : ℝ) - 1) ha_nn
      (fun j hj1 hjn ↦ by
        have hj_pos : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hj1)
        have hlt : (j : ℝ) < n := by exact_mod_cast hjn
        rw [sub_nonneg, le_div_iff₀ hj_pos]; linarith)
      ha_rec
    have ha_n : a n ≤ unitSobolevEnergy n f ^ (1 / 2 : ℝ) := by
      dsimp [a]; rw [ite_eq_right (by omega : n ≠ 0)]
      refine Finset.sup'_le _ _ fun β _ ↦ ?_
      rw [show 2 * (n : ℝ) / (n : ℝ) = 2 by field_simp, ← Real.sqrt_eq_rpow]
      refine Real.le_sqrt_of_sq_le ?_
      rw [← Real.rpow_two, unitLpNorm_rpow zero_lt_two,
        unitSobolevEnergy_def, periodicSobolevEnergy_def, periodicBox_one]
      have hf_n0 : ContDiff ℝ ((0 : WithTop ℕ∞) + n) f := by rwa [zero_add]
      refine setIntegral_mono_on
        (((hf_n0.boxMultiPartialDeriv β).continuous.norm.rpow_const
          fun _ ↦ Or.inr zero_le_two).continuousOn.integrableOn_compact
            (isCompact_unitPeriodicBox d))
        (hf_cd.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
          (isCompact_unitPeriodicBox d))
        (measurableSet_unitPeriodicBox d) fun x _ ↦ ?_
      rw [Real.rpow_two, iteratedGradHSNormSq_def]
      exact Finset.single_le_sum (f := fun γ : Fin n → Fin d ↦ ‖multiPartialDeriv γ f x‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ β)
    have ha_k : a k ≤ TauCeti.gnConst1D n k *
        (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / (n : ℝ)) *
        unitSupNorm f ^ (1 - (k : ℝ) / (n : ℝ)) := by
      have hprod_pos : 0 ≤ ∏ j ∈ Finset.Ico 1 n,
          (2 * (n : ℝ) / (j : ℝ) - 1) ^ min (k * (n - j)) (j * (n - k)) :=
        Finset.prod_nonneg fun j hj ↦ by
          have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
          have hjn : j < n := (Finset.mem_Ico.mp hj).2
          have hj_pos : (0 : ℝ) < j := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hj1)
          have hlt : (j : ℝ) < n := by exact_mod_cast hjn
          exact pow_nonneg (by rw [sub_nonneg, le_div_iff₀ hj_pos]; linarith) _
      have hrp := Real.rpow_le_rpow (pow_nonneg (ha_nn k hkn.le) n) hgn_pow
        (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
      rw [← Real.rpow_natCast (a k) n, ← Real.rpow_mul (ha_nn k hkn.le),
        mul_one_div_cancel hn_pos.ne', Real.rpow_one,
        mul_assoc (∏ j ∈ Finset.Ico 1 n, _),
        Real.mul_rpow hprod_pos
          (mul_nonneg (pow_nonneg (ha_nn 0 (Nat.zero_le n)) _) (pow_nonneg (ha_nn n le_rfl) _)),
        ← TauCeti.gnConst1D_def n k,
        Real.mul_rpow (pow_nonneg (ha_nn 0 (Nat.zero_le n)) _) (pow_nonneg (ha_nn n le_rfl) _),
        ← Real.rpow_natCast (a 0) (n - k), ← Real.rpow_mul (ha_nn 0 (Nat.zero_le n)),
        ← Real.rpow_natCast (a n) k, ← Real.rpow_mul (ha_nn n le_rfl),
        Nat.cast_sub hkn.le, show ((n : ℝ) - (k : ℝ)) * (1 / (n : ℝ)) = 1 - (k : ℝ) / (n : ℝ) by
          field_simp,
        show (k : ℝ) * (1 / (n : ℝ)) = (k : ℝ) / (n : ℝ) by ring] at hrp
      have ha0_eq : a 0 = unitSupNorm f := rfl
      rw [ha0_eq] at hrp
      refine hrp.trans ?_
      have hpow_n := Real.rpow_le_rpow (ha_nn n le_rfl) ha_n (by positivity : (0 : ℝ) ≤ (k : ℝ) / n)
      calc TauCeti.gnConst1D n k * (unitSupNorm f ^ (1 - (k : ℝ) / n) * a n ^ ((k : ℝ) / n))
          ≤ TauCeti.gnConst1D n k * (unitSupNorm f ^ (1 - (k : ℝ) / n) *
              (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / n)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_n
              (Real.rpow_nonneg (unitSupNorm_nonneg f) _)) (TauCeti.gnConst1D_pos n k).le
        _ = TauCeti.gnConst1D n k * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / n) *
              unitSupNorm f ^ (1 - (k : ℝ) / n) := by ring
    have hf_k0 : ContDiff ℝ ((0 : WithTop ℕ∞) + k) f := by
      rw [zero_add]; exact hf_cd.of_le (Nat.cast_le.mpr hkn.le)
    have hsum_k : unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f) ≤
        (Fintype.card (Fin k → Fin d) : ℝ) ^ 2 *
          ∑ β : Fin k → Fin d, unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (multiPartialDeriv β f) :=
      unitLpNorm_le_card_sq_mul_sum Finset.univ h2nk_ge1
        ((hf_cd.of_le (Nat.cast_le.mpr hkn.le)).continuous_iteratedGradHSNorm)
        (fun β _ ↦ (hf_k0.boxMultiPartialDeriv β).continuous)
        fun x _ ↦ by
          rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg k f x)]
          exact iteratedGradHSNorm_le_sum f x
    have hprod_nn : 0 ≤ (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / n) *
        unitSupNorm f ^ (1 - (k : ℝ) / n) :=
      mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg n f) _) _)
        (Real.rpow_nonneg (unitSupNorm_nonneg f) _)
    calc unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f)
        ≤ (Fintype.card (Fin k → Fin d) : ℝ) ^ 2 * ∑ _β : Fin k → Fin d, a k :=
          hsum_k.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun β _ ↦ ha_le hk1 β)
            (by positivity))
      _ = (Fintype.card (Fin k → Fin d) : ℝ) ^ 3 * a k := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
      _ ≤ (Fintype.card (Fin k → Fin d) : ℝ) ^ 3 * (TauCeti.gnConst1D n k *
            (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / n) *
            unitSupNorm f ^ (1 - (k : ℝ) / n)) :=
          mul_le_mul_of_nonneg_left ha_k (by positivity)
      _ ≤ C * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / n) *
            unitSupNorm f ^ (1 - (k : ℝ) / n) := by
          dsimp [C]; nlinarith

/-- Vector-valued periodic `L^{2n/k}` Gagliardo–Nirenberg interpolation on `unitPeriodicBox d`:
for `1 ≤ k < n` and spatially `1`-periodic `f ∈ C^n(ℝ^d, ℝ^m)`,
`unitLpNorm (2 * n / k) (iteratedGradHSNorm k f) ≤ C * (H_n(f)^{1/2})^{k/n} * ‖f‖_∞^{1 - k/n}`. -/
theorem exists_unitLpNorm_iteratedGrad_le_gn {d m k n : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    ∃ C > 0, ∀ f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m),
      IsSpatiallyPeriodic 1 f → ContDiff ℝ n f →
        unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f) ≤
          C * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / (n : ℝ)) *
            unitSupNorm f ^ (1 - (k : ℝ) / (n : ℝ)) := by
  obtain ⟨C₀, hC₀_pos, hC₀⟩ := exists_unitLpNorm_iteratedGrad_scalar_le_gn (d := d) hk1 hkn
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_of_lt_of_le zero_lt_one hk1)
  have h2nk_ge1 : (1 : ℝ) ≤ 2 * (n : ℝ) / (k : ℝ) := by
    rw [le_div_iff₀ hk_pos]
    have hkn' : (k : ℝ) < n := Nat.cast_lt.mpr hkn
    linarith
  let C : ℝ := (m : ℝ) ^ 3 * C₀ + 1
  refine ⟨C, by positivity, fun f hf_per hf_cd ↦ ?_⟩
  have hpt : ∀ x ∈ unitPeriodicBox d,
      ‖iteratedGradHSNorm k f x‖ ≤ ∑ i : Fin m, ‖iteratedGradHSNorm k (fun y ↦ f y i) x‖ := by
    intro x _
    rw [Real.norm_of_nonneg (iteratedGradHSNorm_nonneg k f x)]
    have hsq_eq : iteratedGradHSNormSq k f x =
        ∑ i : Fin m, iteratedGradHSNormSq k (fun y ↦ f y i) x := by
      simp_rw [iteratedGradHSNormSq_def]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [multiPartialDeriv_euclidean_apply α (hf_cd.of_le (Nat.cast_le.mpr hkn.le)) x i]
    rw [iteratedGradHSNorm_def, hsq_eq]
    have hle := sqrt_sum_sq_le_sum (Finset.univ : Finset (Fin m))
      (a := fun i ↦ iteratedGradHSNorm k (fun y ↦ f y i) x)
      (fun i _ ↦ iteratedGradHSNorm_nonneg k _ x)
    simp_rw [sq_iteratedGradHSNorm, Real.norm_of_nonneg (iteratedGradHSNorm_nonneg k _ x)] at hle ⊢
    exact hle
  have hsum := unitLpNorm_le_card_sq_mul_sum (Finset.univ : Finset (Fin m)) h2nk_ge1
    ((hf_cd.of_le (Nat.cast_le.mpr hkn.le)).continuous_iteratedGradHSNorm)
    (fun i _ ↦ (((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf_cd).of_le
      (Nat.cast_le.mpr hkn.le)).continuous_iteratedGradHSNorm) hpt
  have hcomp : ∀ i : Fin m,
      unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k (fun y ↦ f y i)) ≤
        C₀ * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / (n : ℝ)) *
          unitSupNorm f ^ (1 - (k : ℝ) / (n : ℝ)) := by
    intro i
    let fi : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f y i
    have hfi_per : IsSpatiallyPeriodic 1 fi := fun y j ↦ by dsimp [fi]; rw [hf_per y j]
    have hfi_cd : ContDiff ℝ n fi := (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hf_cd
    have hfi_en : unitSobolevEnergy n fi ≤ unitSobolevEnergy n f := by
      rw [unitSobolevEnergy_def, unitSobolevEnergy_def, periodicSobolevEnergy_def,
        periodicSobolevEnergy_def, periodicBox_one]
      refine setIntegral_mono_on
        (hfi_cd.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
          (isCompact_unitPeriodicBox d))
        (hf_cd.continuous_iteratedGradHSNormSq.continuousOn.integrableOn_compact
          (isCompact_unitPeriodicBox d))
        (measurableSet_unitPeriodicBox d) fun x _ ↦ ?_
      simp_rw [iteratedGradHSNormSq_def]
      refine Finset.sum_le_sum fun α _ ↦ ?_
      rw [← multiPartialDeriv_euclidean_apply α hf_cd x i, EuclideanSpace.norm_sq_eq]
      exact Finset.single_le_sum (f := fun j : Fin m ↦ ‖multiPartialDeriv α f x j‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hfi_sup : unitSupNorm fi ≤ unitSupNorm f :=
      unitSupNorm_le fun x hx ↦ by
        have h1 : ‖fi x‖ ≤ ‖f x‖ := by
          simpa [fi] using PiLp.norm_apply_le (f x) i
        exact h1.trans (by
          simpa [periodicSupNorm_one, periodicBox_one] using
            norm_le_periodicSupNorm_of_mem hf_cd.continuous hx)
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (unitSobolevEnergy_nonneg n fi) (1 / 2 : ℝ))
      (Real.rpow_le_rpow (unitSobolevEnergy_nonneg n fi) hfi_en (by norm_num : (0 : ℝ) ≤ 1 / 2))
      (by positivity : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ))
    have h2 : unitSupNorm fi ^ (1 - (k : ℝ) / (n : ℝ)) ≤
        unitSupNorm f ^ (1 - (k : ℝ) / (n : ℝ)) :=
      Real.rpow_le_rpow (unitSupNorm_nonneg fi) hfi_sup (by
        have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
        rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast hkn.le)
    exact (hC₀ fi hfi_per hfi_cd).trans (mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₀_pos.le) h2
      (Real.rpow_nonneg (unitSupNorm_nonneg fi) _)
      (mul_nonneg hC₀_pos.le
        (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg n f) _) _)))
  have hprod_nn : 0 ≤ (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / n) *
      unitSupNorm f ^ (1 - (k : ℝ) / n) :=
    mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg (unitSobolevEnergy_nonneg n f) _) _)
      (Real.rpow_nonneg (unitSupNorm_nonneg f) _)
  calc unitLpNorm (2 * (n : ℝ) / (k : ℝ)) (iteratedGradHSNorm k f)
      ≤ (m : ℝ) ^ 2 * ∑ _i : Fin m,
          (C₀ * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / n) *
            unitSupNorm f ^ (1 - (k : ℝ) / n)) := by
        simpa only [Finset.card_univ, Fintype.card_fin] using
          hsum.trans
            (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hcomp i) (by positivity))
    _ = (m : ℝ) ^ 3 * C₀ * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / n) *
          unitSupNorm f ^ (1 - (k : ℝ) / n) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    _ ≤ C * (unitSobolevEnergy n f ^ (1 / 2 : ℝ)) ^ ((k : ℝ) / n) *
          unitSupNorm f ^ (1 - (k : ℝ) / n) := by dsimp [C]; nlinarith

end DerivativeInterp

end PeriodicBox

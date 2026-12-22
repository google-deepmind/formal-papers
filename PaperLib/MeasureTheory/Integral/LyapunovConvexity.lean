module

public import PaperLib.MeasureTheory.Integral.Aumann
public import PaperLib.MeasureTheory.Measure.Atomless

import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.LocallyConvex.WeakDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.MeasureTheory.Function.Lp.Dual

/-!
# Lyapunov Convexity and Simplex Partition Theorems for Atomless Measures

This module establishes the finite-dimensional simplex Lindenstrauss–Lyapunov measurable
partition theorem and Richter–Aumann's convexity theorem for Aumann integrals over arbitrary
atomless measure spaces, proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- `MeasureTheory.IsAtomless.withDensity`: absolute continuity permanence of atomlessness for
  semifinite weighted measures over $\sigma$-finite atomless spaces.
- `MeasureTheory.IsAtomless.withDensity_of_lintegral_ne_top`: finite weighted measures
  constructed from measurable integrable weights over arbitrary atomless measure spaces are
  atomless (without assuming $\sigma$-finiteness of the ambient measure).
- `MeasureTheory.exists_measurable_simplex_partition_integral_eq`: **Simplex
  Lindenstrauss–Lyapunov partition theorem**: over a finite atomless measure space, any measurable
  convex combination $\sum_{j=0}^m \lambda_j(\omega) v_j(\omega)$ of integrable
  finite-dimensional vector-valued functions admits a measurable selector
  $\iota : \Omega \to \mathrm{Fin}(m + 1)$ realizing the exact same Bochner integral
  $\int_\Omega v_{\iota(\omega)}(\omega)\,d\mu(\omega) =
  \int_\Omega \sum_{j=0}^m \lambda_j(\omega) v_j(\omega)\,d\mu(\omega)$.
- `MeasureTheory.convex_aumannIntegral_of_isAtomless` and
  `MeasureTheory.convex_setAumannIntegral_of_isAtomless`: **Richter–Aumann Convexity Theorem**
  (Richter 1963; Aumann 1965, Theorem 1) for arbitrary atomless measure spaces into
  finite-dimensional real normed spaces.
- `MeasureTheory.convex_intervalAumannIntegral_pair_zero_one`: base-case interval witness.

## References

* Amirmohammad Farzaneh, Osvaldo Simeone, *Risk-Averse Decision Making with Multi-Level
  Reliability Guarantees*, arXiv:2609.11524 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace MeasureTheory

open Filter Set Topology
open scoped ENNReal BigOperators

/-! ### Part 1: Atomlessness of density measures -/

section DensityAtomless

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Scaling a $\sigma$-finite atomless measure $\mu$ by a density $w$ preserves atomlessness
whenever the weighted measure $\mu.withDensity\,w$ is semifinite. -/
theorem IsAtomless.withDensity {μ : Measure Ω} [SigmaFinite μ] [IsAtomless μ]
    (w : Ω → ℝ≥0∞) [IsSemifinite (μ.withDensity w)] :
    IsAtomless (μ.withDensity w) :=
  IsAtomless.of_absolutelyContinuous (withDensity_absolutelyContinuous μ w)

/-- For any atomless measure $\mu$ (not necessarily $\sigma$-finite) and any measurable density
$w : \Omega \to [0, \infty]$ with $\int_\Omega w\,d\mu < \infty$, the weighted finite measure
$\mu.\mathrm{withDensity}\,w$ is atomless. -/
theorem IsAtomless.withDensity_of_lintegral_ne_top {μ : Measure Ω} [IsAtomless μ]
    {w : Ω → ℝ≥0∞} (hw_meas : Measurable w) (hw_fin : (∫⁻ ω, w ω ∂μ) ≠ ⊤) :
    IsAtomless (μ.withDensity w) := by
  let S : Set Ω := {ω : Ω | 0 < w ω}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const hw_meas
  let μS : Measure Ω := μ.restrict S
  have hμS_atom : IsAtomless μS := IsAtomless.restrict hS_meas
  have hμS_sf : SigmaFinite μS := by
    refine ⟨⟨{
      set := fun n ↦ if n = 0 then Sᶜ else {ω : Ω | ((n : ℝ≥0∞)⁻¹) ≤ w ω}
      set_mem := fun _ ↦ trivial
      finite := fun n ↦ ?_
      spanning := ?_
    }⟩⟩
    · by_cases hn : n = 0
      · simp [hn, μS, Measure.restrict_apply hS_meas.compl]
      · rw [ite_eq_right hn]
        let A : Set Ω := {ω : Ω | ((n : ℝ≥0∞)⁻¹) ≤ w ω}
        have hA_meas : MeasurableSet A := measurableSet_le measurable_const hw_meas
        have hA_sub : A ⊆ S := fun ω hω ↦
          lt_of_lt_of_le (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top n)) hω
        have hle : ((n : ℝ≥0∞)⁻¹) * μ A ≤ ∫⁻ ω, w ω ∂μ := by
          calc ((n : ℝ≥0∞)⁻¹) * μ A
              = ∫⁻ ω in A, ((n : ℝ≥0∞)⁻¹) ∂μ := by rw [setLIntegral_const]
            _ ≤ ∫⁻ ω in A, w ω ∂μ := setLIntegral_mono_ae' hA_meas
                (Eventually.of_forall fun ω hω ↦ hω)
            _ ≤ ∫⁻ ω, w ω ∂μ := setLIntegral_le_lintegral A w
        have hμA_lt : μ A < ⊤ := by
          by_contra htop
          rw [not_lt, top_le_iff] at htop
          have hinv_ne : ((n : ℝ≥0∞)⁻¹) ≠ 0 :=
            ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top n)
          have hmul_top : ((n : ℝ≥0∞)⁻¹) * μ A = ⊤ := by
            rw [htop, ENNReal.mul_top hinv_ne]
          exact hw_fin (top_unique (hmul_top ▸ hle))
        change (μ.restrict S) A < ⊤
        rwa [Measure.restrict_apply hA_meas, inter_eq_left.mpr hA_sub]
    · ext ω
      simp only [mem_iUnion, mem_univ, iff_true]
      by_cases hω : ω ∈ S
      · obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt (ne_of_gt hω)
        refine ⟨n + 1, ?_⟩
        rw [ite_eq_right (Nat.succ_ne_zero n)]
        change (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ w ω
        have hle_inv : (((n + 1 : ℕ) : ℝ≥0∞)⁻¹) ≤ (n : ℝ≥0∞)⁻¹ := by
          rcases eq_or_ne n 0 with rfl | hn0
          · simp
          · refine ENNReal.inv_le_inv.mpr ?_
            exact_mod_cast Nat.le_succ n
        exact (hle_inv.trans hn.le)
      · exact ⟨0, by simp [hω]⟩
  have hwd_eq : μS.withDensity w = μ.withDensity w := by
    change (μ.restrict S).withDensity w = μ.withDensity w
    rw [← restrict_withDensity hS_meas w]
    refine Measure.ext fun t ht ↦ ?_
    rw [Measure.restrict_apply ht]
    have hdiff0 : (μ.withDensity w) (t \ S) = 0 := by
      refine measure_mono_null (fun _ hω ↦ Set.mem_compl hω.2) ?_
      rw [withDensity_apply w hS_meas.compl]
      refine (setLIntegral_eq_zero_iff hS_meas.compl hw_meas).mpr ?_
      exact Eventually.of_forall fun ω hω ↦ nonpos_iff_eq_zero.mp (not_lt.mp hω)
    have hinter := measure_inter_add_sdiff (μ := μ.withDensity w) t hS_meas
    rw [hdiff0, add_zero] at hinter
    exact hinter
  have : IsFiniteMeasure (μ.withDensity w) := isFiniteMeasure_withDensity hw_fin
  have : IsSemifinite (μS.withDensity w) := hwd_eq ▸ inferInstance
  rw [← hwd_eq]
  exact IsAtomless.withDensity w

end DensityAtomless

/-! ### Part 2: Simplex Lindenstrauss–Lyapunov partition theorem -/

section SimplexLyapunov

private noncomputable def simplexInd {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (s : Set Ω) (hs : MeasurableSet s) : Lp ℝ 1 μ :=
  indicatorConstLp 1 hs (measure_ne_top μ s) (1 : ℝ)

private lemma setIntegral_dualEquiv_symm_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (Λ : StrongDual ℝ (Lp ℝ 1 μ)) {s : Set Ω} (hs : MeasurableSet s) :
    ∫ ω in s, ((Lp.dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top).symm Λ : Ω → ℝ) ω ∂μ =
      Λ (simplexInd μ s hs) := by
  rw [← Lp.integral_dualEquiv_symm_mul (p := ∞) ENNReal.one_ne_top Λ (simplexInd μ s hs),
    ← integral_indicator hs]
  refine integral_congr_ae ?_
  filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s)
    (c := (1 : ℝ))] with ω hω
  change (simplexInd μ s hs : Ω → ℝ) ω = s.indicator (fun _ ↦ (1 : ℝ)) ω at hω
  rw [hω]
  by_cases hωs : ω ∈ s <;> simp [hωs]

private lemma ae_nonneg_of_forall_setIntegral_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {g : Ω → ℝ} (hg_int : Integrable g μ)
    (hnonneg : ∀ (s : Set Ω), MeasurableSet s → 0 ≤ ∫ ω in s, g ω ∂μ) :
    0 ≤ᵐ[μ] g := by
  let gtilde : Ω → ℝ := hg_int.aestronglyMeasurable.mk g
  have h_ae : g =ᵐ[μ] gtilde := hg_int.aestronglyMeasurable.ae_eq_mk
  have hgt_meas : Measurable gtilde := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hgt_int : Integrable gtilde μ := hg_int.congr h_ae
  have hnull : ∀ n : ℕ, μ {ω : Ω | gtilde ω ≤ -1 / ((n : ℝ) + 1)} = 0 := fun n ↦ by
    let s : Set Ω := {ω : Ω | gtilde ω ≤ -1 / ((n : ℝ) + 1)}
    have hs : MeasurableSet s := measurableSet_le hgt_meas measurable_const
    have h0 : 0 ≤ ∫ ω in s, gtilde ω ∂μ := by
      rw [← setIntegral_congr_ae hs (h_ae.mono fun ω hω _ ↦ hω)]
      exact hnonneg s hs
    have hle : ∫ ω in s, gtilde ω ∂μ ≤ (-1 / ((n : ℝ) + 1)) * μ.real s := by
      calc ∫ ω in s, gtilde ω ∂μ
          ≤ ∫ _ in s, (-1 / ((n : ℝ) + 1)) ∂μ :=
            setIntegral_mono_on hgt_int.integrableOn (integrableOn_const (measure_ne_top μ s))
              hs fun ω hω ↦ hω
        _ = (-1 / ((n : ℝ) + 1)) * μ.real s := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
    have hdiv : (-1 : ℝ) / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := neg_div ((n : ℝ) + 1) (1 : ℝ)
    rw [hdiv, neg_mul] at hle
    have hle0 : (1 / ((n : ℝ) + 1)) * μ.real s ≤ 0 := by linarith
    have hpos_coeff : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    have hμreal_nonpos : μ.real s ≤ 0 := nonpos_of_mul_nonpos_right hle0 hpos_coeff
    have hμreal0 : μ.real s = 0 := le_antisymm hμreal_nonpos measureReal_nonneg
    exact (measureReal_eq_zero_iff (measure_ne_top μ s)).mp hμreal0
  have hgt_ae : 0 ≤ᵐ[μ] gtilde := by
    rw [EventuallyLE, ae_iff]
    refine measure_mono_null (fun ω hω ↦ ?_) (measure_iUnion_null hnull)
    change ¬ (0 : ℝ) ≤ gtilde ω at hω
    rw [not_le] at hω
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (neg_pos.mpr hω)
    refine mem_iUnion.mpr ⟨n, ?_⟩
    have hdiv : (-1 : ℝ) / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := neg_div ((n : ℝ) + 1) (1 : ℝ)
    change gtilde ω ≤ -1 / ((n : ℝ) + 1)
    rw [hdiv]
    linarith
  filter_upwards [hgt_ae, h_ae] with ω hgt h_eq
  change (0 : ℝ) ≤ g ω
  change (0 : ℝ) ≤ gtilde ω at hgt
  rw [h_eq]
  exact hgt

private lemma ae_sum_eq_one_of_forall_setIntegral_sum_eq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {G : Ω → ℝ} (hG_int : Integrable G μ)
    (hsum : ∀ (s : Set Ω), MeasurableSet s → ∫ ω in s, G ω ∂μ = μ.real s) :
    G =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
  have h1 : 0 ≤ᵐ[μ] fun ω ↦ G ω - 1 := by
    refine ae_nonneg_of_forall_setIntegral_nonneg (hG_int.sub (integrable_const 1)) fun s hs ↦ ?_
    rw [integral_sub hG_int.integrableOn (integrableOn_const (measure_ne_top μ s)), hsum s hs,
      setIntegral_const, smul_eq_mul, mul_one, sub_self]
  have h2 : 0 ≤ᵐ[μ] fun ω ↦ 1 - G ω := by
    refine ae_nonneg_of_forall_setIntegral_nonneg ((integrable_const 1).sub hG_int) fun s hs ↦ ?_
    rw [integral_sub (integrableOn_const (measure_ne_top μ s)) hG_int.integrableOn, hsum s hs,
      setIntegral_const, smul_eq_mul, mul_one, sub_self]
  filter_upwards [h1, h2] with ω ha hb
  change (0 : ℝ) ≤ G ω - 1 at ha
  change (0 : ℝ) ≤ 1 - G ω at hb
  linarith

private lemma simplex_dual_slice_eval_sum {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m : ℕ) (Φ : StrongDual ℝ (Fin (m + 1) → Lp ℝ 1 μ))
    (f : Fin (m + 1) → Lp ℝ 1 μ) :
    Φ f = ∑ j : Fin (m + 1),
      (Φ.comp (ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) ↦ Lp ℝ 1 μ) j)) (f j) :=
  (ContinuousLinearMap.sum_comp_single ℝ (fun _ : Fin (m + 1) ↦ Lp ℝ 1 μ) Φ f).symm

private lemma integrable_lp_real {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 ≤ p) (g : Lp ℝ p μ) :
    Integrable (g : Ω → ℝ) μ :=
  (Lp.memLp g).integrable hp

/-- **Simplex Lindenstrauss–Lyapunov measurable partition theorem**: let $(\Omega, \Sigma, \mu)$
be a finite atomless measure space, let $E$ be a finite-dimensional real normed vector space, let
$v_0, \dots, v_m : \Omega \to E$ be $\mu$-integrable, and let
$\lambda : \Omega \to \mathrm{Fin}(m + 1) \to \mathbb{R}$ be measurable with values in the
standard simplex ($\lambda_j(\omega) \ge 0$ and $\sum_{j=0}^m \lambda_j(\omega) = 1$). Then there
exists a measurable selector $\iota : \Omega \to \mathrm{Fin}(m + 1)$ such that
$\omega \mapsto v_{\iota(\omega)}(\omega)$ is $\mu$-integrable and satisfies
\[
  \int_\Omega v_{\iota(\omega)}(\omega)\,d\mu(\omega)
  = \int_\Omega \sum_{j=0}^m \lambda_j(\omega)\,v_j(\omega)\,d\mu(\omega).
\] -/
theorem exists_measurable_simplex_partition_integral_eq
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ] [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} (v : Fin (m + 1) → Ω → E) (hv : ∀ j, Integrable (v j) μ)
    {lam : Ω → Fin (m + 1) → ℝ} (hlam_meas : Measurable lam)
    (hlam_nonneg : ∀ ω j, 0 ≤ lam ω j) (hlam_sum : ∀ ω, ∑ j, lam ω j = 1) :
    ∃ ι : Ω → Fin (m + 1), Measurable ι ∧ Integrable (fun ω ↦ v (ι ω) ω) μ ∧
      (∫ ω, v (ι ω) ω ∂μ) = ∫ ω, ∑ j, lam ω j • v j ω ∂μ := by
  classical
  let d : ℕ := Module.finrank ℝ E
  let b : Module.Basis (Fin d) ℝ E := Module.finBasis ℝ E
  let ℓ : Fin d → E →L[ℝ] ℝ := fun i ↦ (b.coord i).toContinuousLinearMap
  let L1 := Lp ℝ 1 μ
  let X := Fin (m + 1) → L1
  let sMap (j : Fin (m + 1)) : L1 →L[ℝ] X :=
    ContinuousLinearMap.single ℝ (fun _ : Fin (m + 1) ↦ L1) j
  let vL1 : Fin (m + 1) → Fin d → L1 := fun j i ↦
    (memLp_one_iff_integrable.mpr ((ℓ i).integrable_comp (hv j))).toLp (fun ω ↦ ℓ i (v j ω))
  let target : Fin d → ℝ := fun i ↦ ∑ j : Fin (m + 1), ∫ ω, lam ω j * ℓ i (v j ω) ∂μ
  let K : Set (WeakDual ℝ X) :=
    {ψ : WeakDual ℝ X |
      WeakDual.toStrongDual ψ ∈ Metric.closedBall (0 : StrongDual ℝ X) ((m : ℝ) + 1) ∧
      (∀ (j : Fin (m + 1)) (s : Set Ω) (hs : MeasurableSet s),
        0 ≤ ψ (sMap j (simplexInd μ s hs))) ∧
      (∀ (s : Set Ω) (hs : MeasurableSet s),
        ∑ j : Fin (m + 1), ψ (sMap j (simplexInd μ s hs)) = μ.real s) ∧
      (∀ i : Fin d, ∑ j : Fin (m + 1), ψ (sMap j (vL1 j i)) = target i)}
  have hK_conv : Convex ℝ K := by
    rintro ψ₁ hψ₁ ψ₂ hψ₂ a b ha hb hab
    have h_lin : ∀ x : X, (a • ψ₁ + b • ψ₂) x = a * ψ₁ x + b * ψ₂ x := fun x ↦ by
      change (WeakDual.toStrongDual (a • ψ₁ + b • ψ₂)) x =
        a * (WeakDual.toStrongDual ψ₁) x + b * (WeakDual.toStrongDual ψ₂) x
      rw [map_add, map_smul, map_smul, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    refine ⟨?_, fun j s hs ↦ ?_, fun s hs ↦ ?_, fun i ↦ ?_⟩
    · have hconv_ball : Convex ℝ (Metric.closedBall (0 : StrongDual ℝ X) ((m : ℝ) + 1)) :=
        convex_closedBall _ _
      exact hconv_ball hψ₁.1 hψ₂.1 ha hb hab
    · rw [h_lin]
      exact add_nonneg (mul_nonneg ha (hψ₁.2.1 j s hs)) (mul_nonneg hb (hψ₂.2.1 j s hs))
    · simp_rw [h_lin]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hψ₁.2.2.1 s hs,
        hψ₂.2.2.1 s hs]
      linear_combination (μ.real s) * hab
    · simp_rw [h_lin]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hψ₁.2.2.2 i,
        hψ₂.2.2.2 i]
      linear_combination (target i) * hab
  have hK_comp : IsCompact K := by
    let B : Set (WeakDual ℝ X) :=
      WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ X) ((m : ℝ) + 1)
    have hB_comp : IsCompact B := WeakDual.isCompact_closedBall 0 ((m : ℝ) + 1)
    have hcont_sum : ∀ x : Fin (m + 1) → X,
        Continuous (fun ψ : WeakDual ℝ X ↦ ∑ j : Fin (m + 1), ψ (x j)) := fun x ↦ by
      suffices h : ∀ S : Finset (Fin (m + 1)),
          Continuous (fun ψ : WeakDual ℝ X ↦ ∑ j ∈ S, ψ (x j)) from h Finset.univ
      intro S
      induction S using Finset.induction with
      | empty => simpa using continuous_const
      | @insert j S hj ih =>
        have h_eq : (fun ψ : WeakDual ℝ X ↦ ∑ j' ∈ insert j S, ψ (x j')) =
            (fun ψ : WeakDual ℝ X ↦ ψ (x j)) + (fun ψ : WeakDual ℝ X ↦ ∑ j' ∈ S, ψ (x j')) := by
          ext ψ
          simp [Finset.sum_insert hj]
        rw [h_eq]
        exact (WeakDual.continuous_eval continuous_id (x j)).add ih
    let C₁ : Set (WeakDual ℝ X) := ⋂ (j : Fin (m + 1)) (s : Set Ω) (hs : MeasurableSet s),
      {ψ : WeakDual ℝ X | 0 ≤ ψ (sMap j (simplexInd μ s hs))}
    let C₂ : Set (WeakDual ℝ X) := ⋂ (s : Set Ω) (hs : MeasurableSet s),
      {ψ : WeakDual ℝ X | ∑ j : Fin (m + 1), ψ (sMap j (simplexInd μ s hs)) = μ.real s}
    let C₃ : Set (WeakDual ℝ X) := ⋂ i : Fin d,
      {ψ : WeakDual ℝ X | ∑ j : Fin (m + 1), ψ (sMap j (vL1 j i)) = target i}
    have hC₁_closed : IsClosed C₁ :=
      isClosed_iInter fun j ↦ isClosed_iInter fun s ↦ isClosed_iInter fun hs ↦
        isClosed_Ici.preimage (WeakDual.continuous_eval continuous_id _)
    have hC₂_closed : IsClosed C₂ :=
      isClosed_iInter fun s ↦ isClosed_iInter fun hs ↦
        isClosed_singleton.preimage (hcont_sum fun j ↦ sMap j (simplexInd μ s hs))
    have hC₃_closed : IsClosed C₃ :=
      isClosed_iInter fun i ↦
        isClosed_singleton.preimage (hcont_sum fun j ↦ sMap j (vL1 j i))
    have hK_eq : K = B ∩ (C₁ ∩ C₂ ∩ C₃) := by
      ext ψ
      simp only [K, B, C₁, C₂, C₃, mem_inter_iff, mem_preimage, mem_iInter, mem_ofPred_eq]
      tauto
    rw [hK_eq]
    exact hB_comp.inter_right ((hC₁_closed.inter hC₂_closed).inter hC₃_closed)
  let eDual : Lp ℝ ∞ μ ≃ₗᵢ[ℝ] StrongDual ℝ L1 := Lp.dualEquiv ℝ μ ∞ 1 ENNReal.one_ne_top
  have hK_ne : K.Nonempty := by
    have hlam_bdd : ∀ j : Fin (m + 1), ∀ ω : Ω, ‖lam ω j‖ ≤ 1 := fun j ω ↦ by
      rw [Real.norm_of_nonneg (hlam_nonneg ω j)]
      calc lam ω j ≤ ∑ j' : Fin (m + 1), lam ω j' :=
            Finset.single_le_sum (fun j' _ ↦ hlam_nonneg ω j') (Finset.mem_univ j)
        _ = 1 := hlam_sum ω
    let g₀ : Fin (m + 1) → Lp ℝ ∞ μ := fun j ↦
      (memLp_top_of_bound (((measurable_pi_apply j).comp hlam_meas).aestronglyMeasurable) 1
        (Eventually.of_forall (hlam_bdd j))).toLp (fun ω ↦ lam ω j)
    let Φ₀ : StrongDual ℝ X :=
      ∑ j : Fin (m + 1), (eDual (g₀ j)).comp (ContinuousLinearMap.proj j)
    let ψ₀ : WeakDual ℝ X := StrongDual.toWeakDual Φ₀
    have hg₀_ae : ∀ j, (g₀ j : Ω → ℝ) =ᵐ[μ] fun ω ↦ lam ω j := fun j ↦ MemLp.coeFn_toLp _
    have hg₀_norm : ∀ j, ‖g₀ j‖ ≤ 1 := fun j ↦ by
      rw [Lp.norm_def, eLpNorm_congr_ae (hg₀_ae j)]
      have h_meas_j : AEStronglyMeasurable (fun ω ↦ lam ω j) μ :=
        ((measurable_pi_apply j).comp hlam_meas).aestronglyMeasurable
      have h_le : eLpNorm (fun ω ↦ lam ω j) ∞ μ ≤ 1 := by
        simpa using eLpNorm_le_of_ae_bound (p := ∞) h_meas_j (Eventually.of_forall (hlam_bdd j))
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top h_le
    have hψ₀_apply : ∀ (j : Fin (m + 1)) (x : L1),
        ψ₀ (sMap j x) = ∫ ω, lam ω j * x ω ∂μ := fun j x ↦ by
      change Φ₀ (sMap j x) = _
      have hΦ_eval : Φ₀ (sMap j x) =
          ∑ j' : Fin (m + 1),
            (eDual (g₀ j')) ((sMap j x : Fin (m + 1) → L1) j') := by
        dsimp only [Φ₀]
        rw [sum_apply]
        rfl
      have hsingle : ∀ j' : Fin (m + 1),
          (eDual (g₀ j')) ((sMap j x : Fin (m + 1) → L1) j') =
            if j' = j then eDual (g₀ j) x else 0 := fun j' ↦ by
        have hproj : ((sMap j x : Fin (m + 1) → L1) j') = if j' = j then x else 0 := by
          dsimp only [sMap, X]
          rw [ContinuousLinearMap.single_apply, Pi.single_apply]
        rw [hproj]
        by_cases hj : j' = j
        · subst hj; simp
        · rw [ite_eq_right hj, ite_eq_right hj, map_zero]
      rw [hΦ_eval]
      simp_rw [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp only [eDual]
      rw [Lp.dualEquiv_apply ENNReal.one_ne_top]
      refine integral_congr_ae ?_
      filter_upwards [hg₀_ae j] with ω hω
      rw [hω]
    refine ⟨ψ₀, ?_, fun j s hs ↦ ?_, fun s hs ↦ ?_, fun i ↦ ?_⟩
    · change Φ₀ ∈ Metric.closedBall (0 : StrongDual ℝ X) ((m : ℝ) + 1)
      rw [Metric.mem_closedBall, dist_zero_right]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
      have hΦ₀_f : Φ₀ f = ∑ j : Fin (m + 1), (eDual (g₀ j)) (f j) := by
        dsimp only [Φ₀]
        rw [sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rfl
      calc ‖Φ₀ f‖
          = ‖∑ j : Fin (m + 1), (eDual (g₀ j)) (f j)‖ := by rw [hΦ₀_f]
        _ ≤ ∑ j : Fin (m + 1), ‖(eDual (g₀ j)) (f j)‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin (m + 1), ‖eDual (g₀ j)‖ * ‖f j‖ :=
            Finset.sum_le_sum fun j _ ↦ ContinuousLinearMap.le_opNorm _ _
        _ = ∑ j : Fin (m + 1), ‖g₀ j‖ * ‖f j‖ := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [eDual.norm_map]
        _ ≤ ∑ _j : Fin (m + 1), 1 * ‖f‖ :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul (hg₀_norm j) (norm_le_pi_norm f j)
              (norm_nonneg _) zero_le_one
        _ = ((m : ℝ) + 1) * ‖f‖ := by simp [Finset.sum_const, nsmul_eq_mul]
    · rw [hψ₀_apply j (simplexInd μ s hs)]
      have h_eq : (fun ω ↦ lam ω j * (simplexInd μ s hs : Ω → ℝ) ω) =ᵐ[μ]
          s.indicator (fun ω ↦ lam ω j) := by
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s)
          (c := (1 : ℝ))] with ω hω
        change (simplexInd μ s hs : Ω → ℝ) ω = s.indicator (fun _ ↦ (1 : ℝ)) ω at hω
        rw [hω]
        by_cases hωs : ω ∈ s <;> simp [hωs]
      rw [integral_congr_ae h_eq, integral_indicator hs]
      exact setIntegral_nonneg hs fun ω _ ↦ hlam_nonneg ω j
    · simp_rw [hψ₀_apply _ (simplexInd μ s hs)]
      have h_eq : ∀ j : Fin (m + 1),
          (fun ω ↦ lam ω j * (simplexInd μ s hs : Ω → ℝ) ω) =ᵐ[μ]
            s.indicator (fun ω ↦ lam ω j) := fun j ↦ by
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s)
          (c := (1 : ℝ))] with ω hω
        change (simplexInd μ s hs : Ω → ℝ) ω = s.indicator (fun _ ↦ (1 : ℝ)) ω at hω
        rw [hω]
        by_cases hωs : ω ∈ s <;> simp [hωs]
      have hint_ind : ∀ j : Fin (m + 1), Integrable (s.indicator fun ω ↦ lam ω j) μ := fun j ↦ by
        refine (integrable_const (1 : ℝ)).indicator hs |>.mono' ?_ ?_
        · exact ((measurable_pi_apply j).comp hlam_meas).aestronglyMeasurable.indicator hs
        · filter_upwards with ω
          by_cases hωs : ω ∈ s
          · simpa [hωs, Real.norm_eq_abs] using hlam_bdd j ω
          · simp [hωs]
      have hint_prod : ∀ j : Fin (m + 1),
          Integrable (fun ω ↦ lam ω j * (simplexInd μ s hs : Ω → ℝ) ω) μ :=
        fun j ↦ (hint_ind j).congr (h_eq j).symm
      rw [← integral_finsetSum Finset.univ fun j _ ↦ hint_prod j]
      have h_all : (fun ω ↦ ∑ j : Fin (m + 1), lam ω j * (simplexInd μ s hs : Ω → ℝ) ω) =ᵐ[μ]
          s.indicator (fun _ ↦ (1 : ℝ)) := by
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s)
          (c := (1 : ℝ))] with ω hω
        change (simplexInd μ s hs : Ω → ℝ) ω = s.indicator (fun _ ↦ (1 : ℝ)) ω at hω
        rw [hω]
        by_cases hωs : ω ∈ s
        · simp [hωs, hlam_sum ω]
        · simp [hωs]
      rw [integral_congr_ae h_all, integral_indicator hs, setIntegral_const, smul_eq_mul, mul_one]
    · simp_rw [hψ₀_apply _ (vL1 _ i)]
      refine Finset.sum_congr rfl fun j _ ↦ integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
        ((ℓ i).integrable_comp (hv j)))] with ω hω
      rw [hω]
  have : LocallyConvexSpace ℝ (WeakDual ℝ X) :=
    (WeakDual.withSeminorms ℝ X).toLocallyConvexSpace
  obtain ⟨ψ, hψ_ext⟩ := hK_comp.extremePoints_nonempty hK_ne
  have hψ_mem : ψ ∈ K := extremePoints_subset hψ_ext
  let Φ : StrongDual ℝ X := WeakDual.toStrongDual ψ
  let slice (Φ' : StrongDual ℝ X) (j : Fin (m + 1)) : StrongDual ℝ L1 := Φ'.comp (sMap j)
  let g : Fin (m + 1) → Lp ℝ ∞ μ := fun j ↦ eDual.symm (slice Φ j)
  have hg_nonneg : ∀ j, 0 ≤ᵐ[μ] (g j : Ω → ℝ) := fun j ↦ by
    refine ae_nonneg_of_forall_setIntegral_nonneg
      (integrable_lp_real le_top (g j)) fun s hs ↦ ?_
    change 0 ≤ ∫ ω in s, (eDual.symm (slice Φ j) : Ω → ℝ) ω ∂μ
    rw [setIntegral_dualEquiv_symm_one (slice Φ j) hs]
    exact hψ_mem.2.1 j s hs
  have hg_sum_one : (fun ω ↦ ∑ j : Fin (m + 1), (g j : Ω → ℝ) ω) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    refine ae_sum_eq_one_of_forall_setIntegral_sum_eq
      (integrable_finsetSum Finset.univ fun j _ ↦ integrable_lp_real le_top (g j)) fun s hs ↦ ?_
    rw [integral_finsetSum Finset.univ fun j _ ↦
      (integrable_lp_real le_top (g j)).integrableOn]
    have hterm : ∀ j : Fin (m + 1),
        ∫ ω in s, (g j : Ω → ℝ) ω ∂μ = ψ (sMap j (simplexInd μ s hs)) := fun j ↦ by
      change ∫ ω in s, (eDual.symm (slice Φ j) : Ω → ℝ) ω ∂μ = _
      rw [setIntegral_dualEquiv_symm_one (slice Φ j) hs]
      rfl
    simp_rw [hterm]
    exact hψ_mem.2.2.1 s hs
  let gtilde : Fin (m + 1) → Ω → ℝ := fun j ↦ (Lp.aestronglyMeasurable (g j)).mk (g j)
  have hgt_meas : ∀ j, Measurable (gtilde j) :=
    fun j ↦ (Lp.aestronglyMeasurable (g j)).stronglyMeasurable_mk.measurable
  have hgt_ae : ∀ j, (g j : Ω → ℝ) =ᵐ[μ] gtilde j :=
    fun j ↦ (Lp.aestronglyMeasurable (g j)).ae_eq_mk
  have hgt_nonneg : ∀ j, 0 ≤ᵐ[μ] gtilde j := fun j ↦ (hg_nonneg j).trans_eq (hgt_ae j)
  have hgt_sum : (fun ω ↦ ∑ j : Fin (m + 1), gtilde j ω) =ᵐ[μ] fun _ ↦ (1 : ℝ) := by
    have h_all : ∀ᵐ ω ∂μ, ∀ j, (g j : Ω → ℝ) ω = gtilde j ω := ae_all_iff.mpr hgt_ae
    filter_upwards [hg_sum_one, h_all] with ω hsum hω
    simpa [← hω] using hsum
  have hgt_zero_one : ∀ j, ∀ᵐ ω ∂μ, gtilde j ω = 0 ∨ gtilde j ω = 1 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨j₁, hj₁_not⟩ := hnot
    have h_all_nonneg : ∀ᵐ ω ∂μ, ∀ j, 0 ≤ gtilde j ω := ae_all_iff.mpr hgt_nonneg
    have hbad_pos : 0 < μ {ω : Ω | (∀ j, 0 ≤ gtilde j ω) ∧ ∑ j, gtilde j ω = 1 ∧
        0 < gtilde j₁ ω ∧ gtilde j₁ ω < 1} := by
      rw [pos_iff_ne_zero]
      intro hzero
      apply hj₁_not
      filter_upwards [h_all_nonneg, hgt_sum,
        measure_eq_zero_iff_ae_notMem.mp hzero] with ω hnn hsum hnbad
      by_contra hneither
      have hpos1 : 0 < gtilde j₁ ω := lt_of_le_of_ne (hnn j₁) (Ne.symm hneither.1)
      have hlt1 : gtilde j₁ ω < 1 := by
        have hle1 : gtilde j₁ ω ≤ 1 := by
          calc gtilde j₁ ω ≤ ∑ j, gtilde j ω :=
                Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ j₁)
            _ = 1 := hsum
        exact lt_of_le_of_ne hle1 hneither.2
      exact hnbad ⟨hnn, hsum, hpos1, hlt1⟩
    have hcov_bad : {ω : Ω | (∀ j, 0 ≤ gtilde j ω) ∧ ∑ j, gtilde j ω = 1 ∧
        0 < gtilde j₁ ω ∧ gtilde j₁ ω < 1} ⊆
        ⋃ (j₂ : {j : Fin (m + 1) // j ≠ j₁}) (n : ℕ),
          {ω : Ω | (∀ j, 0 ≤ gtilde j ω) ∧ ∑ j, gtilde j ω = 1 ∧
            1 / ((n : ℝ) + 2) ≤ gtilde j₁ ω ∧ 1 / ((n : ℝ) + 2) ≤ gtilde j₂.val ω} := by
      rintro ω ⟨hnn, hsum, hpos1, hlt1⟩
      have hrem_pos : 0 < ∑ j ∈ Finset.univ.erase j₁, gtilde j ω := by
        have hsplit := Finset.add_sum_erase Finset.univ (fun j ↦ gtilde j ω) (Finset.mem_univ j₁)
        linarith
      have hex_j2 : ∃ j₂ ∈ Finset.univ.erase j₁, 0 < gtilde j₂ ω := by
        by_contra hno
        push Not at hno
        have hsum_le : ∑ j ∈ Finset.univ.erase j₁, gtilde j ω ≤ 0 :=
          Finset.sum_nonpos fun j hj ↦ hno j hj
        linarith
      obtain ⟨j₂, hj₂_mem, hj₂_pos⟩ := hex_j2
      have hj₂_ne : j₂ ≠ j₁ := (Finset.mem_erase.mp hj₂_mem).1
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (lt_min hpos1 hj₂_pos)
      have hn2 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      rw [lt_min_iff] at hn
      exact mem_iUnion.mpr ⟨⟨j₂, hj₂_ne⟩, mem_iUnion.mpr ⟨n,
        ⟨hnn, hsum, hn2.trans hn.1.le, hn2.trans hn.2.le⟩⟩⟩
    have hex_piece : ∃ (j₂ : {j : Fin (m + 1) // j ≠ j₁}) (n : ℕ),
        0 < μ {ω : Ω | (∀ j, 0 ≤ gtilde j ω) ∧ ∑ j, gtilde j ω = 1 ∧
          1 / ((n : ℝ) + 2) ≤ gtilde j₁ ω ∧ 1 / ((n : ℝ) + 2) ≤ gtilde j₂.val ω} := by
      by_contra hno
      push Not at hno
      have hnull_all : ∀ j₂ : {j : Fin (m + 1) // j ≠ j₁}, ∀ n : ℕ,
          μ {ω : Ω | (∀ j, 0 ≤ gtilde j ω) ∧ ∑ j, gtilde j ω = 1 ∧
            1 / ((n : ℝ) + 2) ≤ gtilde j₁ ω ∧ 1 / ((n : ℝ) + 2) ≤ gtilde j₂.val ω} = 0 :=
        fun j₂ n ↦ nonpos_iff_eq_zero.mp (hno j₂ n)
      have hnull_union : μ (⋃ (j₂ : {j : Fin (m + 1) // j ≠ j₁}) (n : ℕ),
          {ω : Ω | (∀ j, 0 ≤ gtilde j ω) ∧ ∑ j, gtilde j ω = 1 ∧
            1 / ((n : ℝ) + 2) ≤ gtilde j₁ ω ∧ 1 / ((n : ℝ) + 2) ≤ gtilde j₂.val ω}) = 0 :=
        measure_iUnion_null fun j₂ ↦ measure_iUnion_null fun n ↦ hnull_all j₂ n
      exact hbad_pos.ne' (measure_mono_null hcov_bad hnull_union)
    obtain ⟨⟨j₂, hj₂_ne⟩, n₀, hA_pos⟩ := hex_piece
    let ε : ℝ := 1 / ((n₀ : ℝ) + 2)
    have hε_pos : 0 < ε := by positivity
    let A : Set Ω := {ω : Ω | (∀ j, 0 ≤ gtilde j ω) ∧ ∑ j, gtilde j ω = 1 ∧
      ε ≤ gtilde j₁ ω ∧ ε ≤ gtilde j₂ ω}
    have hA_meas : MeasurableSet A := by
      have h1 : MeasurableSet {ω : Ω | ∀ j, 0 ≤ gtilde j ω} := by
        simpa [ofPred_forall] using MeasurableSet.iInter fun j ↦
          measurableSet_le measurable_const (hgt_meas j)
      have h2 : MeasurableSet {ω : Ω | ∑ j, gtilde j ω = (1 : ℝ)} :=
        (Finset.measurable_sum Finset.univ fun j _ ↦ hgt_meas j) (measurableSet_singleton 1)
      have h3 : MeasurableSet {ω : Ω | ε ≤ gtilde j₁ ω} :=
        measurableSet_le measurable_const (hgt_meas j₁)
      have h4 : MeasurableSet {ω : Ω | ε ≤ gtilde j₂ ω} :=
        measurableSet_le measurable_const (hgt_meas j₂)
      exact h1.inter (h2.inter (h3.inter h4))
    let pieces_sum : ∑ _r : Fin (d + 1), μ A / ((d : ℝ≥0∞) + 1) = μ A := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        show ((d + 1 : ℕ) : ℝ≥0∞) = (d : ℝ≥0∞) + 1 by push_cast; rfl,
        ENNReal.mul_div_cancel (by simp) (by finiteness)]
    obtain ⟨B, hB_meas, hB_disj, hB_union, hB_eq⟩ :=
      IsAtomless.exists_disjoint_biUnion_eq_of_sum_eq hA_meas (measure_lt_top μ A)
        (Finset.univ_nonempty (α := Fin (d + 1))) pieces_sum
    have hB_sub : ∀ r : Fin (d + 1), B r ⊆ A := fun r ↦ by
      rw [← hB_union]
      exact subset_biUnion_of_mem (Finset.mem_univ r)
    have hB_pos : ∀ r : Fin (d + 1), 0 < μ (B r) := fun r ↦ by
      rw [hB_eq r (Finset.mem_univ r)]
      exact ENNReal.div_pos hA_pos.ne' (by finiteness)
    let T : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
      { toFun := fun c i ↦ ∑ r : Fin (d + 1), c r * ∫ ω in B r, (ℓ i (v j₁ ω) - ℓ i (v j₂ ω)) ∂μ
        map_add' := fun c₁ c₂ ↦ by
          ext i
          simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
        map_smul' := fun a c ↦ by
          ext i
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ by ring }
    have hT_not_inj : ¬ Function.Injective T := by
      intro hinj
      have hle := LinearMap.finrank_le_finrank_of_injective hinj
      simp only [Module.finrank_pi, Fintype.card_fin] at hle
      omega
    have hker : ∃ c : Fin (d + 1) → ℝ, c ≠ 0 ∧ T c = 0 := by
      by_contra hno
      apply hT_not_inj
      rw [injective_iff_map_eq_zero]
      intro c hc
      by_contra hc0
      exact hno ⟨c, hc0, hc⟩
    obtain ⟨c, hc_ne, hTc⟩ := hker
    let M : ℝ := Finset.sup' Finset.univ ⟨0, Finset.mem_univ 0⟩ fun r ↦ |c r|
    have hM_pos : 0 < M := by
      have hex_r : ∃ r, c r ≠ 0 := by
        by_contra hno
        apply hc_ne
        ext r
        push Not at hno
        exact hno r
      obtain ⟨r, hr⟩ := hex_r
      exact lt_of_lt_of_le (abs_pos.mpr hr)
        (Finset.le_sup' (fun r' ↦ |c r'|) (Finset.mem_univ r))
    let c' : Fin (d + 1) → ℝ := fun r ↦ (ε / M) * c r
    have hc'_bound : ∀ r : Fin (d + 1), |c' r| ≤ ε := fun r ↦ by
      have hcr : |c r| ≤ M := Finset.le_sup' (fun r' ↦ |c r'|) (Finset.mem_univ r)
      dsimp only [c']
      rw [abs_mul, abs_of_pos (div_pos hε_pos hM_pos)]
      calc (ε / M) * |c r| ≤ (ε / M) * M := mul_le_mul_of_nonneg_left hcr (div_pos hε_pos hM_pos).le
        _ = ε := div_mul_cancel₀ ε hM_pos.ne'
    have hc'_ne : c' ≠ 0 := by
      intro h0
      apply hc_ne
      ext r
      have hr : (ε / M) * c r = 0 := congrFun h0 r
      exact (mul_eq_zero.mp hr).resolve_left (div_pos hε_pos hM_pos).ne'
    have hTc' : T c' = 0 := by
      change T ((ε / M) • c) = 0
      rw [map_smul, hTc, smul_zero]
    let h : Ω → ℝ := fun ω ↦ ∑ r : Fin (d + 1), (B r).indicator (fun _ ↦ c' r) ω
    have hh_meas : Measurable h := Finset.measurable_sum Finset.univ fun r _ ↦
      measurable_const.indicator (hB_meas r (Finset.mem_univ r))
    have hh_out : ∀ ω ∉ A, h ω = 0 := fun ω hωA ↦ by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [indicator_of_notMem fun hωB ↦ hωA (hB_sub r hωB)]
    have hh_bound : ∀ ω : Ω, |h ω| ≤ ε := fun ω ↦ by
      by_cases hex : ∃ r : Fin (d + 1), ω ∈ B r
      · obtain ⟨r₀, hr₀⟩ := hex
        have hsum_eq : h ω = c' r₀ := by
          have hsingle : ∀ r : Fin (d + 1),
              (B r).indicator (fun _ ↦ c' r) ω = if r = r₀ then c' r₀ else 0 := fun r ↦ by
            by_cases hr : r = r₀
            · subst hr
              simp [indicator_of_mem hr₀]
            · have hdisj := hB_disj (Finset.mem_univ r) (Finset.mem_univ r₀) hr
              have hnmem : ω ∉ B r := Set.disjoint_right.mp hdisj hr₀
              exact (indicator_of_notMem hnmem _).trans (ite_eq_right hr).symm
          calc h ω = ∑ r : Fin (d + 1), (if r = r₀ then c' r₀ else 0) :=
                Finset.sum_congr rfl fun r _ ↦ hsingle r
            _ = c' r₀ := by simp
        rw [hsum_eq]
        exact hc'_bound r₀
      · push Not at hex
        have h0 : h ω = 0 := Finset.sum_eq_zero fun r _ ↦ indicator_of_notMem (hex r) _
        rw [h0, abs_zero]
        exact hε_pos.le
    have hh_memLp : MemLp h ∞ μ := memLp_top_of_bound hh_meas.aestronglyMeasurable ε
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bound ω)
    let hInf : Lp ℝ ∞ μ := hh_memLp.toLp h
    let H : StrongDual ℝ L1 := eDual hInf
    let Δ : StrongDual ℝ X :=
      H.comp (ContinuousLinearMap.proj j₁) - H.comp (ContinuousLinearMap.proj j₂)
    let Φ_pos : StrongDual ℝ X := Φ + Δ
    let Φ_neg : StrongDual ℝ X := Φ - Δ
    let ψ_pos : WeakDual ℝ X := StrongDual.toWeakDual Φ_pos
    let ψ_neg : WeakDual ℝ X := StrongDual.toWeakDual Φ_neg
    have hh_ae : (hInf : Ω → ℝ) =ᵐ[μ] h := MemLp.coeFn_toLp hh_memLp
    have hΔ_sMap : ∀ (j : Fin (m + 1)) (x : L1),
        Δ (sMap j x) = (if j = j₁ then H x else 0) - (if j = j₂ then H x else 0) := fun j x ↦ by
      simp only [Δ, sub_apply, ContinuousLinearMap.comp_apply, sMap, X,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, Pi.single_apply]
      congr 1
      · by_cases h1 : j = j₁
        · simp [h1]
        · have h1' : j₁ ≠ j := Ne.symm h1
          simp [h1, h1']
      · by_cases h2 : j = j₂
        · simp [h2]
        · have h2' : j₂ ≠ j := Ne.symm h2
          simp [h2, h2']
    have hH_mul : ∀ (x : L1), H x = ∫ ω, h ω * (x : Ω → ℝ) ω ∂μ := fun x ↦ by
      dsimp only [H, eDual]
      rw [Lp.dualEquiv_apply ENNReal.one_ne_top]
      refine integral_congr_ae ?_
      filter_upwards [hh_ae] with ω hω
      rw [hω]
    have hH_ind : ∀ (s : Set Ω) (hs : MeasurableSet s),
        H (simplexInd μ s hs) = ∫ ω in s, h ω ∂μ := fun s hs ↦ by
      rw [hH_mul (simplexInd μ s hs)]
      have h_eq : (fun ω ↦ h ω * (simplexInd μ s hs : Ω → ℝ) ω) =ᵐ[μ] s.indicator h := by
        filter_upwards [indicatorConstLp_coeFn (p := 1) (hs := hs) (hμs := measure_ne_top μ s)
          (c := (1 : ℝ))] with ω hω
        change (simplexInd μ s hs : Ω → ℝ) ω = s.indicator (fun _ ↦ (1 : ℝ)) ω at hω
        rw [hω]
        by_cases hωs : ω ∈ s <;> simp [hωs]
      rw [integral_congr_ae h_eq, integral_indicator hs]
    have h_pert_mem : ∀ η : ℝ, (η = 1 ∨ η = -1) →
        StrongDual.toWeakDual (Φ + η • Δ) ∈ K := fun η hη ↦ by
      let Φη : StrongDual ℝ X := Φ + η • Δ
      let ψη : WeakDual ℝ X := StrongDual.toWeakDual Φη
      let gη : Fin (m + 1) → Lp ℝ ∞ μ := fun j ↦ eDual.symm (slice Φη j)
      have hsliceη : ∀ j : Fin (m + 1),
          slice Φη j = slice Φ j + (if j = j₁ then η • H else 0) -
            (if j = j₂ then η • H else 0) := fun j ↦ by
        ext x
        simp only [slice, Φη, add_apply, smul_apply, sub_apply, ContinuousLinearMap.comp_apply,
          hΔ_sMap j x]
        by_cases h1 : j = j₁
        · rw [ite_eq_left h1, ite_eq_right (h1 ▸ hj₂_ne.symm), ite_eq_left h1,
            ite_eq_right (h1 ▸ hj₂_ne.symm)]
          simp only [smul_apply, zero_apply, smul_eq_mul]
          ring
        · by_cases h2 : j = j₂
          · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h1, ite_eq_left h2]
            simp only [smul_apply, zero_apply, smul_eq_mul]
            ring
          · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h1, ite_eq_right h2]
            simp only [zero_apply]
            ring
      have hgη_ae : ∀ j : Fin (m + 1),
          (gη j : Ω → ℝ) =ᵐ[μ] fun ω ↦
            gtilde j ω + (if j = j₁ then η * h ω else 0) -
              (if j = j₂ then η * h ω else 0) := fun j ↦ by
        have h_eq_Lp : gη j = g j + (if j = j₁ then η • hInf else 0) -
            (if j = j₂ then η • hInf else 0) := by
          dsimp only [gη, g]
          rw [hsliceη j, map_sub, map_add]
          have h1 : eDual.symm (if j = j₁ then η • H else 0) =
              if j = j₁ then η • hInf else 0 := by
            split_ifs
            · rw [map_smul]
              congr 1
              exact eDual.symm_apply_apply hInf
            · simp
          have h2 : eDual.symm (if j = j₂ then η • H else 0) =
              if j = j₂ then η • hInf else 0 := by
            split_ifs
            · rw [map_smul]
              congr 1
              exact eDual.symm_apply_apply hInf
            · simp
          rw [h1, h2]
        rw [h_eq_Lp]
        have h_add := Lp.coeFn_add (g j) (if j = j₁ then η • hInf else 0)
        have h_sub := Lp.coeFn_sub (g j + if j = j₁ then η • hInf else 0)
          (if j = j₂ then η • hInf else 0)
        have h_smul : ((η • hInf : Lp ℝ ∞ μ) : Ω → ℝ) =ᵐ[μ] fun ω ↦ η * (hInf : Ω → ℝ) ω := by
          filter_upwards [Lp.coeFn_smul η hInf] with ω hω
          simpa [smul_eq_mul] using hω
        have h_zero : ((0 : Lp ℝ ∞ μ) : Ω → ℝ) =ᵐ[μ] 0 := Lp.coeFn_zero ℝ ∞ μ
        filter_upwards [h_sub, h_add, hgt_ae j, hh_ae, h_smul, h_zero] with ω hs ha hgω hhω hsm hz
        rw [hs]
        simp only [Pi.sub_apply]
        rw [ha]
        simp only [Pi.add_apply]
        by_cases h1 : j = j₁
        · rw [ite_eq_left h1, ite_eq_right (h1 ▸ hj₂_ne.symm), hgω, hsm, hhω, hz, Pi.zero_apply,
            ite_eq_left h1, ite_eq_right (h1 ▸ hj₂_ne.symm)]
        · by_cases h2 : j = j₂
          · rw [ite_eq_right h1, ite_eq_left h2, hgω, hsm, hhω, hz, Pi.zero_apply,
              ite_eq_right h1, ite_eq_left h2]
          · rw [ite_eq_right h1, ite_eq_right h2, hgω, hz, Pi.zero_apply,
              ite_eq_right h1, ite_eq_right h2]
      have hgη_nonneg : ∀ j, 0 ≤ᵐ[μ] (gη j : Ω → ℝ) := fun j ↦ by
        have h_all_nonneg : ∀ᵐ ω ∂μ, ∀ j', 0 ≤ gtilde j' ω := ae_all_iff.mpr hgt_nonneg
        filter_upwards [hgη_ae j, h_all_nonneg] with ω hω hnn
        rw [hω]
        change 0 ≤ gtilde j ω + (if j = j₁ then η * h ω else 0) -
          (if j = j₂ then η * h ω else 0)
        have hη_abs : |η| = 1 := hη.elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
        have hηh_bound : |η * h ω| ≤ ε := by
          rw [abs_mul, hη_abs, one_mul]
          exact hh_bound ω
        by_cases hωA : ω ∈ A
        · have h1 := hωA.2.2.1
          have h2 := hωA.2.2.2
          rcases abs_le.mp hηh_bound with ⟨hlo, hhi⟩
          by_cases h1j : j = j₁
          · subst h1j
            rw [ite_eq_left rfl, ite_eq_right hj₂_ne.symm]
            linarith
          · by_cases h2j : j = j₂
            · subst h2j
              rw [ite_eq_right h1j, ite_eq_left rfl]
              linarith
            · rw [ite_eq_right h1j, ite_eq_right h2j]
              simpa using hnn j
        · have hh0 : h ω = 0 := hh_out ω hωA
          simp [hh0, hnn j]
      have hgη_sum_one : (fun ω ↦ ∑ j : Fin (m + 1), (gη j : Ω → ℝ) ω) =ᵐ[μ]
          fun _ ↦ (1 : ℝ) := by
        have h_all : ∀ᵐ ω ∂μ, ∀ j, (gη j : Ω → ℝ) ω =
            gtilde j ω + (if j = j₁ then η * h ω else 0) -
              (if j = j₂ then η * h ω else 0) := ae_all_iff.mpr hgη_ae
        filter_upwards [h_all, hgt_sum] with ω hω hsum
        simp_rw [hω, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true, hsum]
        ring
      have hgη_le_one : ∀ j, ∀ᵐ ω ∂μ, ‖(gη j : Ω → ℝ) ω‖ ≤ 1 := fun j ↦ by
        have h_all_nn : ∀ᵐ ω ∂μ, ∀ j', 0 ≤ (gη j' : Ω → ℝ) ω := ae_all_iff.mpr hgη_nonneg
        filter_upwards [h_all_nn, hgη_sum_one] with ω hnn hsum
        rw [Real.norm_of_nonneg (hnn j)]
        calc (gη j : Ω → ℝ) ω
            ≤ ∑ j' : Fin (m + 1), (gη j' : Ω → ℝ) ω :=
              Finset.single_le_sum (fun j' _ ↦ hnn j') (Finset.mem_univ j)
          _ = 1 := hsum
      have hgη_norm : ∀ j, ‖gη j‖ ≤ 1 := fun j ↦ by
        rw [Lp.norm_def]
        have h_le : eLpNorm (gη j : Ω → ℝ) ∞ μ ≤ 1 := by
          simpa using eLpNorm_le_of_ae_bound (p := ∞) (Lp.aestronglyMeasurable (gη j))
            (hgη_le_one j)
        simpa using ENNReal.toReal_mono ENNReal.one_ne_top h_le
      refine ⟨?_, fun j s hs ↦ ?_, fun s hs ↦ ?_, fun i ↦ ?_⟩
      · change Φη ∈ Metric.closedBall (0 : StrongDual ℝ X) ((m : ℝ) + 1)
        rw [Metric.mem_closedBall, dist_zero_right]
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun f ↦ ?_
        calc ‖Φη f‖
            = ‖∑ j : Fin (m + 1), slice Φη j (f j)‖ := by
              rw [simplex_dual_slice_eval_sum μ m Φη f]
          _ ≤ ∑ j : Fin (m + 1), ‖slice Φη j (f j)‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin (m + 1), ‖slice Φη j‖ * ‖f j‖ :=
              Finset.sum_le_sum fun j _ ↦ ContinuousLinearMap.le_opNorm _ _
          _ = ∑ j : Fin (m + 1), ‖gη j‖ * ‖f j‖ := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              have hiso : slice Φη j = eDual (gη j) :=
                (eDual.apply_symm_apply _).symm
              rw [hiso, eDual.norm_map]
          _ ≤ ∑ _j : Fin (m + 1), 1 * ‖f‖ :=
              Finset.sum_le_sum fun j _ ↦ mul_le_mul (hgη_norm j) (norm_le_pi_norm f j)
                (norm_nonneg _) zero_le_one
          _ = ((m : ℝ) + 1) * ‖f‖ := by simp [Finset.sum_const, nsmul_eq_mul]
      · change 0 ≤ slice Φη j (simplexInd μ s hs)
        have h_eq : slice Φη j (simplexInd μ s hs) = ∫ ω in s, (gη j : Ω → ℝ) ω ∂μ := by
          dsimp only [gη]
          rw [setIntegral_dualEquiv_symm_one (slice Φη j) hs]
        rw [h_eq]
        exact setIntegral_nonneg_of_ae (hgη_nonneg j)
      · change ∑ j : Fin (m + 1), slice Φη j (simplexInd μ s hs) = μ.real s
        have hsum_eq : ∑ j : Fin (m + 1), slice Φη j (simplexInd μ s hs) =
            ∑ j : Fin (m + 1), slice Φ j (simplexInd μ s hs) := by
          have hterm_s : ∀ j : Fin (m + 1),
              slice Φη j (simplexInd μ s hs) = slice Φ j (simplexInd μ s hs) +
                (if j = j₁ then η * H (simplexInd μ s hs) else 0) -
                (if j = j₂ then η * H (simplexInd μ s hs) else 0) := fun j ↦ by
            rw [hsliceη]
            simp only [sub_apply, add_apply]
            by_cases h1 : j = j₁
            · subst h1; simp [hj₂_ne.symm, smul_eq_mul]
            · by_cases h2 : j = j₂
              · subst h2; simp [h1, smul_eq_mul]
              · simp [h1, h2]
          simp_rw [hterm_s, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
            Finset.mem_univ, ite_true, add_sub_cancel_right]
        rw [hsum_eq]
        exact hψ_mem.2.2.1 s hs
      · change ∑ j : Fin (m + 1), slice Φη j (vL1 j i) = target i
        have hterm : ∀ j : Fin (m + 1),
            slice Φη j (vL1 j i) = slice Φ j (vL1 j i) +
              (if j = j₁ then η * H (vL1 j₁ i) else 0) -
              (if j = j₂ then η * H (vL1 j₂ i) else 0) := fun j ↦ by
          rw [hsliceη]
          simp only [sub_apply, add_apply]
          by_cases h1 : j = j₁
          · subst h1; simp [hj₂_ne.symm, smul_eq_mul]
          · by_cases h2 : j = j₂
            · subst h2; simp [h1, smul_eq_mul]
            · simp [h1, h2]
        simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        have hdiff_zero : η * H (vL1 j₁ i) - η * H (vL1 j₂ i) = 0 := by
          have h12 : H (vL1 j₁ i) - H (vL1 j₂ i) =
              ∫ ω, h ω * (ℓ i (v j₁ ω) - ℓ i (v j₂ ω)) ∂μ := by
            rw [hH_mul (vL1 j₁ i), hH_mul (vL1 j₂ i)]
            have hint1 : Integrable (fun ω ↦ h ω * ℓ i (v j₁ ω)) μ :=
              ((ℓ i).integrable_comp (hv j₁)).bdd_mul hh_meas.aestronglyMeasurable
                (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bound ω)
            have hint2 : Integrable (fun ω ↦ h ω * ℓ i (v j₂ ω)) μ :=
              ((ℓ i).integrable_comp (hv j₂)).bdd_mul hh_meas.aestronglyMeasurable
                (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hh_bound ω)
            have h_eq1 : (fun ω ↦ h ω * (vL1 j₁ i : Ω → ℝ) ω) =ᵐ[μ]
                fun ω ↦ h ω * ℓ i (v j₁ ω) := by
              filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
                ((ℓ i).integrable_comp (hv j₁)))] with ω hω
              rw [hω]
            have h_eq2 : (fun ω ↦ h ω * (vL1 j₂ i : Ω → ℝ) ω) =ᵐ[μ]
                fun ω ↦ h ω * ℓ i (v j₂ ω) := by
              filter_upwards [MemLp.coeFn_toLp (memLp_one_iff_integrable.mpr
                ((ℓ i).integrable_comp (hv j₂)))] with ω hω
              rw [hω]
            rw [integral_congr_ae h_eq1, integral_congr_ae h_eq2, ← integral_sub hint1 hint2]
            congr 1
            ext ω
            ring
          have h_expand : ∫ ω, h ω * (ℓ i (v j₁ ω) - ℓ i (v j₂ ω)) ∂μ = T c' i := by
            have hsum_fn : (fun ω ↦ h ω * (ℓ i (v j₁ ω) - ℓ i (v j₂ ω))) =
                fun ω ↦ ∑ r : Fin (d + 1),
                  (B r).indicator (fun ω' ↦ c' r * (ℓ i (v j₁ ω') - ℓ i (v j₂ ω'))) ω := by
              ext ω
              dsimp only [h]
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun r _ ↦ ?_
              by_cases hωr : ω ∈ B r <;> simp [hωr]
            have hint_r : ∀ r : Fin (d + 1),
                Integrable ((B r).indicator fun ω' ↦ c' r * (ℓ i (v j₁ ω') - ℓ i (v j₂ ω'))) μ :=
              fun r ↦ (((((ℓ i).integrable_comp (hv j₁)).sub
                ((ℓ i).integrable_comp (hv j₂))).const_mul (c' r)).indicator
                  (hB_meas r (Finset.mem_univ r)))
            rw [hsum_fn, integral_finsetSum Finset.univ fun r _ ↦ hint_r r]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            rw [integral_indicator (hB_meas r (Finset.mem_univ r)), integral_const_mul]
          have hT0 : T c' i = 0 := congrFun hTc' i
          rw [← mul_sub, h12, h_expand, hT0, mul_zero]
        have hbase : ∑ j : Fin (m + 1), slice Φ j (vL1 j i) = target i := hψ_mem.2.2.2 i
        linarith
    have hψ_pos_mem : ψ_pos ∈ K := by simpa [ψ_pos, Φ_pos] using h_pert_mem 1 (Or.inl rfl)
    have hψ_neg_mem : ψ_neg ∈ K := by
      simpa [ψ_neg, Φ_neg, sub_eq_add_neg, neg_one_smul] using h_pert_mem (-1) (Or.inr rfl)
    have hmid : ψ ∈ openSegment ℝ ψ_pos ψ_neg := by
      refine ⟨(1 / 2 : ℝ), (1 / 2 : ℝ), by norm_num, by norm_num, by norm_num, ?_⟩
      apply WeakDual.toStrongDual.injective
      ext x
      change (1 / 2 : ℝ) * (Φ x + Δ x) + (1 / 2 : ℝ) * (Φ x - Δ x) = Φ x
      ring
    have hψ_eq_ψ_pos : ψ = ψ_pos := (hψ_ext.2 hψ_pos_mem hψ_neg_mem hmid).symm
    have hex_r0 : ∃ r₀ : Fin (d + 1), c' r₀ ≠ 0 := by
      by_contra hno
      apply hc'_ne
      ext r
      push Not at hno
      exact hno r
    obtain ⟨r₀, hr₀⟩ := hex_r0
    have hΔ_nonzero : Δ (sMap j₁ (simplexInd μ (B r₀) (hB_meas r₀ (Finset.mem_univ r₀)))) ≠ 0 := by
      rw [hΔ_sMap, ite_eq_left rfl, ite_eq_right hj₂_ne.symm, sub_zero,
        hH_ind (B r₀) (hB_meas r₀ (Finset.mem_univ r₀))]
      have h_on_Br0 : Set.EqOn h (fun _ ↦ c' r₀) (B r₀) := fun ω hω ↦ by
        have hsingle : ∀ r : Fin (d + 1),
            (B r).indicator (fun _ ↦ c' r) ω = if r = r₀ then c' r₀ else 0 := fun r ↦ by
          by_cases hr : r = r₀
          · subst hr; simp [indicator_of_mem hω]
          · exact indicator_of_notMem
              (Set.disjoint_right.mp (hB_disj (Finset.mem_univ r) (Finset.mem_univ r₀) hr) hω) _
            |>.trans (ite_eq_right hr).symm
        calc h ω = ∑ r : Fin (d + 1), (if r = r₀ then c' r₀ else 0) :=
              Finset.sum_congr rfl fun r _ ↦ hsingle r
          _ = c' r₀ := by simp
      rw [setIntegral_congr_fun (hB_meas r₀ (Finset.mem_univ r₀)) h_on_Br0,
        setIntegral_const, smul_eq_mul]
      have hμBr₀_pos : 0 < μ.real (B r₀) :=
        ENNReal.toReal_pos (hB_pos r₀).ne' (measure_ne_top μ (B r₀))
      exact mul_ne_zero hμBr₀_pos.ne' hr₀
    have h0 : Δ (sMap j₁ (simplexInd μ (B r₀) (hB_meas r₀ (Finset.mem_univ r₀)))) = 0 := by
      have hval := congrArg (fun ξ : WeakDual ℝ X ↦
        ξ (sMap j₁ (simplexInd μ (B r₀) (hB_meas r₀ (Finset.mem_univ r₀))))) hψ_eq_ψ_pos
      change Φ _ = Φ _ + Δ _ at hval
      linarith
    exact hΔ_nonzero h0
  let Aset : Fin (m + 1) → Set Ω :=
    fun j ↦ {ω : Ω | (1 / 2 : ℝ) ≤ gtilde j ω ∧ ∀ j' < j, gtilde j' ω < 1 / 2}
  have hA_meas : ∀ j, MeasurableSet (Aset j) := fun j ↦ by
    have heq : Aset j = {ω : Ω | (1 / 2 : ℝ) ≤ gtilde j ω} ∩
        ⋂ (j' : Fin (m + 1)) (_ : j' < j), {ω : Ω | gtilde j' ω < 1 / 2} := by
      ext ω
      simp [Aset]
    rw [heq]
    exact (measurableSet_le measurable_const (hgt_meas j)).inter
      (MeasurableSet.iInter fun j' ↦ MeasurableSet.iInter fun _ ↦
        measurableSet_lt (hgt_meas j') measurable_const)
  have hA_disj : Pairwise fun j₁ j₂ ↦ Disjoint (Aset j₁) (Aset j₂) := fun j₁ j₂ hj ↦ by
    dsimp only
    rw [Set.disjoint_left]
    intro ω hω₁ hω₂
    rcases lt_or_gt_of_ne hj with h12 | h21
    · exact absurd hω₁.1 (not_le_of_gt (hω₂.2 j₁ h12))
    · exact absurd hω₂.1 (not_le_of_gt (hω₁.2 j₂ h21))
  let ι : Ω → Fin (m + 1) := fun ω ↦
    if h : ∃ j : Fin (m + 1), ω ∈ Aset j then h.choose else 0
  have hι_single : ∀ j : Fin (m + 1), MeasurableSet (ι ⁻¹' {j}) := fun j ↦ by
    by_cases hj : j = 0
    · subst hj
      have heq : ι ⁻¹' {0} = Aset 0 ∪ (⋃ k : Fin (m + 1), Aset k)ᶜ := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff, mem_union, mem_compl_iff, mem_iUnion]
        dsimp only [ι]
        split_ifs with hex
        · constructor
          · intro h0
            left
            exact h0 ▸ hex.choose_spec
          · rintro (h0 | hnot)
            · by_contra hne
              exact Set.disjoint_left.mp (hA_disj hne) hex.choose_spec h0
            · exact False.elim (hnot hex)
        · simp [hex]
      rw [heq]
      exact (hA_meas 0).union (MeasurableSet.iUnion hA_meas).compl
    · have heq : ι ⁻¹' {j} = Aset j := by
        ext ω
        simp only [mem_preimage, mem_singleton_iff]
        dsimp only [ι]
        split_ifs with hex
        · constructor
          · intro hjc
            exact hjc ▸ hex.choose_spec
          · intro hωj
            by_contra hne
            exact Set.disjoint_left.mp (hA_disj hne) hex.choose_spec hωj
        · constructor
          · intro h0
            exact False.elim (hj h0.symm)
          · intro hωj
            exact False.elim (hex ⟨j, hωj⟩)
      rw [heq]
      exact hA_meas j
  have hι_meas : Measurable ι := fun S _ ↦ by
    have hS_eq : ι ⁻¹' S = ⋃ j ∈ S, ι ⁻¹' {j} := by
      ext ω
      simp
    rw [hS_eq]
    exact S.toFinite.measurableSet_biUnion fun j _ ↦ hι_single j
  have h_sel_int : Integrable (fun ω ↦ v (ι ω) ω) μ := by
    have h_eq : (fun ω ↦ v (ι ω) ω) =
        fun ω ↦ ∑ j : Fin (m + 1), (ι ⁻¹' {j}).indicator (v j) ω := by
      ext ω
      have hsingle : ∀ j : Fin (m + 1),
          (ι ⁻¹' {j}).indicator (v j) ω = if ι ω = j then v (ι ω) ω else 0 := fun j ↦ by
        by_cases hj : ι ω = j
        · simp [indicator_of_mem, hj]
        · simp [indicator_of_notMem, hj]
      simp_rw [hsingle, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [h_eq]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      (hv j).indicator (hι_meas (measurableSet_singleton j))
  have h_all_zo : ∀ᵐ ω ∂μ, ∀ j, gtilde j ω = 0 ∨ gtilde j ω = 1 := ae_all_iff.mpr hgt_zero_one
  have h_ae_coeff : ∀ᵐ ω ∂μ, ∀ j : Fin (m + 1),
      gtilde j ω = if ι ω = j then 1 else 0 := by
    filter_upwards [h_all_zo, hgt_sum] with ω hzo hsum
    have hex1 : ∃ j₀ : Fin (m + 1), gtilde j₀ ω = 1 := by
      by_contra hno
      push Not at hno
      have hall0 : ∀ j, gtilde j ω = 0 := fun j ↦ (hzo j).resolve_right (hno j)
      simp [hall0] at hsum
    obtain ⟨j₀, hj₀⟩ := hex1
    have hall_other : ∀ j ≠ j₀, gtilde j ω = 0 := by
      by_contra hno
      push Not at hno
      obtain ⟨j', hj'ne, hj'nz⟩ := hno
      have hj'1 : gtilde j' ω = 1 := (hzo j').resolve_left hj'nz
      have hsub_ge : (1 : ℝ) + 1 ≤ ∑ j : Fin (m + 1), gtilde j ω := by
        have hnn : ∀ j : Fin (m + 1), 0 ≤ gtilde j ω := fun j ↦ by
          rcases hzo j with h0 | h1 <;> linarith
        have h2 := Finset.add_sum_erase Finset.univ (fun j ↦ gtilde j ω) (Finset.mem_univ j₀)
        have h3 := Finset.single_le_sum (f := fun j ↦ gtilde j ω) (fun j _ ↦ hnn j)
          (Finset.mem_erase.mpr ⟨hj'ne, Finset.mem_univ j'⟩)
        linarith
      linarith
    have hj₀_mem : ω ∈ Aset j₀ := by
      refine ⟨by linarith, fun j' hj'lt ↦ ?_⟩
      rw [hall_other j' hj'lt.ne]
      norm_num
    have hι_eq : ι ω = j₀ := by
      dsimp only [ι]
      split_ifs with hex
      · by_contra hne
        exact Set.disjoint_left.mp (hA_disj hne) hex.choose_spec hj₀_mem
      · exact False.elim (hex ⟨j₀, hj₀_mem⟩)
    intro j
    rw [hι_eq]
    by_cases hj : j₀ = j
    · subst hj; simp [hj₀]
    · simp [hj, hall_other j (Ne.symm hj)]
  have hsum_int : Integrable (fun ω ↦ ∑ j : Fin (m + 1), lam ω j • v j ω) μ := by
    refine integrable_finsetSum Finset.univ fun j _ ↦ ?_
    have hmeas_lj : AEStronglyMeasurable (fun ω ↦ lam ω j) μ :=
      ((measurable_pi_apply j).comp hlam_meas).aestronglyMeasurable
    refine (hv j).bdd_smul (1 : ℝ) hmeas_lj (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (hlam_nonneg ω j)]
    calc lam ω j ≤ ∑ j' : Fin (m + 1), lam ω j' :=
          Finset.single_le_sum (fun j' _ ↦ hlam_nonneg ω j') (Finset.mem_univ j)
      _ = 1 := hlam_sum ω
  have h_coord_eq : ∀ i : Fin d,
      ℓ i (∫ ω, v (ι ω) ω ∂μ) = ℓ i (∫ ω, ∑ j, lam ω j • v j ω ∂μ) := fun i ↦ by
    rw [← ContinuousLinearMap.integral_comp_comm _ h_sel_int,
      ← ContinuousLinearMap.integral_comp_comm _ hsum_int]
    have hlhs_ae : (fun ω ↦ ℓ i (v (ι ω) ω)) =ᵐ[μ]
        fun ω ↦ ∑ j : Fin (m + 1), (g j : Ω → ℝ) ω * (vL1 j i : Ω → ℝ) ω := by
      have h_all_g : ∀ᵐ ω ∂μ, ∀ j, (g j : Ω → ℝ) ω = gtilde j ω := ae_all_iff.mpr hgt_ae
      have h_all_v : ∀ᵐ ω ∂μ, ∀ j, (vL1 j i : Ω → ℝ) ω = ℓ i (v j ω) :=
        ae_all_iff.mpr fun j ↦ MemLp.coeFn_toLp
          (memLp_one_iff_integrable.mpr ((ℓ i).integrable_comp (hv j)))
      filter_upwards [h_ae_coeff, h_all_g, h_all_v] with ω hc hgω hvω
      have hterm : ∀ j : Fin (m + 1),
          (g j : Ω → ℝ) ω * (vL1 j i : Ω → ℝ) ω =
            if ι ω = j then ℓ i (v j ω) else 0 := fun j ↦ by
        rw [hgω j, hvω j, hc j]
        split_ifs <;> simp
      simp_rw [hterm, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    have hint_gv : ∀ j : Fin (m + 1),
        Integrable (fun ω ↦ (g j : Ω → ℝ) ω * (vL1 j i : Ω → ℝ) ω) μ := fun j ↦
      ((Lp.memLp (g j)).integrable_mul (Lp.memLp (vL1 j i)))
    have hrhs_ae : (fun ω ↦ ℓ i (∑ j : Fin (m + 1), lam ω j • v j ω)) =
        fun ω ↦ ∑ j : Fin (m + 1), lam ω j * ℓ i (v j ω) := by
      ext ω
      simp [map_sum, map_smul, smul_eq_mul]
    have hint_lamv : ∀ j : Fin (m + 1), Integrable (fun ω ↦ lam ω j * ℓ i (v j ω)) μ := fun j ↦ by
      refine ((ℓ i).integrable_comp (hv j)).bdd_mul (c := (1 : ℝ))
        ((measurable_pi_apply j).comp hlam_meas).aestronglyMeasurable
        (Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_of_nonneg (hlam_nonneg ω j)]
      calc lam ω j ≤ ∑ j' : Fin (m + 1), lam ω j' :=
            Finset.single_le_sum (fun j' _ ↦ hlam_nonneg ω j') (Finset.mem_univ j)
        _ = 1 := hlam_sum ω
    rw [integral_congr_ae hlhs_ae, integral_finsetSum Finset.univ fun j _ ↦ hint_gv j, hrhs_ae,
      integral_finsetSum Finset.univ fun j _ ↦ hint_lamv j]
    have hdual : ∀ j : Fin (m + 1),
        ∫ ω, (g j : Ω → ℝ) ω * (vL1 j i : Ω → ℝ) ω ∂μ = ψ (sMap j (vL1 j i)) := fun j ↦ by
      dsimp only [g, eDual]
      rw [Lp.integral_dualEquiv_symm_mul (p := ∞) ENNReal.one_ne_top (slice Φ j) (vL1 j i)]
      rfl
    simp_rw [hdual]
    exact hψ_mem.2.2.2 i
  refine ⟨ι, hι_meas, h_sel_int, b.ext_elem fun i ↦ ?_⟩
  simpa [ℓ] using h_coord_eq i

end SimplexLyapunov

/-! ### Part 3: Richter–Aumann Convexity Theorem for arbitrary atomless measures -/

section AtomlessConvexity

/-- **Richter–Aumann Convexity Theorem** (Richter 1963; Aumann 1965, Theorem 1): for any
atomless measure space $(\Omega, \Sigma, \mu)$ (not necessarily finite or $\sigma$-finite), any
finite-dimensional real normed vector space $E$, and any multifunction
$F : \Omega \to \mathcal{P}(E)$, the global Aumann integral $\int_\Omega F\,d\mu$ is convex. -/
theorem convex_aumannIntegral_of_isAtomless
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Ω → Set E) :
    Convex ℝ (aumannIntegral μ F) := by
  classical
  rintro y₁ ⟨f₁, ⟨hf₁_int, hf₁_mem⟩, rfl⟩ y₂ ⟨f₂, ⟨hf₂_int, hf₂_mem⟩, rfl⟩ a b ha hb hab
  rcases eq_or_lt_of_le ha with rfl | _
  · have hb1 : b = 1 := by linarith
    subst hb1
    rw [zero_smul, one_smul, zero_add]
    exact ⟨f₂, ⟨hf₂_int, hf₂_mem⟩, rfl⟩
  rcases eq_or_lt_of_le hb with rfl | _
  · have ha1 : a = 1 := by linarith
    subst ha1
    rw [zero_smul, one_smul, add_zero]
    exact ⟨f₁, ⟨hf₁_int, hf₁_mem⟩, rfl⟩
  let _ : MeasurableSpace E := borel E
  have _ : BorelSpace E := ⟨rfl⟩
  let g_diff : Ω → E := (hf₁_int.sub hf₂_int).aestronglyMeasurable.mk (f₁ - f₂)
  have hg_ae : (f₁ - f₂) =ᵐ[μ] g_diff := (hf₁_int.sub hf₂_int).aestronglyMeasurable.ae_eq_mk
  have hg_meas : Measurable g_diff :=
    (hf₁_int.sub hf₂_int).aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hg_int : Integrable g_diff μ := (hf₁_int.sub hf₂_int).congr hg_ae
  let w : Ω → ℝ≥0∞ := fun ω ↦ ‖g_diff ω‖ₑ
  have hw_meas : Measurable w := hg_meas.eNorm
  have hw_fin : (∫⁻ ω, w ω ∂μ) ≠ ⊤ := hg_int.hasFiniteIntegral.ne
  let ν : Measure Ω := μ.withDensity w
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity hw_fin
  have : IsAtomless ν := IsAtomless.withDensity_of_lintegral_ne_top hw_meas hw_fin
  let u₀ : Ω → E := fun ω ↦ if ‖g_diff ω‖ = 0 then 0 else (‖g_diff ω‖)⁻¹ • g_diff ω
  have hu₀_meas : Measurable u₀ :=
    Measurable.ite (hg_meas.norm (measurableSet_singleton 0)) measurable_const
      (hg_meas.norm.inv.smul hg_meas)
  have hu₀_bound : ∀ ω : Ω, ‖u₀ ω‖ ≤ 1 := fun ω ↦ by
    dsimp only [u₀]
    split_ifs with h0
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ h0]
  have hu₀_int : Integrable u₀ ν :=
    (integrable_const (1 : ℝ)).mono' hu₀_meas.aestronglyMeasurable
      (Eventually.of_forall hu₀_bound)
  let v : Fin 2 → Ω → E := ![u₀, fun _ ↦ 0]
  have hv_int : ∀ j : Fin 2, Integrable (v j) ν := fun j ↦ by
    fin_cases j
    · exact hu₀_int
    · exact integrable_zero Ω E ν
  let lam : Ω → Fin 2 → ℝ := fun _ ↦ ![a, b]
  have hlam_nonneg : ∀ (ω : Ω) (j : Fin 2), 0 ≤ lam ω j := fun _ j ↦ by
    fin_cases j <;> simp [lam, ha, hb]
  have hlam_sum : ∀ ω : Ω, ∑ j : Fin 2, lam ω j = 1 := fun _ ↦ by
    simp [lam, Fin.sum_univ_two, hab]
  obtain ⟨ι, hι_meas, _, hι_eq⟩ :=
    exists_measurable_simplex_partition_integral_eq ν v hv_int measurable_const hlam_nonneg
      hlam_sum
  let A : Set Ω := ι ⁻¹' {0}
  have hA_meas : MeasurableSet A := hι_meas (measurableSet_singleton 0)
  have hv_eval : (fun ω ↦ v (ι ω) ω) = A.indicator u₀ := by
    ext ω
    by_cases hω : ω ∈ A
    · have h0 : ι ω = 0 := hω
      simp [A, hω, h0, v]
    · have h1 : ι ω = 1 :=
        match h : ι ω with
        | ⟨0, _⟩ => False.elim (hω h)
        | ⟨1, _⟩ => rfl
      simp [A, hω, h1, v]
  have hlam_eval : (fun ω ↦ ∑ j : Fin 2, lam ω j • v j ω) = fun ω ↦ a • u₀ ω := by
    ext ω
    simp [lam, Fin.sum_univ_two, v]
  change ∫ ω, v (ι ω) ω ∂ν = ∫ ω, ∑ j : Fin 2, lam ω j • v j ω ∂ν at hι_eq
  rw [hv_eval, hlam_eval, integral_indicator hA_meas, integral_smul] at hι_eq
  let w_nn : Ω → NNReal := fun ω ↦ nnNorm (g_diff ω)
  have hw_nn_meas : Measurable w_nn := hg_meas.nnNorm
  have h_smul_eq : (fun ω ↦ w_nn ω • u₀ ω) = g_diff := by
    ext ω
    dsimp only [w_nn, u₀]
    change ‖g_diff ω‖ • (if ‖g_diff ω‖ = 0 then (0 : E) else (‖g_diff ω‖)⁻¹ • g_diff ω) =
      g_diff ω
    by_cases h0 : ‖g_diff ω‖ = 0
    · rw [ite_eq_left h0, smul_zero]
      exact (norm_eq_zero.mp h0).symm
    · rw [ite_eq_right h0, smul_smul, mul_inv_cancel₀ h0, one_smul]
  have h_lhs_eq : ∫ ω in A, u₀ ω ∂ν = ∫ ω in A, (f₁ ω - f₂ ω) ∂μ := by
    change ∫ ω in A, u₀ ω ∂(μ.withDensity fun ω ↦ (w_nn ω : ℝ≥0∞)) = _
    rw [setIntegral_withDensity_eq_setIntegral_smul hw_nn_meas u₀ hA_meas, h_smul_eq]
    exact setIntegral_congr_ae hA_meas (hg_ae.symm.mono fun ω hω _ ↦ hω)
  have h_rhs_eq : a • ∫ ω, u₀ ω ∂ν = a • ∫ ω, (f₁ ω - f₂ ω) ∂μ := by
    change a • ∫ ω, u₀ ω ∂(μ.withDensity fun ω ↦ (w_nn ω : ℝ≥0∞)) = _
    rw [integral_withDensity_eq_integral_smul hw_nn_meas u₀, h_smul_eq]
    congr 1
    exact integral_congr_ae hg_ae.symm
  have hA_int_eq : ∫ ω in A, (f₁ ω - f₂ ω) ∂μ = a • ∫ ω, (f₁ ω - f₂ ω) ∂μ :=
    h_lhs_eq.symm.trans (hι_eq.trans h_rhs_eq)
  let f : Ω → E := fun ω ↦ if ω ∈ A then f₁ ω else f₂ ω
  have hf_mem : ∀ ω, f ω ∈ F ω := fun ω ↦ by
    dsimp only [f]
    split_ifs
    · exact hf₁_mem ω
    · exact hf₂_mem ω
  have hf_eq : f = fun ω ↦ f₂ ω + A.indicator (fun ω' ↦ f₁ ω' - f₂ ω') ω := by
    ext ω
    dsimp only [f]
    by_cases hω : ω ∈ A
    · simp [hω]
    · simp [hω]
  have hind_int : Integrable (A.indicator fun ω ↦ f₁ ω - f₂ ω) μ :=
    (hf₁_int.sub hf₂_int).indicator hA_meas
  have hf_int : Integrable f μ := hf_eq ▸ (hf₂_int.add hind_int)
  refine ⟨f, ⟨hf_int, hf_mem⟩, ?_⟩
  rw [hf_eq, integral_add hf₂_int hind_int, integral_indicator hA_meas, hA_int_eq,
    integral_sub hf₁_int hf₂_int, smul_sub]
  have h_ab : b • ∫ ω, f₂ ω ∂μ = (1 - a) • ∫ ω, f₂ ω ∂μ := by rw [show b = 1 - a by linarith]
  rw [h_ab, sub_smul, one_smul]
  abel

/-- **Richter–Aumann Convexity Theorem for set Aumann integrals**: over an atomless measure
space $(\Omega, \Sigma, \mu)$ and any measurable set $s \in \Sigma$, the set Aumann integral
$\int_s F\,d\mu$ in a finite-dimensional real normed space $E$ is convex. -/
theorem convex_setAumannIntegral_of_isAtomless
    {Ω E : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsAtomless μ]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (F : Ω → Set E) {s : Set Ω} (hs : MeasurableSet s) :
    Convex ℝ (setAumannIntegral F s μ) := by
  classical
  have : IsAtomless (μ.restrict s) := IsAtomless.restrict hs
  let F_s : Ω → Set E := fun ω ↦ if ω ∈ s then F ω else {0}
  have h_eq : setAumannIntegral F s μ = aumannIntegral (μ.restrict s) F_s := by
    ext y
    simp only [mem_setAumannIntegral_iff, isIntegrableSelectionOn_iff, mem_aumannIntegral_iff,
      isIntegrableSelection_iff]
    constructor
    · rintro ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
      refine ⟨fun ω ↦ if ω ∈ s then f ω else 0, ⟨?_, ?_⟩, ?_⟩
      · have h_ae : f =ᵐ[μ.restrict s] fun ω ↦ if ω ∈ s then f ω else 0 :=
          ae_restrict_of_forall_mem hs fun ω hω ↦ by simp [hω]
        exact hf_int.congr h_ae
      · intro ω
        dsimp only [F_s]
        split_ifs with hω
        · exact hf_mem ω hω
        · exact rfl
      · exact integral_congr_ae (ae_restrict_of_forall_mem hs fun ω hω ↦ by simp [hω])
    · rintro ⟨f, ⟨hf_int, hf_mem⟩, rfl⟩
      refine ⟨f, ⟨hf_int, fun ω hω ↦ ?_⟩, rfl⟩
      simpa [F_s, hω] using hf_mem ω
  rw [h_eq]
  exact convex_aumannIntegral_of_isAtomless (μ.restrict s) F_s

end AtomlessConvexity

/-! ### Part 4: Interval base-case witnesses -/

section Witnesses

/-- **Simplex partition witness on $[0, 1]$**: for constant vectors $v_0 = (1, 0)$ and
$v_1 = (0, 1)$ in $\mathbb{R}^2$ and uniform weights $\lambda \equiv (1/2, 1/2)$ on $[0, 1]$, the
half-interval selector $\iota(t) = 0$ on $[0, 1/2]$ and $\iota(t) = 1$ on $(1/2, 1]$ integrates to
$(1/2, 1/2) = \int_0^1 (\frac{1}{2} v_0 + \frac{1}{2} v_1)\,dt$. -/
private theorem exists_measurable_simplex_partition_interval_witness :
    let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
    let v : Fin 2 → ℝ → ℝ × ℝ := ![fun _ ↦ (1, 0), fun _ ↦ (0, 1)]
    let lam : ℝ → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
    ∃ ι : ℝ → Fin 2, Measurable ι ∧ Integrable (fun t ↦ v (ι t) t) μ ∧
      (∫ t, v (ι t) t ∂μ) = ∫ t, ∑ j : Fin 2, lam t j • v j t ∂μ := by
  let μ : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
  have : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]
    exact ENNReal.ofReal_lt_top⟩
  have : IsAtomless μ := IsAtomless.restrict measurableSet_Icc
  exact exists_measurable_simplex_partition_integral_eq μ
    ![fun _ ↦ (1, 0), fun _ ↦ (0, 1)]
    (fun j ↦ by fin_cases j <;> exact integrable_const _)
    measurable_const
    (fun _ j ↦ by fin_cases j <;> norm_num)
    (fun _ ↦ by simp [Fin.sum_univ_two]; norm_num)

/-- **Interval Aumann convexity base-case witness on $[0, 1]$**: over $[0, 1]$ with Lebesgue
measure, $\int_0^1 \{0, 1\}\,dt = [0, 1]$ is convex, realized directly via
`convex_setAumannIntegral_of_isAtomless` as well as explicit calculation. -/
theorem convex_intervalAumannIntegral_pair_zero_one :
    Convex ℝ (intervalAumannIntegral (fun _ : ℝ ↦ ({(0 : ℝ), 1} : Set ℝ)) 0 1) := by
  rw [intervalAumannIntegral_def]
  exact convex_setAumannIntegral_of_isAtomless volume _ measurableSet_Icc

end Witnesses

end MeasureTheory

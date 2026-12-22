module

public import PaperLib.Analysis.Fourier.Ingham.Basic

import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Haraux's Finite-Defect Ingham Theorem, Biorthogonal Bases, and Sharpness Witnesses

This module proves Haraux's asymptotic frequency-gap generalization of Ingham's theorem allowing
arbitrary finite defects (`Fourier.exists_isRieszSequence_expIccZeroLp`), constructs the unique
uniformly bounded biorthogonal Riesz basis `Fourier.biorthogonalExpBasis` in the closed exponential
span `Fourier.expSpanSubmodule` on $L^2([0, T], \mathbb{C})$, and establishes supercritical,
finite-defect, and subcritical ($T = \pi < 2\pi$) sharpness witnesses.

## Main declarations

- Haraux's finite-defect asymptotic Ingham theorem (`Fourier`):
  `exists_isRieszSequence_option_of_notMem_topologicalClosure`,
  `expIccZeroLp_notMem_topologicalClosure_of_riesz_gt`,
  `exists_isRieszSequence_expIccZeroLp`.
- Unique biorthogonal Riesz basis in the closed exponential span (`Fourier`):
  `expSpanSubmodule`, `expSpanSubmodule_def`, `expIccZeroLp_mem_expSpanSubmodule`,
  `expSpanFamily`, `expSpanFamily_def`, `coe_expSpanFamily`,
  `exists_isRieszBasis_expSpanSubmodule`, `biorthogonalExpBasis`,
  `biorthogonalExpBasis_mem`, `biorthogonalExpBasis_inner`,
  `biorthogonalExpBasis_intervalIntegral`, `biorthogonalExpBasis_unique`,
  `exists_isRieszSequence_biorthogonalExpBasis`, `exists_norm_biorthogonalExpBasis_sq_le`.
- Supercritical, finite-defect, and subcritical sharpness witnesses (`Fourier`):
  `exists_isRieszSequence_expIccZeroLp_intCast`, `inghamDefectSeq`, `inghamDefectSeq_def`,
  `freqGap_inghamDefectSeq`, `asymptoticFreqGap_inghamDefectSeq`,
  `exists_isRieszSequence_inghamDefectSeq_three_pi`,
  `not_isMinimalFamily_expIccZeroLp_pi_intCast`,
  `not_exists_isRieszSequence_expIccZeroLp_pi_intCast`.

## References

* Francisco J. Vielma-Leal, Ademir Pastor, *Exact Controllability and Stabilization for Linear
  Dispersive PDE’s on the Two-Dimensional Torus*, arXiv:2210.09130 (2022) (source licensed under
  CC BY 4.0).
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped InnerProductSpace ENNReal NNReal ComplexConjugate

namespace Fourier

/-! ### Haraux's finite-defect asymptotic Ingham theorem -/

section HarauxIngham

private lemma finset_option_eq_insert_or_map {K : Type*} [DecidableEq K] (s : Finset (Option K)) :
    let F : Finset K := s.biUnion (fun o ↦ o.elim ∅ singleton)
    (none ∈ s → s = insert none (F.map ⟨some, Option.some_injective K⟩)) ∧
      (none ∉ s → s = F.map ⟨some, Option.some_injective K⟩) := by
  dsimp only
  set F : Finset K := s.biUnion (fun o ↦ o.elim ∅ singleton)
  have hsome : ∀ k : K, some k ∈ s ↔ k ∈ F := fun k ↦ by
    simp only [F, Finset.mem_biUnion]
    refine ⟨fun hk ↦ ⟨some k, hk, by simp⟩, ?_⟩
    rintro ⟨o, ho, hk⟩; cases o with
    | none => simp at hk
    | some k' => simp only [Option.elim_some, Finset.mem_singleton] at hk; subst hk; exact ho
  exact ⟨fun hnone ↦ by ext o; cases o <;> simp [hnone, hsome],
    fun hnone ↦ by ext o; cases o <;> simp [hnone, hsome]⟩

/-- Adjoining a single vector `w ∉ (Submodule.span ℂ (Set.range v)).topologicalClosure` to an
`(A, B)`-Riesz sequence `v : K → H` in a complete Hilbert space yields a Riesz sequence indexed by
`Option K`. -/
theorem exists_isRieszSequence_option_of_notMem_topologicalClosure {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {v : K → H} {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ v A B) {w : H}
    (hw : w ∉ (Submodule.span ℂ (Set.range v)).topologicalClosure) :
    ∃ A' B' : ℝ, InnerProductSpace.IsRieszSequence ℂ (fun o : Option K ↦ o.elim w v) A' B' := by
  classical
  obtain ⟨hA, hAB, _⟩ := InnerProductSpace.isRieszSequence_iff.mp hr
  have hB : 0 < B := hA.trans_le hAB
  let V : Submodule ℂ H := (Submodule.span ℂ (Set.range v)).topologicalClosure
  have : CompleteSpace V := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  let pw : H := V.starProjection w; let wp : H := w - pw
  have hpw_mem : pw ∈ V := Submodule.starProjection_apply_mem V w
  have hwp_ne : wp ≠ 0 := fun h0 ↦
    hw (Submodule.starProjection_eq_self_iff.mp (sub_eq_zero.mp h0).symm)
  set η : ℝ := ‖wp‖
  have hη_pos : 0 < η := norm_pos_iff.mpr hwp_ne
  set M : ℝ := ‖pw‖ ^ 2
  set τ : ℝ := min (1 / 2) (η ^ 2 / (4 * (M + 1)))
  have hM_pos : 0 < M + 1 := by dsimp [M]; positivity
  have hτ_pos : 0 < τ := lt_min (by norm_num) (by positivity)
  have hτ_half : 2 * τ ≤ 1 := by linarith [min_le_left (1 / 2) (η ^ 2 / (4 * (M + 1)))]
  have hτ_M : 2 * τ * M ≤ η ^ 2 / 2 := by
    calc 2 * τ * M ≤ 2 * (η ^ 2 / (4 * (M + 1))) * M :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two) (sq_nonneg ‖pw‖)
      _ ≤ 2 * (η ^ 2 / (4 * (M + 1))) * (M + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = η ^ 2 / 2 := by field_simp [hM_pos.ne']; ring
  set A' : ℝ := min (τ * A) (η ^ 2 / 2)
  set B' : ℝ := 2 * (‖w‖ ^ 2 + B)
  have hA'_pos : 0 < A' := lt_min (by positivity) (by positivity)
  have hA'B' : A' ≤ B' := by
    have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero pw wp
      (inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero w pw hpw_mem))
    rw [show pw + wp = w by simp [wp]] at hp
    have hpyth_w : ‖w‖ ^ 2 = M + η ^ 2 := by simpa [M, η, sq] using hp
    dsimp [B']; linarith [min_le_right (τ * A) (η ^ 2 / 2), sq_nonneg ‖pw‖]
  refine ⟨A', B', InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA'_pos, hA'B', fun s c ↦ ?_⟩⟩
  let F : Finset K := s.biUnion (fun o ↦ o.elim ∅ singleton)
  let z : H := ∑ k ∈ F, c (some k) • v k
  have hz_mem : z ∈ V := Submodule.le_topologicalClosure _ (Submodule.sum_mem _ fun k _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩))
  let α : ℂ := if none ∈ s then c none else 0
  obtain ⟨hs_in, hs_out⟩ := finset_option_eq_insert_or_map s
  have hsum_split : (∑ o ∈ s, c o • o.elim w v) = α • w + z := by
    by_cases hnone : none ∈ s
    · rw [hs_in hnone, Finset.sum_insert (by simp), Finset.sum_map]; simp only [α, hnone,
        ↓reduceIte, Function.Embedding.coeFn_mk, Option.elim_none, Option.elim_some]; rfl
    · rw [hs_out hnone, Finset.sum_map]; simp only [α, hnone, ↓reduceIte, zero_smul, zero_add,
        Function.Embedding.coeFn_mk, Option.elim_some]; rfl
  have hnorm_split : (∑ o ∈ s, ‖c o‖ ^ 2) = ‖α‖ ^ 2 + ∑ k ∈ F, ‖c (some k)‖ ^ 2 := by
    by_cases hnone : none ∈ s
    · rw [hs_in hnone, Finset.sum_insert (by simp), Finset.sum_map]; simp only [α, hnone,
        ↓reduceIte, Function.Embedding.coeFn_mk]; rfl
    · rw [hs_out hnone, Finset.sum_map]; simp only [α, hnone, ↓reduceIte, norm_zero,
        zero_pow two_ne_zero, zero_add, Function.Embedding.coeFn_mk]; rfl
  rw [hsum_split, hnorm_split]
  refine ⟨?_, ?_⟩
  · have horth : ⟪z + α • pw, α • wp⟫_ℂ = 0 := by
      rw [inner_smul_right, inner_eq_zero_symm.mp (Submodule.starProjection_inner_eq_zero w
        (z + α • pw) (V.add_mem hz_mem (V.smul_mem α hpw_mem))), mul_zero]
    have hpyth : ‖α • w + z‖ ^ 2 = ‖z + α • pw‖ ^ 2 + ‖α‖ ^ 2 * η ^ 2 := by
      have hp := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (z + α • pw) (α • wp) horth
      rw [show (z + α • pw) + α • wp = α • w + z by simp [wp, smul_sub]; abel, norm_smul] at hp
      dsimp [η]; linear_combination hp
    have hz_tri : ‖z‖ ^ 2 ≤ 2 * ‖z + α • pw‖ ^ 2 + 2 * ‖α‖ ^ 2 * M := by
      have h1 : ‖z‖ ≤ ‖z + α • pw‖ + ‖α • pw‖ := by
        simpa using norm_add_le (z + α • pw) (-(α • pw))
      have h2 := pow_le_pow_left₀ (norm_nonneg z) h1 2
      have h4 : ‖α • pw‖ ^ 2 = ‖α‖ ^ 2 * M := by rw [norm_smul, mul_pow]
      nlinarith [sq_nonneg (‖z + α • pw‖ - ‖α • pw‖)]
    have hlow_z := hr.le_norm_sum_sq F (fun k ↦ c (some k))
    have hstep1 : τ * ‖z‖ ^ 2 + (η ^ 2 / 2) * ‖α‖ ^ 2 ≤ ‖α • w + z‖ ^ 2 := by
      rw [hpyth]; linarith [mul_le_mul_of_nonneg_left hz_tri hτ_pos.le,
        mul_le_mul_of_nonneg_right hτ_M (sq_nonneg ‖α‖),
        mul_le_mul_of_nonneg_right hτ_half (sq_nonneg ‖z + α • pw‖)]
    calc A' * (‖α‖ ^ 2 + ∑ k ∈ F, ‖c (some k)‖ ^ 2)
        ≤ (η ^ 2 / 2) * ‖α‖ ^ 2 + (τ * A) * ∑ k ∈ F, ‖c (some k)‖ ^ 2 := by
          rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _)
            (sq_nonneg _)) (mul_le_mul_of_nonneg_right (min_le_left _ _)
              (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      _ ≤ ‖α • w + z‖ ^ 2 := by linarith [mul_le_mul_of_nonneg_left hlow_z hτ_pos.le]
  · have hup_z := hr.norm_sum_sq_le F (fun k ↦ c (some k))
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le (α • w) z) 2
    have h3 : ‖α • w‖ ^ 2 = ‖α‖ ^ 2 * ‖w‖ ^ 2 := by rw [norm_smul, mul_pow]
    have htri : ‖α • w + z‖ ^ 2 ≤ 2 * (‖α‖ ^ 2 * ‖w‖ ^ 2) + 2 * ‖z‖ ^ 2 := by
      nlinarith [sq_nonneg (‖α • w‖ - ‖z‖)]
    have hsum_nn : 0 ≤ ∑ k ∈ F, ‖c (some k)‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp [B']; nlinarith [sq_nonneg ‖α‖, sq_nonneg ‖w‖]

private lemma norm_exp_sub_one_sq (ξ h : ℝ) :
    ‖Complex.exp (-Complex.I * (ξ : ℂ) * (h : ℂ)) - 1‖ ^ 2 = 2 - 2 * Real.cos (ξ * h) := by
  have hexp : Complex.exp (-Complex.I * (ξ : ℂ) * (h : ℂ)) =
      (Real.cos (ξ * h) : ℂ) - Complex.I * (Real.sin (ξ * h) : ℂ) := by
    rw [show -Complex.I * (ξ : ℂ) * (h : ℂ) = (-(ξ * h) : ℝ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]; ring
  rw [hexp, show (Real.cos (ξ * h) : ℂ) - Complex.I * (Real.sin (ξ * h) : ℂ) - 1 =
      ((Real.cos (ξ * h) - 1 : ℝ) : ℂ) + (-(Real.sin (ξ * h)) : ℝ) * Complex.I by push_cast; ring,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  nlinarith [Real.sin_sq_add_cos_sq (ξ * h)]

private lemma uniform_phase_diff_integral_lower {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ c₀ > 0, ∀ ξ : ℝ, δ ≤ |ξ| →
      c₀ ≤ ∫ h in (0 : ℝ)..ε, ‖Complex.exp (-Complex.I * (ξ : ℂ) * (h : ℂ)) - 1‖ ^ 2 := by
  set c₀ : ℝ := min ε (4 * δ ^ 2 * ε ^ 3 / (3 * Real.pi ^ 2))
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨c₀, lt_min hε (by positivity), fun ξ hξ ↦ ?_⟩
  have hξ_ne : ξ ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at hξ; linarith
  simp_rw [norm_exp_sub_one_sq ξ]
  rcases le_or_gt (2 / ε) |ξ| with hlarge | hsmall
  · have hderiv : ∀ h ∈ Set.uIcc 0 ε,
        HasDerivAt (fun s : ℝ ↦ 2 * s - 2 * Real.sin (ξ * s) / ξ)
          (2 - 2 * Real.cos (ξ * h)) h := fun h _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 h := by simpa using (hasDerivAt_id' h).const_mul 2
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 * Real.sin (ξ * s) / ξ) (2 * Real.cos (ξ * h)) h := by
        convert (((hasDerivAt_id' h).const_mul ξ).sin.const_mul 2).div_const ξ using 1
        field_simp [hξ_ne]
      exact h1.sub h2
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp only [mul_zero, Real.sin_zero, zero_div, sub_zero]
    have hsin_bound : |2 * Real.sin (ξ * ε) / ξ| ≤ ε := by
      rw [abs_div, abs_mul, abs_of_pos two_pos]
      have hinv : 2 / |ξ| ≤ ε := (div_le_iff₀ (hδ.trans_le hξ)).mpr
        (((div_le_iff₀ hε).mp hlarge).trans_eq (mul_comm _ _))
      exact (div_le_div_of_nonneg_right
        (by linarith [Real.abs_sin_le_one (ξ * ε)]) (abs_nonneg ξ)).trans hinv
    linarith [min_le_left ε (4 * δ ^ 2 * ε ^ 3 / (3 * Real.pi ^ 2)), (abs_le.mp hsin_bound).2]
  · have hpt : ∀ h ∈ Set.Icc 0 ε,
        (4 * δ ^ 2 / Real.pi ^ 2) * h ^ 2 ≤ 2 - 2 * Real.cos (ξ * h) := fun h hh ↦ by
      have habs_le : |ξ * h| ≤ Real.pi := by
        rw [abs_mul, abs_of_nonneg hh.1]
        have hprod : |ξ| * h ≤ (2 / ε) * ε := mul_le_mul hsmall.le hh.2 hh.1 (by positivity)
        rw [div_mul_cancel₀ 2 hε.ne'] at hprod; linarith [Real.two_le_pi]
      have hjordan := Real.cos_le_one_sub_mul_cos_sq habs_le
      have hξ_sq : δ ^ 2 ≤ ξ ^ 2 := sq_abs ξ ▸ pow_le_pow_left₀ hδ.le hξ 2
      have hmul := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hξ_sq (sq_nonneg h)) (show 0 ≤ 4 / Real.pi ^ 2 by positivity)
      have halg : (4 / Real.pi ^ 2) * (δ ^ 2 * h ^ 2) = (4 * δ ^ 2 / Real.pi ^ 2) * h ^ 2 := by
        ring
      have halg2 : (4 / Real.pi ^ 2) * (ξ ^ 2 * h ^ 2) = 2 * (2 / Real.pi ^ 2 * (ξ * h) ^ 2) := by
        ring
      linarith
    have hint_mono := intervalIntegral.integral_mono_on (μ := volume) hε.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hpt
    have hd : ∀ h ∈ Set.uIcc 0 ε,
        HasDerivAt (fun s : ℝ ↦ (4 * δ ^ 2 / (3 * Real.pi ^ 2)) * s ^ 3)
          ((4 * δ ^ 2 / Real.pi ^ 2) * h ^ 2) h := fun h _ ↦ by
      have hp1 : HasDerivAt (fun s : ℝ ↦ s * s) (1 * h + h * 1) h :=
        (hasDerivAt_id' h).mul (hasDerivAt_id' h)
      have hp2 : HasDerivAt (fun s : ℝ ↦ (s * s) * s) ((1 * h + h * 1) * h + (h * h) * 1) h :=
        hp1.mul (hasDerivAt_id' h)
      have hp3 : HasDerivAt (fun s : ℝ ↦ s ^ 3) (3 * h ^ 2) h := by
        convert hp2 using 1
        · ext s; ring
        · ring
      convert hp3.const_mul (4 * δ ^ 2 / (3 * Real.pi ^ 2)) using 1
      field_simp [hpi.ne']
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show (4 * δ ^ 2 / (3 * Real.pi ^ 2)) * ε ^ 3 - (4 * δ ^ 2 / (3 * Real.pi ^ 2)) * 0 ^ 3 =
        4 * δ ^ 2 * ε ^ 3 / (3 * Real.pi ^ 2) by ring] at hint_mono
    exact (min_le_right _ _).trans hint_mono

/-- Quantitative linear-independence / non-closure lemma for adjoining one separated frequency:
if `0 < T₀ < T`, `0 < δ`, `μ : K → ℝ` is `δ`-separated and generates a Riesz sequence on `[0, T']`
for every `T' > T₀`, and `δ ≤ |μ k - lam|` for all `k : K`, then `expIccZeroLp T lam` does not lie
in the closed linear span of `{expIccZeroLp T (μ k) : k : K}` in `L²([0, T], ℂ)`. -/
theorem expIccZeroLp_notMem_topologicalClosure_of_riesz_gt {K : Type*} {T₀ T δ lam : ℝ}
    (hT₀ : 0 < T₀) (hTT₀ : T₀ < T) (hδ : 0 < δ) {μ : K → ℝ}
    (hsep : ∀ j k : K, j ≠ k → δ ≤ |μ j - μ k|) (hlam : ∀ k : K, δ ≤ |μ k - lam|)
    (hriesz : ∀ T' : ℝ, T₀ < T' →
      ∃ A' B' : ℝ, InnerProductSpace.IsRieszSequence ℂ (fun k : K ↦ expIccZeroLp T' (μ k)) A' B') :
    expIccZeroLp T lam ∉
      (Submodule.span ℂ (Set.range (fun k : K ↦ expIccZeroLp T (μ k)))).topologicalClosure := by
  classical
  have hT_pos : 0 < T := hT₀.trans hTT₀
  set ε : ℝ := (T - T₀) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  set T' : ℝ := T - ε
  have hT'_gt : T₀ < T' := by dsimp [T', ε]; linarith
  have hT'_pos : 0 < T' := hT₀.trans hT'_gt
  obtain ⟨A', B', hr'⟩ := hriesz T' hT'_gt
  have hA'_pos : 0 < A' := (InnerProductSpace.isRieszSequence_iff.mp hr').1
  obtain ⟨c₀, hc₀_pos, hc₀_int⟩ := uniform_phase_diff_integral_lower hε_pos hδ
  set B : ℝ := 4 * √2 * (2 * T + 4 * Real.pi / δ) / Real.pi
  have hB_pos : 0 < B := by have := Real.pi_pos; dsimp [B]; positivity
  set K_const : ℝ := 4 * ε * B / (A' * c₀)
  have hK_pos : 0 < K_const := by positivity
  set r_sq : ℝ := T / (2 + 2 * K_const)
  have hr_sq_pos : 0 < r_sq := by positivity
  have hspan_bound : ∀ P ∈ Submodule.span ℂ (Set.range (fun k : K ↦ expIccZeroLp T (μ k))),
      r_sq ≤ ‖P - expIccZeroLp T lam‖ ^ 2 := fun P hP ↦ by
    obtain ⟨c_fin, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hP
    let F : Finset K := c_fin.support; let a : K → ℂ := fun k ↦ c_fin k
    let P_vec : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)) := ∑ k ∈ F, a k • expIccZeroLp T (μ k)
    have hP_eq : (c_fin.sum fun i b ↦ b • expIccZeroLp T (μ i)) = P_vec := rfl
    rw [hP_eq]
    let p_fn : ℝ → ℂ := fun t ↦ ∑ k ∈ F, a k * Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ))
    let e_fn : ℝ → ℂ := fun t ↦ Complex.exp (-Complex.I * (lam : ℂ) * (t : ℂ))
    set D : ℝ := ‖P_vec - expIccZeroLp T lam‖ ^ 2
    have hD_eq : D = ∫ t in (0 : ℝ)..T, ‖p_fn t - e_fn t‖ ^ 2 := by
      dsimp [D]; rw [norm_lp_iccZero_sq_eq_intervalIntegral hT_pos.le,
        intervalIntegral.integral_of_le hT_pos.le, intervalIntegral.integral_of_le hT_pos.le,
        ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub P_vec (expIccZeroLp T lam),
        coeFn_sum_expIccZeroLp T μ F a, coeFn_expIccZeroLp T lam] with t hsub hp he
      rw [hsub, Pi.sub_apply, hp, he]
    have hQ_bound : ∀ h ∈ Set.Icc 0 ε, A' * (∑ k ∈ F, ‖a k‖ ^ 2 *
        ‖Complex.exp (-Complex.I * ((μ k - lam : ℝ) : ℂ) * (h : ℂ)) - 1‖ ^ 2) ≤ 4 * D := by
      intro h hh
      let b_h : K → ℂ := fun k ↦ a k * (Complex.exp (-Complex.I * (μ k : ℂ) * (h : ℂ)) -
        Complex.exp (-Complex.I * (lam : ℂ) * (h : ℂ)))
      have hb_norm : ∀ k : K, ‖b_h k‖ ^ 2 = ‖a k‖ ^ 2 *
          ‖Complex.exp (-Complex.I * ((μ k - lam : ℝ) : ℂ) * (h : ℂ)) - 1‖ ^ 2 := fun k ↦ by
        dsimp [b_h]
        have hf : Complex.exp (-Complex.I * (μ k : ℂ) * (h : ℂ)) -
            Complex.exp (-Complex.I * (lam : ℂ) * (h : ℂ)) =
            Complex.exp (-Complex.I * (lam : ℂ) * (h : ℂ)) *
              (Complex.exp (-Complex.I * ((μ k - lam : ℝ) : ℂ) * (h : ℂ)) - 1) := by
          rw [mul_sub, mul_one, ← Complex.exp_add]; congr 2; push_cast; ring
        rw [hf, norm_mul, norm_mul, norm_exp_neg_I_mul_mul lam h, one_mul, mul_pow]
      have hriesz_low := hr'.le_norm_sum_sq F b_h
      simp_rw [hb_norm] at hriesz_low
      rw [norm_sum_expIccZeroLp_sq_eq_intervalIntegral hT'_pos.le] at hriesz_low
      have hQ_id : ∀ t : ℝ, (∑ k ∈ F, b_h k * Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ))) =
          (p_fn (t + h) - e_fn (t + h)) -
            Complex.exp (-Complex.I * (lam : ℂ) * (h : ℂ)) * (p_fn t - e_fn t) := fun t ↦ by
        have hp_shift : p_fn (t + h) = ∑ k ∈ F, a k *
            Complex.exp (-Complex.I * (μ k : ℂ) * (h : ℂ)) *
            Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ)) :=
          Finset.sum_congr rfl fun k _ ↦ by
            rw [mul_assoc (a k), ← Complex.exp_add]; congr 2; push_cast; ring
        have he_shift : e_fn (t + h) =
            Complex.exp (-Complex.I * (lam : ℂ) * (h : ℂ)) * e_fn t := by
          dsimp [e_fn]; rw [← Complex.exp_add]; congr 1; push_cast; ring
        rw [hp_shift, he_shift]; dsimp [b_h, p_fn]; rw [mul_sub, Finset.mul_sum]
        have hdiff : (∑ k ∈ F, a k * Complex.exp (-Complex.I * (μ k : ℂ) * (h : ℂ)) *
              Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ))) -
            (∑ k ∈ F, Complex.exp (-Complex.I * (lam : ℂ) * (h : ℂ)) *
              (a k * Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ)))) =
            ∑ k ∈ F, a k * (Complex.exp (-Complex.I * (μ k : ℂ) * (h : ℂ)) -
              Complex.exp (-Complex.I * (lam : ℂ) * (h : ℂ))) *
              Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ)) := by
          rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linear_combination -hdiff
      have hpt_le : ∀ t : ℝ,
          ‖∑ k ∈ F, b_h k * Complex.exp (-Complex.I * (μ k : ℂ) * (t : ℂ))‖ ^ 2 ≤
            2 * ‖p_fn (t + h) - e_fn (t + h)‖ ^ 2 + 2 * ‖p_fn t - e_fn t‖ ^ 2 := fun t ↦ by
        rw [hQ_id t]
        have h1 : ‖(p_fn (t + h) - e_fn (t + h)) -
            Complex.exp (-Complex.I * (lam : ℂ) * (h : ℂ)) * (p_fn t - e_fn t)‖ ≤
            ‖p_fn (t + h) - e_fn (t + h)‖ + ‖p_fn t - e_fn t‖ :=
          (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_exp_neg_I_mul_mul lam h, one_mul])
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        nlinarith [sq_nonneg (‖p_fn (t + h) - e_fn (t + h)‖ - ‖p_fn t - e_fn t‖)]
      have hint_le := intervalIntegral.integral_mono_on (μ := volume) hT'_pos.le
        (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _) fun t _ ↦ hpt_le t
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hint_le
      have hshift_le : (∫ t in (0 : ℝ)..T', ‖p_fn (t + h) - e_fn (t + h)‖ ^ 2) ≤ D := by
        have htr := intervalIntegral.integral_comp_add_right (a := 0) (b := T')
          (f := fun s : ℝ ↦ ‖p_fn s - e_fn s‖ ^ 2) h
        change (∫ t in (0 : ℝ)..T', ‖p_fn (t + h) - e_fn (t + h)‖ ^ 2) =
          ∫ s in (0 : ℝ) + h..T' + h, ‖p_fn s - e_fn s‖ ^ 2 at htr
        rw [htr, zero_add, hD_eq]
        exact intervalIntegral.integral_mono_interval hh.1 (by linarith)
          (by dsimp [T']; linarith [hh.2]) (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      have hunshift_le : (∫ t in (0 : ℝ)..T', ‖p_fn t - e_fn t‖ ^ 2) ≤ D := by
        rw [hD_eq]; exact intervalIntegral.integral_mono_interval le_rfl hT'_pos.le
          (by dsimp [T']; linarith [hε_pos]) (Eventually.of_forall fun _ ↦ sq_nonneg _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)
      linarith
    have hint_h := intervalIntegral.integral_mono_on (μ := volume) hε_pos.le
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) hQ_bound
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum fun _ _ ↦
      Continuous.intervalIntegrable (by fun_prop) _ _,
      intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint_h
    have hsum_c0 : c₀ * (∑ k ∈ F, ‖a k‖ ^ 2) ≤ ∑ k ∈ F, ∫ h in (0 : ℝ)..ε,
        ‖a k‖ ^ 2 * ‖Complex.exp (-Complex.I * ((μ k - lam : ℝ) : ℂ) * (h : ℂ)) - 1‖ ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k _ ↦ ?_
      rw [intervalIntegral.integral_const_mul, mul_comm c₀]
      exact mul_le_mul_of_nonneg_left (hc₀_int (μ k - lam) (hlam k)) (sq_nonneg _)
    have hdiv : ∑ k ∈ F, ‖a k‖ ^ 2 ≤ (4 * ε / (A' * c₀)) * D := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (mul_pos hA'_pos hc₀_pos)]
      linarith [mul_le_mul_of_nonneg_left hsum_c0 hA'_pos.le]
    have hP_norm : ‖P_vec‖ ^ 2 ≤ K_const * D :=
      (norm_sum_expIccZeroLp_sq_le_of_sep hT_pos hδ hsep F a).trans
        ((mul_le_mul_of_nonneg_left hdiv hB_pos.le).trans_eq (by dsimp [K_const]; ring))
    have hT_tri : T ≤ 2 * ‖P_vec‖ ^ 2 + 2 * D := by
      have hnorm_e : ‖expIccZeroLp T lam‖ ^ 2 = T := norm_expIccZeroLp_sq hT_pos.le lam
      have h1 : ‖expIccZeroLp T lam‖ ≤ ‖P_vec‖ + ‖P_vec - expIccZeroLp T lam‖ := by
        have heq : expIccZeroLp T lam = P_vec - (P_vec - expIccZeroLp T lam) := by abel
        nth_rw 1 [heq]; exact norm_sub_le _ _
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      dsimp [D]; nlinarith [sq_nonneg (‖P_vec‖ - ‖P_vec - expIccZeroLp T lam‖)]
    dsimp [r_sq]; exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  intro hmem_cl
  obtain ⟨P, hP_span, hdist⟩ :=
    Metric.mem_closure_iff.mp hmem_cl (√r_sq) (Real.sqrt_pos.mpr hr_sq_pos)
  rw [dist_comm, dist_eq_norm] at hdist
  linarith [hspan_bound P hP_span,
    (pow_lt_pow_left₀ hdist (norm_nonneg _) two_ne_zero).trans_eq (Real.sq_sqrt hr_sq_pos.le)]

/-- **Haraux's generalized finite-defect Ingham theorem**: if `0 < T`, `0 < freqGap μ`, and
`ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T`, then
`fun i ↦ expIccZeroLp T (μ i)` is a Riesz sequence in `L²([0, T], ℂ)`. -/
theorem exists_isRieszSequence_expIccZeroLp {ι : Type*} {T : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (fun i ↦ expIccZeroLp T (μ i)) A B := by
  classical
  have hpi : 0 < Real.pi := Real.pi_pos
  obtain ⟨δ, hδ, hsep_all⟩ := exists_pos_sep_of_freqGap_pos hγ
  obtain ⟨c, hc_gt, hc_lt⟩ :
      ∃ c : ℝ, 2 * Real.pi / T < c ∧ ENNReal.ofReal c < asymptoticFreqGap μ := by
    by_cases htop : asymptoticFreqGap μ = ⊤
    · refine ⟨4 * Real.pi / T, div_lt_div_of_pos_right (by linarith) hT, ?_⟩
      rw [htop]; exact ENNReal.ofReal_lt_top
    · let g : ℝ := (asymptoticFreqGap μ).toReal
      have hprod : asymptoticFreqGap μ * ENNReal.ofReal T = ENNReal.ofReal (g * T) := by
        calc asymptoticFreqGap μ * ENNReal.ofReal T
            = ENNReal.ofReal g * ENNReal.ofReal T := by dsimp [g]; rw [ENNReal.ofReal_toReal htop]
          _ = ENNReal.ofReal (g * T) := (ENNReal.ofReal_mul' hT.le).symm
      rw [hprod] at hγ'
      have hgT_pos : 0 < g * T := by
        by_contra hle; push Not at hle
        rw [ENNReal.ofReal_of_nonpos hle] at hγ'; exact not_lt_bot hγ'
      have hdiv_lt : 2 * Real.pi / T < g :=
        (div_lt_iff₀ hT).mpr ((ENNReal.ofReal_lt_ofReal_iff hgT_pos).mp hγ')
      refine ⟨(2 * Real.pi / T + g) / 2, by linarith, ?_⟩
      rw [← ENNReal.ofReal_toReal htop]
      exact (ENNReal.ofReal_lt_ofReal_iff (pos_of_mul_pos_left hgT_pos hT.le)).mpr (by linarith)
  have hc_pos : 0 < c := lt_trans (by positivity) hc_gt
  obtain ⟨S, hS_gap⟩ := exists_finset_freqGap_gt hc_lt
  set T₀ : ℝ := 2 * Real.pi / c
  have hT₀_pos : 0 < T₀ := by positivity
  have hT₀_lt_T : T₀ < T :=
    (div_lt_iff₀ hc_pos).mpr (((div_lt_iff₀ hT).mp hc_gt).trans_eq (mul_comm _ _))
  have hind : ∀ (E : Finset ι) (T' : ℝ), T₀ < T' →
      ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
        (fun k : {k : ι // k ∉ S ∨ k ∈ E} ↦ expIccZeroLp T' (μ k.val)) A B := by
    intro E; induction E using Finset.induction_on with
    | empty =>
      intro T' hT'
      obtain ⟨B, hr⟩ := exists_isRieszSequence_expIccZeroLp_explicit (hT₀_pos.trans hT')
        (ofReal_le_freqGap_iff.mp hS_gap.le) (by linarith [(div_lt_iff₀ hc_pos).mp hT'])
      let σ : {k : ι // k ∉ S ∨ k ∈ (∅ : Finset ι)} ≃ {k : ι // k ∉ S} :=
        ⟨fun x ↦ ⟨x.val, x.property.resolve_right (Finset.notMem_empty _)⟩,
          fun y ↦ ⟨y.val, Or.inl y.property⟩, fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
      exact ⟨_, B, (InnerProductSpace.isRieszSequence_comp_equiv_iff σ).mpr hr⟩
    | @insert a E ha ih =>
      intro T' hT'
      by_cases haS : a ∈ S
      · let K := {k : ι // k ∉ S ∨ k ∈ E}
        have haK : ¬ (a ∉ S ∨ a ∈ E) := by simp [haS, ha]
        have hnotMem := expIccZeroLp_notMem_topologicalClosure_of_riesz_gt hT₀_pos hT' hδ
          (fun j k hjk ↦ hsep_all j.val k.val fun h ↦ hjk (Subtype.ext h))
          (fun k ↦ hsep_all k.val a fun h ↦ haK (h ▸ k.property)) ih
        obtain ⟨A₁, B₁, hr₁⟩ := ih T' hT'
        obtain ⟨A₂, B₂, hr₂⟩ :=
          exists_isRieszSequence_option_of_notMem_topologicalClosure hr₁ hnotMem
        let σ : {k : ι // k ∉ S ∨ k ∈ insert a E} ≃ Option K :=
          { toFun := fun x ↦ if hxa : x.val = a then none else
              some ⟨x.val, x.property.imp id fun hm ↦ (Finset.mem_insert.mp hm).resolve_left hxa⟩
            invFun := fun o ↦ o.elim ⟨a, Or.inr (Finset.mem_insert_self a E)⟩
              fun k ↦ ⟨k.val, k.property.imp id (Finset.mem_insert_of_mem ·)⟩
            left_inv := fun x ↦ by
              dsimp; split_ifs with hxa
              · exact Subtype.ext hxa.symm
              · rfl
            right_inv := fun o ↦ by
              cases o with
              | none => simp
              | some k => simp [show k.val ≠ a from fun h ↦ haK (h ▸ k.property)] }
        have hcomp : (fun x : {k : ι // k ∉ S ∨ k ∈ insert a E} ↦ expIccZeroLp T' (μ x.val)) =
            (fun o : Option K ↦ o.elim (expIccZeroLp T' (μ a))
              (fun k : K ↦ expIccZeroLp T' (μ k.val))) ∘ σ := by
          funext x; dsimp [σ]; split_ifs with hxa
          · rw [hxa]; rfl
          · rfl
        rw [hcomp]
        exact ⟨A₂, B₂, (InnerProductSpace.isRieszSequence_comp_equiv_iff σ).mpr hr₂⟩
      · obtain ⟨A₁, B₁, hr₁⟩ := ih T' hT'
        let σ : {k : ι // k ∉ S ∨ k ∈ insert a E} ≃ {k : ι // k ∉ S ∨ k ∈ E} :=
          { toFun := fun x ↦ ⟨x.val, by
              rcases x.property with hns | hmem
              · exact Or.inl hns
              · rcases Finset.mem_insert.mp hmem with hxa | hE
                · left; rwa [hxa]
                · exact Or.inr hE⟩
            invFun := fun y ↦ ⟨y.val, y.property.imp id (Finset.mem_insert_of_mem ·)⟩
            left_inv := fun _ ↦ Subtype.ext rfl
            right_inv := fun _ ↦ Subtype.ext rfl }
        exact ⟨A₁, B₁, (InnerProductSpace.isRieszSequence_comp_equiv_iff σ).mpr hr₁⟩
  obtain ⟨A, B, hr_all⟩ := hind S T hT₀_lt_T
  let σ_all : ι ≃ {k : ι // k ∉ S ∨ k ∈ S} :=
    ⟨fun i ↦ ⟨i, em' (i ∈ S)⟩, Subtype.val, fun _ ↦ rfl, fun _ ↦ Subtype.ext rfl⟩
  exact ⟨A, B, (InnerProductSpace.isRieszSequence_comp_equiv_iff σ_all).mpr hr_all⟩

end HarauxIngham

/-! ### Unique biorthogonal Riesz basis in the closed exponential span -/

section BiorthogonalBasis

/-- Closed `ℂ`-linear span `H_{T, μ}` of `{expIccZeroLp T (μ i) : i : ι}` in `L²([0, T], ℂ)`. -/
def expSpanSubmodule {ι : Type*} (T : ℝ) (μ : ι → ℝ) :
    Submodule ℂ (Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) :=
  (Submodule.span ℂ (Set.range (fun i : ι ↦ expIccZeroLp T (μ i)))).topologicalClosure

/-- Definitional equation for `Fourier.expSpanSubmodule`. -/
theorem expSpanSubmodule_def {ι : Type*} (T : ℝ) (μ : ι → ℝ) :
    expSpanSubmodule T μ =
      (Submodule.span ℂ (Set.range (fun i : ι ↦ expIccZeroLp T (μ i)))).topologicalClosure :=
  by rfl

/-- Each generator `expIccZeroLp T (μ i)` belongs to `expSpanSubmodule T μ`. -/
@[simp]
theorem expIccZeroLp_mem_expSpanSubmodule {ι : Type*} (T : ℝ) (μ : ι → ℝ) (i : ι) :
    expIccZeroLp T (μ i) ∈ expSpanSubmodule T μ :=
  Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Exponential family `(i : ι) ↦ ⟨expIccZeroLp T (μ i), _⟩` inside `expSpanSubmodule T μ`. -/
def expSpanFamily {ι : Type*} (T : ℝ) (μ : ι → ℝ) (i : ι) : expSpanSubmodule T μ :=
  ⟨expIccZeroLp T (μ i), expIccZeroLp_mem_expSpanSubmodule T μ i⟩

/-- Definitional equation for `Fourier.expSpanFamily`. -/
theorem expSpanFamily_def {ι : Type*} (T : ℝ) (μ : ι → ℝ) (i : ι) :
    expSpanFamily T μ i = ⟨expIccZeroLp T (μ i), expIccZeroLp_mem_expSpanSubmodule T μ i⟩ :=
  by rfl

/-- Coercion of `expSpanFamily T μ i` back to `L²([0, T], ℂ)`. -/
@[simp, grind =]
theorem coe_expSpanFamily {ι : Type*} (T : ℝ) (μ : ι → ℝ) (i : ι) :
    (expSpanFamily T μ i : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) = expIccZeroLp T (μ i) :=
  by rfl

private instance instCompleteSpaceExpSpanSubmodule {ι : Type*} (T : ℝ) (μ : ι → ℝ) :
    CompleteSpace (expSpanSubmodule T μ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

private lemma isRieszBasis_expSpanFamily_of_isRieszSequence {ι : Type*} {T : ℝ} {μ : ι → ℝ}
    {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ (fun i : ι ↦ expIccZeroLp T (μ i)) A B) :
    InnerProductSpace.IsRieszBasis ℂ (expSpanFamily T μ) A B := by
  refine InnerProductSpace.isRieszBasis_iff.mpr ⟨?_, ?_⟩
  · obtain ⟨hA, hAB, hfin⟩ := InnerProductSpace.isRieszSequence_iff_finset.mp hr
    refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA, hAB, fun s c ↦ ?_⟩
    have hnorm : ‖∑ i ∈ s, c i • expSpanFamily T μ i‖ =
        ‖∑ i ∈ s, c i • expIccZeroLp T (μ i)‖ := by
      rw [← (expSpanSubmodule T μ).subtypeₗᵢ.norm_map, map_sum]; simp
    rw [hnorm]; exact hfin s c
  · rw [Metric.dense_iff]; intro y ε hε
    obtain ⟨x, hx_span, hdist⟩ := Metric.mem_closure_iff.mp y.property ε hε
    obtain ⟨w, hw_span, hwx⟩ : ∃ w : expSpanSubmodule T μ,
        w ∈ Submodule.span ℂ (Set.range (expSpanFamily T μ)) ∧ (w : Lp ℂ 2 _) = x :=
      Submodule.span_induction
        (fun z ⟨i, hz⟩ ↦ ⟨expSpanFamily T μ i, Submodule.subset_span ⟨i, rfl⟩, hz⟩)
        ⟨0, Submodule.zero_mem _, rfl⟩
        (fun _ _ _ _ ⟨w₁, hw₁, he₁⟩ ⟨w₂, hw₂, he₂⟩ ↦
          ⟨w₁ + w₂, Submodule.add_mem _ hw₁ hw₂, by simp [he₁, he₂]⟩)
        (fun a _ _ ⟨w, hw, he⟩ ↦ ⟨a • w, Submodule.smul_mem _ a hw, by simp [he]⟩) hx_span
    refine ⟨w, ?_, hw_span⟩
    rw [Metric.mem_ball, Subtype.dist_eq, hwx, dist_comm]; exact hdist

/-- Under Haraux's asymptotic gap conditions, `expSpanFamily T μ` forms a Riesz basis of the closed
exponential span `expSpanSubmodule T μ`. -/
theorem exists_isRieszBasis_expSpanSubmodule {ι : Type*} {T : ℝ} (hT : 0 < T) {μ : ι → ℝ}
    (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszBasis ℂ (expSpanFamily T μ) A B := by
  obtain ⟨A, B, hr⟩ := exists_isRieszSequence_expIccZeroLp hT hγ hγ'
  exact ⟨A, B, isRieszBasis_expSpanFamily_of_isRieszSequence hr⟩

/-- Canonical biorthogonal Riesz-basis dual family `{q_i}_{i ∈ ι}` in `L²([0, T], ℂ)` lying in
`expSpanSubmodule T μ`, constructed from the canonical dual frame in `expSpanSubmodule T μ` under
`0 < T`, `0 < freqGap μ`, and `ENNReal.ofReal (2 * π) < asymptoticFreqGap μ * ENNReal.ofReal T`. -/
def biorthogonalExpBasis {ι : Type*} {T : ℝ} (hT : 0 < T) {μ : ι → ℝ}
    (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T) :
    ι → Lp ℂ 2 (volume.restrict (Set.Icc 0 T)) :=
  let hex := exists_isRieszBasis_expSpanSubmodule hT hγ hγ'
  let hb := Classical.choose_spec (Classical.choose_spec hex)
  fun i ↦ ((hb.isHilbertFrame.dualFamily i) : Lp ℂ 2 (volume.restrict (Set.Icc 0 T)))

private lemma biorthogonalExpBasis_eq_dual {ι : Type*} {T : ℝ} (hT : 0 < T) {μ : ι → ℝ}
    (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T) :
    ∃ (A B : ℝ) (hb : InnerProductSpace.IsRieszBasis ℂ (expSpanFamily T μ) A B),
      ∀ i : ι, biorthogonalExpBasis hT hγ hγ' i =
        ((hb.isHilbertFrame.dualFamily i) : Lp ℂ 2 (volume.restrict (Set.Icc 0 T))) := by
  let hex := exists_isRieszBasis_expSpanSubmodule hT hγ hγ'
  exact ⟨Classical.choose hex, Classical.choose (Classical.choose_spec hex),
    Classical.choose_spec (Classical.choose_spec hex), fun _ ↦ rfl⟩

/-- Every element of `biorthogonalExpBasis hT hγ hγ'` lies in `expSpanSubmodule T μ`. -/
theorem biorthogonalExpBasis_mem {ι : Type*} {T : ℝ} (hT : 0 < T) {μ : ι → ℝ}
    (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T) (i : ι) :
    biorthogonalExpBasis hT hγ hγ' i ∈ expSpanSubmodule T μ := by
  obtain ⟨_, _, hb, heq⟩ := biorthogonalExpBasis_eq_dual hT hγ hγ'
  rw [heq i]; exact (hb.isHilbertFrame.dualFamily i).property

/-- Biorthogonality inner-product relation
`⟪biorthogonalExpBasis hT hγ hγ' k, expIccZeroLp T (μ j)⟫_ℂ = if j = k then 1 else 0`. -/
theorem biorthogonalExpBasis_inner {ι : Type*} [DecidableEq ι] {T : ℝ} (hT : 0 < T) {μ : ι → ℝ}
    (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T) (j k : ι) :
    ⟪biorthogonalExpBasis hT hγ hγ' k, expIccZeroLp T (μ j)⟫_ℂ = if j = k then 1 else 0 := by
  obtain ⟨_, _, hb, heq⟩ := biorthogonalExpBasis_eq_dual hT hγ hγ'
  have hsub : ⟪biorthogonalExpBasis hT hγ hγ' k, expIccZeroLp T (μ j)⟫_ℂ =
      ⟪hb.isHilbertFrame.dualFamily k, expSpanFamily T μ j⟫_ℂ := by rw [heq k]; rfl
  rw [hsub, hb.dualFamily_inner_eq_ite k j]
  rcases eq_or_ne j k with rfl | hjk
  · simp
  · simp [hjk, hjk.symm]

/-- Interval-integral biorthogonality identity for `biorthogonalExpBasis`:
`∫ t in 0..T, exp (-i μ_j t) * conj (q_k t) = if j = k then 1 else 0`. -/
theorem biorthogonalExpBasis_intervalIntegral {ι : Type*} [DecidableEq ι] {T : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T) (j k : ι) :
    (∫ t in (0 : ℝ)..T,
      Complex.exp (-Complex.I * (μ j : ℂ) * (t : ℂ)) *
        starRingEnd ℂ ((biorthogonalExpBasis hT hγ hγ' k) t)) =
      if j = k then 1 else 0 := by
  rw [← biorthogonalExpBasis_inner hT hγ hγ' j k, inner_right_expIccZeroLp hT.le]
  exact intervalIntegral.integral_congr fun _ _ ↦ mul_comm _ _

/-- Uniqueness of the biorthogonal family in `expSpanSubmodule T μ`: any family `q'` in
`expSpanSubmodule T μ` satisfying `⟪q' k, expIccZeroLp T (μ j)⟫_ℂ = if j = k then 1 else 0`
coincides with `biorthogonalExpBasis hT hγ hγ'`. -/
theorem biorthogonalExpBasis_unique {ι : Type*} [DecidableEq ι] {T : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T)
    {q' : ι → Lp ℂ 2 (volume.restrict (Set.Icc 0 T))}
    (hmem : ∀ i : ι, q' i ∈ expSpanSubmodule T μ)
    (hbio : ∀ j k : ι, ⟪q' k, expIccZeroLp T (μ j)⟫_ℂ = if j = k then 1 else 0) :
    q' = biorthogonalExpBasis hT hγ hγ' := by
  obtain ⟨_, _, hb, heq⟩ := biorthogonalExpBasis_eq_dual hT hγ hγ'
  let g : ι → expSpanSubmodule T μ := fun i ↦ ⟨q' i, hmem i⟩
  have hgsub : g = hb.isHilbertFrame.dualFamily :=
    hb.eq_dualFamily_of_biorthogonal fun k j ↦ by
      change ⟪q' k, expIccZeroLp T (μ j)⟫_ℂ = if k = j then 1 else 0
      rw [hbio j k]
      rcases eq_or_ne j k with rfl | hjk
      · simp
      · simp [hjk, hjk.symm]
  funext i; rw [heq i, ← hgsub]

private lemma isMinimalFamily_of_biorthogonal_sub {H ι : Type*} [DecidableEq ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {d v : ι → H}
    (hbio : ∀ j k : ι, ⟪d j, v k⟫_ℂ = if j = k then 1 else 0) :
    InnerProductSpace.IsMinimalFamily ℂ d := by
  rw [InnerProductSpace.isMinimalFamily_iff]; intro k hmem_cl
  have hclosed : IsClosed {x : H | ⟪x, v k⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : (Submodule.span ℂ (d '' {j : ι | j ≠ k}) : Set H) ⊆ {x | ⟪x, v k⟫_ℂ = 0} :=
    fun x hx ↦ Submodule.span_induction
      (fun y hy ↦ by
        rcases hy with ⟨j, hj, rfl⟩
        change ⟪d j, v k⟫_ℂ = 0
        have hj' : j ≠ k := hj
        simp [hbio j k, hj'])
      (by simp)
      (fun a b _ _ ha hb ↦ by
        change ⟪a, v k⟫_ℂ = 0 at ha; change ⟪b, v k⟫_ℂ = 0 at hb
        change ⟪a + b, v k⟫_ℂ = 0; rw [inner_add_left, ha, hb, add_zero])
      (fun c a _ ha ↦ by
        change ⟪a, v k⟫_ℂ = 0 at ha; change ⟪c • a, v k⟫_ℂ = 0
        rw [inner_smul_left, ha, mul_zero]) hx
  have h0 : ⟪d k, v k⟫_ℂ = 0 := closure_minimal hsub hclosed hmem_cl
  have h1 : ⟪d k, v k⟫_ℂ = 1 := by simp [hbio k k]
  exact one_ne_zero (h1.symm.trans h0)

private lemma isRieszSequence_coe_submodule {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : Submodule ℂ H) {d : ι → V} {A B : ℝ}
    (hr : InnerProductSpace.IsRieszSequence ℂ d A B) :
    InnerProductSpace.IsRieszSequence ℂ (fun i : ι ↦ (d i : H)) A B := by
  obtain ⟨hA, hAB, hfin⟩ := InnerProductSpace.isRieszSequence_iff_finset.mp hr
  refine InnerProductSpace.isRieszSequence_iff_finset.mpr ⟨hA, hAB, fun s c ↦ ?_⟩
  have hnorm : ‖∑ i ∈ s, c i • (d i : H)‖ = ‖∑ i ∈ s, c i • d i‖ := by
    rw [← V.subtypeₗᵢ.norm_map, map_sum]; simp
  rw [hnorm]; exact hfin s c

/-- The biorthogonal exponential dual family `biorthogonalExpBasis hT hγ hγ'` is itself a Riesz
sequence in `L²([0, T], ℂ)`. -/
theorem exists_isRieszSequence_biorthogonalExpBasis {ι : Type*} {T : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ (biorthogonalExpBasis hT hγ hγ') A B := by
  classical
  obtain ⟨A, B, hb, heq⟩ := biorthogonalExpBasis_eq_dual hT hγ hγ'
  have hmin : InnerProductSpace.IsMinimalFamily ℂ hb.isHilbertFrame.dualFamily :=
    isMinimalFamily_of_biorthogonal_sub hb.dualFamily_inner_eq_ite
  have hrb_dual : InnerProductSpace.IsRieszBasis ℂ hb.isHilbertFrame.dualFamily B⁻¹ A⁻¹ :=
    hb.isHilbertFrame.isHilbertFrame_dualFamily.isRieszBasis_of_isMinimalFamily hmin
  have hrs_sub : InnerProductSpace.IsRieszSequence ℂ hb.isHilbertFrame.dualFamily B⁻¹ A⁻¹ :=
    (InnerProductSpace.isRieszBasis_iff.mp hrb_dual).1
  have hrs_coe := isRieszSequence_coe_submodule (expSpanSubmodule T μ) hrs_sub
  refine ⟨B⁻¹, A⁻¹, ?_⟩
  rwa [show (fun i : ι ↦ ((hb.isHilbertFrame.dualFamily i) : Lp ℂ 2 _)) =
    biorthogonalExpBasis hT hγ hγ' from (funext heq).symm] at hrs_coe

private lemma norm_dualFamily_sq_le {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {v : ι → H} {A B : ℝ} (hf : InnerProductSpace.IsHilbertFrame ℂ v A B)
    (i : ι) : ‖hf.dualFamily i‖ ^ 2 ≤ (A⁻¹) ^ 2 * ‖v i‖ ^ 2 := by
  have hle : ‖hf.dualFamily i‖ ≤ A⁻¹ * ‖v i‖ := by
    rw [hf.dualFamily_apply]
    exact ((hf.frameEquiv.symm : H →L[ℂ] H).le_opNorm (v i)).trans
      (mul_le_mul_of_nonneg_right hf.norm_frameEquiv_symm_le (norm_nonneg _))
  exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (mul_pow _ _ 2)

/-- Uniform `L²([0, T])` norm bound on `biorthogonalExpBasis hT hγ hγ'`: there exists `C > 0`
bounding both `‖q_i‖ ^ 2` and `∫ t in 0..T, ‖q_i t‖ ^ 2` uniformly over `i : ι`. -/
theorem exists_norm_biorthogonalExpBasis_sq_le {ι : Type*} {T : ℝ} (hT : 0 < T)
    {μ : ι → ℝ} (hγ : 0 < freqGap μ)
    (hγ' : ENNReal.ofReal (2 * Real.pi) < asymptoticFreqGap μ * ENNReal.ofReal T) :
    ∃ C > 0, ∀ i : ι, ‖biorthogonalExpBasis hT hγ hγ' i‖ ^ 2 ≤ C ∧
      (∫ t in (0 : ℝ)..T, ‖(biorthogonalExpBasis hT hγ hγ' i) t‖ ^ 2) ≤ C := by
  obtain ⟨A, B, hb, heq⟩ := biorthogonalExpBasis_eq_dual hT hγ hγ'
  have hA_pos : 0 < A := (InnerProductSpace.isHilbertFrame_iff.mp hb.isHilbertFrame).1
  refine ⟨(A⁻¹) ^ 2 * T, by positivity, fun i ↦ ?_⟩
  have hnorm_le : ‖biorthogonalExpBasis hT hγ hγ' i‖ ^ 2 ≤ (A⁻¹) ^ 2 * T := by
    have hn_eq : ‖biorthogonalExpBasis hT hγ hγ' i‖ = ‖hb.isHilbertFrame.dualFamily i‖ := by
      rw [heq i]; rfl
    have hv_norm : ‖expSpanFamily T μ i‖ ^ 2 = T := norm_expIccZeroLp_sq hT.le (μ i)
    rw [hn_eq]
    exact (norm_dualFamily_sq_le hb.isHilbertFrame i).trans_eq (by rw [hv_norm])
  exact ⟨hnorm_le, (norm_lp_iccZero_sq_eq_intervalIntegral hT.le _).symm.trans_le hnorm_le⟩

end BiorthogonalBasis

/-! ### Supercritical, finite-defect, and subcritical sharpness witnesses -/

section SharpnessWitnesses

/-- Supercritical positive witness: for the integer frequencies `μ = Int.cast` and any
`T > 2 * π`, `fun n : ℤ ↦ expIccZeroLp T (n : ℝ)` is a Riesz sequence in `L²([0, T], ℂ)`. -/
theorem exists_isRieszSequence_expIccZeroLp_intCast {T : ℝ} (hT : 2 * Real.pi < T) :
    ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
      (fun n : ℤ ↦ expIccZeroLp T (n : ℝ)) A B := by
  have hT_pos : 0 < T := lt_trans (by positivity [Real.pi_pos]) hT
  refine exists_isRieszSequence_expIccZeroLp hT_pos
    (by rw [freqGap_intCast]; exact zero_lt_one) ?_
  rw [asymptoticFreqGap_intCast, one_mul]
  exact (ENNReal.ofReal_lt_ofReal_iff hT_pos).mpr hT

/-- Finite-defect nonharmonic sequence `μ_0 = 1/2` and `μ_n = n` for `n ≠ 0`, whose uniform gap is
`1/2` while its asymptotic gap equals `1`. -/
def inghamDefectSeq (n : ℤ) : ℝ :=
  if n = 0 then (1 / 2 : ℝ) else (n : ℝ)

/-- Definitional equation for `Fourier.inghamDefectSeq`. -/
theorem inghamDefectSeq_def (n : ℤ) :
    inghamDefectSeq n = if n = 0 then (1 / 2 : ℝ) else (n : ℝ) := by rfl

/-- The uniform frequency gap of `inghamDefectSeq` is `1 / 2`. -/
@[simp, grind =]
theorem freqGap_inghamDefectSeq : freqGap inghamDefectSeq = ENNReal.ofReal (1 / 2) := by
  refine le_antisymm ?_ (ofReal_le_freqGap_iff.mpr fun m n hmn ↦ ?_)
  · have hle := freqGap_le_of_ne (μ := inghamDefectSeq) (i := 1) (j := 0) (by decide)
    have hval : inghamDefectSeq 1 - inghamDefectSeq 0 = 1 / 2 := by
      simp [inghamDefectSeq]; norm_num
    rwa [hval, abs_of_pos (by norm_num)] at hle
  · dsimp [inghamDefectSeq]; split_ifs with hm hn hn
    · exact absurd (hm.trans hn.symm) hmn
    · rcases lt_or_gt_of_ne hn with hlt | hgt
      · have hle : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hlt
        rw [abs_of_pos (by linarith)]; linarith
      · have hge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hgt
        rw [← abs_neg, neg_sub, abs_of_pos (by linarith)]; linarith
    · rcases lt_or_gt_of_ne hm with hlt | hgt
      · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_iff.mpr hlt
        rw [← abs_neg, neg_sub, abs_of_pos (by linarith)]; linarith
      · have hge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hgt
        rw [abs_of_pos (by linarith)]; linarith
    · have hr : (1 : ℝ) ≤ |(m : ℝ) - (n : ℝ)| := by
        rw [← Int.cast_sub, ← Int.cast_abs]; exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hmn)
      linarith

/-- The asymptotic frequency gap of `inghamDefectSeq` is `1`. -/
@[simp, grind =]
theorem asymptoticFreqGap_inghamDefectSeq : asymptoticFreqGap inghamDefectSeq = 1 := by
  rw [asymptoticFreqGap_def]
  refine le_antisymm (iSup_le fun S ↦ ?_) ?_
  · let M : ℤ := 1 + ∑ s ∈ S, |s|
    have hsum_nn : 0 ≤ ∑ s ∈ S, |s| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have hM_pos : 0 < M := by linarith
    have hnot1 : M ∉ S := fun hm ↦ by
      have hle : |M| ≤ ∑ s ∈ S, |s| := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hm
      linarith [abs_of_pos hM_pos]
    have hnot2 : M + 1 ∉ S := fun hm ↦ by
      have hle : |M + 1| ≤ ∑ s ∈ S, |s| := Finset.single_le_sum (fun _ _ ↦ abs_nonneg _) hm
      linarith [abs_of_pos (show 0 < M + 1 by linarith)]
    have hne : (⟨M + 1, hnot2⟩ : {k : ℤ // k ∉ S}) ≠ ⟨M, hnot1⟩ := fun h ↦ by
      have := congrArg Subtype.val h; linarith
    have hle := freqGap_le_of_ne (μ := fun i : {k : ℤ // k ∉ S} ↦ inghamDefectSeq i.val) hne
    have hval : |inghamDefectSeq (M + 1) - inghamDefectSeq M| = 1 := by
      simp only [inghamDefectSeq, show M + 1 ≠ 0 by linarith, hM_pos.ne', ↓reduceIte]
      rw [show ((M + 1 : ℤ) : ℝ) - (M : ℝ) = 1 by push_cast; ring, abs_one]
    simpa [hval] using hle
  · refine le_trans ?_ (le_iSup
      (fun S : Finset ℤ ↦ freqGap (fun i : {k : ℤ // k ∉ S} ↦ inghamDefectSeq i.val)) {0})
    rw [← ENNReal.ofReal_one, ofReal_le_freqGap_iff]
    intro i j hij
    have hi0 : i.val ≠ 0 := by simpa using i.property
    have hj0 : j.val ≠ 0 := by simpa using j.property
    simp only [inghamDefectSeq, hi0, hj0, ↓reduceIte, ← Int.cast_sub, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr fun h ↦ hij (Subtype.ext h))

/-- Nonharmonic finite-defect witness at `T = 3 * π`: the classical uniform Ingham condition fails
(`freqGap inghamDefectSeq * 3π = 3π/2 < 2π`), yet `asymptoticFreqGap inghamDefectSeq * 3π = 3π > 2π`
and `fun n ↦ expIccZeroLp (3 * π) (inghamDefectSeq n)` is a Riesz sequence in `L²([0, 3π], ℂ)`. -/
theorem exists_isRieszSequence_inghamDefectSeq_three_pi :
    freqGap inghamDefectSeq * ENNReal.ofReal (3 * Real.pi) < ENNReal.ofReal (2 * Real.pi) ∧
      ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
        (fun n : ℤ ↦ expIccZeroLp (3 * Real.pi) (inghamDefectSeq n)) A B := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_⟩
  · rw [freqGap_inghamDefectSeq, ← ENNReal.ofReal_mul (by norm_num)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)
  · refine exists_isRieszSequence_expIccZeroLp (by positivity)
      (by rw [freqGap_inghamDefectSeq]; positivity) ?_
    rw [asymptoticFreqGap_inghamDefectSeq, one_mul]
    exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr (by linarith)

/-- Sharpness witness at `T = π < 2 * π`: the integer-frequency family
`fun n : ℤ ↦ expIccZeroLp Real.pi (n : ℝ)` is not minimal in `L²([0, π], ℂ)` (because the even
frequencies `{2 * m : m ∈ ℤ}` already span a dense subspace of `L²([0, π], ℂ)`). -/
theorem not_isMinimalFamily_expIccZeroLp_pi_intCast :
    ¬ InnerProductSpace.IsMinimalFamily ℂ (fun n : ℤ ↦ expIccZeroLp Real.pi (n : ℝ)) := by
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have : Fact (0 < Real.pi) := ⟨hpi⟩
  let H := Lp ℂ 2 (volume.restrict (Set.Icc 0 Real.pi))
  let W : Submodule ℂ H := (Submodule.span ℂ
    (Set.range (fun m : ℤ ↦ expIccZeroLp Real.pi ((2 * m : ℤ) : ℝ)))).topologicalClosure
  have : CompleteSpace W := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have horth_bot : Wᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro f hf
    have hf_Ioc : MemLp (f : ℝ → ℂ) 2 (volume.restrict (Set.Ioc 0 Real.pi)) := by
      rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]; exact Lp.memLp f
    have hparseval := AddCircle.hasSum_sq_fourierCoeffOn hpi hf_Ioc
    have hcoeff_zero : ∀ k : ℤ, AddCircle.fourierCoeffOn hpi (f : ℝ → ℂ) k = 0 := fun k ↦ by
      have horth_k : ⟪expIccZeroLp Real.pi ((2 * (-k) : ℤ) : ℝ), f⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal W f).mp hf _
          (Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨-k, rfl⟩))
      rw [AddCircle.fourierCoeffOn_eq_integral, sub_zero, one_div, Complex.real_smul]
      rw [inner_left_expIccZeroLp hpi.le] at horth_k
      have hint_eq : (∫ x in (0 : ℝ)..Real.pi,
          AddCircle.fourier (T := Real.pi) (-k) (x : AddCircle Real.pi) • (f : ℝ → ℂ) x) =
          ∫ t in (0 : ℝ)..Real.pi,
            Complex.exp (Complex.I * (((2 * (-k) : ℤ) : ℝ) : ℂ) * (t : ℂ)) * (f : ℝ → ℂ) t := by
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [AddCircle.fourier_coe_apply, smul_eq_mul]; congr 2
        have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpi.ne'
        push_cast; field_simp [hpi0]
      rw [hint_eq, horth_k, mul_zero]
    simp_rw [hcoeff_zero, norm_zero, zero_pow two_ne_zero] at hparseval
    have hzero_rhs := (hasSum_zero.unique hparseval).symm
    rw [sub_zero, smul_eq_mul, ← norm_lp_iccZero_sq_eq_intervalIntegral hpi.le, mul_eq_zero,
      inv_eq_zero] at hzero_rhs
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero_rhs.resolve_left hpi.ne'))
  have hW_top : W = ⊤ :=
    W.orthogonal_orthogonal.symm.trans ((congrArg Submodule.orthogonal horth_bot).trans
      Submodule.bot_orthogonal_eq_top)
  intro hmin
  have hmem_W : expIccZeroLp Real.pi ((1 : ℤ) : ℝ) ∈ W := by rw [hW_top]; trivial
  have hsub_span : W ≤ (Submodule.span ℂ
      ((fun n : ℤ ↦ expIccZeroLp Real.pi (n : ℝ)) '' {j : ℤ | j ≠ 1})).topologicalClosure := by
    refine Submodule.topologicalClosure_mono (Submodule.span_mono ?_)
    rintro _ ⟨m, rfl⟩
    exact ⟨2 * m, show 2 * m ≠ 1 by omega, rfl⟩
  exact (InnerProductSpace.isMinimalFamily_iff.mp hmin) 1 (hsub_span hmem_W)

/-- Sharpness witness at `T = π < 2 * π`: `fun n : ℤ ↦ expIccZeroLp Real.pi (n : ℝ)` is not a Riesz
sequence in `L²([0, π], ℂ)` for any constants `A, B : ℝ`. -/
theorem not_exists_isRieszSequence_expIccZeroLp_pi_intCast :
    ¬ ∃ A B : ℝ, InnerProductSpace.IsRieszSequence ℂ
      (fun n : ℤ ↦ expIccZeroLp Real.pi (n : ℝ)) A B :=
  fun ⟨_, _, hr⟩ ↦ not_isMinimalFamily_expIccZeroLp_pi_intCast hr.isMinimalFamily

end SharpnessWitnesses

end Fourier

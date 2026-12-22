module

public import PaperLib.Analysis.OperatorIdeal.ArakiExpansional.FunctionalCalculus
public import PaperLib.Analysis.OperatorIdeal.NuclearTraceClass
public import PaperLib.Analysis.OperatorIdeal.SchattenHolder

import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.InnerProductSpace.Spectral.CompactNormal
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Schatten Factorization and Trace-Class Analyticity of Araki's Perturbed Calculus

This module introduces the smooth spectral-action class `LinearPMap.IsArakiSmoothClass`
($\mathcal{E}^s$), proves normal resolvent Schatten factorization, establishes exact resolvent
factorization of `LinearPMap.arakiFuncCalc`, and derives trace-class convergence, real analyticity,
smoothness, and exact Taylor trace derivatives for $s$-summable self-adjoint operators under
bounded, not necessarily self-adjoint perturbations.

## Main declarations

* `LinearPMap.IsArakiSmoothClass`, `LinearPMap.IsResolventTraceClass`: smooth class $\mathcal{E}^s$
  and $s$-summability.
* `LinearPMap.isStarNormal_resolvent`, `LinearPMap.singularValue_pow_of_isStarNormal`,
  `LinearPMap.mem_schatten_of_pow_mem_traceClass`,
  `LinearPMap.nuclearENorm_listProd_comp_le_of_pow_mem_traceClass`,
  `LinearPMap.finiteDimensional_of_one_mem_traceClass`: normal resolvent Schatten bounds.
* `LinearPMap.arakiFuncCalc_step_resolvent`, `LinearPMap.arakiFuncCalc_eq_comp_resolvent_pow`,
  `LinearPMap.arakiFuncCalc_mem_traceClass`, `LinearPMap.arakiFuncCalcTerm_mem_traceClass`,
  `LinearPMap.hasSum_traceClass_arakiFuncCalcTerm`,
  `LinearPMap.hasSum_operatorTrace_arakiFuncCalcTerm`,
  `LinearPMap.analyticAt_operatorTrace_arakiFuncCalc`,
  `LinearPMap.contDiffAt_operatorTrace_arakiFuncCalc`,
  `LinearPMap.iteratedDeriv_operatorTrace_arakiFuncCalc_zero`: resolvent factorization, trace-class
  analyticity, and Taylor derivative formula.
* `LinearPMap.isArakiSmoothClass_zero_gaussian`, `LinearPMap.not_isArakiSmoothClass_cauchyWeight`:
  Gaussian $\mathcal{E}^0$ witness and Cauchy $\mathcal{E}^s$ moment-divergence counterexample.

## References

* Alain Connes, Walter D. van Suijlekom, *Quadratic Forms, Real Zeros and Echoes of the Spectral
  Action*, arXiv:2511.23257 (2025) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open Complex MeasureTheory Filter Topology Set TauCeti
open scoped InnerProductSpace ENNReal NNReal Pointwise FourierTransform

namespace LinearPMap

/-! ### 1. Smooth spectral-action class $\mathcal{E}^s$ and $s$-summability -/

/-- Spectral-action smooth class $\mathcal{E}^s$: `f : ℝ → ℂ` is smooth and admits Fourier weights
`gHat 0, …, gHat s` with `gHat 0 = fHat` and common moment constant `C ≥ 1` representing
`x ↦ f x * ((x : ℂ) - I) ^ m` for every `0 ≤ m ≤ s`. -/
def IsArakiSmoothClass (s : ℕ) (f fHat : ℝ → ℂ) (C : ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∃ gHat : Fin (s + 1) → ℝ → ℂ, gHat 0 = fHat ∧
    ∀ m : Fin (s + 1), IsArakiAdmissible (fun x : ℝ ↦ f x * ((x : ℂ) - I) ^ (m : ℕ)) (gHat m) C

@[simp, grind =]
theorem isArakiSmoothClass_iff {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ} :
    IsArakiSmoothClass s f fHat C ↔ ContDiff ℝ (⊤ : ℕ∞) f ∧
      ∃ gHat : Fin (s + 1) → ℝ → ℂ, gHat 0 = fHat ∧ ∀ m : Fin (s + 1),
        IsArakiAdmissible (fun x : ℝ ↦ f x * ((x : ℂ) - I) ^ (m : ℕ)) (gHat m) C := (Iff.rfl)

namespace IsArakiSmoothClass

theorem contDiff {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiSmoothClass s f fHat C) :
    ContDiff ℝ (⊤ : ℕ∞) f := h.1

theorem isArakiAdmissible {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiSmoothClass s f fHat C) :
    IsArakiAdmissible f fHat C := by obtain ⟨gHat, rfl, hg⟩ := h.2; simpa using hg 0

theorem one_le {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiSmoothClass s f fHat C) : 1 ≤ C :=
  h.isArakiAdmissible.one_le

theorem pos {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ} (h : IsArakiSmoothClass s f fHat C) : 0 < C :=
  h.isArakiAdmissible.pos

theorem mono_const {s : ℕ} {f fHat : ℝ → ℂ} {C C' : ℝ} (h : IsArakiSmoothClass s f fHat C)
    (hCC' : C ≤ C') : IsArakiSmoothClass s f fHat C' :=
  let ⟨hf, gHat, h0, hg⟩ := h; ⟨hf, gHat, h0, fun m ↦ (hg m).mono hCC'⟩

theorem anti_order {s₁ s₂ : ℕ} {f fHat : ℝ → ℂ} {C : ℝ} (hs : s₁ ≤ s₂)
    (h : IsArakiSmoothClass s₂ f fHat C) : IsArakiSmoothClass s₁ f fHat C :=
  let ⟨hf, gHat, h0, hg⟩ := h
  ⟨hf, fun m ↦ gHat (Fin.castLE (Nat.succ_le_succ hs) m), h0,
    fun m ↦ by simpa using hg (Fin.castLE (Nat.succ_le_succ hs) m)⟩

end IsArakiSmoothClass

section HilbertSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An unbounded operator `D` on `H` is $s$-summable (`IsResolventTraceClass D s`) if
`(D.resolvent I) ^ s` belongs to the trace-class ideal. -/
def IsResolventTraceClass (D : H →ₗ.[ℂ] H) (s : ℕ) : Prop :=
  (D.resolvent I) ^ s ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule

@[simp, grind =]
theorem isResolventTraceClass_iff (D : H →ₗ.[ℂ] H) (s : ℕ) :
    IsResolventTraceClass D s ↔ (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := (Iff.rfl)

/-- Equivalence between trace-class membership of `(i - D)^{-s}` and `(D - i)^{-s}`. -/
theorem isResolventTraceClass_iff_neg_pow (D : H →ₗ.[ℂ] H) (s : ℕ) :
    IsResolventTraceClass D s ↔ (-D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  have hneg : (-D.resolvent I) ^ s = ((-1 : ℂ) ^ s) • (D.resolvent I) ^ s := by
    rw [show -D.resolvent I = (-1 : ℂ) • D.resolvent I by simp, smul_pow]
  rw [isResolventTraceClass_iff, hneg]
  refine ⟨fun h ↦ Submodule.smul_mem _ _ h, fun h ↦ ?_⟩
  have h2 := Submodule.smul_mem _ ((-1 : ℂ) ^ s) h
  rwa [smul_smul, ← mul_pow, show (-1 : ℂ) * (-1 : ℂ) = 1 by ring, one_pow, one_smul] at h2

/-! ### 2. Normal resolvent Schatten factorization and $s = 0$ finite-dimensionality -/

/-- For a self-adjoint operator `D` and nonreal `z`, `D.resolvent z` is a normal operator. -/
theorem isStarNormal_resolvent (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) {z : ℂ} (hz : z.im ≠ 0) :
    IsStarNormal (D.resolvent z) := by
  rw [← spectralPVM_resolvent hD hz]; refine ⟨?_⟩
  change star ((D.spectralPVM hD).integral (BoundedBorelFunction.resolventSymbol z hz)) *
      (D.spectralPVM hD).integral (BoundedBorelFunction.resolventSymbol z hz) =
    (D.spectralPVM hD).integral (BoundedBorelFunction.resolventSymbol z hz) *
      star ((D.spectralPVM hD).integral (BoundedBorelFunction.resolventSymbol z hz))
  rw [← map_star, ← map_mul, ← map_mul]; congr 1; ext r; exact mul_comm _ _

private lemma norm_sq_apply_le_of_isStarNormal {T : H →L[ℂ] H} (hT : IsStarNormal T) (x : H) :
    ‖T x‖ ^ 2 ≤ ‖(T ^ 2) x‖ * ‖x‖ := by
  have hadj_norm (y : H) : ‖ContinuousLinearMap.adjoint T y‖ = ‖T y‖ := by
    have hcomm : ContinuousLinearMap.adjoint T * T = T * ContinuousLinearMap.adjoint T := by
      simpa [ContinuousLinearMap.star_eq_adjoint] using hT.star_comm_self.eq
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ContinuousLinearMap.adjoint_inner_left, ← mul_apply_eq_comp, ← hcomm,
      mul_apply_eq_comp, ContinuousLinearMap.adjoint_inner_right]
  calc ‖T x‖ ^ 2 = (⟪T x, T x⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) (T x)
    _ = (⟪ContinuousLinearMap.adjoint T (T x), x⟫_ℂ).re := by
        rw [ContinuousLinearMap.adjoint_inner_left]
    _ ≤ ‖⟪ContinuousLinearMap.adjoint T (T x), x⟫_ℂ‖ := Complex.re_le_norm _
    _ ≤ ‖ContinuousLinearMap.adjoint T (T x)‖ * ‖x‖ := norm_inner_le_norm _ _
    _ = ‖(T ^ 2) x‖ * ‖x‖ := by rw [hadj_norm (T x), sq, mul_apply_eq_comp]

private lemma norm_pow_two_pow_apply_le {B : H →L[ℂ] H} (hB : IsStarNormal B) :
    ∀ (k : ℕ) (x : H), ‖B x‖ ^ (2 ^ k) ≤ ‖(B ^ (2 ^ k)) x‖ * ‖x‖ ^ (2 ^ k - 1)
  | 0, x => by simp
  | k + 1, x => by
      have ih := norm_pow_two_pow_apply_le hB k x
      have hsq : ‖B x‖ ^ (2 ^ (k + 1)) ≤ ‖(B ^ (2 ^ k)) x‖ ^ 2 * (‖x‖ ^ (2 ^ k - 1)) ^ 2 := by
        rw [pow_succ, pow_mul]; exact (pow_le_pow_left₀ (by positivity) ih 2).trans_eq (mul_pow ..)
      have hB2 : IsStarNormal (B ^ (2 ^ k)) :=
        ⟨by rw [star_pow]; exact Commute.pow_pow hB.star_comm_self _ _⟩
      have hstep := norm_sq_apply_le_of_isStarNormal hB2 x
      rw [← pow_mul, ← pow_succ] at hstep
      have hexp : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
        have := Nat.one_le_two_pow (n := k); rw [pow_succ]; omega
      exact (hsq.trans (mul_le_mul_of_nonneg_right hstep (sq_nonneg _))).trans_eq
        (by rw [← pow_mul, mul_assoc, mul_comm ‖x‖, ← pow_succ, hexp])

private lemma singularValue_pow_two_pow_le {B : H →L[ℂ] H} (hB : IsStarNormal B) (k n : ℕ) :
    (B.singularValue n) ^ (2 ^ k) ≤ (B ^ (2 ^ k)).singularValue n := by
  have : Nonempty {V : Submodule ℂ H // Module.rank ℂ V ≤ n} := ⟨⟨⊥, by simp⟩⟩
  rw [(B ^ (2 ^ k)).singularValue_eq_iInf_nnnorm_comp_orthogonal n]; refine le_ciInf fun V ↦ ?_
  have hm_pos : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  set M : ℝ := ‖(B ^ (2 ^ k)) ∘L V.valᗮ.subtypeL‖
  set c : ℝ := M ^ ((2 ^ k : ℕ) : ℝ)⁻¹
  have hc_pow : c ^ (2 ^ k) = M := by
    rw [← Real.rpow_natCast c (2 ^ k), ← Real.rpow_mul (norm_nonneg _),
      inv_mul_cancel₀ hm_pos.ne', Real.rpow_one]
  have hnorm_le : ‖B ∘L V.valᗮ.subtypeL‖ ≤ c := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.rpow_nonneg (norm_nonneg _) _) fun y ↦ ?_
    refine le_of_pow_le_pow_left₀ (pow_ne_zero k two_ne_zero)
      (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg y)) ?_
    rw [mul_pow, hc_pow]
    calc ‖(B ∘L V.valᗮ.subtypeL) y‖ ^ (2 ^ k)
        ≤ ‖(B ^ (2 ^ k)) (y : H)‖ * ‖y‖ ^ (2 ^ k - 1) := by
          simpa [Submodule.norm_coe] using norm_pow_two_pow_apply_le hB k (y : H)
      _ ≤ (M * ‖y‖) * ‖y‖ ^ (2 ^ k - 1) :=
          mul_le_mul_of_nonneg_right (((B ^ (2 ^ k)) ∘L V.valᗮ.subtypeL).le_opNorm y)
            (by positivity)
      _ = M * ‖y‖ ^ (2 ^ k) := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel Nat.one_le_two_pow]
  have hpow : ((B.singularValue n : ℝ)) ^ (2 ^ k) ≤ M :=
    (pow_le_pow_left₀ (NNReal.coe_nonneg _)
      ((NNReal.coe_le_coe.mpr (B.singularValue_le_nnnorm_comp_orthogonal V.property)).trans
        hnorm_le)
      (2 ^ k)).trans_eq hc_pow
  exact_mod_cast hpow

private lemma isCompactOperator_of_pow_mem_traceClass {B : H →L[ℂ] H} (hB : IsStarNormal B) {s : ℕ}
    (hBs : B ^ s ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    IsCompactOperator B := by
  have hpow_eq : B ^ (2 ^ s) = (B ^ s) ∘L (B ^ (2 ^ s - s)) := by
    change B ^ (2 ^ s) = B ^ s * B ^ (2 ^ s - s)
    rw [← pow_add, Nat.add_sub_of_le Nat.lt_two_pow_self.le]
  have hmem2 := hpow_eq ▸ OperatorIdealFamily.comp_right_mem_finiteSubmodule hBs (B ^ (2 ^ s - s))
  have htend2 : Tendsto (fun n ↦ ((B ^ (2 ^ s)).singularValue n : ℝ)) atTop (𝓝 0) :=
    NNReal.tendsto_coe.mpr (NNReal.tendsto_atTop_zero_of_summable
      ((OperatorIdealFamily.mem_finiteSubmodule_traceClass_iff _).mp hmem2))
  have hm_pos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ)⁻¹ := by positivity
  have htend_rpow :
      Tendsto (fun n ↦ (((B ^ (2 ^ s)).singularValue n : ℝ)) ^ (((2 ^ s : ℕ) : ℝ)⁻¹))
        atTop (𝓝 0) := by
    change Tendsto ((fun x : ℝ ↦ x ^ (((2 ^ s : ℕ) : ℝ)⁻¹)) ∘
      fun n ↦ ((B ^ (2 ^ s)).singularValue n : ℝ)) atTop (𝓝 0)
    simpa [Real.zero_rpow hm_pos.ne'] using
      (Real.continuous_rpow_const hm_pos.le).continuousAt.tendsto.comp htend2
  refine ContinuousLinearMap.isCompactOperator_of_tendsto_singularValue (NNReal.tendsto_coe.mp ?_)
  exact squeeze_zero (fun _ ↦ NNReal.coe_nonneg _) (fun n ↦ by
    have h1 := Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast singularValue_pow_two_pow_le hB s n :
        ((B.singularValue n : ℝ)) ^ (2 ^ s) ≤ (B ^ (2 ^ s)).singularValue n) hm_pos.le
    rwa [← Real.rpow_natCast, ← Real.rpow_mul (NNReal.coe_nonneg _),
      mul_inv_cancel₀ (by positivity), Real.rpow_one] at h1) htend_rpow

end HilbertSpace

private lemma decreasingRearrangement_pow {ι : Type*} {r : ι → ℝ} (hr0 : ∀ i, 0 ≤ r i)
    (hr : BddAbove (Set.range r)) {s : ℕ} (hs : 1 ≤ s) (n : ℕ) :
    decreasingRearrangement (fun i ↦ r i ^ s) n = (decreasingRearrangement r n) ^ s := by
  set c := decreasingRearrangement r n
  have hc0 : 0 ≤ c := decreasingRearrangement_nonneg n
  have ⟨M, hM⟩ := hr
  have hr_pow : BddAbove (Set.range fun i ↦ r i ^ s) := ⟨(max 0 M) ^ s, by
    rintro _ ⟨i, rfl⟩
    exact pow_le_pow_left₀ (hr0 i) ((hM (mem_range_self i)).trans (le_max_right _ _)) s⟩
  refine le_antisymm ?_ ?_
  · have hfin := finite_setOf_decreasingRearrangement_lt hr n
    exact decreasingRearrangement_le_of_card_le (pow_nonneg hc0 s) (s := hfin.toFinset)
      (card_le_of_forall_decreasingRearrangement_lt hr fun _ hi ↦ by simpa using hi)
      fun i hi ↦ pow_le_pow_left₀ (hr0 i) (le_of_not_gt fun hlt ↦ hi (hfin.mem_toFinset.mpr hlt)) s
  · rcases eq_or_lt_of_le hc0 with hc_eq | hc_pos
    · rw [← hc_eq, zero_pow (by omega)]; exact decreasingRearrangement_nonneg n
    · refine le_of_tendsto (x := atTop)
        (f := fun k : ℕ ↦ (max (0 : ℝ) (c - 1 / ((k : ℝ) + 1))) ^ s) ?_
        (Eventually.of_forall fun k ↦ ?_)
      · have ht0 : Tendsto (fun k : ℕ ↦ c - 1 / ((k : ℝ) + 1)) atTop (𝓝 (c - 0)) :=
          tendsto_const_nhds.sub tendsto_one_div_add_atTop_nhds_zero_nat
        rw [sub_zero] at ht0
        have ht1 := tendsto_const_nhds (x := (0 : ℝ)).max ht0
        rw [max_eq_right hc0] at ht1; exact ht1.pow s
      · set a : ℝ := max 0 (c - 1 / ((k : ℝ) + 1))
        have ha0 : 0 ≤ a := le_max_left _ _
        obtain ⟨u, hu_card, hua⟩ := (lt_decreasingRearrangement_iff hr ha0 n).mp
          (max_lt hc_pos (sub_lt_self c (by positivity)))
        exact le_decreasingRearrangement hr_pow hu_card fun i hi ↦
          pow_le_pow_left₀ ha0 (hua i hi).le s

section SchattenMain

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Spectral singular-value power identity for normal operators with a trace-class power. -/
theorem singularValue_pow_of_isStarNormal {B : H →L[ℂ] H} (hB : IsStarNormal B) {s : ℕ} (hs : 1 ≤ s)
    (hBs : B ^ s ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (n : ℕ) : (B ^ s).singularValue n = (B.singularValue n) ^ s := by
  obtain ⟨s₀, b, nu, hb_coe, heig⟩ := hB.exists_hilbertBasis_forall_hasEigenvector
    (isCompactOperator_of_pow_mem_traceClass hB hBs)
  have hB_apply (i : s₀) : B (b i) = nu i • b i := by
    rw [congrFun hb_coe i]; exact (heig i).apply_eq_smul
  have hBm_apply : ∀ (m : ℕ) (i : s₀), (B ^ m) (b i) = (nu i ^ m) • b i := fun m ↦ by
    induction m with
    | zero => intro i; simp
    | succ m ih => intro i; rw [pow_succ', mul_apply_eq_comp, ih i, B.map_smul, hB_apply i,
        smul_smul, ← pow_succ]
  have horth_B : Pairwise fun i j : s₀ ↦ ⟪B (b i), B (b j)⟫_ℂ = 0 := fun i j hij ↦ by
    change ⟪B (b i), B (b j)⟫_ℂ = 0
    rw [hB_apply i, hB_apply j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij,
      mul_zero, mul_zero]
  have horth_Bs : Pairwise fun i j : s₀ ↦ ⟪(B ^ s) (b i), (B ^ s) (b j)⟫_ℂ = 0 := fun i j hij ↦ by
    change ⟪(B ^ s) (b i), (B ^ s) (b j)⟫_ℂ = 0
    rw [hBm_apply s i, hBm_apply s j, inner_smul_left, inner_smul_right, b.orthonormal.2 hij,
      mul_zero, mul_zero]
  have hnorm_B (i : s₀) : ‖B (b i)‖ = ‖nu i‖ := by
    rw [hB_apply i, norm_smul, b.orthonormal.1, mul_one]
  have hnorm_Bs (i : s₀) : ‖(B ^ s) (b i)‖ = ‖nu i‖ ^ s := by
    rw [hBm_apply s i, norm_smul, norm_pow, b.orthonormal.1, mul_one]
  have hbdd : BddAbove (Set.range fun i : s₀ ↦ ‖nu i‖) := ⟨‖B‖, by
    rintro _ ⟨i, rfl⟩; change ‖nu i‖ ≤ ‖B‖
    rw [← hnorm_B i]; simpa [b.orthonormal.1 i] using B.le_opNorm (b i)⟩
  ext; rw [NNReal.coe_pow, b.singularValue_eq_decreasingRearrangement horth_Bs n,
    b.singularValue_eq_decreasingRearrangement horth_B n]
  simp_rw [hnorm_Bs, hnorm_B]; exact decreasingRearrangement_pow (fun _ ↦ norm_nonneg _) hbdd hs n

/-- Normal Schatten root membership: if `B` is normal, `1 ≤ s`, and `B ^ s` is trace-class, then
`B` belongs to `S_s(H)` with `‖B‖_{S_s}^s = ‖B ^ s‖₁`. -/
theorem mem_schatten_of_pow_mem_traceClass {B : H →L[ℂ] H} (hB : IsStarNormal B) {s : ℕ}
    (hs : 1 ≤ s)
    (hBs : B ^ s ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    B ∈ ((OperatorIdealFamily.schatten ℂ (s : ℝ) (Nat.one_le_cast.mpr hs)).operatorGauge
          H H).finiteSubmodule ∧
      ((OperatorIdealFamily.schatten ℂ (s : ℝ) (Nat.one_le_cast.mpr hs)).gauge B) ^ s =
        (OperatorIdealFamily.traceClass ℂ).gauge (B ^ s) := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  have hgauge : ((OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).gauge B) ^ s =
      (OperatorIdealFamily.traceClass ℂ).gauge (B ^ s) := by
    rw [OperatorIdealFamily.gauge_schatten, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      one_div_mul_cancel hs0, ENNReal.rpow_one, OperatorIdealFamily.gauge_traceClass,
      ContinuousLinearMap.nuclearENorm_def]
    exact tsum_congr fun n ↦ by
      rw [singularValue_pow_of_isStarNormal hB hs hBs n, ENNReal.coe_pow, ENNReal.rpow_natCast]
  refine ⟨?_, hgauge⟩
  rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply]
  have hlt : ((OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).gauge B) ^ s < ∞ := by
    rwa [hgauge, ← OperatorIdealFamily.operatorGauge_apply, ← OperatorGauge.mem_finiteSubmodule]
  by_contra htop; rw [not_lt, top_le_iff] at htop; rw [htop, ENNReal.top_pow (by omega)] at hlt
  exact lt_irrefl _ hlt

private lemma schatten_gauge_listProd_le {s : ℕ} (hs : 1 ≤ s) :
    ∀ {r : ℕ} (hr1 : 1 ≤ r) (hrs : r ≤ s) (F : Fin r → H →L[ℂ] H),
      (OperatorIdealFamily.schatten ℂ ((s : ℝ) / (r : ℝ))
        ((one_le_div (by positivity)).mpr (by exact_mod_cast hrs))).gauge (List.ofFn F).prod ≤
        ∏ j : Fin r,
          (OperatorIdealFamily.schatten ℂ (s : ℝ) (Nat.one_le_cast.mpr hs)).gauge (F j)
  | 0, hr1, _, _ => absurd hr1 (by omega)
  | 1, _, _, F => by
      have hprod : (List.ofFn F).prod = F 0 := by simp [List.ofFn_succ]
      rw [hprod, Fin.prod_univ_one]; simp [OperatorIdealFamily.gauge_schatten]
  | r + 2, _, hrs, F => by
      have hsR : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
      have hq : (1 : ℝ) ≤ (s : ℝ) / ((r + 1 : ℕ) : ℝ) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast (by omega : r + 1 ≤ s))
      have hrout : (1 : ℝ) ≤ (s : ℝ) / ((r + 2 : ℕ) : ℝ) :=
        (one_le_div (by positivity)).mpr (by exact_mod_cast hrs)
      have hpqr : 1 / ((s : ℝ) / ((r + 2 : ℕ) : ℝ)) =
          1 / (s : ℝ) + 1 / ((s : ℝ) / ((r + 1 : ℕ) : ℝ)) := by
        have hs0 : (s : ℝ) ≠ 0 := by positivity
        field_simp [hs0]; push_cast; ring
      have hcons : (List.ofFn F).prod = F 0 ∘L (List.ofFn (fun j : Fin (r + 1) ↦ F j.succ)).prod :=
        by rw [List.ofFn_succ, List.prod_cons]; rfl
      rw [hcons, Fin.prod_univ_succ]
      refine (OperatorIdealFamily.gauge_schatten_comp_le hsR hq hrout hpqr _ _).trans ?_
      gcongr; exact schatten_gauge_listProd_le hs (by omega) (by omega) _

/-- Noncommutative $s$-fold Schatten--H\"older factorization bound. -/
theorem nuclearENorm_listProd_comp_le_of_pow_mem_traceClass {B : H →L[ℂ] H} (hB : IsStarNormal B)
    {s : ℕ} (hs : 1 ≤ s)
    (hBs : B ^ s ∈ ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    (A : Fin s → H →L[ℂ] H) :
    ((List.ofFn (fun j : Fin s ↦ B ∘L A j)).prod).nuclearENorm ≤
      (B ^ s).nuclearENorm * ∏ j : Fin s, ‖A j‖ₑ := by
  have hsR : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
  have hs0 : (s : ℝ) ≠ 0 := by positivity
  obtain ⟨_, hgauge_pow⟩ := mem_schatten_of_pow_mem_traceClass hB hs hBs
  have h1 := schatten_gauge_listProd_le hs hs le_rfl (fun j : Fin s ↦ B ∘L A j)
  rw [OperatorIdealFamily.gauge_schatten, div_self hs0, div_one, ENNReal.rpow_one] at h1
  simp only [ENNReal.rpow_one, ← ContinuousLinearMap.nuclearENorm_def] at h1
  refine h1.trans ?_
  calc (∏ j : Fin s, (OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).gauge (B ∘L A j))
      ≤ ∏ j : Fin s, ((OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).gauge B * ‖A j‖ₑ) :=
        Finset.prod_le_prod fun j _ ↦
          (OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).gauge_comp_right_le B (A j)
    _ = ((OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).gauge B) ^ s * ∏ j : Fin s, ‖A j‖ₑ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
    _ = (B ^ s).nuclearENorm * ∏ j : Fin s, ‖A j‖ₑ := by
        rw [hgauge_pow, OperatorIdealFamily.gauge_traceClass]

/-- When `s = 0`, `1 ∈ traceClass` forces `FiniteDimensional ℂ H` with bound `finrank * ‖T‖`. -/
theorem finiteDimensional_of_one_mem_traceClass
    (h1 : (1 : H →L[ℂ] H) ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    FiniteDimensional ℂ H ∧
      ∀ T : H →L[ℂ] H, T.nuclearENorm ≤ (Module.finrank ℂ H : ℝ≥0∞) * ‖T‖ₑ := by
  have hfin : FiniteDimensional ℂ H := by
    by_contra hinf
    rw [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.operatorGauge_apply,
      OperatorIdealFamily.gauge_traceClass] at h1
    exact h1.ne (ContinuousLinearMap.nuclearENorm_id_eq_top hinf)
  refine ⟨hfin, fun T ↦ ?_⟩
  rw [ContinuousLinearMap.nuclearENorm_def,
    tsum_eq_sum (s := Finset.range (Module.finrank ℂ H)) fun n hn ↦ by
      have hrk : Module.rank ℂ H ≤ n := by
        rw [← Module.finrank_eq_rank]; exact_mod_cast (by simpa using hn : Module.finrank ℂ H ≤ n)
      simp [T.singularValue_eq_zero_of_rank_domain_le hrk]]
  calc ∑ n ∈ Finset.range (Module.finrank ℂ H), (T.singularValue n : ℝ≥0∞)
      ≤ ∑ _n ∈ Finset.range (Module.finrank ℂ H), ‖T‖ₑ := Finset.sum_le_sum fun n _ ↦ by
          rw [eNorm_eq_nnNorm]; exact ENNReal.coe_le_coe.mpr (T.singularValue_le_nnnorm n)
    _ = (Module.finrank ℂ H : ℝ≥0∞) * ‖T‖ₑ := by simp

end SchattenMain

/-! ### 3. $L^1$ Fourier uniqueness and resolvent factorization of `arakiFuncCalc` -/

private lemma ae_eq_zero_of_integrable_of_fourier_eq_zero {h : ℝ → ℂ} (hh : Integrable h)
    (hfour : ∀ x : ℝ, (∫ ξ : ℝ, h ξ * Complex.exp (I * (ξ : ℂ) * (x : ℂ))) = 0) :
    h =ᵐ[volume] 0 := by
  have hFh : 𝓕 h = 0 := by
    ext y; rw [Pi.zero_apply, Real.fourier_eq',
      show (fun v : ℝ ↦ Complex.exp (↑(-2 * Real.pi * inner ℝ v y) * I) • h v) =
        fun v : ℝ ↦ h v * Complex.exp (I * (v : ℂ) * ((-2 * Real.pi * y : ℝ) : ℂ)) by
          ext v; simp only [RCLike.inner_apply, conj_trivial, smul_eq_mul]
          rw [mul_comm (h v)]; congr 2; push_cast; ring]
    exact hfour (-2 * Real.pi * y)
  refine ae_eq_zero_of_integral_contDiff_smul_eq_zero hh.locallyIntegrable fun φ hφ_sm hφ_supp ↦ ?_
  let Φ : SchwartzMap ℝ ℂ := (hφ_supp.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ_sm)
  let ψ : SchwartzMap ℝ ℂ := 𝓕⁻ Φ
  have h𝓕ψ : 𝓕 (ψ : ℝ → ℂ) = ⇑Φ := by
    rw [← SchwartzMap.fourier_coe]
    exact congrArg DFunLike.coe (FourierTransform.fourier_fourierInv_eq Φ)
  have hflip : (innerₗ ℝ).flip = innerₗ ℝ :=
    LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ by simp [mul_comm]
  have hcont_inner : Continuous (fun p : ℝ × ℝ ↦ (innerₗ ℝ) p.1 p.2) := continuous_inner
  have hpair := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ)
    Real.continuous_fourierChar hcont_inner (ψ.integrable (μ := volume)) hh
  rw [hflip] at hpair
  calc (∫ ξ : ℝ, φ ξ • h ξ) = ∫ ξ : ℝ, 𝓕 (ψ : ℝ → ℂ) ξ • h ξ := by
        rw [h𝓕ψ]
        exact integral_congr_ae (Eventually.of_forall fun ξ ↦ rfl)
    _ = ∫ x : ℝ, (ψ : ℝ → ℂ) x • 𝓕 h x := hpair
    _ = 0 := by simp [hFh]

private lemma integral_Ioi_shift_fubini {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {Ψ : ℝ × ℝ → V}
    (hΨ : Integrable (fun q : ℝ × ℝ ↦ Ψ (q.1, q.2 - q.1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume)) :
    Integrable (fun η : ℝ ↦ ∫ τ in Set.Ioi (0 : ℝ), Ψ (τ, η)) volume ∧
      (∀ᵐ η : ℝ ∂volume, Integrable (fun τ : ℝ ↦ Ψ (τ, η)) (volume.restrict (Set.Ioi (0 : ℝ)))) ∧
      (∫ η : ℝ, ∫ τ in Set.Ioi (0 : ℝ), Ψ (τ, η)) =
        ∫ ξ : ℝ, ∫ τ in Set.Ioi (0 : ℝ), Ψ (τ, ξ - τ) := by
  let shear : ℝ × ℝ ≃ᵐ ℝ × ℝ :=
    { toFun := fun p ↦ (p.1, p.2 - p.1), invFun := fun q ↦ (q.1, q.2 + q.1)
      left_inv := fun ⟨_, _⟩ ↦ by simp, right_inv := fun ⟨_, _⟩ ↦ by simp
      measurable_toFun := measurable_fst.prodMk (measurable_snd.sub measurable_fst)
      measurable_invFun := measurable_fst.prodMk (measurable_snd.add measurable_fst) }
  have hmp : MeasurePreserving shear volume volume :=
    (MeasurePreserving.id volume).skew_product (measurable_snd.sub measurable_fst)
      (Eventually.of_forall fun τ ↦ (measurePreserving_sub_right volume τ).map_eq)
  set S : Set (ℝ × ℝ) := Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)
  have hpre : shear ⁻¹' S = S := by ext ⟨τ, ξ⟩; simp [S, shear]
  have hmeas_eq : (volume.restrict (Set.Ioi (0 : ℝ))).prod volume = volume.restrict S := by
    change (volume.restrict (Set.Ioi (0 : ℝ))).prod volume =
      (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ Set.univ)
    rw [← Measure.prod_restrict, Measure.restrict_univ]
  have hΨ_on_shear : IntegrableOn (Ψ ∘ shear) S volume := by rw [IntegrableOn, ← hmeas_eq]; exact hΨ
  have hΨ_on : IntegrableOn Ψ S volume := by
    have hiff := hmp.integrableOn_comp_preimage shear.measurableEmbedding (f := Ψ) (s := S)
    rw [hpre] at hiff; exact hiff.mp hΨ_on_shear
  have hΨ_prod : Integrable Ψ ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by rwa [hmeas_eq]
  refine ⟨hΨ_prod.integral_prod_right, hΨ_prod.prod_left_ae, ?_⟩
  have hset_eq : (∫ p in S, Ψ p) = ∫ q in S, (Ψ ∘ shear) q := by
    have h1 := hmp.setIntegral_preimage_emb shear.measurableEmbedding Ψ S
    rw [hpre] at h1; exact h1.symm
  have hlhs : (∫ p in S, Ψ p) = ∫ η : ℝ, ∫ τ in Set.Ioi (0 : ℝ), Ψ (τ, η) := by
    change (∫ p in Set.Ioi (0 : ℝ) ×ˢ Set.univ, Ψ p ∂(volume.prod volume)) = _
    rw [setIntegral_prod _ hΨ_on]; simp_rw [setIntegral_univ]; exact integral_integral_swap hΨ_prod
  have hrhs : (∫ q in S, (Ψ ∘ shear) q) = ∫ ξ : ℝ, ∫ τ in Set.Ioi (0 : ℝ), Ψ (τ, ξ - τ) := by
    change (∫ q in Set.Ioi (0 : ℝ) ×ˢ Set.univ, (Ψ ∘ shear) q ∂(volume.prod volume)) = _
    rw [setIntegral_prod _ hΨ_on_shear]; simp_rw [setIntegral_univ]; exact integral_integral_swap hΨ
  exact hlhs.symm.trans (hset_eq.trans hrhs)

private lemma fourier_weight_resolvent_step_ae {h₀ g₀ g₁ : ℝ → ℂ} {C : ℝ}
    (hg₀ : IsArakiAdmissible h₀ g₀ C)
    (hg₁ : IsArakiAdmissible (fun x : ℝ ↦ h₀ x * ((x : ℂ) - I)) g₁ C) :
    (g₀ =ᵐ[volume] fun η : ℝ ↦ I * ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-τ) : ℂ) * g₁ (η + τ)) ∧
      (∀ᵐ η : ℝ ∂volume, Integrable (fun τ : ℝ ↦ (Real.exp (-τ) : ℂ) * g₁ (η + τ))
        (volume.restrict (Set.Ioi 0))) := by
  set gTilde : ℝ → ℂ := fun η ↦ I * ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-τ) : ℂ) * g₁ (η + τ)
  have hexp_int : Integrable (fun τ : ℝ ↦ (Real.exp (-τ) : ℂ)) (volume.restrict (Set.Ioi 0)) :=
    Complex.ofRealCLM.integrable_comp (integrableOn_exp_neg_Ioi 0)
  have hΨ0 : Integrable (fun q : ℝ × ℝ ↦ (Real.exp (-q.1) : ℂ) * g₁ (q.2 - q.1 + q.1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    simpa [sub_add_cancel] using Integrable.mul_prod hexp_int hg₁.integrable_fHat
  have hfub0 := integral_Ioi_shift_fubini
    (Ψ := fun p : ℝ × ℝ ↦ (Real.exp (-p.1) : ℂ) * g₁ (p.2 + p.1)) hΨ0
  have hgTilde_int : Integrable gTilde volume := hfub0.1.const_mul I
  refine ⟨?_, hfub0.2.1⟩
  suffices hae : (fun η ↦ g₀ η - gTilde η) =ᵐ[volume] 0 by
    filter_upwards [hae] with η hη; exact sub_eq_zero.mp hη
  refine ae_eq_zero_of_integrable_of_fourier_eq_zero
    (hg₀.integrable_fHat.sub hgTilde_int) fun x ↦ ?_
  have hc_exp : Continuous fun η : ℝ ↦ Complex.exp (I * (η : ℂ) * (x : ℂ)) := by fun_prop
  have hint_exp (w : ℝ → ℂ) (hw : Integrable w) :
      Integrable (fun η : ℝ ↦ w η * Complex.exp (I * (η : ℂ) * (x : ℂ))) :=
    Integrable.mono' hw.norm (hw.aestronglyMeasurable.mul hc_exp.aestronglyMeasurable)
      (Eventually.of_forall fun η ↦ by
        rw [norm_mul, show I * (η : ℂ) * (x : ℂ) = ((η * x : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  simp_rw [sub_mul]
  rw [integral_sub (hint_exp g₀ hg₀.integrable_fHat) (hint_exp gTilde hgTilde_int), sub_eq_zero,
    ← hg₀.fourier_eq x]
  let Ψx : ℝ × ℝ → ℂ := fun p ↦
    I * ((Real.exp (-p.1) : ℂ) * g₁ (p.2 + p.1)) * Complex.exp (I * (p.2 : ℂ) * (x : ℂ))
  let f₁ : ℝ → ℂ := fun τ ↦ I * (Real.exp (-τ) : ℂ) * Complex.exp (-I * (τ : ℂ) * (x : ℂ))
  let f₂ : ℝ → ℂ := fun ξ ↦ g₁ ξ * Complex.exp (I * (ξ : ℂ) * (x : ℂ))
  have hΨx_shear : (fun q : ℝ × ℝ ↦ Ψx (q.1, q.2 - q.1)) = fun q ↦ f₁ q.1 * f₂ q.2 := by
    ext ⟨τ, ξ⟩; dsimp only [Ψx, f₁, f₂]
    rw [sub_add_cancel, show I * ((ξ - τ : ℝ) : ℂ) * (x : ℂ) =
      (-I * (τ : ℂ) * (x : ℂ)) + (I * (ξ : ℂ) * (x : ℂ)) by push_cast; ring, Complex.exp_add]; ring
  have hf₁_int : Integrable f₁ (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Integrable.mono' (integrableOn_exp_neg_Ioi 0)
      (Continuous.aestronglyMeasurable (by dsimp [f₁]; fun_prop)).restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ _
    dsimp only [f₁]; rw [norm_mul, norm_mul, norm_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _),
      show -I * (τ : ℂ) * (x : ℂ) = ((-τ * x : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hΨx_int : Integrable (fun q : ℝ × ℝ ↦ Ψx (q.1, q.2 - q.1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    rw [hΨx_shear]; exact Integrable.mul_prod hf₁_int (hint_exp g₁ hg₁.integrable_fHat)
  have hlhs_x : (∫ η : ℝ, gTilde η * Complex.exp (I * (η : ℂ) * (x : ℂ))) =
      ∫ η : ℝ, ∫ τ in Set.Ioi (0 : ℝ), Ψx (τ, η) :=
    integral_congr_ae (Eventually.of_forall fun η ↦ by
      dsimp only [gTilde, Ψx]; rw [← integral_const_mul, ← integral_mul_const])
  rw [hlhs_x, (integral_Ioi_shift_fubini hΨx_int).2.2]
  have hpt_x (ξ : ℝ) : (∫ τ in Set.Ioi (0 : ℝ), Ψx (τ, ξ - τ)) =
      f₂ ξ * (I * ∫ τ in Set.Ioi (0 : ℝ), Complex.exp ((-1 - I * (x : ℂ)) * (τ : ℂ))) := by
    have h1 (τ : ℝ) : Ψx (τ, ξ - τ) =
        f₂ ξ * (I * Complex.exp ((-1 - I * (x : ℂ)) * (τ : ℂ))) := by
      have hs := congrFun hΨx_shear (τ, ξ); dsimp only [f₁] at hs
      rw [hs, mul_comm (I * _ * _) (f₂ ξ)]; congr 1
      rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]; congr 2; push_cast; ring
    simp_rw [h1, integral_const_mul]
  simp_rw [hpt_x]
  have hd1 : -1 - I * (x : ℂ) ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp at this
  have hd2 : (x : ℂ) - I ≠ 0 := fun h0 ↦ by have := congrArg Complex.im h0; simp at this
  have hlap_x : I * (∫ τ in Set.Ioi (0 : ℝ), Complex.exp ((-1 - I * (x : ℂ)) * (τ : ℂ))) =
      ((x : ℂ) - I)⁻¹ := by
    rw [integral_exp_mul_complex_Ioi (by simp : (-1 - I * (x : ℂ)).re < 0) 0]
    simp only [ofReal_zero, mul_zero, Complex.exp_zero]
    field_simp [hd1, hd2]; linear_combination (1 : ℂ) * Complex.I_sq
  rw [hlap_x, integral_mul_const, ← hg₁.fourier_eq x]
  exact (mul_inv_cancel_right₀ hd2 (h₀ x)).symm

section ResolventFactorization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Single-step resolvent factorization of `LinearPMap.arakiFuncCalc`. -/
theorem arakiFuncCalc_step_resolvent {h₀ g₀ g₁ : ℝ → ℂ} {C : ℝ}
    (hg₀ : IsArakiAdmissible h₀ g₀ C)
    (hg₁ : IsArakiAdmissible (fun x : ℝ ↦ h₀ x * ((x : ℂ) - I)) g₁ C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    arakiFuncCalc D hD R g₀ t =
      -(arakiFuncCalc D hD R g₁ t).comp
        ((D.resolvent I).comp (Ring.inverse (1 - (t : ℂ) • (R.comp (D.resolvent I))))) := by
  have hC1 : 1 ≤ C := hg₀.one_le
  have htR : |t| * ‖R‖ < 1 := by
    calc |t| * ‖R‖ = |t| * 1 * ‖R‖ := by ring
      _ ≤ |t| * C * ‖R‖ := by gcongr
      _ < 1 := ht
  set gTilde : ℝ → ℂ := fun η ↦ I * ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-τ) : ℂ) * g₁ (η + τ)
  obtain ⟨hae, hK_ae⟩ := fourier_weight_resolvent_step_ae hg₀ hg₁
  rw [arakiFuncCalc_congr_ae D hD R hae t]
  have hmeas_tilde : AEStronglyMeasurable gTilde volume := hg₀.aestronglyMeasurable.congr hae
  have hαC : (|t| * ‖R‖) * C < 1 := by linarith
  have hexp_tilde : Integrable (fun η : ℝ ↦ ‖gTilde η‖ * Real.exp (|t| * ‖R‖ * |η|)) :=
    (hg₀.integrable_mul_exp (α := |t| * ‖R‖) (by positivity) hαC).1.congr
      (hae.mono fun η hη ↦ by dsimp only [gTilde] at hη ⊢; rw [hη])
  ext x; rw [arakiFuncCalc_def_of_integrable D hD R hmeas_tilde hexp_tilde x]
  have hdamp {τ : ℝ} (hτ : 0 < τ) :
      Real.exp (-τ) * ‖arakiExpansional D hD R t (-τ) x‖ ≤
        Real.exp (-(1 - |t| * ‖R‖) * τ) * ‖x‖ := by
    calc Real.exp (-τ) * ‖arakiExpansional D hD R t (-τ) x‖
        ≤ Real.exp (-τ) * (Real.exp (|t| * |-τ| * ‖R‖) * ‖x‖) :=
          mul_le_mul_of_nonneg_left (((arakiExpansional D hD R t (-τ)).le_opNorm x).trans
            (mul_le_mul_of_nonneg_right (norm_arakiExpansional_le D hD R t (-τ)) (norm_nonneg x)))
            (Real.exp_nonneg _)
      _ = Real.exp (-(1 - |t| * ‖R‖) * τ) * ‖x‖ := by
          rw [abs_neg, abs_of_pos hτ, ← mul_assoc, ← Real.exp_add]; congr 2; ring
  let Ψ : ℝ × ℝ → H := fun p ↦
    (I * ((Real.exp (-p.1) : ℂ) * g₁ (p.2 + p.1))) • arakiExpansional D hD R t p.2 x
  have hΨ_shear (q : ℝ × ℝ) : Ψ (q.1, q.2 - q.1) =
      g₁ q.2 • arakiExpansional D hD R t q.2
        (I • (Real.exp (-q.1) • arakiExpansional D hD R t (-q.1) x)) := by
    rcases q with ⟨τ, ξ⟩; dsimp only [Ψ]
    rw [sub_add_cancel, show ξ - τ = ξ + -τ by ring, arakiExpansional_add D hD R t ξ (-τ),
      ContinuousLinearMap.comp_apply, (D.arakiExpansional hD R t ξ).map_smul I,
      (D.arakiExpansional hD R t ξ).map_smul_of_tower (Real.exp (-τ)),
      ← Complex.coe_smul, smul_smul, smul_smul]; congr 1; ring
  have hmaj₁ : Integrable (fun τ : ℝ ↦ Real.exp (-(1 - |t| * ‖R‖) * τ) * ‖x‖)
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(1 - |t| * ‖R‖) < 0) 0).mul_const ‖x‖
  have hΨ_int : Integrable (fun q : ℝ × ℝ ↦ Ψ (q.1, q.2 - q.1))
      ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
    have hmaj₂ := (hg₁.integrable_mul_exp (α := |t| * ‖R‖) (by positivity) hαC).1
    have hmeas_q : AEStronglyMeasurable (fun q : ℝ × ℝ ↦ Ψ (q.1, q.2 - q.1))
        ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hrew : (fun q : ℝ × ℝ ↦ Ψ (q.1, q.2 - q.1)) =
          fun q ↦ g₁ q.2 • (I • (Real.exp (-q.1) • arakiExpansional D hD R t (q.2 - q.1) x)) := by
        ext ⟨τ, ξ⟩; rw [hΨ_shear (τ, ξ), show ξ - τ = ξ + -τ by ring,
          arakiExpansional_add D hD R t ξ (-τ), ContinuousLinearMap.comp_apply,
          (D.arakiExpansional hD R t ξ).map_smul I,
          (D.arakiExpansional hD R t ξ).map_smul_of_tower (Real.exp (-τ))]
      rw [hrew]; exact hg₁.aestronglyMeasurable.comp_snd.smul
        (continuous_const.smul ((Real.continuous_exp.comp continuous_fst.neg).smul
          ((continuous_arakiExpansional_apply D hD R t x).comp
            (continuous_snd.sub continuous_fst)))).aestronglyMeasurable
    have hmeas_eq : (volume.restrict (Set.Ioi (0 : ℝ))).prod volume =
        volume.restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ)) := by
      change (volume.restrict (Set.Ioi (0 : ℝ))).prod volume =
        (volume.prod volume).restrict (Set.Ioi (0 : ℝ) ×ˢ (Set.univ : Set ℝ))
      rw [← Measure.prod_restrict, Measure.restrict_univ]
    refine Integrable.mono' (Integrable.mul_prod hmaj₁ hmaj₂) hmeas_q ?_; rw [hmeas_eq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioi.prod MeasurableSet.univ)]
      with ⟨τ, ξ⟩ ⟨hτ, _⟩
    rw [hΨ_shear (τ, ξ), norm_smul]
    have h1 := (arakiExpansional D hD R t ξ).le_opNorm
      (I • (Real.exp (-τ) • arakiExpansional D hD R t (-τ) x))
    have h2 : ‖I • (Real.exp (-τ) • arakiExpansional D hD R t (-τ) x)‖ ≤
        Real.exp (-(1 - |t| * ‖R‖) * τ) * ‖x‖ := by
      rw [norm_smul, norm_I, one_mul, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact hdamp hτ
    calc ‖g₁ ξ‖ * ‖arakiExpansional D hD R t ξ
          (I • (Real.exp (-τ) • arakiExpansional D hD R t (-τ) x))‖
        ≤ ‖g₁ ξ‖ * (Real.exp (|t| * |ξ| * ‖R‖) * (Real.exp (-(1 - |t| * ‖R‖) * τ) * ‖x‖)) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul (norm_arakiExpansional_le D hD R t ξ) h2
            (norm_nonneg _) (Real.exp_nonneg _))) (norm_nonneg _)
      _ = (Real.exp (-(1 - |t| * ‖R‖) * τ) * ‖x‖) * (‖g₁ ξ‖ * Real.exp (|t| * ‖R‖ * |ξ|)) := by
          rw [show |t| * |ξ| * ‖R‖ = |t| * ‖R‖ * |ξ| by ring]; ring
  have hlhs : (∫ η : ℝ, gTilde η • arakiExpansional D hD R t η x) =
      ∫ η : ℝ, ∫ τ in Set.Ioi (0 : ℝ), Ψ (τ, η) := by
    refine integral_congr_ae (hK_ae.mono fun η hη_int ↦ ?_)
    let smulMap := ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (arakiExpansional D hD R t η x)
    change smulMap (I * ∫ τ in Set.Ioi (0 : ℝ), (Real.exp (-τ) : ℂ) * g₁ (η + τ)) = _
    rw [← integral_const_mul, ← smulMap.integral_comp_comm (hη_int.const_mul I)]; rfl
  rw [hlhs, (integral_Ioi_shift_fubini hΨ_int).2.2]
  have hτ_vec_int : Integrable (fun τ : ℝ ↦ Real.exp (-τ) • arakiExpansional D hD R t (-τ) x)
      (volume.restrict (Set.Ioi (0 : ℝ))) := by
    refine Integrable.mono' hmaj₁
      (((Real.continuous_exp.comp continuous_neg).smul
        ((continuous_arakiExpansional_apply D hD R t x).comp
          continuous_neg)).aestronglyMeasurable.restrict) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with τ hτ
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hdamp hτ
  have hinner_pull (ξ : ℝ) : (∫ τ in Set.Ioi (0 : ℝ), Ψ (τ, ξ - τ)) =
      g₁ ξ • arakiExpansional D hD R t ξ
        ((-((D.resolvent I).comp (Ring.inverse (1 - (t : ℂ) • (R.comp (D.resolvent I)))))) x) := by
    simp_rw [hΨ_shear (_, _)]
    let Lξ : H →L[ℂ] H := g₁ ξ • arakiExpansional D hD R t ξ
    change (∫ τ in Set.Ioi (0 : ℝ),
      Lξ (I • (Real.exp (-τ) • arakiExpansional D hD R t (-τ) x))) = Lξ _
    simp_rw [Lξ.map_smul I]
    rw [integral_smul, Lξ.integral_comp_comm hτ_vec_int, ← Lξ.map_smul I,
      laplace_arakiExpansional_neg D hD R htR x]; congr 1
    have hRB : R.comp (-D.resolvent I) = -(R.comp (D.resolvent I)) := by ext v; simp
    rw [hRB, _root_.smul_neg, ← sub_eq_add_neg]; simp
  simp_rw [hinner_pull]; rw [← arakiFuncCalc_apply hg₁ D hD R ht]; simp

/-- Iterated $s$-fold resolvent factorization of `LinearPMap.arakiFuncCalc`. -/
theorem arakiFuncCalc_eq_comp_resolvent_pow {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}
    {gHat : Fin (s + 1) → ℝ → ℂ} (hg0 : gHat 0 = fHat)
    (hg : ∀ m : Fin (s + 1),
      IsArakiAdmissible (fun x : ℝ ↦ f x * ((x : ℂ) - I) ^ (m : ℕ)) (gHat m) C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H) {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    arakiFuncCalc D hD R fHat t =
      ((-1 : ℂ) ^ s) • (arakiFuncCalc D hD R (gHat (Fin.last s)) t).comp
        (((D.resolvent I).comp (Ring.inverse (1 - (t : ℂ) • (R.comp (D.resolvent I))))) ^ s) := by
  set U : H →L[ℂ] H := (D.resolvent I).comp (Ring.inverse (1 - (t : ℂ) • (R.comp (D.resolvent I))))
  suffices hrec : ∀ (k : ℕ) (hk : k ≤ s),
      arakiFuncCalc D hD R (gHat ⟨0, Nat.zero_lt_succ s⟩) t =
        ((-1 : ℂ) ^ k) • (arakiFuncCalc D hD R (gHat ⟨k, Nat.lt_succ_of_le hk⟩) t).comp (U ^ k) by
    rw [← hg0]; exact hrec s le_rfl
  intro k; induction k with
  | zero => intro _; ext x; simp
  | succ k ih =>
      intro hk; rw [ih (Nat.le_of_succ_le hk)]
      have hgk1 : IsArakiAdmissible (fun x : ℝ ↦ f x * ((x : ℂ) - I) ^ k * ((x : ℂ) - I))
          (gHat ⟨k + 1, Nat.lt_succ_of_le hk⟩) C := by
        simpa [pow_succ, ← mul_assoc] using hg ⟨k + 1, Nat.lt_succ_of_le hk⟩
      have hstep : arakiFuncCalc D hD R (gHat ⟨k, by omega⟩) t =
          -(arakiFuncCalc D hD R (gHat ⟨k + 1, Nat.lt_succ_of_le hk⟩) t).comp U :=
        arakiFuncCalc_step_resolvent (hg ⟨k, by omega⟩) hgk1 D hD R ht
      have hU_pow : U.comp (U ^ k) = U ^ (k + 1) := by rw [pow_succ']; rfl
      rw [hstep, ContinuousLinearMap.neg_comp, _root_.smul_neg, ContinuousLinearMap.comp_assoc,
        hU_pow, ← _root_.neg_smul]
      congr 1; ring

end ResolventFactorization

/-! ### 4. Trace-class power-series convergence, analyticity, and Taylor derivatives -/

private lemma summable_prod_nonneg_mul {u v : ℕ → ℝ} (hu0 : ∀ m, 0 ≤ u m) (hv0 : ∀ k, 0 ≤ v k)
    (hu : Summable u) (hv : Summable v) : Summable (fun p : ℕ × ℕ ↦ u p.1 * v p.2) :=
  (summable_prod_of_nonneg fun p ↦ mul_nonneg (hu0 p.1) (hv0 p.2)).mpr
    ⟨fun m ↦ hv.mul_left (u m), by simpa [tsum_mul_left] using hu.mul_right (∑' k, v k)⟩

private lemma summable_antidiagonal_of_summable {w : ℕ × ℕ → ℝ} (hw : Summable w) :
    Summable (fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, w p) := by
  have hsig : HasSum (fun x : Σ n : ℕ, Finset.antidiagonal n ↦ w (x.2 : ℕ × ℕ)) (∑' p, w p) :=
    Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hw.hasSum
  refine ((hsig.sigma fun _ ↦ hasSum_fintype _).congr_fun fun n ↦ ?_).summable
  simp only [Finset.univ_eq_attach, Finset.sum_attach]

private lemma hasSum_cauchy_of_bilin {E₁ E₂ E₃ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℂ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂] [CompleteSpace E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃] [CompleteSpace E₃]
    (L : E₁ →L[ℂ] E₂ →L[ℂ] E₃) {a : ℕ → E₁} {b : ℕ → E₂} :
    (∀ {ρ : ℝ}, 0 ≤ ρ → Summable (fun m ↦ ‖a m‖ * ρ ^ m) → Summable (fun k ↦ ‖b k‖ * ρ ^ k) →
      Summable (fun n ↦ ‖∑ p ∈ Finset.antidiagonal n, L (a p.1) (b p.2)‖ * ρ ^ n)) ∧
    (∀ {z : ℂ}, Summable (fun m ↦ ‖a m‖ * ‖z‖ ^ m) → Summable (fun k ↦ ‖b k‖ * ‖z‖ ^ k) →
      HasSum (fun n ↦ z ^ n • ∑ p ∈ Finset.antidiagonal n, L (a p.1) (b p.2))
        (L (∑' m, z ^ m • a m) (∑' k, z ^ k • b k))) := by
  refine ⟨fun {ρ} hρ ha hb ↦ ?_, fun {z} ha hb ↦ ?_⟩
  · have hprod := summable_prod_nonneg_mul (fun _ ↦ by positivity) (fun _ ↦ by positivity) ha hb
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((summable_antidiagonal_of_summable hprod).mul_left ‖L‖)
    calc ‖∑ p ∈ Finset.antidiagonal n, L (a p.1) (b p.2)‖ * ρ ^ n
        ≤ (∑ p ∈ Finset.antidiagonal n, ‖L (a p.1) (b p.2)‖) * ρ ^ n :=
          mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hρ n)
      _ = ∑ p ∈ Finset.antidiagonal n, ‖L (a p.1) (b p.2)‖ * ρ ^ (p.1 + p.2) := by
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun p hp ↦ by rw [Finset.mem_antidiagonal.mp hp]
      _ ≤ ‖L‖ * ∑ p ∈ Finset.antidiagonal n, (‖a p.1‖ * ρ ^ p.1) * (‖b p.2‖ * ρ ^ p.2) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun p _ ↦ ?_
          calc ‖L (a p.1) (b p.2)‖ * ρ ^ (p.1 + p.2)
              ≤ (‖L‖ * ‖a p.1‖ * ‖b p.2‖) * (ρ ^ p.1 * ρ ^ p.2) := by
                rw [pow_add]; exact mul_le_mul_of_nonneg_right (L.le_opNorm₂ _ _) (by positivity)
            _ = ‖L‖ * ((‖a p.1‖ * ρ ^ p.1) * (‖b p.2‖ * ρ ^ p.2)) := by ring
  · set A : ℕ → E₁ := fun m ↦ z ^ m • a m
    set B : ℕ → E₂ := fun k ↦ z ^ k • b k
    have hA_norm : Summable (fun m ↦ ‖A m‖) :=
      ha.congr fun m ↦ by dsimp [A]; rw [norm_smul, norm_pow, mul_comm]
    have hB_norm : Summable (fun k ↦ ‖B k‖) :=
      hb.congr fun k ↦ by dsimp [B]; rw [norm_smul, norm_pow, mul_comm]
    have hA : Summable A := .of_norm hA_norm
    have hB : Summable B := .of_norm hB_norm
    have hprod : Summable (fun p : ℕ × ℕ ↦ L (A p.1) (B p.2)) := .of_norm <|
      Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun p ↦ L.le_opNorm₂ (A p.1) (B p.2))
        ((summable_prod_nonneg_mul (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
          hA_norm hB_norm).mul_left ‖L‖ |>.congr fun p ↦ by ring)
    obtain ⟨u, hu⟩ := hprod
    have hsum_prod : HasSum (fun p : ℕ × ℕ ↦ L (A p.1) (B p.2)) (L (∑' m, A m) (∑' k, B k)) :=
      (((L.flip (∑' k, B k)).hasSum hA.hasSum).unique
        (HasSum.prod_fiberwise hu fun m ↦ (L (A m)).hasSum hB.hasSum)) ▸ hu
    have hsig : HasSum
        (fun x : Σ n : ℕ, Finset.antidiagonal n ↦ L (A (x.2 : ℕ × ℕ).1) (B (x.2 : ℕ × ℕ).2))
        (L (∑' m, A m) (∑' k, B k)) :=
      Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hsum_prod
    refine (hsig.sigma fun _ ↦ hasSum_fintype _).congr_fun fun n ↦ ?_
    rw [Finset.smul_sum, Finset.univ_eq_attach,
      ← Finset.sum_attach (Finset.antidiagonal n) (fun p ↦ z ^ n • L (a p.1) (b p.2))]
    exact Finset.sum_congr rfl fun ⟨p, hp⟩ _ ↦ by
      dsimp only [A, B]; rw [L.map_smul, _root_.smul_apply, (L (a p.1)).map_smul,
        smul_smul, ← pow_add, Finset.mem_antidiagonal.mp hp]

private lemma hasFPowerSeriesOnBall_of_summable {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] {c : ℕ → F} {r : ℝ} (hr : 0 < r)
    (hsum_r : Summable (fun n : ℕ ↦ ‖c n‖ * r ^ n)) {f : ℝ → F}
    (hf : ∀ t : ℝ, |t| < r → HasSum (fun n : ℕ ↦ t ^ n • c n) (f t)) :
    HasFPowerSeriesOnBall f (fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n))
      0 (ENNReal.ofReal r) := by
  let p : FormalMultilinearSeries ℝ ℝ F :=
    fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  have hrad : ENNReal.ofReal r ≤ p.radius := by
    lift r to ℝ≥0 using hr.le; rw [ENNReal.ofReal_coe_nnreal]
    exact p.le_radius_of_summable_norm
      (by simpa [p, ContinuousMultilinearMap.norm_mkPiRing] using hsum_r)
  refine ⟨hrad, ENNReal.ofReal_pos.mpr hr, fun {y} hy ↦ ?_⟩; rw [zero_add]
  have hy_lt : |y| < r := by
    rwa [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_lt_ofReal_iff hr] at hy
  exact (hf y hy_lt).congr_fun fun n ↦ by simp [ContinuousMultilinearMap.mkPiRing_apply]

private lemma exists_pos_radius_lt {C R_norm : ℝ} (hC : 0 < C) (hR : 0 ≤ R_norm) :
    ∃ r : ℝ, 0 < r ∧ r * C * R_norm < 1 := by
  by_cases h0 : C * R_norm = 0
  · exact ⟨1, zero_lt_one, by rw [one_mul, h0]; exact zero_lt_one⟩
  · have hpos : 0 < C * R_norm := lt_of_le_of_ne (mul_nonneg hC.le hR) (Ne.symm h0)
    exact ⟨(2 * (C * R_norm))⁻¹, by positivity,
      by rw [mul_assoc, inv_mul_eq_div, div_lt_one (by positivity)]; linarith⟩

private lemma hasSum_carrier_toCLM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {g : OperatorGauge ℂ H H} {z : ℂ} {u : ℕ → g.Carrier} {W : g.Carrier}
    (h : HasSum (fun n : ℕ ↦ z ^ n • u n) W) :
    HasSum (fun n : ℕ ↦ z ^ n • (u n).toContinuousLinearMap) W.toContinuousLinearMap := by
  simpa only [OperatorGauge.Carrier.toContinuousLinearMapL_apply,
    OperatorGauge.Carrier.toContinuousLinearMap_smul] using
      (OperatorGauge.Carrier.toContinuousLinearMapL g).hasSum h

private abbrev traceCarrier (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] : Type _ :=
  ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier

section TraceClassAnalyticity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_schatten_comp_series {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (hpqr : 1 / r = 1 / p + 1 / q) (R : H →L[ℂ] H) {A_lim B_lim : ℝ → H →L[ℂ] H}
    (a : ℕ → ((OperatorIdealFamily.schatten ℂ p hp).operatorGauge H H).Carrier)
    (b : ℕ → ((OperatorIdealFamily.schatten ℂ q hq).operatorGauge H H).Carrier)
    (ha_sum : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ * ‖R‖ < 1 → Summable (fun m : ℕ ↦ ‖a m‖ * ρ ^ m))
    (hb_sum : ∀ {ρ : ℝ}, 0 ≤ ρ → ρ * ‖R‖ < 1 → Summable (fun k : ℕ ↦ ‖b k‖ * ρ ^ k))
    (ha_has : ∀ {t : ℝ}, |t| * ‖R‖ < 1 →
      HasSum (fun m : ℕ ↦ (t : ℂ) ^ m • (a m).toContinuousLinearMap) (A_lim t))
    (hb_has : ∀ {t : ℝ}, |t| * ‖R‖ < 1 →
      HasSum (fun k : ℕ ↦ (t : ℂ) ^ k • (b k).toContinuousLinearMap) (B_lim t)) :
    ∃ c : ℕ → ((OperatorIdealFamily.schatten ℂ r hr).operatorGauge H H).Carrier,
      (∀ {ρ : ℝ}, 0 ≤ ρ → ρ * ‖R‖ < 1 → Summable (fun n : ℕ ↦ ‖c n‖ * ρ ^ n)) ∧
      (∀ {t : ℝ}, |t| * ‖R‖ < 1 →
        HasSum (fun n : ℕ ↦ (t : ℂ) ^ n • (c n).toContinuousLinearMap)
          ((A_lim t).comp (B_lim t))) :=
  by
  let L : ((OperatorIdealFamily.schatten ℂ p hp).operatorGauge H H).Carrier →L[ℂ]
      ((OperatorIdealFamily.schatten ℂ q hq).operatorGauge H H).Carrier →L[ℂ]
      ((OperatorIdealFamily.schatten ℂ r hr).operatorGauge H H).Carrier :=
    LinearMap.mkContinuous₂
      { toFun := fun S ↦
          { toFun := fun T ↦ ⟨S.toContinuousLinearMap ∘L T.toContinuousLinearMap,
              OperatorIdealFamily.comp_mem_finiteSubmodule_schatten hp hq hr hpqr
                S.mem_finiteSubmodule T.mem_finiteSubmodule⟩
            map_add' := fun _ _ ↦ OperatorGauge.Carrier.ext (by simp [ContinuousLinearMap.comp_add])
            map_smul' := fun _ _ ↦ OperatorGauge.Carrier.ext (by simp) }
        map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦
          OperatorGauge.Carrier.ext (by simp [ContinuousLinearMap.add_comp])
        map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ OperatorGauge.Carrier.ext (by simp) }
      1 (fun S T ↦ by
        simpa [one_mul] using OperatorIdealFamily.norm_schatten_carrier_comp_le hp hq hr hpqr S T)
  refine ⟨fun n ↦ ∑ ij ∈ Finset.antidiagonal n, L (a ij.1) (b ij.2),
    fun {ρ} hρ hρR ↦ (hasSum_cauchy_of_bilin L).1 hρ (ha_sum hρ hρR) (hb_sum hρ hρR),
    fun {t} ht ↦ ?_⟩
  have hz : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
  have hpush := hasSum_carrier_toCLM ((hasSum_cauchy_of_bilin L).2 (z := (t : ℂ))
    (by rw [hz]; exact ha_sum (abs_nonneg t) ht) (by rw [hz]; exact hb_sum (abs_nonneg t) ht))
  have ha_eq : (∑' m : ℕ, (t : ℂ) ^ m • a m).toContinuousLinearMap = A_lim t :=
    (hasSum_carrier_toCLM (Summable.of_norm <| (ha_sum (abs_nonneg t) ht).congr fun m ↦ by
      rw [norm_smul, norm_pow, hz, mul_comm]).hasSum).unique (ha_has ht)
  have hb_eq : (∑' k : ℕ, (t : ℂ) ^ k • b k).toContinuousLinearMap = B_lim t :=
    (hasSum_carrier_toCLM (Summable.of_norm <| (hb_sum (abs_nonneg t) ht).congr fun k ↦ by
      rw [norm_smul, norm_pow, hz, mul_comm]).hasSum).unique (hb_has ht)
  have hL_eq : (L (∑' m, (t : ℂ) ^ m • a m) (∑' k, (t : ℂ) ^ k • b k)).toContinuousLinearMap =
      (A_lim t).comp (B_lim t) := by
    change (∑' m, (t : ℂ) ^ m • a m).toContinuousLinearMap ∘L
      (∑' k, (t : ℂ) ^ k • b k).toContinuousLinearMap = _; rw [ha_eq, hb_eq]
  rwa [hL_eq] at hpush

private lemma traceClass_leftComp_bilin :
    ∃ L : (H →L[ℂ] H) →L[ℂ] traceCarrier H →L[ℂ] traceCarrier H,
      ∀ A T, (L A T).toContinuousLinearMap = A ∘L T.toContinuousLinearMap := by
  refine ⟨LinearMap.mkContinuous₂
    { toFun := fun A ↦
        { toFun := fun T ↦ ⟨A ∘L T.toContinuousLinearMap,
            OperatorIdealFamily.comp_left_mem_finiteSubmodule A T.mem_finiteSubmodule⟩
          map_add' := fun _ _ ↦ OperatorGauge.Carrier.ext (by simp [ContinuousLinearMap.comp_add])
          map_smul' := fun _ _ ↦ OperatorGauge.Carrier.ext (by simp) }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦
        OperatorGauge.Carrier.ext (by simp [ContinuousLinearMap.add_comp])
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ OperatorGauge.Carrier.ext (by simp) }
    1 (fun A T ↦ by
      have hfin_T : (OperatorIdealFamily.traceClass ℂ).gauge T.toContinuousLinearMap ≠ ∞ := by
        simpa [OperatorIdealFamily.operatorGauge_apply] using T.gauge_lt_top.ne
      rw [one_mul, OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
        OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.operatorGauge_apply,
        ← toReal_eNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top eNorm_ne_top hfin_T)
        ((OperatorIdealFamily.traceClass ℂ).gauge_comp_left_le A T.toContinuousLinearMap)),
    fun _ _ ↦ rfl⟩

private lemma exists_resolvent_pow_traceClass_series (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D)
    (R : H →L[ℂ] H) (s : ℕ)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    ∃ Q : ℕ → traceCarrier H,
      (∀ {ρ : ℝ}, 0 ≤ ρ → ρ * ‖R‖ < 1 → Summable (fun M : ℕ ↦ ‖Q M‖ * ρ ^ M)) ∧
      (∀ {t : ℝ}, |t| * ‖R‖ < 1 →
        HasSum (fun M : ℕ ↦ (t : ℂ) ^ M • (Q M).toContinuousLinearMap)
          (((D.resolvent I).comp
            (Ring.inverse (1 - (t : ℂ) • (R.comp (D.resolvent I))))) ^ s)) := by
  set B : H →L[ℂ] H := D.resolvent I
  have hB_norm : ‖B‖ ≤ 1 := by simpa using hD.norm_resolvent_le (z := I) (by simp)
  rcases Nat.eq_zero_or_pos s with rfl | hs_pos
  · let Q0 : traceCarrier H := ⟨1, by simpa using hDs⟩
    refine ⟨fun M ↦ if M = 0 then Q0 else 0,
      fun {ρ} _ _ ↦ summable_of_ne_finset_zero (s := {0}) fun M hM ↦ by
        simp [show M ≠ 0 by simpa using hM], fun {t} _ ↦ ?_⟩
    simp only [pow_zero]
    simpa [Q0] using hasSum_single (f := fun M : ℕ ↦
      (t : ℂ) ^ M • (if M = 0 then Q0 else 0).toContinuousLinearMap) 0 fun M hM ↦ by simp [hM]
  · have hs : 1 ≤ s := hs_pos
    have hsR : (1 : ℝ) ≤ (s : ℝ) := Nat.one_le_cast.mpr hs
    obtain ⟨hB_mem_s, _⟩ := mem_schatten_of_pow_mem_traceClass
      (isStarNormal_resolvent D hD (by simp)) hs hDs
    let B_s : ((OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).operatorGauge H H).Carrier :=
      ⟨B, hB_mem_s⟩
    let u : ℕ → ((OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).operatorGauge H H).Carrier :=
      fun m ↦ ⟨B ∘L ((R ∘L B) ^ m), OperatorIdealFamily.comp_right_mem_finiteSubmodule hB_mem_s _⟩
    have hRB_pow_le : ∀ m : ℕ, ‖(R ∘L B) ^ m‖ ≤ ‖R‖ ^ m := fun m ↦ by
      induction m with
      | zero => exact ContinuousLinearMap.norm_id_le
      | succ m ih =>
          rw [pow_succ, pow_succ]
          exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
            (mul_le_mul ih ((R.opNorm_comp_le B).trans
              (mul_le_of_le_one_right (norm_nonneg R) hB_norm))
              (norm_nonneg _) (pow_nonneg (norm_nonneg R) m))
    have hu_norm (m : ℕ) : ‖u m‖ ≤ ‖B_s‖ * ‖R‖ ^ m := by
      have hfin_B : (OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).gauge B_s.toContinuousLinearMap ≠
          ∞ := by simpa [OperatorIdealFamily.operatorGauge_apply] using B_s.gauge_lt_top.ne
      refine (?_ : ‖u m‖ ≤ ‖B_s‖ * ‖(R ∘L B) ^ m‖).trans
        (mul_le_mul_of_nonneg_left (hRB_pow_le m) (norm_nonneg B_s))
      rw [OperatorGauge.Carrier.norm_def, OperatorGauge.Carrier.norm_def,
        OperatorIdealFamily.operatorGauge_apply, OperatorIdealFamily.operatorGauge_apply,
        ← toReal_eNorm, ← ENNReal.toReal_mul]
      exact ENNReal.toReal_mono (ENNReal.mul_ne_top hfin_B eNorm_ne_top)
        ((OperatorIdealFamily.schatten ℂ (s : ℝ) hsR).gauge_comp_right_le B ((R ∘L B) ^ m))
    have hu_sum {ρ : ℝ} (hρ : 0 ≤ ρ) (hρR : ρ * ‖R‖ < 1) : Summable (fun m : ℕ ↦ ‖u m‖ * ρ ^ m) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun m ↦ (mul_le_mul_of_nonneg_right (hu_norm m) (pow_nonneg hρ m)).trans_eq
          (by rw [mul_assoc, ← mul_pow, mul_comm ‖R‖ ρ]))
        ((summable_geometric_of_lt_one (by positivity) hρR).mul_left ‖B_s‖)
    let U_lim : ℝ → H →L[ℂ] H := fun t ↦ B.comp (Ring.inverse (1 - (t : ℂ) • (R.comp B)))
    have hu_has {t : ℝ} (ht : |t| * ‖R‖ < 1) :
        HasSum (fun m : ℕ ↦ (t : ℂ) ^ m • (u m).toContinuousLinearMap) (U_lim t) := by
      have ht_op : ‖(t : ℂ) • (R.comp B)‖ < 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left ((R.opNorm_comp_le B).trans
          (mul_le_of_le_one_right (norm_nonneg R) hB_norm)) (abs_nonneg t)).trans_lt ht
      dsimp only [U_lim]; rw [NormedRing.inverse_one_sub ((t : ℂ) • (R.comp B)) ht_op]
      refine ((ContinuousLinearMap.compL ℂ H H H B).hasSum
        (summable_geometric_of_norm_lt_one ht_op).hasSum).congr_fun fun m ↦ ?_
      dsimp only [u, ContinuousLinearMap.compL_apply]; rw [smul_pow, ContinuousLinearMap.comp_smul]
    have hrec : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrs : r ≤ s),
        ∃ Qr : ℕ → ((OperatorIdealFamily.schatten ℂ ((s : ℝ) / (r : ℝ))
            ((one_le_div (by positivity)).mpr (by exact_mod_cast hrs))).operatorGauge H H).Carrier,
          (∀ {ρ : ℝ}, 0 ≤ ρ → ρ * ‖R‖ < 1 → Summable (fun M : ℕ ↦ ‖Qr M‖ * ρ ^ M)) ∧
          (∀ {t : ℝ}, |t| * ‖R‖ < 1 →
            HasSum (fun M : ℕ ↦ (t : ℂ) ^ M • (Qr M).toContinuousLinearMap) ((U_lim t) ^ r)) := by
      intro r hr1; induction r, hr1 using Nat.le_induction with
      | base =>
          intro hrs
          let Q1 : ℕ → ((OperatorIdealFamily.schatten ℂ ((s : ℝ) / ((1 : ℕ) : ℝ))
              ((one_le_div (by positivity)).mpr (by exact_mod_cast hrs))).operatorGauge
                H H).Carrier := fun m ↦ ⟨(u m).toContinuousLinearMap, by
            have hm := (u m).mem_finiteSubmodule
            simpa [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.gauge_schatten] using hm⟩
          have hnorm_eq (m : ℕ) : ‖Q1 m‖ = ‖u m‖ := by simp [Q1, OperatorGauge.Carrier.norm_def]
          exact ⟨Q1, fun {ρ} hρ hρR ↦ by simp_rw [hnorm_eq]; exact hu_sum hρ hρR,
            fun {t} ht ↦ by simpa [Q1, pow_one] using hu_has ht⟩
      | succ r hr1 ih =>
          intro hrs
          obtain ⟨Qr, hQr_sum, hQr_has⟩ := ih (Nat.le_of_succ_le hrs)
          have hq : (1 : ℝ) ≤ (s : ℝ) / (r : ℝ) :=
            (one_le_div (by positivity)).mpr (by exact_mod_cast (Nat.le_of_succ_le hrs))
          have hrout : (1 : ℝ) ≤ (s : ℝ) / ((r + 1 : ℕ) : ℝ) :=
            (one_le_div (by positivity)).mpr (by exact_mod_cast hrs)
          have hpqr : 1 / ((s : ℝ) / ((r + 1 : ℕ) : ℝ)) =
              1 / (s : ℝ) + 1 / ((s : ℝ) / (r : ℝ)) := by
            have hs0 : (s : ℝ) ≠ 0 := by positivity
            field_simp [hs0]; push_cast; ring
          obtain ⟨Qn, hQn_sum, hQn_has⟩ := exists_schatten_comp_series hsR hq hrout hpqr R u Qr
            hu_sum hQr_sum hu_has hQr_has
          exact ⟨Qn, hQn_sum, fun {t} ht ↦ by rw [pow_succ']; exact hQn_has ht⟩
    obtain ⟨Qs, hQs_sum, hQs_has⟩ := hrec s hs le_rfl
    have hs0 : (s : ℝ) ≠ 0 := by positivity
    let Q : ℕ → traceCarrier H := fun M ↦ ⟨(Qs M).toContinuousLinearMap, by
      have hm := (Qs M).mem_finiteSubmodule
      simpa [OperatorGauge.mem_finiteSubmodule, OperatorIdealFamily.gauge_schatten, div_self hs0,
        ContinuousLinearMap.nuclearENorm_def] using hm⟩
    have hQ_norm (M : ℕ) : ‖Q M‖ = ‖Qs M‖ := by
      simp [Q, OperatorGauge.Carrier.norm_def, div_self hs0, ContinuousLinearMap.nuclearENorm_def]
    exact ⟨Q, fun {ρ} hρ hρR ↦ by simp_rw [hQ_norm]; exact hQs_sum hρ hρR, fun {t} ht ↦ hQs_has ht⟩

variable {s : ℕ} {f fHat : ℝ → ℂ} {C : ℝ}

private lemma exists_arakiFuncCalc_traceClass_series (hf : IsArakiSmoothClass s f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) :
    ∃ S : ℕ → traceCarrier H,
      (∀ n : ℕ, (S n).toContinuousLinearMap = arakiFuncCalcTerm D hD R fHat n) ∧
      (∀ {ρ : ℝ}, 0 ≤ ρ → ρ * C * ‖R‖ < 1 → Summable (fun n : ℕ ↦ ‖S n‖ * ρ ^ n)) ∧
      (∀ {t : ℝ}, |t| * C * ‖R‖ < 1 → ∃ W : traceCarrier H,
        W.toContinuousLinearMap = arakiFuncCalc D hD R fHat t ∧
        HasSum (fun n : ℕ ↦ t ^ n • S n) W) := by
  have hC1 : 1 ≤ C := hf.one_le
  have hC0 : 0 < C := hf.pos
  have hf_adm : IsArakiAdmissible f fHat C := hf.isArakiAdmissible
  obtain ⟨_, gHat, hg0, hg⟩ := hf
  have hgs := hg (Fin.last s)
  obtain ⟨Q, hQ_sum, hQ_hasSum⟩ := exists_resolvent_pow_traceClass_series D hD R s hDs
  obtain ⟨L0, hL0⟩ := traceClass_leftComp_bilin (H := H)
  let L := ((-1 : ℂ) ^ s) • L0
  let a : ℕ → H →L[ℂ] H := fun k ↦ arakiFuncCalcTerm D hD R (gHat (Fin.last s)) k
  let S := fun n : ℕ ↦ ∑ p ∈ Finset.antidiagonal n, L (a p.1) (Q p.2)
  have ha_sum {ρ : ℝ} (hρ : 0 ≤ ρ) (hρC : ρ * C * ‖R‖ < 1) : Summable (fun k : ℕ ↦ ‖a k‖ * ρ ^ k) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ (mul_le_mul_of_nonneg_right (norm_arakiFuncCalcTerm_le hgs D hD R k)
        (pow_nonneg hρ k)).trans_eq (by rw [pow_succ' C k]; ring))
      ((summable_geometric_of_lt_one (by positivity) hρC).mul_left C)
  have hS_sum {ρ : ℝ} (hρ : 0 ≤ ρ) (hρC : ρ * C * ‖R‖ < 1) : Summable (fun n : ℕ ↦ ‖S n‖ * ρ ^ n) :=
    (hasSum_cauchy_of_bilin L).1 hρ (ha_sum hρ hρC) (hQ_sum hρ (by
      calc ρ * ‖R‖ = ρ * 1 * ‖R‖ := by ring
        _ ≤ ρ * C * ‖R‖ := by gcongr
        _ < 1 := hρC))
  have hS_eval {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
      ∃ W : traceCarrier H, W.toContinuousLinearMap = arakiFuncCalc D hD R fHat t ∧
        HasSum (fun n : ℕ ↦ t ^ n • S n) W := by
    have htR : |t| * ‖R‖ < 1 := by
      calc |t| * ‖R‖ = |t| * 1 * ‖R‖ := by ring
        _ ≤ |t| * C * ‖R‖ := by gcongr
        _ < 1 := ht
    have hz : ‖(t : ℂ)‖ = |t| := by rw [Complex.norm_real, Real.norm_eq_abs]
    have hcau := (hasSum_cauchy_of_bilin L).2 (z := (t : ℂ))
      (by rw [hz]; exact ha_sum (abs_nonneg t) ht) (by rw [hz]; exact hQ_sum (abs_nonneg t) htR)
    set W := L (∑' k : ℕ, (t : ℂ) ^ k • a k) (∑' M : ℕ, (t : ℂ) ^ M • Q M)
    have ha_tsum : (∑' k : ℕ, (t : ℂ) ^ k • a k) = arakiFuncCalc D hD R (gHat (Fin.last s)) t := by
      simpa [a, ← Complex.coe_smul] using (hasSum_arakiFuncCalcTerm hgs D hD R ht).tsum_eq
    have hQ_tsum : (∑' M : ℕ, (t : ℂ) ^ M • Q M).toContinuousLinearMap =
        ((D.resolvent I).comp (Ring.inverse (1 - (t : ℂ) • (R.comp (D.resolvent I))))) ^ s :=
      (hasSum_carrier_toCLM (Summable.of_norm <| (hQ_sum (abs_nonneg t) htR).congr fun M ↦ by
        rw [norm_smul, norm_pow, hz, mul_comm]).hasSum).unique (hQ_hasSum htR)
    have hW_coe : W.toContinuousLinearMap = arakiFuncCalc D hD R fHat t := by
      dsimp only [W, L]
      rw [_root_.smul_apply, _root_.smul_apply, OperatorGauge.Carrier.toContinuousLinearMap_smul,
        hL0, ha_tsum, hQ_tsum, arakiFuncCalc_eq_comp_resolvent_pow hg0 hg D hD R ht]
    exact ⟨W, hW_coe, hcau.congr_fun fun n ↦ by rw [← Complex.coe_smul, Complex.ofReal_pow]⟩
  obtain ⟨r₀, hr₀_pos, hr₀_lt⟩ := exists_pos_radius_lt hC0 (norm_nonneg R)
  have hfps₁ : HasFPowerSeriesOnBall (arakiFuncCalc D hD R fHat)
      (fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (S n).toContinuousLinearMap)
      0 (ENNReal.ofReal r₀) :=
    hasFPowerSeriesOnBall_of_summable hr₀_pos
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ mul_le_mul_of_nonneg_right (S n).norm_toContinuousLinearMap_le
          (pow_nonneg hr₀_pos.le n)) (hS_sum hr₀_pos.le hr₀_lt))
      fun t ht ↦ by
        obtain ⟨W, hW_coe, hW_sum⟩ := hS_eval (by
          calc |t| * C * ‖R‖ ≤ r₀ * C * ‖R‖ := by gcongr
            _ < 1 := hr₀_lt)
        have hp := hasSum_carrier_toCLM (z := (t : ℂ)) (hW_sum.congr_fun fun n ↦ by
          rw [← Complex.coe_smul, Complex.ofReal_pow])
        rw [hW_coe] at hp
        exact hp.congr_fun fun n ↦ by rw [← Complex.coe_smul, Complex.ofReal_pow]
  have hfps₂ : HasFPowerSeriesOnBall (arakiFuncCalc D hD R fHat)
      (fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (arakiFuncCalcTerm D hD R fHat n))
      0 (ENNReal.ofReal r₀) :=
    hasFPowerSeriesOnBall_of_summable hr₀_pos
      (Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ (mul_le_mul_of_nonneg_right (norm_arakiFuncCalcTerm_le hf_adm D hD R n)
          (pow_nonneg hr₀_pos.le n)).trans_eq (by rw [pow_succ' C n]; ring))
        ((summable_geometric_of_lt_one (by positivity) hr₀_lt).mul_left C))
      fun t ht ↦ hasSum_arakiFuncCalcTerm hf_adm D hD R (by
        calc |t| * C * ‖R‖ ≤ r₀ * C * ‖R‖ := by gcongr
          _ < 1 := hr₀_lt)
  have hp_eq := hfps₁.hasFPowerSeriesAt.eq_formalMultilinearSeries hfps₂.hasFPowerSeriesAt
  refine ⟨S, fun n ↦ ?_, hS_sum, hS_eval⟩
  simpa [ContinuousMultilinearMap.mkPiRing_apply] using
    congrArg (fun p : FormalMultilinearSeries ℝ ℝ (H →L[ℂ] H) ↦ p n (fun _ ↦ (1 : ℝ))) hp_eq

/-- Trace-class membership of `arakiFuncCalc D hD R fHat t` for `|t| * C * ‖R‖ < 1`. -/
theorem arakiFuncCalc_mem_traceClass (hf : IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H)
    (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    arakiFuncCalc D hD R fHat t ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  obtain ⟨_, _, _, hS_eval⟩ := exists_arakiFuncCalc_traceClass_series hf D hD R hDs
  obtain ⟨W, hW_coe, _⟩ := hS_eval ht; exact hW_coe ▸ W.mem_finiteSubmodule

/-- Trace-class membership of every Taylor operator coefficient `arakiFuncCalcTerm`. -/
theorem arakiFuncCalcTerm_mem_traceClass (hf : IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H)
    (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) (n : ℕ) :
    arakiFuncCalcTerm D hD R fHat n ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule := by
  obtain ⟨S, hcoeff, _, _⟩ := exists_arakiFuncCalc_traceClass_series hf D hD R hDs
  exact hcoeff n ▸ (S n).mem_finiteSubmodule

/-- Trace-norm power-series convergence for `|t| * C * ‖R‖ < 1`. -/
theorem hasSum_traceClass_arakiFuncCalcTerm (hf : IsArakiSmoothClass s f fHat C) (D : H →ₗ.[ℂ] H)
    (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    HasSum
      (fun n : ℕ ↦ t ^ n •
        (⟨arakiFuncCalcTerm D hD R fHat n, arakiFuncCalcTerm_mem_traceClass hf D hD R hDs n⟩ :
          ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).Carrier))
      ⟨arakiFuncCalc D hD R fHat t, arakiFuncCalc_mem_traceClass hf D hD R hDs ht⟩ := by
  obtain ⟨S, hcoeff, _, hS_eval⟩ := exists_arakiFuncCalc_traceClass_series hf D hD R hDs
  obtain ⟨W, hW_coe, hW_sum⟩ := hS_eval ht
  have hWV : W = ⟨arakiFuncCalc D hD R fHat t, arakiFuncCalc_mem_traceClass hf D hD R hDs ht⟩ :=
    OperatorGauge.Carrier.ext hW_coe
  rw [← hWV]
  exact hW_sum.congr_fun fun n ↦ by congr 1; exact OperatorGauge.Carrier.ext (hcoeff n).symm

/-- Scalar power-series expansion of `t ↦ (arakiFuncCalc D hD R fHat t).operatorTrace`. -/
theorem hasSum_operatorTrace_arakiFuncCalcTerm (hf : IsArakiSmoothClass s f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    HasSum (fun n : ℕ ↦ (t : ℂ) ^ n * (arakiFuncCalcTerm D hD R fHat n).operatorTrace)
      (arakiFuncCalc D hD R fHat t).operatorTrace := by
  have htc := (traceClassTraceCLM ℂ H).hasSum
    (hasSum_traceClass_arakiFuncCalcTerm hf D hD R hDs ht)
  rw [traceClassTraceCLM_apply] at htc
  exact htc.congr_fun fun n ↦ by
    rw [← Complex.coe_smul, Complex.ofReal_pow, (traceClassTraceCLM ℂ H).map_smul,
      traceClassTraceCLM_apply, smul_eq_mul]

private lemma hasFPowerSeriesOnBall_operatorTrace_arakiFuncCalc (hf : IsArakiSmoothClass s f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    {r : ℝ} (hr : 0 < r) (hrC : r * C * ‖R‖ < 1) :
    HasFPowerSeriesOnBall (fun t : ℝ ↦ (arakiFuncCalc D hD R fHat t).operatorTrace)
      (fun n ↦ ContinuousMultilinearMap.mkPiRing ℝ (Fin n)
        (arakiFuncCalcTerm D hD R fHat n).operatorTrace) 0 (ENNReal.ofReal r) := by
  have hC0 : 0 ≤ C := hf.pos.le
  obtain ⟨S, hcoeff, hS_sum, _⟩ := exists_arakiFuncCalc_traceClass_series hf D hD R hDs
  refine hasFPowerSeriesOnBall_of_summable hr
    (Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ mul_le_mul_of_nonneg_right
      (by rw [← hcoeff n, ← traceClassTraceCLM_apply]; exact norm_traceClassTraceCLM_apply_le (S n))
      (pow_nonneg hr.le n)) (hS_sum hr.le hrC)) fun t ht ↦ ?_
  have htC : |t| * C * ‖R‖ < 1 := by
    calc |t| * C * ‖R‖ ≤ r * C * ‖R‖ := by gcongr
      _ < 1 := hrC
  refine (hasSum_operatorTrace_arakiFuncCalcTerm hf D hD R hDs htC).congr_fun fun n ↦ ?_
  rw [← Complex.coe_smul, Complex.ofReal_pow, smul_eq_mul]

/-- Real analyticity of `t ↦ (arakiFuncCalc D hD R fHat t).operatorTrace` when
`|t| * C * ‖R‖ < 1`. -/
theorem analyticAt_operatorTrace_arakiFuncCalc (hf : IsArakiSmoothClass s f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    AnalyticAt ℝ (fun τ : ℝ ↦ (arakiFuncCalc D hD R fHat τ).operatorTrace) t := by
  set r : ℝ := if C * ‖R‖ = 0 then |t| + 1 else (|t| + (C * ‖R‖)⁻¹) / 2
  have hlt_r : |t| < r := by
    dsimp only [r]; split_ifs with h0
    · linarith
    · have hpos : 0 < C * ‖R‖ := lt_of_le_of_ne (mul_nonneg hf.pos.le (norm_nonneg R)) (Ne.symm h0)
      linarith [(lt_div_iff₀ hpos).mpr (by simpa [mul_assoc] using ht : |t| * (C * ‖R‖) < 1),
        inv_eq_one_div (C * ‖R‖)]
  have hr_pos : 0 < r := (abs_nonneg t).trans_lt hlt_r
  have hrC : r * C * ‖R‖ < 1 := by
    dsimp only [r]; split_ifs with h0
    · rw [mul_assoc, h0, mul_zero]; exact zero_lt_one
    · linarith [inv_mul_cancel₀ h0, (by simpa [mul_assoc] using ht : |t| * (C * ‖R‖) < 1),
        show ((|t| + (C * ‖R‖)⁻¹) / 2) * C * ‖R‖ =
          (|t| * (C * ‖R‖) + (C * ‖R‖)⁻¹ * (C * ‖R‖)) / 2 by ring]
  refine (hasFPowerSeriesOnBall_operatorTrace_arakiFuncCalc hf D hD R hDs hr_pos hrC).analyticOnNhd
    t ?_
  rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
  exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mpr hlt_r

/-- Smoothness (`ContDiffAt ℝ ⊤`) of `t ↦ (arakiFuncCalc D hD R fHat t).operatorTrace`. -/
theorem contDiffAt_operatorTrace_arakiFuncCalc (hf : IsArakiSmoothClass s f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule)
    {t : ℝ} (ht : |t| * C * ‖R‖ < 1) :
    ContDiffAt ℝ (⊤ : ℕ∞) (fun τ : ℝ ↦ (arakiFuncCalc D hD R fHat τ).operatorTrace) t :=
  (analyticAt_operatorTrace_arakiFuncCalc hf D hD R hDs ht).contDiffAt

/-- Taylor trace-derivative formula at `t = 0`: `iteratedDeriv n ... 0 = n! * tr(T_n)`. -/
theorem iteratedDeriv_operatorTrace_arakiFuncCalc_zero (hf : IsArakiSmoothClass s f fHat C)
    (D : H →ₗ.[ℂ] H) (hD : IsSelfAdjoint D) (R : H →L[ℂ] H)
    (hDs : (D.resolvent I) ^ s ∈
      ((OperatorIdealFamily.traceClass ℂ).operatorGauge H H).finiteSubmodule) (n : ℕ) :
    iteratedDeriv n (fun t : ℝ ↦ (arakiFuncCalc D hD R fHat t).operatorTrace) 0 =
      (n.factorial : ℂ) * (arakiFuncCalcTerm D hD R fHat n).operatorTrace := by
  obtain ⟨r, hr_pos, hrC⟩ := exists_pos_radius_lt hf.pos (norm_nonneg R)
  have hfps := hasFPowerSeriesOnBall_operatorTrace_arakiFuncCalc hf D hD R hDs hr_pos hrC
  rw [iteratedDeriv_eq_iteratedFDeriv,
    hfps.iteratedFDeriv_eq_sum_of_completeSpace (fun _ : Fin n ↦ (1 : ℝ))]
  simp [ContinuousMultilinearMap.mkPiRing_apply, Finset.card_univ, Fintype.card_perm]

end TraceClassAnalyticity

/-! ### 5. Concrete $\mathcal{E}^0$ witness and $\mathcal{E}^s$ moment-divergence counterexample -/

/-- Concrete $\mathcal{E}^0$ witness: `x ↦ exp(-x^2)` belongs to `IsArakiSmoothClass 0` with
leading weight `arakiGaussianWeight` and constant `3`. -/
theorem isArakiSmoothClass_zero_gaussian :
    IsArakiSmoothClass 0 (fun x : ℝ ↦ Complex.exp (-(x : ℂ) ^ 2)) arakiGaussianWeight 3 :=
  ⟨(Complex.ofRealCLM.contDiff.pow 2).neg.cexp, fun _ ↦ arakiGaussianWeight, rfl,
    fun m ↦ by fin_cases m; simpa using isArakiAdmissible_gaussian⟩

/-- Concrete sharpness counterexample: the Cauchy weight `ξ ↦ (1 + ξ^2)⁻¹` fails `ℰ^s`. -/
theorem not_isArakiSmoothClass_cauchyWeight (s : ℕ) (f : ℝ → ℂ) (C : ℝ) :
    ¬ IsArakiSmoothClass s f (fun ξ : ℝ ↦ ((1 + ξ ^ 2)⁻¹ : ℂ)) C :=
  fun hf ↦ not_isArakiAdmissible_cauchyWeight f C hf.isArakiAdmissible

end LinearPMap

end

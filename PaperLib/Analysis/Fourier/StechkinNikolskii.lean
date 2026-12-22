module

public import PaperLib.Analysis.Fourier.CircleRieszProjection
public import PaperLib.Analysis.Fourier.ValleePoussin

import TauCeti.Analysis.Convolution.Young

/-!
# Stechkin Monotone Multipliers, Phase Shifts, and Shifted Nikolskii Inequalities

This module extends `PaperLib.Analysis.Fourier.CircleRieszProjection` with
$L^p(\mathrm{AddCircle}\ T)$ multiplier bounds and shifted Bernstein--Nikolskii inequalities on the
additive circle `AddCircle T` (`[Fact (0 < T)]`, Haar measure `haarAddCircle`):

1. **Stechkin monotone multipliers and phase shifts (`1 < p < ∞`)**: real harmonic blocks
   `AddCircle.harmBlock` and `AddCircle.harmBlockLp`, Abel-summation multiplier bounds for
   nonnegative decreasing (`AddCircle.norm_sum_Ioc_smul_harmBlockLp_le`,
   `AddCircle.exists_norm_sum_Ioc_smul_harmBlockLp_le`) and increasing
   (`AddCircle.norm_sum_Icc_smul_harmBlockLp_le`,
   `AddCircle.exists_norm_sum_Icc_smul_harmBlockLp_le`) sequences, and fractional phase-shift
   operators `AddCircle.phaseShiftLp` with uniform operator-norm bounds
   `AddCircle.exists_norm_phaseShiftLp_le`.
2. **Shifted Nikolskii inequalities (`1 ≤ p ≤ q ≤ ∞`)**: pointwise and $L^r$ de la Vallée Poussin
   kernel estimates (`AddCircle.norm_valleePoussinKernel_le_ten`,
   `AddCircle.eLpNorm_valleePoussinKernel_le`) combined with Young's convolution inequality to yield
   band-limited inequalities `AddCircle.eLpNorm_le_of_fourierCoeff_eq_zero_Icc`,
   `AddCircle.eLpNorm_lp_le_of_fourierCoeff_eq_zero_Icc`, `AddCircle.eLpNorm_ofReal_band_le`, and
   `AddCircle.eLpNorm_lp_real_band_le`.

## Main declarations

* `AddCircle.harmBlock`, `AddCircle.harmBlockLp`, `AddCircle.coeFn_harmBlockLp`,
  `AddCircle.norm_sum_Ioc_smul_harmBlockLp_le`,
  `AddCircle.exists_norm_sum_Ioc_smul_harmBlockLp_le`,
  `AddCircle.norm_sum_Icc_smul_harmBlockLp_le`,
  `AddCircle.exists_norm_sum_Icc_smul_harmBlockLp_le`,
  `AddCircle.phaseShiftLp`, `AddCircle.exists_norm_phaseShiftLp_le`
* `AddCircle.norm_valleePoussinKernel_le_ten`, `AddCircle.eLpNorm_valleePoussinKernel_le`,
  `AddCircle.eLpNorm_le_of_fourierCoeff_eq_zero_Icc`,
  `AddCircle.eLpNorm_lp_le_of_fourierCoeff_eq_zero_Icc`,
  `AddCircle.eLpNorm_ofReal_band_le`, `AddCircle.eLpNorm_lp_real_band_le`

## References

* Alexander Kushpel, *Optimal linear approximation and isometric extensions*, arXiv:2402.05475
  (2024) (source licensed under CC0 1.0).
-/

public section

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Convolution ENNReal NNReal Topology

namespace AddCircle

/-! ### 1. Stechkin Monotone Multiplier Bounds and Real Phase Shifts -/

section StechkinAndPhaseShift
variable {T : ℝ} [Fact (0 < T)]

private lemma integrable_of_continuous {E : Type*} [NormedAddCommGroup E]
    {f : AddCircle T → E} (hf : Continuous f) : Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma eLpNorm_ofReal {f : AddCircle T → ℝ} (hf : AEStronglyMeasurable f haarAddCircle)
    (p : ℝ≥0∞) : eLpNorm (fun x ↦ (f x : ℂ)) p haarAddCircle = eLpNorm f p haarAddCircle :=
  eLpNorm_congr_norm_ae (Complex.continuous_ofReal.comp_aestronglyMeasurable hf) hf
    (Eventually.of_forall fun _ ↦ by simp)

private lemma eLpNorm_fourier_mul (m : ℤ) {f : AddCircle T → ℂ}
    (hf : AEStronglyMeasurable f haarAddCircle) (p : ℝ≥0∞) :
    eLpNorm (fun x ↦ fourier m x * f x) p haarAddCircle = eLpNorm f p haarAddCircle :=
  eLpNorm_congr_norm_ae ((fourier m).continuous.aestronglyMeasurable.mul hf) hf
    (Eventually.of_forall fun _ ↦ by simp)

private lemma fourierCoeff_ofReal_neg (f : AddCircle T → ℝ) (k : ℤ) :
    fourierCoeff (fun y ↦ (f y : ℂ)) (-k) = conj (fourierCoeff (fun y ↦ (f y : ℂ)) k) := by
  simp only [fourierCoeff, smul_eq_mul, ← integral_conj]
  refine integral_congr_ae (Eventually.of_forall fun _ ↦ ?_)
  dsimp only; rw [map_mul, ← fourier_neg, neg_neg, Complex.conj_ofReal]

private lemma ae_eq_of_forall_fourierCoeff_eq {f g : AddCircle T → ℂ}
    (hf : Integrable f haarAddCircle) (hg : Integrable g haarAddCircle)
    (h : ∀ k : ℤ, fourierCoeff f k = fourierCoeff g k) : f =ᵐ[haarAddCircle] g := by
  have hfc (k : ℤ) : fourierCoeff (f - g) k = 0 := by
    rw [show f - g = f + (-1 : ℂ) • g by ext; simp [sub_eq_add_neg],
      congr_fun (fourierCoeff_add hf (hg.smul (-1))) k, Pi.add_apply,
      fourierCoeff_const_smul, smul_eq_mul, h k]; ring
  have htend := tendsto_eLpNorm_circleCesaroMean_sub (T := T) le_rfl ENNReal.one_ne_top
    (memLp_one_iff_integrable.mpr (hf.sub hg))
  have hsimp (N : ℕ) : eLpNorm (circleCesaroMean N (f - g) - (f - g)) 1 haarAddCircle =
      eLpNorm (f - g) 1 haarAddCircle := by
    rw [show circleCesaroMean N (f - g) = 0 by ext; rw [circleCesaroMean_eq_sum]; simp [hfc],
      show (0 : AddCircle T → ℂ) - (f - g) = -(f - g) by ext; simp, eLpNorm_neg]
  simp_rw [hsimp] at htend
  exact ((eLpNorm_eq_zero_iff one_ne_zero).mp
    (tendsto_nhds_unique tendsto_const_nhds htend)).mono fun _ hx ↦ sub_eq_zero.mp hx

/-- The `k`-th real harmonic block `A_k(f)`: the mean `f̂(0).re` at `k = 0`, and
`a_k cos(k ·) + b_k sin(k ·)` for `k ≥ 1`. -/
def harmBlock (k : ℕ) (f : AddCircle T → ℝ) (x : AddCircle T) : ℝ :=
  if k = 0 then (fourierCoeff (fun y ↦ (f y : ℂ)) 0).re
  else realCosCoeff f k * realFourierCos T k x + realSinCoeff f k * realFourierSin T k x

theorem harmBlock_def (k : ℕ) (f : AddCircle T → ℝ) :
    harmBlock k f = fun x ↦ if k = 0 then (fourierCoeff (fun y ↦ (f y : ℂ)) 0).re
      else realCosCoeff f k * realFourierCos T k x + realSinCoeff f k * realFourierSin T k x := by
  rfl

@[simp, grind =] theorem harmBlock_apply (k : ℕ) (f : AddCircle T → ℝ) (x : AddCircle T) :
    harmBlock k f x = if k = 0 then (fourierCoeff (fun y ↦ (f y : ℂ)) 0).re
      else realCosCoeff f k * realFourierCos T k x + realSinCoeff f k * realFourierSin T k x := by
  rfl

@[fun_prop] theorem continuous_harmBlock (k : ℕ) (f : AddCircle T → ℝ) :
    Continuous (harmBlock k f) := by rw [harmBlock_def]; split_ifs <;> fun_prop

/-- The `k`-th real harmonic block bundled in `Lp ℝ p (haarAddCircle (T := T))`. -/
def harmBlockLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ) (f : Lp ℝ p (haarAddCircle (T := T))) :
    Lp ℝ p (haarAddCircle (T := T)) :=
  ContinuousMap.toLp p haarAddCircle ℝ ⟨harmBlock k f, continuous_harmBlock k f⟩

/-- Almost-everywhere evaluation of `AddCircle.harmBlockLp`. -/
theorem coeFn_harmBlockLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℕ)
    (f : Lp ℝ p (haarAddCircle (T := T))) :
    ⇑(harmBlockLp k f) =ᵐ[haarAddCircle] harmBlock k f :=
  ContinuousMap.coeFn_toLp haarAddCircle ⟨harmBlock k f, continuous_harmBlock k f⟩

private lemma harmBlockLp_eq_sub_realFourierPartialSumLp {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) {k : ℕ} (hk : 1 ≤ k) (f : Lp ℝ p (haarAddCircle (T := T))) :
    harmBlockLp k f = realFourierPartialSumLp T p hp1 hp_top k f -
      realFourierPartialSumLp T p hp1 hp_top (k - 1) f := by
  apply Lp.ext
  filter_upwards [coeFn_harmBlockLp k f,
    Lp.coeFn_sub (realFourierPartialSumLp T p hp1 hp_top k f)
      (realFourierPartialSumLp T p hp1 hp_top (k - 1) f),
    coeFn_realFourierPartialSumLp (T := T) p hp1 hp_top k f,
    coeFn_realFourierPartialSumLp (T := T) p hp1 hp_top (k - 1) f] with x h1 h2 h3 h4
  have hk0 : k ≠ 0 := by omega
  rw [h1, h2, Pi.sub_apply, h3, h4, harmBlock_apply,
    ite_eq_right_iff.mpr (fun h ↦ absurd h hk0),
    realFourierPartialSum_apply, realFourierPartialSum_apply,
    show Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_sub_cancel_right]

private lemma abel_sum_Icc {E : Type*} [AddCommGroup E] [Module ℝ E]
    (a : ℕ → ℝ) (S : ℕ → E) (A B : ℕ) (hAB : A ≤ B) :
    ∑ k ∈ Finset.Icc A B, a k • (S k - S (k - 1)) =
      a B • S B - a A • S (A - 1) + ∑ k ∈ Finset.Ico A B, (a k - a (k + 1)) • S k := by
  induction B, hAB using Nat.le_induction with
  | base =>
    rw [Finset.Icc_self, Finset.sum_singleton, Finset.Ico_self, Finset.sum_empty, smul_sub,
      add_zero]
  | succ m hm ih =>
    rw [show Finset.Icc A (m + 1) = insert (m + 1) (Finset.Icc A m) by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), ih,
      show Finset.Ico A (m + 1) = insert m (Finset.Ico A m) by
          ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.add_sub_cancel, smul_sub, sub_smul]; abel

private lemma norm_abel_Icc_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℕ → ℝ} {S : ℕ → E} {A B : ℕ} (hAB : A ≤ B) {K : ℝ} (hS : ∀ k, ‖S k‖ ≤ K)
    (haA : 0 ≤ a A) (haB : 0 ≤ a B) :
    ‖∑ k ∈ Finset.Icc A B, a k • (S k - S (k - 1))‖ ≤
      (a B + a A + ∑ k ∈ Finset.Ico A B, |a k - a (k + 1)|) * K := by
  rw [abel_sum_Icc a S A B hAB]
  have hsm (c : ℝ) (u : E) (hu : ‖u‖ ≤ K) : ‖c • u‖ ≤ |c| * K := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hu (abs_nonneg c)
  calc ‖a B • S B - a A • S (A - 1) + ∑ k ∈ Finset.Ico A B, (a k - a (k + 1)) • S k‖
      ≤ (‖a B • S B‖ + ‖a A • S (A - 1)‖) +
          ∑ k ∈ Finset.Ico A B, ‖(a k - a (k + 1)) • S k‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) (norm_sum_le _ _))
    _ ≤ (|a B| * K + |a A| * K) + ∑ k ∈ Finset.Ico A B, |a k - a (k + 1)| * K :=
        add_le_add (add_le_add (hsm _ _ (hS B)) (hsm _ _ (hS (A - 1))))
          (Finset.sum_le_sum fun k _ ↦ hsm _ _ (hS k))
    _ = (a B + a A + ∑ k ∈ Finset.Ico A B, |a k - a (k + 1)|) * K := by
        rw [abs_of_nonneg haB, abs_of_nonneg haA, ← Finset.sum_mul]; ring

/-- **Stechkin decreasing multiplier bound** (explicit constant form). -/
theorem norm_sum_Ioc_smul_harmBlockLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {C : ℝ} (hCS : ∀ k : ℕ, ‖realFourierPartialSumLp T p hp1 hp_top k‖ ≤ C)
    {N M : ℕ} (hNM : N < M) {ψ : ℕ → ℝ} (hψ_nonneg : ∀ k ∈ Finset.Ioc N M, 0 ≤ ψ k)
    (hψ_anti : AntitoneOn ψ (Set.Ioc N M)) (f : Lp ℝ p (haarAddCircle (T := T))) :
    ‖∑ k ∈ Finset.Ioc N M, ψ k • harmBlockLp k f‖ ≤ 2 * C * ψ (N + 1) * ‖f‖ := by
  have hIoc : Finset.Ioc N M = Finset.Icc (N + 1) M := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hIoc, Finset.sum_congr rfl fun k hk ↦ by
    have hk1 : 1 ≤ k := by have := Finset.mem_Icc.mp hk; omega
    rw [harmBlockLp_eq_sub_realFourierPartialSumLp hp1 hp_top hk1 f]]
  refine (norm_abel_Icc_le (Nat.succ_le_of_lt hNM)
    (fun k ↦ ((realFourierPartialSumLp T p hp1 hp_top k).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (hCS k) (norm_nonneg f)))
    (hψ_nonneg _ (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩))
    (hψ_nonneg _ (Finset.mem_Ioc.mpr ⟨hNM, le_rfl⟩))).trans_eq ?_
  have hsum : ∑ k ∈ Finset.Ico (N + 1) M, |ψ k - ψ (k + 1)| = ψ (N + 1) - ψ M := by
    have h := Finset.sum_Ico_sub ψ (Nat.succ_le_of_lt hNM); rw [Nat.succ_eq_add_one] at h
    have h1 : ∑ k ∈ Finset.Ico (N + 1) M, |ψ k - ψ (k + 1)| =
        -(∑ k ∈ Finset.Ico (N + 1) M, (ψ (k + 1) - ψ k)) := by
      rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [Finset.mem_Ico] at hk
      rw [abs_of_nonneg (sub_nonneg.mpr (hψ_anti ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
        (Nat.le_succ k)))]; ring
    linarith
  rw [hsum]; ring

/-- **Stechkin increasing multiplier bound** (explicit constant form). -/
theorem norm_sum_Icc_smul_harmBlockLp_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞)
    {C : ℝ} (hCS : ∀ k : ℕ, ‖realFourierPartialSumLp T p hp1 hp_top k‖ ≤ C)
    {A B : ℕ} (hA : 1 ≤ A) (hAB : A ≤ B) {μ : ℕ → ℝ} (hμ_nonneg : ∀ k ∈ Finset.Icc A B, 0 ≤ μ k)
    (hμ_mono : MonotoneOn μ (Set.Icc A B)) (f : Lp ℝ p (haarAddCircle (T := T))) :
    ‖∑ k ∈ Finset.Icc A B, μ k • harmBlockLp k f‖ ≤ 2 * C * μ B * ‖f‖ := by
  rw [Finset.sum_congr rfl fun k hk ↦ by
    have hk1 : 1 ≤ k := by have := Finset.mem_Icc.mp hk; omega
    rw [harmBlockLp_eq_sub_realFourierPartialSumLp hp1 hp_top hk1 f]]
  refine (norm_abel_Icc_le hAB
    (fun k ↦ ((realFourierPartialSumLp T p hp1 hp_top k).le_opNorm f).trans
      (mul_le_mul_of_nonneg_right (hCS k) (norm_nonneg f)))
    (hμ_nonneg _ (Finset.mem_Icc.mpr ⟨le_rfl, hAB⟩))
    (hμ_nonneg _ (Finset.mem_Icc.mpr ⟨hAB, le_rfl⟩))).trans_eq ?_
  have hsum : ∑ k ∈ Finset.Ico A B, |μ k - μ (k + 1)| = μ B - μ A := by
    rw [← Finset.sum_Ico_sub μ hAB]; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [Finset.mem_Ico] at hk
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
      (hμ_mono ⟨hk.1, hk.2.le⟩ ⟨by omega, hk.2⟩ (Nat.le_succ k)))]
  rw [hsum]; ring

end StechkinAndPhaseShift

section StechkinExplicitT
variable (T : ℝ) [Fact (0 < T)]

/-- **Stechkin decreasing multiplier bound** on `Lp ℝ p (haarAddCircle (T := T))` (`1 < p < ∞`). -/
theorem exists_norm_sum_Ioc_smul_harmBlockLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N M : ℕ}, N < M → ∀ {ψ : ℕ → ℝ},
      (∀ k ∈ Finset.Ioc N M, 0 ≤ ψ k) → AntitoneOn ψ (Set.Ioc N M) →
      ∀ f : Lp ℝ p (haarAddCircle (T := T)),
        ‖∑ k ∈ Finset.Ioc N M, ψ k • harmBlockLp k f‖ ≤ 2 * C * ψ (N + 1) * ‖f‖ := by
  obtain ⟨C, hC_pos, hCS⟩ := exists_norm_realFourierPartialSumLp_le T p hp1 hp_top
  exact ⟨C, hC_pos, fun {N M} hNM {ψ} hψ0 hψa f ↦
    norm_sum_Ioc_smul_harmBlockLp_le hp1 hp_top hCS hNM hψ0 hψa f⟩

/-- **Stechkin increasing multiplier bound** on `Lp ℝ p (haarAddCircle (T := T))` (`1 < p < ∞`). -/
theorem exists_norm_sum_Icc_smul_harmBlockLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ {A B : ℕ}, 1 ≤ A → A ≤ B → ∀ {μ : ℕ → ℝ},
      (∀ k ∈ Finset.Icc A B, 0 ≤ μ k) → MonotoneOn μ (Set.Icc A B) →
      ∀ f : Lp ℝ p (haarAddCircle (T := T)),
        ‖∑ k ∈ Finset.Icc A B, μ k • harmBlockLp k f‖ ≤ 2 * C * μ B * ‖f‖ := by
  obtain ⟨C, hC_pos, hCS⟩ := exists_norm_realFourierPartialSumLp_le T p hp1 hp_top
  exact ⟨C, hC_pos, fun {A B} hA hAB {μ} hμ0 hμm f ↦
    norm_sum_Icc_smul_harmBlockLp_le hp1 hp_top hCS hA hAB hμ0 hμm f⟩

/-- **Real fractional phase-shift operator** `cos(βπ/2) • id + sin(βπ/2) • H̃` on
`Lp ℝ p (haarAddCircle (T := T))` (`1 < p < ∞`). -/
def phaseShiftLp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (β : ℝ) :
    Lp ℝ p (haarAddCircle (T := T)) →L[ℝ] Lp ℝ p (haarAddCircle (T := T)) :=
  Real.cos (β * Real.pi / 2) • ContinuousLinearMap.id ℝ (Lp ℝ p (haarAddCircle (T := T))) +
    Real.sin (β * Real.pi / 2) • realConjugateLp T p hp1 hp_top

theorem phaseShiftLp_def (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) (β : ℝ) :
    phaseShiftLp T p hp1 hp_top β =
      Real.cos (β * Real.pi / 2) • ContinuousLinearMap.id ℝ (Lp ℝ p (haarAddCircle (T := T))) +
        Real.sin (β * Real.pi / 2) • realConjugateLp T p hp1 hp_top := by rfl

@[simp, grind =] theorem phaseShiftLp_apply (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p)
    (hp_top : p ≠ ∞) (β : ℝ) (f : Lp ℝ p (haarAddCircle (T := T))) :
    phaseShiftLp T p hp1 hp_top β f =
      Real.cos (β * Real.pi / 2) • f +
        Real.sin (β * Real.pi / 2) • realConjugateLp T p hp1 hp_top f := by rfl

/-- **Uniform $L^p$ operator-norm bound for real phase-shift operators** across all `β : ℝ`
(`1 < p < ∞`). -/
theorem exists_norm_phaseShiftLp_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp1 : 1 < p) (hp_top : p ≠ ∞) :
    ∃ C : ℝ, 0 < C ∧ ∀ β : ℝ, ‖phaseShiftLp T p hp1 hp_top β‖ ≤ C := by
  refine ⟨1 + ‖realConjugateLp T p hp1 hp_top‖, by positivity, fun β ↦ ?_⟩
  rw [phaseShiftLp_def]
  calc ‖Real.cos (β * Real.pi / 2) •
          ContinuousLinearMap.id ℝ (Lp ℝ p (haarAddCircle (T := T))) +
        Real.sin (β * Real.pi / 2) • realConjugateLp T p hp1 hp_top‖
      ≤ |Real.cos (β * Real.pi / 2)| *
          ‖ContinuousLinearMap.id ℝ (Lp ℝ p (haarAddCircle (T := T)))‖ +
        |Real.sin (β * Real.pi / 2)| * ‖realConjugateLp T p hp1 hp_top‖ :=
        (norm_add_le _ _).trans_eq <| by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    _ ≤ 1 * 1 + 1 * ‖realConjugateLp T p hp1 hp_top‖ :=
        add_le_add (mul_le_mul (Real.abs_cos_le_one _) ContinuousLinearMap.norm_id_le
          (norm_nonneg _) zero_le_one)
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one _) (norm_nonneg _))
    _ = 1 + ‖realConjugateLp T p hp1 hp_top‖ := by ring

end StechkinExplicitT

/-! ### 2. Shifted Nikolskii Inequality on `AddCircle T` -/

section ShiftedNikolskii
variable {T : ℝ} [hT : Fact (0 < T)]

omit hT in
private lemma norm_circleFejerKernel_le (N : ℕ) (x : AddCircle T) :
    ‖circleFejerKernel N x‖ ≤ 2 * (N : ℝ) := by
  rw [circleFejerKernel_def]
  calc ‖∑ k ∈ Finset.Ioo (-(N : ℤ)) N, ((1 - |(k : ℝ)| / (N : ℝ) : ℝ) : ℂ) * fourier k x‖
      ≤ ∑ _k ∈ Finset.Ioo (-(N : ℤ)) N, (1 : ℝ) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, fourier_apply, Circle.norm_coe, mul_one]
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp at hk
        · have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr hN
          have hk' := Finset.mem_Ioo.mp hk
          have habs : |(k : ℝ)| ≤ N :=
            abs_le.mpr ⟨by exact_mod_cast hk'.1.le, by exact_mod_cast hk'.2.le⟩
          rw [abs_of_nonneg (sub_nonneg.mpr ((div_le_one hNp).mpr habs))]
          linarith [div_nonneg (abs_nonneg (k : ℝ)) hNp.le]
    _ ≤ 2 * (N : ℝ) := by
        rcases Nat.eq_zero_or_pos N with rfl | hN
        · simp
        · simp only [Finset.sum_const, Int.card_Ioo, sub_neg_eq_add, nsmul_eq_mul, mul_one]
          exact_mod_cast (by omega : ((N : ℤ) + N - 1).toNat ≤ 2 * N)

omit hT in
/-- Pointwise bound `‖valleePoussinKernel N x‖ ≤ 10 * (N : ℝ)` on `AddCircle T`. -/
theorem norm_valleePoussinKernel_le_ten (N : ℕ) (x : AddCircle T) :
    ‖valleePoussinKernel (T := T) N x‖ ≤ 10 * (N : ℝ) := by
  rw [valleePoussinKernel_apply]
  calc ‖2 * circleFejerKernel (2 * N) x - circleFejerKernel N x‖
      ≤ 2 * ‖circleFejerKernel (2 * N) x‖ + ‖circleFejerKernel N x‖ :=
        (norm_sub_le _ _).trans_eq <| by rw [norm_mul, Complex.norm_ofNat]
    _ ≤ 2 * (2 * ((2 * N : ℕ) : ℝ)) + 2 * (N : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_circleFejerKernel_le (2 * N) x) (by norm_num))
          (norm_circleFejerKernel_le N x)
    _ = 10 * (N : ℝ) := by push_cast; ring

/-- $L^r$ norm bound for the de la Vallée Poussin kernel (`1 ≤ r ≤ ∞`):
`‖valleePoussinKernel N‖_r ≤ 10 * (N + 1)^(1 - 1/r)`. -/
theorem eLpNorm_valleePoussinKernel_le (N : ℕ) {r : ℝ≥0∞} (hr : 1 ≤ r) :
    eLpNorm (valleePoussinKernel (T := T) N) r haarAddCircle ≤
      ENNReal.ofReal (10 * ((N : ℝ) + 1) ^ (1 - 1 / r.toReal)) := by
  have hV_cont : Continuous (valleePoussinKernel (T := T) N) := continuous_valleePoussinKernel N
  have hpt (x : AddCircle T) :
      ‖valleePoussinKernel (T := T) N x‖ₑ ≤ ENNReal.ofReal (10 * ((N : ℝ) + 1)) := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal ((norm_valleePoussinKernel_le_ten N x).trans (by linarith))
  rcases eq_or_ne r ∞ with rfl | hr_top
  · rw [eLpNorm_exponent_top hV_cont.aestronglyMeasurable]
    simp only [ENNReal.toReal_top, div_zero, sub_zero, Real.rpow_one]
    exact eLpNormEssSup_le_of_ae_eNorm_bound (Eventually.of_forall hpt)
  · have hr1 : 1 ≤ r.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hr_top hr
    have hr_pos : 0 < r.toReal := by positivity
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (zero_lt_one.trans_le hr).ne' hr_top
      hV_cont.aestronglyMeasurable]
    simp_rw [show ∀ x : AddCircle T, ‖valleePoussinKernel (T := T) N x‖ₑ ^ r.toReal =
        ‖valleePoussinKernel (T := T) N x‖ₑ *
          ‖valleePoussinKernel (T := T) N x‖ₑ ^ (r.toReal - 1) from fun x ↦ by
      conv_lhs => rw [show r.toReal = 1 + (r.toReal - 1) by ring]
      rw [ENNReal.rpow_add_of_nonneg 1 (r.toReal - 1) zero_le_one (sub_nonneg.mpr hr1),
        ENNReal.rpow_one]]
    have h1_le : eLpNorm (valleePoussinKernel (T := T) N) 1 haarAddCircle ≤ ENNReal.ofReal 10 := by
      rw [eLpNorm_one_eq_lintegral_eNorm hV_cont.aestronglyMeasurable,
        ← ofReal_integral_norm_eq_lintegral_eNorm (integrable_of_continuous hV_cont)]
      exact ENNReal.ofReal_le_ofReal ((integral_norm_valleePoussinKernel_le N).trans (by norm_num))
    calc (∫⁻ x : AddCircle T, ‖valleePoussinKernel (T := T) N x‖ₑ *
            ‖valleePoussinKernel (T := T) N x‖ₑ ^ (r.toReal - 1) ∂haarAddCircle) ^ (1 / r.toReal)
        ≤ (eLpNorm (valleePoussinKernel (T := T) N) 1 haarAddCircle *
            (ENNReal.ofReal (10 * ((N : ℝ) + 1))) ^ (r.toReal - 1)) ^ (1 / r.toReal) := by
          rw [eLpNorm_one_eq_lintegral_eNorm hV_cont.aestronglyMeasurable,
            ← lintegral_mul_const' (μ := haarAddCircle) _ _
              (ENNReal.rpow_ne_top_of_nonneg (sub_nonneg.mpr hr1) ENNReal.ofReal_ne_top)]
          gcongr with x; exact hpt x
      _ ≤ (ENNReal.ofReal 10 *
            (ENNReal.ofReal (10 * ((N : ℝ) + 1))) ^ (r.toReal - 1)) ^ (1 / r.toReal) := by gcongr
      _ = ENNReal.ofReal (10 * ((N : ℝ) + 1) ^ (1 - 1 / r.toReal)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (sub_nonneg.mpr hr1),
            ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul (by positivity),
            show (r.toReal - 1) * (1 / r.toReal) = 1 - 1 / r.toReal by field_simp [hr_pos.ne'],
            Real.mul_rpow (by positivity) (by positivity), ← mul_assoc,
            ← Real.rpow_add (by positivity : (0 : ℝ) < 10),
            show 1 / r.toReal + (1 - 1 / r.toReal) = 1 by ring, Real.rpow_one]

private lemma fourierCoeff_fourier_mul_valleePoussin (a : ℤ) (N : ℕ) (k : ℤ) :
    fourierCoeff (fun x : AddCircle T ↦ fourier a x * valleePoussinKernel (T := T) N x) k =
      (valleePoussinWeight N (k - a) : ℂ) := by
  rw [← fourierCoeff_valleePoussinKernel (T := T) N (k - a)]
  simp only [fourierCoeff, smul_eq_mul]
  congr 1; ext x; rw [neg_sub, sub_eq_add_neg, fourier_add]; ring

private lemma eLpNorm_le_of_conv_kernel {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r)
    (hpqr : p⁻¹ + r⁻¹ = 1 + q⁻¹) {W : AddCircle T → ℂ} (hW_cont : Continuous W)
    {g : AddCircle T → ℂ} (hg : MemLp g p haarAddCircle)
    (hconv : circleConv W g =ᵐ[haarAddCircle] g) :
    eLpNorm g q haarAddCircle ≤ eLpNorm W r haarAddCircle * eLpNorm g p haarAddCircle := by
  rw [← eLpNorm_congr_ae hconv, circleConv_eq_convolution]
  calc eLpNorm (W ⋆[ContinuousLinearMap.lsmul ℂ ℂ, haarAddCircle] g) q haarAddCircle
      ≤ ‖ContinuousLinearMap.lsmul ℂ ℂ (E := ℂ)‖ₑ * eLpNorm W r haarAddCircle *
          eLpNorm g p haarAddCircle :=
        MeasureTheory.eLpNorm_convolution_le_of_inv_add_inv_eq
          (ContinuousLinearMap.lsmul ℂ ℂ) hr hp (by rw [add_comm]; exact hpqr)
          hW_cont.aestronglyMeasurable hg.aestronglyMeasurable
    _ ≤ 1 * eLpNorm W r haarAddCircle * eLpNorm g p haarAddCircle := by
        gcongr; exact ContinuousLinearMap.opENorm_lsmul_le
    _ = eLpNorm W r haarAddCircle * eLpNorm g p haarAddCircle := by rw [one_mul]

private lemma exists_young_exponent {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) :
    ∃ r : ℝ≥0∞, 1 ≤ r ∧ p⁻¹ + r⁻¹ = 1 + q⁻¹ ∧
      1 - 1 / r.toReal = 1 / p.toReal - 1 / q.toReal := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le (hp.trans hpq)).ne'
  have hp_inv_le : p.toReal⁻¹ ≤ 1 := by
    rcases eq_or_ne p ∞ with rfl | hp_top
    · simp
    · exact inv_le_one_of_one_le₀ (ENNReal.toReal_one ▸ ENNReal.toReal_mono hp_top hp)
  have hq_inv_le_p : q.toReal⁻¹ ≤ p.toReal⁻¹ := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · simp
    · have hp_top : p ≠ ∞ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq_top)).ne
      exact inv_anti₀ (ENNReal.toReal_pos hp0 hp_top) (ENNReal.toReal_mono hq_top hpq)
  set s : ℝ := 1 + q.toReal⁻¹ - p.toReal⁻¹
  have hs0 : 0 ≤ s := by dsimp [s]; linarith [show 0 ≤ q.toReal⁻¹ by positivity]
  have hs1 : s ≤ 1 := by dsimp [s]; linarith
  have hp_eq : p⁻¹ = ENNReal.ofReal p.toReal⁻¹ := by
    rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hp0)]
  have hq_eq : q⁻¹ = ENNReal.ofReal q.toReal⁻¹ := by
    rw [← ENNReal.toReal_inv, ENNReal.ofReal_toReal (ENNReal.inv_ne_top.mpr hq0)]
  refine ⟨(ENNReal.ofReal s)⁻¹,
    ENNReal.one_le_inv.mpr ((ENNReal.ofReal_le_ofReal hs1).trans_eq ENNReal.ofReal_one), ?_, ?_⟩
  · rw [inv_inv, hp_eq, hq_eq, ← ENNReal.ofReal_add (by positivity) hs0,
      show p.toReal⁻¹ + s = 1 + q.toReal⁻¹ by dsimp [s]; ring,
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one]
  · rcases eq_or_lt_of_le hs0 with hs_zero | hs_pos
    · rw [← hs_zero, ENNReal.ofReal_zero, ENNReal.inv_zero, ENNReal.toReal_top]
      dsimp [s] at hs_zero; simp only [div_zero, sub_zero, one_div]; linarith
    · rw [← ENNReal.ofReal_inv_of_pos hs_pos, ENNReal.toReal_ofReal (by positivity),
        one_div, inv_inv]; dsimp [s]; ring

private lemma two_mul_rpow_le_two_mul {M x : ℝ} (hM : 0 ≤ M) (hx1 : x ≤ 1) :
    (2 * M) ^ x ≤ 2 * M ^ x := by
  rw [Real.mul_rpow (by positivity) hM]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num) hx1).trans_eq (Real.rpow_one 2))
    (Real.rpow_nonneg hM x)

/-- **Shifted Nikolskii inequality** on `AddCircle T` (`1 ≤ p ≤ q ≤ ∞`): if `g ∈ Lᵖ(AddCircle T, ℂ)`
has `fourierCoeff g k = 0` for all `k ∉ Finset.Icc (a - N) (a + N)`, then
`‖g‖_q ≤ 20 * (N + 1)^(1/p - 1/q) * ‖g‖_p`. -/
theorem eLpNorm_le_of_fourierCoeff_eq_zero_Icc {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q)
    (a : ℤ) (N : ℕ) {g : AddCircle T → ℂ} (hg : MemLp g p haarAddCircle)
    (hsupp : ∀ k : ℤ, k ∉ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)) → fourierCoeff g k = 0) :
    eLpNorm g q haarAddCircle ≤
      ENNReal.ofReal (20 * ((N : ℝ) + 1) ^ (1 / p.toReal - 1 / q.toReal)) *
        eLpNorm g p haarAddCircle := by
  let W : AddCircle T → ℂ := fun x ↦ fourier a x * valleePoussinKernel (T := T) (N + 1) x
  have hW_cont : Continuous W := (fourier a).continuous.mul (continuous_valleePoussinKernel (N + 1))
  have hconv : circleConv W g =ᵐ[haarAddCircle] g := by
    refine ae_eq_of_forall_fourierCoeff_eq
      (integrable_of_continuous (continuous_circleConv_left hW_cont (hg.integrable hp)))
      (hg.integrable hp) fun k ↦ ?_
    rw [fourierCoeff_circleConv_mul (integrable_of_continuous hW_cont) (hg.integrable hp) k,
      fourierCoeff_fourier_mul_valleePoussin]
    by_cases hk : k ∈ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ))
    · rw [Finset.mem_Icc] at hk
      have habs : |((k - a : ℤ) : ℝ)| ≤ ((N + 1 : ℕ) : ℝ) := by
        rw [← Int.cast_abs, ← Nat.cast_natAbs]; exact_mod_cast (by omega : (k - a).natAbs ≤ N + 1)
      rw [valleePoussinWeight_of_abs_le (by omega) habs, Complex.ofReal_one, one_mul]
    · rw [hsupp k hk, mul_zero]
  obtain ⟨r, hr1, hpqr, hexp⟩ := exists_young_exponent hp hpq
  refine (eLpNorm_le_of_conv_kernel hp hr1 hpqr hW_cont hg hconv).trans ?_
  rw [eLpNorm_fourier_mul a (continuous_valleePoussinKernel (N + 1)).aestronglyMeasurable]
  refine mul_le_mul_of_nonneg_right
    ((eLpNorm_valleePoussinKernel_le (T := T) (N + 1) hr1).trans ?_) bot_le
  rw [← hexp]; refine ENNReal.ofReal_le_ofReal ?_
  have hexp_nn : 0 ≤ 1 - 1 / r.toReal := by
    rcases eq_or_ne r ∞ with rfl | hr_top
    · simp
    · have hr1' : 1 ≤ r.toReal := ENNReal.toReal_one ▸ ENNReal.toReal_mono hr_top hr1
      linarith [(div_le_one (lt_of_lt_of_le zero_lt_one hr1')).mpr hr1']
  have hexp_le1 : 1 - 1 / r.toReal ≤ 1 := by linarith [show 0 ≤ 1 / r.toReal by positivity]
  calc 10 * (((N + 1 : ℕ) : ℝ) + 1) ^ (1 - 1 / r.toReal)
      ≤ 10 * (2 * ((N : ℝ) + 1)) ^ (1 - 1 / r.toReal) :=
        mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (by positivity) (by push_cast; linarith) hexp_nn) (by norm_num)
    _ ≤ 10 * (2 * ((N : ℝ) + 1) ^ (1 - 1 / r.toReal)) :=
        mul_le_mul_of_nonneg_left (two_mul_rpow_le_two_mul (by positivity) hexp_le1) (by norm_num)
    _ = 20 * ((N : ℝ) + 1) ^ (1 - 1 / r.toReal) := by ring

/-- Bundled `Lp` form of `AddCircle.eLpNorm_le_of_fourierCoeff_eq_zero_Icc` (`1 ≤ p ≤ q ≤ ∞`). -/
theorem eLpNorm_lp_le_of_fourierCoeff_eq_zero_Icc {p q : ℝ≥0∞} [hp : Fact (1 ≤ p)]
    (hpq : p ≤ q) (a : ℤ) (N : ℕ) (g : Lp ℂ p (haarAddCircle (T := T)))
    (hsupp : ∀ k : ℤ, k ∉ Finset.Icc (a - (N : ℤ)) (a + (N : ℤ)) → fourierCoeff g k = 0) :
    eLpNorm g q haarAddCircle ≤
      ENNReal.ofReal (20 * ((N : ℝ) + 1) ^ (1 / p.toReal - 1 / q.toReal)) *
        eLpNorm g p haarAddCircle :=
  eLpNorm_le_of_fourierCoeff_eq_zero_Icc hp.out hpq a N (Lp.memLp g) hsupp

/-- **Real-valued frequency-band Nikolskii inequality** on `AddCircle T` (`1 ≤ p ≤ q ≤ ∞`):
if `g ∈ Lᵖ(AddCircle T, ℝ)` has vanishing real cosine and sine Fourier coefficients outside
`Finset.Icc A B` (`A ≤ B`), then `‖g‖_q ≤ 40 * (B - A + 1)^(1/p - 1/q) * ‖g‖_p`. -/
theorem eLpNorm_ofReal_band_le {p q : ℝ≥0∞} (hp : 1 ≤ p) (hpq : p ≤ q) {A B : ℕ} (hAB : A ≤ B)
    {g : AddCircle T → ℝ} (hg : MemLp g p haarAddCircle)
    (hcos : ∀ k : ℕ, k ∉ Finset.Icc A B → realCosCoeff g k = 0)
    (hsin : ∀ k : ℕ, k ∉ Finset.Icc A B → realSinCoeff g k = 0) :
    eLpNorm g q haarAddCircle ≤
      ENNReal.ofReal (40 * ((B - A + 1 : ℕ) : ℝ) ^ (1 / p.toReal - 1 / q.toReal)) *
        eLpNorm g p haarAddCircle := by
  let gℂ : AddCircle T → ℂ := fun x ↦ (g x : ℂ)
  have hgℂ_mem : MemLp gℂ p haarAddCircle := hg.ofReal
  have hfc_supp (m : ℤ) (hm : m.natAbs ∉ Finset.Icc A B) : fourierCoeff gℂ m = 0 := by
    have hnat : fourierCoeff gℂ (m.natAbs : ℤ) = 0 := Complex.ext
      (by have h := hcos m.natAbs hm; simp only [realCosCoeff_def, Complex.zero_re] at h ⊢
          linarith)
      (by have h := hsin m.natAbs hm; simp only [realSinCoeff_def, Complex.zero_im] at h ⊢
          linarith)
    rcases le_or_gt 0 m with hm0 | hm_neg
    · rwa [Int.natAbs_of_nonneg hm0] at hnat
    · rw [← show (-((m.natAbs : ℕ) : ℤ)) = m by omega, fourierCoeff_ofReal_neg g m.natAbs, hnat,
        map_zero]
  set N : ℕ := B - A; set M : ℕ := N + 1
  have hexp_nn : 0 ≤ 1 / p.toReal - 1 / q.toReal := by
    rcases eq_or_ne q ∞ with rfl | hq_top
    · simp
    · have hp_top : p ≠ ∞ := (hpq.trans_lt (lt_top_iff_ne_top.mpr hq_top)).ne
      simpa only [one_div] using sub_nonneg.mpr
        (inv_anti₀ (ENNReal.toReal_pos (zero_lt_one.trans_le hp).ne' hp_top)
          (ENNReal.toReal_mono hq_top hpq))
  have hexp_le1 : 1 / p.toReal - 1 / q.toReal ≤ 1 := by
    have hinv1 : 1 / p.toReal ≤ 1 := by
      rcases eq_or_ne p ∞ with rfl | hp_top
      · simp
      · rw [one_div]
        exact inv_le_one_of_one_le₀ (ENNReal.toReal_one ▸ ENNReal.toReal_mono hp_top hp)
    linarith [show 0 ≤ 1 / q.toReal by positivity]
  rw [← eLpNorm_ofReal hg.aestronglyMeasurable q, ← eLpNorm_ofReal hg.aestronglyMeasurable p,
    show ((B - A + 1 : ℕ) : ℝ) = (M : ℝ) from rfl]
  rcases le_or_gt A N with hAN | hNA
  · refine (eLpNorm_le_of_fourierCoeff_eq_zero_Icc (T := T) hp hpq 0 B hgℂ_mem
      fun k hk ↦ hfc_supp k fun hmem ↦ by rw [Finset.mem_Icc] at hmem hk; omega).trans ?_
    refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) bot_le
    have hB1 : ((B : ℝ) + 1) ^ (1 / p.toReal - 1 / q.toReal) ≤
        2 * (M : ℝ) ^ (1 / p.toReal - 1 / q.toReal) :=
      (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (by dsimp [M, N]; omega : B + 1 ≤ 2 * M)) hexp_nn).trans
        (two_mul_rpow_le_two_mul (by positivity) hexp_le1)
    linarith
  · let W : AddCircle T → ℂ :=
      fun x ↦ (fourier (A : ℤ) x + fourier (-(A : ℤ)) x) * valleePoussinKernel (T := T) M x
    have hW_cont : Continuous W :=
      ((fourier (A : ℤ)).continuous.add (fourier (-(A : ℤ))).continuous).mul
        (continuous_valleePoussinKernel M)
    have hfc_W (k : ℤ) : fourierCoeff W k =
        ((valleePoussinWeight M (k - (A : ℤ)) +
          valleePoussinWeight M (k + (A : ℤ)) : ℝ) : ℂ) := by
      rw [show W = (fun x ↦ fourier (A : ℤ) x * valleePoussinKernel (T := T) M x) +
            (fun x ↦ fourier (-(A : ℤ)) x * valleePoussinKernel (T := T) M x) by
              ext x; simp [W, add_mul],
        congr_fun (fourierCoeff_add (integrable_of_continuous (by fun_prop))
          (integrable_of_continuous (by fun_prop))) k, Pi.add_apply,
        fourierCoeff_fourier_mul_valleePoussin, fourierCoeff_fourier_mul_valleePoussin,
        sub_neg_eq_add, Complex.ofReal_add]
    have hconv : circleConv W gℂ =ᵐ[haarAddCircle] gℂ := by
      refine ae_eq_of_forall_fourierCoeff_eq
        (integrable_of_continuous (continuous_circleConv_left hW_cont (hgℂ_mem.integrable hp)))
        (hgℂ_mem.integrable hp) fun k ↦ ?_
      rw [fourierCoeff_circleConv_mul (integrable_of_continuous hW_cont) (hgℂ_mem.integrable hp) k,
        hfc_W]
      by_cases hk : k.natAbs ∈ Finset.Icc A B
      · rw [Finset.mem_Icc] at hk
        rcases le_or_gt 0 k with hk0 | hk_neg
        · have h1 : |((k - (A : ℤ) : ℤ) : ℝ)| ≤ (M : ℝ) := by
            rw [← Int.cast_abs, ← Nat.cast_natAbs]
            exact_mod_cast (by dsimp [M, N]; omega : (k - (A : ℤ)).natAbs ≤ M)
          have h2 : 2 * (M : ℝ) ≤ |((k + (A : ℤ) : ℤ) : ℝ)| := by
            rw [← Int.cast_abs, ← Nat.cast_natAbs]
            exact_mod_cast (by dsimp [M, N]; omega : 2 * M ≤ (k + (A : ℤ)).natAbs)
          rw [valleePoussinWeight_of_abs_le (by omega) h1,
            valleePoussinWeight_of_two_mul_le_abs M h2]; simp
        · have h1 : 2 * (M : ℝ) ≤ |((k - (A : ℤ) : ℤ) : ℝ)| := by
            rw [← Int.cast_abs, ← Nat.cast_natAbs]
            exact_mod_cast (by dsimp [M, N]; omega : 2 * M ≤ (k - (A : ℤ)).natAbs)
          have h2 : |((k + (A : ℤ) : ℤ) : ℝ)| ≤ (M : ℝ) := by
            rw [← Int.cast_abs, ← Nat.cast_natAbs]
            exact_mod_cast (by dsimp [M, N]; omega : (k + (A : ℤ)).natAbs ≤ M)
          rw [valleePoussinWeight_of_two_mul_le_abs M h1,
            valleePoussinWeight_of_abs_le (by omega) h2]; simp
      · rw [hfc_supp k hk, mul_zero]
    obtain ⟨r, hr1, hpqr, hexp⟩ := exists_young_exponent hp hpq
    have hW_le : eLpNorm W r haarAddCircle ≤
        2 * eLpNorm (valleePoussinKernel (T := T) M) r haarAddCircle := by
      rw [show W = (fun x ↦ fourier (A : ℤ) x * valleePoussinKernel (T := T) M x) +
            (fun x ↦ fourier (-(A : ℤ)) x * valleePoussinKernel (T := T) M x) from
            funext fun x ↦ by simp [W, add_mul]]
      refine (eLpNorm_add_le hr1).trans ((add_le_add
        (eLpNorm_fourier_mul (A : ℤ)
          (continuous_valleePoussinKernel M).aestronglyMeasurable r).le
        (eLpNorm_fourier_mul (-(A : ℤ))
          (continuous_valleePoussinKernel M).aestronglyMeasurable r).le).trans_eq
        (two_mul _).symm)
    refine (eLpNorm_le_of_conv_kernel hp hr1 hpqr hW_cont hgℂ_mem hconv).trans
      ((mul_le_mul_of_nonneg_right hW_le bot_le).trans ?_)
    have hV := eLpNorm_valleePoussinKernel_le (T := T) M hr1; rw [hexp] at hV
    have hpow_le : ((M : ℝ) + 1) ^ (1 / p.toReal - 1 / q.toReal) ≤
        2 * (M : ℝ) ^ (1 / p.toReal - 1 / q.toReal) :=
      (Real.rpow_le_rpow (by positivity)
        (by exact_mod_cast (by dsimp [M]; omega : M + 1 ≤ 2 * M)) hexp_nn).trans
        (two_mul_rpow_le_two_mul (by positivity) hexp_le1)
    calc 2 * eLpNorm (valleePoussinKernel (T := T) M) r haarAddCircle * eLpNorm gℂ p haarAddCircle
        ≤ 2 * ENNReal.ofReal (10 * ((M : ℝ) + 1) ^ (1 / p.toReal - 1 / q.toReal)) *
            eLpNorm gℂ p haarAddCircle := by gcongr
      _ ≤ ENNReal.ofReal (40 * (M : ℝ) ^ (1 / p.toReal - 1 / q.toReal)) *
            eLpNorm gℂ p haarAddCircle := by
          refine mul_le_mul_of_nonneg_right ?_ bot_le
          rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Bundled `Lp` form of `AddCircle.eLpNorm_ofReal_band_le` (`1 ≤ p ≤ q ≤ ∞`). -/
theorem eLpNorm_lp_real_band_le {p q : ℝ≥0∞} [hp : Fact (1 ≤ p)] (hpq : p ≤ q)
    {A B : ℕ} (hAB : A ≤ B) (g : Lp ℝ p (haarAddCircle (T := T)))
    (hcos : ∀ k : ℕ, k ∉ Finset.Icc A B → realCosCoeff g k = 0)
    (hsin : ∀ k : ℕ, k ∉ Finset.Icc A B → realSinCoeff g k = 0) :
    eLpNorm g q haarAddCircle ≤
      ENNReal.ofReal (40 * ((B - A + 1 : ℕ) : ℝ) ^ (1 / p.toReal - 1 / q.toReal)) *
        eLpNorm g p haarAddCircle :=
  eLpNorm_ofReal_band_le hp.out hpq hAB (Lp.memLp g) hcos hsin

end ShiftedNikolskii
end AddCircle

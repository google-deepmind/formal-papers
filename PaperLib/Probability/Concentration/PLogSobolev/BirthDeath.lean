module

public import PaperLib.Probability.Concentration.DiscreteHardy.Defs
public import PaperLib.Probability.LogSobolev.Entropy
public import PaperLib.Probability.Concentration.PLogSobolev.Kernel
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Probability.Concentration.DiscreteHardy.Miclo
import PaperLib.Probability.Concentration.DiscreteHardy.Tails
import Mathlib.Probability.Moments.MGFAnalytic
import TauCeti.Probability.Distributions.Geometric.Basic

/-!
# Birth–Death Generators, `p`-Energies, and Herbst Poisson Tails
This module develops the birth–death generator `PaperLib.ProbabilityTheory.birthDeathGenerator`,
its `L²(μ)` domain `PaperLib.ProbabilityTheory.InBirthDeathGeneratorDomain`, summation by parts
`PaperLib.ProbabilityTheory.birthDeathDirichletForm_eq_neg_integral_mul_generator`, the birth–death
`p`-energies `PaperLib.ProbabilityTheory.birthDeathPEnergy` /
`PaperLib.ProbabilityTheory.birthDeathExtPEnergy`, the birth–death `p`-log-Sobolev inequality
`PaperLib.ProbabilityTheory.SatisfiesBirthDeathPLogSobolev` (with finite-jump/Dirichlet-form
equivalences and Mossel–Oleszkiewicz–Sen hierarchy), the discrete Herbst Poisson tail theorem, and
explicit positive and separation examples.

## Main declarations

* `PaperLib.ProbabilityTheory.birthDeathGenerator`,
  `PaperLib.ProbabilityTheory.InBirthDeathGeneratorDomain`,
  `PaperLib.ProbabilityTheory.birthDeathDirichletForm_eq_neg_integral_mul_generator`,
  `PaperLib.ProbabilityTheory.integral_birthDeathGenerator_eq_zero`: generator, domain `ℋ_L`, and
  integration by parts `ℰ(f, g) = - ∫ f Lg dμ`.
* `PaperLib.ProbabilityTheory.birthDeathExtPEnergy`,
  `PaperLib.ProbabilityTheory.birthDeathPEnergy`,
  `PaperLib.ProbabilityTheory.birthDeathPEnergy_eq_dirichletForm_of_ne_one`,
  `PaperLib.ProbabilityTheory.birthDeathDirichletForm_sqrt_eq`,
  `PaperLib.ProbabilityTheory.birthDeathPEnergy_one_eq_dirichletForm`: birth–death `p`-energies and
  Dirichlet-form bridges.
* `PaperLib.ProbabilityTheory.SatisfiesBirthDeathPLogSobolev`,
  `PaperLib.ProbabilityTheory.satisfiesBirthDeathPLogSobolev_zero_iff`,
  `PaperLib.ProbabilityTheory.satisfiesBirthDeathPLogSobolev_iff_of_ne_zero`,
  `PaperLib.ProbabilityTheory.satisfiesBirthDeathPLogSobolev_iff_forall_hasFiniteJumps`,
  `PaperLib.ProbabilityTheory.satisfiesBirthDeathPLogSobolev_iff_forall_integrable_mul_log`,
  `PaperLib.ProbabilityTheory.satisfiesBirthDeathPLogSobolev_one_iff_dirichlet`,
  `PaperLib.ProbabilityTheory.satisfiesBirthDeathPLogSobolev_iff_dirichlet_of_ne_one`,
  `PaperLib.ProbabilityTheory.SatisfiesBirthDeathPLogSobolev.satisfiesBirthDeathPoincare`,
  `PaperLib.ProbabilityTheory.SatisfiesBirthDeathPLogSobolev.mono_exponent`,
  `PaperLib.ProbabilityTheory.SatisfiesBirthDeathPLogSobolev.of_one_lt_le`: birth–death `p`-LS
  inequalities, domain equivalences, and Mossel–Oleszkiewicz–Sen comparison.
* `PaperLib.ProbabilityTheory.exp_sub_one_div_sq_integral_le`,
  `PaperLib.ProbabilityTheory.exp_sub_one_div_sq_integral_le_neg_holderConjReal`,
  `PaperLib.ProbabilityTheory.integrable_exp_mul_natCast_of_satisfiesBirthDeathPLogSobolev`,
  `PaperLib.ProbabilityTheory.exists_poisson_tail_of_satisfiesBirthDeathPLogSobolev`,
  `PaperLib.ProbabilityTheory.exists_pos_mul_log_le_log_one_div_measureReal_Ici`: exponential
  ratio integral estimate, exponential moment integrability, and Herbst Poisson tails
  (`p ∈ (0, 1]`).
* `PaperLib.ProbabilityTheory.twoPointNatMeasure`,
  `PaperLib.ProbabilityTheory.satisfiesBirthDeathPLogSobolev_twoPointNatMeasure`,
  `PaperLib.ProbabilityTheory.not_satisfiesBirthDeathPLogSobolev_geometricMeasure`,
  `PaperLib.ProbabilityTheory.not_satisfiesBirthDeathPLogSobolev_telescopingNatMeasure`:
  explicit positive and separation examples.

## References

* Bartłomiej Polaczyk, *$P$-log-Sobolev inequalities on $\mathbb{N}$*, arXiv:2309.01263 (2023)
  (CC BY 4.0). -/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped ENNReal NNReal Topology unitInterval

namespace PaperLib.ProbabilityTheory

/-! ### Birth–death generator and summation by parts -/

section Generator

/-- Nearest-neighbor birth–death Markov generator on `(ℕ, μ)`. -/
def birthDeathGenerator (μ : Measure ℕ) (f : ℕ → ℝ) (k : ℕ) : ℝ :=
  birthDeathDiff f k -
    if k = 0 then 0 else (μ.real {k - 1} / μ.real {k}) * birthDeathDiff f (k - 1)

/-- Explicit defining equation for `PaperLib.ProbabilityTheory.birthDeathGenerator`. -/
theorem birthDeathGenerator_def (μ : Measure ℕ) (f : ℕ → ℝ) (k : ℕ) :
    birthDeathGenerator μ f k = birthDeathDiff f k -
      if k = 0 then 0 else (μ.real {k - 1} / μ.real {k}) * birthDeathDiff f (k - 1) := by rfl

@[simp, grind =] theorem birthDeathGenerator_zero (μ : Measure ℕ) (f : ℕ → ℝ) :
    birthDeathGenerator μ f 0 = birthDeathDiff f 0 := by simp [birthDeathGenerator_def]

@[simp, grind =] theorem birthDeathGenerator_succ (μ : Measure ℕ) (f : ℕ → ℝ) (k : ℕ) :
    birthDeathGenerator μ f (k + 1) =
      birthDeathDiff f (k + 1) - (μ.real {k} / μ.real {k + 1}) * birthDeathDiff f k := by
  simp [birthDeathGenerator_def]

@[simp] theorem birthDeathGenerator_const (μ : Measure ℕ) (c : ℝ) (k : ℕ) :
    birthDeathGenerator μ (fun _ ↦ c) k = 0 := by cases k <;> simp

/-- If `f` is constant from `N` onward, `birthDeathGenerator μ f k = 0` for `k ≥ N + 1`. -/
theorem birthDeathGenerator_eq_zero_of_eq_on_Ici (μ : Measure ℕ) {f : ℕ → ℝ} {N k : ℕ}
    (hf : ∀ m ≥ N, f m = f N) (hk : N + 1 ≤ k) : birthDeathGenerator μ f k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [birthDeathGenerator_succ, birthDeathDiff_eq_zero_of_eq_on_Ici hf (by omega),
    birthDeathDiff_eq_zero_of_eq_on_Ici hf (by omega)]; ring

/-- Applying `PaperLib.ProbabilityTheory.birthDeathGenerator` preserves `HasFiniteJumps`. -/
theorem HasFiniteJumps.birthDeathGenerator (μ : Measure ℕ) {f : ℕ → ℝ}
    (hf : HasFiniteJumps f) : HasFiniteJumps (birthDeathGenerator μ f) := by
  obtain ⟨N, hN⟩ := hasFiniteJumps_iff.mp hf
  refine hasFiniteJumps_iff.mpr ⟨N + 1, fun k hk ↦ ?_⟩
  rw [birthDeathGenerator_eq_zero_of_eq_on_Ici μ hN hk,
    birthDeathGenerator_eq_zero_of_eq_on_Ici μ hN le_rfl]

/-- Generator domain `ℋ_L = { g ∈ ℋ : Lg ∈ L²(μ) }`. -/
def InBirthDeathGeneratorDomain (μ : Measure ℕ) (g : ℕ → ℝ) : Prop :=
  InBirthDeathDirichletDomain μ g ∧ MemLp (birthDeathGenerator μ g) 2 μ

/-- Explicit unfolding of `PaperLib.ProbabilityTheory.InBirthDeathGeneratorDomain`. -/
theorem inBirthDeathGeneratorDomain_def (μ : Measure ℕ) (g : ℕ → ℝ) :
    InBirthDeathGeneratorDomain μ g =
      (InBirthDeathDirichletDomain μ g ∧ MemLp (birthDeathGenerator μ g) 2 μ) := by rfl

/-- Characterization of `PaperLib.ProbabilityTheory.InBirthDeathGeneratorDomain`. -/
theorem inBirthDeathGeneratorDomain_iff {μ : Measure ℕ} {g : ℕ → ℝ} :
    InBirthDeathGeneratorDomain μ g ↔
      InBirthDeathDirichletDomain μ g ∧ MemLp (birthDeathGenerator μ g) 2 μ := by rfl

/-- Constant functions lie in `PaperLib.ProbabilityTheory.InBirthDeathGeneratorDomain` for finite
`μ`. -/
theorem inBirthDeathGeneratorDomain_const {μ : Measure ℕ} [IsFiniteMeasure μ] (c : ℝ) :
    InBirthDeathGeneratorDomain μ (fun _ ↦ c) :=
  ⟨inBirthDeathDirichletDomain_const c,
    (show birthDeathGenerator μ (fun _ ↦ c) = 0 from funext (birthDeathGenerator_const μ c)) ▸
      MemLp.zero⟩

/-- Finite-jump functions belong to `PaperLib.ProbabilityTheory.InBirthDeathGeneratorDomain`. -/
theorem HasFiniteJumps.inBirthDeathGeneratorDomain {μ : Measure ℕ} [IsFiniteMeasure μ]
    {g : ℕ → ℝ} (hg : HasFiniteJumps g) : InBirthDeathGeneratorDomain μ g :=
  ⟨hg.inBirthDeathDirichletDomain, (HasFiniteJumps.birthDeathGenerator μ hg).memLp 2⟩

private lemma integral_eq_tsum_measureReal {μ : Measure ℕ} [IsFiniteMeasure μ] (h : ℕ → ℝ) :
    ∫ k, h k ∂μ = ∑' k : ℕ, h k * μ.real {k} := by
  conv_lhs => rw [← Measure.sum_smul_dirac μ]
  rw [integral_sum_dirac fun k ↦ measure_ne_top μ {k}]
  congr 1 with k; rw [smul_eq_mul, mul_comm, measureReal_def]

private lemma summable_mul_measureReal_of_integrable {μ : Measure ℕ} [IsFiniteMeasure μ]
    {h : ℕ → ℝ} (hh : Integrable h μ) : Summable (fun k : ℕ ↦ h k * μ.real {k}) := by
  rw [← Measure.sum_smul_dirac μ,
    integrable_sum_dirac_iff fun k ↦ measure_ne_top μ {k}] at hh
  exact Summable.of_norm (hh.congr fun k ↦ by
    rw [Real.norm_eq_abs, mul_comm (h k), norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg measureReal_nonneg, measureReal_def])

/-- **Integration by parts for the birth–death Dirichlet form**: for any fully supported finite
measure `μ` on `ℕ`, `f ∈ ℋ`, and `g ∈ ℋ_L`,
`ℰ(f, g) = - ∫ k, f k * birthDeathGenerator μ g k ∂μ`. -/
theorem birthDeathDirichletForm_eq_neg_integral_mul_generator {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {f g : ℕ → ℝ} (hf : InBirthDeathDirichletDomain μ f)
    (hg : InBirthDeathGeneratorDomain μ g) :
    birthDeathDirichletForm μ f g = -∫ k, f k * birthDeathGenerator μ g k ∂μ := by
  have htel (N : ℕ) :
      ∑ k ∈ Finset.range (N + 1), f k * birthDeathGenerator μ g k * μ.real {k} =
        f N * birthDeathDiff g N * μ.real {N} -
          ∑ k ∈ Finset.range N, birthDeathDiff f k * birthDeathDiff g k * μ.real {k} := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hμ : μ.real {N + 1} ≠ 0 :=
        (ENNReal.toReal_pos (hsupp (N + 1)) (measure_ne_top μ {N + 1})).ne'
      have hsucc : birthDeathGenerator μ g (N + 1) * μ.real {N + 1} =
          birthDeathDiff g (N + 1) * μ.real {N + 1} - birthDeathDiff g N * μ.real {N} := by
        rw [birthDeathGenerator_succ]; field_simp [hμ]
      rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, mul_assoc (f (N + 1)), hsucc]
      simp only [birthDeathDiff_apply]; ring
  have htend_lhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1),
      f k * birthDeathGenerator μ g k * μ.real {k})
      atTop (𝓝 (∫ k, f k * birthDeathGenerator μ g k ∂μ)) := by
    rw [integral_eq_tsum_measureReal]
    exact (summable_mul_measureReal_of_integrable
      (hf.memLp.integrable_mul hg.2)).hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have htend_rhs : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N,
      birthDeathDiff f k * birthDeathDiff g k * μ.real {k})
      atTop (𝓝 (birthDeathDirichletForm μ f g)) := by
    rw [birthDeathDirichletForm_def]
    exact (summable_birthDeathDiff_mul_of_inDomain hf hg.1).hasSum.tendsto_sum_nat
  have htend_bdry : Tendsto (fun N : ℕ ↦ f N * birthDeathDiff g N * μ.real {N}) atTop (𝓝 0) := by
    have hf2 : Summable (fun N : ℕ ↦ f N ^ 2 * μ.real {N}) := by
      simpa only [Pi.pow_apply] using summable_mul_measureReal_of_integrable hf.memLp.integrable_sq
    have hbd_tend : Tendsto (fun N : ℕ ↦
        (f N ^ 2 * μ.real {N} + birthDeathDiff g N ^ 2 * μ.real {N}) / 2) atTop (𝓝 0) := by
      simpa using (hf2.tendsto_atTop_zero.add hg.1.summable.tendsto_atTop_zero).div_const 2
    refine squeeze_zero_norm (fun N ↦ ?_) hbd_tend
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg measureReal_nonneg]
    have hamgm : |f N| * |birthDeathDiff g N| ≤ (f N ^ 2 + birthDeathDiff g N ^ 2) / 2 := by
      nlinarith [sq_nonneg (|f N| - |birthDeathDiff g N|), sq_abs (f N),
        sq_abs (birthDeathDiff g N)]
    linarith [mul_le_mul_of_nonneg_right hamgm (measureReal_nonneg (μ := μ) (s := {N}))]
  rw [funext htel] at htend_lhs
  linarith [tendsto_nhds_unique htend_lhs (htend_bdry.sub htend_rhs)]

/-- Every `g ∈ ℋ_L` satisfies `∫ k, birthDeathGenerator μ g k ∂μ = 0`. -/
theorem integral_birthDeathGenerator_eq_zero {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {g : ℕ → ℝ} (hg : InBirthDeathGeneratorDomain μ g) :
    ∫ k, birthDeathGenerator μ g k ∂μ = 0 := by
  have h := birthDeathDirichletForm_eq_neg_integral_mul_generator hsupp
    (inBirthDeathDirichletDomain_const 1) hg
  simp only [birthDeathDirichletForm_const_left, one_mul] at h; linarith

end Generator

/-! ### Birth–death `p`-energy and Dirichlet-form bridges -/

section PEnergy

/-- Extended `[0, ∞]`-valued birth–death `p`-energy. -/
def birthDeathExtPEnergy (μ : Measure ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (pLogSobolevBivar p (f k) (f (k + 1)) * μ.real {k})

/-- Explicit defining equation for `PaperLib.ProbabilityTheory.birthDeathExtPEnergy`. -/
theorem birthDeathExtPEnergy_def (μ : Measure ℕ) (p : ℝ) (f : ℕ → ℝ) :
    birthDeathExtPEnergy μ p f =
      ∑' k : ℕ, ENNReal.ofReal (pLogSobolevBivar p (f k) (f (k + 1)) * μ.real {k}) := by rfl

/-- Real-valued birth–death `p`-energy `ℰ_p^{bd}(f)`. -/
def birthDeathPEnergy (μ : Measure ℕ) (p : ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, pLogSobolevBivar p (f k) (f (k + 1)) * μ.real {k}

/-- Explicit defining equation for `PaperLib.ProbabilityTheory.birthDeathPEnergy`. -/
theorem birthDeathPEnergy_def (μ : Measure ℕ) (p : ℝ) (f : ℕ → ℝ) :
    birthDeathPEnergy μ p f =
      ∑' k : ℕ, pLogSobolevBivar p (f k) (f (k + 1)) * μ.real {k} := by rfl

@[simp] theorem birthDeathExtPEnergy_const (μ : Measure ℕ) (p c : ℝ) :
    birthDeathExtPEnergy μ p (fun _ ↦ c) = 0 := by simp [birthDeathExtPEnergy_def]

@[simp] theorem birthDeathPEnergy_const (μ : Measure ℕ) (p c : ℝ) :
    birthDeathPEnergy μ p (fun _ ↦ c) = 0 := by simp [birthDeathPEnergy_def]

/-- Kernel representation `ℰ_p^{bd}(f) = ∑_{k=0}^∞ f(k) H_p(f(k + 1) / f(k)) μ({k})`. -/
theorem birthDeathPEnergy_eq_tsum_kernel (μ : Measure ℕ) (p : ℝ) (f : ℕ → ℝ) :
    birthDeathPEnergy μ p f =
      ∑' k : ℕ, f k * pLogSobolevKernel p (f (k + 1) / f k) * μ.real {k} := by
  rw [birthDeathPEnergy_def]; simp_rw [pLogSobolevBivar_def]

/-- Nonnegativity of `PaperLib.ProbabilityTheory.birthDeathPEnergy` for `p ∈ (0, 2]` and
`f > 0`. -/
theorem birthDeathPEnergy_nonneg {μ : Measure ℕ} {p : ℝ} (hp : p ∈ Set.Ioc 0 2)
    {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) : 0 ≤ birthDeathPEnergy μ p f :=
  tsum_nonneg fun k ↦ mul_nonneg (pLogSobolevBivar_nonneg hp (hf k) (hf (k + 1))) measureReal_nonneg

/-- Summability of the birth–death `p`-energy series is equivalent to finiteness of
`PaperLib.ProbabilityTheory.birthDeathExtPEnergy` for `p ∈ (0, 2]` and `f > 0`. -/
theorem summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top {μ : Measure ℕ} {p : ℝ}
    (hp : p ∈ Set.Ioc 0 2) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) :
    Summable (fun k : ℕ ↦ pLogSobolevBivar p (f k) (f (k + 1)) * μ.real {k}) ↔
      birthDeathExtPEnergy μ p f < ⊤ := by
  rw [birthDeathExtPEnergy_def]
  have hnn (k : ℕ) : 0 ≤ pLogSobolevBivar p (f k) (f (k + 1)) * μ.real {k} :=
    mul_nonneg (pLogSobolevBivar_nonneg hp (hf k) (hf (k + 1))) measureReal_nonneg
  exact ⟨fun h ↦ h.tsum_ofReal_lt_top, fun h ↦ by
    simpa only [ENNReal.toReal_ofReal (hnn _)] using ENNReal.summable_toReal h.ne⟩

/-- Positive homogeneity of `PaperLib.ProbabilityTheory.birthDeathPEnergy` under `c > 0`. -/
theorem birthDeathPEnergy_const_mul (μ : Measure ℕ) (p : ℝ) {c : ℝ} (hc : 0 < c) (f : ℕ → ℝ) :
    birthDeathPEnergy μ p (fun k ↦ c * f k) = c * birthDeathPEnergy μ p f := by
  rw [birthDeathPEnergy_def, birthDeathPEnergy_def, ← tsum_mul_left]
  congr 1 with k; rw [pLogSobolevBivar_const_mul hc, mul_assoc]

/-- Finite-sum reduction of `PaperLib.ProbabilityTheory.birthDeathPEnergy` when `f` is constant
on `[N, ∞)`. -/
theorem birthDeathPEnergy_eq_sum_range_of_eq_on_Ici (μ : Measure ℕ) (p : ℝ)
    {f : ℕ → ℝ} {N : ℕ} (hf : ∀ k ≥ N, f k = f N) :
    birthDeathPEnergy μ p f =
      ∑ k ∈ Finset.range N, pLogSobolevBivar p (f k) (f (k + 1)) * μ.real {k} := by
  rw [birthDeathPEnergy_def]
  refine tsum_eq_sum fun k hk ↦ ?_
  have hkN : N ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
  rw [hf (k + 1) (by omega), hf k hkN, pLogSobolevBivar_self, zero_mul]

/-- Every finite-jump function has finite extended birth–death `p`-energy. -/
theorem HasFiniteJumps.birthDeathExtPEnergy_lt_top (μ : Measure ℕ) (p : ℝ) {f : ℕ → ℝ}
    (hf : HasFiniteJumps f) : birthDeathExtPEnergy μ p f < ⊤ := by
  obtain ⟨N, hN⟩ := hasFiniteJumps_iff.mp hf
  rw [birthDeathExtPEnergy_def, tsum_eq_sum (s := Finset.range N) fun k hk ↦ by
    have hkN : N ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    rw [hN (k + 1) (by omega), hN k hkN, pLogSobolevBivar_self, zero_mul, ENNReal.ofReal_zero]]
  exact ENNReal.sum_lt_top.mpr fun _ _ ↦ ENNReal.ofReal_lt_top

/-- Two-sided clamping contraction for `PaperLib.ProbabilityTheory.birthDeathExtPEnergy`. -/
theorem birthDeathExtPEnergy_clamp_le {μ : Measure ℕ} {p m M : ℝ} (hp : p ∈ Set.Ioc 0 2)
    (hm : 0 < m) (hmM : m ≤ M) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) :
    birthDeathExtPEnergy μ p (fun k ↦ max m (min M (f k))) ≤ birthDeathExtPEnergy μ p f :=
  tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (pLogSobolevBivar_clamp_le hp hm hmM (hf k) (hf (k + 1))) measureReal_nonneg)

/-- Two-sided clamping contraction for `PaperLib.ProbabilityTheory.birthDeathPEnergy`. -/
theorem birthDeathPEnergy_clamp_le {μ : Measure ℕ} {p m M : ℝ} (hp : p ∈ Set.Ioc 0 2)
    (hm : 0 < m) (hmM : m ≤ M) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    (hfin : birthDeathExtPEnergy μ p f < ⊤) :
    birthDeathPEnergy μ p (fun k ↦ max m (min M (f k))) ≤ birthDeathPEnergy μ p f :=
  ((summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hp
    fun _ ↦ lt_of_lt_of_le hm (le_max_left _ _)).mpr
      ((birthDeathExtPEnergy_clamp_le hp hm hmM hf).trans_lt hfin)).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right
      (pLogSobolevBivar_clamp_le hp hm hmM (hf k) (hf (k + 1))) measureReal_nonneg)
    ((summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hp hf).mpr hfin)

/-- Truncating `f` to `k ↦ f (min k N)` contracts
`PaperLib.ProbabilityTheory.birthDeathPEnergy`. -/
theorem birthDeathPEnergy_comp_min_le {μ : Measure ℕ} {p : ℝ} (hp : p ∈ Set.Ioc 0 2)
    {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (hfin : birthDeathExtPEnergy μ p f < ⊤) (N : ℕ) :
    birthDeathPEnergy μ p (fun k ↦ f (min k N)) ≤ birthDeathPEnergy μ p f := by
  rw [birthDeathPEnergy_eq_sum_range_of_eq_on_Ici μ p (N := N)
    fun k hk ↦ by rw [min_eq_right hk, min_self], birthDeathPEnergy_def,
    Finset.sum_congr rfl fun k hk ↦ by
      have hlt : k < N := Finset.mem_range.mp hk
      rw [min_eq_left hlt.le, min_eq_left hlt]]
  exact ((summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hp hf).mpr hfin).sum_le_tsum
    (Finset.range N) fun k _ ↦
      mul_nonneg (pLogSobolevBivar_nonneg hp (hf k) (hf (k + 1))) measureReal_nonneg

/-- Antitonicity of `p ↦ birthDeathExtPEnergy μ p f` on `(0, 2]` for positive `f`. -/
theorem antitoneOn_birthDeathExtPEnergy (μ : Measure ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) :
    AntitoneOn (fun p ↦ birthDeathExtPEnergy μ p f) (Set.Ioc 0 2) :=
  fun _ hp₁ _ hp₂ hp₁₂ ↦ tsum_le_tsum fun k ↦ ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
    (antitoneOn_pLogSobolevBivar (hf k) (hf (k + 1)) hp₁ hp₂ hp₁₂) measureReal_nonneg)

/-- Antitonicity `birthDeathPEnergy μ p f ≤ birthDeathPEnergy μ q f` for `0 < q ≤ p ≤ 2`. -/
theorem birthDeathPEnergy_le_of_le {μ : Measure ℕ} {q p : ℝ} (hq : q ∈ Set.Ioc 0 2)
    (hp : p ∈ Set.Ioc 0 2) (hqp : q ≤ p) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    (hfin : birthDeathExtPEnergy μ q f < ⊤) :
    birthDeathPEnergy μ p f ≤ birthDeathPEnergy μ q f :=
  ((summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hp hf).mpr
    ((antitoneOn_birthDeathExtPEnergy μ hf hq hp hqp).trans_lt hfin)).tsum_le_tsum
    (fun k ↦ mul_le_mul_of_nonneg_right
      (antitoneOn_pLogSobolevBivar (hf k) (hf (k + 1)) hq hp hqp) measureReal_nonneg)
    ((summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hq hf).mpr hfin)

/-- Normalized monotonicity `ℰ_q^{bd}(f) / (q q') ≤ ℰ_p^{bd}(f) / (p p')` for `1 < q ≤ p ≤ 2`. -/
theorem birthDeathPEnergy_div_le_of_le {μ : Measure ℕ} {q p : ℝ} (hq : q ∈ Set.Ioc 1 2)
    (hp : p ∈ Set.Ioc 1 2) (hqp : q ≤ p) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    (hfin : birthDeathExtPEnergy μ p f < ⊤) :
    birthDeathPEnergy μ q f / (q * holderConjReal q) ≤
      birthDeathPEnergy μ p f / (p * holderConjReal p) := by
  have hq02 : q ∈ Set.Ioc 0 2 := ⟨zero_lt_one.trans hq.1, hq.2⟩
  have hqq'_pos : 0 < q * holderConjReal q :=
    mul_pos hq02.1 (zero_lt_one.trans (one_lt_holderConjReal hq.1))
  have hterm_le (k : ℕ) :
      pLogSobolevBivar q (f k) (f (k + 1)) * μ.real {k} / (q * holderConjReal q) ≤
        pLogSobolevBivar p (f k) (f (k + 1)) * μ.real {k} / (p * holderConjReal p) := by
    rw [mul_div_right_comm, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (monotoneOn_pLogSobolevBivar_div (hf k) (hf (k + 1)) hq hp hqp) measureReal_nonneg
  have hsum_p_div := ((summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top
    ⟨zero_lt_one.trans hp.1, hp.2⟩ hf).mpr hfin).div_const (p * holderConjReal p)
  have hsum_q_div := Summable.of_nonneg_of_le (fun k ↦ div_nonneg (mul_nonneg
    (pLogSobolevBivar_nonneg hq02 (hf k) (hf (k + 1))) measureReal_nonneg) hqq'_pos.le)
    hterm_le hsum_p_div
  rw [birthDeathPEnergy_def, birthDeathPEnergy_def, ← tsum_div_const, ← tsum_div_const]
  exact hsum_q_div.tsum_le_tsum hterm_le hsum_p_div

/-- Bridge between `birthDeathPEnergy` and `birthDeathDirichletForm` for `p ∉ {0, 1}`. -/
theorem birthDeathPEnergy_eq_dirichletForm_of_ne_one (μ : Measure ℕ) {p : ℝ}
    (hp0 : p ≠ 0) (hp1 : p ≠ 1) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) :
    birthDeathPEnergy μ p f =
      p * holderConjReal p *
        birthDeathDirichletForm μ (fun k ↦ f k ^ p⁻¹) (fun k ↦ f k ^ (holderConjReal p)⁻¹) := by
  rw [birthDeathPEnergy_def, birthDeathDirichletForm_def, ← tsum_mul_left]
  congr 1 with k
  rw [pLogSobolevBivar_of_ne_one_eq hp0 hp1 (hf k) (hf (k + 1)), birthDeathDiff_apply,
    birthDeathDiff_apply]; ring

/-- When `f^{1/p}` and `f^{1/p'}` lie in `ℋ`, `birthDeathExtPEnergy μ p f < ⊤`. -/
theorem birthDeathExtPEnergy_lt_top_of_inBirthDeathDirichletDomain_of_ne_one {μ : Measure ℕ}
    {p : ℝ} (hp : p ∈ Set.Ioc 0 2) (hp1 : p ≠ 1) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k)
    (h1 : InBirthDeathDirichletDomain μ (fun k ↦ f k ^ p⁻¹))
    (h2 : InBirthDeathDirichletDomain μ (fun k ↦ f k ^ (holderConjReal p)⁻¹)) :
    birthDeathExtPEnergy μ p f < ⊤ :=
  (summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hp hf).mp
    (((summable_birthDeathDiff_mul_of_inDomain h1 h2).mul_left (p * holderConjReal p)).congr
      fun k ↦ by
        rw [pLogSobolevBivar_of_ne_one_eq hp.1.ne' hp1 (hf k) (hf (k + 1)), birthDeathDiff_apply,
          birthDeathDiff_apply]; ring)

private lemma pLogSobolevBivar_two_eq_four_mul_sq_sqrt_sub {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    pLogSobolevBivar 2 a b = 4 * (Real.sqrt b - Real.sqrt a) ^ 2 := by
  rw [pLogSobolevBivar_def, pLogSobolevKernel_two (div_pos hb ha).le, Real.sqrt_div hb.le]
  have hmul : Real.sqrt a * (Real.sqrt b / Real.sqrt a - 1) = Real.sqrt b - Real.sqrt a := by
    rw [mul_sub, mul_div_cancel₀ _ (Real.sqrt_pos.mpr ha).ne', mul_one]
  calc a * (4 * (Real.sqrt b / Real.sqrt a - 1) ^ 2)
      = 4 * (Real.sqrt a * (Real.sqrt b / Real.sqrt a - 1)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt ha.le]; ring
    _ = 4 * (Real.sqrt b - Real.sqrt a) ^ 2 := by rw [hmul]

/-- Quadratic Dirichlet-form identity `ℰ(√f, √f) = (1 / 4) ℰ_2^{bd}(f)` for `f > 0`. -/
theorem birthDeathDirichletForm_sqrt_eq (μ : Measure ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) :
    birthDeathDirichletForm μ (fun k ↦ Real.sqrt (f k)) (fun k ↦ Real.sqrt (f k)) =
      (1 / 4 : ℝ) * birthDeathPEnergy μ 2 f := by
  rw [birthDeathDirichletForm_def, birthDeathPEnergy_def, ← tsum_mul_left]
  congr 1 with k
  rw [pLogSobolevBivar_two_eq_four_mul_sq_sqrt_sub (hf k) (hf (k + 1)), birthDeathDiff_apply]; ring

/-- Dirichlet-form identity `ℰ_1^{bd}(f) = ℰ(f, \log f)` for `f > 0`. -/
theorem birthDeathPEnergy_one_eq_dirichletForm (μ : Measure ℕ) {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) :
    birthDeathPEnergy μ 1 f = birthDeathDirichletForm μ f (fun k ↦ Real.log (f k)) := by
  rw [birthDeathPEnergy_def, birthDeathDirichletForm_def]
  congr 1 with k
  rw [pLogSobolevBivar_one_eq (hf k) (hf (k + 1)), birthDeathDiff_apply, birthDeathDiff_apply]

/-- When `f` and `\log f` lie in `ℋ`, `birthDeathExtPEnergy μ 1 f < ⊤`. -/
theorem birthDeathExtPEnergy_one_lt_top_of_inBirthDeathDirichletDomain {μ : Measure ℕ}
    {f : ℕ → ℝ} (hf : ∀ k, 0 < f k) (h1 : InBirthDeathDirichletDomain μ f)
    (h2 : InBirthDeathDirichletDomain μ (fun k ↦ Real.log (f k))) :
    birthDeathExtPEnergy μ 1 f < ⊤ :=
  (summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top ⟨zero_lt_one, one_le_two⟩ hf).mp
    ((summable_birthDeathDiff_mul_of_inDomain h1 h2).congr fun k ↦ by
      rw [pLogSobolevBivar_one_eq (hf k) (hf (k + 1)), birthDeathDiff_apply, birthDeathDiff_apply])

end PEnergy

/-! ### Birth–death `p`-log-Sobolev inequalities and Mossel–Oleszkiewicz–Sen hierarchy -/

section PLogSobolevInequality

/-- Predicate asserting that `μ` satisfies the birth–death `p`-log-Sobolev inequality on `ℕ` with
constant `C > 0` (`p = 0`: `SatisfiesBirthDeathPoincare μ C`; `p ≠ 0`:
`Ent_μ(f) ≤ (C / 4) ℰ_p^{bd}(f)` with `f \log f ∈ L¹(μ)` on positive finite-energy functions). -/
def SatisfiesBirthDeathPLogSobolev (μ : Measure ℕ) (p C : ℝ) : Prop :=
  if p = 0 then 0 < C ∧ SatisfiesBirthDeathPoincare μ C
  else 0 < C ∧ ∀ f : ℕ → ℝ, (∀ k, 0 < f k) → Integrable f μ → birthDeathExtPEnergy μ p f < ⊤ →
    Integrable (fun k ↦ f k * Real.log (f k)) μ ∧ μ.entropy f ≤ (C / 4) * birthDeathPEnergy μ p f

/-- Explicit piecewise unfolding of
`PaperLib.ProbabilityTheory.SatisfiesBirthDeathPLogSobolev`. -/
theorem satisfiesBirthDeathPLogSobolev_def (μ : Measure ℕ) (p C : ℝ) :
    SatisfiesBirthDeathPLogSobolev μ p C =
      (if p = 0 then 0 < C ∧ SatisfiesBirthDeathPoincare μ C
      else 0 < C ∧ ∀ f : ℕ → ℝ, (∀ k, 0 < f k) → Integrable f μ →
        birthDeathExtPEnergy μ p f < ⊤ → Integrable (fun k ↦ f k * Real.log (f k)) μ ∧
          μ.entropy f ≤ (C / 4) * birthDeathPEnergy μ p f) := by rfl

@[simp, grind =] theorem satisfiesBirthDeathPLogSobolev_zero_iff {μ : Measure ℕ} {C : ℝ} :
    SatisfiesBirthDeathPLogSobolev μ 0 C ↔ 0 < C ∧ SatisfiesBirthDeathPoincare μ C := by
  rw [satisfiesBirthDeathPLogSobolev_def]; simp only [↓reduceIte]

/-- Characterization of `PaperLib.ProbabilityTheory.SatisfiesBirthDeathPLogSobolev` for
`p ≠ 0`. -/
theorem satisfiesBirthDeathPLogSobolev_iff_of_ne_zero {μ : Measure ℕ} {p C : ℝ} (hp0 : p ≠ 0) :
    SatisfiesBirthDeathPLogSobolev μ p C ↔
      0 < C ∧ ∀ f : ℕ → ℝ, (∀ k, 0 < f k) → Integrable f μ → birthDeathExtPEnergy μ p f < ⊤ →
        Integrable (fun k ↦ f k * Real.log (f k)) μ ∧
          μ.entropy f ≤ (C / 4) * birthDeathPEnergy μ p f := by
  rw [satisfiesBirthDeathPLogSobolev_def]; simp only [hp0, ↓reduceIte]

/-- Any birth–death `p`-log-Sobolev constant `C` is strictly positive. -/
theorem SatisfiesBirthDeathPLogSobolev.pos {μ : Measure ℕ} {p C : ℝ}
    (hLS : SatisfiesBirthDeathPLogSobolev μ p C) : 0 < C := by
  by_cases hp0 : p = 0
  · subst hp0; exact (satisfiesBirthDeathPLogSobolev_zero_iff.mp hLS).1
  · exact ((satisfiesBirthDeathPLogSobolev_iff_of_ne_zero hp0).mp hLS).1

/-- Applying `SatisfiesBirthDeathPLogSobolev` (`p ≠ 0`) yields `f \log f ∈ L¹(μ)`. -/
theorem SatisfiesBirthDeathPLogSobolev.integrable_mul_log {μ : Measure ℕ} {p C : ℝ}
    (hp0 : p ≠ 0) (hLS : SatisfiesBirthDeathPLogSobolev μ p C) {f : ℕ → ℝ}
    (hf_pos : ∀ k, 0 < f k) (hf_int : Integrable f μ) (hf_E : birthDeathExtPEnergy μ p f < ⊤) :
    Integrable (fun k ↦ f k * Real.log (f k)) μ :=
  ((satisfiesBirthDeathPLogSobolev_iff_of_ne_zero hp0).mp hLS).2 f hf_pos hf_int hf_E |>.1

/-- Applying `SatisfiesBirthDeathPLogSobolev` (`p ≠ 0`) yields `Ent_μ(f) ≤ (C / 4) ℰ_p^{bd}(f)`. -/
theorem SatisfiesBirthDeathPLogSobolev.entropy_le {μ : Measure ℕ} {p C : ℝ}
    (hp0 : p ≠ 0) (hLS : SatisfiesBirthDeathPLogSobolev μ p C) {f : ℕ → ℝ}
    (hf_pos : ∀ k, 0 < f k) (hf_int : Integrable f μ) (hf_E : birthDeathExtPEnergy μ p f < ⊤) :
    μ.entropy f ≤ (C / 4) * birthDeathPEnergy μ p f :=
  ((satisfiesBirthDeathPLogSobolev_iff_of_ne_zero hp0).mp hLS).2 f hf_pos hf_int hf_E |>.2

/-- Monotonicity of `SatisfiesBirthDeathPLogSobolev` in `C` for `p ∈ [0, 2]`. -/
theorem SatisfiesBirthDeathPLogSobolev.mono {μ : Measure ℕ} {p C C' : ℝ}
    (hp : p ∈ Set.Icc 0 2) (hLS : SatisfiesBirthDeathPLogSobolev μ p C) (hCC' : C ≤ C') :
    SatisfiesBirthDeathPLogSobolev μ p C' := by
  have hC' : 0 < C' := hLS.pos.trans_le hCC'
  rcases hp.1.eq_or_lt with rfl | hp_pos
  · rw [satisfiesBirthDeathPLogSobolev_zero_iff] at hLS ⊢; exact ⟨hC', hLS.2.mono hCC'⟩
  · rw [satisfiesBirthDeathPLogSobolev_iff_of_ne_zero hp_pos.ne'] at hLS ⊢
    exact ⟨hC', fun f hf_pos hf hi ↦ ⟨(hLS.2 f hf_pos hf hi).1, (hLS.2 f hf_pos hf hi).2.trans
      (mul_le_mul_of_nonneg_right (by linarith) (birthDeathPEnergy_nonneg ⟨hp_pos, hp.2⟩ hf_pos))⟩⟩

private lemma abs_mul_log_le_of_mem_Icc {m M x : ℝ} (hm : 0 < m) (hxm : m ≤ x) (hxM : x ≤ M) :
    |x * Real.log x| ≤ M * (|Real.log m| + |Real.log M|) := by
  have hx0 : 0 < x := lt_of_lt_of_le hm hxm
  rw [abs_mul, abs_of_pos hx0]
  have hlog : |Real.log x| ≤ |Real.log m| + |Real.log M| := abs_le.mpr
    ⟨by linarith [Real.log_le_log hm hxm, neg_abs_le (Real.log m), abs_nonneg (Real.log M)],
     by linarith [Real.log_le_log hx0 hxM, le_abs_self (Real.log M), abs_nonneg (Real.log m)]⟩
  exact mul_le_mul hxM hlog (abs_nonneg _) (hx0.le.trans hxM)

private lemma entropy_clamp_le_of_hasFiniteJumps {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {p C m M : ℝ} (hp : p ∈ Set.Ioc 0 2) (hm : 0 < m) (hmM : m ≤ M)
    (hJ : ∀ g : ℕ → ℝ, (∀ k, 0 < g k) → HasFiniteJumps g →
      μ.entropy g ≤ (C / 4) * birthDeathPEnergy μ p g)
    {f : ℕ → ℝ} (hf_pos : ∀ k, 0 < f k) (hf_E : birthDeathExtPEnergy μ p f < ⊤) (hC : 0 ≤ C) :
    μ.entropy (fun k ↦ max m (min M (f k))) ≤ (C / 4) * birthDeathPEnergy μ p f := by
  let c : ℕ → ℝ := fun k ↦ max m (min M (f k))
  have hc_bnd (k : ℕ) : m ≤ c k ∧ c k ≤ M := ⟨le_max_left _ _, max_le hmM (min_le_left _ _)⟩
  have hc_pos (k : ℕ) : 0 < c k := lt_of_lt_of_le hm (hc_bnd k).1
  have hseq_le (N : ℕ) : μ.entropy (fun k ↦ c (min k N)) ≤ (C / 4) * birthDeathPEnergy μ p f :=
    (hJ _ (fun k ↦ hc_pos (min k N))
      (hasFiniteJumps_iff.mpr ⟨N, fun k hk ↦ by simp [min_eq_right hk]⟩)).trans
      (mul_le_mul_of_nonneg_left ((birthDeathPEnergy_comp_min_le hp hc_pos
        ((birthDeathExtPEnergy_clamp_le hp hm hmM hf_pos).trans_lt hf_E) N).trans
        (birthDeathPEnergy_clamp_le hp hm hmM hf_pos hf_E)) (by linarith))
  have htend_c : Tendsto (fun N : ℕ ↦ ∫ k, c (min k N) ∂μ) atTop (𝓝 (∫ k, c k ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (integrable_const M)
      (fun N ↦ Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hc_pos _)]; exact (hc_bnd _).2)
      (Filter.Eventually.of_forall fun k ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop k).mono fun N hN ↦ by dsimp only; rw [min_eq_left hN]))
  have htend_clog : Tendsto (fun N : ℕ ↦ ∫ k, c (min k N) * Real.log (c (min k N)) ∂μ)
      atTop (𝓝 (∫ k, c k * Real.log (c k) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ M * (|Real.log m| + |Real.log M|))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (integrable_const _)
      (fun N ↦ Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs]; exact abs_mul_log_le_of_mem_Icc hm (hc_bnd _).1 (hc_bnd _).2)
      (Filter.Eventually.of_forall fun k ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop k).mono fun N hN ↦ by dsimp only; rw [min_eq_left hN]))
  have hc_pos_int : 0 < ∫ k, c k ∂μ := hm.trans_le ((by simp : m = ∫ _, m ∂μ).trans_le
    (integral_mono (integrable_const m) (Integrable.of_bound
      Measurable.of_discrete.aestronglyMeasurable M (Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hc_pos k)]; exact (hc_bnd k).2)) fun k ↦ (hc_bnd k).1))
  have htend_ent : Tendsto (fun N ↦ μ.entropy (fun k ↦ c (min k N))) atTop (𝓝 (μ.entropy c)) := by
    simp_rw [Measure.entropy_def]
    exact htend_clog.sub (htend_c.mul ((Real.continuousAt_log hc_pos_int.ne').tendsto.comp htend_c))
  exact le_of_tendsto htend_ent (Filter.Eventually.of_forall hseq_le)

/-- **Finite-jump equivalence**: for a probability measure `μ` on `ℕ`, `p ∈ (0, 2]`, and `C > 0`,
`SatisfiesBirthDeathPLogSobolev μ p C` holds iff `Ent_μ(f) ≤ (C / 4) ℰ_p^{bd}(f)` holds on all
positive finite-jump functions `f`. -/
theorem satisfiesBirthDeathPLogSobolev_iff_forall_hasFiniteJumps {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {p C : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    SatisfiesBirthDeathPLogSobolev μ p C ↔
      0 < C ∧ ∀ f : ℕ → ℝ, (∀ k, 0 < f k) → HasFiniteJumps f →
        μ.entropy f ≤ (C / 4) * birthDeathPEnergy μ p f := by
  rw [satisfiesBirthDeathPLogSobolev_iff_of_ne_zero hp.1.ne']
  refine and_congr_right fun hC ↦ ⟨fun h f hp hf ↦
      (h f hp hf.integrable (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ p hf)).2,
    fun hJ f hf_pos hf_int hf_E ↦ ?_⟩
  let m : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  let M : ℕ → ℝ := fun n ↦ (n : ℝ) + 1
  let g : ℕ → ℕ → ℝ := fun n k ↦ max (m n) (min (M n) (f k))
  have hm_pos (n : ℕ) : 0 < m n := by positivity
  have hmM (n : ℕ) : m n ≤ M n :=
    (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans
      (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hg_pos (n k : ℕ) : 0 < g n k := lt_of_lt_of_le (hm_pos n) (le_max_left _ _)
  have hmax1_int : Integrable (fun k ↦ max 1 (f k)) μ :=
    ((integrable_const (1 : ℝ)).add hf_int).mono' Measurable.of_discrete.aestronglyMeasurable
      (Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_max_of_le_left zero_le_one)]
        exact max_le (le_add_of_nonneg_right (hf_pos k).le) (le_add_of_nonneg_left zero_le_one))
  have hg_le (n k : ℕ) : g n k ≤ max 1 (f k) := max_le
    ((inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans (le_max_left _ _))
    ((min_le_right _ _).trans (le_max_right _ _))
  have hg_int (n : ℕ) : Integrable (g n) μ := hmax1_int.mono'
    Measurable.of_discrete.aestronglyMeasurable (Filter.Eventually.of_forall fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_pos (hg_pos n k)]; exact hg_le n k)
  have hg_log_int (n : ℕ) : Integrable (fun k ↦ g n k * Real.log (g n k)) μ :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable
      (M n * (|Real.log (m n)| + |Real.log (M n)|)) (Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs]
        exact abs_mul_log_le_of_mem_Icc (hm_pos n) (le_max_left _ _)
          (max_le (hmM n) (min_le_left _ _)))
  have hg_tend (k : ℕ) : Tendsto (fun n ↦ g n k) atTop (𝓝 (f k)) :=
    tendsto_const_nhds.congr' ((((tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _
      (1 : ℝ) tendsto_natCast_atTop_atTop)).eventually (gt_mem_nhds (hf_pos k))).and
      ((tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_natCast_atTop_atTop).eventually
        (eventually_ge_atTop (f k)))).mono fun n ⟨hn1, hn2⟩ ↦ by
      dsimp only [g, m, M, Function.comp_apply] at hn1 ⊢
      rw [min_eq_right hn2, max_eq_right hn1.le])
  set t : ℝ := ∫ k, f k ∂μ
  have ht_pos : 0 < t := lt_of_le_of_ne (integral_nonneg fun k ↦ (hf_pos k).le) fun h0 ↦ by
    have hmem : ∀ᵐ _ ∂μ, False := ((integral_eq_zero_iff_of_nonneg (fun k ↦ (hf_pos k).le)
      hf_int).mp h0.symm).mono fun k hk ↦ (hf_pos k).ne' hk
    rw [ae_iff] at hmem; simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hmem
    exact one_ne_zero hmem
  let tn : ℕ → ℝ := fun n ↦ ∫ k, g n k ∂μ
  have htn_pos (n : ℕ) : 0 < tn n := (hm_pos n).trans_le ((by simp : m n = ∫ _, m n ∂μ).trans_le
    (integral_mono (integrable_const (m n)) (hg_int n) fun _ ↦ le_max_left _ _))
  have htn_tend : Tendsto tn atTop (𝓝 t) :=
    tendsto_integral_of_dominated_convergence (fun k ↦ max 1 (f k))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hmax1_int
      (fun n ↦ Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (hg_pos n k)]; exact hg_le n k)
      (Filter.Eventually.of_forall hg_tend)
  have hdef_tend (k : ℕ) : Tendsto (fun n ↦ ENNReal.ofReal (entropyDefect (tn n) (g n k))) atTop
      (𝓝 (ENNReal.ofReal (entropyDefect t (f k)))) := by
    refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
    simp_rw [entropyDefect_apply]
    exact (((((hg_tend k).mul ((Real.continuousAt_log (hf_pos k).ne').tendsto.comp (hg_tend k))).sub
      ((hg_tend k).mul ((Real.continuousAt_log ht_pos.ne').tendsto.comp htn_tend))).sub
      (hg_tend k)).add htn_tend)
  have hlint_le : ∫⁻ k, ENNReal.ofReal (entropyDefect t (f k)) ∂μ ≤
      ENNReal.ofReal ((C / 4) * birthDeathPEnergy μ p f) :=
    (lintegral_congr fun k ↦ (hdef_tend k).liminf_eq.symm).trans_le
      ((lintegral_liminf_le fun _ ↦ Measurable.of_discrete).trans
        (liminf_le_of_le ⟨0, by simp⟩ fun b hb ↦ by
          obtain ⟨n, hn⟩ := hb.exists; refine hn.trans ?_
          rw [← ofReal_integral_eq_lintegral_ofReal
            (Measure.integrable_entropyDefect (hg_int n) (hg_log_int n) (tn n))
            (Filter.Eventually.of_forall fun k ↦
              entropyDefect_nonneg (htn_pos n) (hg_pos n k).le),
            ← Measure.entropy_eq_integral_entropyDefect (hg_int n) (hg_log_int n)]
          exact ENNReal.ofReal_le_ofReal
            (entropy_clamp_le_of_hasFiniteJumps hp (hm_pos n) (hmM n) hJ hf_pos hf_E hC.le)))
  have hdef_int : Integrable (fun k ↦ entropyDefect t (f k)) μ :=
    (integrable_toReal_of_lintegral_ne_top Measurable.of_discrete.aemeasurable
      (hlint_le.trans_lt ENNReal.ofReal_lt_top).ne).congr
      (Filter.Eventually.of_forall fun k ↦
        ENNReal.toReal_ofReal (entropyDefect_nonneg ht_pos (hf_pos k).le))
  have hf_log_int : Integrable (fun k ↦ f k * Real.log (f k)) μ := by
    rw [show (fun k ↦ f k * Real.log (f k)) =
      fun k ↦ entropyDefect t (f k) + f k * Real.log t + f k - t from
        funext fun k ↦ by simp [entropyDefect_apply]; ring]
    exact ((hdef_int.add (hf_int.mul_const _)).add hf_int).sub (integrable_const t)
  refine ⟨hf_log_int, ?_⟩
  rw [Measure.entropy_eq_integral_entropyDefect hf_int hf_log_int,
    integral_eq_lintegral_of_nonneg_ae
      (Filter.Eventually.of_forall fun k ↦ entropyDefect_nonneg ht_pos (hf_pos k).le)
      Measurable.of_discrete.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal
    (mul_nonneg (by linarith) (birthDeathPEnergy_nonneg hp hf_pos)) hlint_le

/-- Equivalence with the inequality restricted to `f, f \log f ∈ L¹(μ)` for `p ∈ (0, 2]`. -/
theorem satisfiesBirthDeathPLogSobolev_iff_forall_integrable_mul_log {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {p C : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    SatisfiesBirthDeathPLogSobolev μ p C ↔
      0 < C ∧ ∀ f : ℕ → ℝ, (∀ k, 0 < f k) → Integrable f μ →
        Integrable (fun k ↦ f k * Real.log (f k)) μ → birthDeathExtPEnergy μ p f < ⊤ →
        μ.entropy f ≤ (C / 4) * birthDeathPEnergy μ p f :=
  ⟨fun hLS ↦ ⟨hLS.pos, fun _ hf_pos hi _ hE ↦ hLS.entropy_le hp.1.ne' hf_pos hi hE⟩,
    fun ⟨hC, h⟩ ↦ (satisfiesBirthDeathPLogSobolev_iff_forall_hasFiniteJumps hp).mpr
      ⟨hC, fun f hf_pos hf_fj ↦ h f hf_pos hf_fj.integrable
        (hf_fj.comp (fun x ↦ x * Real.log x)).integrable
        (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ p hf_fj)⟩⟩

/-- Equivalence of `SatisfiesBirthDeathPLogSobolev μ 1 C` with the `1`-log-Sobolev Dirichlet-form
inequality on `ℋ_+`. -/
theorem satisfiesBirthDeathPLogSobolev_one_iff_dirichlet {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {C : ℝ} :
    SatisfiesBirthDeathPLogSobolev μ 1 C ↔
      0 < C ∧ ∀ f : ℕ → ℝ, InBirthDeathDirichletDomain μ f → (∀ k, 0 < f k) →
        InBirthDeathDirichletDomain μ (fun k ↦ Real.log (f k)) →
        μ.entropy f ≤ (C / 4) * birthDeathDirichletForm μ f (fun k ↦ Real.log (f k)) := by
  have hp1 : (1 : ℝ) ∈ Set.Ioc 0 2 := ⟨zero_lt_one, one_le_two⟩
  refine ⟨fun hLS ↦ ⟨hLS.pos, fun f hf hf_pos hlog ↦ ?_⟩, fun ⟨hC, hD⟩ ↦ ?_⟩
  · simpa only [birthDeathPEnergy_one_eq_dirichletForm μ hf_pos] using
      hLS.entropy_le one_ne_zero hf_pos (hf.memLp.integrable one_le_two)
        (birthDeathExtPEnergy_one_lt_top_of_inBirthDeathDirichletDomain hf_pos hf hlog)
  · refine (satisfiesBirthDeathPLogSobolev_iff_forall_hasFiniteJumps hp1).mpr
      ⟨hC, fun f hf_pos hf_fj ↦ ?_⟩
    simpa only [birthDeathPEnergy_one_eq_dirichletForm μ hf_pos] using
      hD f hf_fj.inBirthDeathDirichletDomain hf_pos
        (hf_fj.comp Real.log).inBirthDeathDirichletDomain

/-- Equivalence of `SatisfiesBirthDeathPLogSobolev μ p C` (`p ∈ (0, 2] \ {1}`) with the
Dirichlet-form `p`-log-Sobolev inequality on `ℋ_+`. -/
theorem satisfiesBirthDeathPLogSobolev_iff_dirichlet_of_ne_one {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {p C : ℝ} (hp : p ∈ Set.Ioc 0 2) (hp1 : p ≠ 1) :
    SatisfiesBirthDeathPLogSobolev μ p C ↔
      0 < C ∧ ∀ f : ℕ → ℝ, InBirthDeathDirichletDomain μ f → (∀ k, 0 < f k) →
        InBirthDeathDirichletDomain μ (fun k ↦ f k ^ (p - 1)) →
        Integrable (fun k ↦ f k ^ p * Real.log (f k ^ p)) μ ∧
          μ.entropy (fun k ↦ f k ^ p) ≤
            (C * p ^ 2 / (4 * (p - 1))) *
              birthDeathDirichletForm μ (fun k ↦ f k ^ (p - 1)) f := by
  have hp0 : p ≠ 0 := hp.1.ne'
  have hsub : p - 1 ≠ 0 := sub_ne_zero.mpr hp1
  have hinv_q : p * (holderConjReal p)⁻¹ = p - 1 := by
    rw [holderConjReal_def, inv_div, mul_div_cancel₀ _ hp0]
  constructor
  · intro hLS
    refine ⟨hLS.pos, fun f hf hf_pos hfp ↦ ?_⟩
    let g : ℕ → ℝ := fun k ↦ f k ^ p
    have hg_pos (k : ℕ) : 0 < g k := Real.rpow_pos_of_pos (hf_pos k) p
    have hg_p : (fun k ↦ g k ^ p⁻¹) = f := funext fun k ↦ by
      simp only [g, ← Real.rpow_mul (hf_pos k).le, mul_inv_cancel₀ hp0, Real.rpow_one]
    have hg_q : (fun k ↦ g k ^ (holderConjReal p)⁻¹) = fun k ↦ f k ^ (p - 1) := funext fun k ↦ by
      simp only [g, ← Real.rpow_mul (hf_pos k).le, hinv_q]
    have hg_int : Integrable g μ := by
      have hmul : g = f * fun k ↦ f k ^ (p - 1) := funext fun k ↦
        (show g k = f k ^ (1 + (p - 1)) by simp [g]).trans
          ((Real.rpow_add (hf_pos k) 1 (p - 1)).trans (by rw [Real.rpow_one, Pi.mul_apply]))
      rw [hmul]; exact hf.memLp.integrable_mul hfp.memLp
    have hg_E := birthDeathExtPEnergy_lt_top_of_inBirthDeathDirichletDomain_of_ne_one hp hp1 hg_pos
      (hg_p ▸ hf) (hg_q ▸ hfp)
    refine ⟨hLS.integrable_mul_log hp0 hg_pos hg_int hg_E,
      (hLS.entropy_le hp0 hg_pos hg_int hg_E).trans_eq ?_⟩
    rw [birthDeathPEnergy_eq_dirichletForm_of_ne_one μ hp0 hp1 hg_pos, hg_p, hg_q,
      birthDeathDirichletForm_comm, mul_holderConjReal_eq]; field_simp [hsub]
  · rintro ⟨hC, hD⟩
    refine (satisfiesBirthDeathPLogSobolev_iff_forall_hasFiniteJumps hp).mpr
      ⟨hC, fun g hg_pos hg_fj ↦ ?_⟩
    let f : ℕ → ℝ := fun k ↦ g k ^ p⁻¹
    have hf_fj : HasFiniteJumps f := hg_fj.comp (fun x ↦ x ^ p⁻¹)
    have hf_p : (fun k ↦ f k ^ p) = g := funext fun k ↦ by
      simp only [f, ← Real.rpow_mul (hg_pos k).le, inv_mul_cancel₀ hp0, Real.rpow_one]
    have hfp_eq : (fun k ↦ f k ^ (p - 1)) = fun k ↦ g k ^ (holderConjReal p)⁻¹ := funext fun k ↦ by
      simp only [f, ← Real.rpow_mul (hg_pos k).le]
      congr 1; rw [holderConjReal_def, inv_div, inv_mul_eq_div]
    have hres := (hD f hf_fj.inBirthDeathDirichletDomain (fun k ↦ Real.rpow_pos_of_pos (hg_pos k) _)
      (hf_fj.comp (fun x ↦ x ^ (p - 1))).inBirthDeathDirichletDomain).2
    rw [hf_p] at hres
    refine hres.trans_eq ?_
    rw [birthDeathPEnergy_eq_dirichletForm_of_ne_one μ hp0 hp1 hg_pos,
      show (fun k ↦ g k ^ p⁻¹) = f from rfl, ← hfp_eq, birthDeathDirichletForm_comm,
      mul_holderConjReal_eq]; field_simp [hsub]

private lemma tendsto_inv_sq_mul_entropy_exp {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {h : ℕ → ℝ} {M : ℝ} (hM : ∀ k, |h k| ≤ M) :
    Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹ * μ.entropy (fun k ↦ Real.exp (ε * h k))) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * variance h μ)) := by
  classical
  have hint_exp (t : ℝ) : Integrable (fun k ↦ Real.exp (t * h k)) μ :=
    integrable_exp_mul_of_mem_Icc (a := -M) (b := M)
      Measurable.of_discrete.aemeasurable (Filter.Eventually.of_forall fun k ↦ abs_le.mp (hM k))
  have hmem (t : ℝ) : t ∈ interior (integrableExpSet h μ) := by
    rw [show integrableExpSet h μ = Set.univ from Set.eq_univ_of_forall hint_exp, interior_univ]
    trivial
  let ψ : ℝ → ℝ := cgf h μ
  let φ : ℝ → ℝ := fun t ↦ t * deriv ψ t - ψ t
  have hψ_diff (t : ℝ) : HasDerivAt ψ (deriv ψ t) t :=
    (analyticAt_cgf (hmem t)).differentiableAt.hasDerivAt
  have hdψ_diff (t : ℝ) : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ t) t := by
    have hd := ((analyticOnNhd_cgf.iterated_deriv 1) t (hmem t)).differentiableAt.hasDerivAt
    rw [← iteratedDeriv_eq_iterate, iteratedDeriv_one] at hd
    simpa only [iteratedDeriv_succ, iteratedDeriv_one, iteratedDeriv_zero] using hd
  have hφ_diff (t : ℝ) : HasDerivAt φ (t * iteratedDeriv 2 ψ t) t :=
    (((hasDerivAt_id' t).mul (hdψ_diff t)).sub (hψ_diff t)).congr_deriv (by ring)
  let q : ℝ → ℝ := fun t ↦ t ^ 2 / 2
  have hq_diff (t : ℝ) : HasDerivAt q t t := by simpa using (hasDerivAt_pow 2 t).div_const 2
  have hrep (ε : ℝ) (hε : 0 < ε) : ∃ u ∈ Set.Ioo 0 ε,
      (ε ^ 2)⁻¹ * μ.entropy (fun k ↦ Real.exp (ε * h k)) =
        mgf h μ ε * ((1 / 2 : ℝ) * iteratedDeriv 2 ψ u) := by
    obtain ⟨u, hu, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ
      (fun t ↦ t * iteratedDeriv 2 ψ t) hε (fun t _ ↦ (hφ_diff t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hφ_diff t) q id (fun t _ ↦ (hq_diff t).continuousAt.continuousWithinAt)
      (fun t _ ↦ hq_diff t)
    rw [show φ 0 = 0 by simp [φ, ψ], show q 0 = 0 by norm_num [q], sub_zero, sub_zero] at hratio
    have hφ_eq : φ ε = (ε ^ 2 / 2) * iteratedDeriv 2 ψ u :=
      mul_left_cancel₀ hu.1.ne' (by simpa [q, mul_comm (φ ε) u, mul_left_comm] using hratio.symm)
    have hent_eq : μ.entropy (fun k ↦ Real.exp (ε * h k)) = mgf h μ ε * φ ε := by
      rw [Measure.entropy_def, show (fun k ↦ Real.exp (ε * h k) * Real.log (Real.exp (ε * h k))) =
        fun k ↦ ε * (h k * Real.exp (ε * h k)) from funext fun k ↦ by rw [Real.log_exp]; ring,
        integral_const_mul]
      change ε * (∫ k, h k * Real.exp (ε * h k) ∂μ) - mgf h μ ε * Real.log (mgf h μ ε) =
        mgf h μ ε * (ε * deriv (cgf h μ) ε - cgf h μ ε)
      rw [deriv_cgf (hmem ε), cgf]; field_simp [(mgf_pos (hint_exp ε)).ne']
    exact ⟨u, hu, by rw [hent_eq, hφ_eq]; field_simp [hε.ne']⟩
  let u : ℝ → ℝ := fun ε ↦ if hε : 0 < ε then Classical.choose (hrep ε hε) else 0
  have hu_tend : Tendsto u (𝓝[>] 0) (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds nhdsWithin_le_nhds
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
        simp only [u, hε, ↓reduceDIte]; exact (Classical.choose_spec (hrep ε hε)).1.1.le)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
        simp only [u, hε, ↓reduceDIte]; exact (Classical.choose_spec (hrep ε hε)).1.2.le)
  have hvar : iteratedDeriv 2 ψ 0 = variance h μ := by
    rw [iteratedDeriv_two_cgf (hmem 0), deriv_cgf_zero (hmem 0),
      variance_eq_sub (MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable M
        (Filter.Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using hM k))]; simp
  have hcont_mgf : Tendsto (mgf h μ) (𝓝[>] 0) (𝓝 1) := by
    simpa using (continuous_mgf hint_exp).tendsto 0 |>.mono_left nhdsWithin_le_nhds
  have hcont_d2 : ContinuousAt (iteratedDeriv 2 ψ) 0 := by
    rw [iteratedDeriv_eq_iterate]
    exact ((analyticOnNhd_cgf.iterated_deriv 2) 0 (hmem 0)).continuousAt
  have hprod : Tendsto (fun ε ↦ mgf h μ ε * ((1 / 2 : ℝ) * iteratedDeriv 2 ψ (u ε))) (𝓝[>] 0)
      (𝓝 (1 * ((1 / 2 : ℝ) * variance h μ))) :=
    hcont_mgf.mul (tendsto_const_nhds.mul (hvar ▸ hcont_d2.tendsto.comp hu_tend))
  rw [one_mul] at hprod
  exact hprod.congr' (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ by
    simpa only [u, hε, ↓reduceDIte] using (Classical.choose_spec (hrep ε hε)).2.symm)

private lemma lipschitzWith_clamp (a b : ℝ) : LipschitzWith 1 (fun x : ℝ ↦ max a (min b x)) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, max_comm a, max_comm a]
  refine (abs_max_sub_max_le_abs _ _ a).trans ?_
  rcases le_total x b with hx | hx <;> rcases le_total y b with hy | hy <;>
    simp only [min_eq_left, min_eq_right, hx, hy, sub_self, abs_zero, abs_nonneg, le_rfl] <;>
    rw [abs_le] <;> constructor <;> linarith [neg_abs_le (x - y), le_abs_self (x - y)]

/-- **Poincaré implication**: for `p ∈ (0, 2]`, birth–death `p`-LS(`C`) implies
birth–death `Poincaré(C)`. -/
theorem SatisfiesBirthDeathPLogSobolev.satisfiesBirthDeathPoincare {μ : Measure ℕ}
    [IsProbabilityMeasure μ] {p C : ℝ} (hp : p ∈ Set.Ioc 0 2)
    (hLS : SatisfiesBirthDeathPLogSobolev μ p C) : SatisfiesBirthDeathPoincare μ C := by
  have hbdd {h : ℕ → ℝ} {M : ℝ} (hM : ∀ k, |h k| ≤ M) (hdom : InBirthDeathDirichletDomain μ h) :
      variance h μ ≤ (C / 2) * birthDeathDirichletForm μ h h := by
    let K : ℝ → ℝ := fun ε ↦
      if p = 1 then Real.exp (ε * M) else Real.exp (ε * M * (p⁻¹ + |(holderConjReal p)⁻¹|))
    have hK_tend : Tendsto K (𝓝[>] 0) (𝓝 1) := by
      have hc : Continuous K := by
        by_cases hp1 : p = 1 <;> simp only [K, hp1, ↓reduceIte] <;> fun_prop
      have h0 : K 0 = 1 := by by_cases hp1 : p = 1 <;> simp [K, hp1]
      simpa [h0] using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    have hstep (ε : ℝ) (hε : 0 < ε) : (ε ^ 2)⁻¹ * μ.entropy (fun k ↦ Real.exp (ε * h k)) ≤
        (C / 4) * K ε * birthDeathDirichletForm μ h h := by
      let fε : ℕ → ℝ := fun k ↦ Real.exp (ε * h k)
      have hfε_int : Integrable fε μ := integrable_exp_mul_of_mem_Icc (a := -M) (b := M)
        Measurable.of_discrete.aemeasurable (Filter.Eventually.of_forall fun k ↦ abs_le.mp (hM k))
      have hsum_term (k : ℕ) : pLogSobolevBivar p (fε k) (fε (k + 1)) * μ.real {k} ≤
          ε ^ 2 * K ε * (birthDeathDiff h k ^ 2 * μ.real {k}) := by
        have hkm := pLogSobolevBivar_exp_le hp hε.le (abs_le.mp (hM k)) (abs_le.mp (hM (k + 1)))
        rw [show (h k - h (k + 1)) ^ 2 = birthDeathDiff h k ^ 2 by
          rw [birthDeathDiff_apply]; ring] at hkm
        exact (mul_le_mul_of_nonneg_right hkm measureReal_nonneg).trans_eq (by dsimp only [K]; ring)
      have hsum_f : Summable (fun k ↦ pLogSobolevBivar p (fε k) (fε (k + 1)) * μ.real {k}) :=
        Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (pLogSobolevBivar_nonneg hp
          (Real.exp_pos _) (Real.exp_pos _)) measureReal_nonneg) hsum_term
          (hdom.summable.mul_left _)
      have hE_le : birthDeathPEnergy μ p fε ≤ ε ^ 2 * K ε * birthDeathDirichletForm μ h h := by
        rw [birthDeathPEnergy_def, birthDeathDirichletForm_self_eq_tsum_sq, ← tsum_mul_left]
        exact hsum_f.tsum_le_tsum hsum_term (hdom.summable.mul_left _)
      exact (mul_le_mul_of_nonneg_left ((hLS.entropy_le hp.1.ne' (fun _ ↦ Real.exp_pos _) hfε_int
        ((summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hp
          (fun _ ↦ Real.exp_pos _)).mp hsum_f)).trans (mul_le_mul_of_nonneg_left hE_le
        (by linarith [hLS.pos]))) (inv_nonneg.mpr (sq_nonneg ε))).trans_eq (by field_simp [hε.ne'])
    linarith [le_of_tendsto_of_tendsto (tendsto_inv_sq_mul_entropy_exp hM)
      ((tendsto_const_nhds.mul hK_tend).mul tendsto_const_nhds)
      (eventually_mem_nhdsWithin.mono fun ε (hε : 0 < ε) ↦ hstep ε hε)]
  rw [satisfiesBirthDeathPoincare_iff]
  refine ⟨hLS.pos.le, fun g hg ↦ ?_⟩
  let cl : ℕ → ℝ → ℝ := fun n x ↦ max (-((n : ℝ) + 1)) (min ((n : ℝ) + 1) x)
  let gM : ℕ → ℕ → ℝ := fun n ↦ cl n ∘ g
  have hlip (n : ℕ) : LipschitzWith 1 (cl n) := lipschitzWith_clamp _ _
  have hgM_le (n k : ℕ) : |gM n k| ≤ (n : ℝ) + 1 := abs_le.mpr ⟨le_max_left _ _,
    max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have hvar_n (n : ℕ) : variance (gM n) μ ≤ (C / 2) * birthDeathDirichletForm μ g g :=
    (hbdd (hgM_le n) (hg.comp_lipschitzWith (hlip n))).trans (mul_le_mul_of_nonneg_left
      (by simpa using birthDeathDirichletForm_comp_lipschitzWith_le hg (hlip n))
      (by linarith [hLS.pos]))
  have hgM_abs_le (n k : ℕ) : |gM n k| ≤ |g k| := by
    by_cases hk : |g k| ≤ (n : ℝ) + 1
    · rw [abs_le] at hk
      simp only [gM, cl, Function.comp_apply, min_eq_right hk.2, max_eq_right hk.1, le_refl]
    · push Not at hk; exact (hgM_le n k).trans hk.le
  have hgM_tend (k : ℕ) : Tendsto (fun n ↦ gM n k) atTop (𝓝 (g k)) := by
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop (Nat.ceil |g k|)).mono fun n hn ↦ ?_)
    have hle : |g k| ≤ (n : ℝ) + 1 := (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ_of_le hn)
    rw [abs_le] at hle
    dsimp only; simp only [gM, cl, Function.comp_apply, min_eq_right hle.2, max_eq_right hle.1]
  have htend_1 := tendsto_integral_of_dominated_convergence (fun k ↦ |g k|)
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (hg.memLp.integrable one_le_two).abs
    (fun n ↦ Filter.Eventually.of_forall fun k ↦ by simpa [Real.norm_eq_abs] using hgM_abs_le n k)
    (Filter.Eventually.of_forall hgM_tend)
  have htend_2 := tendsto_integral_of_dominated_convergence (fun k ↦ g k ^ 2)
    (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hg.memLp.integrable_sq
    (fun n ↦ Filter.Eventually.of_forall fun k ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr (by simpa [abs_of_nonneg (abs_nonneg _)] using hgM_abs_le n k))
    (Filter.Eventually.of_forall fun k ↦ (hgM_tend k).pow 2)
  have htend_var : Tendsto (fun n ↦ variance (gM n) μ) atTop (𝓝 (variance g μ)) := by
    have hveq (n : ℕ) : variance (gM n) μ = (∫ k, gM n k ^ 2 ∂μ) - (∫ k, gM n k ∂μ) ^ 2 :=
      variance_eq_sub (hg.comp_lipschitzWith (hlip n)).memLp
    simp_rw [hveq, variance_eq_sub hg.memLp]
    exact htend_2.sub (htend_1.pow 2)
  exact le_of_tendsto htend_var (Filter.Eventually.of_forall hvar_n)

/-- **Mossel–Oleszkiewicz–Sen monotonicity (downward)**: for `0 ≤ q ≤ p ≤ 2`, birth–death
`p`-LS(`C`) implies birth–death `q`-LS(`C`). -/
theorem SatisfiesBirthDeathPLogSobolev.mono_exponent {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {q p C : ℝ} (hq0 : 0 ≤ q) (hqp : q ≤ p) (hp2 : p ≤ 2)
    (hLS : SatisfiesBirthDeathPLogSobolev μ p C) : SatisfiesBirthDeathPLogSobolev μ q C := by
  rcases hq0.eq_or_lt with rfl | hq_pos
  · rcases (hqp : 0 ≤ p).eq_or_lt with rfl | hp_pos
    · exact hLS
    · rw [satisfiesBirthDeathPLogSobolev_zero_iff]
      exact ⟨hLS.pos, hLS.satisfiesBirthDeathPoincare ⟨hp_pos, hp2⟩⟩
  · have hq : q ∈ Set.Ioc 0 2 := ⟨hq_pos, hqp.trans hp2⟩
    have hp : p ∈ Set.Ioc 0 2 := ⟨hq_pos.trans_le hqp, hp2⟩
    rw [satisfiesBirthDeathPLogSobolev_iff_forall_hasFiniteJumps hq]
    refine ⟨hLS.pos, fun f hf_pos hf_fj ↦ (hLS.entropy_le hp.1.ne' hf_pos hf_fj.integrable
      (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ p hf_fj)).trans (mul_le_mul_of_nonneg_left
      (birthDeathPEnergy_le_of_le hq hp hqp hf_pos
        (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ q hf_fj))
      (by linarith [hLS.pos]))⟩

/-- **Mossel–Oleszkiewicz–Sen comparison (upward on `(1, 2]`)**: for `1 < q ≤ p ≤ 2`, birth–death
`q`-LS(`C`) implies birth–death `p`-LS(`C (q q') / (p p')`). -/
theorem SatisfiesBirthDeathPLogSobolev.of_one_lt_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {q p C : ℝ} (hq1 : 1 < q) (hqp : q ≤ p) (hp2 : p ≤ 2)
    (hLS : SatisfiesBirthDeathPLogSobolev μ q C) :
    SatisfiesBirthDeathPLogSobolev μ p (C * (q * holderConjReal q) / (p * holderConjReal p)) := by
  have hq : q ∈ Set.Ioc 1 2 := ⟨hq1, hqp.trans hp2⟩
  have hp : p ∈ Set.Ioc 1 2 := ⟨hq1.trans_le hqp, hp2⟩
  have hqq'_pos : 0 < q * holderConjReal q :=
    mul_pos (zero_lt_one.trans hq1) (zero_lt_one.trans (one_lt_holderConjReal hq1))
  have hpp'_pos : 0 < p * holderConjReal p :=
    mul_pos (zero_lt_one.trans hp.1) (zero_lt_one.trans (one_lt_holderConjReal hp.1))
  rw [satisfiesBirthDeathPLogSobolev_iff_forall_hasFiniteJumps ⟨zero_lt_one.trans hp.1, hp.2⟩]
  refine ⟨div_pos (mul_pos hLS.pos hqq'_pos) hpp'_pos, fun f hf_pos hf_fj ↦ ?_⟩
  have h1 := hLS.entropy_le (zero_lt_one.trans hq1).ne' hf_pos hf_fj.integrable
    (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ q hf_fj)
  have h2 := (div_le_iff₀ hqq'_pos).mp (birthDeathPEnergy_div_le_of_le hq hp hqp hf_pos
    (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ p hf_fj))
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by linarith [hLS.pos]))).trans_eq (by ring)
end PLogSobolevInequality

/-! ### Exponential ratio integral bound and Herbst Poisson tails -/
section HerbstPoissonTails

/-- **Exponential ratio integral bound**: for `p ∈ (0, 1)` and `lam > 1`,
`∫ s in 1..lam, (exp (s / p) - 1) / s ^ 2 ≤ (p / (1 - p)) * (exp (lam / p) / lam)`. -/
theorem exp_sub_one_div_sq_integral_le {p lam : ℝ} (hp : p ∈ Set.Ioo 0 1) (hlam : 1 < lam) :
    ∫ s in (1 : ℝ)..lam, (Real.exp (s / p) - 1) / s ^ 2 ≤
      (p / (1 - p)) * (Real.exp (lam / p) / lam) := by
  have hp0 : 0 < p := hp.1
  have h1p : 0 < 1 - p := sub_pos.mpr hp.2
  let F : ℝ → ℝ := fun s ↦ Real.exp (s / p) / s
  let F' : ℝ → ℝ := fun s ↦ ((s - p) / p) * (Real.exp (s / p) / s ^ 2)
  have hF_deriv : ∀ s ∈ Set.uIcc (1 : ℝ) lam, HasDerivAt F (F' s) s := fun s hs ↦ by
    have hs0 : 0 < s := zero_lt_one.trans_le (Set.uIcc_of_le hlam.le ▸ hs).1
    have hd_exp : HasDerivAt (fun x ↦ Real.exp (x / p)) (Real.exp (s / p) * p⁻¹) s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' s).div_const p).exp
    exact (hd_exp.div (hasDerivAt_id' s) hs0.ne').congr_deriv (by
      dsimp only [F']; field_simp [hp0.ne', hs0.ne'])
  have hcont_l : ContinuousOn (fun s : ℝ ↦ ((1 - p) / p) * ((Real.exp (s / p) - 1) / s ^ 2))
      (Set.uIcc 1 lam) := continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop)
        fun s hs ↦ (sq_pos_of_pos (zero_lt_one.trans_le (Set.uIcc_of_le hlam.le ▸ hs).1)).ne')
  have hcont_r : ContinuousOn F' (Set.uIcc 1 lam) := ContinuousOn.mul (by fun_prop)
    (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
      (sq_pos_of_pos (zero_lt_one.trans_le (Set.uIcc_of_le hlam.le ▸ hs).1)).ne')
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hlam.le
    hcont_l.intervalIntegrable hcont_r.intervalIntegrable fun s hs ↦
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (sq_nonneg s))
        (div_pos h1p hp0).le).trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (by linarith [hs.1]) hp0.le) (div_nonneg (Real.exp_pos _).le (sq_nonneg s)))
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hcont_r.intervalIntegrable] at hmono
  have hbound : ((1 - p) / p) * ∫ s in (1 : ℝ)..lam, (Real.exp (s / p) - 1) / s ^ 2 ≤ F lam :=
    hmono.trans (by linarith [show 0 < F 1 by simp [F, Real.exp_pos]])
  exact (le_of_eq (by field_simp [hp0.ne', h1p.ne'])).trans
    (mul_le_mul_of_nonneg_left hbound (div_pos hp0 h1p).le)

/-- Hölder-conjugate form of `PaperLib.ProbabilityTheory.exp_sub_one_div_sq_integral_le`:
`∫ s in 1..lam, (exp (s / p) - 1) / s ^ 2 ≤ -holderConjReal p * (exp (lam / p) / lam)`. -/
theorem exp_sub_one_div_sq_integral_le_neg_holderConjReal {p lam : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hlam : 1 < lam) :
    ∫ s in (1 : ℝ)..lam, (Real.exp (s / p) - 1) / s ^ 2 ≤
      -holderConjReal p * (Real.exp (lam / p) / lam) := by
  rw [show -holderConjReal p = p / (1 - p) by
    rw [holderConjReal_def, ← neg_div, div_eq_div_iff (sub_neg.mpr hp.2).ne (sub_pos.mpr hp.2).ne']
    ring]
  exact exp_sub_one_div_sq_integral_le hp hlam

private lemma integrable_exp_min_nat (μ : Measure ℕ) [IsProbabilityMeasure μ] (h : ℕ) (t : ℝ) :
    Integrable (fun k : ℕ ↦ Real.exp (t * ((min k h : ℕ) : ℝ))) μ :=
  integrable_exp_mul_of_mem_Icc (a := 0) (b := h) Measurable.of_discrete.aemeasurable
    (Filter.Eventually.of_forall fun k ↦ ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (min_le_right k h)⟩)

private lemma mem_interior_integrableExpSet_min_nat (μ : Measure ℕ) [IsProbabilityMeasure μ]
    (h : ℕ) (t : ℝ) : t ∈ interior (integrableExpSet (fun k : ℕ ↦ ((min k h : ℕ) : ℝ)) μ) := by
  have heq : integrableExpSet (fun k : ℕ ↦ ((min k h : ℕ) : ℝ)) μ = Set.univ :=
    Set.eq_univ_of_forall (integrable_exp_min_nat μ h)
  rw [heq, interior_univ]; trivial

private lemma trunc_herbst_hasDerivAt_and_le {μ : Measure ℕ} [IsProbabilityMeasure μ]
    {p C : ℝ} (hp : p ∈ Set.Ioo 0 1) (hLS : SatisfiesBirthDeathPLogSobolev μ p C) (h : ℕ) :
    let Xh : ℕ → ℝ := fun k ↦ ((min k h : ℕ) : ℝ)
    let Hh : ℝ → ℝ := fun s ↦ cgf Xh μ s / s
    (∀ s > 0, HasDerivAt Hh ((deriv (cgf Xh μ) s * s - cgf Xh μ s) / s ^ 2) s ∧
      (deriv (cgf Xh μ) s * s - cgf Xh μ s) / s ^ 2 ≤
        (C / 4) * pLogSobolevKernel p (Real.exp s) / s ^ 2) ∧
    Tendsto Hh (𝓝[>] 0) (𝓝 (∫ k, Xh k ∂μ)) := by
  intro Xh Hh
  have hmem := mem_interior_integrableExpSet_min_nat μ h
  have hcgf_diff (t : ℝ) : HasDerivAt (cgf Xh μ) (deriv (cgf Xh μ) t) t :=
    (analyticAt_cgf (hmem t)).differentiableAt.hasDerivAt
  refine ⟨fun s hs ↦ ⟨((hcgf_diff s).div (hasDerivAt_id' s) hs.ne').congr_deriv (by ring), ?_⟩, ?_⟩
  · let fsh : ℕ → ℝ := fun k ↦ Real.exp (s * Xh k)
    have hf_const : ∀ k ≥ h, fsh k = fsh h := fun k hk ↦ by
      dsimp only [fsh, Xh]; rw [min_eq_right hk, min_self]
    have hf_fj : HasFiniteJumps fsh := hasFiniteJumps_iff.mpr ⟨h, hf_const⟩
    have hent_eq : μ.entropy fsh = mgf Xh μ s * (deriv (cgf Xh μ) s * s - cgf Xh μ s) := by
      rw [Measure.entropy_def, show (fun k ↦ fsh k * Real.log (fsh k)) =
        fun k ↦ s * (Xh k * Real.exp (s * Xh k)) from funext fun k ↦ by
          dsimp only [fsh]; rw [Real.log_exp]; ring,
        integral_const_mul]
      change s * (∫ k, Xh k * Real.exp (s * Xh k) ∂μ) - mgf Xh μ s * Real.log (mgf Xh μ s) =
        mgf Xh μ s * (deriv (cgf Xh μ) s * s - cgf Xh μ s)
      rw [deriv_cgf (hmem s), cgf]
      have hpos : mgf Xh μ s ≠ 0 := (mgf_pos (integrable_exp_min_nat μ h s)).ne'
      change s * (∫ k, Xh k * Real.exp (s * Xh k) ∂μ) - mgf Xh μ s * Real.log (mgf Xh μ s) =
        mgf Xh μ s * ((∫ k, Xh k * Real.exp (s * Xh k) ∂μ) / mgf Xh μ s * s -
          Real.log (mgf Xh μ s))
      field_simp [hpos]
    have hE_eq : birthDeathPEnergy μ p fsh =
        pLogSobolevKernel p (Real.exp s) * ∑ k ∈ Finset.range h, Real.exp (s * k) * μ.real {k} := by
      rw [birthDeathPEnergy_eq_sum_range_of_eq_on_Ici μ p hf_const, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hlt : k < h := Finset.mem_range.mp hk
      have hfk : fsh k = Real.exp (s * k) := by dsimp only [fsh, Xh]; rw [min_eq_left hlt.le]
      have hfk1 : fsh (k + 1) = Real.exp (s * ((k : ℝ) + 1)) := by
        dsimp only [fsh, Xh]; rw [min_eq_left (Nat.succ_le_of_lt hlt)]; push_cast; rfl
      rw [pLogSobolevBivar_def, hfk, hfk1, show Real.exp (s * ((k : ℝ) + 1)) / Real.exp (s * k) =
        Real.exp s by rw [← Real.exp_sub]; congr 1; ring]; ring
    have hsum_le : ∑ k ∈ Finset.range h, Real.exp (s * k) * μ.real {k} ≤ mgf Xh μ s := by
      change ∑ k ∈ Finset.range h, Real.exp (s * k) * μ.real {k} ≤ ∫ k, Real.exp (s * Xh k) ∂μ
      rw [integral_eq_tsum_measureReal, show ∑ k ∈ Finset.range h, Real.exp (s * k) * μ.real {k} =
        ∑ k ∈ Finset.range h, Real.exp (s * Xh k) * μ.real {k} from Finset.sum_congr rfl
          fun k hk ↦ by dsimp only [Xh]; rw [min_eq_left (Finset.mem_range.mp hk).le]]
      exact (summable_mul_measureReal_of_integrable (integrable_exp_min_nat μ h s)).sum_le_tsum
        (Finset.range h) fun _ _ ↦ mul_nonneg (Real.exp_pos _).le measureReal_nonneg
    have hlsi := hLS.entropy_le hp.1.ne' (fun _ ↦ Real.exp_pos _) (integrable_exp_min_nat μ h s)
      (HasFiniteJumps.birthDeathExtPEnergy_lt_top μ p hf_fj)
    rw [hent_eq, hE_eq] at hlsi
    exact div_le_div_of_nonneg_right (le_of_mul_le_mul_left ((hlsi.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum_le (pLogSobolevKernel_nonneg ⟨hp.1, hp.2.le.trans one_le_two⟩
        (Real.exp_pos s))) (by linarith [hLS.pos]))).trans_eq (by ring))
      (mgf_pos (integrable_exp_min_nat μ h s))) (sq_nonneg s)
  · have hd0 : HasDerivAt (cgf Xh μ) (∫ k, Xh k ∂μ) 0 := by
      have h0 := hcgf_diff 0; rw [deriv_cgf_zero (hmem 0), probReal_univ, div_one] at h0; exact h0
    exact ((hasDerivAt_iff_tendsto_slope.mp hd0).mono_left
      (nhdsWithin_mono (0 : ℝ) fun u (hu : u ∈ Set.Ioi 0) ↦ hu.ne')).congr
      fun u ↦ by simp [slope_def_field, Hh]

/-- **Exponential moment integrability**: under birth–death `p`-LS(`C`) for `p ∈ (0, 1]` on a
fully supported probability measure `μ` on `ℕ`, `k ↦ exp (lam * k)` is `μ`-integrable for every
`lam > 0`. -/
theorem integrable_exp_mul_natCast_of_satisfiesBirthDeathPLogSobolev {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {p C : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (hLS : SatisfiesBirthDeathPLogSobolev μ p C) {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun k : ℕ ↦ Real.exp (lam * (k : ℝ))) μ := by
  set q : ℝ := p / 2
  have hq : q ∈ Set.Ioo 0 1 :=
    ⟨by simp only [q]; linarith [hp.1], by simp only [q]; linarith [hp.2]⟩
  have hqLS := hLS.mono_exponent hq.1.le (by simp only [q]; linarith [hp.1]) (hp.2.trans one_le_two)
  have hX_int := integrable_natCast_of_muckenhouptMicloConst_lt_top hsupp
    ((muckenhouptMicloConst_lt_top_iff_exists_satisfiesBirthDeathPoincare hsupp).mpr
      ⟨C, hLS.satisfiesBirthDeathPoincare ⟨hp.1, hp.2.trans one_le_two⟩⟩)
  set B : ℝ := (C / 4) * Real.exp (lam * (q⁻¹ + |(holderConjReal q)⁻¹|))
  have hstep (h : ℕ) : ∫ k, Real.exp (lam * ((min k h : ℕ) : ℝ)) ∂μ ≤
      Real.exp (lam * ((∫ k : ℕ, (k : ℝ) ∂μ) + B * lam)) := by
    let Xh : ℕ → ℝ := fun k ↦ ((min k h : ℕ) : ℝ)
    let Hh : ℝ → ℝ := fun s ↦ cgf Xh μ s / s
    obtain ⟨hderiv, htend⟩ := trunc_herbst_hasDerivAt_and_le hq hqLS h
    let Φ : ℝ → ℝ := fun s ↦ B * s - Hh s
    have hΦ_mono : MonotoneOn Φ (Set.Ioc 0 lam) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioc 0 lam)
        (fun s hs ↦ (((hasDerivAt_id' s).const_mul B).sub
          (hderiv s hs.1).1).continuousAt.continuousWithinAt)
        (fun s hs ↦ (((hasDerivAt_id' s).const_mul B).sub
          (hderiv s (interior_subset hs).1).1).hasDerivWithinAt) fun s hs ↦ ?_
      have hs' := interior_subset hs
      simp only [mul_one, sub_nonneg]
      refine (hderiv s hs'.1).2.trans ?_
      have hker := pLogSobolevBivar_exp_le (p := q) (M := 1) (ε := s) (u := 0) (v := 1)
        ⟨hq.1, hq.2.le.trans one_le_two⟩ hs'.1.le (by norm_num) (by norm_num)
      simp only [mul_zero, Real.exp_zero, mul_one, zero_sub, neg_sq, one_pow,
        pLogSobolevBivar_def, one_mul, div_one, hq.2.ne, ↓reduceIte] at hker
      have hbd : pLogSobolevKernel q (Real.exp s) / s ^ 2 ≤
          Real.exp (lam * (q⁻¹ + |(holderConjReal q)⁻¹|)) := by
        rw [div_le_iff₀ (sq_pos_of_pos hs'.1)]
        exact (hker.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_right hs'.2
            (add_nonneg (inv_nonneg.mpr hq.1.le) (abs_nonneg _)))) (sq_nonneg s))).trans_eq
          (mul_comm _ _)
      exact (show (C / 4) * pLogSobolevKernel q (Real.exp s) / s ^ 2 =
        (C / 4) * (pLogSobolevKernel q (Real.exp s) / s ^ 2) by ring).trans_le
        (mul_le_mul_of_nonneg_left hbd (by linarith [hqLS.pos]))
    have hΦ_tend : Tendsto Φ (𝓝[>] 0) (𝓝 (-(∫ k, Xh k ∂μ))) := by
      have h1 : Tendsto (fun s : ℝ ↦ B * s) (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous fun s : ℝ ↦ B * s := continuous_const.mul continuous_id'
        simpa using hc.tendsto 0 |>.mono_left nhdsWithin_le_nhds
      simpa only [Φ, zero_sub] using h1.sub htend
    have hΦ_le : -(∫ k, Xh k ∂μ) ≤ Φ lam := le_of_tendsto hΦ_tend
      (Filter.mem_of_superset (Ioo_mem_nhdsGT hlam) fun s hs ↦
        hΦ_mono ⟨hs.1, hs.2.le⟩ ⟨hlam, le_rfl⟩ hs.2.le)
    have hXh_le_X : ∫ k, Xh k ∂μ ≤ ∫ k : ℕ, (k : ℝ) ∂μ :=
      integral_mono (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable h
        (Filter.Eventually.of_forall fun k ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
          exact Nat.cast_le.mpr (min_le_right k h))) hX_int fun k ↦
        Nat.cast_le.mpr (min_le_left k h)
    have hcgf_le : cgf Xh μ lam ≤ lam * ((∫ k : ℕ, (k : ℝ) ∂μ) + B * lam) := by
      dsimp only [Φ, Hh] at hΦ_le
      have hdiv : cgf Xh μ lam / lam ≤ (∫ k : ℕ, (k : ℝ) ∂μ) + B * lam := by linarith
      rwa [div_le_iff₀ hlam, mul_comm] at hdiv
    change mgf Xh μ lam ≤ _
    rw [← Real.exp_log (mgf_pos (integrable_exp_min_nat μ h lam))]
    exact Real.exp_le_exp.mpr hcgf_le
  have hlint : ∫⁻ k : ℕ, ENNReal.ofReal (Real.exp (lam * (k : ℝ))) ∂μ ≤
      ENNReal.ofReal (Real.exp (lam * ((∫ k : ℕ, (k : ℝ) ∂μ) + B * lam))) := by
    have hpt (k : ℕ) : ENNReal.ofReal (Real.exp (lam * (k : ℝ))) =
        liminf (fun h : ℕ ↦ ENNReal.ofReal (Real.exp (lam * ((min k h : ℕ) : ℝ)))) atTop :=
      (tendsto_const_nhds.congr' ((eventually_ge_atTop k).mono fun h hh ↦ by
        rw [min_eq_left hh])).liminf_eq.symm
    exact (lintegral_congr hpt).trans_le ((lintegral_liminf_le fun _ ↦ Measurable.of_discrete).trans
      (liminf_le_of_le ⟨0, by simp⟩ fun b hb ↦ by
        obtain ⟨h, hh⟩ := hb.exists; refine hh.trans ?_
        rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_min_nat μ h lam)
          (Filter.Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (hstep h)))
  exact (integrable_toReal_of_lintegral_ne_top Measurable.of_discrete.aemeasurable
    (hlint.trans_lt ENNReal.ofReal_lt_top).ne).congr
    (Filter.Eventually.of_forall fun k ↦ ENNReal.toReal_ofReal (Real.exp_pos _).le)

private lemma log_mgf_natCast_le_of_mem_Ioo {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {p C lam : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hLS : SatisfiesBirthDeathPLogSobolev μ p C) (hlam : 1 < lam) :
    Real.log (∫ k : ℕ, Real.exp (lam * (k : ℝ)) ∂μ) ≤
      lam * Real.log (∫ k : ℕ, Real.exp (k : ℝ) ∂μ) +
        (C * p * holderConjReal p ^ 2 / 4) * Real.exp (lam / p) := by
  have hint1 : Integrable (fun k : ℕ ↦ Real.exp (k : ℝ)) μ := by
    simpa only [one_mul] using integrable_exp_mul_natCast_of_satisfiesBirthDeathPLogSobolev
      hsupp ⟨hp.1, hp.2.le⟩ hLS zero_lt_one
  have hint_lam := integrable_exp_mul_natCast_of_satisfiesBirthDeathPLogSobolev hsupp
    ⟨hp.1, hp.2.le⟩ hLS (zero_lt_one.trans hlam)
  set E1 : ℝ := ∫ k : ℕ, Real.exp (k : ℝ) ∂μ
  have hfac_nn : 0 ≤ C * p * (-holderConjReal p) / 4 :=
    div_nonneg (mul_nonneg (mul_nonneg hLS.pos.le hp.1.le)
      (neg_pos.mpr (holderConjReal_neg_of_mem_Ioo hp)).le) (by norm_num)
  have hstep (h : ℕ) : ∫ k, Real.exp (lam * ((min k h : ℕ) : ℝ)) ∂μ ≤
      Real.exp (lam * Real.log E1 + (C * p * holderConjReal p ^ 2 / 4) * Real.exp (lam / p)) := by
    let Xh : ℕ → ℝ := fun k ↦ ((min k h : ℕ) : ℝ)
    let Hh : ℝ → ℝ := fun s ↦ cgf Xh μ s / s
    let Hh' : ℝ → ℝ := fun s ↦ (deriv (cgf Xh μ) s * s - cgf Xh μ s) / s ^ 2
    obtain ⟨hderiv, _⟩ := trunc_herbst_hasDerivAt_and_le hp hLS h
    have hmem := mem_interior_integrableExpSet_min_nat μ h
    have hcont_Hh' : ContinuousOn Hh' (Set.uIcc 1 lam) := by
      have hcd : ContinuousOn (deriv (cgf Xh μ)) (Set.uIcc 1 lam) := fun s _ ↦
        ((analyticOnNhd_cgf.iterated_deriv 1) s (hmem s)).continuousAt.continuousWithinAt
      have hc : ContinuousOn (cgf Xh μ) (Set.uIcc 1 lam) := fun s _ ↦
        (analyticAt_cgf (hmem s)).continuousAt.continuousWithinAt
      exact ContinuousOn.div ((hcd.mul continuousOn_id).sub hc) (by fun_prop) fun s hs ↦
        (sq_pos_of_pos (zero_lt_one.trans_le (Set.uIcc_of_le hlam.le ▸ hs).1)).ne'
    have hcont_rhs : ContinuousOn (fun s : ℝ ↦ (C * p * (-holderConjReal p) / 4) *
        ((Real.exp (s / p) - 1) / s ^ 2)) (Set.uIcc 1 lam) :=
      continuousOn_const.mul (ContinuousOn.div (by fun_prop) (by fun_prop) fun s hs ↦
        (sq_pos_of_pos (zero_lt_one.trans_le (Set.uIcc_of_le hlam.le ▸ hs).1)).ne')
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hlam.le
      hcont_Hh'.intervalIntegrable hcont_rhs.intervalIntegrable fun s hs ↦ by
        have hs0 : 0 < s := zero_lt_one.trans_le hs.1
        refine (hderiv s hs0).2.trans ?_
        rw [pLogSobolevKernel_of_ne_one hp.2.ne,
          show Real.exp s ^ p⁻¹ = Real.exp (s / p) by rw [← Real.exp_mul, div_eq_mul_inv],
          show Real.exp s ^ (holderConjReal p)⁻¹ = Real.exp (s / holderConjReal p) by
            rw [← Real.exp_mul, div_eq_mul_inv]]
        have he1 : 0 ≤ Real.exp (s / p) - 1 :=
          sub_nonneg.mpr (Real.one_le_exp (div_pos hs0 hp.1).le)
        have he2 : 1 - Real.exp (s / holderConjReal p) ≤ 1 := by
          linarith [Real.exp_pos (s / holderConjReal p)]
        exact (show (C / 4) * (p * holderConjReal p * (Real.exp (s / p) - 1) *
            (Real.exp (s / holderConjReal p) - 1)) / s ^ 2 = (C * p * (-holderConjReal p) / 4) *
              ((Real.exp (s / p) - 1) / s ^ 2) * (1 - Real.exp (s / holderConjReal p)) by
            ring).trans_le ((mul_le_mul_of_nonneg_left he2
              (mul_nonneg hfac_nn (div_nonneg he1 (sq_nonneg s)))).trans_eq (mul_one _))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ (hderiv s (zero_lt_one.trans_le (Set.uIcc_of_le hlam.le ▸ hs).1)).1)
      hcont_Hh'.intervalIntegrable, intervalIntegral.integral_const_mul] at hmono
    have hH1_le : Hh 1 ≤ Real.log E1 := by
      simp only [Hh, div_one, cgf]
      refine Real.log_le_log (mgf_pos (integrable_exp_min_nat μ h 1)) ?_
      simpa only [mgf, one_mul] using integral_mono (integrable_exp_min_nat μ h 1) hint1 fun k ↦ by
        simpa only [one_mul] using Real.exp_le_exp.mpr (Nat.cast_le.mpr (min_le_left k h))
    have hcomb : Hh lam - Hh 1 ≤ (C * p * holderConjReal p ^ 2 / (4 * lam)) * Real.exp (lam / p) :=
      (hmono.trans (mul_le_mul_of_nonneg_left
        (exp_sub_one_div_sq_integral_le_neg_holderConjReal hp hlam) hfac_nn)).trans_eq
        (by field_simp [(zero_lt_one.trans hlam).ne'])
    have hcgf_le : cgf Xh μ lam ≤
        lam * Real.log E1 + (C * p * holderConjReal p ^ 2 / 4) * Real.exp (lam / p) := by
      have hdiv : cgf Xh μ lam / lam ≤ Real.log E1 +
          (C * p * holderConjReal p ^ 2 / (4 * lam)) * Real.exp (lam / p) := by linarith
      exact ((div_le_iff₀ (zero_lt_one.trans hlam)).mp hdiv).trans_eq
        (by field_simp [(zero_lt_one.trans hlam).ne'])
    change mgf Xh μ lam ≤ _
    rw [← Real.exp_log (mgf_pos (integrable_exp_min_nat μ h lam))]
    exact Real.exp_le_exp.mpr hcgf_le
  have htend : Tendsto (fun h : ℕ ↦ ∫ k, Real.exp (lam * ((min k h : ℕ) : ℝ)) ∂μ) atTop
      (𝓝 (∫ k : ℕ, Real.exp (lam * (k : ℝ)) ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun k : ℕ ↦ Real.exp (lam * (k : ℝ)))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) hint_lam
      (fun h ↦ Filter.Eventually.of_forall fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
          (Nat.cast_le.mpr (min_le_left k h)) (zero_lt_one.trans hlam).le))
      (Filter.Eventually.of_forall fun k ↦ tendsto_const_nhds.congr'
        ((eventually_ge_atTop k).mono fun h hh ↦ by dsimp only; rw [min_eq_left hh]))
  exact (Real.log_le_log (integral_exp_pos hint_lam)
    (le_of_tendsto htend (Filter.Eventually.of_forall hstep))).trans_eq (Real.log_exp _)

private def poissonTailEps (E1 C p t : ℝ) : ℝ :=
  if t ≤ Real.exp (1 / p) - 1 then 1
  else min 1 (Real.log E1 / t + C * holderConjReal p ^ 2 * (t + 1) / (4 * t * Real.log (t + 1)))

private lemma poissonTailEps_mem_Icc {E1 C p t : ℝ} (hE1 : 1 ≤ E1) (hC : 0 < C)
    (hp : p ∈ Set.Ioo 0 1) : poissonTailEps E1 C p t ∈ Set.Icc 0 1 := by
  dsimp only [poissonTailEps]; split_ifs with h
  · exact ⟨zero_le_one, le_rfl⟩
  · push Not at h
    have ht_pos : 0 < t := by linarith [Real.one_lt_exp_iff.mpr (div_pos zero_lt_one hp.1)]
    have hlog_pos : 0 < Real.log (t + 1) := Real.log_pos (by linarith)
    exact ⟨le_min zero_le_one (add_nonneg (div_nonneg (Real.log_nonneg hE1) ht_pos.le)
      (by positivity)), min_le_left _ _⟩

private lemma poisson_tail_bound_of_mem_Ioo {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) {p C : ℝ} (hp : p ∈ Set.Ioo 0 1)
    (hLS : SatisfiesBirthDeathPLogSobolev μ p C) (t : ℝ) :
    Real.log (μ.real {k : ℕ | t ≤ (k : ℝ)}) ≤
      -(1 - poissonTailEps (∫ k : ℕ, Real.exp (k : ℝ) ∂μ) C p t) * t * p * Real.log (t + 1) := by
  set E1 : ℝ := ∫ k : ℕ, Real.exp (k : ℝ) ∂μ
  have htail_pos : 0 < μ.real {k : ℕ | t ≤ (k : ℝ)} :=
    (measureReal_Ici_pos hsupp (Nat.ceil t)).trans_le (measureReal_mono fun k hk ↦
      (Nat.le_ceil t).trans (Nat.cast_le.mpr hk))
  have hlog_nonpos : Real.log (μ.real {k : ℕ | t ≤ (k : ℝ)}) ≤ 0 :=
    Real.log_nonpos htail_pos.le ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  dsimp only [poissonTailEps]; split_ifs with h
  · simpa using hlog_nonpos
  · push Not at h
    set err : ℝ := Real.log E1 / t +
      C * holderConjReal p ^ 2 * (t + 1) / (4 * t * Real.log (t + 1))
    rcases le_total 1 err with herr | herr
    · rw [min_eq_left herr]; simpa using hlog_nonpos
    · rw [min_eq_right herr]
      have ht_pos : 0 < t := by linarith [Real.one_lt_exp_iff.mpr (div_pos zero_lt_one hp.1)]
      have hlam_gt : 1 < p * Real.log (t + 1) := by
        have h1 : 1 / p < Real.log (t + 1) :=
          Real.exp_lt_exp.mp (by rw [Real.exp_log (by linarith)]; linarith)
        rwa [div_lt_iff₀ hp.1, mul_comm] at h1
      set lam : ℝ := p * Real.log (t + 1)
      have hint_lam := integrable_exp_mul_natCast_of_satisfiesBirthDeathPLogSobolev hsupp
        ⟨hp.1, hp.2.le⟩ hLS (zero_lt_one.trans hlam_gt)
      have hlog_ch : Real.log (μ.real {k : ℕ | t ≤ (k : ℝ)}) ≤
          -lam * t + Real.log (∫ k : ℕ, Real.exp (lam * (k : ℝ)) ∂μ) := by
        have hle := Real.log_le_log htail_pos (measure_ge_le_exp_mul_mgf
          (X := fun k : ℕ ↦ (k : ℝ)) (μ := μ) (t := lam) t (zero_lt_one.trans hlam_gt).le hint_lam)
        rwa [Real.log_mul (Real.exp_pos _).ne' (mgf_pos hint_lam).ne', Real.log_exp] at hle
      have hmgf_le := log_mgf_natCast_le_of_mem_Ioo hsupp hp hLS hlam_gt
      rw [show Real.exp (lam / p) = t + 1 by
        simp only [lam, mul_div_cancel_left₀ _ hp.1.ne',
          Real.exp_log (by linarith : 0 < t + 1)]] at hmgf_le
      have hcomb : Real.log (μ.real {k : ℕ | t ≤ (k : ℝ)}) ≤
          -lam * t + lam * Real.log E1 + (C * p * holderConjReal p ^ 2 / 4) * (t + 1) := by
        linarith
      refine hcomb.trans_eq ?_
      have hlog_ne : Real.log (t + 1) ≠ 0 := (Real.log_pos (by linarith)).ne'
      simp only [lam, err]; field_simp [ht_pos.ne', hlog_ne]; ring

private lemma tendsto_add_one_div_self : Tendsto (fun t : ℝ ↦ (t + 1) / t) atTop (𝓝 1) := by
  have h1 : Tendsto (fun t : ℝ ↦ (1 : ℝ) + 1 / t) atTop (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
  rw [add_zero] at h1
  exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun t ht ↦ by field_simp [ht.ne'])

private lemma tendsto_poissonTailEps_const (E1 C p : ℝ) :
    Tendsto (poissonTailEps E1 C p) atTop (𝓝 0) := by
  have h4 : Tendsto (fun t : ℝ ↦ C * holderConjReal p ^ 2 * (t + 1) / (4 * t * Real.log (t + 1)))
      atTop (𝓝 0) := by
    have hmul := (tendsto_const_nhds (x := C * holderConjReal p ^ 2 / 4)).mul
      (tendsto_add_one_div_self.mul (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
        (tendsto_atTop_add_const_right _ (1 : ℝ) tendsto_id))))
    simp only [mul_zero] at hmul
    exact hmul.congr fun t ↦ by simp only [Function.comp_apply, id_eq]; ring
  have hmin : Tendsto (fun t : ℝ ↦ min 1 (Real.log E1 / t +
      C * holderConjReal p ^ 2 * (t + 1) / (4 * t * Real.log (t + 1)))) atTop (𝓝 (min 1 (0 + 0))) :=
    tendsto_const_nhds.min ((tendsto_const_nhds.div_atTop tendsto_id).add h4)
  rw [add_zero, min_eq_right zero_le_one] at hmin
  exact hmin.congr' ((eventually_gt_atTop (Real.exp (1 / p) - 1)).mono fun t ht ↦ by
    simp only [poissonTailEps, not_le.mpr ht, ↓reduceIte])

/-- **Herbst Poisson tail estimate**: if a fully supported probability measure `μ` on `ℕ` satisfies
birth–death `p`-LS(`C`) for some `p ∈ (0, 1]` and `C > 0`, then there exists `ε : ℝ → ℝ` with
`ε t ∈ [0, 1]` for `t ≥ 0` and `ε t → 0` as `t → ∞` such that
`\log μ([t, ∞)) ≤ -(1 - ε t) t p \log(t + 1)` for all `t ≥ 0`. -/
theorem exists_poisson_tail_of_satisfiesBirthDeathPLogSobolev {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {p C : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (hLS : SatisfiesBirthDeathPLogSobolev μ p C) :
    ∃ ε : ℝ → ℝ, (∀ t ≥ 0, ε t ∈ Set.Icc 0 1) ∧ Tendsto ε atTop (𝓝 0) ∧
      ∀ t ≥ 0, Real.log (μ.real {k : ℕ | t ≤ (k : ℝ)}) ≤
        -(1 - ε t) * t * p * Real.log (t + 1) := by
  have hint1 : Integrable (fun k : ℕ ↦ Real.exp (k : ℝ)) μ := by
    simpa only [one_mul] using
      integrable_exp_mul_natCast_of_satisfiesBirthDeathPLogSobolev hsupp hp hLS zero_lt_one
  set E1 : ℝ := ∫ k : ℕ, Real.exp (k : ℝ) ∂μ
  have hE1_ge : 1 ≤ E1 := (by simp : (1 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂μ).trans_le
    (integral_mono (integrable_const 1) hint1 fun k ↦ Real.one_le_exp (Nat.cast_nonneg k))
  rcases hp.2.eq_or_lt with rfl | hp_lt
  · let φ : ℝ → ℝ := fun t ↦
      if t ≤ Real.exp (Real.exp 1) then 1 / 2 else (1 + (Real.log (Real.log t))⁻¹)⁻¹
    have hφ_mem (t : ℝ) : φ t ∈ Set.Ioo 0 1 := by
      dsimp only [φ]; split_ifs with ht
      · norm_num
      · push Not at ht
        have hlt1 : Real.exp 1 < Real.log t :=
          (Real.exp_lt_exp.mp (by rwa [Real.exp_log ((Real.exp_pos _).trans ht)]))
        have hllt : 1 < Real.log (Real.log t) :=
          (Real.exp_lt_exp.mp (by rwa [Real.exp_log ((Real.exp_pos 1).trans hlt1)]))
        have hinv : 0 < (Real.log (Real.log t))⁻¹ := inv_pos.mpr (zero_lt_one.trans hllt)
        exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
    let ε : ℝ → ℝ := fun t ↦ 1 - φ t * (1 - poissonTailEps E1 C (φ t) t)
    refine ⟨ε, fun t _ ↦ ?_, ?_, fun t _ ↦ ?_⟩
    · have hm := poissonTailEps_mem_Icc (t := t) hE1_ge hLS.pos (hφ_mem t)
      constructor <;> dsimp only [ε] <;> nlinarith [hm.1, hm.2, (hφ_mem t).1, (hφ_mem t).2]
    · have hφ_tend : Tendsto φ atTop (𝓝 1) := by
        have hinv : Tendsto (fun t : ℝ ↦ (1 + (Real.log (Real.log t))⁻¹)⁻¹) atTop (𝓝 1) := by
          simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (tendsto_inv_atTop_zero.comp
            (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop))).inv₀ (by norm_num)
        exact hinv.congr' ((eventually_gt_atTop (Real.exp (Real.exp 1))).mono fun t ht ↦ by
          simp only [φ, not_le.mpr ht, ↓reduceIte])
      have hq_err_tend : Tendsto (fun t : ℝ ↦ poissonTailEps E1 C (φ t) t) atTop (𝓝 0) := by
        have hbd_ev : ∀ᶠ t : ℝ in atTop, 0 ≤ poissonTailEps E1 C (φ t) t ∧
            poissonTailEps E1 C (φ t) t ≤
              Real.log E1 / t + (C / 4) * ((t + 1) / t) * (16 / Real.sqrt (Real.log t)) := by
          filter_upwards [eventually_gt_atTop (Real.exp (Real.exp 1))] with t ht
          refine ⟨(poissonTailEps_mem_Icc hE1_ge hLS.pos (hφ_mem t)).1, ?_⟩
          have hφ_eq : φ t = (1 + (Real.log (Real.log t))⁻¹)⁻¹ := by
            simp only [φ, not_le.mpr ht, ↓reduceIte]
          have ht_pos : 0 < t := (Real.exp_pos _).trans ht
          have hlt_exp : Real.exp 1 < Real.log t :=
            Real.exp_lt_exp.mp (by rwa [Real.exp_log ht_pos])
          have hllt : 1 < Real.log (Real.log t) :=
            Real.exp_lt_exp.mp (by rwa [Real.exp_log ((Real.exp_pos 1).trans hlt_exp)])
          have hnotle : ¬ t ≤ Real.exp (1 / φ t) - 1 := by
            have he1_gt2 : (2 : ℝ) < Real.exp 1 := by
              linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
            have h1div_lt : 1 / φ t < Real.exp 1 := by
              rw [hφ_eq, one_div, inv_inv]; linarith [inv_lt_one_of_one_lt₀ hllt]
            linarith [Real.exp_lt_exp.mpr h1div_lt]
          simp only [poissonTailEps, hnotle, ↓reduceIte]
          refine (min_le_right _ _).trans ?_
          rw [show holderConjReal (φ t) = -Real.log (Real.log t) by
            rw [holderConjReal_def, hφ_eq]; field_simp [(zero_lt_one.trans hllt).ne']; ring, neg_sq]
          have hu_pos : 0 < Real.log t := (Real.exp_pos 1).trans hlt_exp
          have hsq_le : Real.log (Real.log t) ^ 2 ≤ 16 * Real.sqrt (Real.log t) := by
            have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hu_pos (1 / 4 : ℝ))
            rw [Real.log_rpow hu_pos] at h1
            have hsq := pow_le_pow_left₀ (zero_lt_one.trans hllt).le (by linarith :
              Real.log (Real.log t) ≤ 4 * Real.log t ^ (1 / 4 : ℝ)) 2
            have hrpow2 : (Real.log t ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (Real.log t) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hu_pos.le, Real.sqrt_eq_rpow]; norm_num
            nlinarith [hrpow2]
          have hdiv_le : Real.log (Real.log t) ^ 2 / Real.log (t + 1) ≤
              16 / Real.sqrt (Real.log t) :=
            (div_le_div_of_nonneg_left (sq_nonneg _) hu_pos
              (Real.log_le_log ht_pos (by linarith))).trans
              ((div_le_div_of_nonneg_right hsq_le hu_pos.le).trans_eq
                (by field_simp [(Real.sqrt_pos.mpr hu_pos).ne']; rw [Real.sq_sqrt hu_pos.le]))
          rw [show C * Real.log (Real.log t) ^ 2 * (t + 1) / (4 * t * Real.log (t + 1)) =
            (C / 4) * ((t + 1) / t) * (Real.log (Real.log t) ^ 2 / Real.log (t + 1)) by ring]
          exact add_le_add_right (mul_le_mul_of_nonneg_left hdiv_le
            (mul_nonneg (by linarith [hLS.pos]) (div_nonneg (by linarith) ht_pos.le))) _
        have hdom_tend : Tendsto (fun t : ℝ ↦
            Real.log E1 / t + (C / 4) * ((t + 1) / t) * (16 / Real.sqrt (Real.log t)))
            atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds.div_atTop tendsto_id).add
            ((tendsto_const_nhds.mul tendsto_add_one_div_self).mul
              (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop)))
        exact squeeze_zero' (hbd_ev.mono fun _ h ↦ h.1) (hbd_ev.mono fun _ h ↦ h.2) hdom_tend
      have hε_tend : Tendsto ε atTop (𝓝 (1 - 1 * (1 - 0))) :=
        tendsto_const_nhds.sub (hφ_tend.mul (tendsto_const_nhds.sub hq_err_tend))
      simpa using hε_tend
    · exact (poisson_tail_bound_of_mem_Ioo hsupp (hφ_mem t)
        (hLS.mono_exponent (hφ_mem t).1.le (hφ_mem t).2.le one_le_two) t).trans_eq
        (by dsimp only [ε]; ring)
  · exact ⟨poissonTailEps E1 C p, fun _ _ ↦ poissonTailEps_mem_Icc hE1_ge hLS.pos ⟨hp.1, hp_lt⟩,
      tendsto_poissonTailEps_const E1 C p,
      fun t _ ↦ poisson_tail_bound_of_mem_Ioo hsupp ⟨hp.1, hp_lt⟩ hLS t⟩

/-- Asymptotic tail lower bound on `ℕ`: under birth–death `p`-LS(`C`) for `p ∈ (0, 1]` on a fully
supported probability measure `μ` on `ℕ`, there exists `c > 0` such that eventually
`c * p * n * \log n ≤ \log (1 / μ([n, ∞)))`. -/
theorem exists_pos_mul_log_le_log_one_div_measureReal_Ici {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {p C : ℝ} (hp : p ∈ Set.Ioc 0 1)
    (hLS : SatisfiesBirthDeathPLogSobolev μ p C) :
    ∃ c > 0, ∀ᶠ n : ℕ in atTop,
      c * p * (n : ℝ) * Real.log (n : ℝ) ≤ Real.log (1 / μ.real (Set.Ici n)) := by
  obtain ⟨ε, _, hε_tend, htail⟩ :=
    exists_poisson_tail_of_satisfiesBirthDeathPLogSobolev hsupp hp hLS
  refine ⟨1 / 2, by norm_num, ?_⟩
  have h1 : ∀ᶠ n : ℕ in atTop, ε (n : ℝ) < 1 / 2 :=
    (hε_tend.comp tendsto_natCast_atTop_atTop).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
  filter_upwards [h1, eventually_ge_atTop (1 : ℕ)] with n hnε hn1
  have hb := htail (n : ℝ) (Nat.cast_nonneg n)
  rw [show {k : ℕ | (n : ℝ) ≤ (k : ℝ)} = Set.Ici n from
    Set.ext fun k ↦ by simp only [Set.mem_ofPred_eq, Nat.cast_le, Set.mem_Ici]] at hb
  rw [one_div (μ.real (Set.Ici n)), Real.log_inv]
  have hnp : 0 ≤ (n : ℝ) * p := mul_nonneg (Nat.cast_nonneg n) hp.1.le
  have h12 : (1 / 2 : ℝ) ≤ 1 - ε (n : ℝ) := by linarith
  have hlog_le : Real.log (n : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
    Real.log_le_log (Nat.cast_pos.mpr hn1) (by linarith)
  have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn1)
  nlinarith [mul_le_mul_of_nonneg_right h12 (mul_nonneg hnp hlog_nn),
    mul_le_mul_of_nonneg_left hlog_le (mul_nonneg (by linarith : 0 ≤ 1 - ε (n : ℝ)) hnp)]

end HerbstPoissonTails

/-! ### `[Nontrivial]` positive and separation witnesses -/

section Witnesses

/-- Symmetric two-point probability measure `(1 / 2) • δ₀ + (1 / 2) • δ₁` on `ℕ`. -/
def twoPointNatMeasure : Measure ℕ :=
  (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac 1

/-- Explicit definition of `PaperLib.ProbabilityTheory.twoPointNatMeasure`. -/
theorem twoPointNatMeasure_def :
    twoPointNatMeasure = (2⁻¹ : ℝ≥0) • Measure.dirac 0 + (2⁻¹ : ℝ≥0) • Measure.dirac 1 := by rfl

/-- `PaperLib.ProbabilityTheory.twoPointNatMeasure` is a probability measure on `ℕ`. -/
instance instIsProbabilityMeasureTwoPointNatMeasure : IsProbabilityMeasure twoPointNatMeasure := by
  refine ⟨?_⟩; rw [twoPointNatMeasure_def]; simpa using ENNReal.inv_two_add_inv_two

/-- Positive witness: `twoPointNatMeasure` satisfies birth–death `p`-LS(`4`) for `p ∈ (0, 2]`. -/
theorem satisfiesBirthDeathPLogSobolev_twoPointNatMeasure {p : ℝ} (hp : p ∈ Set.Ioc 0 2) :
    SatisfiesBirthDeathPLogSobolev twoPointNatMeasure p 4 := by
  have hreal0 : twoPointNatMeasure.real {0} = 1 / 2 := by
    rw [measureReal_def, twoPointNatMeasure_def]; simp
  have hint_eq (g : ℕ → ℝ) : ∫ k, g k ∂twoPointNatMeasure = (g 0 + g 1) / 2 := by
    have hd (a : ℕ) : Integrable g ((2⁻¹ : ℝ≥0) • Measure.dirac a) :=
      ENNReal.smul_def (2⁻¹ : ℝ≥0) (Measure.dirac a) ▸
        (integrable_dirac (by simp)).smul_measure ENNReal.coe_ne_top
    rw [twoPointNatMeasure_def, integral_add_measure (hd 0) (hd 1),
      integral_smul_nnreal_measure, integral_smul_nnreal_measure, integral_dirac, integral_dirac,
      NNReal.smul_def, NNReal.smul_def, smul_eq_mul, smul_eq_mul]; push_cast; ring
  rw [satisfiesBirthDeathPLogSobolev_iff_forall_hasFiniteJumps hp]
  refine ⟨by norm_num, fun f hf_pos hf_fj ↦ ?_⟩
  set a := f 0; set b := f 1; set m := (a + b) / 2
  have ha : 0 < a := hf_pos 0; have hb : 0 < b := hf_pos 1; have hm : 0 < m := by positivity
  have hdef (x : ℝ) (hx : 0 < x) : entropyDefect m x ≤ (x - m) ^ 2 / m := by
    rw [entropyDefect_apply]
    have hlog := Real.log_le_sub_one_of_pos (div_pos hx hm)
    rw [Real.log_div hx.ne' hm.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hx.le
    linarith [show x * (x / m - 1) - x + m = (x - m) ^ 2 / m by field_simp [hm.ne']; ring]
  have hdef_int : twoPointNatMeasure.entropy f = (entropyDefect m a + entropyDefect m b) / 2 := by
    rw [Measure.entropy_eq_integral_entropyDefect hf_fj.integrable
      (hf_fj.comp (fun x ↦ x * Real.log x)).integrable, hint_eq, hint_eq]
  have hsqrt_le :
      ((a - m) ^ 2 / m + (b - m) ^ 2 / m) / 2 ≤ (Real.sqrt b - Real.sqrt a) ^ 2 * 2 := by
    have hsq_eq : ((a - m) ^ 2 / m + (b - m) ^ 2 / m) / 2 = (b - a) ^ 2 / (2 * (a + b)) := by
      simp only [m]; field_simp [(add_pos ha hb).ne']; ring
    have hab_sq : b - a = (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) := by
      linarith [Real.sq_sqrt ha.le, Real.sq_sqrt hb.le,
        show (Real.sqrt b - Real.sqrt a) * (Real.sqrt b + Real.sqrt a) =
          Real.sqrt b ^ 2 - Real.sqrt a ^ 2 by ring]
    have hsum_sq : (Real.sqrt b + Real.sqrt a) ^ 2 ≤ 2 * (a + b) := by
      nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt a), Real.sq_sqrt ha.le, Real.sq_sqrt hb.le]
    rw [hsq_eq, hab_sq, mul_pow, div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (a + b))]
    nlinarith [sq_nonneg (Real.sqrt b - Real.sqrt a)]
  have hE_ge : pLogSobolevBivar p a b * (1 / 2) ≤ birthDeathPEnergy twoPointNatMeasure p f := by
    rw [birthDeathPEnergy_def, ← hreal0]
    exact ((summable_birthDeathPEnergy_iff_birthDeathExtPEnergy_lt_top hp hf_pos).mpr
      (HasFiniteJumps.birthDeathExtPEnergy_lt_top twoPointNatMeasure p hf_fj)).le_tsum 0
      fun k _ ↦
        mul_nonneg (pLogSobolevBivar_nonneg hp (hf_pos k) (hf_pos (k + 1))) measureReal_nonneg
  calc twoPointNatMeasure.entropy f
      ≤ (Real.sqrt b - Real.sqrt a) ^ 2 * 2 := by linarith [hdef_int, hdef a ha, hdef b hb]
    _ = pLogSobolevBivar 2 a b * (1 / 2) := by
        rw [pLogSobolevBivar_two_eq_four_mul_sq_sqrt_sub ha hb]; ring
    _ ≤ pLogSobolevBivar p a b * (1 / 2) := mul_le_mul_of_nonneg_right
        (antitoneOn_pLogSobolevBivar ha hb hp ⟨zero_lt_two, le_rfl⟩ hp.2) (by norm_num)
    _ ≤ (4 / 4 : ℝ) * birthDeathPEnergy twoPointNatMeasure p f := by simpa using hE_ge

/-- **Strict separation of `0`-LS (Poincaré) and `p`-LS (`p ∈ (0, 2]`)**: `geometricMeasure r`
(`0 < r < 1`) violates `SatisfiesBirthDeathPLogSobolev (geometricMeasure r) p C` for all
`p ∈ (0, 2]` and `C : ℝ`. -/
theorem not_satisfiesBirthDeathPLogSobolev_geometricMeasure {r : unitInterval}
    (hr0 : 0 < (r : ℝ)) (hr1 : (r : ℝ) < 1) {p : ℝ} (hp : p ∈ Set.Ioc 0 2) (C : ℝ) :
    ¬ SatisfiesBirthDeathPLogSobolev (geometricMeasure r) p C := by
  intro hLS
  have hr_ne0 : r ≠ 0 := by intro h; simp [h] at hr0
  set q : ℝ := min p 1
  have hq : q ∈ Set.Ioc 0 1 := ⟨lt_min hp.1 zero_lt_one, min_le_right p 1⟩
  obtain ⟨c, hc_pos, htail⟩ := exists_pos_mul_log_le_log_one_div_measureReal_Ici
    (geometricMeasure_singleton_ne_zero hr0 hr1) hq
    (hLS.mono_exponent hq.1.le (min_le_left p 1) hp.2)
  set L : ℝ := -Real.log (1 - (r : ℝ))
  have hbig : ∀ᶠ n : ℕ in atTop, L / (c * q) < Real.log (n : ℝ) :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop _)
  obtain ⟨n, hn_tail, hn_big, hn_pos⟩ := (htail.and (hbig.and (eventually_ge_atTop (1 : ℕ)))).exists
  have hgeom : Real.log (1 / (geometricMeasure r).real (Set.Ici n)) = (n : ℝ) * L := by
    rw [show (geometricMeasure r).real (Set.Ici n) = (1 - (r : ℝ)) ^ n from
      TauCeti.Probability.geometricMeasure_real_Ici hr_ne0 n,
      one_div, Real.log_inv, Real.log_pow]; simp only [L]; ring
  rw [hgeom] at hn_tail
  have hL_lt : L < c * q * Real.log (n : ℝ) := by
    rwa [div_lt_iff₀ (mul_pos hc_pos hq.1), mul_comm (Real.log (n : ℝ))] at hn_big
  nlinarith [mul_lt_mul_of_pos_right hL_lt (Nat.cast_pos.mpr hn_pos)]

/-- Sharpness witness: `telescopingNatMeasure` violates birth–death `p`-LS(`C`) for `p ∈ [0, 2]`. -/
theorem not_satisfiesBirthDeathPLogSobolev_telescopingNatMeasure {p : ℝ} (hp : p ∈ Set.Icc 0 2)
    (C : ℝ) : ¬ SatisfiesBirthDeathPLogSobolev telescopingNatMeasure p C := fun hLS ↦
  not_satisfiesBirthDeathPoincare_telescopingNatMeasure C
    (satisfiesBirthDeathPLogSobolev_zero_iff.mp (hLS.mono_exponent le_rfl hp.1 hp.2)).2

end Witnesses
end PaperLib.ProbabilityTheory
end

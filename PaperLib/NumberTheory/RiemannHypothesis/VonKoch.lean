module

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
public import PaperLib.NumberTheory.RiemannHypothesis.Quasi
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.PrimeCounting

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaExplicitFormula
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Von Koch's Conditional Prime-Counting Error Bounds under the Riemann Hypothesis

This module establishes von Koch's (1901) conditional error bounds for Chebyshev's functions
$\psi(x)$, $\vartheta(x)$, and the prime-counting function $\pi(\lfloor x \rfloor_+)$ relative to
the logarithmic integral $\mathrm{Li}(x)$ and the Cauchy principal-value logarithmic integral
$\mathrm{li}(x)$, first under the Quasi-Riemann Hypothesis `QuasiRiemannHypothesis β` for
$\frac{1}{2} \le \beta < 1$ and then specializing to the classical `RiemannHypothesis` at
$\beta = \frac{1}{2}$.

All results in this module are proved under standard Lean axioms taking `QuasiRiemannHypothesis β`
or `RiemannHypothesis` as explicit `Prop` hypotheses.

## Namespace conventions

The declarations in this module extend the `RiemannZeta` and `QuasiRiemannHypothesis` namespaces
from `PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv` and
`PaperLib.NumberTheory.RiemannHypothesis.Quasi`, and intentionally extend Mathlib's root
`RiemannHypothesis` namespace so that dot notation (such as
`hRH.isBigO_psi_sub_self_sqrt_mul_log_sq`) is available directly on `QuasiRiemannHypothesis β` and
`RiemannHypothesis` hypotheses.

## Main declarations

- `RiemannZeta.exists_sum_zetaZeroOrder_div_norm_le`: unconditional bound
  $\sum_{\rho \in [0, 1] \times [-T', T']} m_\rho / \|\rho\| \le C \log^2(T' + 2)$ for all
  $T' \ge 2$.
- `QuasiRiemannHypothesis.exists_abs_psi_sub_self_le_rpow_mul_log_sq`,
  `QuasiRiemannHypothesis.exists_abs_theta_sub_self_le_rpow_mul_log_sq`:
  $|\psi(x) - x|, |\vartheta(x) - x| \le C x^\beta (\log x)^2$ for $x \ge 2$ under
  `QuasiRiemannHypothesis β` ($\frac{1}{2} \le \beta < 1$).
- `QuasiRiemannHypothesis.exists_abs_primeCounting_sub_logIntegral_le_rpow_mul_log`,
  `QuasiRiemannHypothesis.exists_abs_primeCounting_sub_pvLogIntegral_le_rpow_mul_log`:
  $|\pi(\lfloor x \rfloor_+) - \mathrm{Li}(x)|, |\pi(\lfloor x \rfloor_+) - \mathrm{li}(x)|
  \le C x^\beta \log x$ for $x \ge 2$ under `QuasiRiemannHypothesis β`
  ($\frac{1}{2} \le \beta < 1$).
- `RiemannHypothesis.exists_abs_psi_sub_self_le_sqrt_mul_log_sq`,
  `RiemannHypothesis.exists_abs_theta_sub_self_le_sqrt_mul_log_sq`,
  `RiemannHypothesis.exists_abs_primeCounting_sub_logIntegral_le_sqrt_mul_log`,
  `RiemannHypothesis.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log`,
  and `Asymptotics.IsBigO` versions: von Koch's $\mathcal{O}(\sqrt{x}\log^2 x)$ and
  $\mathcal{O}(\sqrt{x}\log x)$ error bounds under `RiemannHypothesis`.

## References

* Artur Kawalec, *Analytical continuation of prime zeta function for $\Re(s)>\frac{1}{2}$
  assuming (RH)*, arXiv:2603.25076 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Finset MeasureTheory Real
open scoped Topology

namespace RiemannZeta

private lemma exists_norm_ge_of_riemannZeta_eq_zero :
    ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ ρ : ℂ, riemannZeta ρ = 0 → r₀ ≤ ‖ρ‖ := by
  have hcont : ContinuousAt riemannZeta 0 :=
    (differentiableAt_riemannZeta (by norm_num : (0 : ℂ) ≠ 1)).continuousAt
  have hne : riemannZeta 0 ≠ 0 := by
    rw [riemannZeta_zero]
    norm_num
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.eventually_ne hne)
  refine ⟨r₀, hr₀, fun ρ hρ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  exact hball (by simpa [dist_eq_norm] using hlt) hρ

private lemma zetaZerosInBox_subset_union_strips (N : ℕ) :
    zetaZerosInBox 0 (N : ℝ) ⊆
      zetaZerosInBox 0 1 ∪
        (Finset.Ico 1 N).biUnion fun k ↦
          zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ) := by
  intro ρ hρ
  obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
  rw [Finset.mem_union]
  by_cases him1 : |ρ.im| ≤ 1
  · left
    exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him1⟩
  · push Not at him1
    right
    set m : ℕ := Nat.ceil |ρ.im|
    have hm2 : 2 ≤ m := Nat.lt_ceil.mpr (by simpa using him1)
    have hmN : m ≤ N := Nat.ceil_le.mpr him
    set k : ℕ := m - 1
    have hk_mem : k ∈ Finset.Ico 1 N := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have hk_lt : (k : ℝ) < |ρ.im| := by
      have h1 : (m : ℝ) < |ρ.im| + 1 := Nat.ceil_lt_add_one (abs_nonneg ρ.im)
      have hm_eq : (m : ℝ) = (k : ℝ) + 1 := by exact_mod_cast (by omega : m = k + 1)
      linarith
    have hk1_le : |ρ.im| ≤ ((k + 1 : ℕ) : ℝ) := by
      have hm_eq : m = k + 1 := by omega
      rw [← hm_eq]
      exact Nat.le_ceil |ρ.im|
    refine Finset.mem_biUnion.mpr ⟨k, hk_mem, Finset.mem_sdiff.mpr ⟨?_, ?_⟩⟩
    · exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hk1_le⟩
    · intro hmem
      exact hk_lt.not_ge (mem_zetaZerosInBox.mp hmem).2.2.2

private lemma sum_biUnion_le_sum {ι α : Type*} [DecidableEq α] (s : Finset ι)
    (t : ι → Finset α) {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    ∑ a ∈ s.biUnion t, f a ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert his]
    have hu : ∑ a ∈ t i ∪ s.biUnion t, f a ≤ ∑ a ∈ t i, f a + ∑ a ∈ s.biUnion t, f a := by
      have h := Finset.sum_union_inter (s₁ := t i) (s₂ := s.biUnion t) (f := f)
      have hnn : 0 ≤ ∑ a ∈ t i ∩ s.biUnion t, f a := Finset.sum_nonneg fun a _ ↦ hf a
      linarith
    exact hu.trans (add_le_add le_rfl ih)

/-- Unconditional upper bound for the reciprocal-norm sum of nontrivial zeros of `riemannZeta`
weighted by multiplicity: there exists `C > 0` such that for all `T' ≥ 2`,
`∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤ C * (Real.log (T' + 2)) ^ 2`. -/
theorem exists_sum_zetaZeroOrder_div_norm_le :
    ∃ C : ℝ, 0 < C ∧ ∀ T' : ℝ, 2 ≤ T' →
      ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        C * (Real.log (T' + 2)) ^ 2 := by
  obtain ⟨r₀, hr₀, hnorm_ρ⟩ := exists_norm_ge_of_riemannZeta_eq_zero
  obtain ⟨C_u, hC_u, hunit⟩ := exists_zetaZeroCount_unit_strip_le
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C₀ : ℝ := (zetaZeroCount 0 1 : ℝ) / r₀
  set C : ℝ := C₀ / (Real.log 4) ^ 2 + C_u * (1 / Real.log 4 + 1)
  refine ⟨C, by positivity, fun T' hT' ↦ ?_⟩
  set N : ℕ := Nat.ceil T'
  have hT'_le_N : T' ≤ (N : ℝ) := Nat.le_ceil T'
  have hN_lt : (N : ℝ) < T' + 1 := Nat.ceil_lt_add_one (by linarith)
  have hlog4_le : Real.log 4 ≤ Real.log (T' + 2) := Real.log_le_log (by norm_num) (by linarith)
  have hlog_ge1 : 1 ≤ Real.log (T' + 2) / Real.log 4 := (one_le_div hlog4_pos).mpr hlog4_le
  have hsub_T' : zetaZerosInBox 0 T' ⊆ zetaZerosInBox 0 (N : ℝ) := by
    intro ρ hρ
    obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
    exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans hT'_le_N⟩
  have hterm_nn : ∀ ρ : ℂ, 0 ≤ (zetaZeroOrder ρ : ℝ) / ‖ρ‖ := fun _ ↦ by positivity
  have hsum_le_N :
      ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        ∑ ρ ∈ zetaZerosInBox 0 (N : ℝ), (zetaZeroOrder ρ : ℝ) / ‖ρ‖ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub_T' (fun ρ _ _ ↦ hterm_nn ρ)
  have hsum_cov :
      ∑ ρ ∈ zetaZerosInBox 0 (N : ℝ), (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        (∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ) / ‖ρ‖) +
          ∑ k ∈ Finset.Ico 1 N,
            ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
              (zetaZeroOrder ρ : ℝ) / ‖ρ‖ := by
    let S₁ := zetaZerosInBox 0 1
    let S₂ := (Finset.Ico 1 N).biUnion fun k ↦
      zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ)
    have hunion : ∑ ρ ∈ S₁ ∪ S₂, (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        (∑ ρ ∈ S₁, (zetaZeroOrder ρ : ℝ) / ‖ρ‖) +
          ∑ ρ ∈ S₂, (zetaZeroOrder ρ : ℝ) / ‖ρ‖ := by
      have h := Finset.sum_union_inter (s₁ := S₁) (s₂ := S₂)
        (f := fun ρ ↦ (zetaZeroOrder ρ : ℝ) / ‖ρ‖)
      have hnn : 0 ≤ ∑ ρ ∈ S₁ ∩ S₂, (zetaZeroOrder ρ : ℝ) / ‖ρ‖ :=
        Finset.sum_nonneg fun ρ _ ↦ hterm_nn ρ
      linarith
    calc ∑ ρ ∈ zetaZerosInBox 0 (N : ℝ), (zetaZeroOrder ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ S₁ ∪ S₂, (zetaZeroOrder ρ : ℝ) / ‖ρ‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (zetaZerosInBox_subset_union_strips N)
            (fun ρ _ _ ↦ hterm_nn ρ)
      _ ≤ (∑ ρ ∈ S₁, (zetaZeroOrder ρ : ℝ) / ‖ρ‖) +
            ∑ ρ ∈ S₂, (zetaZeroOrder ρ : ℝ) / ‖ρ‖ := hunion
      _ ≤ _ := by
          gcongr
          exact sum_biUnion_le_sum (Finset.Ico 1 N) _ hterm_nn
  have hlow_bd : ∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤ C₀ := by
    have hcnt : ∑ ρ ∈ zetaZerosInBox 0 1, zetaZeroOrder ρ = zetaZeroCount 0 1 := rfl
    calc ∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ) / r₀ := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          have hζ := (mem_zetaZerosInBox.mp hρ).1
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hr₀ (hnorm_ρ ρ hζ)
      _ = (∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ)) / r₀ := by rw [← Finset.sum_div]
      _ = (zetaZeroCount 0 1 : ℝ) / r₀ := by rw [← Nat.cast_sum, hcnt]
  have hlow_scaled : C₀ ≤ (C₀ / (Real.log 4) ^ 2) * (Real.log (T' + 2)) ^ 2 := by
    have h1_le_sq : 1 ≤ (Real.log (T' + 2)) ^ 2 / (Real.log 4) ^ 2 := by
      rw [← div_pow]
      exact one_le_pow₀ hlog_ge1
    calc C₀ = C₀ * 1 := (mul_one _).symm
      _ ≤ C₀ * ((Real.log (T' + 2)) ^ 2 / (Real.log 4) ^ 2) :=
          mul_le_mul_of_nonneg_left h1_le_sq (by positivity)
      _ = (C₀ / (Real.log 4) ^ 2) * (Real.log (T' + 2)) ^ 2 := by ring
  have hstrip_bd : ∀ k ∈ Finset.Ico 1 N,
      ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
        (zetaZeroOrder ρ : ℝ) / ‖ρ‖ ≤
        (C_u * Real.log (T' + 2)) * (k : ℝ)⁻¹ := by
    intro k hk
    obtain ⟨hk1, hkN⟩ := Finset.mem_Ico.mp hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hsub_k : zetaZerosInBox 0 (k : ℝ) ⊆ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) := by
      intro ρ hρ
      obtain ⟨hζ, hlo, hhi, him⟩ := mem_zetaZerosInBox.mp hρ
      exact mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, him.trans (by push_cast; linarith)⟩
    have hdiff_count :
        ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
          (zetaZeroOrder ρ : ℝ) =
          (zetaZeroCount 0 ((k : ℝ) + 1) - zetaZeroCount 0 (k : ℝ) : ℝ) := by
      have heq : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      have hcnt₁ : ∑ ρ ∈ zetaZerosInBox 0 (k : ℝ), zetaZeroOrder ρ = zetaZeroCount 0 (k : ℝ) :=
        rfl
      have hcnt₂ : ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ), zetaZeroOrder ρ =
          zetaZeroCount 0 ((k : ℝ) + 1) := by rw [heq]; rfl
      have hadd := Finset.sum_sdiff (f := zetaZeroOrder) hsub_k
      have hnat : zetaZeroCount 0 ((k : ℝ) + 1) - zetaZeroCount 0 (k : ℝ) =
          ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
            zetaZeroOrder ρ := by
        omega
      have hle_cnt : zetaZeroCount 0 (k : ℝ) ≤ zetaZeroCount 0 ((k : ℝ) + 1) :=
        zetaZeroCount_mono_right (by linarith)
      rw [← Nat.cast_sum, ← hnat, Nat.cast_sub hle_cnt]
    have hk2_le : (k : ℝ) + 2 ≤ T' + 2 := by
      have hk1N : (k + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
      linarith
    have hlog_k_le : Real.log ((k : ℝ) + 2) ≤ Real.log (T' + 2) :=
      Real.log_le_log (by positivity) hk2_le
    calc ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
            (zetaZeroOrder ρ : ℝ) / ‖ρ‖
        ≤ ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
            (zetaZeroOrder ρ : ℝ) / (k : ℝ) := by
          refine Finset.sum_le_sum fun ρ hρ ↦ ?_
          rw [Finset.mem_sdiff] at hρ
          obtain ⟨hζ, hlo, hhi, _⟩ := mem_zetaZerosInBox.mp hρ.1
          have hnot_lt : (k : ℝ) < |ρ.im| := by
            by_contra hle
            push Not at hle
            exact hρ.2 (mem_zetaZerosInBox.mpr ⟨hζ, hlo, hhi, hle⟩)
          have hnorm_ge : (k : ℝ) ≤ ‖ρ‖ := hnot_lt.le.trans (Complex.abs_im_le_norm ρ)
          exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hk_pos hnorm_ge
      _ = (∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
            (zetaZeroOrder ρ : ℝ)) * (k : ℝ)⁻¹ := by
          rw [← Finset.sum_div, div_eq_mul_inv]
      _ = ((zetaZeroCount 0 ((k : ℝ) + 1) - zetaZeroCount 0 (k : ℝ) : ℕ) : ℝ) * (k : ℝ)⁻¹ := by
          have hle_cnt : zetaZeroCount 0 (k : ℝ) ≤ zetaZeroCount 0 ((k : ℝ) + 1) :=
            zetaZeroCount_mono_right (by linarith)
          rw [hdiff_count, ← Nat.cast_sub hle_cnt]
      _ ≤ (C_u * Real.log ((k : ℝ) + 2)) * (k : ℝ)⁻¹ := by
          gcongr
          exact hunit (k : ℝ) (Nat.cast_nonneg k)
      _ ≤ (C_u * Real.log (T' + 2)) * (k : ℝ)⁻¹ := by gcongr
  have hharm : ∑ k ∈ Finset.Ico 1 N, (k : ℝ)⁻¹ ≤ (1 / Real.log 4 + 1) * Real.log (T' + 2) := by
    have hsub_ico : Finset.Ico 1 N ⊆ Finset.Icc 1 N := Finset.Ico_subset_Icc_self
    have h1 : ∑ k ∈ Finset.Ico 1 N, (k : ℝ)⁻¹ ≤ ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub_ico (fun _ _ _ ↦ by positivity)
    have h2 : ∑ k ∈ Finset.Icc 1 N, (k : ℝ)⁻¹ = (harmonic N : ℝ) := by
      rw [harmonic_eq_sum_Icc, Rat.cast_sum]
      simp [Rat.cast_inv]
    have h3 : (harmonic N : ℝ) ≤ 1 + Real.log N := harmonic_le_one_add_log N
    have hN_pos : (0 : ℝ) < N := by linarith
    have h4 : Real.log N ≤ Real.log (T' + 2) := Real.log_le_log hN_pos (by linarith)
    have hlog_split : Real.log (T' + 2) / Real.log 4 + Real.log (T' + 2) =
        (1 / Real.log 4 + 1) * Real.log (T' + 2) := by ring
    linarith
  have hhigh_bd :
      (∑ k ∈ Finset.Ico 1 N,
        ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
          (zetaZeroOrder ρ : ℝ) / ‖ρ‖) ≤
        C_u * (1 / Real.log 4 + 1) * (Real.log (T' + 2)) ^ 2 := by
    calc ∑ k ∈ Finset.Ico 1 N,
          ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
            (zetaZeroOrder ρ : ℝ) / ‖ρ‖
        ≤ ∑ k ∈ Finset.Ico 1 N, (C_u * Real.log (T' + 2)) * (k : ℝ)⁻¹ :=
          Finset.sum_le_sum hstrip_bd
      _ = (C_u * Real.log (T' + 2)) * ∑ k ∈ Finset.Ico 1 N, (k : ℝ)⁻¹ := by
          rw [← Finset.mul_sum]
      _ ≤ (C_u * Real.log (T' + 2)) * ((1 / Real.log 4 + 1) * Real.log (T' + 2)) := by
          gcongr
          exact mul_nonneg hC_u.le (Real.log_nonneg (by linarith))
      _ = C_u * (1 / Real.log 4 + 1) * (Real.log (T' + 2)) ^ 2 := by ring
  calc ∑ ρ ∈ zetaZerosInBox 0 T', (zetaZeroOrder ρ : ℝ) / ‖ρ‖
      ≤ ∑ ρ ∈ zetaZerosInBox 0 (N : ℝ), (zetaZeroOrder ρ : ℝ) / ‖ρ‖ := hsum_le_N
    _ ≤ (∑ ρ ∈ zetaZerosInBox 0 1, (zetaZeroOrder ρ : ℝ) / ‖ρ‖) +
          ∑ k ∈ Finset.Ico 1 N,
            ∑ ρ ∈ zetaZerosInBox 0 ((k + 1 : ℕ) : ℝ) \ zetaZerosInBox 0 (k : ℝ),
              (zetaZeroOrder ρ : ℝ) / ‖ρ‖ := hsum_cov
    _ ≤ (C₀ / (Real.log 4) ^ 2) * (Real.log (T' + 2)) ^ 2 +
          C_u * (1 / Real.log 4 + 1) * (Real.log (T' + 2)) ^ 2 :=
        add_le_add (hlow_bd.trans hlow_scaled) hhigh_bd
    _ = C * (Real.log (T' + 2)) ^ 2 := by dsimp only [C]; ring

end RiemannZeta

section QuasiRiemannHypothesisBounds

private lemma psi_floor_add_half_eq (u : ℝ) :
    Chebyshev.psi ((Nat.floor u : ℝ) + 1 / 2) = Chebyshev.psi u := by
  have hfl : Nat.floor ((Nat.floor u : ℝ) + 1 / 2) = Nat.floor u := by
    rw [Nat.floor_eq_iff (by positivity)]
    exact ⟨by linarith, by linarith⟩
  simp only [Chebyshev.psi, hfl]

private lemma intervalIntegrable_inv_log_pow (k : ℕ) {a b : ℝ} (ha : 2 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ k)⁻¹) volume a b := by
  refine ContinuousOn.intervalIntegrable ?_
  rw [Set.uIcc_of_le hab]
  intro t ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
  exact (((Real.continuousAt_log ht0).pow k).inv₀ (pow_ne_zero k hlogt)).continuousWithinAt

private lemma integral_inv_log_eq {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ =
      x / Real.log x - 2 / Real.log 2 + ∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹ := by
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (Real.log t)⁻¹) volume 2 x := by
    simpa only [pow_one] using intervalIntegrable_inv_log_pow 1 le_rfl hx
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ 2)⁻¹) volume 2 x :=
    intervalIntegrable_inv_log_pow 2 le_rfl hx
  have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
      HasDerivAt (fun u : ℝ ↦ u / Real.log u) ((Real.log t)⁻¹ - ((Real.log t) ^ 2)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    have hd : HasDerivAt (fun u : ℝ ↦ u / Real.log u)
        ((1 * Real.log t - t * t⁻¹) / (Real.log t) ^ 2) t :=
      (hasDerivAt_id t).div (Real.hasDerivAt_log ht0) hlogt
    refine hd.congr_deriv ?_
    field_simp [ht0, hlogt]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint1.sub hint2)
  rw [intervalIntegral.integral_sub hint1 hint2] at hftc
  linarith

/-- Under `QuasiRiemannHypothesis β` with `1 / 2 ≤ β < 1`, Chebyshev's `ψ(x)` satisfies
`|Chebyshev.psi x - x| ≤ C * x ^ β * (Real.log x) ^ 2` for all `x ≥ 2`. -/
theorem QuasiRiemannHypothesis.exists_abs_psi_sub_self_le_rpow_mul_log_sq {β : ℝ}
    (h : QuasiRiemannHypothesis β) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * x ^ β * (Real.log x) ^ 2 := by
  have hβ_pos : 0 < β := by linarith
  have h1mβ_pos : 0 < 1 - β := by linarith
  obtain ⟨C_exp, hC_exp, hexp⟩ := RiemannZeta.exists_psi_truncated_explicit_formula
  obtain ⟨C_z, hC_z, hzero_sum⟩ := RiemannZeta.exists_sum_zetaZeroOrder_div_norm_le
  set A₀ : ℝ := (2 : ℝ) ^ (1 / (1 - β))
  set X₀ : ℝ := max (Real.exp 4 + 1) (2 * A₀ + 1)
  have h16_le_exp4 : (16 : ℝ) ≤ Real.exp 4 := by
    have h1e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) h1e 4
    have hex : (Real.exp 1) ^ 4 = Real.exp 4 := by
      rw [← exp_natCast_mul]; congr 1; norm_num
    norm_num at hp
    linarith
  have hX₀_ge17 : 17 ≤ X₀ := by linarith [le_max_left (Real.exp 4 + 1) (2 * A₀ + 1)]
  set C_large : ℝ := 8 * (C_exp * 2 + C_z + 1)
  set C_small : ℝ := (Real.log 4 + 5) * X₀ / ((2 : ℝ) ^ β * (Real.log 2) ^ 2)
  set C : ℝ := max C_large C_small
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun x hx2 ↦ ?_⟩
  have hx_pos : 0 < x := by linarith
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  rcases le_or_gt X₀ x with hx_big | hx_small
  · set m : ℕ := Nat.floor x
    set x₁ : ℝ := (m : ℝ) + 1 / 2
    have hm_le : (m : ℝ) ≤ x := Nat.floor_le hx_pos.le
    have hm_gt : x - 1 < (m : ℝ) := Nat.sub_one_lt_floor x
    have hx₁_sub : |x₁ - x| ≤ 1 := by
      dsimp only [x₁]
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hx₁_le_two : x₁ ≤ 2 * x := by dsimp only [x₁]; linarith
    have hx₁_ge16 : 16 ≤ x₁ := by
      have : Real.exp 4 + 1 ≤ X₀ := le_max_left _ _
      dsimp only [x₁]
      linarith
    have hx₁_pos : 0 < x₁ := by linarith
    have hm_ge2 : 2 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hx₁_A₀ : A₀ ≤ x₁ := by
      have h1 : 2 * A₀ + 1 ≤ X₀ := le_max_right _ _
      have hA₀_ge2 : 2 ≤ A₀ := by
        dsimp only [A₀]
        have h1_le : 1 ≤ 1 / (1 - β) := one_le_one_div h1mβ_pos (by linarith)
        calc (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
          _ ≤ (2 : ℝ) ^ (1 / (1 - β)) := Real.rpow_le_rpow_of_exponent_le one_le_two h1_le
      dsimp only [x₁]
      linarith
    have hlogx₁_ge1 : 1 ≤ Real.log x₁ := by
      have he4 : Real.exp 1 ≤ x₁ := by
        have h1 : Real.exp 4 + 1 ≤ X₀ := le_max_left _ _
        have h2 : Real.exp 1 ≤ Real.exp 4 := Real.exp_le_exp.mpr (by norm_num)
        dsimp only [x₁]
        linarith
      have hlog_e := Real.log_le_log (Real.exp_pos 1) he4
      rwa [Real.log_exp] at hlog_e
    set T : ℝ := x₁ ^ (1 - β)
    have hT_ge2 : 2 ≤ T := by
      have hp := Real.rpow_le_rpow (by positivity) hx₁_A₀ h1mβ_pos.le
      dsimp only [A₀] at hp
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel h1mβ_pos.ne', Real.rpow_one] at hp
      exact hp
    have hT_le_quarter : T ≤ x₁ / 4 := by
      have h1mβ_le : 1 - β ≤ 1 / 2 := by linarith
      have hsqrt_le : T ≤ Real.sqrt x₁ := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) h1mβ_le
      have h4_le_sqrt : 4 ≤ Real.sqrt x₁ := by
        have h4eq : (4 : ℝ) = Real.sqrt 16 := by
          rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h4eq]
        exact Real.sqrt_le_sqrt hx₁_ge16
      have hsq : 4 * Real.sqrt x₁ ≤ x₁ := by
        calc 4 * Real.sqrt x₁ ≤ Real.sqrt x₁ * Real.sqrt x₁ :=
              mul_le_mul_of_nonneg_right h4_le_sqrt (Real.sqrt_nonneg _)
          _ = x₁ := Real.mul_self_sqrt hx₁_pos.le
      linarith
    have hT1_le_m : T + 1 ≤ (m : ℝ) := by dsimp only [x₁] at *; linarith
    obtain ⟨T', hT'_lo, hT'_hi, hformula⟩ := hexp T hT_ge2
    have hform := hformula m hm_ge2 hT1_le_m
    dsimp only at hform
    change ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) +
        ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
        C_exp * (x₁ * (Real.log x₁) ^ 2 / T + Real.log x₁) at hform
    have hT'_ge2 : 2 ≤ T' := hT_ge2.trans hT'_lo
    have hT'2_le_x₁ : T' + 2 ≤ x₁ := by linarith
    have hlogT'_le : Real.log (T' + 2) ≤ Real.log x₁ :=
      Real.log_le_log (by linarith) hT'2_le_x₁
    have hZ_norm :
        ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
            (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
          C_z * x₁ ^ β * (Real.log x₁) ^ 2 := by
      have hterm : ∀ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
          ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ ≤
            x₁ ^ β * ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) := by
        intro ρ hρ
        obtain ⟨hgt0, hlt1⟩ := RiemannZeta.re_mem_Ioo_of_mem_zetaZerosInBox le_rfl hρ
        have hζ := (RiemannZeta.mem_zetaZerosInBox.mp hρ).1
        have hre_le : ρ.re ≤ β := h.re_le hgt0 hlt1 hζ
        have hpow_le : x₁ ^ ρ.re ≤ x₁ ^ β :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) hre_le
        rw [norm_div, norm_mul, Complex.norm_natCast,
          Complex.norm_cpow_eq_rpow_re_of_pos hx₁_pos]
        calc (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ ρ.re / ‖ρ‖
            ≤ (RiemannZeta.zetaZeroOrder ρ : ℝ) * x₁ ^ β / ‖ρ‖ := by gcongr
          _ = x₁ ^ β * ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) := by ring
      have hsum := hzero_sum T' hT'_ge2
      calc ‖∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖
          ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              ‖(RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ‖ := norm_sum_le _ _
        _ ≤ ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              x₁ ^ β * ((RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖) := Finset.sum_le_sum hterm
        _ = x₁ ^ β * ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
              (RiemannZeta.zetaZeroOrder ρ : ℝ) / ‖ρ‖ := by rw [← Finset.mul_sum]
        _ ≤ x₁ ^ β * (C_z * (Real.log (T' + 2)) ^ 2) := by gcongr
        _ ≤ x₁ ^ β * (C_z * (Real.log x₁) ^ 2) := by
            gcongr
            exact Real.log_nonneg (by linarith)
        _ = C_z * x₁ ^ β * (Real.log x₁) ^ 2 := by ring
    have hper1 : x₁ * (Real.log x₁) ^ 2 / T = x₁ ^ β * (Real.log x₁) ^ 2 := by
      have hx_fac : x₁ / T = x₁ ^ β := by
        dsimp only [T]
        rw [div_eq_iff (Real.rpow_pos_of_pos hx₁_pos _).ne',
          ← Real.rpow_add hx₁_pos, show β + (1 - β) = 1 by ring, Real.rpow_one]
      rw [mul_div_right_comm, hx_fac]
    have hx₁_rpow_ge1 : 1 ≤ x₁ ^ β := Real.one_le_rpow (by linarith) hβ_pos.le
    have hper2 : Real.log x₁ ≤ x₁ ^ β * (Real.log x₁) ^ 2 := by
      have hlog_sq : Real.log x₁ ≤ (Real.log x₁) ^ 2 := by
        calc Real.log x₁ = Real.log x₁ * 1 := (mul_one _).symm
          _ ≤ Real.log x₁ * Real.log x₁ := by gcongr
          _ = (Real.log x₁) ^ 2 := (sq _).symm
      calc Real.log x₁ = 1 * Real.log x₁ := (one_mul _).symm
        _ ≤ x₁ ^ β * (Real.log x₁) ^ 2 :=
            mul_le_mul hx₁_rpow_ge1 hlog_sq (by positivity) (by positivity)
    have hone_le : 1 ≤ x₁ ^ β * (Real.log x₁) ^ 2 := by
      have h1 : 1 ≤ (Real.log x₁) ^ 2 := one_le_pow₀ hlogx₁_ge1
      nlinarith
    have hpsi_x₁ : |Chebyshev.psi x₁ - x₁| ≤ (C_exp * 2 + C_z) * x₁ ^ β * (Real.log x₁) ^ 2 := by
      have hnorm_eq : |Chebyshev.psi x₁ - x₁| = ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ)‖ := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      set Z : ℂ := ∑ ρ ∈ RiemannZeta.zetaZerosInBox 0 T',
        (RiemannZeta.zetaZeroOrder ρ : ℂ) * (x₁ : ℂ) ^ ρ / ρ
      have htri : ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ)‖ ≤
          ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z‖ + ‖Z‖ := by
        have h_sub := norm_sub_le ((Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z) Z
        rwa [add_sub_cancel_right] at h_sub
      have hform' : ‖(Chebyshev.psi x₁ : ℂ) - (x₁ : ℂ) + Z‖ ≤
          C_exp * (2 * (x₁ ^ β * (Real.log x₁) ^ 2)) := by
        refine hform.trans (mul_le_mul_of_nonneg_left ?_ hC_exp.le)
        rw [hper1]
        linarith
      linarith
    have hpsi_x : |Chebyshev.psi x - x| ≤ (C_exp * 2 + C_z + 1) * x₁ ^ β * (Real.log x₁) ^ 2 := by
      have htri : |Chebyshev.psi x - x| ≤ |Chebyshev.psi x₁ - x₁| + |x₁ - x| := by
        rw [← psi_floor_add_half_eq x]
        have hid : Chebyshev.psi x₁ - x = (Chebyshev.psi x₁ - x₁) + (x₁ - x) := by ring
        rw [hid]
        exact abs_add_le _ _
      linarith
    have hpow_conv : x₁ ^ β ≤ 2 * x ^ β := by
      have h1 : x₁ ^ β ≤ (2 * x) ^ β := Real.rpow_le_rpow hx₁_pos.le hx₁_le_two hβ_pos.le
      rw [Real.mul_rpow (by norm_num) hx_pos.le] at h1
      have h2β : (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two hβ₁.le
      rw [Real.rpow_one] at h2β
      nlinarith [Real.rpow_nonneg hx_pos.le β]
    have hlog_conv : (Real.log x₁) ^ 2 ≤ 4 * (Real.log x) ^ 2 := by
      have h1 : Real.log x₁ ≤ 2 * Real.log x := by
        calc Real.log x₁ ≤ Real.log (2 * x) := Real.log_le_log hx₁_pos hx₁_le_two
          _ = Real.log 2 + Real.log x := Real.log_mul (by norm_num) hx_pos.ne'
          _ ≤ Real.log x + Real.log x := by gcongr
          _ = 2 * Real.log x := by ring
      calc (Real.log x₁) ^ 2 ≤ (2 * Real.log x) ^ 2 := by gcongr
        _ = 4 * (Real.log x) ^ 2 := by ring
    calc |Chebyshev.psi x - x|
        ≤ (C_exp * 2 + C_z + 1) * x₁ ^ β * (Real.log x₁) ^ 2 := hpsi_x
      _ ≤ (C_exp * 2 + C_z + 1) * (2 * x ^ β) * (4 * (Real.log x) ^ 2) := by
          gcongr
      _ = C_large * x ^ β * (Real.log x) ^ 2 := by dsimp only [C_large]; ring
      _ ≤ C * x ^ β * (Real.log x) ^ 2 := by gcongr; exact le_max_left _ _
  · have hpsi_ub : Chebyshev.psi x ≤ (Real.log 4 + 4) * x :=
      Chebyshev.psi_le_const_mul_self hx_pos.le
    have hpsi_nn : 0 ≤ Chebyshev.psi x := Chebyshev.psi_nonneg x
    have habs_lin : |Chebyshev.psi x - x| ≤ (Real.log 4 + 5) * x := by
      rw [abs_le]
      have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      constructor <;> nlinarith
    have hpow_ge : (2 : ℝ) ^ β ≤ x ^ β := Real.rpow_le_rpow (by norm_num) hx2 hβ_pos.le
    have hlog_ge : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 := by
      gcongr
    have hden_le : (2 : ℝ) ^ β * (Real.log 2) ^ 2 ≤ x ^ β * (Real.log x) ^ 2 :=
      mul_le_mul hpow_ge hlog_ge (by positivity) (by positivity)
    have h1_le : 1 ≤ x ^ β * (Real.log x) ^ 2 / ((2 : ℝ) ^ β * (Real.log 2) ^ 2) :=
      (one_le_div (by positivity)).mpr hden_le
    calc |Chebyshev.psi x - x|
        ≤ (Real.log 4 + 5) * X₀ := by nlinarith [habs_lin, hx_small]
      _ = ((Real.log 4 + 5) * X₀) * 1 := (mul_one _).symm
      _ ≤ ((Real.log 4 + 5) * X₀) *
            (x ^ β * (Real.log x) ^ 2 / ((2 : ℝ) ^ β * (Real.log 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = C_small * x ^ β * (Real.log x) ^ 2 := by dsimp only [C_small]; ring
      _ ≤ C * x ^ β * (Real.log x) ^ 2 := by gcongr; exact le_max_right _ _

/-- Under `QuasiRiemannHypothesis β` with `1 / 2 ≤ β < 1`, Chebyshev's `θ(x)` satisfies
`|Chebyshev.theta x - x| ≤ C * x ^ β * (Real.log x) ^ 2` for all `x ≥ 2`. -/
theorem QuasiRiemannHypothesis.exists_abs_theta_sub_self_le_rpow_mul_log_sq {β : ℝ}
    (h : QuasiRiemannHypothesis β) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * x ^ β * (Real.log x) ^ 2 := by
  obtain ⟨C₁, hC₁, hpsi⟩ := h.exists_abs_psi_sub_self_le_rpow_mul_log_sq hβ₀ hβ₁
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨C₁ + 2 / Real.log 2, by positivity, fun x hx ↦ ?_⟩
  have hlogx_ge : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h1_le : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2_pos).mpr hlogx_ge
  have hsqrt_le : Real.sqrt x ≤ x ^ β := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hβ₀
  have hdiff : |Chebyshev.psi x - Chebyshev.theta x| ≤
      (2 / Real.log 2) * x ^ β * (Real.log x) ^ 2 := by
    have hlogx_nn : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
    have hlog_mul : Real.log x ≤ Real.log x * (Real.log x / Real.log 2) :=
      le_mul_of_one_le_right hlogx_nn h1_le
    calc |Chebyshev.psi x - Chebyshev.theta x|
        ≤ 2 * Real.sqrt x * Real.log x :=
          Chebyshev.abs_psi_sub_theta_le_sqrt_mul_log (by linarith)
      _ ≤ 2 * x ^ β * (Real.log x * (Real.log x / Real.log 2)) := by
          gcongr
      _ = (2 / Real.log 2) * x ^ β * (Real.log x) ^ 2 := by ring
  have htri : |Chebyshev.theta x - x| ≤
      |Chebyshev.psi x - x| + |Chebyshev.psi x - Chebyshev.theta x| := by
    have hid : Chebyshev.theta x - x =
        (Chebyshev.psi x - x) - (Chebyshev.psi x - Chebyshev.theta x) := by ring
    rw [hid]
    exact abs_sub _ _
  calc |Chebyshev.theta x - x|
      ≤ C₁ * x ^ β * (Real.log x) ^ 2 + (2 / Real.log 2) * x ^ β * (Real.log x) ^ 2 :=
        htri.trans (add_le_add (hpsi x hx) hdiff)
    _ = (C₁ + 2 / Real.log 2) * x ^ β * (Real.log x) ^ 2 := by ring

/-- Under `QuasiRiemannHypothesis β` with `1 / 2 ≤ β < 1`, the prime-counting error relative to
`TauCeti.Real.logIntegral` satisfies `|π(⌊x⌋₊) - Li(x)| ≤ C * x ^ β * Real.log x` for all
`x ≥ 2`. -/
theorem QuasiRiemannHypothesis.exists_abs_primeCounting_sub_logIntegral_le_rpow_mul_log {β : ℝ}
    (h : QuasiRiemannHypothesis β) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * x ^ β * Real.log x := by
  have hβ_pos : 0 < β := by linarith
  obtain ⟨C_θ, hC_θ, htheta⟩ := h.exists_abs_theta_sub_self_le_rpow_mul_log_sq hβ₀ hβ₁
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set C : ℝ := C_θ + 2 / ((2 : ℝ) ^ β * (Real.log 2) ^ 2) + C_θ / (β * Real.log 2)
  refine ⟨C, by positivity, fun x hx ↦ ?_⟩
  have hlogx_pos : 0 < Real.log x := Real.log_pos (by linarith)
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hpi := Chebyshev.primeCounting_eq_theta_div_log_add_integral hx
  have hli_def : TauCeti.Real.logIntegral x = ∫ t in (2 : ℝ)..x, (Real.log t)⁻¹ :=
    TauCeti.Real.logIntegral_def x
  have hli := integral_inv_log_eq hx
  have hint_theta : IntervalIntegrable
      (fun t : ℝ ↦ Chebyshev.theta t / (t * (Real.log t) ^ 2)) volume 2 x := by
    rw [intervalIntegrable_iff, Set.uIoc_of_le hx, ← integrableOn_Icc_iff_integrableOn_Ioc]
    exact Chebyshev.integrableOn_theta_div_id_mul_log_sq x
  have hint_inv2 : IntervalIntegrable (fun t : ℝ ↦ ((Real.log t) ^ 2)⁻¹) volume 2 x :=
    intervalIntegrable_inv_log_pow 2 le_rfl hx
  have hint_sub : (∫ t in (2 : ℝ)..x, Chebyshev.theta t / (t * (Real.log t) ^ 2)) -
      (∫ t in (2 : ℝ)..x, ((Real.log t) ^ 2)⁻¹) =
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
    rw [← intervalIntegral.integral_sub hint_theta hint_inv2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
    field_simp [ht0, hlogt]
  have hid : (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x =
      (Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
        ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2) := by
    rw [hli_def, hpi, hli, ← hint_sub]
    ring
  have hterm1 : |(Chebyshev.theta x - x) / Real.log x| ≤ C_θ * x ^ β * Real.log x := by
    rw [abs_div, abs_of_pos hlogx_pos]
    calc |Chebyshev.theta x - x| / Real.log x
        ≤ (C_θ * x ^ β * (Real.log x) ^ 2) / Real.log x := by gcongr; exact htheta x hx
      _ = C_θ * x ^ β * Real.log x := by
          rw [sq]; field_simp [hlogx_pos.ne']
  have hterm2 : |2 / Real.log 2| ≤
      (2 / ((2 : ℝ) ^ β * (Real.log 2) ^ 2)) * x ^ β * Real.log x := by
    rw [abs_of_pos (by positivity)]
    have hpow_ge : (2 : ℝ) ^ β ≤ x ^ β := Real.rpow_le_rpow (by norm_num) hx hβ_pos.le
    have h1_le : 1 ≤ (x ^ β * Real.log x) / ((2 : ℝ) ^ β * Real.log 2) :=
      (one_le_div (by positivity)).mpr (mul_le_mul hpow_ge hlog2_le hlog2_pos.le (by positivity))
    calc 2 / Real.log 2 = (2 / Real.log 2) * 1 := (mul_one _).symm
      _ ≤ (2 / Real.log 2) * ((x ^ β * Real.log x) / ((2 : ℝ) ^ β * Real.log 2)) :=
          mul_le_mul_of_nonneg_left h1_le (by positivity)
      _ = (2 / ((2 : ℝ) ^ β * (Real.log 2) ^ 2)) * x ^ β * Real.log x := by ring
  have hterm3 : |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
      (C_θ / (β * Real.log 2)) * x ^ β * Real.log x := by
    have hint_diff : IntervalIntegrable
        (fun t : ℝ ↦ (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)) volume 2 x := by
      rw [intervalIntegrable_iff]
      refine ((intervalIntegrable_iff.mp (hint_theta.sub hint_inv2)).congr_fun ?_
        measurableSet_uIoc)
      intro t ht
      rw [Set.uIoc_of_le hx] at ht
      have ht0 : t ≠ 0 := by linarith [ht.1]
      have hlogt : Real.log t ≠ 0 := (Real.log_pos (by linarith [ht.1])).ne'
      field_simp [ht0, hlogt]
    have hint_rpow : IntervalIntegrable (fun t : ℝ ↦ C_θ * t ^ (β - 1)) volume 2 x := by
      refine (intervalIntegral.intervalIntegrable_rpow' ?_).const_mul C_θ
      linarith
    have hpt : ∀ t ∈ Set.Icc (2 : ℝ) x,
        |(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤ C_θ * t ^ (β - 1) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith [ht.1])
      rw [abs_div, abs_of_pos (mul_pos ht_pos (pow_pos hlogt_pos 2))]
      calc |Chebyshev.theta t - t| / (t * (Real.log t) ^ 2)
          ≤ (C_θ * t ^ β * (Real.log t) ^ 2) / (t * (Real.log t) ^ 2) := by
            gcongr; exact htheta t ht.1
        _ = C_θ * (t ^ β / t) := by
            field_simp [ht_pos.ne', hlogt_pos.ne']
        _ = C_θ * t ^ (β - 1) := by
            rw [Real.rpow_sub ht_pos, Real.rpow_one]
    have hint_eval : ∫ t in (2 : ℝ)..x, t ^ (β - 1) = (x ^ β - (2 : ℝ) ^ β) / β := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (2 : ℝ)) (b := x)
        (f := fun t : ℝ ↦ t ^ β / β) (f' := fun t : ℝ ↦ t ^ (β - 1)) (fun t ht ↦ by
          rw [Set.uIcc_of_le hx] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have hd := (Real.hasDerivAt_rpow_const (p := β) (x := t) (Or.inl ht0)).div_const β
          refine hd.congr_deriv ?_
          field_simp [hβ_pos.ne'])
        (intervalIntegral.intervalIntegrable_rpow' (by linarith))
      simpa only [sub_div] using hftc
    have h1_le : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2_pos).mpr hlog2_le
    calc |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|
        ≤ ∫ t in (2 : ℝ)..x, |(Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| :=
          intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (2 : ℝ)..x, C_θ * t ^ (β - 1) :=
          intervalIntegral.integral_mono_on hx hint_diff.abs hint_rpow hpt
      _ = C_θ * ∫ t in (2 : ℝ)..x, t ^ (β - 1) := intervalIntegral.integral_const_mul _ _
      _ = C_θ * ((x ^ β - (2 : ℝ) ^ β) / β) := by rw [hint_eval]
      _ ≤ C_θ * (x ^ β / β) := by
          gcongr
          linarith [Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2) β]
      _ ≤ C_θ * (x ^ β / β) * (Real.log x / Real.log 2) :=
          le_mul_of_one_le_right (by positivity) h1_le
      _ = (C_θ / (β * Real.log 2)) * x ^ β * Real.log x := by ring
  rw [hid]
  have htri : |(Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
      ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| ≤
      |(Chebyshev.theta x - x) / Real.log x| + |2 / Real.log 2| +
        |∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)| :=
    (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  calc |(Chebyshev.theta x - x) / Real.log x + 2 / Real.log 2 +
          ∫ t in (2 : ℝ)..x, (Chebyshev.theta t - t) / (t * (Real.log t) ^ 2)|
      ≤ C_θ * x ^ β * Real.log x +
          (2 / ((2 : ℝ) ^ β * (Real.log 2) ^ 2)) * x ^ β * Real.log x +
          (C_θ / (β * Real.log 2)) * x ^ β * Real.log x :=
        htri.trans (add_le_add (add_le_add hterm1 hterm2) hterm3)
    _ = C * x ^ β * Real.log x := by dsimp only [C]; ring

/-- Under `QuasiRiemannHypothesis β` with `1 / 2 ≤ β < 1`, the prime-counting error relative to
`Real.pvLogIntegral` satisfies `|π(⌊x⌋₊) - li(x)| ≤ C * x ^ β * Real.log x` for all `x ≥ 2`. -/
theorem QuasiRiemannHypothesis.exists_abs_primeCounting_sub_pvLogIntegral_le_rpow_mul_log {β : ℝ}
    (h : QuasiRiemannHypothesis β) (hβ₀ : 1 / 2 ≤ β) (hβ₁ : β < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤ C * x ^ β * Real.log x := by
  have hβ_pos : 0 < β := by linarith
  obtain ⟨C₁, hC₁, hli⟩ := h.exists_abs_primeCounting_sub_logIntegral_le_rpow_mul_log hβ₀ hβ₁
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set K : ℝ := |Real.pvLogIntegral 2| / ((2 : ℝ) ^ β * Real.log 2)
  refine ⟨C₁ + K, by positivity, fun x hx ↦ ?_⟩
  have hid : (⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x =
      ((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) - Real.pvLogIntegral 2 := by
    linarith [Real.pvLogIntegral_sub_logIntegral_eq (by linarith : 1 < x)]
  have hpow_ge : (2 : ℝ) ^ β ≤ x ^ β := Real.rpow_le_rpow (by norm_num) hx hβ_pos.le
  have hlog2_le : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h1_le : 1 ≤ x ^ β * Real.log x / ((2 : ℝ) ^ β * Real.log 2) :=
    (one_le_div (by positivity)).mpr (mul_le_mul hpow_ge hlog2_le hlog2_pos.le (by positivity))
  have hconst : |Real.pvLogIntegral 2| ≤ K * x ^ β * Real.log x := by
    calc |Real.pvLogIntegral 2| = |Real.pvLogIntegral 2| * 1 := (mul_one _).symm
      _ ≤ |Real.pvLogIntegral 2| * (x ^ β * Real.log x / ((2 : ℝ) ^ β * Real.log 2)) :=
          mul_le_mul_of_nonneg_left h1_le (abs_nonneg _)
      _ = K * x ^ β * Real.log x := by dsimp only [K]; ring
  rw [hid]
  calc |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) - Real.pvLogIntegral 2|
      ≤ |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| + |Real.pvLogIntegral 2| :=
        abs_sub _ _
    _ ≤ C₁ * x ^ β * Real.log x + K * x ^ β * Real.log x := add_le_add (hli x hx) hconst
    _ = (C₁ + K) * x ^ β * Real.log x := by ring

end QuasiRiemannHypothesisBounds

section RiemannHypothesisBounds

/-- **Von Koch's theorem for `Chebyshev.psi`**: assuming `RiemannHypothesis`, there exists `C > 0`
such that `|Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2` for all `x ≥ 2`. -/
theorem RiemannHypothesis.exists_abs_psi_sub_self_le_sqrt_mul_log_sq (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.psi x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ :=
    (quasiRiemannHypothesis_half_iff.mpr hRH).exists_abs_psi_sub_self_le_rpow_mul_log_sq
      le_rfl (by norm_num)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact hbd x hx

/-- **Von Koch's theorem for `Chebyshev.theta`**: assuming `RiemannHypothesis`, there exists `C > 0`
such that `|Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2` for all `x ≥ 2`. -/
theorem RiemannHypothesis.exists_abs_theta_sub_self_le_sqrt_mul_log_sq (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |Chebyshev.theta x - x| ≤ C * Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C, hC, hbd⟩ :=
    (quasiRiemannHypothesis_half_iff.mpr hRH).exists_abs_theta_sub_self_le_rpow_mul_log_sq
      le_rfl (by norm_num)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact hbd x hx

/-- **Von Koch's theorem for `Nat.primeCounting` vs `TauCeti.Real.logIntegral`**: assuming
`RiemannHypothesis`, there exists `C > 0` such that
`|((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * Real.sqrt x * Real.log x`
for all `x ≥ 2`. -/
theorem RiemannHypothesis.exists_abs_primeCounting_sub_logIntegral_le_sqrt_mul_log
    (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x)| ≤ C * Real.sqrt x * Real.log x := by
  obtain ⟨C, hC, hbd⟩ :=
    (quasiRiemannHypothesis_half_iff.mpr
      hRH).exists_abs_primeCounting_sub_logIntegral_le_rpow_mul_log le_rfl (by norm_num)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact hbd x hx

/-- **Von Koch's theorem for `Nat.primeCounting` vs `Real.pvLogIntegral`**: assuming
`RiemannHypothesis`, there exists `C > 0` such that
`|((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤ C * Real.sqrt x * Real.log x`
for all `x ≥ 2`. -/
theorem RiemannHypothesis.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log
    (hRH : RiemannHypothesis) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      |((⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x)| ≤ C * Real.sqrt x * Real.log x := by
  obtain ⟨C, hC, hbd⟩ :=
    (quasiRiemannHypothesis_half_iff.mpr
      hRH).exists_abs_primeCounting_sub_pvLogIntegral_le_rpow_mul_log le_rfl (by norm_num)
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  rw [Real.sqrt_eq_rpow]
  exact hbd x hx

/-- Asymptotic `IsBigO` form of von Koch's theorem for `Chebyshev.psi` under `RiemannHypothesis`.
-/
theorem RiemannHypothesis.isBigO_psi_sub_self_sqrt_mul_log_sq (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.psi x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C, _, hbd⟩ := hRH.exists_abs_psi_sub_self_le_sqrt_mul_log_sq
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact hbd x hx

/-- Asymptotic `IsBigO` form of von Koch's theorem for `Chebyshev.theta` under
`RiemannHypothesis`. -/
theorem RiemannHypothesis.isBigO_theta_sub_self_sqrt_mul_log_sq (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ Chebyshev.theta x - x) =O[atTop] fun x : ℝ ↦ Real.sqrt x * (Real.log x) ^ 2 := by
  obtain ⟨C, _, hbd⟩ := hRH.exists_abs_theta_sub_self_le_sqrt_mul_log_sq
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (by positivity), ← mul_assoc]
  exact hbd x hx

/-- Asymptotic `IsBigO` form of von Koch's theorem for `Nat.primeCounting` relative to
`TauCeti.Real.logIntegral` under `RiemannHypothesis`. -/
theorem RiemannHypothesis.isBigO_primeCounting_sub_logIntegral_sqrt_mul_log
    (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - TauCeti.Real.logIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x := by
  obtain ⟨C, _, hbd⟩ := hRH.exists_abs_primeCounting_sub_logIntegral_le_sqrt_mul_log
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))),
    ← mul_assoc]
  exact hbd x hx

/-- Asymptotic `IsBigO` form of von Koch's theorem for `Nat.primeCounting` relative to
`Real.pvLogIntegral` under `RiemannHypothesis`. -/
theorem RiemannHypothesis.isBigO_primeCounting_sub_pvLogIntegral_sqrt_mul_log
    (hRH : RiemannHypothesis) :
    (fun x : ℝ ↦ (⌊x⌋₊.primeCounting : ℝ) - Real.pvLogIntegral x) =O[atTop]
      fun x : ℝ ↦ Real.sqrt x * Real.log x := by
  obtain ⟨C, _, hbd⟩ := hRH.exists_abs_primeCounting_sub_pvLogIntegral_le_sqrt_mul_log
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with x hx
  rw [Real.norm_eq_abs,
    Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.log_nonneg (by linarith))),
    ← mul_assoc]
  exact hbd x hx

end RiemannHypothesisBounds

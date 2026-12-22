module

public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import TauCeti.NumberTheory.LSeries.Convergence

import PaperLib.NumberTheory.LSeries.Conditional
import Mathlib.Analysis.Complex.HalfPlane

/-!
# Generalized Dirichlet Series, Abscissae, and Gap Conditions

This module develops generalized Dirichlet series $\sum_{n=0}^\infty a_n e^{-\lambda_n s}$ attached
to real frequencies $\lambda : \mathbb{N} \to \mathbb{R}$ and complex coefficients
$a : \mathbb{N} \to \mathbb{C}$, together with the Bohr--Landau--Bayart hierarchy of gap conditions:

* **Admissible frequencies, partial sums, and abscissae**: `PaperLib.Beurling.IsAdmissibleFreqSeq`,
  `PaperLib.Beurling.genDirichletTerm`, `PaperLib.Beurling.genDirichletPartialSum`,
  `PaperLib.Beurling.GenDirichletConverges`,
  `PaperLib.Beurling.GenDirichletUniformConvergesOn`, `PaperLib.Beurling.GenDirichletAbsConverges`,
  `PaperLib.Beurling.genDirichletSum`, and extended-real abscissae
  `PaperLib.Beurling.genAbscissaConv`,
  `PaperLib.Beurling.genAbscissaUniform`, `PaperLib.Beurling.genAbscissaAbs`, bridged to `LSeries`
  and
  `TauCeti.LSeriesConverges` at $\lambda_n = \log(n + 1)$.
* **Abel summation, half-plane convergence, holomorphy, and ordering**: summation-by-parts bounds on
  `Finset.Ico m n`, compact/Stolz-sector uniform convergence, holomorphy of `genDirichletSum` on
  $\{\sigma_c < \mathrm{Re}(s)\}$, $\sigma_c \le \sigma_u \le \sigma_a$, and equality for $a_n \ge
  0$.
* **Gap conditions, strip width, and witnesses**: `PaperLib.Beurling.SatisfiesBohrConditionWith`,
  `PaperLib.Beurling.SatisfiesBohrCondition`, `PaperLib.Beurling.SatisfiesLandauCondition`,
  `PaperLib.Beurling.SatisfiesBayartCondition`, `PaperLib.Beurling.HasBohrProperty`, Bohr $\implies$
  Landau
  $\implies$ Bayart, $\sigma_a \le \sigma_c + c_2$, and $\lambda_n = \log(n + 1)$ versus
  $\lambda_n = \sqrt{\log(n + 3)}$.

## Main declarations

- `PaperLib.Beurling.IsAdmissibleFreqSeq`, `PaperLib.Beurling.genDirichletTerm`,
  `PaperLib.Beurling.genDirichletPartialSum`,
  `PaperLib.Beurling.GenDirichletConverges`, `PaperLib.Beurling.GenDirichletUniformConvergesOn`,
  `PaperLib.Beurling.GenDirichletAbsConverges`, `PaperLib.Beurling.genDirichletSum`
- `PaperLib.Beurling.genAbscissaConv`, `PaperLib.Beurling.genAbscissaUniform`,
  `PaperLib.Beurling.genAbscissaAbs`,
  `PaperLib.Beurling.genDirichletConverges_log_add_one_iff`,
  `PaperLib.Beurling.genDirichletAbsConverges_log_add_one_iff`,
  `PaperLib.Beurling.genDirichletSum_log_add_one_eq_LSeries`,
  `PaperLib.Beurling.genAbscissaConv_log_add_one`,
  `PaperLib.Beurling.genAbscissaAbs_log_add_one`
- `PaperLib.Beurling.norm_sum_Ico_genDirichletTerm_le`,
  `PaperLib.Beurling.GenDirichletConverges.of_re_lt_re`,
  `PaperLib.Beurling.GenDirichletConverges.uniformConvergesOn_compact`,
  `PaperLib.Beurling.GenDirichletConverges.uniformConvergesOn_stolzSector`,
  `PaperLib.Beurling.differentiableOn_genDirichletSum`,
  `PaperLib.Beurling.genAbscissaConv_le_genAbscissaUniform`,
  `PaperLib.Beurling.genAbscissaUniform_le_genAbscissaAbs`,
  `PaperLib.Beurling.genAbscissaConv_eq_genAbscissaAbs_of_nonneg`
- `PaperLib.Beurling.SatisfiesBohrConditionWith`, `PaperLib.Beurling.SatisfiesBohrCondition`,
  `PaperLib.Beurling.SatisfiesLandauCondition`, `PaperLib.Beurling.SatisfiesBayartCondition`,
  `PaperLib.Beurling.HasBohrProperty`, `PaperLib.Beurling.satisfiesBohrCondition_iff_exp_rpow`,
  `PaperLib.Beurling.SatisfiesBohrCondition.satisfiesLandauCondition`,
  `PaperLib.Beurling.SatisfiesLandauCondition.satisfiesBayartCondition`,
  `PaperLib.Beurling.exists_pos_le_rpow_succ_sub_of_rpow_gap`,
  `PaperLib.Beurling.summable_rpow_neg_of_rpow_gap`,
  `PaperLib.Beurling.SatisfiesBohrConditionWith.summable_exp_neg_mul`,
  `PaperLib.Beurling.SatisfiesBohrConditionWith.genAbscissaAbs_le_add`,
  `PaperLib.Beurling.satisfiesLandauCondition_sqrt_log_add_three`,
  `PaperLib.Beurling.not_satisfiesBohrCondition_sqrt_log_add_three`

## References

* Frederik Broucke, Athanasios Kouroupis, Karl-Mikael Perfekt, *A note on Bohr's theorem for
  Beurling integer systems*, arXiv:2301.11782 (2023) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Finset MeasureTheory Set
open scoped Topology

namespace PaperLib.Beurling

/-! ### 1. Admissible Frequency Sequences and Generalized Dirichlet Series -/

/-- An admissible frequency sequence $\lambda : \mathbb{N} \to \mathbb{R}$ is nonnegative,
strictly increasing, and diverges to $+\infty$. -/
structure IsAdmissibleFreqSeq (lam : ℕ → ℝ) : Prop where
  /-- Every frequency $\lambda_n$ is nonnegative. -/
  nonneg : ∀ n, 0 ≤ lam n
  /-- The frequency sequence $\lambda$ is strictly increasing. -/
  strictMono : StrictMono lam
  /-- The frequencies tend to $+\infty$ as $n \to \infty$. -/
  tendsto_atTop : Filter.Tendsto lam Filter.atTop Filter.atTop

/-- Conjunction characterization of `PaperLib.Beurling.IsAdmissibleFreqSeq`. -/
theorem isAdmissibleFreqSeq_iff {lam : ℕ → ℝ} :
    IsAdmissibleFreqSeq lam ↔
      (∀ n, 0 ≤ lam n) ∧ StrictMono lam ∧ Filter.Tendsto lam Filter.atTop Filter.atTop :=
  ⟨fun h ↦ ⟨h.nonneg, h.strictMono, h.tendsto_atTop⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Every admissible frequency sequence is monotone nondecreasing. -/
theorem IsAdmissibleFreqSeq.monotone {lam : ℕ → ℝ} (h : IsAdmissibleFreqSeq lam) :
    Monotone lam := h.strictMono.monotone

/-- Negative witness: the identically zero sequence is not an admissible frequency sequence. -/
theorem not_isAdmissibleFreqSeq_zero : ¬ IsAdmissibleFreqSeq 0 :=
  fun h ↦ lt_irrefl (0 : ℝ) (h.strictMono Nat.zero_lt_one)

/-- The $n$-th term $a_n e^{-\lambda_n s}$ of a generalized Dirichlet series. -/
noncomputable def genDirichletTerm (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) (n : ℕ) : ℂ :=
  a n * Complex.exp (-(lam n : ℂ) * s)

/-- Definitional unfolding of `PaperLib.Beurling.genDirichletTerm`. -/
theorem genDirichletTerm_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    genDirichletTerm lam a s n = a n * Complex.exp (-(lam n : ℂ) * s) := by rfl

@[simp, grind =]
theorem norm_genDirichletTerm (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    ‖genDirichletTerm lam a s n‖ = ‖a n‖ * Real.exp (-lam n * s.re) := by
  rw [genDirichletTerm_def, norm_mul, Complex.norm_exp]; simp

@[simp]
theorem genDirichletTerm_zero_coeff (lam : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    genDirichletTerm lam 0 s n = 0 := by simp [genDirichletTerm_def]

@[simp]
theorem genDirichletTerm_one_coeff (lam : ℕ → ℝ) (s : ℂ) (n : ℕ) :
    genDirichletTerm lam 1 s n = Complex.exp (-(lam n : ℂ) * s) := by simp [genDirichletTerm_def]

@[simp]
theorem genDirichletTerm_zero_right (lam : ℕ → ℝ) (a : ℕ → ℂ) (n : ℕ) :
    genDirichletTerm lam a 0 n = a n := by simp [genDirichletTerm_def]

@[simp]
theorem genDirichletTerm_zero_freq (a : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    genDirichletTerm 0 a s n = a n := by simp [genDirichletTerm_def]

/-- Shifting $s$ by $z$ multiplies `genDirichletTerm` by $e^{-\lambda_n z}$. -/
theorem genDirichletTerm_add (lam : ℕ → ℝ) (a : ℕ → ℂ) (s z : ℂ) (n : ℕ) :
    genDirichletTerm lam a (s + z) n =
      genDirichletTerm lam a s n * Complex.exp (-(lam n : ℂ) * z) := by
  rw [genDirichletTerm_def, genDirichletTerm_def, mul_assoc, ← Complex.exp_add, mul_add]

/-- The $N$-th partial sum $S_N(\lambda, a, s) = \sum_{n=0}^{N-1} a_n e^{-\lambda_n s}$. -/
noncomputable def genDirichletPartialSum (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, genDirichletTerm lam a s n

/-- Definitional unfolding of `PaperLib.Beurling.genDirichletPartialSum`. -/
theorem genDirichletPartialSum_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    genDirichletPartialSum lam a s N = ∑ n ∈ Finset.range N, genDirichletTerm lam a s n := by rfl

@[simp, grind =]
theorem genDirichletPartialSum_zero (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) :
    genDirichletPartialSum lam a s 0 = 0 := by simp [genDirichletPartialSum_def]

@[simp, grind =]
theorem genDirichletPartialSum_succ (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    genDirichletPartialSum lam a s (N + 1) =
      genDirichletPartialSum lam a s N + genDirichletTerm lam a s N := by
  simp [genDirichletPartialSum_def, Finset.sum_range_succ]

@[simp]
theorem genDirichletPartialSum_zero_coeff (lam : ℕ → ℝ) (s : ℂ) (N : ℕ) :
    genDirichletPartialSum lam 0 s N = 0 := by simp [genDirichletPartialSum_def]

/-- The difference of partial sums at $m \le n$ equals the block sum over `Finset.Ico m n`. -/
theorem genDirichletPartialSum_sub (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) {m n : ℕ} (hmn : m ≤ n) :
    genDirichletPartialSum lam a s n - genDirichletPartialSum lam a s m =
      ∑ k ∈ Finset.Ico m n, genDirichletTerm lam a s k := by
  rw [genDirichletPartialSum_def, genDirichletPartialSum_def, ← Finset.sum_Ico_eq_sub _ hmn]

/-- Every finite partial sum of a generalized Dirichlet series is an entire function of $s$. -/
theorem differentiable_genDirichletPartialSum (lam : ℕ → ℝ) (a : ℕ → ℂ) (N : ℕ) :
    Differentiable ℂ (fun s ↦ genDirichletPartialSum lam a s N) := fun _ ↦ by
  simp only [genDirichletPartialSum_def, genDirichletTerm_def]; fun_prop

/-- Ordinary (ordered) convergence of $\sum a_n e^{-\lambda_n s}$ at $s \in \mathbb{C}$. -/
def GenDirichletConverges (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) : Prop :=
  ∃ L : ℂ, Filter.Tendsto (genDirichletPartialSum lam a s) Filter.atTop (nhds L)

/-- Definitional unfolding of `PaperLib.Beurling.GenDirichletConverges`. -/
theorem genDirichletConverges_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) :
    GenDirichletConverges lam a s ↔
      ∃ L : ℂ, Filter.Tendsto (genDirichletPartialSum lam a s) Filter.atTop (nhds L) := by rfl

/-- Cauchy-sequence characterization of `PaperLib.Beurling.GenDirichletConverges` in $\mathbb{C}$.
-/
theorem genDirichletConverges_iff_cauchySeq {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ} :
    GenDirichletConverges lam a s ↔ CauchySeq (genDirichletPartialSum lam a s) :=
  ⟨fun ⟨_, hL⟩ ↦ hL.cauchySeq, cauchySeq_tendsto_of_complete⟩

@[simp]
theorem genDirichletConverges_zero_coeff (lam : ℕ → ℝ) (s : ℂ) :
    GenDirichletConverges lam 0 s :=
  ⟨0, tendsto_const_nhds.congr fun N ↦ (genDirichletPartialSum_zero_coeff lam s N).symm⟩

/-- Uniform convergence of the partial sums $S_N(\lambda, a, \cdot)$ on $U \subseteq \mathbb{C}$. -/
def GenDirichletUniformConvergesOn (lam : ℕ → ℝ) (a : ℕ → ℂ) (U : Set ℂ) : Prop :=
  ∃ F : ℂ → ℂ, TendstoUniformlyOn (fun N s ↦ genDirichletPartialSum lam a s N) F Filter.atTop U

/-- Definitional unfolding of `PaperLib.Beurling.GenDirichletUniformConvergesOn`. -/
theorem genDirichletUniformConvergesOn_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (U : Set ℂ) :
    GenDirichletUniformConvergesOn lam a U ↔ ∃ F : ℂ → ℂ,
      TendstoUniformlyOn (fun N s ↦ genDirichletPartialSum lam a s N) F Filter.atTop U := by rfl

/-- Uniform convergence of partial sums passes to subsets. -/
theorem GenDirichletUniformConvergesOn.mono {lam : ℕ → ℝ} {a : ℕ → ℂ} {U V : Set ℂ}
    (h : GenDirichletUniformConvergesOn lam a U) (hVU : V ⊆ U) :
    GenDirichletUniformConvergesOn lam a V :=
  let ⟨F, hF⟩ := h; ⟨F, hF.mono hVU⟩

/-- Uniform convergence on $U$ implies pointwise convergence at every $s \in U$. -/
theorem GenDirichletUniformConvergesOn.converges_of_mem {lam : ℕ → ℝ} {a : ℕ → ℂ} {U : Set ℂ}
    {s : ℂ} (h : GenDirichletUniformConvergesOn lam a U) (hs : s ∈ U) :
    GenDirichletConverges lam a s :=
  let ⟨F, hF⟩ := h; ⟨F s, hF.tendsto_at hs⟩

/-- Uniform Cauchy characterization of `PaperLib.Beurling.GenDirichletUniformConvergesOn`. -/
theorem genDirichletUniformConvergesOn_iff_uniformCauchySeqOn
    {lam : ℕ → ℝ} {a : ℕ → ℂ} {U : Set ℂ} :
    GenDirichletUniformConvergesOn lam a U ↔
      UniformCauchySeqOn (fun N s ↦ genDirichletPartialSum lam a s N) Filter.atTop U := by
  refine ⟨fun ⟨F, hF⟩ ↦ hF.uniformCauchySeqOn, fun hC ↦ ?_⟩
  refine ⟨fun s ↦ limUnder Filter.atTop (genDirichletPartialSum lam a s),
    hC.tendstoUniformlyOn_of_tendsto fun s hs ↦ ?_⟩
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete (hC.cauchySeq hs)
  rwa [hL.limUnder_eq]

/-- Absolute convergence of $\sum a_n e^{-\lambda_n s}$ at $s \in \mathbb{C}$. -/
def GenDirichletAbsConverges (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) : Prop :=
  Summable (fun n ↦ ‖genDirichletTerm lam a s n‖)

/-- Definitional unfolding of `PaperLib.Beurling.GenDirichletAbsConverges`. -/
theorem genDirichletAbsConverges_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) :
    GenDirichletAbsConverges lam a s ↔ Summable (fun n ↦ ‖genDirichletTerm lam a s n‖) := by rfl

@[simp, grind =]
theorem genDirichletAbsConverges_iff {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ} :
    GenDirichletAbsConverges lam a s ↔ Summable (fun n ↦ ‖a n‖ * Real.exp (-lam n * s.re)) := by
  simp [genDirichletAbsConverges_def]

@[simp]
theorem summable_genDirichletTerm_iff {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ} :
    Summable (genDirichletTerm lam a s) ↔ Summable (fun n ↦ ‖a n‖ * Real.exp (-lam n * s.re)) := by
  rw [← summable_norm_iff]; simp

/-- Equivalence between `GenDirichletAbsConverges` and summability of `genDirichletTerm`. -/
theorem genDirichletAbsConverges_iff_summable {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ} :
    GenDirichletAbsConverges lam a s ↔ Summable (genDirichletTerm lam a s) := by simp

/-- Absolute convergence implies ordinary convergence. -/
theorem GenDirichletAbsConverges.converges {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ}
    (h : GenDirichletAbsConverges lam a s) : GenDirichletConverges lam a s :=
  ⟨_, (genDirichletAbsConverges_iff_summable.mp h).hasSum.tendsto_sum_nat⟩

/-- The ordered sum $L_{\mathrm{gen}}(\lambda, a, s)$: $\lim_{N \to \infty} S_N(\lambda, a, s)$
when convergent, and $0$ otherwise. -/
noncomputable def genDirichletSum (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) : ℂ :=
  have := Classical.propDecidable (GenDirichletConverges lam a s)
  if GenDirichletConverges lam a s then
    limUnder Filter.atTop (genDirichletPartialSum lam a s)
  else 0

/-- Definitional unfolding of `PaperLib.Beurling.genDirichletSum`. -/
theorem genDirichletSum_def (lam : ℕ → ℝ) (a : ℕ → ℂ) (s : ℂ) :
    genDirichletSum lam a s =
      have := Classical.propDecidable (GenDirichletConverges lam a s)
      if GenDirichletConverges lam a s then
        limUnder Filter.atTop (genDirichletPartialSum lam a s)
      else 0 := by rfl

/-- Outside the set of convergence, `PaperLib.Beurling.genDirichletSum` evaluates to $0$. -/
theorem genDirichletSum_of_not_converges {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ}
    (h : ¬ GenDirichletConverges lam a s) : genDirichletSum lam a s = 0 := by
  simp only [genDirichletSum_def, h, ↓reduceIte]

/-- When `GenDirichletConverges lam a s` holds, partial sums tend to `genDirichletSum lam a s`. -/
theorem GenDirichletConverges.tendsto_genDirichletPartialSum {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ}
    (h : GenDirichletConverges lam a s) :
    Filter.Tendsto (genDirichletPartialSum lam a s) Filter.atTop
      (nhds (genDirichletSum lam a s)) := by
  obtain ⟨L, hL⟩ := h
  have hconv : GenDirichletConverges lam a s := ⟨L, hL⟩
  simp only [genDirichletSum_def, hconv, ↓reduceIte, hL.limUnder_eq]
  exact hL

/-- If $S_N(\lambda, a, s) \to L$, then `genDirichletSum lam a s = L`. -/
theorem genDirichletSum_eq_of_tendsto {lam : ℕ → ℝ} {a : ℕ → ℂ} {s L : ℂ}
    (h : Filter.Tendsto (genDirichletPartialSum lam a s) Filter.atTop (nhds L)) :
    genDirichletSum lam a s = L :=
  tendsto_nhds_unique (GenDirichletConverges.tendsto_genDirichletPartialSum ⟨L, h⟩) h

/-- Under absolute convergence, `genDirichletTerm lam a s` has sum `genDirichletSum lam a s`. -/
theorem GenDirichletAbsConverges.hasSum_genDirichletSum {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ}
    (h : GenDirichletAbsConverges lam a s) :
    HasSum (genDirichletTerm lam a s) (genDirichletSum lam a s) := by
  have hsum := (genDirichletAbsConverges_iff_summable.mp h).hasSum
  rwa [genDirichletSum_eq_of_tendsto hsum.tendsto_sum_nat]

/-- Under absolute convergence, `genDirichletSum lam a s` agrees with the `tsum` of its terms. -/
theorem GenDirichletAbsConverges.genDirichletSum_eq_tsum {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ}
    (h : GenDirichletAbsConverges lam a s) :
    genDirichletSum lam a s = ∑' n, genDirichletTerm lam a s n :=
  h.hasSum_genDirichletSum.tsum_eq.symm

@[simp]
theorem genDirichletSum_zero_coeff (lam : ℕ → ℝ) (s : ℂ) : genDirichletSum lam 0 s = 0 :=
  genDirichletSum_eq_of_tendsto
    (tendsto_const_nhds.congr fun N ↦ (genDirichletPartialSum_zero_coeff lam s N).symm)

/-- Uniform convergence on $U$ is equivalent to uniform convergence to `genDirichletSum lam a`. -/
theorem genDirichletUniformConvergesOn_iff_tendstoUniformlyOn_genDirichletSum
    {lam : ℕ → ℝ} {a : ℕ → ℂ} {U : Set ℂ} :
    GenDirichletUniformConvergesOn lam a U ↔
      TendstoUniformlyOn (fun N s ↦ genDirichletPartialSum lam a s N)
        (genDirichletSum lam a) Filter.atTop U :=
  ⟨fun h ↦
      (genDirichletUniformConvergesOn_iff_uniformCauchySeqOn.mp h).tendstoUniformlyOn_of_tendsto
        fun _ hs ↦ (h.converges_of_mem hs).tendsto_genDirichletPartialSum,
    fun h ↦ ⟨_, h⟩⟩

/-! ### 2. Extended-Real Abscissae and Arithmetic `LSeries` Bridge -/

/-- The abscissa of pointwise convergence $\sigma_c(\lambda, a) \in [-\infty, +\infty]$. -/
noncomputable def genAbscissaConv (lam : ℕ → ℝ) (a : ℕ → ℂ) : EReal :=
  sInf <| Real.toEReal '' {σ : ℝ | GenDirichletConverges lam a σ}

/-- The abscissa of uniform convergence $\sigma_u(\lambda, a) \in [-\infty, +\infty]$. -/
noncomputable def genAbscissaUniform (lam : ℕ → ℝ) (a : ℕ → ℂ) : EReal :=
  sInf <| Real.toEReal '' {θ : ℝ | GenDirichletUniformConvergesOn lam a {s : ℂ | θ ≤ s.re}}

/-- The abscissa of absolute convergence $\sigma_a(\lambda, a) \in [-\infty, +\infty]$. -/
noncomputable def genAbscissaAbs (lam : ℕ → ℝ) (a : ℕ → ℂ) : EReal :=
  sInf <| Real.toEReal '' {σ : ℝ | GenDirichletAbsConverges lam a σ}

/-- Definitional unfolding of `PaperLib.Beurling.genAbscissaConv`. -/
theorem genAbscissaConv_def (lam : ℕ → ℝ) (a : ℕ → ℂ) :
    genAbscissaConv lam a = sInf (Real.toEReal '' {σ : ℝ | GenDirichletConverges lam a σ}) := by rfl

/-- Definitional unfolding of `PaperLib.Beurling.genAbscissaUniform`. -/
theorem genAbscissaUniform_def (lam : ℕ → ℝ) (a : ℕ → ℂ) :
    genAbscissaUniform lam a = sInf
      (Real.toEReal '' {θ : ℝ | GenDirichletUniformConvergesOn lam a {s : ℂ | θ ≤ s.re}}) := by rfl

/-- Definitional unfolding of `PaperLib.Beurling.genAbscissaAbs`. -/
theorem genAbscissaAbs_def (lam : ℕ → ℝ) (a : ℕ → ℂ) :
    genAbscissaAbs lam a =
      sInf (Real.toEReal '' {σ : ℝ | GenDirichletAbsConverges lam a σ}) := by rfl

private lemma sInf_toEReal_le_of_forall_lt {P : ℝ → Prop} {x : EReal} (h : ∀ y : ℝ, x < y → P y) :
    sInf (Real.toEReal '' {y : ℝ | P y}) ≤ x :=
  le_of_forall_gt_imp_ge_of_dense fun _ hc ↦ by
    obtain ⟨y, hxy, hyc⟩ := EReal.exists_between_coe_real hc
    exact (sInf_le (Set.mem_image_of_mem _ (h y hxy))).trans hyc.le

/-- Ordinary convergence at $\sigma \in \mathbb{R}$ bounds `genAbscissaConv` by $\sigma$. -/
theorem genAbscissaConv_le_of_converges_ofReal {lam : ℕ → ℝ} {a : ℕ → ℂ} {σ : ℝ}
    (h : GenDirichletConverges lam a σ) : genAbscissaConv lam a ≤ σ :=
  sInf_le (Set.mem_image_of_mem _ h)

/-- If $\sum a_n e^{-\lambda_n y}$ converges for every real $y > x$, then $\sigma_c \le x$. -/
theorem genAbscissaConv_le_of_forall_lt {lam : ℕ → ℝ} {a : ℕ → ℂ} {x : EReal}
    (h : ∀ y : ℝ, x < y → GenDirichletConverges lam a y) : genAbscissaConv lam a ≤ x :=
  sInf_toEReal_le_of_forall_lt h

/-- If $\sigma_c(\lambda, a) < x$, some real $\sigma < x$ satisfies `GenDirichletConverges`. -/
theorem exists_lt_genDirichletConverges_of_genAbscissaConv_lt {lam : ℕ → ℝ} {a : ℕ → ℂ}
    {x : EReal} (hx : genAbscissaConv lam a < x) :
    ∃ σ : ℝ, (σ : EReal) < x ∧ GenDirichletConverges lam a σ := by
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hlt⟩ := sInf_lt_iff.mp hx; exact ⟨σ, hlt, hσ⟩

/-- Uniform convergence on $\{\mathrm{Re}(s) \ge \theta\}$ bounds `genAbscissaUniform`. -/
theorem genAbscissaUniform_le_of_uniformConvergesOn {lam : ℕ → ℝ} {a : ℕ → ℂ} {θ : ℝ}
    (h : GenDirichletUniformConvergesOn lam a {s : ℂ | θ ≤ s.re}) : genAbscissaUniform lam a ≤ θ :=
  sInf_le (Set.mem_image_of_mem _ h)

/-- If partial sums converge uniformly on $\{\mathrm{Re}(s) \ge \theta\}$ for all $\theta > x$,
then $\sigma_u(\lambda, a) \le x$. -/
theorem genAbscissaUniform_le_of_forall_lt {lam : ℕ → ℝ} {a : ℕ → ℂ} {x : EReal}
    (h : ∀ θ : ℝ, x < θ → GenDirichletUniformConvergesOn lam a {s : ℂ | θ ≤ s.re}) :
    genAbscissaUniform lam a ≤ x := sInf_toEReal_le_of_forall_lt h

/-- Whenever $\sigma_u(\lambda, a) < \theta$, partial sums converge uniformly on
$\{s \in \mathbb{C} : \theta \le \mathrm{Re}(s)\}$. -/
theorem genDirichletUniformConvergesOn_of_genAbscissaUniform_lt {lam : ℕ → ℝ} {a : ℕ → ℂ} {θ : ℝ}
    (h : genAbscissaUniform lam a < θ) :
    GenDirichletUniformConvergesOn lam a {s : ℂ | θ ≤ s.re} := by
  obtain ⟨_, ⟨θ₀, hθ₀, rfl⟩, hlt⟩ := sInf_lt_iff.mp h
  exact hθ₀.mono fun _ hs ↦ (EReal.coe_lt_coe_iff.mp hlt).le.trans hs

/-- Absolute convergence at $s \in \mathbb{C}$ bounds `genAbscissaAbs` by $\mathrm{Re}(s)$. -/
theorem GenDirichletAbsConverges.genAbscissaAbs_le {lam : ℕ → ℝ} {a : ℕ → ℂ} {s : ℂ}
    (h : GenDirichletAbsConverges lam a s) : genAbscissaAbs lam a ≤ s.re :=
  sInf_le (Set.mem_image_of_mem _ (by simpa using h))

/-- If the series converges absolutely at every real $\sigma > x$, then $\sigma_a \le x$. -/
theorem genAbscissaAbs_le_of_forall_lt {lam : ℕ → ℝ} {a : ℕ → ℂ} {x : EReal}
    (h : ∀ σ : ℝ, x < σ → GenDirichletAbsConverges lam a σ) : genAbscissaAbs lam a ≤ x :=
  sInf_toEReal_le_of_forall_lt h

/-- If $\sigma_a(\lambda, a) < x$, some real $\sigma < x$ satisfies `GenDirichletAbsConverges`. -/
theorem exists_lt_genDirichletAbsConverges_of_genAbscissaAbs_lt {lam : ℕ → ℝ} {a : ℕ → ℂ}
    {x : EReal} (hx : genAbscissaAbs lam a < x) :
    ∃ σ : ℝ, (σ : EReal) < x ∧ GenDirichletAbsConverges lam a σ := by
  obtain ⟨_, ⟨σ, hσ, rfl⟩, hlt⟩ := sInf_lt_iff.mp hx; exact ⟨σ, hlt, hσ⟩

/-- For $\lambda_n = \log(n + 1)$ and $a_n = f(n + 1)$, the $n$-th generalized Dirichlet term
coincides with `LSeries.term f s (n + 1)`. -/
theorem genDirichletTerm_log_add_one (f : ℕ → ℂ) (s : ℂ) (n : ℕ) :
    genDirichletTerm (fun k : ℕ ↦ Real.log (k + 1)) (fun k ↦ f (k + 1)) s n =
      LSeries.term f s (n + 1) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [genDirichletTerm_def, LSeries.term_of_ne_zero (Nat.succ_ne_zero n), div_eq_mul_inv,
    Complex.cpow_def_of_ne_zero hne, ← Complex.exp_neg, neg_mul,
    Complex.ofReal_log hpos.le, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_one,
    Nat.cast_add, Nat.cast_one]

/-- For $\lambda_n = \log(n + 1)$ and $a_n = f(n + 1)$, the $N$-th partial sum equals the
`LSeries.term` sum over `Finset.range (N + 1)`. -/
theorem genDirichletPartialSum_log_add_one (f : ℕ → ℂ) (s : ℂ) (N : ℕ) :
    genDirichletPartialSum (fun n : ℕ ↦ Real.log (n + 1)) (fun n ↦ f (n + 1)) s N =
      ∑ k ∈ Finset.range (N + 1), LSeries.term f s k := by
  rw [Finset.sum_range_succ', LSeries.term_zero, add_zero, genDirichletPartialSum_def]
  exact Finset.sum_congr rfl fun n _ ↦ genDirichletTerm_log_add_one f s n

/-- Ordinary convergence at $\lambda_n = \log(n + 1)$ is equivalent to
`TauCeti.LSeriesConverges`. -/
theorem genDirichletConverges_log_add_one_iff {f : ℕ → ℂ} {s : ℂ} :
    GenDirichletConverges (fun n : ℕ ↦ Real.log (n + 1)) (fun n ↦ f (n + 1)) s ↔
      TauCeti.LSeriesConverges f s := by
  rw [genDirichletConverges_def, TauCeti.LSeriesConverges_iff_tendsto]
  refine exists_congr fun L ↦ ?_
  rw [funext (genDirichletPartialSum_log_add_one f s)]
  exact Filter.tendsto_add_atTop_iff_nat (f := fun N ↦ ∑ k ∈ Finset.range N, LSeries.term f s k) 1

/-- Absolute convergence at $\lambda_n = \log(n + 1)$ is equivalent to `LSeriesSummable`. -/
theorem genDirichletAbsConverges_log_add_one_iff {f : ℕ → ℂ} {s : ℂ} :
    GenDirichletAbsConverges (fun n : ℕ ↦ Real.log (n + 1)) (fun n ↦ f (n + 1)) s ↔
      LSeriesSummable f s := by
  rw [genDirichletAbsConverges_iff_summable, LSeriesSummable,
    ← summable_nat_add_iff (f := LSeries.term f s) 1]
  exact summable_congr fun n ↦ genDirichletTerm_log_add_one f s n

/-- When `LSeriesSummable f s` holds, `genDirichletSum` at $\lambda_n = \log(n + 1)$ equals
`LSeries f s`. -/
theorem genDirichletSum_log_add_one_eq_LSeries {f : ℕ → ℂ} {s : ℂ} (h : LSeriesSummable f s) :
    genDirichletSum (fun n : ℕ ↦ Real.log (n + 1)) (fun n ↦ f (n + 1)) s = LSeries f s := by
  refine genDirichletSum_eq_of_tendsto ?_
  rw [funext (genDirichletPartialSum_log_add_one f s)]
  exact (Filter.tendsto_add_atTop_iff_nat
    (f := fun N ↦ ∑ k ∈ Finset.range N, LSeries.term f s k) 1).mpr h.hasSum.tendsto_sum_nat

/-- The generalized convergence abscissa at $\lambda_n = \log(n + 1)$ equals
`TauCeti.LSeries.abscissaOfConv f`. -/
theorem genAbscissaConv_log_add_one (f : ℕ → ℂ) :
    genAbscissaConv (fun n : ℕ ↦ Real.log (n + 1)) (fun n ↦ f (n + 1)) =
      TauCeti.LSeries.abscissaOfConv f := by
  apply le_antisymm
  · refine genAbscissaConv_le_of_forall_lt fun σ hσ ↦ genDirichletConverges_log_add_one_iff.mpr ?_
    exact TauCeti.LSeriesConverges_of_abscissaOfConv_lt_re (s := σ) (by rwa [Complex.ofReal_re])
  · refine TauCeti.LSeries.abscissaOfConv_le_of_forall_lt_LSeriesConverges fun σ hσ ↦ ?_
    obtain ⟨σ₀, hσ₀_lt, hσ₀_conv⟩ := exists_lt_genDirichletConverges_of_genAbscissaConv_lt hσ
    exact (genDirichletConverges_log_add_one_iff.mp hσ₀_conv).of_re_lt_re
      (by simpa using EReal.coe_lt_coe_iff.mp hσ₀_lt)

/-- The generalized absolute convergence abscissa at $\lambda_n = \log(n + 1)$ equals
`LSeries.abscissaOfAbsConv f`. -/
theorem genAbscissaAbs_log_add_one (f : ℕ → ℂ) :
    genAbscissaAbs (fun n : ℕ ↦ Real.log (n + 1)) (fun n ↦ f (n + 1)) =
      LSeries.abscissaOfAbsConv f := by
  apply le_antisymm
  · refine genAbscissaAbs_le_of_forall_lt fun σ hσ ↦
      genDirichletAbsConverges_log_add_one_iff.mpr ?_
    exact LSeriesSummable_of_abscissaOfAbsConv_lt_re (s := σ) (by rwa [Complex.ofReal_re])
  · refine LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable' fun σ hσ ↦ ?_
    obtain ⟨σ₀, hσ₀_lt, hσ₀_abs⟩ := exists_lt_genDirichletAbsConverges_of_genAbscissaAbs_lt hσ
    exact (genDirichletAbsConverges_log_add_one_iff.mp hσ₀_abs).of_re_le_re
      (by simpa using (EReal.coe_lt_coe_iff.mp hσ₀_lt).le)

/-! ### 3. Abel Summation, Half-Plane Convergence, Holomorphy, and Ordering -/

private lemma sum_Ico_sub_mul_by_parts {B u : ℕ → ℂ} {m n : ℕ} (hmn : m < n) :
    ∑ k ∈ Finset.Ico m n, (B (k + 1) - B k) * u k =
      B n * u (n - 1) - B m * u m +
        ∑ k ∈ Finset.Ico m (n - 1), B (k + 1) * (u k - u (k + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hmn
  induction d with
  | zero => simp [sub_mul]
  | succ d ih =>
    have hle : m ≤ m + d + 1 := by omega
    rw [show m + (d + 1) + 1 = (m + d + 1) + 1 by omega, Finset.sum_Ico_succ_top hle,
      ih (by omega), Nat.add_sub_cancel, Nat.add_sub_cancel,
      Finset.sum_Ico_succ_top (f := fun k ↦ B (k + 1) * (u k - u (k + 1))) (by omega : m ≤ m + d)]
    ring

private lemma norm_exp_neg_mul_sub_le {t₁ t₂ : ℝ} (ht : t₁ ≤ t₂) {z : ℂ} (hz : 0 < z.re) :
    ‖Complex.exp (-(t₁ : ℂ) * z) - Complex.exp (-(t₂ : ℂ) * z)‖ ≤
      (‖z‖ / z.re) * (Real.exp (-t₁ * z.re) - Real.exp (-t₂ * z.re)) := by
  have hderiv_c : ∀ x ∈ Set.uIcc t₁ t₂, HasDerivAt (fun u : ℝ ↦ -Complex.exp (-(u : ℂ) * z))
      (z * Complex.exp (-(x : ℂ) * z)) x := fun x _ ↦ by
    have hd : HasDerivAt (fun u : ℝ ↦ -(u : ℂ) * z) (-z) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).neg.mul_const z
    exact hd.cexp.neg.congr_deriv (by ring)
  have hcont_c : Continuous (fun u : ℝ ↦ z * Complex.exp (-(u : ℂ) * z)) := by fun_prop
  have hint_c : ∫ x in t₁..t₂, z * Complex.exp (-(x : ℂ) * z) =
      Complex.exp (-(t₁ : ℂ) * z) - Complex.exp (-(t₂ : ℂ) * z) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_c (hcont_c.intervalIntegrable _ _)]
    ring
  have hderiv_r : ∀ x ∈ Set.uIcc t₁ t₂, HasDerivAt
      (fun u : ℝ ↦ -(‖z‖ / z.re) * Real.exp (-u * z.re)) (‖z‖ * Real.exp (-x * z.re)) x :=
    fun x _ ↦ by
      have hd : HasDerivAt (fun u : ℝ ↦ -u * z.re) (-z.re) x := by
        simpa using (hasDerivAt_id x).neg.mul_const z.re
      exact (hd.exp.const_mul (-(‖z‖ / z.re))).congr_deriv (by have := hz.ne'; field_simp)
  have hcont_r : Continuous (fun u : ℝ ↦ ‖z‖ * Real.exp (-u * z.re)) := by fun_prop
  have hint_r : ∫ x in t₁..t₂, ‖z‖ * Real.exp (-x * z.re) =
      (‖z‖ / z.re) * (Real.exp (-t₁ * z.re) - Real.exp (-t₂ * z.re)) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_r (hcont_r.intervalIntegrable _ _)]
    ring
  rw [← hint_c, ← hint_r]
  refine intervalIntegral.norm_integral_le_of_norm_le ht ?_ (hcont_r.intervalIntegrable _ _)
  filter_upwards with x _; rw [norm_mul, Complex.norm_exp]; simp

/-- **Quantitative Abel summation bound for generalized Dirichlet series.** -/
theorem norm_sum_Ico_genDirichletTerm_le {lam : ℕ → ℝ} (hlam : Monotone lam)
    {a : ℕ → ℂ} {s₀ s : ℂ} {M : ℝ} (hbdd : ∀ k, ‖genDirichletPartialSum lam a s₀ k‖ ≤ M)
    (hs : s₀.re < s.re) {m n : ℕ} (hmn : m ≤ n) :
    ‖∑ k ∈ Finset.Ico m n, genDirichletTerm lam a s k‖ ≤
      2 * M * Real.exp (-lam m * (s.re - s₀.re)) * (1 + ‖s - s₀‖ / (s.re - s₀.re)) := by
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbdd 0)
  have hz : 0 < (s - s₀).re := by simpa using sub_pos.mpr hs
  rcases eq_or_lt_of_le hmn with rfl | hlt
  · simp only [Finset.Ico_self, Finset.sum_empty, norm_zero, ← Complex.sub_re]; positivity
  · set z : ℂ := s - s₀
    set B : ℕ → ℂ := genDirichletPartialSum lam a s₀
    set u : ℕ → ℂ := fun k ↦ Complex.exp (-(lam k : ℂ) * z)
    have hterm : ∀ k, genDirichletTerm lam a s k = (B (k + 1) - B k) * u k := fun k ↦ by
      rw [show B (k + 1) - B k = genDirichletTerm lam a s₀ k by
        simp [B, genDirichletPartialSum_succ], ← genDirichletTerm_add, add_sub_cancel]
    have hexp_le : Real.exp (-lam (n - 1) * z.re) ≤ Real.exp (-lam m * z.re) :=
      Real.exp_le_exp.mpr (by have := hlam (by omega : m ≤ n - 1); nlinarith)
    have h1 : ‖B n * u (n - 1)‖ ≤ M * Real.exp (-lam m * z.re) := by
      rw [norm_mul]; simp only [u, Complex.norm_exp, neg_re, ofReal_re, neg_mul, mul_re]
      exact (mul_le_mul_of_nonneg_right (hbdd n) (Real.exp_nonneg _)).trans
        (mul_le_mul_of_nonneg_left (by simpa [z] using hexp_le) hM)
    have h2 : ‖B m * u m‖ ≤ M * Real.exp (-lam m * z.re) := by
      rw [norm_mul]; simpa [u, z, Complex.norm_exp] using
        mul_le_mul_of_nonneg_right (hbdd m) (Real.exp_nonneg (-lam m * z.re))
    have h3 : ‖∑ k ∈ Finset.Ico m (n - 1), B (k + 1) * (u k - u (k + 1))‖ ≤
        M * (‖z‖ / z.re) * Real.exp (-lam m * z.re) := by
      calc ‖∑ k ∈ Finset.Ico m (n - 1), B (k + 1) * (u k - u (k + 1))‖
          ≤ ∑ k ∈ Finset.Ico m (n - 1), ‖B (k + 1)‖ * ‖u k - u (k + 1)‖ :=
            (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun _ _ ↦ norm_mul _ _)
        _ ≤ ∑ k ∈ Finset.Ico m (n - 1),
              M * ((‖z‖ / z.re) * (Real.exp (-lam k * z.re) - Real.exp (-lam (k + 1) * z.re))) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul (hbdd (k + 1))
              (norm_exp_neg_mul_sub_le (hlam (Nat.le_succ k)) hz) (norm_nonneg _) hM
        _ = M * (‖z‖ / z.re) * (Real.exp (-lam m * z.re) - Real.exp (-lam (n - 1) * z.re)) := by
            simp_rw [← mul_assoc, ← Finset.mul_sum]; congr 1
            simpa only [neg_sub_neg] using
              Finset.sum_Ico_sub (fun k : ℕ ↦ -Real.exp (-lam k * z.re)) (by omega : m ≤ n - 1)
        _ ≤ M * (‖z‖ / z.re) * Real.exp (-lam m * z.re) :=
            mul_le_mul_of_nonneg_left (by linarith [Real.exp_pos (-lam (n - 1) * z.re)])
              (by positivity)
    simp_rw [hterm, sum_Ico_sub_mul_by_parts hlt]
    have htri : ‖B n * u (n - 1) - B m * u m +
          ∑ k ∈ Finset.Ico m (n - 1), B (k + 1) * (u k - u (k + 1))‖ ≤
        ‖B n * u (n - 1)‖ + ‖B m * u m‖ +
          ‖∑ k ∈ Finset.Ico m (n - 1), B (k + 1) * (u k - u (k + 1))‖ := by
      linarith [norm_add_le (B n * u (n - 1) - B m * u m)
        (∑ k ∈ Finset.Ico m (n - 1), B (k + 1) * (u k - u (k + 1))),
        norm_sub_le (B n * u (n - 1)) (B m * u m)]
    have hz_re : z.re = s.re - s₀.re := Complex.sub_re s s₀
    have hpos_div : 0 ≤ ‖z‖ / z.re := div_nonneg (norm_nonneg z) hz.le
    have hpos_me : 0 ≤ M * Real.exp (-lam m * z.re) := mul_nonneg hM (Real.exp_nonneg _)
    rw [← hz_re]; nlinarith

private lemma norm_sum_Ico_le_of_tail_bound {lam : ℕ → ℝ} (hlam : Monotone lam)
    {a : ℕ → ℂ} {s₀ s : ℂ} {δ : ℝ} (hδ : 0 ≤ δ) {m n : ℕ} (hmn : m ≤ n)
    (htail : ∀ k, m ≤ k → ‖genDirichletPartialSum lam a s₀ k -
      genDirichletPartialSum lam a s₀ m‖ ≤ δ) (hs : s₀.re < s.re) :
    ‖∑ k ∈ Finset.Ico m n, genDirichletTerm lam a s k‖ ≤
      2 * δ * Real.exp (-lam m * (s.re - s₀.re)) * (1 + ‖s - s₀‖ / (s.re - s₀.re)) := by
  let a' : ℕ → ℂ := fun k ↦ if m ≤ k then a k else 0
  have hzero_lt : ∀ r ≤ m, ∑ j ∈ Finset.range r, genDirichletTerm lam a' s₀ j = 0 := fun r hr ↦
    Finset.sum_eq_zero fun j hj ↦ by
      have hjm : ¬ m ≤ j := by have := Finset.mem_range.mp hj; omega
      simp [a', hjm, genDirichletTerm_def]
  have hbdd' : ∀ k, ‖genDirichletPartialSum lam a' s₀ k‖ ≤ δ := fun k ↦ by
    rcases le_or_gt k m with hkm | hmk
    · rw [genDirichletPartialSum_def, hzero_lt k hkm, norm_zero]; exact hδ
    · have hsub : genDirichletPartialSum lam a' s₀ k =
          genDirichletPartialSum lam a s₀ k - genDirichletPartialSum lam a s₀ m := by
        rw [genDirichletPartialSum_sub _ _ _ hmk.le, genDirichletPartialSum_def,
          ← Finset.sum_range_add_sum_Ico _ hmk.le, hzero_lt m le_rfl, zero_add]
        exact Finset.sum_congr rfl fun j hj ↦ by
          simp [a', genDirichletTerm_def, (Finset.mem_Ico.mp hj).1]
      rw [hsub]; exact htail k hmk.le
  rw [Finset.sum_congr rfl (g := genDirichletTerm lam a' s) fun k hk ↦ by
    simp [a', genDirichletTerm_def, (Finset.mem_Ico.mp hk).1]]
  exact norm_sum_Ico_genDirichletTerm_le hlam hbdd' hs hmn

private lemma uniformConvergesOn_of_Ico_bound {lam : ℕ → ℝ} {a : ℕ → ℂ} {U : Set ℂ}
    (h : ∀ ε > 0, ∃ N₀ : ℕ, ∀ {p q : ℕ}, N₀ ≤ p → p ≤ q → ∀ s ∈ U,
      ‖∑ k ∈ Finset.Ico p q, genDirichletTerm lam a s k‖ < ε) :
    GenDirichletUniformConvergesOn lam a U := by
  rw [genDirichletUniformConvergesOn_iff_uniformCauchySeqOn, Metric.uniformCauchySeqOn_iff]
  intro ε hε; obtain ⟨N₀, hN₀⟩ := h ε hε
  refine ⟨N₀, fun m hm n hn s hs ↦ ?_⟩
  rw [dist_eq_norm]
  rcases le_total m n with hmn | hnm
  · rw [norm_sub_rev, genDirichletPartialSum_sub _ _ _ hmn]; exact hN₀ hm hmn s hs
  · rw [genDirichletPartialSum_sub _ _ _ hnm]; exact hN₀ hn hnm s hs

/-- Bounded partial sums at $s_0$ imply convergence on $\{\mathrm{Re}(s_0) < \mathrm{Re}(s)\}$
when $\lambda$ is nondecreasing and $\lambda_n \to +\infty$. -/
theorem genDirichletConverges_of_bdd_partialSum {lam : ℕ → ℝ} (hlam : Monotone lam)
    (htend : Filter.Tendsto lam Filter.atTop Filter.atTop) {a : ℕ → ℂ} {s₀ s : ℂ} {M : ℝ}
    (hbdd : ∀ k, ‖genDirichletPartialSum lam a s₀ k‖ ≤ M) (hs : s₀.re < s.re) :
    GenDirichletConverges lam a s := by
  refine (uniformConvergesOn_of_Ico_bound (U := {s}) fun ε hε ↦ ?_).converges_of_mem rfl
  have hM : 0 ≤ M := (norm_nonneg _).trans (hbdd 0)
  have hd : 0 < s.re - s₀.re := sub_pos.mpr hs
  let C : ℝ := 2 * (M + 1) * (1 + ‖s - s₀‖ / (s.re - s₀.re))
  have hC : 0 < C := by positivity
  have hexp_zero : Filter.Tendsto (fun m ↦ C * Real.exp (-lam m * (s.re - s₀.re)))
      Filter.atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      ((Filter.tendsto_neg_atTop_atBot.comp htend).atBot_mul_const hd)).const_mul C
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hexp_zero) ε hε
  refine ⟨N₀, fun {p q} hp hpq z hz ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hz; subst hz
  have hp_lt := hN₀ p hp
  rw [dist_zero_right, Real.norm_of_nonneg (mul_nonneg hC.le (Real.exp_nonneg _))] at hp_lt
  refine (norm_sum_Ico_genDirichletTerm_le hlam hbdd hs hpq).trans_lt (lt_of_le_of_lt ?_ hp_lt)
  have : 0 ≤ Real.exp (-lam p * (z.re - s₀.re)) * (1 + ‖z - s₀‖ / (z.re - s₀.re)) := by positivity
  dsimp [C]; nlinarith

/-- **Uniform convergence on compact subsets of $\{\mathrm{Re}(s_0) < \mathrm{Re}(s)\}$.** -/
theorem GenDirichletConverges.uniformConvergesOn_compact {lam : ℕ → ℝ} (hlam : Monotone lam)
    {a : ℕ → ℂ} {s₀ : ℂ} (hconv : GenDirichletConverges lam a s₀) {K : Set ℂ}
    (hK : IsCompact K) (hK_re : ∀ s ∈ K, s₀.re < s.re) :
    GenDirichletUniformConvergesOn lam a K := by
  refine uniformConvergesOn_of_Ico_bound fun ε hε ↦ ?_
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, fun _ _ _ hs ↦ False.elim hs⟩
  have hcont_g : ContinuousOn
      (fun s : ℂ ↦ 2 * Real.exp (-lam 0 * (s.re - s₀.re)) * (1 + ‖s - s₀‖ / (s.re - s₀.re))) K :=
    ContinuousOn.mul (Continuous.continuousOn (by fun_prop))
      (continuousOn_const.add ((Continuous.continuousOn (by fun_prop)).div
        (Continuous.continuousOn (by fun_prop)) fun s hs ↦ (sub_pos.mpr (hK_re s hs)).ne'))
  obtain ⟨s_max, hs_max, hmax⟩ := hK.exists_isMaxOn hKne hcont_g
  let C : ℝ :=
    2 * Real.exp (-lam 0 * (s_max.re - s₀.re)) * (1 + ‖s_max - s₀‖ / (s_max.re - s₀.re))
  have hC : 0 < C := by have := sub_pos.mpr (hK_re s_max hs_max); positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hC)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp (genDirichletConverges_iff_cauchySeq.mp hconv) δ hδ
  refine ⟨N₀, fun {p q} hp hpq s hs ↦ ?_⟩
  have htail : ∀ k, p ≤ k →
      ‖genDirichletPartialSum lam a s₀ k - genDirichletPartialSum lam a s₀ p‖ ≤ δ :=
    fun k hpk ↦ by rw [← dist_eq_norm]; exact (hN₀ k (hp.trans hpk) p hp).le
  have hd : 0 < s.re - s₀.re := sub_pos.mpr (hK_re s hs)
  have hexp : Real.exp (-lam p * (s.re - s₀.re)) ≤ Real.exp (-lam 0 * (s.re - s₀.re)) :=
    Real.exp_le_exp.mpr (by have := hlam (Nat.zero_le p); nlinarith)
  calc ‖∑ k ∈ Finset.Ico p q, genDirichletTerm lam a s k‖
      ≤ 2 * δ * Real.exp (-lam p * (s.re - s₀.re)) * (1 + ‖s - s₀‖ / (s.re - s₀.re)) :=
        norm_sum_Ico_le_of_tail_bound hlam hδ.le hpq htail (hK_re s hs)
    _ ≤ δ * (2 * Real.exp (-lam 0 * (s.re - s₀.re)) * (1 + ‖s - s₀‖ / (s.re - s₀.re))) := by
        have : 0 ≤ 2 * δ * (1 + ‖s - s₀‖ / (s.re - s₀.re)) := by positivity
        nlinarith
    _ ≤ δ * C := mul_le_mul_of_nonneg_left (hmax hs) hδ.le
    _ = ε / 2 := by dsimp [δ]; field_simp [hC.ne']
    _ < ε := half_lt_self hε

/-- **Half-plane convergence of generalized Dirichlet series.** -/
theorem GenDirichletConverges.of_re_lt_re {lam : ℕ → ℝ} (hlam : Monotone lam) {a : ℕ → ℂ}
    {s₀ s : ℂ} (hconv : GenDirichletConverges lam a s₀) (hs : s₀.re < s.re) :
    GenDirichletConverges lam a s :=
  (hconv.uniformConvergesOn_compact hlam isCompact_singleton
    (fun _ hz ↦ (Set.mem_singleton_iff.mp hz).symm ▸ hs)).converges_of_mem (Set.mem_singleton s)

/-- **Uniform convergence on Stolz sectors** when $\lambda$ is nondecreasing and eventually
nonnegative. -/
theorem GenDirichletConverges.uniformConvergesOn_stolzSector {lam : ℕ → ℝ} (hlam : Monotone lam)
    (hnonneg : ∀ᶠ n in Filter.atTop, 0 ≤ lam n) {a : ℕ → ℂ} {s₀ : ℂ}
    (hconv : GenDirichletConverges lam a s₀) {K : ℝ} (hK : 0 ≤ K) :
    GenDirichletUniformConvergesOn lam a
      {s : ℂ | s₀.re ≤ s.re ∧ ‖s - s₀‖ ≤ K * (s.re - s₀.re)} := by
  refine uniformConvergesOn_of_Ico_bound fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hnonneg
  let C : ℝ := 2 * (1 + K)
  have hC : 0 < C := by positivity
  let δ : ℝ := ε / (2 * C)
  have hδ : 0 < δ := div_pos hε (mul_pos two_pos hC)
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp (genDirichletConverges_iff_cauchySeq.mp hconv) δ hδ
  refine ⟨max N₀ N₁, fun {p q} hp hpq s hs ↦ ?_⟩
  have hp₀ : N₀ ≤ p := (le_max_left N₀ N₁).trans hp
  have hp₁ : 0 ≤ lam p := hN₁ p ((le_max_right N₀ N₁).trans hp)
  rcases lt_or_eq_of_le hs.1 with hlt | heq
  · have htail : ∀ k, p ≤ k →
        ‖genDirichletPartialSum lam a s₀ k - genDirichletPartialSum lam a s₀ p‖ ≤ δ :=
      fun k hpk ↦ by rw [← dist_eq_norm]; exact (hN₀ k (hp₀.trans hpk) p hp₀).le
    have hd : 0 < s.re - s₀.re := sub_pos.mpr hlt
    have hexp : Real.exp (-lam p * (s.re - s₀.re)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hdiv : ‖s - s₀‖ / (s.re - s₀.re) ≤ K := (div_le_iff₀ hd).mpr hs.2
    calc ‖∑ k ∈ Finset.Ico p q, genDirichletTerm lam a s k‖
        ≤ 2 * δ * Real.exp (-lam p * (s.re - s₀.re)) * (1 + ‖s - s₀‖ / (s.re - s₀.re)) :=
          norm_sum_Ico_le_of_tail_bound hlam hδ.le hpq htail hlt
      _ ≤ 2 * δ * 1 * (1 + K) := mul_le_mul (mul_le_mul_of_nonneg_left hexp (by positivity))
          (by linarith) (by positivity) (by positivity)
      _ = ε / 2 := by dsimp [δ, C]; field_simp [hC.ne']
      _ < ε := half_lt_self hε
  · have hss₀ : s = s₀ := sub_eq_zero.mp (norm_le_zero_iff.mp (by simpa [heq] using hs.2))
    subst hss₀; rw [← genDirichletPartialSum_sub _ _ _ hpq, ← dist_eq_norm]
    refine (hN₀ q (hp₀.trans hpq) p hp₀).trans (lt_of_le_of_lt ?_ (half_lt_self hε))
    rw [show δ = ε / (2 * C) from rfl, div_le_div_iff₀ (mul_pos two_pos hC) two_pos]
    dsimp [C]; nlinarith

/-- Convergence on $\{\sigma_c(\lambda, a) < \mathrm{Re}(s)\}$ when $\lambda$ is nondecreasing. -/
theorem genDirichletConverges_of_genAbscissaConv_lt_re {lam : ℕ → ℝ} (hlam : Monotone lam)
    {a : ℕ → ℂ} {s : ℂ} (hs : genAbscissaConv lam a < s.re) :
    GenDirichletConverges lam a s := by
  obtain ⟨σ₀, hσ₀_lt, hσ₀_conv⟩ := exists_lt_genDirichletConverges_of_genAbscissaConv_lt hs
  exact hσ₀_conv.of_re_lt_re hlam (by simpa using EReal.coe_lt_coe_iff.mp hσ₀_lt)

/-- Ordinary convergence at $s$ bounds $\sigma_c(\lambda, a) \le \mathrm{Re}(s)$ for monotone
$\lambda$. -/
theorem GenDirichletConverges.genAbscissaConv_le {lam : ℕ → ℝ} (hlam : Monotone lam)
    {a : ℕ → ℂ} {s : ℂ} (h : GenDirichletConverges lam a s) : genAbscissaConv lam a ≤ s.re :=
  genAbscissaConv_le_of_forall_lt fun _ hy ↦
    h.of_re_lt_re hlam (by simpa using EReal.coe_lt_coe_iff.mp hy)

/-- Locally uniform convergence of partial sums on $\{\sigma_c(\lambda, a) < \mathrm{Re}(s)\}$. -/
theorem tendstoLocallyUniformlyOn_genDirichletPartialSum {lam : ℕ → ℝ} (hlam : Monotone lam)
    (a : ℕ → ℂ) :
    TendstoLocallyUniformlyOn (fun N s ↦ genDirichletPartialSum lam a s N)
      (genDirichletSum lam a) Filter.atTop {s : ℂ | genAbscissaConv lam a < s.re} := by
  refine tendstoLocallyUniformlyOn_of_forall_exists_nhds fun w hw ↦ ?_
  obtain ⟨σ₀, hσ₀_lt, hσ₀_conv⟩ := exists_lt_genDirichletConverges_of_genAbscissaConv_lt hw
  have hσ₀_re : σ₀ < w.re := EReal.coe_lt_coe_iff.mp hσ₀_lt
  let r : ℝ := (w.re - σ₀) / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hball_re : ∀ s ∈ Metric.closedBall w r, (σ₀ : ℂ).re < s.re := fun s hs ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hs
    have hdiff : w.re - s.re ≤ ‖s - w‖ := by
      simpa [Complex.sub_re, norm_sub_rev] using Complex.re_le_norm (w - s)
    simp only [Complex.ofReal_re]; dsimp [r] at hs; linarith
  exact ⟨Metric.closedBall w r, nhdsWithin_le_nhds (Metric.closedBall_mem_nhds w hr),
    genDirichletUniformConvergesOn_iff_tendstoUniformlyOn_genDirichletSum.mp
      (hσ₀_conv.uniformConvergesOn_compact hlam (isCompact_closedBall w r) hball_re)⟩

/-- **Holomorphy (`DifferentiableOn`) of `genDirichletSum` on $\{\sigma_c(\lambda, a) <
\mathrm{Re}(s)\}$.** -/
theorem differentiableOn_genDirichletSum {lam : ℕ → ℝ} (hlam : Monotone lam) (a : ℕ → ℂ) :
    DifferentiableOn ℂ (genDirichletSum lam a) {s : ℂ | genAbscissaConv lam a < s.re} :=
  (tendstoLocallyUniformlyOn_genDirichletPartialSum hlam a).differentiableOn
    (.of_forall fun N ↦ (differentiable_genDirichletPartialSum lam a N).differentiableOn)
    (Complex.isOpen_re_gt_EReal _)

/-- Analyticity (`AnalyticOnNhd`) of `genDirichletSum` on $\{\sigma_c(\lambda, a) <
\mathrm{Re}(s)\}$. -/
theorem analyticOnNhd_genDirichletSum {lam : ℕ → ℝ} (hlam : Monotone lam) (a : ℕ → ℂ) :
    AnalyticOnNhd ℂ (genDirichletSum lam a) {s : ℂ | genAbscissaConv lam a < s.re} :=
  (differentiableOn_genDirichletSum hlam a).analyticOnNhd (Complex.isOpen_re_gt_EReal _)

/-- Weierstrass $M$-test on closed half-planes when $\lambda_n \ge 0$ eventually. -/
theorem GenDirichletAbsConverges.uniformConvergesOn_of_eventually_nonneg {lam : ℕ → ℝ}
    (hnonneg : ∀ᶠ n in Filter.atTop, 0 ≤ lam n) {a : ℕ → ℂ} {s₀ : ℂ}
    (habs : GenDirichletAbsConverges lam a s₀) :
    GenDirichletUniformConvergesOn lam a {s : ℂ | s₀.re ≤ s.re} := by
  refine uniformConvergesOn_of_Ico_bound fun ε hε ↦ ?_
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hnonneg
  obtain ⟨N₀, hN₀⟩ := Metric.cauchySeq_iff.mp
    (genDirichletAbsConverges_iff.mp habs).hasSum.tendsto_sum_nat.cauchySeq ε hε
  refine ⟨max N₀ N₁, fun {p q} hp hpq s hs ↦ ?_⟩
  have hp₀ : N₀ ≤ p := (le_max_left N₀ N₁).trans hp
  have hp₁ : N₁ ≤ p := (le_max_right N₀ N₁).trans hp
  have hs_re : s₀.re ≤ s.re := hs
  calc ‖∑ k ∈ Finset.Ico p q, genDirichletTerm lam a s k‖
      ≤ ∑ k ∈ Finset.Ico p q, ‖genDirichletTerm lam a s k‖ := norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.Ico p q, ‖a k‖ * Real.exp (-lam k * s₀.re) :=
        Finset.sum_le_sum fun k hk ↦ by
          rw [norm_genDirichletTerm]
          have := hN₁ k (hp₁.trans (Finset.mem_Ico.mp hk).1)
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)
    _ = ‖(∑ k ∈ Finset.range q, ‖a k‖ * Real.exp (-lam k * s₀.re)) -
          (∑ k ∈ Finset.range p, ‖a k‖ * Real.exp (-lam k * s₀.re))‖ := by
        rw [← Finset.sum_Ico_eq_sub _ hpq,
          Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    _ < ε := by rw [← dist_eq_norm]; exact hN₀ q (hp₀.trans hpq) p hp₀

/-- Absolute convergence propagates to the right when $\lambda_n \ge 0$ eventually. -/
theorem GenDirichletAbsConverges.of_re_le_re {lam : ℕ → ℝ}
    (hnonneg : ∀ᶠ n in Filter.atTop, 0 ≤ lam n) {a : ℕ → ℂ} {s₀ s : ℂ}
    (habs : GenDirichletAbsConverges lam a s₀) (hs : s₀.re ≤ s.re) :
    GenDirichletAbsConverges lam a s := by
  rw [genDirichletAbsConverges_iff] at habs ⊢
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hnonneg
  rw [← summable_nat_add_iff N₀] at habs ⊢
  refine habs.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have := hN₀ (k + N₀) (Nat.le_add_left N₀ k)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (norm_nonneg _)

/-- Whenever $\lambda_n \ge 0$ eventually and $\sigma_a(\lambda, a) < \mathrm{Re}(s)$, the series
converges absolutely at $s$. -/
theorem genDirichletAbsConverges_of_genAbscissaAbs_lt_re {lam : ℕ → ℝ}
    (hnonneg : ∀ᶠ n in Filter.atTop, 0 ≤ lam n) {a : ℕ → ℂ} {s : ℂ}
    (hs : genAbscissaAbs lam a < s.re) : GenDirichletAbsConverges lam a s := by
  obtain ⟨σ₀, hσ₀_lt, hσ₀_abs⟩ := exists_lt_genDirichletAbsConverges_of_genAbscissaAbs_lt hs
  exact hσ₀_abs.of_re_le_re hnonneg (by simpa using (EReal.coe_lt_coe_iff.mp hσ₀_lt).le)

/-- **Universal abscissa inequality $\sigma_c(\lambda, a) \le \sigma_u(\lambda, a)$.** -/
theorem genAbscissaConv_le_genAbscissaUniform (lam : ℕ → ℝ) (a : ℕ → ℂ) :
    genAbscissaConv lam a ≤ genAbscissaUniform lam a :=
  sInf_le_sInf <| Set.image_mono fun _ hθ ↦ hθ.converges_of_mem (by simp)

/-- **Abscissa inequality $\sigma_u(\lambda, a) \le \sigma_a(\lambda, a)$** when $\lambda_n \ge 0$
eventually. -/
theorem genAbscissaUniform_le_genAbscissaAbs_of_eventually_nonneg {lam : ℕ → ℝ}
    (hnonneg : ∀ᶠ n in Filter.atTop, 0 ≤ lam n) (a : ℕ → ℂ) :
    genAbscissaUniform lam a ≤ genAbscissaAbs lam a :=
  sInf_le_sInf <| Set.image_mono fun _ hσ ↦ by
    simpa using hσ.uniformConvergesOn_of_eventually_nonneg hnonneg

/-- **Abscissa inequality $\sigma_u(\lambda, a) \le \sigma_a(\lambda, a)$** when
$\lambda_n \to +\infty$. -/
theorem genAbscissaUniform_le_genAbscissaAbs {lam : ℕ → ℝ}
    (htend : Filter.Tendsto lam Filter.atTop Filter.atTop) (a : ℕ → ℂ) :
    genAbscissaUniform lam a ≤ genAbscissaAbs lam a :=
  genAbscissaUniform_le_genAbscissaAbs_of_eventually_nonneg (htend.eventually_ge_atTop 0) a

/-- For nonnegative real coefficients $c_n \ge 0$, ordinary and absolute convergence agree at every
real argument $\sigma \in \mathbb{R}$. -/
theorem genDirichletConverges_iff_absConverges_of_nonneg (lam : ℕ → ℝ) {c : ℕ → ℝ}
    (hc : ∀ n, 0 ≤ c n) (σ : ℝ) :
    GenDirichletConverges lam (fun n ↦ (c n : ℂ)) σ ↔
      GenDirichletAbsConverges lam (fun n ↦ (c n : ℂ)) σ := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, GenDirichletAbsConverges.converges⟩
  rw [genDirichletAbsConverges_iff]
  have hre : ∀ n, (genDirichletTerm lam (fun k ↦ (c k : ℂ)) σ n).re =
      ‖(c n : ℂ)‖ * Real.exp (-lam n * (σ : ℂ).re) := fun n ↦ by
    rw [genDirichletTerm_def]
    have hexp : Complex.exp (-(lam n : ℂ) * (σ : ℂ)) = ((Real.exp (-lam n * σ) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; push_cast; rfl
    rw [hexp, ← Complex.ofReal_mul, Complex.ofReal_re, Complex.norm_real,
      Real.norm_of_nonneg (hc n), Complex.ofReal_re]
  exact ((hasSum_iff_tendsto_nat_of_nonneg (fun _ ↦ by positivity) L.re).mpr
    (by simpa only [Function.comp_def, genDirichletPartialSum_def, Complex.re_sum, hre] using
      (Complex.continuous_re.tendsto L).comp hL)).summable

/-- **Equality $\sigma_c(\lambda, c) = \sigma_a(\lambda, c)$ for $c_n \ge 0$.** -/
theorem genAbscissaConv_eq_genAbscissaAbs_of_nonneg (lam : ℕ → ℝ) {c : ℕ → ℝ}
    (hc : ∀ n, 0 ≤ c n) :
    genAbscissaConv lam (fun n ↦ (c n : ℂ)) = genAbscissaAbs lam (fun n ↦ (c n : ℂ)) :=
  congrArg sInf <| congrArg _ <|
    Set.ext fun σ ↦ genDirichletConverges_iff_absConverges_of_nonneg lam hc σ

/-- **Equality $\sigma_u(\lambda, c) = \sigma_a(\lambda, c)$ for $c_n \ge 0$** when $\lambda_n \ge
0$ eventually. -/
theorem genAbscissaUniform_eq_genAbscissaAbs_of_nonneg {lam : ℕ → ℝ}
    (hnonneg : ∀ᶠ n in Filter.atTop, 0 ≤ lam n) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) :
    genAbscissaUniform lam (fun n ↦ (c n : ℂ)) = genAbscissaAbs lam (fun n ↦ (c n : ℂ)) :=
  le_antisymm (genAbscissaUniform_le_genAbscissaAbs_of_eventually_nonneg hnonneg _)
    (genAbscissaConv_eq_genAbscissaAbs_of_nonneg lam hc ▸
      genAbscissaConv_le_genAbscissaUniform lam _)

/-- **Equality $\sigma_c(\lambda, c) = \sigma_u(\lambda, c)$ for $c_n \ge 0$** when $\lambda_n \ge
0$ eventually. -/
theorem genAbscissaConv_eq_genAbscissaUniform_of_nonneg {lam : ℕ → ℝ}
    (hnonneg : ∀ᶠ n in Filter.atTop, 0 ≤ lam n) {c : ℕ → ℝ} (hc : ∀ n, 0 ≤ c n) :
    genAbscissaConv lam (fun n ↦ (c n : ℂ)) = genAbscissaUniform lam (fun n ↦ (c n : ℂ)) :=
  (genAbscissaConv_eq_genAbscissaAbs_of_nonneg lam hc).trans
    (genAbscissaUniform_eq_genAbscissaAbs_of_nonneg hnonneg hc).symm

/-! ### 4. Bohr, Landau, and Bayart Gap Conditions and Strip Width -/

/-- Bohr's gap condition with explicit constants $c_1, c_2 > 0$:
$\lambda_{n+1} - \lambda_n \ge c_1 e^{-c_2 \lambda_{n+1}}$ for all $n \in \mathbb{N}$. -/
def SatisfiesBohrConditionWith (lam : ℕ → ℝ) (c₁ c₂ : ℝ) : Prop :=
  0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, c₁ * Real.exp (-c₂ * lam (n + 1)) ≤ lam (n + 1) - lam n

/-- Definitional unfolding of `PaperLib.Beurling.SatisfiesBohrConditionWith`. -/
theorem satisfiesBohrConditionWith_def (lam : ℕ → ℝ) (c₁ c₂ : ℝ) :
    SatisfiesBohrConditionWith lam c₁ c₂ ↔
      0 < c₁ ∧ 0 < c₂ ∧ ∀ n : ℕ, c₁ * Real.exp (-c₂ * lam (n + 1)) ≤ lam (n + 1) - lam n := by rfl

/-- Bohr's frequency-gap condition: $\exists c_1, c_2 > 0$, `SatisfiesBohrConditionWith`. -/
def SatisfiesBohrCondition (lam : ℕ → ℝ) : Prop :=
  ∃ c₁ c₂ : ℝ, SatisfiesBohrConditionWith lam c₁ c₂

/-- Definitional unfolding of `PaperLib.Beurling.SatisfiesBohrCondition`. -/
theorem satisfiesBohrCondition_def (lam : ℕ → ℝ) :
    SatisfiesBohrCondition lam ↔ ∃ c₁ c₂ : ℝ, SatisfiesBohrConditionWith lam c₁ c₂ := by rfl

/-- `SatisfiesBohrConditionWith` witnesses `SatisfiesBohrCondition`. -/
theorem SatisfiesBohrConditionWith.satisfiesBohrCondition {lam : ℕ → ℝ} {c₁ c₂ : ℝ}
    (h : SatisfiesBohrConditionWith lam c₁ c₂) : SatisfiesBohrCondition lam := ⟨c₁, c₂, h⟩

/-- Landau's frequency-gap condition: $\forall \delta > 0, \exists c > 0$,
$\lambda_{n+1} - \lambda_n \ge c e^{-e^{\delta \lambda_{n+1}}}$. -/
def SatisfiesLandauCondition (lam : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c * Real.exp (-Real.exp (δ * lam (n + 1))) ≤ lam (n + 1) - lam n

/-- Definitional unfolding of `PaperLib.Beurling.SatisfiesLandauCondition`. -/
theorem satisfiesLandauCondition_def (lam : ℕ → ℝ) :
    SatisfiesLandauCondition lam ↔ ∀ δ : ℝ, 0 < δ → ∃ c : ℝ, 0 < c ∧
      ∀ n : ℕ, c * Real.exp (-Real.exp (δ * lam (n + 1))) ≤ lam (n + 1) - lam n := by rfl

/-- Bayart's frequency-gap condition: $\forall \delta > 0, \exists C > 0$,
$\inf_{m > n} (\log((\lambda_m + \lambda_n)/(\lambda_m - \lambda_n)) + (m - n)) \le C e^{\delta
\lambda_n}$. -/
def SatisfiesBayartCondition (lam : ℕ → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
    (⨅ m : {m : ℕ // n < m},
      (Real.log ((lam m + lam n) / (lam m - lam n)) + ((m : ℝ) - n))) ≤
      C * Real.exp (δ * lam n)

/-- Definitional unfolding of `PaperLib.Beurling.SatisfiesBayartCondition`. -/
theorem satisfiesBayartCondition_def (lam : ℕ → ℝ) :
    SatisfiesBayartCondition lam ↔ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
      (⨅ m : {m : ℕ // n < m},
        (Real.log ((lam m + lam n) / (lam m - lam n)) + ((m : ℝ) - n))) ≤
        C * Real.exp (δ * lam n) := by rfl

/-- For admissible $\lambda$, every term in Bayart's infimum is bounded below by $1$. -/
theorem IsAdmissibleFreqSeq.bddBelow_bayartTerm {lam : ℕ → ℝ} (h : IsAdmissibleFreqSeq lam)
    (n : ℕ) : BddBelow (Set.range fun m : {m : ℕ // n < m} ↦
      Real.log ((lam m + lam n) / (lam m - lam n)) + ((m : ℝ) - n)) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨⟨m, hnm⟩, rfl⟩
  have hlog : 0 ≤ Real.log ((lam m + lam n) / (lam m - lam n)) :=
    Real.log_nonneg ((le_div_iff₀ (sub_pos.mpr (h.strictMono hnm))).mpr (by linarith [h.nonneg n]))
  have hm_sub : (n : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hnm
  linarith

/-- Pointwise upper bound on Bayart's `ciInf` by any index $m > n$ for admissible $\lambda$. -/
theorem IsAdmissibleFreqSeq.ciInf_bayartTerm_le {lam : ℕ → ℝ} (h : IsAdmissibleFreqSeq lam)
    {n m : ℕ} (hnm : n < m) :
    (⨅ k : {k : ℕ // n < k},
      (Real.log ((lam k + lam n) / (lam k - lam n)) + ((k : ℝ) - n))) ≤
      Real.log ((lam m + lam n) / (lam m - lam n)) + ((m : ℝ) - n) :=
  ciInf_le (h.bddBelow_bayartTerm n) ⟨m, hnm⟩

/-- Bohr's uniform-convergence property for a frequency sequence $\lambda$: whenever a generalized
Dirichlet series with frequencies $\lambda$ has finite convergence abscissa and admits a bounded
holomorphic continuation to $\{\mathrm{Re}(s) > \theta\}$, one has $\sigma_u(\lambda, a) \le
\theta$. -/
def HasBohrProperty (lam : ℕ → ℝ) : Prop :=
  ∀ (a : ℕ → ℂ) (θ : ℝ), genAbscissaConv lam a < ⊤ →
    (∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | θ < s.re} ∧
      BddAbove ((fun s ↦ ‖F s‖) '' {s : ℂ | θ < s.re}) ∧
      ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
        F s = genDirichletSum lam a s) →
    genAbscissaUniform lam a ≤ θ

/-- Definitional unfolding of `PaperLib.Beurling.HasBohrProperty`. -/
theorem hasBohrProperty_def (lam : ℕ → ℝ) :
    HasBohrProperty lam ↔ ∀ (a : ℕ → ℂ) (θ : ℝ), genAbscissaConv lam a < ⊤ →
      (∃ F : ℂ → ℂ, DifferentiableOn ℂ F {s : ℂ | θ < s.re} ∧
        BddAbove ((fun s ↦ ‖F s‖) '' {s : ℂ | θ < s.re}) ∧
        ∀ s : ℂ, max (genAbscissaConv lam a) (θ : EReal) < s.re →
          F s = genDirichletSum lam a s) →
      genAbscissaUniform lam a ≤ θ := by rfl

/-- **Multiplicative characterization of Bohr's condition** for $\nu_n = e^{\lambda_n}$. -/
theorem satisfiesBohrCondition_iff_exp_rpow {lam : ℕ → ℝ} (hnonneg : ∀ n, 0 ≤ lam n) :
    SatisfiesBohrCondition lam ↔
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ n : ℕ,
        c₁ * (Real.exp (lam (n + 1))) ^ (-c₂) ≤ Real.exp (lam (n + 1)) - Real.exp (lam n) := by
  constructor
  · rintro ⟨c₁, c₂, hc₁, hc₂, hgap⟩
    have he1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
    let c₁' : ℝ := min (1 - Real.exp (-1)) (Real.exp (-1) * c₁)
    refine ⟨c₁', lt_min he1 (by positivity), c₂, hc₂, fun n ↦ ?_⟩
    set u : ℝ := lam (n + 1) - lam n
    have hu_gap : c₁ * Real.exp (-c₂ * lam (n + 1)) ≤ u := hgap n
    have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_gap
    have hν1 : 1 ≤ Real.exp (lam (n + 1)) := Real.one_le_exp (hnonneg (n + 1))
    have hexp_n : Real.exp (lam n) = Real.exp (lam (n + 1)) * Real.exp (-u) := by
      rw [← Real.exp_add]; congr 1; simp only [u]; ring
    rw [hexp_n, show Real.exp (lam (n + 1)) - Real.exp (lam (n + 1)) * Real.exp (-u) =
      Real.exp (lam (n + 1)) * (1 - Real.exp (-u)) by ring, ← Real.exp_mul, mul_comm (lam (n + 1))]
    rcases le_or_gt 1 u with hu1 | hu1
    · have hexp_u : Real.exp (-u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      calc c₁' * Real.exp (-c₂ * lam (n + 1)) ≤ (1 - Real.exp (-1)) * 1 :=
            mul_le_mul (min_le_left _ _) (Real.exp_le_one_iff.mpr (by nlinarith [hnonneg (n + 1)]))
              (Real.exp_nonneg _) (by positivity)
        _ ≤ Real.exp (lam (n + 1)) * (1 - Real.exp (-u)) := by nlinarith
    · have h1u : u * Real.exp (-u) ≤ 1 - Real.exp (-u) := by
        have := mul_le_mul_of_nonneg_right (Real.add_one_le_exp u) (Real.exp_nonneg (-u))
        rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, add_mul, one_mul] at this; linarith
      have hlow : (Real.exp (-1) * c₁) * Real.exp (-c₂ * lam (n + 1)) ≤ 1 - Real.exp (-u) :=
        calc (Real.exp (-1) * c₁) * Real.exp (-c₂ * lam (n + 1))
            ≤ Real.exp (-1) * u := by rw [mul_assoc]; exact
              mul_le_mul_of_nonneg_left hu_gap (Real.exp_nonneg _)
          _ ≤ Real.exp (-u) * u :=
              mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hu_pos.le
          _ ≤ 1 - Real.exp (-u) := by rwa [mul_comm]
      exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)).trans
        (hlow.trans (le_mul_of_one_le_left
          (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))) hν1))
  · rintro ⟨c₁, hc₁, c₂, hc₂, hgap⟩
    refine ⟨c₁, c₂ + 1, hc₁, by linarith, fun n ↦ ?_⟩
    set d : ℝ := lam (n + 1) - lam n
    have h1d : 1 - Real.exp (lam n) / Real.exp (lam (n + 1)) ≤ d := by
      have h := Real.add_one_le_exp (-d)
      rw [show -d = lam n - lam (n + 1) by simp [d], Real.exp_sub] at h; linarith
    calc c₁ * Real.exp (-(c₂ + 1) * lam (n + 1))
        = c₁ * (Real.exp (lam (n + 1))) ^ (-c₂) / Real.exp (lam (n + 1)) := by
          rw [mul_div_assoc, ← Real.exp_mul, ← Real.exp_sub]; congr 2; ring
      _ ≤ (Real.exp (lam (n + 1)) - Real.exp (lam n)) / Real.exp (lam (n + 1)) :=
          div_le_div_of_nonneg_right (hgap n) (Real.exp_nonneg _)
      _ = 1 - Real.exp (lam n) / Real.exp (lam (n + 1)) := by
          rw [sub_div, div_self (Real.exp_pos _).ne']
      _ ≤ d := h1d

/-- **Multiplicative characterization of Bohr's condition** for $\lambda_n = \log \nu_n$. -/
theorem satisfiesBohrCondition_log_iff_rpow {ν : ℕ → ℝ} (hmono : StrictMono ν) (hν0 : 1 ≤ ν 0) :
    SatisfiesBohrCondition (fun n ↦ Real.log (ν n)) ↔
      ∃ c₁ > (0 : ℝ), ∃ c₂ > (0 : ℝ), ∀ n : ℕ, c₁ * (ν (n + 1)) ^ (-c₂) ≤ ν (n + 1) - ν n := by
  have hν_ge : ∀ n, 1 ≤ ν n := fun n ↦ hν0.trans (hmono.monotone (Nat.zero_le n))
  rw [satisfiesBohrCondition_iff_exp_rpow fun n ↦ Real.log_nonneg (hν_ge n)]
  simp_rw [fun n ↦ Real.exp_log (zero_lt_one.trans_le (hν_ge n))]

/-- **Bohr's condition implies Landau's condition.** -/
theorem SatisfiesBohrCondition.satisfiesLandauCondition {lam : ℕ → ℝ}
    (h : SatisfiesBohrCondition lam) : SatisfiesLandauCondition lam := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hgap⟩ := h
  intro δ hδ
  let A : ℝ := c₂ / δ
  have hA : 0 < A := div_pos hc₂ hδ
  refine ⟨c₁ * Real.exp (-A * (Real.log A - 1)), by positivity, fun n ↦ ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (δ * lam (n + 1) - Real.log A)) hA.le
  rw [Real.exp_sub, Real.exp_log hA, mul_div_cancel₀ _ hA.ne'] at h1
  have hAδ : A * δ = c₂ := div_mul_cancel₀ c₂ hδ.ne'
  have hexp : Real.exp (-A * (Real.log A - 1)) * Real.exp (-Real.exp (δ * lam (n + 1))) ≤
      Real.exp (-c₂ * lam (n + 1)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr
      (by linarith [show c₂ * lam (n + 1) - A * (Real.log A - 1) =
        A * (δ * lam (n + 1) - Real.log A + 1) by rw [← hAδ]; ring])
  rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hexp hc₁.le).trans (hgap n)

/-- **Landau's condition implies Bayart's condition** for every admissible frequency sequence. -/
theorem SatisfiesLandauCondition.satisfiesBayartCondition {lam : ℕ → ℝ}
    (hadm : IsAdmissibleFreqSeq lam) (hlandau : SatisfiesLandauCondition lam) :
    SatisfiesBayartCondition lam := by
  intro δ hδ
  obtain ⟨c, hc, hgap⟩ := hlandau (δ / 2) (half_pos hδ)
  let K₀ : ℝ := max 1 ((3 / δ + 1) / c)
  have hK₀_ge : 1 ≤ K₀ := le_max_left _ _
  have hK₀_pos : 0 < K₀ := zero_lt_one.trans_le hK₀_ge
  let C : ℝ := max (Real.log 3 + 1) (Real.log K₀ + Real.exp (δ / 2) + 2)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n ↦ ?_⟩
  have hinf := hadm.ciInf_bayartTerm_le (Nat.lt_succ_self n)
  rw [show ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 by push_cast; ring] at hinf
  refine hinf.trans ?_
  have hexp_ge_one : 1 ≤ Real.exp (δ * lam n) := Real.one_le_exp (mul_nonneg hδ.le (hadm.nonneg n))
  have hdiff_pos : 0 < lam (n + 1) - lam n := sub_pos.mpr (hadm.strictMono (Nat.lt_succ_self n))
  have hsum_pos : 0 < lam (n + 1) + lam n := by linarith [hadm.nonneg n]
  rcases le_or_gt (2 * lam n + 1) (lam (n + 1)) with hbig | hsmall
  · have hlog_le := Real.log_le_log (div_pos hsum_pos hdiff_pos)
      ((div_le_iff₀ hdiff_pos).mpr (by linarith [hadm.nonneg n] :
        lam (n + 1) + lam n ≤ 3 * (lam (n + 1) - lam n)))
    have : 0 ≤ Real.log 3 + 1 := by positivity
    nlinarith [le_max_left (Real.log 3 + 1) (Real.log K₀ + Real.exp (δ / 2) + 2)]
  · have hlam_bound : lam n ≤ (1 / δ) * Real.exp (δ * lam n) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hδ, mul_comm]
      exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (δ * lam n))
    have hnum : lam (n + 1) + lam n ≤ (3 / δ + 1) * Real.exp (δ * lam n) := by
      linarith [mul_le_mul_of_nonneg_left hlam_bound (by norm_num : (0 : ℝ) ≤ 3),
        show 3 * ((1 / δ) * Real.exp (δ * lam n)) + Real.exp (δ * lam n) =
          (3 / δ + 1) * Real.exp (δ * lam n) by ring]
    have hexp_bound : Real.exp (δ / 2 * lam (n + 1)) ≤ Real.exp (δ / 2) * Real.exp (δ * lam n) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith)
    have hden : c * Real.exp (-(Real.exp (δ / 2) * Real.exp (δ * lam n))) ≤ lam (n + 1) - lam n :=
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hexp_bound)) hc.le).trans (hgap n)
    have hquot : (lam (n + 1) + lam n) / (lam (n + 1) - lam n) ≤
        K₀ * Real.exp (δ * lam n + Real.exp (δ / 2) * Real.exp (δ * lam n)) :=
      (div_le_div₀ (by positivity) hnum (by positivity) hden).trans <| by
        rw [mul_div_mul_comm, ← Real.exp_sub, sub_neg_eq_add]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    have hlog_quot : Real.log ((lam (n + 1) + lam n) / (lam (n + 1) - lam n)) ≤
        Real.log K₀ + δ * lam n + Real.exp (δ / 2) * Real.exp (δ * lam n) := by
      have := Real.log_le_log (div_pos hsum_pos hdiff_pos) hquot
      rwa [Real.log_mul hK₀_pos.ne' (Real.exp_pos _).ne', Real.log_exp, ← add_assoc] at this
    have hlogK_nonneg : 0 ≤ Real.log K₀ := Real.log_nonneg hK₀_ge
    refine (?_ : _ ≤ (Real.log K₀ + Real.exp (δ / 2) + 2) * Real.exp (δ * lam n)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _))
    have := (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp (δ * lam n))
    nlinarith [Real.exp_pos (δ / 2)]

/-- Polynomial gap power-difference lower bound. -/
theorem exists_pos_le_rpow_succ_sub_of_rpow_gap {ν : ℕ → ℝ} (hmono : StrictMono ν)
    (hν0 : 1 ≤ ν 0) {c₁ C : ℝ} (hc₁ : 0 < c₁)
    (hgap : ∀ n : ℕ, c₁ * (ν (n + 1)) ^ (-C) ≤ ν (n + 1) - ν n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ n : ℕ, δ ≤ (ν (n + 1)) ^ (max C 0 + 1) - (ν n) ^ (max C 0 + 1) := by
  set M : ℝ := max C 0
  have hM : 0 ≤ M := le_max_right C 0
  have hν_ge : ∀ k, 1 ≤ ν k := fun k ↦ hν0.trans (hmono.monotone (Nat.zero_le k))
  let δ : ℝ := min (1 / 2) ((M + 1) * (2 : ℝ) ^ (-M) * c₁)
  refine ⟨δ, lt_min (by norm_num) (by positivity), fun n ↦ ?_⟩
  have hνn_pos : 0 < ν n := zero_lt_one.trans_le (hν_ge n)
  have hνn1_ge : 1 ≤ ν (n + 1) := hν_ge (n + 1)
  have hνn1_pos : 0 < ν (n + 1) := zero_lt_one.trans_le hνn1_ge
  rcases le_or_gt (ν n) (ν (n + 1) / 2) with hhalf | hhalf
  · have h1 := Real.rpow_le_rpow hνn_pos.le hhalf (by linarith : 0 ≤ M + 1)
    rw [div_eq_mul_one_div, Real.mul_rpow hνn1_pos.le (by norm_num)] at h1
    have h3 := Real.rpow_le_rpow_of_exponent_ge (x := 1 / 2) (by norm_num) (by norm_num)
      (by linarith : 1 ≤ M + 1)
    rw [Real.rpow_one] at h3
    have := h1.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
    linarith [Real.one_le_rpow hνn1_ge (by linarith : 0 ≤ M + 1),
      min_le_left (1 / 2) ((M + 1) * (2 : ℝ) ^ (-M) * c₁)]
  · have hlt : ν n < ν (n + 1) := hmono (Nat.lt_succ_self n)
    have hcont : ContinuousOn (fun x : ℝ ↦ x ^ (M + 1)) (Set.Icc (ν n) (ν (n + 1))) :=
      fun x hx ↦ (Real.continuousAt_rpow_const x (M + 1)
        (Or.inl (hνn_pos.trans_le hx.1).ne')).continuousWithinAt
    have hderiv : ∀ x ∈ Set.Ioo (ν n) (ν (n + 1)),
        HasDerivAt (fun t : ℝ ↦ t ^ (M + 1)) ((M + 1) * x ^ M) x := fun x hx ↦ by
      simpa using Real.hasDerivAt_rpow_const (x := x) (p := M + 1) (Or.inl (hνn_pos.trans hx.1).ne')
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (M + 1))
      (fun x : ℝ ↦ (M + 1) * x ^ M) hlt hcont hderiv
    have hdiff_pos : 0 < ν (n + 1) - ν n := sub_pos.mpr hlt
    have hmvt : (M + 1) * (ν n) ^ M * (ν (n + 1) - ν n) ≤
        (ν (n + 1)) ^ (M + 1) - (ν n) ^ (M + 1) := by
      rw [show (ν (n + 1)) ^ (M + 1) - (ν n) ^ (M + 1) = (M + 1) * ξ ^ M * (ν (n + 1) - ν n) by
        rw [hslope, div_mul_cancel₀ _ hdiff_pos.ne']]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hνn_pos.le hξ.1.le hM) (by positivity))
        hdiff_pos.le
    have hνn_pow : (2 : ℝ) ^ (-M) * (ν (n + 1)) ^ M ≤ (ν n) ^ M := by
      have h1 := Real.rpow_le_rpow (by positivity) hhalf.le hM
      rwa [Real.div_rpow hνn1_pos.le zero_le_two, div_eq_mul_inv, ← Real.rpow_neg zero_le_two,
        mul_comm] at h1
    have hMC : 1 ≤ (ν (n + 1)) ^ (M - C) :=
      Real.one_le_rpow hνn1_ge (sub_nonneg.mpr (le_max_left C 0))
    calc δ ≤ (M + 1) * (2 : ℝ) ^ (-M) * c₁ * 1 := by rw [mul_one]; exact min_le_right _ _
      _ ≤ (M + 1) * (2 : ℝ) ^ (-M) * c₁ * (ν (n + 1)) ^ (M - C) :=
          mul_le_mul_of_nonneg_left hMC (by positivity)
      _ = (M + 1) * ((2 : ℝ) ^ (-M) * (ν (n + 1)) ^ M) * (c₁ * (ν (n + 1)) ^ (-C)) := by
          rw [sub_eq_add_neg, Real.rpow_add hνn1_pos]; ring
      _ ≤ (M + 1) * (ν n) ^ M * (ν (n + 1) - ν n) := mul_le_mul
          (mul_le_mul_of_nonneg_left hνn_pow (by positivity)) (hgap n) (by positivity)
          (by positivity)
      _ ≤ (ν (n + 1)) ^ (M + 1) - (ν n) ^ (M + 1) := hmvt

/-- Linear growth lower bound $1 + n \delta \le \nu_n^{M + 1}$ from step differences. -/
theorem one_add_mul_le_rpow_of_rpow_gap {ν : ℕ → ℝ} (hν0 : 1 ≤ ν 0) {M δ : ℝ} (hM : 0 ≤ M)
    (hstep : ∀ n : ℕ, δ ≤ (ν (n + 1)) ^ (M + 1) - (ν n) ^ (M + 1)) (n : ℕ) :
    1 + (n : ℝ) * δ ≤ (ν n) ^ (M + 1) := by
  induction n with
  | zero => simpa using Real.one_le_rpow hν0 (by linarith)
  | succ k ih => have hk := hstep k; push_cast; linarith

private lemma summable_rpow_neg_of_linear_lower {g : ℕ → ℝ} {δ p : ℝ} (hδ : 0 < δ) (hp : 1 < p)
    (hlin : ∀ n : ℕ, 1 + (n : ℝ) * δ ≤ g n) : Summable (fun n : ℕ ↦ (g n) ^ (-p)) := by
  rw [← summable_nat_add_iff 1]
  have hpseries : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (-p)) :=
    (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ) ^ (-p)) 1).mpr
      (Real.summable_nat_rpow.mpr (by linarith))
  refine (hpseries.mul_left (δ ^ (-p))).of_nonneg_of_le
    (fun k ↦ Real.rpow_nonneg
      (by have := hlin (k + 1); linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (k + 1)) hδ.le]) _)
    fun k ↦ ?_
  have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlow : δ * ((k + 1 : ℕ) : ℝ) ≤ g (k + 1) := by have := hlin (k + 1); linarith
  have hrpow := Real.rpow_le_rpow_of_nonpos (mul_pos hδ hk_pos) hlow (by linarith : -p ≤ 0)
  rwa [Real.mul_rpow hδ.le hk_pos.le] at hrpow

/-- Divergence $\nu_n \to +\infty$ under polynomial gap spacing $\nu_{n+1} - \nu_n \ge c_1
\nu_{n+1}^{-C}$. -/
theorem tendsto_atTop_of_rpow_gap {ν : ℕ → ℝ} (hmono : StrictMono ν) (hν0 : 1 ≤ ν 0)
    {c₁ C : ℝ} (hc₁ : 0 < c₁) (hgap : ∀ n : ℕ, c₁ * (ν (n + 1)) ^ (-C) ≤ ν (n + 1) - ν n) :
    Filter.Tendsto ν Filter.atTop Filter.atTop := by
  obtain ⟨δ, hδ, hstep⟩ := exists_pos_le_rpow_succ_sub_of_rpow_gap hmono hν0 hc₁ hgap
  set M : ℝ := max C 0
  have hM1 : 0 < M + 1 := by positivity
  have htend_pow : Filter.Tendsto (fun n : ℕ ↦ (ν n) ^ (M + 1)) Filter.atTop Filter.atTop :=
    tendsto_atTop_mono (one_add_mul_le_rpow_of_rpow_gap hν0 (le_max_right C 0) hstep)
      (tendsto_const_nhds.add_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hδ))
  have hinv : ∀ n : ℕ, ((ν n) ^ (M + 1)) ^ (1 / (M + 1)) = ν n := fun n ↦ by
    have hνn : 0 ≤ ν n := zero_le_one.trans (hν0.trans (hmono.monotone (Nat.zero_le n)))
    rw [← Real.rpow_mul hνn, mul_one_div_cancel hM1.ne', Real.rpow_one]
  simpa only [Function.comp_def, hinv] using
    (tendsto_rpow_atTop (one_div_pos.mpr hM1)).comp htend_pow

/-- **Summability $\sum_{n=0}^\infty \nu_n^{-\sigma} < \infty$ for all $\sigma > \max(C, 0) + 1$**
under polynomial gap spacing $\nu_{n+1} - \nu_n \ge c_1 \nu_{n+1}^{-C}$. -/
theorem summable_rpow_neg_of_rpow_gap {ν : ℕ → ℝ} (hmono : StrictMono ν) (hν0 : 1 ≤ ν 0)
    {c₁ C : ℝ} (hc₁ : 0 < c₁) (hgap : ∀ n : ℕ, c₁ * (ν (n + 1)) ^ (-C) ≤ ν (n + 1) - ν n)
    {σ : ℝ} (hσ : max C 0 + 1 < σ) : Summable (fun n : ℕ ↦ (ν n) ^ (-σ)) := by
  obtain ⟨δ, hδ, hstep⟩ := exists_pos_le_rpow_succ_sub_of_rpow_gap hmono hν0 hc₁ hgap
  set M : ℝ := max C 0
  have hM1 : 0 < M + 1 := by positivity
  refine (summable_rpow_neg_of_linear_lower hδ ((one_lt_div hM1).mpr hσ)
    (one_add_mul_le_rpow_of_rpow_gap hν0 (le_max_right C 0) hstep)).congr fun n ↦ ?_
  have hνn : 0 ≤ ν n := zero_le_one.trans (hν0.trans (hmono.monotone (Nat.zero_le n)))
  rw [← Real.rpow_mul hνn, show (M + 1) * -(σ / (M + 1)) = -σ by field_simp [hM1.ne']]

/-- Exponential frequency series summability:
Under `SatisfiesBohrConditionWith lam c₁ c₂`, $\sum e^{-B \lambda_n} < \infty$ for all
$B > c_2$. -/
theorem SatisfiesBohrConditionWith.summable_exp_neg_mul {lam : ℕ → ℝ}
    (hadm : IsAdmissibleFreqSeq lam) {c₁ c₂ : ℝ} (hbohr : SatisfiesBohrConditionWith lam c₁ c₂)
    {B : ℝ} (hB : c₂ < B) : Summable (fun n : ℕ ↦ Real.exp (-B * lam n)) := by
  obtain ⟨hc₁, hc₂, hgap⟩ := hbohr
  set g : ℕ → ℝ := fun k ↦ Real.exp (c₂ * lam k)
  have he1 : 0 < 1 - Real.exp (-1) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by norm_num))
  let δ₀ : ℝ := min (1 - Real.exp (-1)) (c₁ * c₂ * Real.exp (-1))
  have hδ₀ : 0 < δ₀ := lt_min he1 (by positivity)
  have hstep : ∀ k : ℕ, δ₀ ≤ g (k + 1) - g k := fun k ↦ by
    set u : ℝ := lam (k + 1) - lam k
    have hgk_eq : g k = g (k + 1) * Real.exp (-c₂ * u) := by
      simp only [g, u, ← Real.exp_add]; congr 1; ring
    rcases le_or_gt 1 (c₂ * u) with hu1 | hu1
    · have hexp_le : Real.exp (-c₂ * u) ≤ Real.exp (-1) := Real.exp_le_exp.mpr (by linarith)
      have hg1 : 1 ≤ g (k + 1) := Real.one_le_exp (mul_nonneg hc₂.le (hadm.nonneg (k + 1)))
      have hδ_le : δ₀ ≤ 1 - Real.exp (-1) := min_le_left _ _
      rw [hgk_eq]; nlinarith
    · have h1 : c₂ * u * g k ≤ g (k + 1) - g k := by
        have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (c₂ * u))
          (Real.exp_nonneg (c₂ * lam k))
        have heq : Real.exp (c₂ * u) * g k = g (k + 1) := by
          simp only [g, u, ← Real.exp_add]; congr 1; ring
        rw [add_mul, one_mul, heq] at h; linarith
      have hgk : g (k + 1) * Real.exp (-1) ≤ g k := hgk_eq ▸
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (Real.exp_nonneg _)
      have hug : c₁ ≤ u * g (k + 1) := by
        have := mul_le_mul_of_nonneg_right (hgap k) (Real.exp_nonneg (c₂ * lam (k + 1)))
        rwa [mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one] at this
      have hprod : c₁ * c₂ * Real.exp (-1) ≤ c₂ * u * g k :=
        calc c₁ * c₂ * Real.exp (-1) ≤ (u * g (k + 1)) * c₂ * Real.exp (-1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hug hc₂.le) (Real.exp_nonneg _)
          _ = c₂ * u * (g (k + 1) * Real.exp (-1)) := by ring
          _ ≤ c₂ * u * g k := mul_le_mul_of_nonneg_left hgk
              (mul_nonneg hc₂.le (sub_pos.mpr (hadm.strictMono (Nat.lt_succ_self k))).le)
      exact (min_le_right _ _).trans (hprod.trans h1)
  have hlin : ∀ n : ℕ, 1 + (n : ℝ) * δ₀ ≤ g n := fun n ↦ by
    induction n with
    | zero => simpa [g] using Real.one_le_exp (mul_nonneg hc₂.le (hadm.nonneg 0))
    | succ k ih => have hk := hstep k; push_cast; linarith
  refine (summable_rpow_neg_of_linear_lower hδ₀ ((one_lt_div hc₂).mpr hB) hlin).congr fun n ↦ ?_
  simp only [g, ← Real.exp_mul]; congr 1; field_simp [hc₂.ne']

/-- Absolute--pointwise strip width bound:
Under `SatisfiesBohrConditionWith lam c₁ c₂`, $\sigma_a(\lambda, a) \le \sigma_c(\lambda, a) +
c_2$. -/
theorem SatisfiesBohrConditionWith.genAbscissaAbs_le_add {lam : ℕ → ℝ}
    (hadm : IsAdmissibleFreqSeq lam) {c₁ c₂ : ℝ} (hbohr : SatisfiesBohrConditionWith lam c₁ c₂)
    (a : ℕ → ℂ) : genAbscissaAbs lam a ≤ genAbscissaConv lam a + (c₂ : EReal) := by
  refine genAbscissaAbs_le_of_forall_lt fun y hy ↦ ?_
  obtain ⟨σ₀, hσ₀_conv, hσ₀_lt⟩ := EReal.exists_between_coe_real
    ((EReal.lt_sub_iff_add_lt (.inl (EReal.coe_ne_bot c₂)) (.inl (EReal.coe_ne_top c₂))).mpr hy)
  have hL := (genDirichletConverges_of_genAbscissaConv_lt_re hadm.monotone (a := a) (s := σ₀)
    (by simpa using hσ₀_conv)).tendsto_genDirichletPartialSum
  have hterm_zero : Filter.Tendsto (genDirichletTerm lam a σ₀) Filter.atTop (nhds 0) := by
    simpa [Function.comp_def, genDirichletPartialSum_succ] using
      (hL.comp (tendsto_add_atTop_nat 1)).sub hL
  obtain ⟨K, hK⟩ := hterm_zero.norm.bddAbove_range
  have hB : c₂ < y - σ₀ := by have := EReal.coe_lt_coe_iff.mp hσ₀_lt; linarith
  rw [genDirichletAbsConverges_iff]
  refine ((hbohr.summable_exp_neg_mul hadm hB).mul_left K).of_nonneg_of_le
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hbd : ‖a n‖ * Real.exp (-lam n * σ₀) ≤ K := by
    simpa [norm_genDirichletTerm] using hK ⟨n, rfl⟩
  calc ‖a n‖ * Real.exp (-lam n * (y : ℂ).re)
      = (‖a n‖ * Real.exp (-lam n * σ₀)) * Real.exp (-(y - σ₀) * lam n) := by
        rw [Complex.ofReal_re, mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ K * Real.exp (-(y - σ₀) * lam n) := mul_le_mul_of_nonneg_right hbd (Real.exp_nonneg _)

/-! ### 5. Separating Witnesses -/

/-- **Witness 1.** The sequence $\lambda_n = \log(n + 1)$
is an admissible frequency sequence. -/
theorem isAdmissibleFreqSeq_log_add_one :
    IsAdmissibleFreqSeq (fun n : ℕ ↦ Real.log (n + 1)) where
  nonneg n := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  strictMono _ _ hmn :=
    Real.log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 1)
  tendsto_atTop := Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

/-- The sequence $\lambda_n = \log(n + 1)$ satisfies Bohr's condition with $c_1 = 1/2$,
$c_2 = 1$. -/
theorem satisfiesBohrConditionWith_log_add_one :
    SatisfiesBohrConditionWith (fun n : ℕ ↦ Real.log (n + 1)) (1 / 2) 1 := by
  refine ⟨by norm_num, by norm_num, fun n ↦ ?_⟩
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 1 := by positivity
  set d : ℝ := Real.log (((n + 1 : ℕ) : ℝ) + 1) - Real.log ((n : ℝ) + 1)
  have h := Real.add_one_le_exp (-d)
  rw [show Real.exp (-d) = ((n : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 1) by
    simp only [d]; rw [neg_sub, Real.exp_sub, Real.exp_log hn1, Real.exp_log hn2]] at h
  have hsub : 1 - ((n : ℝ) + 1) / (((n + 1 : ℕ) : ℝ) + 1) = (((n + 1 : ℕ) : ℝ) + 1)⁻¹ := by
    field_simp [hn2.ne']; push_cast; ring
  rw [neg_one_mul, Real.exp_neg, Real.exp_log hn2]; linarith [inv_pos.mpr hn2]

/-- The sequence $\lambda_n = \log(n + 1)$ satisfies Bohr's condition. -/
theorem satisfiesBohrCondition_log_add_one :
    SatisfiesBohrCondition (fun n : ℕ ↦ Real.log (n + 1)) :=
  satisfiesBohrConditionWith_log_add_one.satisfiesBohrCondition

/-- The sequence $\lambda_n = \log(n + 1)$ satisfies Landau's condition. -/
theorem satisfiesLandauCondition_log_add_one :
    SatisfiesLandauCondition (fun n : ℕ ↦ Real.log (n + 1)) :=
  satisfiesBohrCondition_log_add_one.satisfiesLandauCondition

/-- The sequence $\lambda_n = \log(n + 1)$ satisfies Bayart's condition. -/
theorem satisfiesBayartCondition_log_add_one :
    SatisfiesBayartCondition (fun n : ℕ ↦ Real.log (n + 1)) :=
  satisfiesLandauCondition_log_add_one.satisfiesBayartCondition isAdmissibleFreqSeq_log_add_one

/-- Positive convergence witness: $\sum_{n=0}^\infty e^{-2 \log(n + 1)}$ converges absolutely. -/
theorem genDirichletAbsConverges_log_add_one_two :
    GenDirichletAbsConverges (fun n : ℕ ↦ Real.log (n + 1)) 1 2 := by
  rw [genDirichletAbsConverges_iff]
  refine (satisfiesBohrConditionWith_log_add_one.summable_exp_neg_mul
    isAdmissibleFreqSeq_log_add_one (B := 2) (by norm_num)).congr fun n ↦ ?_
  simp only [Pi.one_apply, norm_one, one_mul]; congr 1; norm_num; ring

/-- Negative convergence witness: the harmonic series at $\lambda_n = \log(n + 1)$, $s = 1$ does
not converge ordinarily. -/
theorem not_genDirichletConverges_log_add_one_one :
    ¬ GenDirichletConverges (fun n : ℕ ↦ Real.log (n + 1)) 1 1 := by
  intro h
  have hconv : GenDirichletConverges (fun n : ℕ ↦ Real.log (n + 1))
      (fun _ : ℕ ↦ ((1 : ℝ) : ℂ)) ((1 : ℝ) : ℂ) := h
  have habs := genDirichletAbsConverges_iff.mp
    ((genDirichletConverges_iff_absConverges_of_nonneg _ (fun _ ↦ zero_le_one) 1).mp hconv)
  refine Real.not_summable_natCast_inv ((summable_nat_add_iff 1).mp (habs.congr fun n ↦ ?_))
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  simp [Real.exp_neg, Real.exp_log hn, Nat.cast_add, Nat.cast_one]

/-- **Witness 2.** The root-logarithmic sequence
$\lambda_n = \sqrt{\log(n + 3)}$ is an admissible frequency sequence. -/
theorem isAdmissibleFreqSeq_sqrt_log_add_three :
    IsAdmissibleFreqSeq (fun n : ℕ ↦ Real.sqrt (Real.log (n + 3))) where
  nonneg _ := Real.sqrt_nonneg _
  strictMono m _ hmn :=
    Real.sqrt_lt_sqrt (Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m]))
      (Real.log_lt_log (by positivity) (by exact_mod_cast Nat.add_lt_add_right hmn 3))
  tendsto_atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).congr
      fun x ↦ (Real.sqrt_eq_rpow x).symm).comp
      (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))

/-- The root-logarithmic sequence $\lambda_n = \sqrt{\log(n + 3)}$ satisfies Landau's condition. -/
theorem satisfiesLandauCondition_sqrt_log_add_three :
    SatisfiesLandauCondition (fun n : ℕ ↦ Real.sqrt (Real.log (n + 3))) := by
  intro δ hδ
  let M : ℝ := max 1 (54 / δ ^ 3)
  refine ⟨(1 / 2) * Real.exp (-2 * M ^ 2), by positivity, fun n ↦ ?_⟩
  set a : ℝ := Real.log ((n : ℝ) + 3)
  set b : ℝ := Real.log (((n + 1 : ℕ) : ℝ) + 3)
  set x : ℝ := Real.sqrt b
  have ha_pos : 0 < a := Real.log_pos (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hb_pos : 0 < b := Real.log_pos (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n])
  have hx_pos : 0 < x := Real.sqrt_pos.mpr hb_pos
  have hab_lt : a < b := Real.log_lt_log (by positivity) (by push_cast; linarith)
  have hba_low : Real.exp (-b) ≤ b - a := by
    have h := Real.add_one_le_exp (-(b - a))
    have hn3 : (0 : ℝ) < (n : ℝ) + 3 := by positivity
    have hn4 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) + 3 := by positivity
    rw [show Real.exp (-(b - a)) = ((n : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) + 3) by
      simp only [a, b]; rw [neg_sub, Real.exp_sub, Real.exp_log hn3, Real.exp_log hn4]] at h
    have hsub : 1 - ((n : ℝ) + 3) / (((n + 1 : ℕ) : ℝ) + 3) = (((n + 1 : ℕ) : ℝ) + 3)⁻¹ := by
      field_simp [hn4.ne']; push_cast; ring
    simpa only [b, Real.exp_neg, Real.exp_log hn4] using by linarith
  have hsum_pos : 0 < x + Real.sqrt a := add_pos_of_pos_of_nonneg hx_pos (Real.sqrt_nonneg a)
  have hsqrt_diff : x - Real.sqrt a = (b - a) / (x + Real.sqrt a) := by
    rw [eq_div_iff hsum_pos.ne']
    nlinarith [Real.sq_sqrt hb_pos.le, Real.sq_sqrt ha_pos.le]
  have hgap_x : (1 / 2) * Real.exp (-(x ^ 2 + x)) ≤ x - Real.sqrt a := by
    have hden_le : x + Real.sqrt a ≤ 2 * Real.exp x := by
      linarith [Real.sqrt_lt_sqrt ha_pos.le hab_lt, Real.add_one_le_exp x]
    rw [show x ^ 2 = b from Real.sq_sqrt hb_pos.le, neg_add, Real.exp_add, hsqrt_diff,
      show (1 / 2) * (Real.exp (-b) * Real.exp (-x)) = Real.exp (-b) / (2 * Real.exp x) by
        rw [Real.exp_neg x]; field_simp]
    exact div_le_div₀ (sub_pos.mpr hab_lt).le hba_low hsum_pos hden_le
  have hcubic : (δ ^ 3 / 27) * x ^ 3 ≤ Real.exp (δ * x) := by
    set y : ℝ := δ * x
    have h1 : (y / 3 + 1) ^ 3 ≤ Real.exp y :=
      (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (y / 3)) 3).trans_eq
        (by rw [← Real.exp_natCast_mul]; congr 1; ring)
    have hy : 0 ≤ y := by positivity
    exact (by linarith [sq_nonneg y, show (y / 3 + 1) ^ 3 - (δ ^ 3 / 27) * x ^ 3 =
      y ^ 2 / 3 + y + 1 by simp only [y]; ring] : _ ≤ (y / 3 + 1) ^ 3).trans h1
  have hquad_le : x ^ 2 + x ≤ Real.exp (δ * x) + 2 * M ^ 2 := by
    have hM1 : 1 ≤ M := le_max_left _ _
    rcases le_or_gt x M with hxM | hxM
    · linarith [pow_le_pow_left₀ hx_pos.le hxM 2, Real.exp_pos (δ * x), show M ≤ M ^ 2 by nlinarith]
    · have hx1 : 1 < x := hM1.trans_lt hxM
      have h2_lt : 2 ≤ (δ ^ 3 / 27) * x := by
        have := mul_lt_mul_of_pos_left ((le_max_right _ _).trans_lt hxM)
          (by positivity : 0 < δ ^ 3 / 27)
        linarith [show (δ ^ 3 / 27) * (54 / δ ^ 3) = 2 by field_simp [hδ.ne']; norm_num]
      have hx3 : 2 * x ^ 2 ≤ (δ ^ 3 / 27) * x ^ 3 := by
        linarith [mul_le_mul_of_nonneg_right h2_lt (sq_nonneg x),
          show (δ ^ 3 / 27) * x * x ^ 2 = (δ ^ 3 / 27) * x ^ 3 by ring]
      linarith [sq_nonneg M, show x ^ 2 + x ≤ 2 * x ^ 2 by nlinarith]
  have hexp_le :
      Real.exp (-2 * M ^ 2) * Real.exp (-Real.exp (δ * x)) ≤ Real.exp (-(x ^ 2 + x)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  rw [mul_assoc]; exact (mul_le_mul_of_nonneg_left hexp_le (by norm_num)).trans hgap_x

/-- The root-logarithmic sequence $\lambda_n = \sqrt{\log(n + 3)}$ satisfies Bayart's condition. -/
theorem satisfiesBayartCondition_sqrt_log_add_three :
    SatisfiesBayartCondition (fun n : ℕ ↦ Real.sqrt (Real.log (n + 3))) :=
  satisfiesLandauCondition_sqrt_log_add_three.satisfiesBayartCondition
    isAdmissibleFreqSeq_sqrt_log_add_three

/-- For $\lambda_n = \sqrt{\log(n + 3)}$, $\sigma_a(\lambda, \mathbf{1}) = +\infty$. -/
theorem genAbscissaAbs_sqrt_log_add_three_one :
    genAbscissaAbs (fun n : ℕ ↦ Real.sqrt (Real.log (n + 3))) 1 = ⊤ := by
  rw [genAbscissaAbs_def, sInf_eq_top]
  rintro _ ⟨σ, hσ, rfl⟩; exfalso
  let B : ℝ := max σ 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right σ 1)
  let N₀ : ℕ := Nat.ceil (Real.exp (B ^ 2))
  have hshift : Summable (fun k : ℕ ↦
      Real.exp (-Real.sqrt (Real.log (((k + N₀ : ℕ) : ℝ) + 3)) * σ)) := by
    simpa [Pi.one_apply, norm_one, one_mul, Complex.ofReal_re] using
      (summable_nat_add_iff N₀).mpr (genDirichletAbsConverges_iff.mp hσ)
  refine Real.not_summable_natCast_inv ((summable_nat_add_iff (N₀ + 3)).mp
    (hshift.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_))
  set m : ℝ := ((k + N₀ : ℕ) : ℝ) + 3
  have hm_ge_exp : Real.exp (B ^ 2) ≤ m :=
    (Nat.le_ceil _).trans (by simp only [m]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
  have hm_pos : 0 < m := (Real.exp_pos _).trans_le hm_ge_exp
  have hlog_ge : B ^ 2 ≤ Real.log m :=
    Real.log_exp (B ^ 2) ▸ Real.log_le_log (Real.exp_pos _) hm_ge_exp
  have hB_le_sqrt : B ≤ Real.sqrt (Real.log m) := Real.sqrt_sq hB.le ▸ Real.sqrt_le_sqrt hlog_ge
  have hprod_le : Real.sqrt (Real.log m) * σ ≤ Real.log m :=
    (mul_le_mul_of_nonneg_left (le_max_left σ 1) (Real.sqrt_nonneg _)).trans
      ((mul_le_mul_of_nonneg_left hB_le_sqrt (Real.sqrt_nonneg _)).trans_eq
        (Real.mul_self_sqrt ((sq_nonneg B).trans hlog_ge)))
  rw [show (((k + (N₀ + 3) : ℕ) : ℝ))⁻¹ = Real.exp (-Real.log m) by
    rw [Real.exp_neg, Real.exp_log hm_pos]; congr 1; simp only [m]; push_cast; ring]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **Strict separation of Landau and Bohr conditions.**
The sequence $\lambda_n = \sqrt{\log(n + 3)}$ does not satisfy Bohr's condition. -/
theorem not_satisfiesBohrCondition_sqrt_log_add_three :
    ¬ SatisfiesBohrCondition (fun n : ℕ ↦ Real.sqrt (Real.log (n + 3))) := by
  rintro ⟨c₁, c₂, hbohr⟩
  have habs : GenDirichletAbsConverges (fun n : ℕ ↦ Real.sqrt (Real.log (n + 3))) 1
      ((c₂ + 1 : ℝ) : ℂ) := by
    rw [genDirichletAbsConverges_iff]
    refine (hbohr.summable_exp_neg_mul isAdmissibleFreqSeq_sqrt_log_add_three
      (B := c₂ + 1) (by linarith)).congr fun n ↦ ?_
    simp only [Pi.one_apply, norm_one, one_mul, Complex.ofReal_re]; congr 1; ring
  have hle := habs.genAbscissaAbs_le
  rw [genAbscissaAbs_sqrt_log_add_three_one, top_le_iff] at hle
  exact EReal.coe_ne_top _ hle

end PaperLib.Beurling

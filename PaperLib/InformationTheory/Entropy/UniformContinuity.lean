module

public import PaperLib.InformationTheory.ChannelCapacity.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# $\ell_1$ Uniform Continuity of Discrete Shannon Entropy

Modulus of continuity $\phi_M(t) = t \log(M / t)$ and its right-continuous inverse on
$[0, \phi_M(1/2)]$, scalar oscillation of $x \mapsto -x \log x$ on $[0, 1]$, pushforward $\ell_1$
contraction for discrete probability mass functions, the Cover–Thomas $\ell_1$ uniform continuity
bound $|H_{\mathbb{R}}(p) - H_{\mathbb{R}}(q)| \le d_1(p, q) \log(|X| / d_1(p, q))$ for
$d_1(p, q) \le 1/2$ on `PMF X` and probability measures, $\varepsilon$-$\delta$ continuity, and
concrete `Bool` sharpness benchmarks showing strict positivity for $0 < d_1(p, q) \le 1/2$ and
failure of the $\phi_{|X|}$ upper bound once $d_1(p, q) > 1/2$.

## Main declarations

- `entropyModulus`, `entropyModulus_def`, `entropyModulus_zero`,
  `entropyModulus_eq_mul_log_add_negMulLog`, `entropyModulus_nonneg`, `entropyModulus_pos`,
  `continuousOn_entropyModulus`, `strictMonoOn_entropyModulus_Icc_div_exp`,
  `strictMonoOn_entropyModulus_Icc_half`, `strictMonoOn_entropyModulus_Icc_quarter`,
  `entropyModulus_mono_left`.
- `entropyModulusInv`, `entropyModulusInv_def`, `entropyModulusInv_zero`,
  `entropyModulusInv_mem_Icc`, `entropyModulus_entropyModulusInv`,
  `entropyModulusInv_entropyModulus`, `entropyModulusInv_pos`, `strictMonoOn_entropyModulusInv`,
  `le_entropyModulusInv_iff`.
- `abs_negMulLog_sub_le`, `pmfL1Dist_map_le`.
- `abs_pmfShannonEntropyReal_sub_le`, `abs_pmfShannonEntropyReal_sub_le_mul_log`,
  `abs_pmfShannonEntropyReal_sub_le_of_le_half`, `abs_pmfShannonEntropyReal_sub_le_of_le_quarter`,
  `abs_shannonEntropyReal_sub_le`, `exists_pos_forall_abs_pmfShannonEntropyReal_sub_lt`.
- `abs_pmfShannonEntropyReal_sub_self_eq_entropyModulus`, `exists_pmf_bool_abs_entropy_sub_pos`,
  `exists_pmf_bool_entropyModulus_lt_abs_sub`.

## References

* Dilip Arumugam, Benjamin Van Roy, *The Value of Information When Deciding What to Learn*,
  arXiv:2110.13973 (2021) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open MeasureTheory ProbabilityTheory Set

namespace InformationTheory

/-! ### 1. Entropy modulus $\phi_M(t) = t \log(M / t)$ and its inverse on $[0, 1/2]$ -/

section EntropyModulus

/-- Entropy continuity modulus $\phi_M(t) = t \log(M / t)$ associated with alphabet scale $M$ at
$\ell_1$ perturbation radius $t$, obeying $\phi_M(0) = 0$ under real division and logarithm
conventions. -/
def entropyModulus (M t : ℝ) : ℝ := t * Real.log (M / t)

/-- Definitional unfolding of `entropyModulus`. -/
lemma entropyModulus_def (M t : ℝ) : entropyModulus M t = t * Real.log (M / t) := by rfl

/-- At perturbation radius $t = 0$, the entropy modulus vanishes: $\phi_M(0) = 0$. -/
@[simp, grind =] theorem entropyModulus_zero (M : ℝ) : entropyModulus M 0 = 0 := by
  simp [entropyModulus_def]

/-- For $M > 0$ and $t \ge 0$, $\phi_M(t) = t \log M + \eta(t)$ where $\eta(t) = -t \log t$. -/
theorem entropyModulus_eq_mul_log_add_negMulLog {M t : ℝ} (hM : 0 < M) (ht : 0 ≤ t) :
    entropyModulus M t = t * Real.log M + Real.negMulLog t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [entropyModulus_def, Real.log_div hM.ne' ht_pos.ne', Real.negMulLog_def]; ring

/-- For $0 \le t \le M$, the entropy modulus is nonnegative: $0 \le \phi_M(t)$. -/
theorem entropyModulus_nonneg {M t : ℝ} (ht0 : 0 ≤ t) (htM : t ≤ M) : 0 ≤ entropyModulus M t := by
  rcases eq_or_lt_of_le ht0 with rfl | ht_pos
  · simp
  · rw [entropyModulus_def]
    exact mul_nonneg ht_pos.le (Real.log_nonneg ((one_le_div ht_pos).mpr htM))

/-- For $0 < t < M$, the entropy modulus is strictly positive: $0 < \phi_M(t)$. -/
theorem entropyModulus_pos {M t : ℝ} (ht0 : 0 < t) (htM : t < M) : 0 < entropyModulus M t := by
  rw [entropyModulus_def]; exact mul_pos ht0 (Real.log_pos ((one_lt_div ht0).mpr htM))

/-- For $M > 0$, `entropyModulus M` is continuous on $[0, \infty)$. -/
theorem continuousOn_entropyModulus {M : ℝ} (hM : 0 < M) :
    ContinuousOn (entropyModulus M) (Set.Ici 0) :=
  (show Continuous fun t : ℝ ↦ t * Real.log M + Real.negMulLog t by fun_prop).continuousOn.congr
    fun _ ht ↦ entropyModulus_eq_mul_log_add_negMulLog hM ht

/-- For $M > 0$, `entropyModulus M` is strictly increasing on $[0, M / e]$. -/
theorem strictMonoOn_entropyModulus_Icc_div_exp {M : ℝ} (hM : 0 < M) :
    StrictMonoOn (entropyModulus M) (Set.Icc 0 (M / Real.exp 1)) := by
  let g : ℝ → ℝ := fun t ↦ t * Real.log M + Real.negMulLog t
  have hg_cont : Continuous g := by dsimp [g]; fun_prop
  refine (strictMonoOn_of_deriv_pos (convex_Icc _ _) hg_cont.continuousOn fun t ht ↦ ?_).congr
    fun t ht ↦ (entropyModulus_eq_mul_log_add_negMulLog hM ht.1).symm
  rw [interior_Icc] at ht
  have hderiv : HasDerivAt g (1 * Real.log M + (-Real.log t - 1)) t :=
    ((hasDerivAt_id t).mul_const (Real.log M)).add (Real.hasDerivAt_negMulLog ht.1.ne')
  rw [hderiv.deriv]
  have hlt_mul : t * Real.exp 1 < M := (lt_div_iff₀ (Real.exp_pos 1)).mp ht.2
  have hexp_lt : Real.exp 1 < M / t := (lt_div_iff₀ ht.1).mpr (by linarith)
  have hlog_gt : 1 < Real.log (M / t) := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hexp_lt; rwa [Real.log_exp] at h1
  rw [Real.log_div hM.ne' ht.1.ne'] at hlog_gt; linarith

/-- For $M \ge 2$, `entropyModulus M` is strictly increasing on $[0, 1/2]$. -/
theorem strictMonoOn_entropyModulus_Icc_half {M : ℝ} (hM : 2 ≤ M) :
    StrictMonoOn (entropyModulus M) (Set.Icc 0 (1 / 2)) := by
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
  exact (strictMonoOn_entropyModulus_Icc_div_exp (by linarith)).mono
    (Set.Icc_subset_Icc_right ((le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith)))

/-- For $M \ge 1$, `entropyModulus M` is strictly increasing on $[0, 1/4]$. -/
theorem strictMonoOn_entropyModulus_Icc_quarter {M : ℝ} (hM : 1 ≤ M) :
    StrictMonoOn (entropyModulus M) (Set.Icc 0 (1 / 4)) := by
  have hexp : Real.exp 1 < 3 := Real.exp_one_lt_three
  exact (strictMonoOn_entropyModulus_Icc_div_exp (by linarith)).mono
    (Set.Icc_subset_Icc_right ((le_div_iff₀ (Real.exp_pos 1)).mpr (by linarith)))

/-- Monotonicity of `entropyModulus M t` in the alphabet scale $M > 0$ for fixed $t \ge 0$. -/
theorem entropyModulus_mono_left {M₁ M₂ t : ℝ} (hM₁ : 0 < M₁) (hM : M₁ ≤ M₂) (ht : 0 ≤ t) :
    entropyModulus M₁ t ≤ entropyModulus M₂ t := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · simp
  · rw [entropyModulus_def, entropyModulus_def]
    exact mul_le_mul_of_nonneg_left
      (Real.log_le_log (div_pos hM₁ ht_pos) (div_le_div_of_nonneg_right hM ht_pos.le)) ht_pos.le

/-- Inverse modulus $\phi_M^{-1}(y) = \inf\{t \in [0, 1/2] : y \le \phi_M(t)\}$ for $M \ge 2$. -/
def entropyModulusInv (M y : ℝ) : ℝ := sInf {t ∈ Set.Icc (0 : ℝ) (1 / 2) | y ≤ entropyModulus M t}

/-- Definitional unfolding of `entropyModulusInv`. -/
lemma entropyModulusInv_def (M y : ℝ) :
    entropyModulusInv M y = sInf {t ∈ Set.Icc (0 : ℝ) (1 / 2) | y ≤ entropyModulus M t} := by rfl

/-- Left-inverse identity $\phi_M^{-1}(\phi_M(t)) = t$ for $M \ge 2$ and $t \in [0, 1/2]$. -/
theorem entropyModulusInv_entropyModulus {M t : ℝ} (hM : 2 ≤ M) (ht : t ∈ Set.Icc 0 (1 / 2)) :
    entropyModulusInv M (entropyModulus M t) = t := by
  rw [entropyModulusInv_def]
  have hset : {u ∈ Set.Icc (0 : ℝ) (1 / 2) | entropyModulus M t ≤ entropyModulus M u} =
      Set.Icc t (1 / 2) := by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_Icc]
    refine ⟨fun ⟨hu, hle⟩ ↦ ⟨((strictMonoOn_entropyModulus_Icc_half hM).le_iff_le ht hu).mp hle,
      hu.2⟩, fun ⟨htu, hu2⟩ ↦ ?_⟩
    have hu_mem : u ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨ht.1.trans htu, hu2⟩
    exact ⟨hu_mem, (strictMonoOn_entropyModulus_Icc_half hM).monotoneOn ht hu_mem htu⟩
  rw [hset, csInf_Icc ht.2]

private lemma exists_mem_Icc_entropyModulus_eq {M y : ℝ} (hM : 2 ≤ M) (hy0 : 0 ≤ y)
    (hy1 : y ≤ entropyModulus M (1 / 2)) : ∃ t ∈ Icc (0 : ℝ) (1 / 2), entropyModulus M t = y :=
  intermediate_value_Icc (by norm_num)
    ((continuousOn_entropyModulus (by linarith)).mono Set.Icc_subset_Ici_self)
    (by rw [entropyModulus_zero, Set.mem_Icc]; exact ⟨hy0, hy1⟩)

/-- At $y = 0$, the inverse modulus vanishes: $\phi_M^{-1}(0) = 0$ for $M \ge 2$. -/
@[simp, grind =] theorem entropyModulusInv_zero {M : ℝ} (hM : 2 ≤ M) :
    entropyModulusInv M 0 = 0 := by
  simpa using entropyModulusInv_entropyModulus hM (t := 0) ⟨le_rfl, by norm_num⟩

/-- For $M \ge 2$ and $y \in [0, \phi_M(1/2)]$, `entropyModulusInv M y` lies in $[0, 1/2]$. -/
theorem entropyModulusInv_mem_Icc {M y : ℝ} (hM : 2 ≤ M) (hy0 : 0 ≤ y)
    (hy1 : y ≤ entropyModulus M (1 / 2)) : entropyModulusInv M y ∈ Set.Icc 0 (1 / 2) := by
  obtain ⟨t, ht, rfl⟩ := exists_mem_Icc_entropyModulus_eq hM hy0 hy1
  rwa [entropyModulusInv_entropyModulus hM ht]

/-- Right-inverse identity $\phi_M(\phi_M^{-1}(y)) = y$ for $M \ge 2$ and
$y \in [0, \phi_M(1/2)]$. -/
theorem entropyModulus_entropyModulusInv {M y : ℝ} (hM : 2 ≤ M) (hy0 : 0 ≤ y)
    (hy1 : y ≤ entropyModulus M (1 / 2)) : entropyModulus M (entropyModulusInv M y) = y := by
  obtain ⟨t, ht, rfl⟩ := exists_mem_Icc_entropyModulus_eq hM hy0 hy1
  rw [entropyModulusInv_entropyModulus hM ht]

/-- Strict positivity $\phi_M^{-1}(y) > 0$ for $M \ge 2$ and $0 < y \le \phi_M(1/2)$. -/
theorem entropyModulusInv_pos {M y : ℝ} (hM : 2 ≤ M) (hy0 : 0 < y)
    (hy1 : y ≤ entropyModulus M (1 / 2)) : 0 < entropyModulusInv M y := by
  refine lt_of_le_of_ne (entropyModulusInv_mem_Icc hM hy0.le hy1).1 fun h0 ↦ ?_
  have heq := entropyModulus_entropyModulusInv hM hy0.le hy1
  rw [← h0, entropyModulus_zero] at heq; linarith

/-- For $M \ge 2$, `entropyModulusInv M` is strictly increasing on $[0, \phi_M(1/2)]$. -/
theorem strictMonoOn_entropyModulusInv {M : ℝ} (hM : 2 ≤ M) :
    StrictMonoOn (entropyModulusInv M) (Set.Icc 0 (entropyModulus M (1 / 2))) := by
  intro y₁ hy₁ y₂ hy₂ hlt; by_contra! hle
  have hmono := (strictMonoOn_entropyModulus_Icc_half hM).monotoneOn
    (entropyModulusInv_mem_Icc hM hy₂.1 hy₂.2) (entropyModulusInv_mem_Icc hM hy₁.1 hy₁.2) hle
  rw [entropyModulus_entropyModulusInv hM hy₂.1 hy₂.2,
    entropyModulus_entropyModulusInv hM hy₁.1 hy₁.2] at hmono; linarith

/-- Order-inversion equivalence $y \le \phi_M(t) \iff \phi_M^{-1}(y) \le t$ for $M \ge 2$,
$t \in [0, 1/2]$, and $y \in [0, \phi_M(1/2)]$. -/
theorem le_entropyModulusInv_iff {M t y : ℝ} (hM : 2 ≤ M) (ht : t ∈ Set.Icc 0 (1 / 2))
    (hy0 : 0 ≤ y) (hy1 : y ≤ entropyModulus M (1 / 2)) :
    y ≤ entropyModulus M t ↔ entropyModulusInv M y ≤ t := by
  conv_lhs => rw [← entropyModulus_entropyModulusInv hM hy0 hy1]
  exact (strictMonoOn_entropyModulus_Icc_half hM).le_iff_le
    (entropyModulusInv_mem_Icc hM hy0 hy1) ht
end EntropyModulus

/-! ### 2. Scalar `negMulLog` oscillation bound and $\ell_1$ pushforward contraction -/

section ScalarAndContraction
variable {X Y : Type*}

private lemma negMulLog_add_sub_anti {x y r : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hr : 0 < r) :
    Real.negMulLog (y + r) - Real.negMulLog y ≤ Real.negMulLog (x + r) - Real.negMulLog x := by
  let s : ℝ := y - x + r; have hs : 0 < s := by dsimp [s]; linarith
  let u : ℝ := (y - x) / s; let v : ℝ := r / s
  have hu0 : 0 ≤ u := div_nonneg (sub_nonneg.mpr hxy) hs.le
  have hv0 : 0 ≤ v := div_nonneg hr.le hs.le
  have huv : u + v = 1 := by dsimp [u, v, s]; rw [← add_div, div_self hs.ne']
  have hcomb1 : u * x + v * (y + r) = x + r := by dsimp [u, v, s]; field_simp; ring
  have hcomb2 : v * x + u * (y + r) = y := by dsimp [u, v, s]; field_simp; ring
  have hyr : (y + r : ℝ) ∈ Set.Ici 0 := by change 0 ≤ y + r; linarith
  have h1 := Real.concaveOn_negMulLog.2 hx hyr hu0 hv0 huv
  have h2 := Real.concaveOn_negMulLog.2 hx hyr hv0 hu0 (by linarith)
  simp only [smul_eq_mul] at h1 h2; rw [hcomb1] at h1; rw [hcomb2] at h2
  have hsum : (u + v) * Real.negMulLog x + (v + u) * Real.negMulLog (y + r) ≤
      Real.negMulLog (x + r) + Real.negMulLog y := by linarith
  rw [huv, add_comm v u, huv, one_mul, one_mul] at hsum; linarith

private lemma negMulLog_one_sub_le_negMulLog {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1 / 2) :
    Real.negMulLog (1 - r) ≤ Real.negMulLog r := by
  have h1r : 0 < 1 - r := by linarith
  let u : ℝ := r / (1 - r); let v : ℝ := (1 - 2 * r) / (1 - r)
  have hu0 : 0 ≤ u := div_nonneg hr0.le h1r.le
  have hv0 : 0 ≤ v := div_nonneg (by linarith) h1r.le
  have huv : u + v = 1 := by
    dsimp [u, v]; rw [← add_div, show r + (1 - 2 * r) = 1 - r by ring, div_self h1r.ne']
  have hcomb : u * r + v * 1 = 1 - r := by dsimp [u, v]; field_simp; ring
  have hconc := strictConcaveOn_log_Ioi.concaveOn.2 (show r ∈ Set.Ioi (0 : ℝ) from hr0)
    (show (1 : ℝ) ∈ Set.Ioi (0 : ℝ) by norm_num) hu0 hv0 huv
  simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconc; rw [hcomb] at hconc
  have hmul : r * Real.log r ≤ (1 - r) * Real.log (1 - r) := by
    have hle := mul_le_mul_of_nonneg_left hconc h1r.le
    have hlhs : (1 - r) * (u * Real.log r) = r * Real.log r := by dsimp [u]; field_simp
    linarith
  simp only [Real.negMulLog_def]; linarith

private lemma abs_negMulLog_add_sub_le {a r : ℝ} (ha0 : 0 ≤ a) (har1 : a + r ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1 / 2) : |Real.negMulLog (a + r) - Real.negMulLog a| ≤ Real.negMulLog r := by
  rcases eq_or_lt_of_le hr0 with rfl | hr_pos
  · simp
  · refine abs_le.mpr ⟨?_, by simpa using negMulLog_add_sub_anti le_rfl ha0 hr_pos⟩
    have h1 := negMulLog_add_sub_anti ha0 (show a ≤ 1 - r by linarith) hr_pos
    rw [sub_add_cancel, Real.negMulLog_one, zero_sub] at h1
    linarith [negMulLog_one_sub_le_negMulLog hr_pos hr1]

/-- **Scalar oscillation bound for `Real.negMulLog`**: for $a, b \in [0, 1]$ with
$|a - b| \le 1/2$, one has $|\eta(a) - \eta(b)| \le \eta(|a - b|)$ where $\eta(x) = -x \log x$. -/
theorem abs_negMulLog_sub_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hab : |a - b| ≤ 1 / 2) :
    |Real.negMulLog a - Real.negMulLog b| ≤ Real.negMulLog |a - b| := by
  rcases le_total a b with hle | hle
  · have hr0 : 0 ≤ b - a := sub_nonneg.mpr hle
    have hab_eq : |a - b| = b - a := by rw [abs_sub_comm, abs_of_nonneg hr0]
    have h := abs_negMulLog_add_sub_le ha0 (r := b - a) (by linarith) hr0 (hab_eq ▸ hab)
    rwa [add_sub_cancel, abs_sub_comm, ← hab_eq] at h
  · have hr0 : 0 ≤ a - b := sub_nonneg.mpr hle
    have hab_eq : |a - b| = a - b := abs_of_nonneg hr0
    have h := abs_negMulLog_add_sub_le hb0 (r := a - b) (by linarith) hr0 (hab_eq ▸ hab)
    rwa [add_sub_cancel, ← hab_eq] at h

/-- **Data-processing $\ell_1$ contraction under deterministic pushforward**: for any finite types
`X` and `Y`, probability mass functions `p, q : PMF X`, and map `f : X → Y`,
`pmfL1Dist (p.map f) (q.map f) ≤ pmfL1Dist p q`. -/
theorem pmfL1Dist_map_le [Fintype X] [Fintype Y] (p q : PMF X) (f : X → Y) :
    pmfL1Dist (p.map f) (q.map f) ≤ pmfL1Dist p q := by
  classical
  have hmap : ∀ (r : PMF X) (y : Y),
      (r.map f y).toReal = ∑ x : X, if y = f x then (r x).toReal else 0 := fun r y ↦ by
    rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun x _ ↦ by
      split_ifs <;> [exact r.apply_ne_top x; exact ENNReal.zero_ne_top]]
    exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [pmfL1Dist_def, pmfL1Dist_def]
  calc ∑ y : Y, |(p.map f y).toReal - (q.map f y).toReal|
      = ∑ y : Y, |∑ x : X, if y = f x then (p x).toReal - (q x).toReal else 0| := by
          refine Finset.sum_congr rfl fun y _ ↦ ?_
          rw [hmap p y, hmap q y, ← Finset.sum_sub_distrib]; congr 1
          exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> ring
    _ ≤ ∑ y : Y, ∑ x : X, if y = f x then |(p x).toReal - (q x).toReal| else 0 :=
          Finset.sum_le_sum fun y _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans_eq
            (Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp)
    _ = ∑ x : X, ∑ y : Y, if y = f x then |(p x).toReal - (q x).toReal| else 0 := Finset.sum_comm
    _ = ∑ x : X, |(p x).toReal - (q x).toReal| := by simp

end ScalarAndContraction

/-! ### 3. $\ell_1$ uniform continuity of discrete Shannon entropy and `Bool` sharpness -/

section UniformContinuityAndSharpness
variable {X : Type*}

/-- **Cover–Thomas $\ell_1$ uniform continuity bound for `pmfShannonEntropyReal`**: on any finite
alphabet `X`, if `p, q : PMF X` satisfy $d_1(p, q) \le 1/2$, then
$|H_{\mathbb{R}}(p) - H_{\mathbb{R}}(q)| \le \phi_{|X|}(d_1(p, q))$. -/
theorem abs_pmfShannonEntropyReal_sub_le [Fintype X] (p q : PMF X) (h : pmfL1Dist p q ≤ 1 / 2) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
      entropyModulus (Fintype.card X) (pmfL1Dist p q) := by
  have _ : Nonempty X := p.support_nonempty.nonempty
  have hcard_pos : 0 < (Fintype.card X : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set Δ : ℝ := pmfL1Dist p q
  rcases eq_or_lt_of_le (pmfL1Dist_nonneg p q) with h0 | hpos
  · have hpq : p = q := pmfL1Dist_eq_zero_iff.mp h0.symm
    subst hpq; simp [Δ]
  · let d : X → ℝ := fun x ↦ |(p x).toReal - (q x).toReal|
    have hd_nn : ∀ x : X, 0 ≤ d x := fun x ↦ abs_nonneg _
    have hd_sum : ∑ x : X, d x = Δ := rfl
    have hd_le_half : ∀ x : X, d x ≤ 1 / 2 := fun x ↦
      (Finset.single_le_sum (fun x' _ ↦ hd_nn x') (Finset.mem_univ x)).trans (hd_sum ▸ h)
    have hterm : ∀ x : X,
        |Real.negMulLog (p x).toReal - Real.negMulLog (q x).toReal| ≤ Real.negMulLog (d x) :=
      fun x ↦ abs_negMulLog_sub_le ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (p.coe_le_one x)) ENNReal.toReal_nonneg
        (ENNReal.toReal_mono ENNReal.one_ne_top (q.coe_le_one x)) (hd_le_half x)
    have hw_sum : ∑ x : X, d x / Δ = 1 := by rw [← Finset.sum_div, hd_sum, div_self hpos.ne']
    let w : PMF X := PMF.ofFintype (fun x ↦ ENNReal.ofReal (d x / Δ)) (by
      rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ div_nonneg (hd_nn x) hpos.le, hw_sum,
        ENNReal.ofReal_one])
    have hw_toReal : ∀ x : X, (w x).toReal = d x / Δ := fun x ↦ by
      rw [PMF.ofFintype_apply, ENNReal.toReal_ofReal (div_nonneg (hd_nn x) hpos.le)]
    have hw_sum_tr : ∑ x : X, (w x).toReal = 1 := by simp_rw [hw_toReal]; exact hw_sum
    have hsum_d : ∑ x : X, Real.negMulLog (d x) =
        Real.negMulLog Δ + Δ * pmfShannonEntropyReal w := by
      have hdecomp : ∀ x : X, Real.negMulLog (d x) =
          (w x).toReal * Real.negMulLog Δ + Δ * Real.negMulLog (w x).toReal := fun x ↦ by
        rw [show d x = Δ * (w x).toReal by rw [hw_toReal x, mul_div_cancel₀ _ hpos.ne'],
          Real.negMulLog_mul]
      simp_rw [hdecomp, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum_tr, one_mul,
        ← Finset.mul_sum, ← pmfShannonEntropyReal_def]
    calc |pmfShannonEntropyReal p - pmfShannonEntropyReal q|
        = |∑ x : X, (Real.negMulLog (p x).toReal - Real.negMulLog (q x).toReal)| := by
            rw [pmfShannonEntropyReal_def, pmfShannonEntropyReal_def, Finset.sum_sub_distrib]
      _ ≤ ∑ x : X, |Real.negMulLog (p x).toReal - Real.negMulLog (q x).toReal| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : X, Real.negMulLog (d x) := Finset.sum_le_sum fun x _ ↦ hterm x
      _ = Real.negMulLog Δ + Δ * pmfShannonEntropyReal w := hsum_d
      _ ≤ Real.negMulLog Δ + Δ * Real.log (Fintype.card X) :=
            add_le_add_right
              (mul_le_mul_of_nonneg_left (pmfShannonEntropyReal_le_log_card w) hpos.le) _
      _ = entropyModulus (Fintype.card X) Δ := by
            rw [entropyModulus_eq_mul_log_add_negMulLog hcard_pos hpos.le, add_comm]

/-- Explicit $t \log(|X| / t)$ form of the Cover–Thomas $\ell_1$ uniform continuity bound on
`PMF X` for $d_1(p, q) \le 1/2$. -/
theorem abs_pmfShannonEntropyReal_sub_le_mul_log [Fintype X] (p q : PMF X)
    (h : pmfL1Dist p q ≤ 1 / 2) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤
      pmfL1Dist p q * Real.log ((Fintype.card X : ℝ) / pmfL1Dist p q) :=
  entropyModulus_def (Fintype.card X : ℝ) (pmfL1Dist p q) ▸
    abs_pmfShannonEntropyReal_sub_le p q h

/-- Monotone-radius $\ell_1$ entropy bound when $|X| \ge 2$: if $d_1(p, q) \le \delta \le 1/2$,
then $|H_{\mathbb{R}}(p) - H_{\mathbb{R}}(q)| \le \phi_{|X|}(\delta)$. -/
theorem abs_pmfShannonEntropyReal_sub_le_of_le_half [Fintype X] (hcard : 2 ≤ Fintype.card X)
    (p q : PMF X) {δ : ℝ} (hδ : pmfL1Dist p q ≤ δ) (hδ_half : δ ≤ 1 / 2) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤ entropyModulus (Fintype.card X) δ := by
  have hM : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hcard
  have h0 : 0 ≤ pmfL1Dist p q := pmfL1Dist_nonneg p q
  exact (abs_pmfShannonEntropyReal_sub_le p q (hδ.trans hδ_half)).trans <|
    (strictMonoOn_entropyModulus_Icc_half hM).monotoneOn ⟨h0, hδ.trans hδ_half⟩
      ⟨h0.trans hδ, hδ_half⟩ hδ

/-- Unconditional monotone-radius $\ell_1$ entropy bound on any finite alphabet `X`: if
$d_1(p, q) \le \delta \le 1/4$, then
$|H_{\mathbb{R}}(p) - H_{\mathbb{R}}(q)| \le \phi_{|X|}(\delta)$. -/
theorem abs_pmfShannonEntropyReal_sub_le_of_le_quarter [Fintype X] (p q : PMF X) {δ : ℝ}
    (hδ : pmfL1Dist p q ≤ δ) (hδ_quarter : δ ≤ 1 / 4) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal q| ≤ entropyModulus (Fintype.card X) δ := by
  have _ : Nonempty X := p.support_nonempty.nonempty
  have hM : (1 : ℝ) ≤ Fintype.card X := Nat.one_le_cast.mpr Fintype.card_pos
  have h0 : 0 ≤ pmfL1Dist p q := pmfL1Dist_nonneg p q
  exact (abs_pmfShannonEntropyReal_sub_le p q (hδ.trans (by linarith))).trans <|
    (strictMonoOn_entropyModulus_Icc_quarter hM).monotoneOn ⟨h0, hδ.trans hδ_quarter⟩
      ⟨h0.trans hδ, hδ_quarter⟩ hδ

/-- **Cover–Thomas $\ell_1$ uniform continuity bound for `shannonEntropyReal`** on probability
measures over a finite measurable singleton space `X` when
$\sum_{x \in X} |\mu(\{x\}) - \nu(\{x\})| \le 1/2$. -/
theorem abs_shannonEntropyReal_sub_le [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
    (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (h : ∑ x : X, |μ.real {x} - ν.real {x}| ≤ 1 / 2) :
    |shannonEntropyReal μ - shannonEntropyReal ν| ≤
      (∑ x : X, |μ.real {x} - ν.real {x}|) *
        Real.log ((Fintype.card X : ℝ) / ∑ x : X, |μ.real {x} - ν.real {x}|) := by
  have hdist : pmfL1Dist μ.toPMF ν.toPMF = ∑ x : X, |μ.real {x} - ν.real {x}| := by
    rw [pmfL1Dist_def]; exact Finset.sum_congr rfl fun x _ ↦ by
      rw [Measure.toPMF_apply, Measure.toPMF_apply, measureReal_def, measureReal_def]
  rw [← μ.toPMF_toMeasure, ← ν.toPMF_toMeasure, shannonEntropyReal_toMeasure,
    shannonEntropyReal_toMeasure, μ.toPMF_toMeasure, ν.toPMF_toMeasure, ← hdist]
  exact abs_pmfShannonEntropyReal_sub_le_mul_log μ.toPMF ν.toPMF (hdist.trans_le h)

/-- **$\varepsilon$-$\delta$ uniform continuity of `pmfShannonEntropyReal`** with respect to
`pmfL1Dist` on any finite type `X`, constructed via `entropyModulusInv` when $|X| \ge 2$. -/
theorem exists_pos_forall_abs_pmfShannonEntropyReal_sub_lt [Fintype X] {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ p q : PMF X,
      pmfL1Dist p q < δ → |pmfShannonEntropyReal p - pmfShannonEntropyReal q| < ε := by
  by_cases hcard : 2 ≤ Fintype.card X
  · have hM : (2 : ℝ) ≤ Fintype.card X := by exact_mod_cast hcard
    let y : ℝ := min (ε / 2) (entropyModulus (Fintype.card X) (1 / 2))
    have hy0 : 0 < y := lt_min (half_pos hε) (entropyModulus_pos (by norm_num) (by linarith))
    have hy1 : y ≤ entropyModulus (Fintype.card X) (1 / 2) := min_le_right _ _
    refine ⟨entropyModulusInv (Fintype.card X) y, entropyModulusInv_pos hM hy0 hy1,
      fun p q hpq ↦ ?_⟩
    have hbound := abs_pmfShannonEntropyReal_sub_le_of_le_half hcard p q hpq.le
      (entropyModulusInv_mem_Icc hM hy0.le hy1).2
    rw [entropyModulus_entropyModulusInv hM hy0.le hy1] at hbound
    exact hbound.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hε))
  · refine ⟨1, zero_lt_one, fun p q _ ↦ ?_⟩
    have hsub : Subsingleton X := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨x₀, _⟩ := p.support_nonempty
    have heq_pure : ∀ r : PMF X, r = PMF.pure x₀ := fun r ↦ by
      ext x; rw [Subsingleton.elim x x₀, PMF.pure_apply_self]
      have h1 := r.tsum_coe; rwa [tsum_fintype, Fintype.sum_subsingleton _ x₀] at h1
    rw [heq_pure p, heq_pure q, sub_self, abs_zero]; exact hε

/-- Diagonal equality benchmark: at $p = q$, both $|H_{\mathbb{R}}(p) - H_{\mathbb{R}}(p)|$ and
$\phi_{|X|}(d_1(p, p))$ vanish identically. -/
theorem abs_pmfShannonEntropyReal_sub_self_eq_entropyModulus [Fintype X] (p : PMF X) :
    |pmfShannonEntropyReal p - pmfShannonEntropyReal p| =
      entropyModulus (Fintype.card X) (pmfL1Dist p p) := by simp

private def bernoulliQuarterBool (wTrue wFalse : ℝ≥0) (hsum : wTrue + wFalse = 1) : PMF Bool :=
  PMF.ofFintype (fun b ↦ if b then (wTrue : ℝ≥0∞) else (wFalse : ℝ≥0∞)) (by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    rw [← ENNReal.coe_add, hsum, ENNReal.coe_one])

/-- Non-vacuous strict-positivity witness on `Bool` inside $0 < d_1(p, q) \le 1/2$ with
$0 < |H_{\mathbb{R}}(p) - H_{\mathbb{R}}(q)|$. -/
theorem exists_pmf_bool_abs_entropy_sub_pos :
    ∃ p q : PMF Bool, 0 < pmfL1Dist p q ∧ pmfL1Dist p q ≤ 1 / 2 ∧
      0 < |pmfShannonEntropyReal p - pmfShannonEntropyReal q| := by
  let p : PMF Bool := PMF.pure false
  let q : PMF Bool := bernoulliQuarterBool (1 / 4) (3 / 4) (by norm_num)
  have hdist : pmfL1Dist p q = 1 / 2 := by
    rw [pmfL1Dist_def, Fintype.sum_bool]
    simp only [p, q, bernoulliQuarterBool, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      PMF.ofFintype_apply, ENNReal.coe_toReal, ENNReal.toReal_zero, ENNReal.toReal_one]
    push_cast; norm_num
  have hq_pos : 0 < pmfShannonEntropyReal q := by
    refine lt_of_le_of_ne (pmfShannonEntropyReal_nonneg q) fun h0 ↦ ?_
    obtain ⟨a, ha⟩ := (pmfShannonEntropyReal_eq_zero_iff q).mp h0.symm
    cases a
    · have h1 : q true = 0 := by rw [ha]; simp [PMF.pure_apply]
      exact (by norm_num : (1 / 4 : ℝ≥0) ≠ 0) (ENNReal.coe_eq_zero.mp h1)
    · have h1 : q false = 0 := by rw [ha]; simp [PMF.pure_apply]
      exact (by norm_num : (3 / 4 : ℝ≥0) ≠ 0) (ENNReal.coe_eq_zero.mp h1)
  refine ⟨p, q, by linarith, by linarith, ?_⟩
  rw [pmfShannonEntropyReal_pure, zero_sub, abs_neg]; exact abs_pos.mpr hq_pos.ne'

/-- **Sharpness of the small-$\ell_1$-distance hypothesis**: on `Bool`, there exist $p, q$ with
$d_1(p, q) = 3/2 > 1/2$ and $\phi_{|X|}(d_1(p, q)) < |H_{\mathbb{R}}(p) - H_{\mathbb{R}}(q)|$. -/
theorem exists_pmf_bool_entropyModulus_lt_abs_sub :
    ∃ p q : PMF Bool, 1 / 2 < pmfL1Dist p q ∧
      entropyModulus (Fintype.card Bool) (pmfL1Dist p q) <
        |pmfShannonEntropyReal p - pmfShannonEntropyReal q| := by
  let p : PMF Bool := PMF.pure false
  let q : PMF Bool := bernoulliQuarterBool (3 / 4) (1 / 4) (by norm_num)
  have hdist : pmfL1Dist p q = 3 / 2 := by
    rw [pmfL1Dist_def, Fintype.sum_bool]
    simp only [p, q, bernoulliQuarterBool, PMF.pure_apply, Bool.true_eq_false, ↓reduceIte,
      PMF.ofFintype_apply, ENNReal.coe_toReal, ENNReal.toReal_zero, ENNReal.toReal_one]
    push_cast; norm_num
  have hq_ent : pmfShannonEntropyReal q = (3 / 4) * Real.log (4 / 3) + (1 / 4) * Real.log 4 := by
    rw [pmfShannonEntropyReal_def, Fintype.sum_bool]
    simp only [q, bernoulliQuarterBool, PMF.ofFintype_apply, ↓reduceIte, Bool.false_eq_true,
      ENNReal.coe_toReal]
    have hc1 : (((3 / 4 : ℝ≥0) : ℝ)) = 3 / 4 := by push_cast; norm_num
    have hc2 : (((1 / 4 : ℝ≥0) : ℝ)) = 1 / 4 := by push_cast; norm_num
    rw [hc1, hc2]; simp only [Real.negMulLog_def]
    rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num,
      show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, Real.log_inv, Real.log_inv]; ring
  have hmod : entropyModulus (Fintype.card Bool) (pmfL1Dist p q) =
      (3 / 2) * Real.log (4 / 3) := by
    rw [hdist, Fintype.card_bool, Nat.cast_ofNat, entropyModulus_def,
      show (2 : ℝ) / (3 / 2) = 4 / 3 by norm_num]
  have hpow_lt : 3 * Real.log (4 / 3) < Real.log 4 := by
    rw [show (3 : ℝ) * Real.log (4 / 3) = ((3 : ℕ) : ℝ) * Real.log (4 / 3) by norm_num,
      ← Real.log_pow]
    exact Real.log_lt_log (by positivity) (by norm_num)
  have hlog43_pos : 0 < Real.log (4 / 3) := Real.log_pos (by norm_num)
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  refine ⟨p, q, by linarith, ?_⟩
  rw [hmod, pmfShannonEntropyReal_pure, zero_sub, abs_neg, hq_ent, abs_of_pos (by linarith)]
  linarith

end UniformContinuityAndSharpness

end InformationTheory

module

public import PaperLib.Probability.Concentration.DiscreteHardy.Defs

/-!
# Miclo's Discrete Hardy Characterization

This module establishes Miclo's two-sided comparison `C_μ ≤ Ĉ_H ≤ 4 C_μ` between the discrete
Muckenhoupt–Miclo constant `C_μ` and the optimal discrete Hardy constant `Ĉ_H` for any fully
supported probability measure `μ` on `ℕ` under standard Lean axioms, together with real-constant
and qualitative corollaries linking `C_μ` to both the discrete Hardy and birth–death Poincaré
inequalities.

## Main results

* `PaperLib.ProbabilityTheory.muckenhouptMicloConst_le_discreteHardyConst`: lower bound `C_μ ≤ Ĉ_H`
  via truncated inverse-atom test functions.
* `PaperLib.ProbabilityTheory.satisfiesDiscreteHardy_four_mul_toReal_muckenhouptMicloConst`:
  explicit real-constant discrete Hardy inequality with constant `4 C_μ` whenever `C_μ < ⊤`.
* `PaperLib.ProbabilityTheory.discreteHardyConst_le_four_mul_muckenhouptMicloConst`: upper bound
  `Ĉ_H ≤ 4 C_μ` in `[0, ∞]`.
* `PaperLib.ProbabilityTheory.satisfiesBirthDeathPoincare_eight_mul_toReal_muckenhouptMicloConst`,
  `PaperLib.ProbabilityTheory.birthDeathPoincareConst_le_eight_mul_muckenhouptMicloConst`:
  birth–death Poincaré upper bounds `8 C_μ`.
* `PaperLib.ProbabilityTheory.muckenhouptMicloConst_le_of_satisfiesDiscreteHardy`,
  `PaperLib.ProbabilityTheory.toReal_muckenhouptMicloConst_le_of_satisfiesDiscreteHardy`,
  `PaperLib.ProbabilityTheory.muckenhouptMicloConst_le_of_satisfiesBirthDeathPoincare`,
  `PaperLib.ProbabilityTheory.toReal_muckenhouptMicloConst_le_of_satisfiesBirthDeathPoincare`:
  upper bounds on `C_μ` from any discrete Hardy or birth–death Poincaré constant.
* `PaperLib.ProbabilityTheory.muckenhouptMicloConst_lt_top_iff_exists_satisfiesDiscreteHardy`,
  `PaperLib.ProbabilityTheory.muckenhouptMicloConst_lt_top_iff_exists_satisfiesBirthDeathPoincare`:
  qualitative equivalence between `C_μ < ⊤` and the discrete Hardy or birth–death Poincaré
  inequality.

## References

* S. G. Bobkov and F. Götze, *Discrete isoperimetric and Poincaré-type inequalities*, Probab.
  Theory Related Fields **114** (1999), 245--277, doi:10.1007/s004400050225.
* M. Sh. Braverman and V. D. Stepanov, *On the Discrete Hardy Inequality*, Bull. London Math.
  Soc. **26** (1994), 283--287, doi:10.1112/blms/26.3.283.
* M. Fukushima, Y. Oshima, and M. Takeda, *Dirichlet Forms and Symmetric Markov Processes*,
  2nd rev. and ext. ed., Walter de Gruyter, 2011, doi:10.1515/9783110218091.
* M. Keller, Y. Pinchover, and F. Pogorzelski, *An Improved Discrete Hardy Inequality*, Amer. Math.
  Monthly **125** (2018), 347--350, doi:10.1080/00029890.2018.1420995.
* S. P. Meyn and R. L. Tweedie, *Markov Chains and Stochastic Stability*, Springer, 1993,
  doi:10.1007/978-1-4471-3267-7.
* L. Miclo, *An example of application of discrete Hardy's inequalities*, Markov Process. Relat.
  Fields **5** (1999), 319--330.
* B. Muckenhoupt, *Hardy's inequality with weights*, Studia Math. **44** (1972), 31--38,
  doi:10.4064/sm-44-1-31-38.
* Bartłomiej Polaczyk, *$P$-log-Sobolev inequalities on $\mathbb{N}$*, arXiv:2309.01263 (2023)
  (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PaperLib.ProbabilityTheory

section MicloHelpers

private lemma measureReal_singleton_pos {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (k : ℕ) : 0 < μ.real {k} :=
  ENNReal.toReal_pos (hsupp k) (measure_ne_top μ {k})

private lemma measureReal_Ici_sub_succ {μ : Measure ℕ} [IsFiniteMeasure μ] (n : ℕ) :
    μ.real (Set.Ici n) - μ.real (Set.Ici (n + 1)) = μ.real {n} := by
  have hunion : Set.Ici n = {n} ∪ Set.Ici (n + 1) := by
    ext k; simp only [Set.mem_Ici, Set.mem_union, Set.mem_singleton_iff]; omega
  have hdisj : Disjoint ({n} : Set ℕ) (Set.Ici (n + 1)) := by
    rw [Set.disjoint_singleton_left]; simp
  rw [hunion, measureReal_union hdisj MeasurableSet.of_discrete]; ring

private lemma ennreal_tail_mul_inv_sum_eq_ofReal {μ : Measure ℕ} [IsFiniteMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) (k : ℕ) :
    μ (Set.Ici k) * ∑ l ∈ Finset.range k, (μ {l})⁻¹ =
      ENNReal.ofReal (μ.real (Set.Ici k) * ∑ l ∈ Finset.range k, (μ.real {l})⁻¹) := by
  have htail : μ (Set.Ici k) = ENNReal.ofReal (μ.real (Set.Ici k)) := by
    rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ (Set.Ici k))]
  have hsum : (∑ l ∈ Finset.range k, (μ {l})⁻¹) =
      ENNReal.ofReal (∑ l ∈ Finset.range k, (μ.real {l})⁻¹) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun l _ ↦ inv_nonneg.mpr measureReal_nonneg]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hμl : μ {l} = ENNReal.ofReal (μ.real {l}) := by
      rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ {l})]
    rw [hμl, ENNReal.ofReal_inv_of_pos (measureReal_singleton_pos hsupp l)]
  rw [htail, hsum, ← ENNReal.ofReal_mul measureReal_nonneg]

private lemma sum_range_sum_range_swap (N : ℕ) (F : ℕ → ℕ → ℝ) :
    ∑ l ∈ Finset.range N, ∑ j ∈ Finset.range l, F l j =
      ∑ j ∈ Finset.range N, ∑ l ∈ Finset.Ico (j + 1) N, F l j := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib,
      Finset.sum_range_succ (n := N), Finset.Ico_self, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Finset.sum_Ico_succ_top (Finset.mem_range.mp hj)]

private lemma miclo_inner_sum_le {μ : Measure ℕ} [IsFiniteMeasure μ] {C : ℝ}
    {S : ℕ → ℝ} (hTS : ∀ k, μ.real (Set.Ici k) * S k ≤ C) (j N : ℕ) :
    ∑ n ∈ Finset.Ico (j + 1) N, μ.real {n} * Real.sqrt (S n) ≤
      2 * Real.sqrt C * Real.sqrt (μ.real (Set.Ici (j + 1))) := by
  let T : ℕ → ℝ := fun m ↦ μ.real (Set.Ici m)
  have hT_nn (m : ℕ) : 0 ≤ T m := measureReal_nonneg
  have hT_sub (n : ℕ) : T n - T (n + 1) = μ.real {n} := measureReal_Ici_sub_succ n
  have hT_anti (n : ℕ) : T (n + 1) ≤ T n := by
    linarith [hT_sub n, measureReal_nonneg (μ := μ) (s := {n})]
  have hsqrt_TS (k : ℕ) : Real.sqrt (T k) * Real.sqrt (S k) ≤ Real.sqrt C := by
    rw [← Real.sqrt_mul (hT_nn k)]; exact Real.sqrt_le_sqrt (hTS k)
  have hstep (n : ℕ) :
      μ.real {n} * Real.sqrt (S n) ≤
        2 * Real.sqrt C * (Real.sqrt (T n) - Real.sqrt (T (n + 1))) := by
    have hdiff_nn : 0 ≤ Real.sqrt (T n) - Real.sqrt (T (n + 1)) :=
      sub_nonneg.mpr (Real.sqrt_le_sqrt (hT_anti n))
    have hsum_sqrt : Real.sqrt (T n) + Real.sqrt (T (n + 1)) ≤ 2 * Real.sqrt (T n) := by
      linarith [Real.sqrt_le_sqrt (hT_anti n)]
    have hμn : μ.real {n} =
        (Real.sqrt (T n) - Real.sqrt (T (n + 1))) *
          (Real.sqrt (T n) + Real.sqrt (T (n + 1))) := by
      rw [← hT_sub n]
      calc T n - T (n + 1) = Real.sqrt (T n) ^ 2 - Real.sqrt (T (n + 1)) ^ 2 := by
            rw [Real.sq_sqrt (hT_nn n), Real.sq_sqrt (hT_nn (n + 1))]
        _ = (Real.sqrt (T n) - Real.sqrt (T (n + 1))) *
              (Real.sqrt (T n) + Real.sqrt (T (n + 1))) := by ring
    have hμn_le : μ.real {n} ≤
        2 * Real.sqrt (T n) * (Real.sqrt (T n) - Real.sqrt (T (n + 1))) := by
      rw [hμn]; nlinarith
    calc μ.real {n} * Real.sqrt (S n)
        ≤ 2 * Real.sqrt (T n) * (Real.sqrt (T n) - Real.sqrt (T (n + 1))) *
            Real.sqrt (S n) :=
          mul_le_mul_of_nonneg_right hμn_le (Real.sqrt_nonneg _)
      _ = 2 * (Real.sqrt (T n) * Real.sqrt (S n)) *
            (Real.sqrt (T n) - Real.sqrt (T (n + 1))) := by ring
      _ ≤ 2 * Real.sqrt C * (Real.sqrt (T n) - Real.sqrt (T (n + 1))) := by
          nlinarith [hsqrt_TS n]
  calc ∑ n ∈ Finset.Ico (j + 1) N, μ.real {n} * Real.sqrt (S n)
      ≤ ∑ n ∈ Finset.Ico (j + 1) N,
          2 * Real.sqrt C * (Real.sqrt (T n) - Real.sqrt (T (n + 1))) :=
        Finset.sum_le_sum fun n _ ↦ hstep n
    _ = 2 * Real.sqrt C *
          ∑ n ∈ Finset.Ico (j + 1) N, (Real.sqrt (T n) - Real.sqrt (T (n + 1))) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 * Real.sqrt C * Real.sqrt (T (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rcases le_or_gt N (j + 1) with hle | hlt
        · rw [Finset.Ico_eq_empty_of_le hle, Finset.sum_empty]; exact Real.sqrt_nonneg _
        · rw [Finset.sum_Ico_eq_sum_range]
          have hcongr : (∑ k ∈ Finset.range (N - (j + 1)),
              (Real.sqrt (T (j + 1 + k)) - Real.sqrt (T (j + 1 + k + 1)))) =
              ∑ k ∈ Finset.range (N - (j + 1)),
                (Real.sqrt (T (j + 1 + k)) - Real.sqrt (T (j + 1 + (k + 1)))) :=
            Finset.sum_congr rfl fun k _ ↦ by ring_nf
          rw [hcongr, Finset.sum_range_sub' (fun k ↦ Real.sqrt (T (j + 1 + k))) (N - (j + 1))]
          simp only [add_zero]
          linarith [Real.sqrt_nonneg (T (j + 1 + (N - (j + 1))))]

end MicloHelpers

section MicloTheorem

/-- Lower bound $C_\mu \le \hat{C}_H$ of Miclo's discrete Hardy theorem for any fully supported
probability measure $\mu$ on $\mathbb{N}$. -/
theorem muckenhouptMicloConst_le_discreteHardyConst {μ : Measure ℕ} [IsProbabilityMeasure μ]
    (hsupp : ∀ k, μ {k} ≠ 0) :
    muckenhouptMicloConst μ ≤ discreteHardyConst μ := by
  rw [muckenhouptMicloConst_le_iff]
  intro k hk
  set S : ℝ := ∑ l ∈ Finset.range k, (μ.real {l})⁻¹
  have hS_pos : 0 < S :=
    lt_of_lt_of_le (inv_pos.mpr (measureReal_singleton_pos hsupp 0))
      (Finset.single_le_sum (fun l _ ↦ inv_nonneg.mpr measureReal_nonneg)
        (Finset.mem_range.mpr (by omega)))
  let f : ℕ → ℝ := fun n ↦ ∑ l ∈ Finset.range (min n k), (μ.real {l})⁻¹
  have hf_const : ∀ n ≥ k, f n = f k := fun n hn ↦ by simp [f, min_eq_right hn]
  have hf_jumps : HasFiniteJumps f := hasFiniteJumps_iff.mpr ⟨k, hf_const⟩
  have hf_dom : InBirthDeathDirichletDomain μ f := hf_jumps.inBirthDeathDirichletDomain
  have hf0 : f 0 = 0 := by simp [f]
  have hE : birthDeathDirichletForm μ f f = S := by
    rw [birthDeathDirichletForm_eq_sum_range_of_eq_on_Ici μ (N := k) (Or.inl hf_const)]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hlk : l < k := Finset.mem_range.mp hl
    have hdiff : birthDeathDiff f l = (μ.real {l})⁻¹ := by
      simp only [birthDeathDiff_apply, f, min_eq_left (Nat.succ_le_of_lt hlk), min_eq_left hlk.le,
        Finset.sum_range_succ, add_sub_cancel_left]
    have hμl : μ.real {l} ≠ 0 := (measureReal_singleton_pos hsupp l).ne'
    rw [hdiff]; field_simp [hμl]
  have hE_pos : 0 < birthDeathDirichletForm μ f f := hE ▸ hS_pos
  have hint_ge : μ.real (Set.Ici k) * S ^ 2 ≤ ∫ n, (f n - f 0) ^ 2 ∂μ := by
    have hf_int : Integrable (fun n ↦ (f n - f 0) ^ 2) μ :=
      (hf_dom.memLp.sub (memLp_const (f 0))).integrable_sq
    have hind_le (n : ℕ) : (Set.Ici k).indicator (fun _ ↦ S ^ 2) n ≤ (f n - f 0) ^ 2 := by
      by_cases hn : k ≤ n
      · have hmem : n ∈ Set.Ici k := hn
        have hfn : f n = S := by simp [f, S, min_eq_right hn]
        rw [Set.indicator_of_mem hmem, hfn, hf0, sub_zero]
      · rw [Set.indicator_of_notMem hn]; exact sq_nonneg _
    have hmono := integral_mono
      ((integrable_const (S ^ 2)).indicator MeasurableSet.of_discrete) hf_int hind_le
    rwa [integral_indicator_const _ MeasurableSet.of_discrete, smul_eq_mul] at hmono
  rw [ennreal_tail_mul_inv_sum_eq_ofReal hsupp k, discreteHardyConst_def]
  refine le_trans ?_ (le_iSup (fun g : {g : ℕ → ℝ //
      InBirthDeathDirichletDomain μ g ∧ 0 < birthDeathDirichletForm μ g g} ↦
    ENNReal.ofReal ((∫ n, (g.val n - g.val 0) ^ 2 ∂μ) / birthDeathDirichletForm μ g.val g.val))
    ⟨f, hf_dom, hE_pos⟩)
  dsimp only
  refine ENNReal.ofReal_le_ofReal ?_
  rw [hE, le_div_iff₀ hS_pos]
  linarith [hint_ge, show μ.real (Set.Ici k) * S * S = μ.real (Set.Ici k) * S ^ 2 by ring]

/-- Explicit discrete Hardy inequality with constant $4 C_\mu$ for any fully supported probability
measure $\mu$ on $\mathbb{N}$ with finite discrete Muckenhoupt–Miclo constant $C_\mu < \infty$. -/
theorem satisfiesDiscreteHardy_four_mul_toReal_muckenhouptMicloConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) (hfin : muckenhouptMicloConst μ < ⊤) :
    SatisfiesDiscreteHardy μ (4 * (muckenhouptMicloConst μ).toReal) := by
  set C : ℝ := (muckenhouptMicloConst μ).toReal
  have hC_pos : 0 < C := ENNReal.toReal_pos (muckenhouptMicloConst_pos hsupp).ne' hfin.ne
  let S : ℕ → ℝ := fun j ↦ ∑ l ∈ Finset.range j, (μ.real {l})⁻¹
  let T : ℕ → ℝ := fun m ↦ μ.real (Set.Ici m)
  let u : ℕ → ℝ := fun j ↦ Real.sqrt (S (j + 1)) - Real.sqrt (S j)
  have hS_nn (j : ℕ) : 0 ≤ S j :=
    Finset.sum_nonneg fun l _ ↦ inv_nonneg.mpr measureReal_nonneg
  have hS_succ (j : ℕ) : S (j + 1) = S j + (μ.real {j})⁻¹ :=
    Finset.sum_range_succ _ j
  have hS_lt (j : ℕ) : S j < S (j + 1) := by
    rw [hS_succ]; linarith [inv_pos.mpr (measureReal_singleton_pos hsupp j)]
  have hT_nn (m : ℕ) : 0 ≤ T m := measureReal_nonneg
  have hT_sub (n : ℕ) : T n - T (n + 1) = μ.real {n} := measureReal_Ici_sub_succ n
  have hT_anti (n : ℕ) : T (n + 1) ≤ T n := by
    linarith [hT_sub n, measureReal_nonneg (μ := μ) (s := {n})]
  have hTS_le (k : ℕ) : T k * S k ≤ C := by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [S, Finset.range_zero, Finset.sum_empty, mul_zero]; exact hC_pos.le
    · have hle := (muckenhouptMicloConst_le_iff (μ := μ) (c := muckenhouptMicloConst μ)).mp
        le_rfl k (Nat.pos_of_ne_zero hk0)
      rw [ennreal_tail_mul_inv_sum_eq_ofReal hsupp k, ← ENNReal.ofReal_toReal hfin.ne] at hle
      exact (ENNReal.ofReal_le_ofReal_iff hC_pos.le).mp hle
  have hsqrt_TS (k : ℕ) : Real.sqrt (T k) * Real.sqrt (S k) ≤ Real.sqrt C := by
    rw [← Real.sqrt_mul (hT_nn k)]; exact Real.sqrt_le_sqrt (hTS_le k)
  have hu_pos (j : ℕ) : 0 < u j := sub_pos.mpr (Real.sqrt_lt_sqrt (hS_nn j) (hS_lt j))
  have hsum_u (n : ℕ) : ∑ j ∈ Finset.range n, u j = Real.sqrt (S n) := by
    rw [Finset.sum_range_sub (fun j ↦ Real.sqrt (S j)) n]
    simp [S]
  have hu_inv_le (j : ℕ) : (u j)⁻¹ ≤ 2 * Real.sqrt (S (j + 1)) * μ.real {j} := by
    have hμj : μ.real {j} ≠ 0 := (measureReal_singleton_pos hsupp j).ne'
    have hprod : u j * (μ.real {j} * (Real.sqrt (S (j + 1)) + Real.sqrt (S j))) = 1 := by
      have hsq : u j * (Real.sqrt (S (j + 1)) + Real.sqrt (S j)) = S (j + 1) - S j := by
        calc u j * (Real.sqrt (S (j + 1)) + Real.sqrt (S j))
            = Real.sqrt (S (j + 1)) ^ 2 - Real.sqrt (S j) ^ 2 := by simp only [u]; ring
          _ = S (j + 1) - S j := by
              rw [Real.sq_sqrt (hS_nn (j + 1)), Real.sq_sqrt (hS_nn j)]
      calc u j * (μ.real {j} * (Real.sqrt (S (j + 1)) + Real.sqrt (S j)))
          = μ.real {j} * (u j * (Real.sqrt (S (j + 1)) + Real.sqrt (S j))) := by ring
        _ = μ.real {j} * (S (j + 1) - S j) := by rw [hsq]
        _ = μ.real {j} * (μ.real {j})⁻¹ := by rw [hS_succ, add_sub_cancel_left]
        _ = 1 := mul_inv_cancel₀ hμj
    have hinv_eq : (u j)⁻¹ = μ.real {j} * (Real.sqrt (S (j + 1)) + Real.sqrt (S j)) :=
      inv_eq_of_mul_eq_one_right hprod
    have hsqrt_le : Real.sqrt (S j) ≤ Real.sqrt (S (j + 1)) :=
      Real.sqrt_le_sqrt (hS_lt j).le
    rw [hinv_eq]
    nlinarith [measureReal_nonneg (μ := μ) (s := {j})]
  rw [satisfiesDiscreteHardy_iff_tsum]
  refine ⟨by positivity, fun f hf ↦ ?_⟩
  have hsum_lhs : Summable (fun l : ℕ ↦ (f l - f 0) ^ 2 * μ.real {l}) := by
    have hint : Integrable (fun l ↦ (f l - f 0) ^ 2) μ :=
      (hf.memLp.sub (memLp_const (f 0))).integrable_sq
    rw [← Measure.sum_smul_dirac μ, integrable_sum_dirac_iff fun l ↦ measure_ne_top μ {l}] at hint
    exact hint.congr fun l ↦ by rw [Real.norm_of_nonneg (sq_nonneg _), mul_comm, measureReal_def]
  refine hsum_lhs.tsum_le_of_sum_range_le fun N ↦ ?_
  have hcs (n : ℕ) : (f n - f 0) ^ 2 * μ.real {n} ≤
      ∑ j ∈ Finset.range n,
        (birthDeathDiff f j ^ 2 / u j) * (μ.real {n} * Real.sqrt (S n)) := by
    have htel : f n - f 0 =
        ∑ j ∈ Finset.range n, Real.sqrt (u j) * (birthDeathDiff f j / Real.sqrt (u j)) := by
      rw [← sum_range_birthDeathDiff f n]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hsu : Real.sqrt (u j) ≠ 0 := (Real.sqrt_pos.mpr (hu_pos j)).ne'
      field_simp [hsu]
    have hsq := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n)
      (fun j ↦ Real.sqrt (u j)) (fun j ↦ birthDeathDiff f j / Real.sqrt (u j))
    rw [← htel] at hsq
    have hsq_u : (∑ j ∈ Finset.range n, Real.sqrt (u j) ^ 2) = Real.sqrt (S n) := by
      rw [← hsum_u n]
      exact Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (hu_pos j).le
    have hsq_d : (∑ j ∈ Finset.range n, (birthDeathDiff f j / Real.sqrt (u j)) ^ 2) =
        ∑ j ∈ Finset.range n, birthDeathDiff f j ^ 2 / u j :=
      Finset.sum_congr rfl fun j _ ↦ by rw [div_pow, Real.sq_sqrt (hu_pos j).le]
    rw [hsq_u, hsq_d] at hsq
    calc (f n - f 0) ^ 2 * μ.real {n}
        ≤ (Real.sqrt (S n) * ∑ j ∈ Finset.range n, birthDeathDiff f j ^ 2 / u j) *
            μ.real {n} :=
          mul_le_mul_of_nonneg_right hsq measureReal_nonneg
      _ = ∑ j ∈ Finset.range n,
            (birthDeathDiff f j ^ 2 / u j) * (μ.real {n} * Real.sqrt (S n)) := by
          rw [mul_comm (Real.sqrt (S n)), mul_assoc, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ by ring
  calc ∑ n ∈ Finset.range N, (f n - f 0) ^ 2 * μ.real {n}
      ≤ ∑ n ∈ Finset.range N, ∑ j ∈ Finset.range n,
          (birthDeathDiff f j ^ 2 / u j) * (μ.real {n} * Real.sqrt (S n)) :=
        Finset.sum_le_sum fun n _ ↦ hcs n
    _ = ∑ j ∈ Finset.range N, (birthDeathDiff f j ^ 2 / u j) *
          ∑ n ∈ Finset.Ico (j + 1) N, μ.real {n} * Real.sqrt (S n) := by
        rw [sum_range_sum_range_swap]
        refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum ..).symm
    _ ≤ ∑ j ∈ Finset.range N, 4 * C * (birthDeathDiff f j ^ 2 * μ.real {j}) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have h1 : (birthDeathDiff f j ^ 2 / u j) *
            (∑ n ∈ Finset.Ico (j + 1) N, μ.real {n} * Real.sqrt (S n)) ≤
            (birthDeathDiff f j ^ 2 / u j) * (2 * Real.sqrt C * Real.sqrt (T (j + 1))) :=
          mul_le_mul_of_nonneg_left (miclo_inner_sum_le hTS_le j N)
            (div_nonneg (sq_nonneg _) (hu_pos j).le)
        have h2 : (birthDeathDiff f j ^ 2 / u j) * (2 * Real.sqrt C * Real.sqrt (T (j + 1))) ≤
            birthDeathDiff f j ^ 2 * (2 * Real.sqrt (S (j + 1)) * μ.real {j}) *
              (2 * Real.sqrt C * Real.sqrt (T (j + 1))) := by
          rw [div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hu_inv_le j) (sq_nonneg _)) (by positivity)
        have h3 : birthDeathDiff f j ^ 2 * (2 * Real.sqrt (S (j + 1)) * μ.real {j}) *
            (2 * Real.sqrt C * Real.sqrt (T (j + 1))) =
            4 * Real.sqrt C * (Real.sqrt (T (j + 1)) * Real.sqrt (S (j + 1))) *
              (birthDeathDiff f j ^ 2 * μ.real {j}) := by ring
        have h4 : 4 * Real.sqrt C * (Real.sqrt (T (j + 1)) * Real.sqrt (S (j + 1))) *
            (birthDeathDiff f j ^ 2 * μ.real {j}) ≤
            4 * Real.sqrt C * Real.sqrt C * (birthDeathDiff f j ^ 2 * μ.real {j}) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) measureReal_nonneg)
          exact mul_le_mul_of_nonneg_left (hsqrt_TS (j + 1)) (by positivity)
        have h5 : 4 * Real.sqrt C * Real.sqrt C = 4 * C := by
          rw [mul_assoc, Real.mul_self_sqrt hC_pos.le]
        rw [h5] at h4
        exact h1.trans (h2.trans (h3.trans_le h4))
    _ = 4 * C * ∑ j ∈ Finset.range N, birthDeathDiff f j ^ 2 * μ.real {j} := by
        rw [← Finset.mul_sum]
    _ ≤ 4 * C * birthDeathDirichletForm μ f f := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [birthDeathDirichletForm_self_eq_tsum_sq]
        exact hf.summable.sum_le_tsum (Finset.range N)
          fun k _ ↦ mul_nonneg (sq_nonneg _) measureReal_nonneg

/-- Upper bound $\hat{C}_H \le 4 C_\mu$ of Miclo's discrete Hardy theorem in $[0, \infty]$ for any
fully supported probability measure $\mu$ on $\mathbb{N}$. -/
theorem discreteHardyConst_le_four_mul_muckenhouptMicloConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) :
    discreteHardyConst μ ≤ 4 * muckenhouptMicloConst μ := by
  rcases eq_or_lt_of_le (le_top : muckenhouptMicloConst μ ≤ ⊤) with htop | hfin
  · rw [htop, ENNReal.mul_top (by norm_num)]
    exact le_top
  · have h4 : 4 * muckenhouptMicloConst μ =
        ENNReal.ofReal (4 * (muckenhouptMicloConst μ).toReal) := by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hfin.ne]
      norm_num
    rw [h4, discreteHardyConst_le_ofReal_iff hsupp (by positivity)]
    exact satisfiesDiscreteHardy_four_mul_toReal_muckenhouptMicloConst hsupp hfin

end MicloTheorem

section MicloCorollaries

/-- Explicit birth–death Poincaré inequality with constant $8 C_\mu$ for any fully supported
probability measure $\mu$ on $\mathbb{N}$ with finite discrete Muckenhoupt–Miclo constant
$C_\mu < \infty$. -/
theorem satisfiesBirthDeathPoincare_eight_mul_toReal_muckenhouptMicloConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) (hfin : muckenhouptMicloConst μ < ⊤) :
    SatisfiesBirthDeathPoincare μ (8 * (muckenhouptMicloConst μ).toReal) := by
  have hH := satisfiesDiscreteHardy_four_mul_toReal_muckenhouptMicloConst hsupp hfin
  have hP := hH.satisfiesBirthDeathPoincare
  rwa [show 2 * (4 * (muckenhouptMicloConst μ).toReal) = 8 * (muckenhouptMicloConst μ).toReal by
    ring] at hP

/-- Upper bound $\hat{C}_P \le 8 C_\mu$ on the optimal birth–death Poincaré constant in
$[0, \infty]$ for any fully supported probability measure $\mu$ on $\mathbb{N}$. -/
theorem birthDeathPoincareConst_le_eight_mul_muckenhouptMicloConst {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) :
    birthDeathPoincareConst μ ≤ 8 * muckenhouptMicloConst μ :=
  calc birthDeathPoincareConst μ
      ≤ 2 * discreteHardyConst μ := birthDeathPoincareConst_le_two_mul_discreteHardyConst
    _ ≤ 2 * (4 * muckenhouptMicloConst μ) :=
        mul_le_mul_right (discreteHardyConst_le_four_mul_muckenhouptMicloConst hsupp) 2
    _ = 8 * muckenhouptMicloConst μ := by rw [← mul_assoc]; norm_num

/-- Any discrete Hardy constant $C$ for a fully supported probability measure $\mu$ on $\mathbb{N}$
bounds $C_\mu \le \mathrm{ofReal}(C)$. -/
theorem muckenhouptMicloConst_le_of_satisfiesDiscreteHardy {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ}
    (hH : SatisfiesDiscreteHardy μ C) :
    muckenhouptMicloConst μ ≤ ENNReal.ofReal C :=
  (muckenhouptMicloConst_le_discreteHardyConst hsupp).trans
    ((discreteHardyConst_le_ofReal_iff hsupp (satisfiesDiscreteHardy_iff.mp hH).1).mpr hH)

/-- Any discrete Hardy constant $C$ for a fully supported probability measure $\mu$ on $\mathbb{N}$
bounds $C_\mu.\mathrm{toReal} \le C$. -/
theorem toReal_muckenhouptMicloConst_le_of_satisfiesDiscreteHardy {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ}
    (hH : SatisfiesDiscreteHardy μ C) :
    (muckenhouptMicloConst μ).toReal ≤ C :=
  ENNReal.toReal_le_of_le_ofReal (satisfiesDiscreteHardy_iff.mp hH).1
    (muckenhouptMicloConst_le_of_satisfiesDiscreteHardy hsupp hH)

/-- Any birth–death Poincaré constant $C$ for a fully supported probability measure $\mu$ on
$\mathbb{N}$ bounds $C_\mu \le \mathrm{ofReal}(C / (2 \mu(\{0\})))$. -/
theorem muckenhouptMicloConst_le_of_satisfiesBirthDeathPoincare {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ}
    (hP : SatisfiesBirthDeathPoincare μ C) :
    muckenhouptMicloConst μ ≤ ENNReal.ofReal (C / (2 * μ.real {0})) :=
  (muckenhouptMicloConst_le_discreteHardyConst hsupp).trans
    (discreteHardyConst_le_of_satisfiesBirthDeathPoincare hsupp hP)

/-- Any birth–death Poincaré constant $C$ for a fully supported probability measure $\mu$ on
$\mathbb{N}$ bounds $C_\mu.\mathrm{toReal} \le C / (2 \mu(\{0\}))$. -/
theorem toReal_muckenhouptMicloConst_le_of_satisfiesBirthDeathPoincare {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) {C : ℝ}
    (hP : SatisfiesBirthDeathPoincare μ C) :
    (muckenhouptMicloConst μ).toReal ≤ C / (2 * μ.real {0}) :=
  ENNReal.toReal_le_of_le_ofReal
    (div_nonneg (satisfiesBirthDeathPoincare_iff.mp hP).1
      (mul_nonneg zero_le_two measureReal_nonneg))
    (muckenhouptMicloConst_le_of_satisfiesBirthDeathPoincare hsupp hP)

/-- A fully supported probability measure $\mu$ on $\mathbb{N}$ has finite discrete
Muckenhoupt–Miclo constant $C_\mu < \infty$ if and only if it satisfies the discrete Hardy
inequality with some finite constant. -/
theorem muckenhouptMicloConst_lt_top_iff_exists_satisfiesDiscreteHardy {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) :
    muckenhouptMicloConst μ < ⊤ ↔ ∃ C, SatisfiesDiscreteHardy μ C :=
  ⟨fun hfin ↦ ⟨_, satisfiesDiscreteHardy_four_mul_toReal_muckenhouptMicloConst hsupp hfin⟩,
    fun ⟨_, hH⟩ ↦
      (muckenhouptMicloConst_le_of_satisfiesDiscreteHardy hsupp hH).trans_lt ENNReal.ofReal_lt_top⟩

/-- A fully supported probability measure $\mu$ on $\mathbb{N}$ has finite discrete
Muckenhoupt–Miclo constant $C_\mu < \infty$ if and only if it satisfies the birth–death Poincaré
inequality with some finite constant. -/
theorem muckenhouptMicloConst_lt_top_iff_exists_satisfiesBirthDeathPoincare {μ : Measure ℕ}
    [IsProbabilityMeasure μ] (hsupp : ∀ k, μ {k} ≠ 0) :
    muckenhouptMicloConst μ < ⊤ ↔ ∃ C, SatisfiesBirthDeathPoincare μ C :=
  (muckenhouptMicloConst_lt_top_iff_exists_satisfiesDiscreteHardy hsupp).trans
    (exists_satisfiesBirthDeathPoincare_iff_exists_satisfiesDiscreteHardy hsupp).symm

end MicloCorollaries

end PaperLib.ProbabilityTheory

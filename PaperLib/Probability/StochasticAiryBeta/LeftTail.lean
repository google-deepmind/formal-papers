module

public import PaperLib.Probability.StochasticAiryBeta.LeftTailLower

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.StochasticAiryBeta.KellerBound
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence

/-!
# Sharp Left-Tail Asymptotics for the Tracy--Widom `β` Distribution

Establishes the matching asymptotic left-tail upper bound
`(a ^ 3)⁻¹ * Real.log ((twBetaLaw β).real (Iio (-a))) ≤ -((1 / 24 : ℝ) * β) + ε`
and deduces the exact cubic logarithmic limit
`\lim_{a \to \infty} a^{-3} \log \mathrm{TW}_\beta((-\infty, -a)) = -\beta / 24`
(together with `Iic (-a)` and `a ^ (-3 : ℝ)` variants) for every `β > 0`, under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `ProbabilityTheory.eventually_inv_pow_three_mul_log_twBetaLaw_Iio_le`: asymptotic left-tail
  upper bound via disjoint unit-`L²` flat-top trapezoid trial functions, independent Gaussian
  Wiener--Airy quadratic integrals, and the Mills ratio bound.
* `ProbabilityTheory.tendsto_inv_pow_three_mul_log_twBetaLaw_Iio`,
  `ProbabilityTheory.tendsto_rpow_neg_three_mul_log_twBetaLaw_Iio`,
  `ProbabilityTheory.tendsto_inv_pow_three_mul_log_twBetaLaw_Iic`,
  `ProbabilityTheory.tendsto_rpow_neg_three_mul_log_twBetaLaw_Iic`: exact `-((1 / 24 : ℝ) * β)`
  left-tail convergence theorems.

## References

* Virginia Pedreira, *Stochastic comparisons of Tracy-Widom β distributions*, arXiv:2209.09386
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Endpoint-only interval decomposition and joint Gaussian quadratic integrals -/

private lemma integrableOn_airyEval_mul_airyDeriv (u : AiryFormSpace) {a b : ℝ} (ha : 0 ≤ a) :
    IntegrableOn (fun x ↦ airyEval u x * (airyDeriv u : ℝ → ℝ) x) (Ioc a b) volume := by
  have hev : ContinuousOn (airyEval u) (Icc a b) :=
    (continuousOn_airyEval u).mono fun _ hx ↦ ha.trans hx.1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hev
  exact (integrableOn_Ioc_of_airyL2 (airyDeriv u) ha).bdd_mul
    ((hev.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM x (Ioc_subset_Icc_self hx))

private lemma integrableOn_continuous_mul_airyEval_airyDeriv {f : ℝ → ℝ} {u : AiryFormSpace}
    {a b : ℝ} (ha : 0 ≤ a) (hf : ContinuousOn f (Icc a b)) :
    IntegrableOn (fun x ↦ f x * (airyEval u x * (airyDeriv u : ℝ → ℝ) x)) (Ioc a b) volume := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  exact (integrableOn_airyEval_mul_airyDeriv u ha).bdd_mul
    ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
    (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
        exact hM x (Ioc_subset_Icc_self hx))

private lemma betaAiryForm_interval_eq_of_eqOn (β : ℝ) (b : ℝ → ℝ) {C : ℝ}
    (hb : IsAdmissibleNoise b C) {A B : ℝ} (hA : 0 ≤ A) (hAB : A ≤ B) (u : AiryFormSpace)
    (huA : ∀ x ∈ Icc 0 A, airyEval u x = 0) (huB : ∀ x ≥ B, airyEval u x = 0) :
    betaAiryForm β b hb u u =
      (∫ x in Ioc A B, (airyDeriv u x ^ 2 + x * airyEval u x ^ 2)) +
        4 * (Real.sqrt β)⁻¹ * wienerAiryQuadIntegral b A B u := by
  have hB0 : 0 ≤ B := hA.trans hAB
  rw [betaAiryForm_compactSupport_eq β b hb hB0 u u huB huB]
  have h0B : Ioc (0 : ℝ) B = Ioc (0 : ℝ) A ∪ Ioc A B := (Ioc_union_Ioc_eq_Ioc hA hAB).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) A) (Ioc A B) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
  have hint_fn (a₀ b₀ : ℝ) (ha₀ : 0 ≤ a₀) :
      IntegrableOn (fun x ↦ airyDeriv u x ^ 2 + x * airyEval u x ^ 2) (Ioc a₀ b₀) volume := by
    have h1 : IntegrableOn (fun x ↦ airyDeriv u x ^ 2) (Ioc a₀ b₀) volume :=
      (Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
        (restrict_le_airyMeasure fun x (hx : x ∈ Ioc a₀ b₀) ↦ ha₀.trans_lt hx.1)
    have h2 : IntegrableOn (fun x ↦ x * airyEval u x ^ 2) (Ioc a₀ b₀) volume :=
      (continuous_id.continuousOn.mul
        (((continuousOn_airyEval u).mono fun x (hx : x ∈ Icc a₀ b₀) ↦ ha₀.trans hx.1).pow 2))
        |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    exact h1.add h2
  have hint_b (a₀ b₀ : ℝ) (ha₀ : 0 ≤ a₀) :
      IntegrableOn (fun x ↦ b x * (airyEval u x * (airyDeriv u : ℝ → ℝ) x))
        (Ioc a₀ b₀) volume :=
    integrableOn_continuous_mul_airyEval_airyDeriv ha₀
      (hb.continuousOn.mono fun x (hx : x ∈ Icc a₀ b₀) ↦ ha₀.trans hx.1)
  have hint_all (a₀ b₀ : ℝ) (ha₀ : 0 ≤ a₀) :
      IntegrableOn (fun x ↦ airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * (Real.sqrt β)⁻¹ * b x * (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x))
        (Ioc a₀ b₀) volume :=
    ((hint_fn a₀ b₀ ha₀).sub ((hint_b a₀ b₀ ha₀).const_mul (4 * (Real.sqrt β)⁻¹))).congr
      (Eventually.of_forall fun _ ↦ by dsimp only [Pi.sub_apply]; ring)
  rw [h0B, setIntegral_union hdisj measurableSet_Ioc (hint_all 0 A le_rfl) (hint_all A B hA)]
  have hderiv_zero : (airyDeriv u : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 A)] 0 :=
    airyDeriv_ae_zero_Ioc_of_airyEval_eq_zero u le_rfl fun x hx ↦ huA x hx
  have hleft_zero : ∫ x in Ioc (0 : ℝ) A,
      (airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * (Real.sqrt β)⁻¹ * b x *
          (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)) = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hderiv_zero, ae_restrict_mem measurableSet_Ioc] with x hdx hx
    rw [hdx, Pi.zero_apply, huA x ⟨hx.1.le, hx.2⟩]; ring
  rw [hleft_zero, zero_add]
  have hsplit_eq : ∫ x in Ioc A B,
      (airyDeriv u x * airyDeriv u x + x * airyEval u x * airyEval u x -
        2 * (Real.sqrt β)⁻¹ * b x *
          (airyDeriv u x * airyEval u x + airyEval u x * airyDeriv u x)) =
      ∫ x in Ioc A B,
        ((airyDeriv u x ^ 2 + x * airyEval u x ^ 2) -
          4 * (Real.sqrt β)⁻¹ * (b x * (airyEval u x * airyDeriv u x))) :=
    setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  rw [hsplit_eq, integral_sub (hint_fn A B hA) ((hint_b A B hA).const_mul _),
    integral_const_mul, wienerAiryQuadIntegral_def, intervalIntegral.integral_of_le hAB]
  ring

private lemma setIntegral_Ioc_partition {n : ℕ} {h : ℕ → ℝ} (hm : Monotone h)
    {f : ℝ → ℝ} (hf : IntegrableOn f (Ioc (h 0) (h n)) volume) :
    ∫ x in Ioc (h 0) (h n), f x =
      ∑ j : Fin n, ∫ x in Ioc (h j.val) (h (j.val + 1)), f x := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h0n : h 0 ≤ h n := hm (Nat.zero_le n)
    have hnn1 : h n ≤ h (n + 1) := hm (Nat.le_succ n)
    have hunion : Ioc (h 0) (h (n + 1)) = Ioc (h 0) (h n) ∪ Ioc (h n) (h (n + 1)) :=
      (Ioc_union_Ioc_eq_Ioc h0n hnn1).symm
    have hdisj : Disjoint (Ioc (h 0) (h n)) (Ioc (h n) (h (n + 1))) :=
      Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2.1
    have hf1 : IntegrableOn f (Ioc (h 0) (h n)) volume := hf.mono_set (Ioc_subset_Ioc_right hnn1)
    have hf2 : IntegrableOn f (Ioc (h n) (h (n + 1))) volume :=
      hf.mono_set (Ioc_subset_Ioc_left h0n)
    rw [hunion, setIntegral_union hdisj measurableSet_Ioc hf1 hf2, ih hf1, Fin.sum_univ_castSucc]
    rfl

private lemma fin_sum_by_parts {N : ℕ} {a w : Fin (N + 2) → ℝ}
    (ha0 : a 0 = 0) (haN : a (Fin.last (N + 1)) = 0) :
    ∑ j : Fin (N + 1), a j.castSucc * (w j.succ - w j.castSucc) =
      -∑ j : Fin (N + 1), (a j.succ - a j.castSucc) * w j.succ := by
  have hshift : ∑ j : Fin (N + 1), a j.succ * w j.succ =
      ∑ j : Fin (N + 1), a j.castSucc * w j.castSucc := by
    have h1 := Fin.sum_univ_succ (fun k : Fin (N + 2) ↦ a k * w k)
    have h2 := Fin.sum_univ_castSucc (fun k : Fin (N + 2) ↦ a k * w k)
    rw [ha0, zero_mul, zero_add] at h1
    rw [haN, zero_mul, add_zero] at h2
    exact h1.symm.trans h2
  calc ∑ j : Fin (N + 1), a j.castSucc * (w j.succ - w j.castSucc)
      = (∑ j : Fin (N + 1), a j.castSucc * w j.succ) -
          ∑ j : Fin (N + 1), a j.castSucc * w j.castSucc := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
    _ = (∑ j : Fin (N + 1), a j.castSucc * w j.succ) -
          ∑ j : Fin (N + 1), a j.succ * w j.succ := by rw [hshift]
    _ = -∑ j : Fin (N + 1), (a j.succ - a j.castSucc) * w j.succ := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma airyEval_sq_sub_eq_integral (u : AiryFormSpace) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) :
    airyEval u b ^ 2 - airyEval u a ^ 2 =
      2 * ∫ x in Ioc a b, airyEval u x * (airyDeriv u : ℝ → ℝ) x := by
  have h1 := airyEval_mul_eq_integral u u (ha.trans hab)
  have h2 := airyEval_mul_eq_integral u u ha
  have hinter : Ioc (0 : ℝ) b = Ioc (0 : ℝ) a ∪ Ioc a b := (Ioc_union_Ioc_eq_Ioc ha hab).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) a) (Ioc a b) :=
    Set.disjoint_left.mpr fun _ h1' h2' ↦ not_lt.mpr h1'.2 h2'.1
  have hint_b : IntegrableOn (fun t ↦ airyEval u t * (airyDeriv u : ℝ → ℝ) t +
      (airyDeriv u : ℝ → ℝ) t * airyEval u t) (Ioc (0 : ℝ) b) volume :=
    ((integrableOn_airyEval_mul_airyDeriv u le_rfl).const_mul 2).congr
      (Eventually.of_forall fun _ ↦ by ring)
  rw [sq, sq, h1, h2, hinter, setIntegral_union hdisj measurableSet_Ioc
    (hint_b.mono_set (Ioc_subset_Ioc_right hab)) (hint_b.mono_set (Ioc_subset_Ioc_left ha)),
    add_sub_cancel_left]
  rw [show (fun t ↦ airyEval u t * (airyDeriv u : ℝ → ℝ) t +
      (airyDeriv u : ℝ → ℝ) t * airyEval u t) =
      fun t ↦ 2 * (airyEval u t * (airyDeriv u : ℝ → ℝ) t) from funext fun _ ↦ by ring,
    integral_const_mul]

private lemma tendsto_riemannSum_mul_integral {a b : ℝ} (hab : a < b) {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Icc a b)) (hg : IntegrableOn g (Ioc a b) volume) (useRight : Bool) :
    Tendsto (fun N : ℕ ↦ ∑ j : Fin (N + 1),
        f (a + ((if useRight then j.val + 1 else j.val : ℕ) : ℝ) /
          ((N + 1 : ℕ) : ℝ) * (b - a)) *
          ∫ x in Ioc (a + (j.val : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a))
            (a + ((j.val + 1 : ℕ) : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a)), g x)
      atTop (𝓝 (∫ x in Ioc a b, f x * g x)) := by
  let t (N k : ℕ) : ℝ := a + (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (b - a)
  have ht_mono (N : ℕ) : Monotone (t N) := fun _ _ hij ↦ by
    have hlen : 0 ≤ b - a := sub_nonneg.mpr hab.le
    have hij' : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hij
    dsimp only [t]; gcongr
  have ht_zero (N : ℕ) : t N 0 = a := by simp [t]
  have ht_last (N : ℕ) : t N (N + 1) = b := by
    dsimp only [t]; have hden : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_self hden, one_mul]; ring
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hf
  have hfg_int : IntegrableOn (fun x ↦ f x * g x) (Ioc a b) volume :=
    hg.bdd_mul ((hf.aestronglyMeasurable measurableSet_Icc).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
          exact hM x (Ioc_subset_Icc_self hx))
  have huc : UniformContinuousOn f (Icc a b) := isCompact_Icc.uniformContinuousOn_of_continuous hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C_int : ℝ := ∫ x in Ioc a b, |g x|
  have hC_nn : 0 ≤ C_int := setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ abs_nonneg _
  obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / (C_int + 1)) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((b - a) / η)
  refine Filter.eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩
  have hmesh : (b - a) / ((N + 1 : ℕ) : ℝ) < η := by
    have hNpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    rw [div_lt_iff₀ hNpos]
    have hlt : (b - a) / η < ((N + 1 : ℕ) : ℝ) :=
      hN₀.trans_le (by exact_mod_cast (hN.trans (Nat.le_succ N)))
    linarith [(div_lt_iff₀ hη).mp hlt]
  have hpart_fg : ∫ x in Ioc a b, f x * g x = ∑ j : Fin (N + 1),
      ∫ x in Ioc (t N j.val) (t N (j.val + 1)), f x * g x := by
    have h := setIntegral_Ioc_partition (ht_mono N) (n := N + 1) (by rwa [ht_zero, ht_last])
    simpa [ht_zero, ht_last] using h
  have hpart_abs : C_int = ∑ j : Fin (N + 1),
      ∫ x in Ioc (t N j.val) (t N (j.val + 1)), |g x| := by
    have h := setIntegral_Ioc_partition (ht_mono N) (n := N + 1)
      (by rw [ht_zero, ht_last]; exact hg.norm)
    simpa [C_int, ht_zero, ht_last] using h
  let pt (j : Fin (N + 1)) : ℝ := t N (if useRight then j.val + 1 else j.val)
  have hdiff_eq : (∑ j : Fin (N + 1), f (pt j) *
        ∫ x in Ioc (t N j.val) (t N (j.val + 1)), g x) - ∫ x in Ioc a b, f x * g x =
      ∑ j : Fin (N + 1), ∫ x in Ioc (t N j.val) (t N (j.val + 1)), (f (pt j) - f x) * g x := by
    rw [hpart_fg, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub_j : Ioc (t N j.val) (t N (j.val + 1)) ⊆ Ioc a b := by
      rw [← ht_zero N, ← ht_last N]
      exact Ioc_subset_Ioc (ht_mono N (Nat.zero_le _))
        (ht_mono N (Nat.le_of_lt_succ (Nat.succ_lt_succ j.isLt)))
    rw [← integral_const_mul, ← integral_sub ((hg.mono_set hsub_j).const_mul _)
      (hfg_int.mono_set hsub_j)]
    exact setIntegral_congr_fun measurableSet_Ioc fun _ _ ↦ by ring
  rw [Real.dist_eq, hdiff_eq]
  calc |∑ j : Fin (N + 1), ∫ x in Ioc (t N j.val) (t N (j.val + 1)), (f (pt j) - f x) * g x|
      ≤ ∑ j : Fin (N + 1), |∫ x in Ioc (t N j.val) (t N (j.val + 1)), (f (pt j) - f x) * g x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin (N + 1), ∫ x in Ioc (t N j.val) (t N (j.val + 1)),
          (ε / (C_int + 1)) * |g x| := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hsub_j : Ioc (t N j.val) (t N (j.val + 1)) ⊆ Ioc a b := by
          rw [← ht_zero N, ← ht_last N]
          exact Ioc_subset_Ioc (ht_mono N (Nat.zero_le _))
            (ht_mono N (Nat.le_of_lt_succ (Nat.succ_lt_succ j.isLt)))
        have hint_j : IntegrableOn (fun x ↦ (f (pt j) - f x) * g x)
            (Ioc (t N j.val) (t N (j.val + 1))) volume :=
          (((hg.mono_set hsub_j).const_mul _).sub (hfg_int.mono_set hsub_j)).congr
            (Eventually.of_forall fun _ ↦ by simp only [Pi.sub_apply]; ring)
        refine abs_integral_le_integral_abs.trans
          (setIntegral_mono_on hint_j.norm ((hg.mono_set hsub_j).norm.const_mul _)
            measurableSet_Ioc fun x hx ↦ ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
        have hjlt := j.isLt
        have hpt_mem : pt j ∈ Icc a b := by
          rw [← ht_zero N, ← ht_last N]
          dsimp only [pt]
          cases useRight
          · simp only [Bool.false_eq_true, ↓reduceIte]
            exact ⟨ht_mono N (Nat.zero_le _),
              ht_mono N (Nat.le_of_lt_succ (Nat.lt_succ_of_lt hjlt))⟩
          · simp only [↓reduceIte]
            exact ⟨ht_mono N (Nat.zero_le _), ht_mono N hjlt⟩
        have hstep : t N (j.val + 1) - t N j.val = (b - a) / ((N + 1 : ℕ) : ℝ) := by
          dsimp only [t]; push_cast; field_simp; ring
        have hdist : dist (pt j) x < η := by
          rw [Real.dist_eq]
          dsimp only [pt]
          cases useRight
          · simp only [Bool.false_eq_true, ↓reduceIte]
            rw [abs_of_nonpos (sub_nonpos.mpr hx.1.le)]
            linarith [hx.2]
          · simp only [↓reduceIte]
            rw [abs_of_nonneg (sub_nonneg.mpr hx.2)]
            linarith [hx.1]
        exact (hη_uc (pt j) hpt_mem x (Ioc_subset_Icc_self (hsub_j hx)) hdist).le
    _ = (ε / (C_int + 1)) * C_int := by
        simp_rw [integral_const_mul, ← Finset.mul_sum, ← hpart_abs]
    _ < (ε / (C_int + 1)) * (C_int + 1) :=
        mul_lt_mul_of_pos_left (lt_add_one C_int) (by positivity)
    _ = ε := by field_simp

private lemma iIndepFun_increments_of_pairwise_disjoint {K N : ℕ} (A B : Fin K → ℝ)
    (hAB : ∀ m, 0 ≤ A m ∧ A m < B m)
    (hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (Ioo (A m₁) (B m₁)) (Ioo (A m₂) (B m₂)))) :
    let t (m : Fin K) (k : ℕ) : ℝ := A m + (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (B m - A m)
    iIndepFun (fun (p : Fin K × Fin (N + 1)) (γ : C(ℝ≥0, ℝ)) ↦
      γ (t p.1 (p.2.val + 1)).toNNReal - γ (t p.1 p.2.val).toNNReal)
      canonicalWienerMeasure := by
  intro t
  have ht_mono (m : Fin K) : Monotone (t m) := fun _ _ hij ↦ by
    have hlen : 0 ≤ B m - A m := sub_nonneg.mpr (hAB m).2.le
    have hij' : (_ : ℝ) ≤ _ := Nat.cast_le.mpr hij
    dsimp only [t]; gcongr
  have ht_lt (m : Fin K) (j : Fin (N + 1)) : t m j.val < t m (j.val + 1) := by
    dsimp only [t]; have hlen : 0 < B m - A m := sub_pos.mpr (hAB m).2
    have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlt' : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j.val
    gcongr
  have ht_zero (m : Fin K) : t m 0 = A m := by simp [t]
  have ht_last (m : Fin K) : t m (N + 1) = B m := by
    dsimp only [t]; have hden : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [div_self hden, one_mul]; ring
  let idxEquiv := finProdFinEquiv (m := K) (n := N + 1)
  let M : ℕ := K * (N + 1)
  let a0 (p : Fin K × Fin (N + 1)) : ℝ := t p.1 p.2.val
  let b0 (p : Fin K × Fin (N + 1)) : ℝ := t p.1 (p.2.val + 1)
  have ha0_lt (p : Fin K × Fin (N + 1)) : a0 p < b0 p := ht_lt p.1 p.2
  have hdisj_ab : ∀ p₁ p₂ : Fin K × Fin (N + 1), p₁ ≠ p₂ → b0 p₁ ≤ a0 p₂ ∨ b0 p₂ ≤ a0 p₁ := by
    intro p₁ p₂ hne
    by_cases hm : p₁.1 = p₂.1
    · have hj : p₁.2 ≠ p₂.2 := fun h ↦ hne (Prod.ext hm h)
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · left; dsimp only [a0, b0]; rw [← hm]; exact ht_mono p₁.1 (Nat.succ_le_of_lt hlt)
      · right; dsimp only [a0, b0]; rw [hm]; exact ht_mono p₂.1 (Nat.succ_le_of_lt hgt)
    · by_contra hnot
      push Not at hnot
      let mid : ℝ := (max (a0 p₁) (a0 p₂) + min (b0 p₁) (b0 p₂)) / 2
      have hlt_lo : max (a0 p₁) (a0 p₂) < min (b0 p₁) (b0 p₂) :=
        lt_min (max_lt (ha0_lt p₁) hnot.1) (max_lt hnot.2 (ha0_lt p₂))
      have hsub_ab (p : Fin K × Fin (N + 1)) : Ioo (a0 p) (b0 p) ⊆ Ioo (A p.1) (B p.1) := by
        rw [← ht_zero p.1, ← ht_last p.1]
        exact Ioo_subset_Ioo (ht_mono p.1 (Nat.zero_le _))
          (ht_mono p.1 (Nat.succ_le_of_lt p.2.isLt))
      have hu_lt_mid : max (a0 p₁) (a0 p₂) < mid := by dsimp only [mid]; linarith
      have hmid_lt_v : mid < min (b0 p₁) (b0 p₂) := by dsimp only [mid]; linarith
      have hmid1 : mid ∈ Ioo (a0 p₁) (b0 p₁) :=
        ⟨(le_max_left _ _).trans_lt hu_lt_mid, hmid_lt_v.trans_le (min_le_left _ _)⟩
      have hmid2 : mid ∈ Ioo (a0 p₂) (b0 p₂) :=
        ⟨(le_max_right _ _).trans_lt hu_lt_mid, hmid_lt_v.trans_le (min_le_right _ _)⟩
      exact (hdisj hm).notMem_of_mem_left (hsub_ab p₁ hmid1) (hsub_ab p₂ hmid2)
  let key : Fin M → ℝ := fun i ↦ a0 (idxEquiv.symm i)
  let σ : Equiv.Perm (Fin M) := Tuple.sort key
  let p_ord : Fin M → Fin K × Fin (N + 1) := fun i ↦ idxEquiv.symm (σ i)
  have hp_inj : Function.Injective p_ord := idxEquiv.symm.injective.comp σ.injective
  have hb_le_a {i j : Fin M} (hij : i < j) : b0 (p_ord i) ≤ a0 (p_ord j) := by
    rcases hdisj_ab (p_ord i) (p_ord j) (hp_inj.ne hij.ne) with hle | hge
    · exact hle
    · exfalso
      have ha_le : a0 (p_ord i) ≤ a0 (p_ord j) := Tuple.monotone_sort key hij.le
      linarith [ha0_lt (p_ord j)]
  let grid : ℕ → ℝ≥0 := fun k ↦
    if hk : k < 2 * M then
      if k % 2 = 0 then (a0 (p_ord ⟨k / 2, by omega⟩)).toNNReal
      else (b0 (p_ord ⟨k / 2, by omega⟩)).toNNReal
    else if hM : 0 < M then (b0 (p_ord ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩)).toNNReal else 0
  have hgrid_mono : Monotone grid := monotone_nat_of_le_succ fun k ↦ by
    dsimp only [grid]
    by_cases hk1 : k < 2 * M <;> by_cases hk2 : k + 1 < 2 * M
    · have hkM : k / 2 < M := by omega
      have hk1M : (k + 1) / 2 < M := by omega
      rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · have h_e : (m + m) % 2 = 0 := by omega
        have h_o : (m + m + 1) % 2 ≠ 0 := by omega
        simp only [hk1, ↓reduceDIte, hk2, h_e, ↓reduceIte, h_o]
        rw [show (⟨(m + m) / 2, hkM⟩ : Fin M) = ⟨(m + m + 1) / 2, hk1M⟩ from
          Fin.ext (show (m + m) / 2 = (m + m + 1) / 2 by omega)]
        exact Real.toNNReal_mono (ha0_lt _).le
      · have h_o : (2 * m + 1) % 2 ≠ 0 := by omega
        have h_e : (2 * m + 1 + 1) % 2 = 0 := by omega
        simp only [hk1, ↓reduceDIte, hk2, h_o, ↓reduceIte, h_e]
        exact Real.toNNReal_mono (hb_le_a (Fin.mk_lt_mk.mpr (by omega)))
    · have hM : 0 < M := by omega
      have hk_e : k % 2 ≠ 0 := by omega
      simp only [hk1, ↓reduceDIte, hk2, hk_e, ↓reduceIte, hM]
      rw [show (⟨k / 2, by omega⟩ : Fin M) = ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩ from
        Fin.ext (show k / 2 = M - 1 by omega)]
    · exfalso; omega
    · simp only [hk1, ↓reduceDIte, hk2]
      exact le_rfl
  have hind_nat := isPreBrownianReal_eval_canonicalWienerMeasure.hasIndepIncrements.nat hgrid_mono
  have hind_ord : iIndepFun
      (fun (i : Fin M) (γ : C(ℝ≥0, ℝ)) ↦
        γ (b0 (p_ord i)).toNNReal - γ (a0 (p_ord i)).toNNReal) canonicalWienerMeasure := by
    refine (hind_nat.precomp (fun i j h ↦ Fin.ext (by dsimp at h; omega) :
      Function.Injective (fun i : Fin M ↦ 2 * i.val))).congr fun i ↦ .of_forall fun γ ↦ ?_
    have hiM := i.isLt
    have h2i : 2 * i.val < 2 * M := by omega
    have h2i1 : 2 * i.val + 1 < 2 * M := by omega
    have ha_eq : grid (2 * i.val) = (a0 (p_ord i)).toNNReal := by
      have h_e : (2 * i.val) % 2 = 0 := by omega
      simp only [grid, h2i, ↓reduceDIte, h_e, ↓reduceIte]
      rw [show (⟨(2 * i.val) / 2, by omega⟩ : Fin M) = i from
        Fin.ext (show (2 * i.val) / 2 = i.val by omega)]
    have hb_eq : grid (2 * i.val + 1) = (b0 (p_ord i)).toNNReal := by
      have h_o : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simp only [grid, h2i1, ↓reduceDIte, h_o, ↓reduceIte]
      rw [show (⟨(2 * i.val + 1) / 2, by omega⟩ : Fin M) = i from
        Fin.ext (show (2 * i.val + 1) / 2 = i.val by omega)]
    simp [ha_eq, hb_eq]
  let equivM : (Fin K × Fin (N + 1)) ≃ Fin M := idxEquiv.trans σ.symm
  refine (hind_ord.precomp equivM.injective).congr fun p ↦ .of_forall fun γ ↦ ?_
  have hp_eq : p_ord (equivM p) = p := by
    dsimp only [p_ord, equivM, Equiv.trans_apply]; simp
  simp [hp_eq, a0, b0]

private lemma canonicalWienerMeasure_hasLaw_wienerAiryQuadIntegral_pi_of_endpoints
    {K : ℕ} (A B : Fin K → ℝ) (hAB : ∀ m, 0 ≤ A m ∧ A m < B m)
    (hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (Ioo (A m₁) (B m₁)) (Ioo (A m₂) (B m₂))))
    (u : Fin K → AiryFormSpace)
    (hu_end : ∀ m, airyEval (u m) (A m) = 0 ∧ airyEval (u m) (B m) = 0) :
    HasLaw
      (fun (γ : C(ℝ≥0, ℝ)) m ↦ wienerAiryQuadIntegral (fun x ↦ γ x.toNNReal) (A m) (B m) (u m))
      (Measure.pi fun m ↦ gaussianReal 0
        ⟨(1 / 4 : ℝ) * ∫ x in (A m)..(B m), airyEval (u m) x ^ 4,
          mul_nonneg (by norm_num)
            (intervalIntegral.integral_nonneg (hAB m).2.le fun _ _ ↦ by positivity)⟩)
      canonicalWienerMeasure := by
  let μ : Measure C(ℝ≥0, ℝ) := canonicalWienerMeasure
  let hW := isPreBrownianReal_eval_canonicalWienerMeasure
  let v (m : Fin K) : ℝ≥0 :=
    ⟨(1 / 4 : ℝ) * ∫ x in (A m)..(B m), airyEval (u m) x ^ 4,
      mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg (hAB m).2.le fun _ _ ↦ by positivity)⟩
  let I_fn : C(ℝ≥0, ℝ) → (Fin K → ℝ) :=
    fun γ m ↦ wienerAiryQuadIntegral (fun x ↦ γ x.toNNReal) (A m) (B m) (u m)
  let t (N : ℕ) (m : Fin K) (k : ℕ) : ℝ :=
    A m + (k : ℝ) / ((N + 1 : ℕ) : ℝ) * (B m - A m)
  have ht_nonneg (N : ℕ) (m : Fin K) (k : ℕ) : 0 ≤ t N m k := by
    have hlen : 0 ≤ B m - A m := sub_nonneg.mpr (hAB m).2.le
    dsimp only [t]; exact add_nonneg (hAB m).1 (mul_nonneg (by positivity) hlen)
  have ht_lt (N : ℕ) (m : Fin K) (j : Fin (N + 1)) : t N m j.val < t N m (j.val + 1) := by
    dsimp only [t]; have hlen : 0 < B m - A m := sub_pos.mpr (hAB m).2
    have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlt' : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j.val
    gcongr
  let τ (N : ℕ) (m : Fin K) (k : ℕ) : ℝ≥0 := (t N m k).toNNReal
  have hτ_coe (N : ℕ) (m : Fin K) (k : ℕ) : (τ N m k : ℝ) = t N m k :=
    Real.coe_toNNReal _ (ht_nonneg N m k)
  let S (N : ℕ) (γ : C(ℝ≥0, ℝ)) (m : Fin K) : ℝ :=
    (1 / 2 : ℝ) * ∑ j : Fin (N + 1),
      (airyEval (u m) (t N m j.val)) ^ 2 * (γ (τ N m (j.val + 1)) - γ (τ N m j.val))
  have hS_meas (N : ℕ) : Measurable (S N) :=
    measurable_pi_iff.mpr fun m ↦ measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((ContinuousMap.measurable_eval _).sub
        (ContinuousMap.measurable_eval _)))
  have hS_tend (γ : C(ℝ≥0, ℝ)) : Tendsto (fun N ↦ S N γ) atTop (𝓝 (I_fn γ)) := by
    rw [tendsto_pi_nhds]
    intro m
    have hS_eq (N : ℕ) : S N γ m =
        -∑ j : Fin (N + 1), γ (τ N m (j.val + 1)) *
          ∫ x in Ioc (t N m j.val) (t N m (j.val + 1)),
            airyEval (u m) x * (airyDeriv (u m) : ℝ → ℝ) x := by
      let a : Fin (N + 2) → ℝ := fun k ↦ (airyEval (u m) (t N m k.val)) ^ 2
      let w : Fin (N + 2) → ℝ := fun k ↦ γ (τ N m k.val)
      have ha0 : a 0 = 0 := by simp [a, t, (hu_end m).1]
      have haN : a (Fin.last (N + 1)) = 0 := by
        have hlast : t N m (N + 1) = B m := by
          dsimp only [t]; have hd : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [div_self hd, one_mul]; ring
        simp [a, hlast, (hu_end m).2]
      have hleft : S N γ m =
          (1 / 2 : ℝ) * ∑ j : Fin (N + 1), a j.castSucc * (w j.succ - w j.castSucc) := rfl
      rw [hleft, fin_sum_by_parts ha0 haN, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiff := airyEval_sq_sub_eq_integral (u m) (ht_nonneg N m j.val) (ht_lt N m j).le
      dsimp only [a, w, Fin.val_succ, Fin.val_castSucc]; rw [hdiff]; ring
    have hlim := (tendsto_riemannSum_mul_integral (hAB m).2
      (γ.continuous.comp continuous_real_toNNReal).continuousOn
      (integrableOn_airyEval_mul_airyDeriv (u m) (hAB m).1) true).neg
    rw [← intervalIntegral.integral_of_le (hAB m).2.le] at hlim
    dsimp only [I_fn]; rw [wienerAiryQuadIntegral_def]
    refine hlim.congr fun N ↦ ?_
    rw [hS_eq N]
    simp [τ, t]
  have hI_meas : Measurable I_fn :=
    measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr hS_tend)
  refine ⟨hI_meas.aemeasurable, ?_⟩
  have _ : ∀ m : Fin K, IsFiniteMeasure (gaussianReal 0 (v m)) := fun _ ↦ inferInstance
  refine charFunDual_eq_pi_iff.mp fun L ↦ ?_
  have hS_char (N : ℕ) :
      charFunDual (μ.map (S N)) L =
        Complex.exp (-((∑ m : Fin K, (L (Pi.single m 1)) ^ 2 *
          ((1 / 4 : ℝ) * ∑ j : Fin (N + 1), (airyEval (u m) (t N m j.val)) ^ 4 *
            (t N m (j.val + 1) - t N m j.val))) : ℝ) / 2) := by
    let dW (p : Fin K × Fin (N + 1)) (γ : C(ℝ≥0, ℝ)) : ℝ :=
      γ (τ N p.1 (p.2.val + 1)) - γ (τ N p.1 p.2.val)
    have hind_dW : iIndepFun dW μ :=
      iIndepFun_increments_of_pairwise_disjoint (N := N) A B hAB hdisj
    have hdW_law (p : Fin K × Fin (N + 1)) :
        HasLaw (dW p)
          (gaussianReal 0 (nnDist (τ N p.1 (p.2.val + 1) : ℝ) (τ N p.1 p.2.val : ℝ))) μ :=
      hW.hasLaw_sub (τ N p.1 (p.2.val + 1)) (τ N p.1 p.2.val)
    have hvec_gauss : HasGaussianLaw (fun (γ : C(ℝ≥0, ℝ)) p ↦ dW p γ) μ :=
      hind_dW.hasGaussianLaw fun p ↦ (hdW_law p).hasGaussianLaw
    let linS : ((Fin K × Fin (N + 1)) → ℝ) →L[ℝ] (Fin K → ℝ) :=
      { toFun := fun v m ↦ (1 / 2 : ℝ) * ∑ j : Fin (N + 1),
          (airyEval (u m) (t N m j.val)) ^ 2 * v (m, j)
        map_add' := fun x y ↦ by ext m; simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          ext m; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum, mul_left_comm, Finset.mul_sum]
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        cont := continuous_pi fun m ↦ continuous_const.mul (continuous_finsetSum Finset.univ
          fun j _ ↦ continuous_const.mul (continuous_apply (m, j))) }
    have hS_gauss : HasGaussianLaw (S N) μ := by
      rw [show S N = fun γ ↦ linS (fun p ↦ dW p γ) from rfl]
      exact hvec_gauss.map_fun linS
    let c (m : Fin K) : ℝ := L (Pi.single m 1)
    let w (p : Fin K × Fin (N + 1)) : ℝ :=
      c p.1 * (1 / 2 : ℝ) * (airyEval (u p.1) (t N p.1 p.2.val)) ^ 2
    have hLS_eq (γ : C(ℝ≥0, ℝ)) : L (S N γ) = ∑ p : Fin K × Fin (N + 1), w p * dW p γ := by
      have hdecomp : S N γ = ∑ m : Fin K, S N γ m • Pi.single m (1 : ℝ) := by
        ext k; simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hdecomp, map_sum]
      simp_rw [map_smul, smul_eq_mul]
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      dsimp only [S, c, w, dW]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmean : ∫ γ, L (S N γ) ∂μ = 0 := by
      simp_rw [hLS_eq]
      rw [integral_finsetSum _ fun p _ ↦
        (hdW_law p).hasGaussianLaw.integrable.const_mul (w p)]
      refine Finset.sum_eq_zero fun p _ ↦ ?_
      rw [integral_const_mul, (hdW_law p).integral_eq, integral_id_gaussianReal, mul_zero]
    have hmem2 (p : Fin K × Fin (N + 1)) : MemLp (fun γ ↦ w p * dW p γ) 2 μ :=
      (hdW_law p).hasGaussianLaw.memLp_two.const_mul (w p)
    have hvar : Var[fun γ ↦ L (S N γ); μ] =
        ∑ m : Fin K, c m ^ 2 * ((1 / 4 : ℝ) * ∑ j : Fin (N + 1),
          (airyEval (u m) (t N m j.val)) ^ 4 * (t N m (j.val + 1) - t N m j.val)) := by
      simp_rw [hLS_eq]
      rw [variance_fun_sum hmem2]
      have hcov0 (p₁ p₂ : Fin K × Fin (N + 1)) (hp : p₁ ≠ p₂) :
          cov[fun γ ↦ w p₁ * dW p₁ γ, fun γ ↦ w p₂ * dW p₂ γ; μ] = 0 :=
        ((hind_dW.indepFun hp).comp (measurable_const_mul (w p₁))
          (measurable_const_mul (w p₂))).covariance_eq_zero (hmem2 p₁) (hmem2 p₂)
      have hdiag (p : Fin K × Fin (N + 1)) :
          cov[fun γ ↦ w p * dW p γ, fun γ ↦ w p * dW p γ; μ] =
            w p ^ 2 * (t N p.1 (p.2.val + 1) - t N p.1 p.2.val) := by
        rw [covariance_self (hmem2 p).aemeasurable,
          variance_const_mul, (hdW_law p).variance_eq, variance_id_gaussianReal,
          coe_nnDist, Real.dist_eq, hτ_coe, hτ_coe,
          abs_of_nonneg (sub_nonneg.mpr (ht_lt N p.1 p.2).le)]
      have hsum1 : ∑ p₁ : Fin K × Fin (N + 1), ∑ p₂ : Fin K × Fin (N + 1),
          cov[fun γ ↦ w p₁ * dW p₁ γ, fun γ ↦ w p₂ * dW p₂ γ; μ] =
          ∑ p : Fin K × Fin (N + 1), w p ^ 2 * (t N p.1 (p.2.val + 1) - t N p.1 p.2.val) :=
        Finset.sum_congr rfl fun p₁ _ ↦ by
          rw [Finset.sum_eq_single p₁ (fun p₂ _ hne ↦ hcov0 p₁ p₂ hne.symm)
            (fun h ↦ (h (Finset.mem_univ p₁)).elim), hdiag p₁]
      rw [hsum1, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; ring
    rw [hS_gauss.charFunDual_map_eq_fun L, hmean, Complex.ofReal_zero, zero_mul, zero_sub, hvar]
    dsimp only [c]; rw [neg_div]
  have hLHS : Tendsto (fun N ↦ charFunDual (μ.map (S N)) L) atTop
      (𝓝 (charFunDual (μ.map I_fn) L)) := by
    have hcf_int (N : ℕ) : charFunDual (μ.map (S N)) L =
        ∫ γ, Complex.exp ((L (S N γ) : ℂ) * Complex.I) ∂μ := by
      rw [charFunDual_apply, integral_map (hS_meas N).aemeasurable (by fun_prop)]
    have hI_int : charFunDual (μ.map I_fn) L =
        ∫ γ, Complex.exp ((L (I_fn γ) : ℂ) * Complex.I) ∂μ := by
      rw [charFunDual_apply, integral_map hI_meas.aemeasurable (by fun_prop)]
    simp_rw [hcf_int, hI_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (by fun_prop : Measurable (fun γ ↦
        Complex.exp ((L (S N γ) : ℂ) * Complex.I))).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (Eventually.of_forall fun γ ↦ (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp L.continuous).mul
          continuous_const)).continuousAt.tendsto.comp (hS_tend γ))
  have hRHS_lim (m : Fin K) :
      Tendsto (fun N ↦ (1 / 4 : ℝ) * ∑ j : Fin (N + 1),
          (airyEval (u m) (t N m j.val)) ^ 4 * (t N m (j.val + 1) - t N m j.val))
        atTop (𝓝 (v m : ℝ)) := by
    dsimp only [v, NNReal.coe_mk]
    refine tendsto_const_nhds.mul ?_
    have hcont4 : ContinuousOn (fun x ↦ airyEval (u m) x ^ 4) (Icc (A m) (B m)) :=
      ((continuousOn_airyEval (u m)).pow 4).mono fun _ (hx : _ ∈ Icc (A m) (B m)) ↦
        (hAB m).1.trans hx.1
    have hlim := tendsto_riemannSum_mul_integral (hAB m).2 hcont4
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioc])) false
    simp_rw [mul_one, ← intervalIntegral.integral_of_le (hAB m).2.le] at hlim
    refine hlim.congr' (Eventually.of_forall fun N ↦ ?_)
    have hpart : ∑ j : Fin (N + 1), (airyEval (u m) (t N m j.val)) ^ 4 *
        (t N m (j.val + 1) - t N m j.val) =
        ∑ j : Fin (N + 1), airyEval (u m) (t N m j.val) ^ 4 *
          ∫ _ in Ioc (t N m j.val) (t N m (j.val + 1)), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (ht_lt N m j).le), mul_one]
    simpa [t] using hpart.symm
  have hRHS : Tendsto (fun N ↦ charFunDual (μ.map (S N)) L) atTop
      (𝓝 (Complex.exp (-((∑ m : Fin K, (L (Pi.single m 1)) ^ 2 * (v m : ℝ)) : ℝ) / 2))) := by
    simp_rw [hS_char]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.comp (continuous_finsetSum Finset.univ fun m _ ↦
        continuous_const.mul (continuous_apply m))).neg.div_const 2).continuousAt.tendsto.comp
        (tendsto_pi_nhds.mpr hRHS_lim))
  have hI_cf := tendsto_nhds_unique hLHS hRHS
  rw [hI_cf]
  have hfac (m : Fin K) :
      charFunDual (gaussianReal 0 (v m)) (L.comp (.single ℝ (fun _ : Fin K ↦ ℝ) m)) =
        Complex.exp (-(((L (Pi.single m 1)) ^ 2 * (v m : ℝ) : ℝ) : ℂ) / 2) := by
    let M : StrongDual ℝ ℝ := L.comp (.single ℝ (fun _ : Fin K ↦ ℝ) m)
    rw [charFunDual_eq_charFun_map_one M, gaussianReal_map_continuousLinearMap M,
      charFun_gaussianReal]
    simp only [map_zero, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
      Complex.ofReal_one, one_pow, mul_one, NNReal.coe_mul,
      Real.coe_toNNReal _ (sq_nonneg _)]
    rw [neg_div]
    rfl
  have hprod :
      Complex.exp (-((∑ m : Fin K, (L (Pi.single m 1)) ^ 2 * (v m : ℝ)) : ℝ) / 2) =
        ∏ m : Fin K,
          charFunDual (gaussianReal 0 (v m)) (L.comp (.single ℝ (fun _ : Fin K ↦ ℝ) m)) := by
    rw [Finset.prod_congr rfl fun m _ ↦ hfac m, ← Complex.exp_sum, ← Finset.sum_div]
    simp only [Complex.ofReal_sum, Finset.sum_neg_distrib]
  exact hprod

/-! ### Elementary sum-of-squares helpers -/

private lemma sum_range_sq_mul_six (n : ℕ) :
    6 * ∑ j ∈ Finset.range (n + 1), (j : ℝ) ^ 2 = (n : ℝ) * (n + 1) * (2 * n + 1) := by
  induction n with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

private lemma sum_fin_sub_div_sq_ge (K : ℕ) :
    1 / 3 - 1 / ((K : ℝ) + 1) ≤
      (1 / ((K + 1 : ℕ) : ℝ)) *
        ∑ m : Fin (K + 1), (1 - ((m.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ 2 := by
  have hKpos : (0 : ℝ) < ((K + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K)
  have hsum_eq :
      ∑ m : Fin (K + 1), (1 - ((m.val + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ 2 =
        (((K + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (K + 1), (j : ℝ) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun m ↦ (1 - ((m + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ 2)]
    have hterm (m : ℕ) (hm : m ∈ Finset.range (K + 1)) :
        (1 - ((m + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ)) ^ 2 =
          (((K + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ((K - m : ℕ) : ℝ) ^ 2 := by
      have hsub : ((K + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ) = ((K - m : ℕ) : ℝ) := by
        rw [Nat.cast_sub (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]; push_cast; ring
      rw [show (1 : ℝ) - ((m + 1 : ℕ) : ℝ) / ((K + 1 : ℕ) : ℝ) =
          (((K + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) / ((K + 1 : ℕ) : ℝ) by
        field_simp [hKpos.ne'], hsub, div_pow]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    congr 1
    rw [← Finset.sum_range_reflect (fun j ↦ (j : ℝ) ^ 2) (K + 1)]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [Nat.add_sub_cancel]
  rw [hsum_eq]
  have hsum6 := sum_range_sq_mul_six K
  have hlow : (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) ≥
      2 * ((K : ℝ) + 1) ^ 3 - 3 * ((K : ℝ) + 1) ^ 2 := by
    nlinarith [sq_nonneg ((K : ℝ) + 1)]
  have hmain : (1 / ((K + 1 : ℕ) : ℝ)) *
      ((((K + 1 : ℕ) : ℝ) ^ 2)⁻¹ * ∑ j ∈ Finset.range (K + 1), (j : ℝ) ^ 2) =
      (6 * ∑ j ∈ Finset.range (K + 1), (j : ℝ) ^ 2) / (6 * ((K : ℝ) + 1) ^ 3) := by
    push_cast; field_simp [hKpos.ne']
  rw [hmain, hsum6, le_div_iff₀ (by positivity)]
  have hK1 : ((K : ℝ) + 1) ≠ 0 := by positivity
  calc (1 / 3 - 1 / ((K : ℝ) + 1)) * (6 * ((K : ℝ) + 1) ^ 3)
      = 2 * ((K : ℝ) + 1) ^ 3 - 6 * ((K : ℝ) + 1) ^ 2 := by field_simp [hK1]; ring
    _ ≤ 2 * ((K : ℝ) + 1) ^ 3 - 3 * ((K : ℝ) + 1) ^ 2 := by linarith [sq_nonneg ((K : ℝ) + 1)]
    _ ≤ (K : ℝ) * ((K : ℝ) + 1) * (2 * (K : ℝ) + 1) := hlow

/-! ### Unit-L² flat-top trapezoid trial profiles on `[A, A + ℓ]` -/

private def trapHeight (ℓ δ : ℝ) : ℝ :=
  (Real.sqrt ((1 - (4 / 3 : ℝ) * δ) * ℓ))⁻¹

private def trapDeriv (A ℓ δ x : ℝ) : ℝ :=
  Set.indicator (Ioc A (A + δ * ℓ)) (fun _ ↦ trapHeight ℓ δ / (δ * ℓ)) x -
    Set.indicator (Ioc (A + ℓ - δ * ℓ) (A + ℓ)) (fun _ ↦ trapHeight ℓ δ / (δ * ℓ)) x

private def trapShape (A ℓ δ x : ℝ) : ℝ :=
  (trapHeight ℓ δ / (δ * ℓ)) *
    (min (max (x - A) 0) (δ * ℓ) - min (max (x - (A + ℓ - δ * ℓ)) 0) (δ * ℓ))

private lemma intervalIntegral_indicator_Ioc_const {p q x c : ℝ} (hp : 0 ≤ p) (hpq : p ≤ q)
    (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, Set.indicator (Ioc p q) (fun _ ↦ c) t =
      c * min (max (x - p) 0) (q - p) := by
  rw [intervalIntegral.integral_of_le hx, setIntegral_indicator measurableSet_Ioc]
  have hinter : Ioc 0 x ∩ Ioc p q = Ioc p (min x q) := by
    ext t; simp only [mem_inter_iff, mem_Ioc, le_min_iff]
    exact ⟨fun ⟨⟨_, h4⟩, h1, h2⟩ ↦ ⟨h1, h4, h2⟩,
      fun ⟨h1, h2, h3⟩ ↦ ⟨⟨hp.trans_lt h1, h2⟩, h1, h3⟩⟩
  rw [hinter, setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    ENNReal.toReal_ofReal']
  have hmax : max (min x q - p) 0 = min (max (x - p) 0) (q - p) := by
    rcases le_total x p with hxp | hpx
    · rw [min_eq_left (hxp.trans hpq), max_eq_right (sub_nonpos.mpr hxp)]
      exact (min_eq_left (sub_nonneg.mpr hpq)).symm
    · rw [max_eq_left (sub_nonneg.mpr hpx)]
      rcases le_total x q with hxq | hqx
      · rw [min_eq_left hxq, max_eq_left (sub_nonneg.mpr hpx), min_eq_left (by linarith)]
      · rw [min_eq_right hqx, max_eq_left (sub_nonneg.mpr hpq), min_eq_right (by linarith)]
  rw [hmax, mul_comm]

private lemma integrableOn_trapDeriv (A ℓ δ a b : ℝ) :
    IntegrableOn (trapDeriv A ℓ δ) (Ioc a b) volume := by
  have h1 : IntegrableOn (Set.indicator (Ioc A (A + δ * ℓ))
      (fun _ ↦ trapHeight ℓ δ / (δ * ℓ))) (Ioc a b) volume :=
    (integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator measurableSet_Ioc
  have h2 : IntegrableOn (Set.indicator (Ioc (A + ℓ - δ * ℓ) (A + ℓ))
      (fun _ ↦ trapHeight ℓ δ / (δ * ℓ))) (Ioc a b) volume :=
    (integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator measurableSet_Ioc
  exact h1.sub h2

private lemma integral_trapDeriv {A ℓ δ x : ℝ} (hA : 0 ≤ A) (hℓ : 0 < ℓ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 4) (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, trapDeriv A ℓ δ t = trapShape A ℓ δ x := by
  have hd : 0 < δ * ℓ := mul_pos hδ0 hℓ
  have h2d : 2 * (δ * ℓ) < ℓ := by nlinarith
  have hint1 : IntervalIntegrable
      (Set.indicator (Ioc A (A + δ * ℓ)) (fun _ ↦ trapHeight ℓ δ / (δ * ℓ))) volume 0 x :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hx |>.mpr
      ((integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator measurableSet_Ioc)
  have hint2 : IntervalIntegrable
      (Set.indicator (Ioc (A + ℓ - δ * ℓ) (A + ℓ)) (fun _ ↦ trapHeight ℓ δ / (δ * ℓ)))
      volume 0 x :=
    intervalIntegrable_iff_integrableOn_Ioc_of_le hx |>.mpr
      ((integrableOn_const (hs := by simp [Real.volume_Ioc])).indicator measurableSet_Ioc)
  dsimp only [trapDeriv]
  rw [intervalIntegral.integral_sub hint1 hint2,
    intervalIntegral_indicator_Ioc_const hA (by linarith) hx,
    intervalIntegral_indicator_Ioc_const (by linarith) (by linarith) hx]
  dsimp only [trapShape]
  have h1 : A + δ * ℓ - A = δ * ℓ := by ring
  have h2 : A + ℓ - (A + ℓ - δ * ℓ) = δ * ℓ := by ring
  rw [h1, h2, mul_sub]

private lemma trapShape_eq_left {A ℓ δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hℓ : 0 < ℓ)
    (hx1 : A ≤ x) (hx2 : x ≤ A + δ * ℓ) :
    trapShape A ℓ δ x = (trapHeight ℓ δ / (δ * ℓ)) * (x - A) := by
  have hd : 0 < δ * ℓ := mul_pos hδ0 hℓ
  have h2d : 2 * (δ * ℓ) < ℓ := by nlinarith
  dsimp only [trapShape]
  rw [max_eq_left (by linarith), min_eq_left (by linarith),
    max_eq_right (by linarith : x - (A + ℓ - δ * ℓ) ≤ 0), min_eq_left hd.le, sub_zero]

private lemma trapShape_eq_mid {A ℓ δ x : ℝ} (hδ0 : 0 < δ) (hℓ : 0 < ℓ)
    (hx1 : A + δ * ℓ ≤ x) (hx2 : x ≤ A + ℓ - δ * ℓ) :
    trapShape A ℓ δ x = trapHeight ℓ δ := by
  have hd : 0 < δ * ℓ := mul_pos hδ0 hℓ
  dsimp only [trapShape]
  rw [max_eq_left (by linarith), min_eq_right (by linarith : δ * ℓ ≤ x - A),
    max_eq_right (by linarith : x - (A + ℓ - δ * ℓ) ≤ 0), min_eq_left hd.le, sub_zero]
  field_simp [hd.ne']

private lemma trapShape_eq_right {A ℓ δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hℓ : 0 < ℓ)
    (hx1 : A + ℓ - δ * ℓ ≤ x) (hx2 : x ≤ A + ℓ) :
    trapShape A ℓ δ x = (trapHeight ℓ δ / (δ * ℓ)) * (A + ℓ - x) := by
  have hd : 0 < δ * ℓ := mul_pos hδ0 hℓ
  have h2d : 2 * (δ * ℓ) < ℓ := by nlinarith
  dsimp only [trapShape]
  rw [max_eq_left (by linarith), min_eq_right (by linarith : δ * ℓ ≤ x - A),
    max_eq_left (by linarith), min_eq_left (by linarith)]
  congr 1; ring

private lemma trapShape_bounds {A ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (x : ℝ) : 0 ≤ trapShape A ℓ δ x ∧ trapShape A ℓ δ x ≤ trapHeight ℓ δ := by
  have hd : 0 < δ * ℓ := mul_pos hδ0 hℓ
  have hh : 0 < trapHeight ℓ δ :=
    inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by linarith) hℓ))
  have h2d : 2 * (δ * ℓ) < ℓ := by nlinarith
  by_cases h1 : x ≤ A
  · have : trapShape A ℓ δ x = 0 := by
      dsimp only [trapShape]
      rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left hd.le, sub_self,
        mul_zero]
    rw [this]; exact ⟨le_rfl, hh.le⟩
  · push Not at h1
    by_cases h2 : x ≤ A + δ * ℓ
    · rw [trapShape_eq_left hδ0 hδ1 hℓ h1.le h2]
      refine ⟨mul_nonneg (div_nonneg hh.le hd.le) (by linarith), ?_⟩
      calc (trapHeight ℓ δ / (δ * ℓ)) * (x - A)
          ≤ (trapHeight ℓ δ / (δ * ℓ)) * (δ * ℓ) :=
            mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hh.le hd.le)
        _ = trapHeight ℓ δ := div_mul_cancel₀ _ hd.ne'
    · push Not at h2
      by_cases h3 : x ≤ A + ℓ - δ * ℓ
      · rw [trapShape_eq_mid hδ0 hℓ h2.le h3]; exact ⟨hh.le, le_rfl⟩
      · push Not at h3
        by_cases h4 : x ≤ A + ℓ
        · rw [trapShape_eq_right hδ0 hδ1 hℓ h3.le h4]
          refine ⟨mul_nonneg (div_nonneg hh.le hd.le) (by linarith), ?_⟩
          calc (trapHeight ℓ δ / (δ * ℓ)) * (A + ℓ - x)
              ≤ (trapHeight ℓ δ / (δ * ℓ)) * (δ * ℓ) :=
                mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hh.le hd.le)
            _ = trapHeight ℓ δ := div_mul_cancel₀ _ hd.ne'
        · push Not at h4
          have : trapShape A ℓ δ x = 0 := by
            dsimp only [trapShape]
            rw [max_eq_left (by linarith), min_eq_right (by linarith : δ * ℓ ≤ x - A),
              max_eq_left (by linarith), min_eq_right (by linarith : δ * ℓ ≤ x - (A + ℓ - δ * ℓ)),
              sub_self, mul_zero]
          rw [this]; exact ⟨le_rfl, hh.le⟩

private lemma trapShape_eq_zero_of_le {A ℓ δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hℓ : 0 < ℓ)
    (hx : x ≤ A) : trapShape A ℓ δ x = 0 := by
  have hd : 0 < δ * ℓ := mul_pos hδ0 hℓ
  have h2d : 2 * (δ * ℓ) < ℓ := by nlinarith
  dsimp only [trapShape]
  rw [max_eq_right (by linarith), max_eq_right (by linarith), min_eq_left hd.le, sub_self,
    mul_zero]

private lemma trapShape_eq_zero_of_ge {A ℓ δ x : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) (hℓ : 0 < ℓ)
    (hx : A + ℓ ≤ x) : trapShape A ℓ δ x = 0 := by
  have hd : 0 < δ * ℓ := mul_pos hδ0 hℓ
  have h2d : 2 * (δ * ℓ) < ℓ := by nlinarith
  dsimp only [trapShape]
  rw [max_eq_left (by linarith), min_eq_right (by linarith : δ * ℓ ≤ x - A),
    max_eq_left (by linarith), min_eq_right (by linarith : δ * ℓ ≤ x - (A + ℓ - δ * ℓ)),
    sub_self, mul_zero]

private lemma abs_trapDeriv_le {A ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4)
    (y : ℝ) :
    |trapDeriv A ℓ δ y| ≤
      Set.indicator (Ioc A (A + ℓ)) (fun _ ↦ trapHeight ℓ δ / (δ * ℓ)) y := by
  have hd : 0 < δ * ℓ := mul_pos hδ0 hℓ
  have h2d : 2 * (δ * ℓ) < ℓ := by nlinarith
  have hc : 0 ≤ trapHeight ℓ δ / (δ * ℓ) := by dsimp only [trapHeight]; positivity
  dsimp only [trapDeriv]
  by_cases hy1 : y ∈ Ioc A (A + δ * ℓ)
  · have hy2 : y ∉ Ioc (A + ℓ - δ * ℓ) (A + ℓ) := fun h ↦ by linarith [hy1.2, h.1]
    have hy : y ∈ Ioc A (A + ℓ) := ⟨hy1.1, by linarith [hy1.2]⟩
    rw [Set.indicator_of_mem hy1, Set.indicator_of_notMem hy2, Set.indicator_of_mem hy,
      sub_zero, abs_of_nonneg hc]
  · by_cases hy2 : y ∈ Ioc (A + ℓ - δ * ℓ) (A + ℓ)
    · have hy : y ∈ Ioc A (A + ℓ) := ⟨by linarith [hy2.1], hy2.2⟩
      rw [Set.indicator_of_notMem hy1, Set.indicator_of_mem hy2, Set.indicator_of_mem hy,
        zero_sub, abs_neg, abs_of_nonneg hc]
    · rw [Set.indicator_of_notMem hy1, Set.indicator_of_notMem hy2, sub_zero, abs_zero]
      by_cases hy : y ∈ Ioc A (A + ℓ)
      · rw [Set.indicator_of_mem hy]; exact hc
      · rw [Set.indicator_of_notMem hy]

private lemma memLp_trapDeriv {A ℓ δ : ℝ} (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    MemLp (trapDeriv A ℓ δ) 2 airyMeasure := by
  have hm : AEStronglyMeasurable (trapDeriv A ℓ δ) airyMeasure :=
    ((measurable_const.indicator measurableSet_Ioc).sub
      (measurable_const.indicator measurableSet_Ioc)).aestronglyMeasurable
  have hdom := memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet
    (trapHeight ℓ δ / (δ * ℓ)) (Or.inr (airyMeasure_Ioc_lt_top A (A + ℓ)).ne)
  exact hdom.mono' hm
    (Eventually.of_forall fun y ↦ Real.norm_eq_abs _ ▸ abs_trapDeriv_le hℓ hδ0 hδ1 y)

private lemma memLp_trapWeight {A ℓ δ : ℝ} (hA : 0 ≤ A) (hℓ : 0 < ℓ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 4) :
    MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) *
      ∫ t in (0 : ℝ)..x, ((memLp_trapDeriv (A := A) hℓ hδ0 hδ1).toLp (trapDeriv A ℓ δ) : ℝ → ℝ) t)
      2 airyMeasure := by
  let g : AiryL2 := (memLp_trapDeriv (A := A) hℓ hδ0 hδ1).toLp (trapDeriv A ℓ δ)
  have hprim (x : ℝ) (hx : 0 ≤ x) : ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t = trapShape A ℓ δ x := by
    have hae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] trapDeriv A ℓ δ :=
      ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc 0 x) ↦ ht.1) (MemLp.coeFn_toLp _)
    rw [intervalIntegral.integral_of_le hx, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le hx]
    exact integral_trapDeriv hA hℓ hδ0 hδ1 hx
  have hcont : Continuous (trapShape A ℓ δ) := by
    unfold trapShape; fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t) airyMeasure :=
    aestronglyMeasurable_airyMeasure_of_continuousOn
      (((Continuous.continuousOn (by fun_prop : Continuous fun x : ℝ ↦ Real.sqrt (1 + x))).mul
        hcont.continuousOn).congr (fun x hx ↦ by
        simp only [Pi.mul_apply, hprim x (le_of_lt hx)]))
  refine (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet
    (Real.sqrt (1 + (A + ℓ)) * trapHeight ℓ δ) (Or.inr (airyMeasure_Ioc_lt_top A (A + ℓ)).ne)).mono'
    hmeas ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    show ∫ t in (0 : ℝ)..x,
      ((memLp_trapDeriv (A := A) hℓ hδ0 hδ1).toLp (trapDeriv A ℓ δ) : ℝ → ℝ) t =
      trapShape A ℓ δ x from hprim x hx.le]
  have hbd := trapShape_bounds hℓ hδ0 hδ1 x (A := A)
  rw [abs_of_nonneg hbd.1]
  by_cases hmem : x ∈ Ioc A (A + ℓ)
  · rw [Set.indicator_of_mem hmem]
    exact mul_le_mul (Real.sqrt_le_sqrt (by linarith [hmem.2])) hbd.2 hbd.1 (Real.sqrt_nonneg _)
  · rw [Set.indicator_of_notMem hmem]
    rcases le_or_gt x A with hxA | hAx
    · rw [trapShape_eq_zero_of_le hδ0 hδ1 hℓ hxA, mul_zero]
    · have hge : A + ℓ ≤ x := not_lt.mp fun h ↦ hmem ⟨hAx, h.le⟩
      rw [trapShape_eq_zero_of_ge hδ0 hδ1 hℓ hge, mul_zero]

private def trapTrial {A ℓ δ : ℝ} (hA : 0 ≤ A) (hℓ : 0 < ℓ) (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    AiryFormSpace :=
  mkAiryFormSpace ((memLp_trapDeriv (A := A) hℓ hδ0 hδ1).toLp (trapDeriv A ℓ δ))
    (memLp_trapWeight hA hℓ hδ0 hδ1)

private lemma airyDeriv_trapTrial_ae {A ℓ δ : ℝ} (hA : 0 ≤ A) (hℓ : 0 < ℓ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 4) :
    (airyDeriv (trapTrial hA hℓ hδ0 hδ1) : ℝ → ℝ) =ᵐ[airyMeasure] trapDeriv A ℓ δ := by
  rw [trapTrial, airyDeriv_mkAiryFormSpace]; exact MemLp.coeFn_toLp _

private lemma airyEval_trapTrial {A ℓ δ x : ℝ} (hA : 0 ≤ A) (hℓ : 0 < ℓ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 4) (hx : 0 ≤ x) :
    airyEval (trapTrial hA hℓ hδ0 hδ1) x = trapShape A ℓ δ x := by
  rw [airyEval_def]
  have hae : (airyDeriv (trapTrial hA hℓ hδ0 hδ1) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)]
      trapDeriv A ℓ δ :=
    ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc 0 x) ↦ ht.1)
      (airyDeriv_trapTrial_ae hA hℓ hδ0 hδ1)
  rw [intervalIntegral.integral_of_le hx, integral_congr_ae hae,
    ← intervalIntegral.integral_of_le hx]
  exact integral_trapDeriv hA hℓ hδ0 hδ1 hx

private lemma integral_trapDeriv_sq {A ℓ δ : ℝ} (hA : 0 ≤ A) (hℓ : 0 < ℓ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 4) :
    ∫ x in Ioc A (A + ℓ), (airyDeriv (trapTrial hA hℓ hδ0 hδ1) : ℝ → ℝ) x ^ 2 =
      2 / (δ * (1 - (4 / 3 : ℝ) * δ) * ℓ ^ 2) := by
  let u := trapTrial hA hℓ hδ0 hδ1
  let d : ℝ := δ * ℓ; let h : ℝ := trapHeight ℓ δ
  have hd : 0 < d := mul_pos hδ0 hℓ
  have h2d : 2 * d < ℓ := by dsimp only [d]; nlinarith
  have hh : 0 < h := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by linarith) hℓ))
  have hae : (fun x ↦ (airyDeriv u : ℝ → ℝ) x ^ 2) =ᵐ[volume.restrict (Ioc A (A + ℓ))]
      fun x ↦ trapDeriv A ℓ δ x ^ 2 :=
    (ae_restrict_of_airyMeasure (fun (x : ℝ) (hx : x ∈ Ioc A (A + ℓ)) ↦ hA.trans_lt hx.1)
      (airyDeriv_trapTrial_ae hA hℓ hδ0 hδ1)).mono fun _ hx ↦ congrArg (· ^ 2) hx
  rw [integral_congr_ae hae]
  let pt : ℕ → ℝ := fun k ↦ if k = 0 then A else if k = 1 then A + d else
    if k = 2 then A + ℓ - d else A + ℓ
  have hpt_mono : Monotone pt := monotone_nat_of_le_succ fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [pt]; linarith
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [pt]; linarith
      · rcases eq_or_ne k 2 with rfl | hk2
        · simp [pt]; linarith
        · simp [pt, hk0, hk1, hk2]
  have hint_all : IntegrableOn (fun x ↦ trapDeriv A ℓ δ x ^ 2) (Ioc (pt 0) (pt 3)) volume := by
    simp only [pt, ↓reduceIte]
    exact (integrableOn_const (C := (h / d) ^ 2) (hs := by simp [Real.volume_Ioc])).mono'
      ((measurable_const.indicator measurableSet_Ioc).sub
        (measurable_const.indicator measurableSet_Ioc) |>.pow_const 2 |>.aestronglyMeasurable)
      (Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hy := abs_trapDeriv_le (A := A) hℓ hδ0 hδ1 y
        have : |trapDeriv A ℓ δ y| ≤ h / d := hy.trans (by
          by_cases hm : y ∈ Ioc A (A + ℓ)
          · rw [Set.indicator_of_mem hm]
          · rw [Set.indicator_of_notMem hm]; exact div_nonneg hh.le hd.le)
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) this 2)
  have hpart := setIntegral_Ioc_partition hpt_mono hint_all
  simp only [pt, ↓reduceIte, Fin.sum_univ_three] at hpart
  have hpart' : ∫ x in Ioc A (A + ℓ), trapDeriv A ℓ δ x ^ 2 =
      (∫ x in Ioc A (A + d), trapDeriv A ℓ δ x ^ 2) +
        (∫ x in Ioc (A + d) (A + ℓ - d), trapDeriv A ℓ δ x ^ 2) +
        ∫ x in Ioc (A + ℓ - d) (A + ℓ), trapDeriv A ℓ δ x ^ 2 := by
    simpa [pt, add_assoc] using hpart
  have h1 : ∫ x in Ioc A (A + d), trapDeriv A ℓ δ x ^ 2 = (h / d) ^ 2 * d := by
    have hcongr1 : Set.EqOn (fun x ↦ trapDeriv A ℓ δ x ^ 2) (fun _ ↦ (h / d) ^ 2) (Ioc A (A + d)) :=
      fun x hx ↦ by
        dsimp only [trapDeriv, d, h]
        rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (fun h' ↦ by linarith [hx.2, h'.1]),
          sub_zero]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr1, setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have h2 : ∫ x in Ioc (A + d) (A + ℓ - d), trapDeriv A ℓ δ x ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      dsimp only [trapDeriv, d]
      rw [Set.indicator_of_notMem (fun h' ↦ by linarith [hx.1, h'.2]),
        Set.indicator_of_notMem (fun h' ↦ by linarith [hx.2, h'.1]), sub_self, zero_pow two_ne_zero]
  have h3 : ∫ x in Ioc (A + ℓ - d) (A + ℓ), trapDeriv A ℓ δ x ^ 2 = (h / d) ^ 2 * d := by
    have hcongr3 : Set.EqOn (fun x ↦ trapDeriv A ℓ δ x ^ 2) (fun _ ↦ (h / d) ^ 2)
        (Ioc (A + ℓ - d) (A + ℓ)) := fun x hx ↦ by
      dsimp only [trapDeriv, d, h]
      rw [Set.indicator_of_notMem (fun h' ↦ by linarith [hx.1, h'.2]),
        Set.indicator_of_mem hx, zero_sub, neg_sq]
    rw [setIntegral_congr_fun measurableSet_Ioc hcongr3, setIntegral_const, smul_eq_mul,
      measureReal_def, Real.volume_Ioc, ENNReal.toReal_ofReal (by linarith)]; ring
  have h_simp : (h / d) ^ 2 * d + 0 + (h / d) ^ 2 * d = 2 * h ^ 2 / d := by
    field_simp [hd.ne']; ring
  have hh2 : h ^ 2 = ((1 - (4 / 3 : ℝ) * δ) * ℓ)⁻¹ := by
    dsimp only [h, trapHeight]; rw [inv_pow, Real.sq_sqrt (by nlinarith)]
  rw [hpart', h1, h2, h3, h_simp, hh2]
  dsimp only [d]; have hden : (1 - (4 / 3 : ℝ) * δ) ≠ 0 := by linarith
  field_simp [hℓ.ne', hδ0.ne', hden]

private lemma norm_airyFormInclusion_trapTrial_sq {A ℓ δ : ℝ} (hA : 0 ≤ A) (hℓ : 0 < ℓ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    ‖airyFormInclusion (trapTrial hA hℓ hδ0 hδ1)‖ ^ 2 = 1 := by
  let u := trapTrial hA hℓ hδ0 hδ1
  let d : ℝ := δ * ℓ; let h : ℝ := trapHeight ℓ δ
  have hd : 0 < d := mul_pos hδ0 hℓ
  have h2d : 2 * d < ℓ := by dsimp only [d]; nlinarith
  have hae : (fun x ↦ airyEval u x ^ 2) =ᵐ[airyMeasure]
      Set.indicator (Ioc A (A + ℓ)) (fun x ↦ trapShape A ℓ δ x ^ 2) := by
    filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
    rw [airyEval_trapTrial hA hℓ hδ0 hδ1 hx.le]
    by_cases hm : x ∈ Ioc A (A + ℓ)
    · rw [Set.indicator_of_mem hm]
    · rw [Set.indicator_of_notMem hm]
      rcases le_or_gt x A with hxA | hAx
      · rw [trapShape_eq_zero_of_le hδ0 hδ1 hℓ hxA, zero_pow two_ne_zero]
      · rw [trapShape_eq_zero_of_ge hδ0 hδ1 hℓ (not_lt.mp fun h' ↦ hm ⟨hAx, h'.le⟩),
          zero_pow two_ne_zero]
  rw [← integral_airyEval_sq u, integral_congr_ae hae, integral_indicator measurableSet_Ioc,
    airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr fun _ (hx : _ ∈ Ioc A (A + ℓ)) ↦ hA.trans_lt hx.1]
  let pt : ℕ → ℝ := fun k ↦ if k = 0 then A else if k = 1 then A + d else
    if k = 2 then A + ℓ - d else A + ℓ
  have hpt_mono : Monotone pt := monotone_nat_of_le_succ fun k ↦ by
    rcases eq_or_ne k 0 with rfl | hk0
    · simp [pt]; linarith
    · rcases eq_or_ne k 1 with rfl | hk1
      · simp [pt]; linarith
      · rcases eq_or_ne k 2 with rfl | hk2
        · simp [pt]; linarith
        · simp [pt, hk0, hk1, hk2]
  have hcont2 : Continuous (fun x ↦ trapShape A ℓ δ x ^ 2) := by
    unfold trapShape; fun_prop
  have hint_all : IntegrableOn (fun x ↦ trapShape A ℓ δ x ^ 2) (Ioc (pt 0) (pt 3)) volume := by
    simp only [pt, ↓reduceIte]
    exact hcont2.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hpart := setIntegral_Ioc_partition hpt_mono hint_all
  simp only [pt, ↓reduceIte, Fin.sum_univ_three] at hpart
  have hpart' : ∫ x in Ioc A (A + ℓ), trapShape A ℓ δ x ^ 2 =
      (∫ x in Ioc A (A + d), trapShape A ℓ δ x ^ 2) +
        (∫ x in Ioc (A + d) (A + ℓ - d), trapShape A ℓ δ x ^ 2) +
        ∫ x in Ioc (A + ℓ - d) (A + ℓ), trapShape A ℓ δ x ^ 2 := by
    simpa [pt, add_assoc] using hpart
  have h1 : ∫ x in Ioc A (A + d), trapShape A ℓ δ x ^ 2 = (h / d) ^ 2 * (d ^ 3 / 3) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
      rw [trapShape_eq_left hδ0 hδ1 hℓ hx.1.le hx.2, mul_pow]),
      integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := A) (b := A + d)
      (f := fun t ↦ (t - A) ^ 3 / 3)
      (fun x _ ↦ (((hasDerivAt_id' x).sub_const A).pow 3 |>.div_const 3).congr_deriv
        (by simp only [Nat.add_one_sub_one]; ring))
      ((by fun_prop : Continuous fun x : ℝ ↦ (x - A) ^ 2).intervalIntegrable A (A + d))
    rw [hftc]; ring
  have h2 : ∫ x in Ioc (A + d) (A + ℓ - d), trapShape A ℓ δ x ^ 2 = h ^ 2 * (ℓ - 2 * d) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
      rw [trapShape_eq_mid hδ0 hℓ hx.1.le hx.2]),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]; ring
  have h3 : ∫ x in Ioc (A + ℓ - d) (A + ℓ), trapShape A ℓ δ x ^ 2 = (h / d) ^ 2 * (d ^ 3 / 3) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
      rw [trapShape_eq_right hδ0 hδ1 hℓ hx.1.le hx.2, mul_pow]),
      integral_const_mul, ← intervalIntegral.integral_of_le (by linarith)]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := A + ℓ - d) (b := A + ℓ)
      (f := fun t ↦ -(A + ℓ - t) ^ 3 / 3)
      (fun x _ ↦ (((((hasDerivAt_const x (A + ℓ)).sub (hasDerivAt_id' x)).pow 3).neg).div_const
        3).congr_deriv (by simp only [Pi.sub_apply, Nat.add_one_sub_one]; ring))
      ((by fun_prop : Continuous fun x : ℝ ↦ (A + ℓ - x) ^ 2).intervalIntegrable _ _)
    rw [hftc]; ring
  rw [hpart', h1, h2, h3]
  have hh2 : h ^ 2 = ((1 - (4 / 3 : ℝ) * δ) * ℓ)⁻¹ := by
    dsimp only [h, trapHeight]; rw [inv_pow, Real.sq_sqrt (by nlinarith)]
  have hcomb : (h / d) ^ 2 * (d ^ 3 / 3) + h ^ 2 * (ℓ - 2 * d) + (h / d) ^ 2 * (d ^ 3 / 3) =
      h ^ 2 * ((1 - (4 / 3 : ℝ) * δ) * ℓ) := by
    dsimp only [d]; field_simp [hd.ne', hδ0.ne', hℓ.ne']; ring
  rw [hcomb, hh2, inv_mul_cancel₀ (by nlinarith)]

private lemma integral_pow_four_trapTrial_pos_and_le {A ℓ δ : ℝ} (hA : 0 ≤ A) (hℓ : 0 < ℓ)
    (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4) :
    0 < ∫ x in A..(A + ℓ), airyEval (trapTrial hA hℓ hδ0 hδ1) x ^ 4 ∧
      ∫ x in A..(A + ℓ), airyEval (trapTrial hA hℓ hδ0 hδ1) x ^ 4 ≤
        ((1 - (4 / 3 : ℝ) * δ) ^ 2 * ℓ)⁻¹ := by
  let u := trapTrial hA hℓ hδ0 hδ1
  let d : ℝ := δ * ℓ; let h : ℝ := trapHeight ℓ δ
  have hd : 0 < d := mul_pos hδ0 hℓ
  have h2d : 2 * d < ℓ := by dsimp only [d]; nlinarith
  have hh : 0 < h := inv_pos.mpr (Real.sqrt_pos.mpr (mul_pos (by linarith) hℓ))
  rw [intervalIntegral.integral_of_le (by linarith)]
  have hcongr : Set.EqOn (fun x ↦ airyEval u x ^ 4) (fun x ↦ trapShape A ℓ δ x ^ 4)
      (Ioc A (A + ℓ)) := fun x hx ↦ by
    dsimp only [u]; rw [airyEval_trapTrial hA hℓ hδ0 hδ1 (hA.trans hx.1.le)]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr]
  have hcont4 : Continuous (fun x ↦ trapShape A ℓ δ x ^ 4) := by
    unfold trapShape; fun_prop
  have hint4 : IntegrableOn (fun x ↦ trapShape A ℓ δ x ^ 4) (Ioc A (A + ℓ)) volume :=
    hcont4.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hsub : Ioc (A + d) (A + ℓ - d) ⊆ Ioc A (A + ℓ) :=
    Ioc_subset_Ioc (by linarith) (by linarith)
  have hmid_val : ∫ x in Ioc (A + d) (A + ℓ - d), trapShape A ℓ δ x ^ 4 =
      h ^ 4 * (ℓ - 2 * d) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (fun x hx ↦ by
      rw [trapShape_eq_mid hδ0 hℓ hx.1.le hx.2]),
      setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]; ring
  have hpos : 0 < ∫ x in Ioc A (A + ℓ), trapShape A ℓ δ x ^ 4 := by
    refine (show 0 < h ^ 4 * (ℓ - 2 * d) by positivity).trans_le ?_
    rw [← hmid_val]
    exact setIntegral_mono_set hint4 (Eventually.of_forall fun x ↦ by positivity)
      (Eventually.of_forall fun _ hx ↦ hsub hx)
  have hub : ∫ x in Ioc A (A + ℓ), trapShape A ℓ δ x ^ 4 ≤ h ^ 4 * ℓ := by
    refine (setIntegral_mono_on hint4
      (integrableOn_const (C := h ^ 4) (hs := by simp [Real.volume_Ioc]))
      measurableSet_Ioc fun x _ ↦ ?_).trans_eq ?_
    · have hbd := trapShape_bounds hℓ hδ0 hδ1 x (A := A)
      exact pow_le_pow_left₀ hbd.1 hbd.2 4
    · rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        add_sub_cancel_left, ENNReal.toReal_ofReal hℓ.le]; ring
  have hh4 : h ^ 4 * ℓ = ((1 - (4 / 3 : ℝ) * δ) ^ 2 * ℓ)⁻¹ := by
    have hh2 : h ^ 2 = ((1 - (4 / 3 : ℝ) * δ) * ℓ)⁻¹ := by
      dsimp only [h, trapHeight]; rw [inv_pow, Real.sq_sqrt (by nlinarith)]
    rw [show h ^ 4 = (h ^ 2) ^ 2 by ring, hh2]
    have hden : (1 - (4 / 3 : ℝ) * δ) ≠ 0 := by linarith
    field_simp [hℓ.ne', hden]
  exact ⟨hpos, hub.trans_eq hh4⟩

/-! ### Part 1: Left-Tail Upper Bound and Exact Limit -/

private lemma trapTrial_det_energy_le {A ℓ δ : ℝ} (hA : 0 ≤ A) (hℓ : 0 < ℓ) (hδ0 : 0 < δ)
    (hδ1 : δ < 1 / 4) :
    let u := trapTrial hA hℓ hδ0 hδ1
    ∫ x in Ioc A (A + ℓ), ((airyDeriv u : ℝ → ℝ) x ^ 2 + x * airyEval u x ^ 2) ≤
      2 / (δ * (1 - (4 / 3 : ℝ) * δ) * ℓ ^ 2) + (A + ℓ) := by
  intro u
  have h1 : IntegrableOn (fun x ↦ (airyDeriv u : ℝ → ℝ) x ^ 2) (Ioc A (A + ℓ)) volume :=
    (Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
      (restrict_le_airyMeasure fun (x : ℝ) (hx : x ∈ Ioc A (A + ℓ)) ↦ hA.trans_lt hx.1)
  have h2 : IntegrableOn (fun x ↦ x * airyEval u x ^ 2) (Ioc A (A + ℓ)) volume :=
    (continuous_id.continuousOn.mul
      (((continuousOn_airyEval u).mono fun _ (hx : _ ∈ Icc A (A + ℓ)) ↦ hA.trans hx.1).pow 2))
      |>.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  rw [integral_add h1 h2, integral_trapDeriv_sq hA hℓ hδ0 hδ1]
  have hx_le : ∫ x in Ioc A (A + ℓ), x * airyEval u x ^ 2 ≤ A + ℓ := by
    have hbd := setIntegral_mono_on h2
      (((integrable_airyEval_sq u).mono_measure
        (restrict_le_airyMeasure fun (x : ℝ) (hx : x ∈ Ioc A (A + ℓ)) ↦
          hA.trans_lt hx.1)).const_mul (A + ℓ))
      measurableSet_Ioc fun x hx ↦ mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
    rw [integral_const_mul] at hbd
    have hJ_le : ∫ x in Ioc A (A + ℓ), airyEval u x ^ 2 ≤ 1 := by
      have heq : ∫ x in Ioc A (A + ℓ), airyEval u x ^ 2 =
          ∫ x in Ioc A (A + ℓ), airyEval u x ^ 2 ∂airyMeasure := by
        rw [airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
          inter_eq_left.mpr fun (x : ℝ) (hx : x ∈ Ioc A (A + ℓ)) ↦ hA.trans_lt hx.1]
      rw [heq]
      refine (setIntegral_le_integral (integrable_airyEval_sq u)
        (Eventually.of_forall fun _ ↦ sq_nonneg _)).trans_eq ?_
      rw [integral_airyEval_sq u, norm_airyFormInclusion_trapTrial_sq hA hℓ hδ0 hδ1]
    exact hbd.trans (mul_le_of_le_one_right (by linarith) hJ_le)
  linarith

/-- **Asymptotic left-tail upper bound**: for every `β > 0` and `ε > 0`, eventually as
`a → +∞`, `(a ^ 3)⁻¹ * Real.log ((twBetaLaw β).real (Iio (-a))) ≤ -((1 / 24 : ℝ) * β) + ε`. -/
theorem eventually_inv_pow_three_mul_log_twBetaLaw_Iio_le {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop,
      (a ^ 3)⁻¹ * Real.log ((twBetaLaw β).real (Iio (-a))) ≤ -((1 / 24 : ℝ) * β) + ε := by
  by_cases htriv : (1 / 24 : ℝ) * β ≤ ε
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
    have hlog : Real.log ((twBetaLaw β).real (Iio (-a))) ≤ 0 :=
      Real.log_nonpos measureReal_nonneg (measureReal_le_one (μ := twBetaLaw β))
    have hmul : (a ^ 3)⁻¹ * Real.log ((twBetaLaw β).real (Iio (-a))) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (pow_pos ha 3).le) hlog
    linarith
  push Not at htriv
  let η : ℝ := min (1 / 16 : ℝ) (ε / (β + 1))
  have hη0 : 0 < η := lt_min (by norm_num) (by positivity)
  have hη1 : η < 1 / 8 := (min_le_left _ _).trans_lt (by norm_num)
  let δ : ℝ := η
  have hδ0 : 0 < δ := hη0
  have hδ1 : δ < 1 / 4 := hη1.trans (by norm_num)
  have h43δ : 0 < 1 - (4 / 3 : ℝ) * δ := by linarith
  let c₀ : ℝ := (β / 8 : ℝ) * (1 - δ) * (1 - (4 / 3 : ℝ) * δ) ^ 2
  have hc₀_pos : 0 < c₀ :=
    mul_pos (mul_pos (by positivity) (by linarith)) (sq_pos_of_pos h43δ)
  have hc₀_ge : (β / 8 : ℝ) * (1 - 4 * δ) ≤ c₀ := by
    have hpoly : (1 - δ) * (1 - (4 / 3 : ℝ) * δ) ^ 2 ≥ 1 - 4 * δ := by
      have hid : (1 - δ) * (1 - (4 / 3 : ℝ) * δ) ^ 2 - (1 - 4 * δ) =
          δ / 3 + (40 / 9 : ℝ) * δ ^ 2 - (16 / 9 : ℝ) * δ ^ 3 := by ring
      nlinarith [sq_nonneg δ, mul_nonneg hδ0.le (by linarith : (0 : ℝ) ≤ 40 / 9 - (16 / 9) * δ)]
    exact (mul_le_mul_of_nonneg_left hpoly (by positivity : 0 ≤ β / 8)).trans_eq (by ring)
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (1 / (δ / 4 : ℝ))
  let K : ℕ := K₀ + 1
  have hKpos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos K₀)
  have hKinv : 1 / (K : ℝ) < δ / 4 := by
    rw [div_lt_iff₀ hKpos]
    have h1 : 1 < (K₀ : ℝ) * (δ / 4) := (div_lt_iff₀ (by positivity : 0 < δ / 4)).mp hK₀
    have hKeq : (K : ℝ) = (K₀ : ℝ) + 1 := by dsimp only [K]; push_cast; ring
    have h2 : (K : ℝ) * (δ / 4) = (K₀ : ℝ) * (δ / 4) + δ / 4 := by rw [hKeq]; ring
    linarith
  have hrate : (1 / 24 : ℝ) * β - ε < c₀ * (1 / 3 - 1 / (K : ℝ)) := by
    have hprod : c₀ * (1 / 3 - 1 / (K : ℝ)) ≥ (β / 8 : ℝ) * (1 - 4 * δ) * (1 / 3 - δ / 4) := by
      refine mul_le_mul hc₀_ge (by linarith) (by linarith) hc₀_pos.le
    have hexp : (β / 8 : ℝ) * (1 - 4 * δ) * (1 / 3 - δ / 4) ≥
        (1 / 24 : ℝ) * β - (β / 4 : ℝ) * δ := by
      have hid : (β / 8 : ℝ) * (1 - 4 * δ) * (1 / 3 - δ / 4) -
          ((1 / 24 : ℝ) * β - (β / 4 : ℝ) * δ) =
          (5 / 96 : ℝ) * β * δ + (1 / 8 : ℝ) * β * δ ^ 2 := by ring
      nlinarith [mul_nonneg hβ.le hδ0.le, mul_nonneg hβ.le (sq_nonneg δ)]
    have hδ_le : δ ≤ ε / (β + 1) := min_le_right _ _
    have hβδ : (β / 4 : ℝ) * δ < ε := by
      calc (β / 4 : ℝ) * δ ≤ (β / 4 : ℝ) * (ε / (β + 1)) :=
            mul_le_mul_of_nonneg_left hδ_le (by positivity)
        _ = (1 / 4 : ℝ) * (β / (β + 1)) * ε := by ring
        _ < ε := by
            have : β / (β + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
            nlinarith
    linarith
  let C_det : ℝ := 2 * (K : ℝ) ^ 2 / (δ * (1 - (4 / 3 : ℝ) * δ) * (1 - δ) ^ 2)
  have hC_det_pos : 0 < C_det :=
    div_pos (by positivity) (mul_pos (mul_pos hδ0 h43δ) (sq_pos_of_pos (by linarith)))
  obtain ⟨a₀, ha₀⟩ := exists_nat_gt ((K : ℝ) * C_det / δ)
  filter_upwards [eventually_ge_atTop (max 1 (a₀ : ℝ))] with a ha_ge
  have ha1 : 1 ≤ a := (le_max_left _ _).trans ha_ge
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  have ha_a0 : (a₀ : ℝ) ≤ a := (le_max_right _ _).trans ha_ge
  have ha3_bd : C_det / a ^ 3 ≤ δ / (K : ℝ) := by
    have ha_gt : (K : ℝ) * C_det / δ < a := ha₀.trans_le ha_a0
    have ha3 : a ≤ a ^ 3 := by nlinarith [sq_nonneg a]
    have h1 : C_det / a ≤ δ / (K : ℝ) := by
      rw [div_le_iff₀ ha_pos]
      have h2 := (div_lt_iff₀ hδ0).mp ha_gt
      rw [div_mul_eq_mul_div, le_div_iff₀ hKpos]
      linarith
    exact (div_le_div_of_nonneg_left hC_det_pos.le ha_pos ha3).trans h1
  let ℓ : ℝ := (1 - δ) * a / (K : ℝ)
  have hℓ : 0 < ℓ := div_pos (mul_pos (by linarith) ha_pos) hKpos
  let A : Fin K → ℝ := fun m ↦ (m.val : ℝ) * ℓ
  let B : Fin K → ℝ := fun m ↦ ((m.val + 1 : ℕ) : ℝ) * ℓ
  have hA_nn (m : Fin K) : 0 ≤ A m := mul_nonneg (Nat.cast_nonneg _) hℓ.le
  have hAB (m : Fin K) : 0 ≤ A m ∧ A m < B m :=
    ⟨hA_nn m, by dsimp only [A, B]; push_cast; nlinarith⟩
  have hB_eq (m : Fin K) : B m = A m + ℓ := by
    dsimp only [A, B]; push_cast; ring
  have hdisj : Pairwise (fun m₁ m₂ ↦ Disjoint (Ioo (A m₁) (B m₁)) (Ioo (A m₂) (B m₂))) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro x h1 h2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · have : B m₁ ≤ A m₂ := by
        dsimp only [A, B]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hlt) hℓ.le
      linarith [h1.2, h2.1]
    · have : B m₂ ≤ A m₁ := by
        dsimp only [A, B]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.succ_le_of_lt hgt) hℓ.le
      linarith [h2.2, h1.1]
  let u : Fin K → AiryFormSpace := fun m ↦ trapTrial (hA_nn m) hℓ hδ0 hδ1
  have hu_end (m : Fin K) : airyEval (u m) (A m) = 0 ∧ airyEval (u m) (B m) = 0 := by
    refine ⟨?_, ?_⟩
    · rw [airyEval_trapTrial (hA_nn m) hℓ hδ0 hδ1 (hA_nn m)]
      exact trapShape_eq_zero_of_le hδ0 hδ1 hℓ le_rfl
    · rw [airyEval_trapTrial (hA_nn m) hℓ hδ0 hδ1 ((hA_nn m).trans (hAB m).2.le), hB_eq m]
      exact trapShape_eq_zero_of_ge hδ0 hδ1 hℓ le_rfl
  let D (m : Fin K) : ℝ :=
    ∫ x in Ioc (A m) (B m), ((airyDeriv (u m) : ℝ → ℝ) x ^ 2 + x * airyEval (u m) x ^ 2)
  have hD_le (m : Fin K) : D m ≤ C_det / a ^ 2 + B m := by
    have hdet := trapTrial_det_energy_le (hA_nn m) hℓ hδ0 hδ1
    have hCeq : 2 / (δ * (1 - (4 / 3 : ℝ) * δ) * ℓ ^ 2) = C_det / a ^ 2 := by
      dsimp only [C_det, ℓ]; have h43 : (1 - (4 / 3 : ℝ) * δ) ≠ 0 := h43δ.ne'
      have h1d : (1 - δ) ≠ 0 := by linarith
      field_simp [hδ0.ne', h43, h1d, hKpos.ne', ha_pos.ne']
    rw [← hCeq]
    simpa only [D, u, hB_eq m] using hdet
  have ha_sub_D (m : Fin K) : a * (1 - ((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) ≤ a - D m := by
    have hBm : B m + a * (δ * (((m.val + 1 : ℕ) : ℝ) / (K : ℝ))) =
        a * (((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) := by
      dsimp only [B, ℓ]; ring
    have hm1 : 1 ≤ ((m.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m.val
    have hdelta_bd : C_det / a ^ 3 ≤ δ * (((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) := by
      refine ha3_bd.trans ?_
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (le_mul_of_one_le_right hδ0.le hm1) hKpos.le
    have hmul := mul_le_mul_of_nonneg_left hdelta_bd ha_pos.le
    have hlhs : a * (C_det / a ^ 3) = C_det / a ^ 2 := by field_simp [ha_pos.ne']
    rw [hlhs] at hmul
    have hD_ub : D m ≤ a * (((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) := by linarith [hD_le m]
    linarith [show a - a * (((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) =
      a * (1 - ((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) by ring]
  have ha_sub_D_nn (m : Fin K) : 0 ≤ a - D m :=
    (mul_nonneg ha_pos.le (sub_nonneg.mpr ((div_le_one hKpos).mpr (by
      exact_mod_cast Nat.succ_le_of_lt m.isLt)))).trans (ha_sub_D m)
  let v (m : Fin K) : ℝ≥0 :=
    ⟨(1 / 4 : ℝ) * ∫ x in (A m)..(B m), airyEval (u m) x ^ 4,
      mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg (hAB m).2.le fun _ _ ↦ by positivity)⟩
  have hv_int_eq (m : Fin K) :
      ∫ x in (A m)..(B m), airyEval (u m) x ^ 4 =
        ∫ x in (A m)..(A m + ℓ), airyEval (u m) x ^ 4 := by
    rw [hB_eq m]
  have hv_pos (m : Fin K) : 0 < (v m : ℝ) := by
    change 0 < (1 / 4 : ℝ) * ∫ x in (A m)..(B m), airyEval (u m) x ^ 4
    rw [hv_int_eq m]
    exact mul_pos (by norm_num) (integral_pow_four_trapTrial_pos_and_le (hA_nn m) hℓ hδ0 hδ1).1
  have hv_ub (m : Fin K) : (v m : ℝ) ≤ (1 / 4 : ℝ) * ((1 - (4 / 3 : ℝ) * δ) ^ 2 * ℓ)⁻¹ := by
    change (1 / 4 : ℝ) * ∫ x in (A m)..(B m), airyEval (u m) x ^ 4 ≤
      (1 / 4 : ℝ) * ((1 - (4 / 3 : ℝ) * δ) ^ 2 * ℓ)⁻¹
    rw [hv_int_eq m]
    exact mul_le_mul_of_nonneg_left
      (integral_pow_four_trapTrial_pos_and_le (hA_nn m) hℓ hδ0 hδ1).2 (by norm_num)
  let σ (m : Fin K) : ℝ := 4 * (Real.sqrt β)⁻¹ * Real.sqrt (v m : ℝ)
  have hσ_pos (m : Fin K) : 0 < σ m :=
    mul_pos (mul_pos (by norm_num) (inv_pos.mpr (Real.sqrt_pos.mpr hβ)))
      (Real.sqrt_pos.mpr (hv_pos m))
  let thr (m : Fin K) : ℝ := (a - D m) / σ m
  have hthr_nn (m : Fin K) : 0 ≤ thr m := div_nonneg (ha_sub_D_nn m) (hσ_pos m).le
  let Q_fn : C(ℝ≥0, ℝ) → (Fin K → ℝ) :=
    fun γ m ↦ wienerAiryQuadIntegral (fun x ↦ γ x.toNNReal) (A m) (B m) (u m)
  have hQ_law : HasLaw Q_fn (Measure.pi fun m ↦ gaussianReal 0 (v m)) canonicalWienerMeasure :=
    canonicalWienerMeasure_hasLaw_wienerAiryQuadIntegral_pi_of_endpoints A B hAB hdisj u hu_end
  let mulInv : (Fin K → ℝ) → (Fin K → ℝ) := fun y m ↦ (Real.sqrt (v m : ℝ))⁻¹ * y m
  have hmul_meas : Measurable mulInv :=
    measurable_pi_iff.mpr fun m ↦ measurable_const.mul (measurable_pi_apply m)
  let Z_fn : C(ℝ≥0, ℝ) → (Fin K → ℝ) := fun γ m ↦ Q_fn γ m / Real.sqrt (v m : ℝ)
  have hZ_law : HasLaw Z_fn (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1)
      canonicalWienerMeasure := by
    have hmul_comp : Z_fn = mulInv ∘ Q_fn := by
      ext γ m; dsimp only [Z_fn, mulInv, Function.comp_apply]; rw [div_eq_mul_inv, mul_comm]
    refine ⟨hmul_comp ▸ hmul_meas.comp_aemeasurable hQ_law.aemeasurable, ?_⟩
    rw [hmul_comp,
      ← AEMeasurable.map_map_of_aemeasurable hmul_meas.aemeasurable hQ_law.aemeasurable,
      hQ_law.map_eq]
    have hpi : (Measure.pi fun m ↦ gaussianReal 0 (v m)).map mulInv =
        Measure.pi fun m ↦ (gaussianReal 0 (v m)).map ((Real.sqrt (v m : ℝ))⁻¹ * ·) := by
      dsimp only [mulInv]
      exact (Measure.pi_map_pi (f := fun m x ↦ (Real.sqrt (v m : ℝ))⁻¹ * x)
        fun m ↦ (measurable_const_mul _).aemeasurable)
    rw [hpi]
    refine congrArg Measure.pi (funext fun m ↦ ?_)
    rw [gaussianReal_map_const_mul, mul_zero]
    refine congrArg (gaussianReal 0) (NNReal.coe_injective ?_)
    rw [NNReal.coe_mul, NNReal.coe_mk, inv_pow, Real.sq_sqrt (hv_pos m).le,
      inv_mul_cancel₀ (hv_pos m).ne', NNReal.coe_one]
  have htw_eq : (twBetaLaw β).real (Iio (-a)) =
      canonicalWienerMeasure.real
        {γ : C(ℝ≥0, ℝ) | a < betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0} := by
    have hlaw := isBrownianReal_eval_canonicalWienerMeasure.hasLaw_neg_betaAiryPathEigenvalue_zero β
    have h1 := hlaw.measureReal_eq (by exact measurableSet_Iio : MeasurableSet {x : ℝ | x < -a})
    rw [show ({x : ℝ | x < -a} : Set ℝ) = Iio (-a) from rfl] at h1
    exact (show canonicalWienerMeasure.real
        {γ : C(ℝ≥0, ℝ) | a < betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0} =
        (twBetaLaw β).real (Iio (-a)) by simpa only [neg_lt_neg_iff] using h1).symm
  have hbox_meas : MeasurableSet (Set.pi Set.univ fun m : Fin K ↦ Ioi (thr m)) :=
    MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioi
  have hmono_ev : (twBetaLaw β).real (Iio (-a)) ≤
      (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1).real
        (Set.pi Set.univ fun m : Fin K ↦ Ioi (thr m)) := by
    have hZ_eq : canonicalWienerMeasure.real {γ : C(ℝ≥0, ℝ) | ∀ m : Fin K, thr m < Z_fn γ m} =
        (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1).real
          (Set.pi Set.univ fun m : Fin K ↦ Ioi (thr m)) := by
      have h1 := hZ_law.measureReal_eq (by simpa [Set.pi, Set.mem_univ] using hbox_meas :
        MeasurableSet {x : Fin K → ℝ | ∀ m : Fin K, thr m < x m})
      simpa [Set.pi, Set.mem_univ, Set.mem_Ioi] using h1
    rw [htw_eq, ← hZ_eq]
    refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [ae_admissible_canonicalWienerMeasure] with γ ⟨C, hγ⟩ ha_lt m
    have hnorm : ‖airyFormInclusion (u m)‖ ^ 2 = 1 := norm_airyFormInclusion_trapTrial_sq _ _ _ _
    have hu_ne : u m ≠ 0 := by
      rw [← norm_airyFormInclusion_pos_iff]; nlinarith [norm_nonneg (airyFormInclusion (u m))]
    have hray := betaAiryEigenvalue_zero_le_rayleigh β (fun x ↦ γ x.toNNReal) hγ hu_ne
    rw [← betaAiryPathEigenvalue_of_admissible β hγ 0, hnorm, div_one] at hray
    have hform := betaAiryForm_interval_eq_of_eqOn β (fun x ↦ γ x.toNNReal) hγ (hA_nn m)
      (hAB m).2.le (u m)
      (fun x hx ↦ by
        rw [airyEval_trapTrial (hA_nn m) hℓ hδ0 hδ1 hx.1]
        exact trapShape_eq_zero_of_le hδ0 hδ1 hℓ hx.2)
      (fun x hx ↦ by
        rw [airyEval_trapTrial (hA_nn m) hℓ hδ0 hδ1 ((hA_nn m).trans ((hAB m).2.le.trans hx))]
        rw [hB_eq m] at hx; exact trapShape_eq_zero_of_ge hδ0 hδ1 hℓ hx)
    change betaAiryForm β (fun x ↦ γ x.toNNReal) hγ (u m) (u m) =
      D m + 4 * (Real.sqrt β)⁻¹ * Q_fn γ m at hform
    have h1 : a < D m + σ m * Z_fn γ m := by
      have hmul : 4 * (Real.sqrt β)⁻¹ * Q_fn γ m = σ m * Z_fn γ m := by
        dsimp only [σ, Z_fn]
        field_simp [(hv_pos m).ne', (Real.sqrt_pos.mpr (hv_pos m)).ne']
      linarith [ha_lt, hray, hform, hmul]
    exact (div_lt_iff₀ (hσ_pos m)).mpr (by linarith)
  have hpi_prod : (Measure.pi fun _ : Fin K ↦ gaussianReal 0 1).real
      (Set.pi Set.univ fun m : Fin K ↦ Ioi (thr m)) = ∏ m : Fin K, gaussianQ (thr m) := by
    rw [measureReal_def, Measure.pi_pi]
    simp_rw [ENNReal.toReal_prod, ← measureReal_def, ← gaussianQ_eq_measureReal_Ioi]
  have hprod_le : ∏ m : Fin K, gaussianQ (thr m) ≤ Real.exp (-∑ m : Fin K, thr m ^ 2 / 2) := by
    have hfac (m : Fin K) : gaussianQ (thr m) ≤ Real.exp (-(thr m ^ 2 / 2)) := by
      have h1 := gaussianQ_le_half_mul_exp_neg_sq_div_two (hthr_nn m)
      have hexp : 0 < Real.exp (-thr m ^ 2 / 2) := Real.exp_pos _
      rw [show -(thr m ^ 2 / 2) = -thr m ^ 2 / 2 by ring]; linarith
    have hprod_ind : ∏ m : Fin K, gaussianQ (thr m) ≤
        ∏ m : Fin K, Real.exp (-(thr m ^ 2 / 2)) := by
      classical
      refine Finset.induction_on (Finset.univ : Finset (Fin K)) (by simp) fun m s hm ih ↦ ?_
      rw [Finset.prod_insert hm, Finset.prod_insert hm]
      exact mul_le_mul (hfac m) ih (Finset.prod_nonneg fun _ _ ↦ (gaussianQ_pos _).le)
        (Real.exp_pos _).le
    exact hprod_ind.trans_eq (by rw [← Real.exp_sum, Finset.sum_neg_distrib])
  have hsum_ge : c₀ * (1 / 3 - 1 / (K : ℝ)) * a ^ 3 ≤ ∑ m : Fin K, thr m ^ 2 / 2 := by
    have hσ2_ub (m : Fin K) : σ m ^ 2 ≤ 4 / (β * (1 - (4 / 3 : ℝ) * δ) ^ 2 * ℓ) := by
      dsimp only [σ]
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt hβ.le, Real.sq_sqrt (hv_pos m).le]
      have h_ub : 4 ^ 2 * β⁻¹ * (v m : ℝ) ≤
          4 ^ 2 * β⁻¹ * ((1 / 4 : ℝ) * ((1 - (4 / 3 : ℝ) * δ) ^ 2 * ℓ)⁻¹) :=
        mul_le_mul_of_nonneg_left (hv_ub m) (by positivity)
      refine h_ub.trans_eq ?_
      have h43 : (1 - (4 / 3 : ℝ) * δ) ≠ 0 := h43δ.ne'; field_simp [hβ.ne', h43, hℓ.ne']
    have hterm (m : Fin K) :
        c₀ * a ^ 3 * ((1 / (K : ℝ)) * (1 - ((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2) ≤
          thr m ^ 2 / 2 := by
      have hnum : (a * (1 - ((m.val + 1 : ℕ) : ℝ) / (K : ℝ))) ^ 2 ≤ (a - D m) ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg ha_pos.le (sub_nonneg.mpr ((div_le_one hKpos).mpr (by
          exact_mod_cast Nat.succ_le_of_lt m.isLt)))) (ha_sub_D m) 2
      have hden_pos : 0 < 4 / (β * (1 - (4 / 3 : ℝ) * δ) ^ 2 * ℓ) := by positivity
      calc c₀ * a ^ 3 * ((1 / (K : ℝ)) * (1 - ((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2)
          = ((a * (1 - ((m.val + 1 : ℕ) : ℝ) / (K : ℝ))) ^ 2 /
              (4 / (β * (1 - (4 / 3 : ℝ) * δ) ^ 2 * ℓ))) / 2 := by
            dsimp only [c₀, ℓ]; have h43 : (1 - (4 / 3 : ℝ) * δ) ≠ 0 := h43δ.ne'
            have h1d : (1 - δ) ≠ 0 := by linarith
            field_simp [hβ.ne', h43, h1d, hKpos.ne']; ring
        _ ≤ ((a - D m) ^ 2 / σ m ^ 2) / 2 :=
            div_le_div_of_nonneg_right
              (div_le_div₀ (sq_nonneg _) hnum (sq_pos_of_pos (hσ_pos m)) (hσ2_ub m)) zero_le_two
        _ = thr m ^ 2 / 2 := by dsimp only [thr]; rw [div_pow]
    calc c₀ * (1 / 3 - 1 / (K : ℝ)) * a ^ 3
        ≤ c₀ * a ^ 3 * ((1 / (K : ℝ)) *
            ∑ m : Fin K, (1 - ((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2) := by
          have hfin := sum_fin_sub_div_sq_ge K₀
          have hK_eq2 : (K₀ : ℝ) + 1 = (K : ℝ) := by push_cast [K]; ring
          rw [show ((K₀ + 1 : ℕ) : ℝ) = (K : ℝ) from rfl, hK_eq2] at hfin
          linarith [mul_le_mul_of_nonneg_left hfin (by positivity : 0 ≤ c₀ * a ^ 3)]
      _ = ∑ m : Fin K,
            c₀ * a ^ 3 * ((1 / (K : ℝ)) * (1 - ((m.val + 1 : ℕ) : ℝ) / (K : ℝ)) ^ 2) := by
          rw [Finset.mul_sum, Finset.mul_sum]
      _ ≤ ∑ m : Fin K, thr m ^ 2 / 2 := Finset.sum_le_sum fun m _ ↦ hterm m
  have hexp_le : (twBetaLaw β).real (Iio (-a)) ≤ Real.exp (-(c₀ * (1 / 3 - 1 / (K : ℝ)) * a ^ 3)) :=
    hmono_ev.trans (hpi_prod ▸ hprod_le.trans (Real.exp_le_exp.mpr (by linarith)))
  have hlog_le := Real.log_le_log (twBetaLaw_Iio_pos hβ (-a)) hexp_le
  rw [Real.log_exp] at hlog_le
  have hdiv := mul_le_mul_of_nonneg_left hlog_le (inv_pos.mpr (pow_pos ha_pos 3)).le
  rw [show (a ^ 3)⁻¹ * -(c₀ * (1 / 3 - 1 / (K : ℝ)) * a ^ 3) = -(c₀ * (1 / 3 - 1 / (K : ℝ))) by
    field_simp [ha_pos.ne']] at hdiv
  linarith

/-- **Exact cubic logarithmic left-tail asymptotic**:
`\lim_{a → +∞} a⁻³ log TW_β((-∞, -a)) = -β / 24`. -/
theorem tendsto_inv_pow_three_mul_log_twBetaLaw_Iio {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun a : ℝ ↦ (a ^ 3)⁻¹ * Real.log ((twBetaLaw β).real (Iio (-a))))
      atTop (𝓝 (-((1 / 24 : ℝ) * β))) := by
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_le_inv_pow_three_mul_log_twBetaLaw_Iio hβ (half_pos hε),
    eventually_inv_pow_three_mul_log_twBetaLaw_Iio_le hβ (half_pos hε)] with a hlo hhi
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

/-- Real-power (`a ^ (-3 : ℝ)`) formulation of the Tracy--Widom `β` left-tail asymptotic on
`Iio (-a)`. -/
theorem tendsto_rpow_neg_three_mul_log_twBetaLaw_Iio {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun a : ℝ ↦ a ^ (-3 : ℝ) * Real.log ((twBetaLaw β).real (Iio (-a))))
      atTop (𝓝 (-((1 / 24 : ℝ) * β))) := by
  refine (tendsto_inv_pow_three_mul_log_twBetaLaw_Iio hβ).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg ha.le, Real.rpow_natCast]

/-- Closed-interval (`Iic (-a)`) formulation of the inverse-cubic left-tail asymptotic. -/
theorem tendsto_inv_pow_three_mul_log_twBetaLaw_Iic {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun a : ℝ ↦ (a ^ 3)⁻¹ * Real.log ((twBetaLaw β).real (Iic (-a))))
      atTop (𝓝 (-((1 / 24 : ℝ) * β))) := by
  refine (tendsto_inv_pow_three_mul_log_twBetaLaw_Iio hβ).congr fun a ↦ ?_
  have _ : NullSingletonClass (twBetaLaw β) := nullSingletonClass_twBetaLaw hβ
  rw [measureReal_def, measureReal_def, ← Set.Iio_union_right,
    measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _),
    measure_singleton, add_zero]

/-- Closed-interval (`Iic (-a)`) and real-power (`a ^ (-3 : ℝ)`) formulation of the left-tail
asymptotic. -/
theorem tendsto_rpow_neg_three_mul_log_twBetaLaw_Iic {β : ℝ} (hβ : 0 < β) :
    Tendsto (fun a : ℝ ↦ a ^ (-3 : ℝ) * Real.log ((twBetaLaw β).real (Iic (-a))))
      atTop (𝓝 (-((1 / 24 : ℝ) * β))) := by
  refine (tendsto_rpow_neg_three_mul_log_twBetaLaw_Iio hβ).congr fun a ↦ ?_
  have _ : NullSingletonClass (twBetaLaw β) := nullSingletonClass_twBetaLaw hβ
  rw [measureReal_def, measureReal_def, ← Set.Iio_union_right,
    measure_union (Set.disjoint_singleton_right.mpr (by simp)) (measurableSet_singleton _),
    measure_singleton, add_zero]

end ProbabilityTheory

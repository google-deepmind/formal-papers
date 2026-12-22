module

public import PaperLib.Probability.StochasticAiryBeta.NoiseLaw

import PaperLib.Probability.GaussianTail.MillsRatio
import PaperLib.Probability.StochasticAiryBeta.KellerBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Right-Tail Lower Bound and Strict Positivity of the Tracy--Widom `β` Distribution

Establishes strict positivity of the upper tail probabilities `(twBetaLaw β).real (Ioi a) > 0`
for all `a : ℝ` and `β > 0`, and proves the asymptotic right-tail lower bound
`-(2 / 3 : ℝ) * β - ε ≤ a ^ (-(3 : ℝ) / 2) * Real.log ((twBetaLaw β).real (Ioi a))` as
`a → +∞`, under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

The proof truncates and shifts the hyperbolic-secant soliton `sech(x / λ - R) - sech R` into
`AiryFormSpace` with `λ = c / √a` and large `R > 0`, decomposes `betaAiryForm` on `[0, 2 R λ]`,
and applies the centered Gaussian law of `wienerAiryQuadIntegral` on `[0, L]` together with
Birnbaum's Gaussian tail lower bound from `MillsRatio`.

## Main declarations

* `ProbabilityTheory.twBetaLaw_Ioi_pos`: strict positivity `(twBetaLaw β).real (Ioi a) > 0`.
* `ProbabilityTheory.eventually_le_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi`: asymptotic
  right-tail lower bound `-(2 / 3) * β - ε ≤ a ^ (-3 / 2) * log ((twBetaLaw β).real (Ioi a))`.

## References

* Virginia Pedreira, *Stochastic comparisons of Tracy-Widom β distributions*, arXiv:2209.09386
  (2022) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Real

namespace ProbabilityTheory

/-! ### Single-interval quadratic form and Gaussian Wiener--Airy helper -/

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

private lemma betaAiryForm_interval_eq_of_eqOn_zero (β : ℝ) (b : ℝ → ℝ) {C : ℝ}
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

private lemma iIndepFun_increments_Ioc {L : ℝ} (hL : 0 < L) (N : ℕ) :
    let t (k : ℕ) : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ) * L
    iIndepFun (fun (j : Fin (N + 1)) (γ : C(ℝ≥0, ℝ)) ↦
      γ (t (j.val + 1)).toNNReal - γ (t j.val).toNNReal)
      canonicalWienerMeasure := by
  intro t
  let grid : ℕ → ℝ≥0 := fun k ↦ (t (min k (N + 1))).toNNReal
  have ht_mono : Monotone t := fun _ _ h ↦ by
    have hLnn : 0 ≤ L := hL.le
    have hden : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) := by positivity
    have h' : (_ : ℝ) ≤ _ := Nat.cast_le.mpr h
    dsimp only [t]; gcongr
  have hgrid_mono : Monotone grid := fun _ _ h ↦
    Real.toNNReal_mono (ht_mono (min_le_min_right (N + 1) h))
  have hind := isPreBrownianReal_eval_canonicalWienerMeasure.hasIndepIncrements.nat hgrid_mono
  refine (hind.precomp Fin.val_injective).congr fun j ↦ .of_forall fun γ ↦ ?_
  have hj1 : min j.val (N + 1) = j.val := min_eq_left j.isLt.le
  have hj2 : min (j.val + 1) (N + 1) = j.val + 1 := min_eq_left j.isLt
  dsimp only [grid]; rw [hj1, hj2]

private lemma canonicalWienerMeasure_hasLaw_wienerAiryQuadIntegral_zero {L : ℝ} (hL : 0 < L)
    (u : AiryFormSpace) (huL : airyEval u L = 0) :
    HasLaw
      (fun γ : C(ℝ≥0, ℝ) ↦ wienerAiryQuadIntegral (fun x ↦ γ x.toNNReal) 0 L u)
      (gaussianReal 0
        (NNReal.mk ((1 / 4 : ℝ) * ∫ x in (0 : ℝ)..L, airyEval u x ^ 4)
          (mul_nonneg (by norm_num)
            (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ by positivity))))
      canonicalWienerMeasure := by
  let μ : Measure C(ℝ≥0, ℝ) := canonicalWienerMeasure
  let hW := isPreBrownianReal_eval_canonicalWienerMeasure
  let v : ℝ≥0 :=
    ⟨(1 / 4 : ℝ) * ∫ x in (0 : ℝ)..L, airyEval u x ^ 4,
      mul_nonneg (by norm_num)
        (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ by positivity)⟩
  let I_fn : C(ℝ≥0, ℝ) → ℝ := fun γ ↦ wienerAiryQuadIntegral (fun x ↦ γ x.toNNReal) 0 L u
  let t (N k : ℕ) : ℝ := (k : ℝ) / ((N + 1 : ℕ) : ℝ) * L
  have ht_nonneg (N k : ℕ) : 0 ≤ t N k := by dsimp only [t]; positivity
  have ht_lt (N : ℕ) (j : Fin (N + 1)) : t N j.val < t N (j.val + 1) := by
    dsimp only [t]
    have hden : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hlt' : (j.val : ℝ) < ((j.val + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_self j.val
    gcongr
  let τ (N k : ℕ) : ℝ≥0 := (t N k).toNNReal
  have hτ_coe (N k : ℕ) : (τ N k : ℝ) = t N k := Real.coe_toNNReal _ (ht_nonneg N k)
  let S (N : ℕ) (γ : C(ℝ≥0, ℝ)) : ℝ :=
    (1 / 2 : ℝ) * ∑ j : Fin (N + 1),
      (airyEval u (t N j.val)) ^ 2 * (γ (τ N (j.val + 1)) - γ (τ N j.val))
  have hS_meas (N : ℕ) : Measurable (S N) :=
    measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
      measurable_const.mul ((ContinuousMap.measurable_eval _).sub
        (ContinuousMap.measurable_eval _)))
  have hS_tend (γ : C(ℝ≥0, ℝ)) : Tendsto (fun N ↦ S N γ) atTop (𝓝 (I_fn γ)) := by
    have hS_eq (N : ℕ) : S N γ =
        -∑ j : Fin (N + 1), γ (τ N (j.val + 1)) *
          ∫ x in Ioc (t N j.val) (t N (j.val + 1)),
            airyEval u x * (airyDeriv u : ℝ → ℝ) x := by
      let a : Fin (N + 2) → ℝ := fun k ↦ (airyEval u (t N k.val)) ^ 2
      let w : Fin (N + 2) → ℝ := fun k ↦ γ (τ N k.val)
      have ha0 : a 0 = 0 := by
        have ht0 : t N 0 = 0 := by simp [t]
        simp [a, ht0, airyEval_zero_arg]
      have haN : a (Fin.last (N + 1)) = 0 := by
        have hlast : t N (N + 1) = L := by
          dsimp only [t]; have hd : ((N + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          rw [div_self hd, one_mul]
        simp [a, hlast, huL]
      have hleft : S N γ =
          (1 / 2 : ℝ) * ∑ j : Fin (N + 1), a j.castSucc * (w j.succ - w j.castSucc) := rfl
      rw [hleft, fin_sum_by_parts ha0 haN, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hdiff := airyEval_sq_sub_eq_integral u (ht_nonneg N j.val) (ht_lt N j).le
      dsimp only [a, w, Fin.val_succ, Fin.val_castSucc]; rw [hdiff]; ring
    have hlim := (tendsto_riemannSum_mul_integral hL
      (γ.continuous.comp continuous_real_toNNReal).continuousOn
      (integrableOn_airyEval_mul_airyDeriv u le_rfl) true).neg
    rw [← intervalIntegral.integral_of_le hL.le] at hlim
    dsimp only [I_fn]; rw [wienerAiryQuadIntegral_def]
    refine hlim.congr fun N ↦ ?_
    rw [hS_eq N]
    simp [τ, t]
  have hI_meas : Measurable I_fn :=
    measurable_of_tendsto_metrizable hS_meas (tendsto_pi_nhds.mpr hS_tend)
  have _ : IsProbabilityMeasure (μ.map I_fn) :=
    (Measure.isProbabilityMeasure_map_iff hI_meas.aemeasurable).mpr inferInstance
  refine ⟨hI_meas.aemeasurable, Measure.ext_of_charFunDual (funext fun L₀ ↦ ?_)⟩
  have hS_char (N : ℕ) :
      charFunDual (μ.map (S N)) L₀ =
        Complex.exp (-((L₀ 1 ^ 2 *
          ((1 / 4 : ℝ) * ∑ j : Fin (N + 1), (airyEval u (t N j.val)) ^ 4 *
            (t N (j.val + 1) - t N j.val))) : ℝ) / 2) := by
    let dW (j : Fin (N + 1)) (γ : C(ℝ≥0, ℝ)) : ℝ :=
      γ (τ N (j.val + 1)) - γ (τ N j.val)
    have hind_dW : iIndepFun dW μ := by
      simpa [τ, dW, t] using iIndepFun_increments_Ioc hL N
    have hdW_law (j : Fin (N + 1)) :
        HasLaw (dW j) (gaussianReal 0 (nnDist (τ N (j.val + 1) : ℝ) (τ N j.val : ℝ))) μ :=
      hW.hasLaw_sub (τ N (j.val + 1)) (τ N j.val)
    have hvec_gauss : HasGaussianLaw (fun (γ : C(ℝ≥0, ℝ)) j ↦ dW j γ) μ :=
      hind_dW.hasGaussianLaw fun j ↦ (hdW_law j).hasGaussianLaw
    let linS : (Fin (N + 1) → ℝ) →L[ℝ] ℝ :=
      { toFun := fun v ↦ (1 / 2 : ℝ) * ∑ j : Fin (N + 1), (airyEval u (t N j.val)) ^ 2 * v j
        map_add' := fun x y ↦ by simp [mul_add, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          rw [Finset.mul_sum, mul_left_comm, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        cont := continuous_const.mul (continuous_finsetSum Finset.univ
          fun j _ ↦ continuous_const.mul (continuous_apply j)) }
    have hS_gauss : HasGaussianLaw (S N) μ := by
      rw [show S N = fun γ ↦ linS (fun j ↦ dW j γ) from rfl]
      exact hvec_gauss.map_fun linS
    let w (j : Fin (N + 1)) : ℝ := L₀ 1 * (1 / 2 : ℝ) * (airyEval u (t N j.val)) ^ 2
    have hLS_eq (γ : C(ℝ≥0, ℝ)) : L₀ (S N γ) = ∑ j : Fin (N + 1), w j * dW j γ := by
      have hL₀ : L₀ (S N γ) = S N γ * L₀ 1 := by
        simpa only [smul_eq_mul, mul_one] using L₀.map_smul (S N γ) (1 : ℝ)
      rw [hL₀]; dsimp only [S, w, dW]
      rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hmean : ∫ γ, L₀ (S N γ) ∂μ = 0 := by
      simp_rw [hLS_eq]
      rw [integral_finsetSum _ fun j _ ↦
        (hdW_law j).hasGaussianLaw.integrable.const_mul (w j)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      rw [integral_const_mul, (hdW_law j).integral_eq, integral_id_gaussianReal, mul_zero]
    have hmem2 (j : Fin (N + 1)) : MemLp (fun γ ↦ w j * dW j γ) 2 μ :=
      (hdW_law j).hasGaussianLaw.memLp_two.const_mul (w j)
    have hvar : Var[fun γ ↦ L₀ (S N γ); μ] =
        L₀ 1 ^ 2 * ((1 / 4 : ℝ) * ∑ j : Fin (N + 1),
          (airyEval u (t N j.val)) ^ 4 * (t N (j.val + 1) - t N j.val)) := by
      simp_rw [hLS_eq]
      rw [variance_fun_sum hmem2]
      have hcov0 (j₁ j₂ : Fin (N + 1)) (hj : j₁ ≠ j₂) :
          cov[fun γ ↦ w j₁ * dW j₁ γ, fun γ ↦ w j₂ * dW j₂ γ; μ] = 0 :=
        ((hind_dW.indepFun hj).comp (measurable_const_mul (w j₁))
          (measurable_const_mul (w j₂))).covariance_eq_zero (hmem2 j₁) (hmem2 j₂)
      have hdiag (j : Fin (N + 1)) :
          cov[fun γ ↦ w j * dW j γ, fun γ ↦ w j * dW j γ; μ] =
            w j ^ 2 * (t N (j.val + 1) - t N j.val) := by
        rw [covariance_self (hmem2 j).aemeasurable,
          variance_const_mul, (hdW_law j).variance_eq, variance_id_gaussianReal,
          coe_nnDist, Real.dist_eq, hτ_coe, hτ_coe,
          abs_of_nonneg (sub_nonneg.mpr (ht_lt N j).le)]
      have hsum1 : ∑ j₁ : Fin (N + 1), ∑ j₂ : Fin (N + 1),
          cov[fun γ ↦ w j₁ * dW j₁ γ, fun γ ↦ w j₂ * dW j₂ γ; μ] =
          ∑ j : Fin (N + 1), w j ^ 2 * (t N (j.val + 1) - t N j.val) :=
        Finset.sum_congr rfl fun j₁ _ ↦ by
          rw [Finset.sum_eq_single j₁ (fun j₂ _ hne ↦ hcov0 j₁ j₂ hne.symm)
            (fun h ↦ (h (Finset.mem_univ j₁)).elim), hdiag j₁]
      rw [hsum1, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [w]; ring
    rw [hS_gauss.charFunDual_map_eq_fun L₀, hmean, Complex.ofReal_zero, zero_mul, zero_sub, hvar,
      neg_div]
  have hLHS : Tendsto (fun N ↦ charFunDual (μ.map (S N)) L₀) atTop
      (𝓝 (charFunDual (μ.map I_fn) L₀)) := by
    have hcf_int (N : ℕ) : charFunDual (μ.map (S N)) L₀ =
        ∫ γ, Complex.exp ((L₀ (S N γ) : ℂ) * Complex.I) ∂μ := by
      rw [charFunDual_apply, integral_map (hS_meas N).aemeasurable (by fun_prop)]
    have hI_int : charFunDual (μ.map I_fn) L₀ =
        ∫ γ, Complex.exp ((L₀ (I_fn γ) : ℂ) * Complex.I) ∂μ := by
      rw [charFunDual_apply, integral_map hI_meas.aemeasurable (by fun_prop)]
    simp_rw [hcf_int, hI_int]
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun N ↦ (by fun_prop : Measurable (fun γ ↦
        Complex.exp ((L₀ (S N γ) : ℂ) * Complex.I))).aestronglyMeasurable)
      (integrable_const (1 : ℝ))
      (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [Complex.norm_exp_ofReal_mul_I])
      (Eventually.of_forall fun γ ↦ (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp L₀.continuous).mul
          continuous_const)).continuousAt.tendsto.comp (hS_tend γ))
  have hRHS_lim :
      Tendsto (fun N ↦ (1 / 4 : ℝ) * ∑ j : Fin (N + 1),
          (airyEval u (t N j.val)) ^ 4 * (t N (j.val + 1) - t N j.val))
        atTop (𝓝 (v : ℝ)) := by
    dsimp only [v, NNReal.coe_mk]
    refine tendsto_const_nhds.mul ?_
    have hcont4 : ContinuousOn (fun x ↦ airyEval u x ^ 4) (Icc 0 L) :=
      ((continuousOn_airyEval u).pow 4).mono fun _ (hx : _ ∈ Icc 0 L) ↦ hx.1
    have hlim := tendsto_riemannSum_mul_integral hL hcont4
      (integrableOn_const (C := (1 : ℝ)) (hs := by simp [Real.volume_Ioc])) false
    simp_rw [mul_one, ← intervalIntegral.integral_of_le hL.le] at hlim
    refine hlim.congr' (Eventually.of_forall fun N ↦ ?_)
    have hpart : ∑ j : Fin (N + 1), (airyEval u (t N j.val)) ^ 4 *
        (t N (j.val + 1) - t N j.val) =
        ∑ j : Fin (N + 1), airyEval u (t N j.val) ^ 4 *
          ∫ _ in Ioc (t N j.val) (t N (j.val + 1)), (1 : ℝ) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr (ht_lt N j).le), mul_one]
    simpa [t] using hpart.symm
  have hRHS : Tendsto (fun N ↦ charFunDual (μ.map (S N)) L₀) atTop
      (𝓝 (Complex.exp (-((L₀ 1 ^ 2 * (v : ℝ) : ℝ) : ℂ) / 2))) := by
    simp_rw [hS_char]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (((Complex.continuous_ofReal.comp
        (continuous_const.mul continuous_id)).neg.div_const 2).continuousAt.tendsto.comp
        hRHS_lim)
  have hI_cf := tendsto_nhds_unique hLHS hRHS
  rw [hI_cf, charFunDual_eq_charFun_map_one L₀, gaussianReal_map_continuousLinearMap L₀,
    charFun_gaussianReal]
  simp only [map_zero, Complex.ofReal_zero, mul_zero, zero_mul, zero_sub,
    Complex.ofReal_one, one_pow, mul_one, NNReal.coe_mul,
    Real.coe_toNNReal _ (sq_nonneg _)]
  rw [neg_div]
  rfl

/-! ### Part 1: Truncated soliton trial profiles and right-tail lower bound -/

private def solitonShape (R z : ℝ) : ℝ :=
  (Real.cosh z)⁻¹ - (Real.cosh R)⁻¹

private def solitonDeriv (R lam x : ℝ) : ℝ :=
  Set.indicator (Ioc 0 (2 * R * lam))
    (fun y ↦ lam⁻¹ * (-Real.tanh (y / lam - R) * (Real.cosh (y / lam - R))⁻¹)) x

private lemma cosh_lt_cosh_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    Real.cosh a < Real.cosh b := by
  have hdiff : Real.cosh b - Real.cosh a =
      (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) / 2 := by
    rw [Real.cosh_eq, Real.cosh_eq]
    have h1 : Real.exp b * Real.exp (-(a + b)) = Real.exp (-a) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp a * Real.exp (-(a + b)) = Real.exp (-b) := by
      rw [← Real.exp_add]; congr 1; ring
    linarith
  have hpos1 : 0 < Real.exp b - Real.exp a := sub_pos.mpr (Real.exp_lt_exp.mpr hab)
  have hpos2 : 0 < 1 - Real.exp (-(a + b)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  linarith [show 0 < (Real.exp b - Real.exp a) * (1 - Real.exp (-(a + b))) / 2 by positivity]

private lemma cosh_le_cosh_of_abs_le {z R : ℝ} (hz : |z| ≤ R) :
    Real.cosh z ≤ Real.cosh R := by
  rw [← Real.cosh_abs z]
  rcases eq_or_lt_of_le hz with heq | hlt
  · rw [heq]
  · exact (cosh_lt_cosh_of_nonneg (abs_nonneg z) hlt).le

private lemma solitonShape_nonneg {R z : ℝ} (hz : |z| ≤ R) :
    0 ≤ solitonShape R z := by
  dsimp only [solitonShape]
  exact sub_nonneg.mpr (inv_anti₀ (Real.cosh_pos z) (cosh_le_cosh_of_abs_le hz))

private lemma hasDerivAt_soliton_antideriv (R lam y : ℝ) :
    HasDerivAt (fun t ↦ solitonShape R (t / lam - R))
      (lam⁻¹ * (-Real.tanh (y / lam - R) * (Real.cosh (y / lam - R))⁻¹)) y := by
  have hlin : HasDerivAt (fun t : ℝ ↦ t / lam - R) lam⁻¹ y := by
    simpa using ((hasDerivAt_id' y).div_const lam).sub_const R
  dsimp only [solitonShape]
  have h1 := ((Real.hasDerivAt_inv_cosh (y / lam - R)).comp y hlin).sub_const (Real.cosh R)⁻¹
  simpa only [Function.comp_def] using h1.congr_deriv (by ring)

private lemma soliton_antideriv_zero (R lam : ℝ) :
    solitonShape R (0 / lam - R) = 0 := by
  simp [solitonShape, Real.cosh_neg]

private lemma soliton_antideriv_end {R lam : ℝ} (hlam : 0 < lam) :
    solitonShape R ((2 * R * lam) / lam - R) = 0 := by
  have harg : (2 * R * lam) / lam - R = R := by field_simp [hlam.ne']; ring
  rw [harg, solitonShape, sub_self]

private lemma abs_solitonDeriv_le {R lam : ℝ} (hlam : 0 < lam) (y : ℝ) :
    |solitonDeriv R lam y| ≤ Set.indicator (Ioc 0 (2 * R * lam)) (fun _ ↦ lam⁻¹) y := by
  by_cases hy : y ∈ Ioc 0 (2 * R * lam)
  · rw [solitonDeriv, Set.indicator_of_mem hy, Set.indicator_of_mem hy, abs_mul,
      abs_of_pos (inv_pos.mpr hlam), abs_mul, abs_neg]
    have ht1 : |Real.tanh (y / lam - R)| ≤ 1 :=
      abs_le.mpr ⟨(Real.neg_one_lt_tanh _).le, (Real.tanh_lt_one _).le⟩
    have hc1 : |(Real.cosh (y / lam - R))⁻¹| ≤ 1 := by
      rw [abs_of_pos (inv_pos.mpr (Real.cosh_pos _))]
      exact inv_le_one_of_one_le₀ (Real.one_le_cosh _)
    calc lam⁻¹ * (|Real.tanh (y / lam - R)| * |(Real.cosh (y / lam - R))⁻¹|)
        ≤ lam⁻¹ * (1 * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul ht1 hc1 (abs_nonneg _) zero_le_one)
            (inv_nonneg.mpr hlam.le)
      _ = lam⁻¹ := by ring
  · rw [solitonDeriv, Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, abs_zero]

private lemma integrableOn_solitonDeriv {R lam : ℝ} (hlam : 0 < lam) (a b : ℝ) :
    IntegrableOn (solitonDeriv R lam) (Ioc a b) volume := by
  have hf_cont : Continuous (fun y ↦ lam⁻¹ *
      (-Real.tanh (y / lam - R) * (Real.cosh (y / lam - R))⁻¹)) := by
    fun_prop (disch := intro t; exact (Real.cosh_pos _).ne')
  refine (integrableOn_const (C := lam⁻¹) (hs := by simp [Real.volume_Ioc])).mono'
    (hf_cont.measurable.indicator measurableSet_Ioc).aestronglyMeasurable ?_
  filter_upwards with y
  refine (Real.norm_eq_abs _ ▸ abs_solitonDeriv_le hlam y).trans ?_
  by_cases hy : y ∈ Ioc 0 (2 * R * lam)
  · rw [Set.indicator_of_mem hy]
  · rw [Set.indicator_of_notMem hy]; exact inv_nonneg.mpr hlam.le

private lemma integral_solitonDeriv {R lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    ∫ t in (0 : ℝ)..x, solitonDeriv R lam t =
      if x ≤ 2 * R * lam then solitonShape R (x / lam - R) else 0 := by
  let L : ℝ := 2 * R * lam
  let f : ℝ → ℝ := fun y ↦ lam⁻¹ * (-Real.tanh (y / lam - R) * (Real.cosh (y / lam - R))⁻¹)
  have hf_cont : Continuous f := by
    dsimp only [f]; fun_prop (disch := intro t; exact (Real.cosh_pos _).ne')
  have heq_Ioc {b : ℝ} (hb : b ≤ L) :
      Set.EqOn (solitonDeriv R lam) f (Ioc 0 b) := fun y hy ↦ by
    dsimp only [solitonDeriv, f]
    exact Set.indicator_of_mem (show y ∈ Ioc 0 (2 * R * lam) from ⟨hy.1, hy.2.trans hb⟩) _
  by_cases hxL : x ≤ 2 * R * lam
  · simp only [hxL, ↓reduceIte]
    rw [intervalIntegral.integral_of_le hx,
      setIntegral_congr_fun measurableSet_Ioc (heq_Ioc hxL),
      ← intervalIntegral.integral_of_le hx]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun y _ ↦ hasDerivAt_soliton_antideriv R lam y) (hf_cont.intervalIntegrable 0 x)
    rw [hftc, soliton_antideriv_zero, sub_zero]
  · have hLx : L < x := not_le.mp hxL
    simp only [hxL, ↓reduceIte]
    by_cases hL_nn : 0 ≤ L
    · have hint_sol : IntervalIntegrable (solitonDeriv R lam) volume 0 x :=
        ⟨integrableOn_solitonDeriv hlam 0 x, integrableOn_solitonDeriv hlam x 0⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := L)
        (hint_sol.mono_set (by
          rw [uIcc_of_le hx, uIcc_of_le hL_nn]; exact Icc_subset_Icc_right hLx.le))
        (hint_sol.mono_set (by
          rw [uIcc_of_le hx, uIcc_of_le hLx.le]; exact Icc_subset_Icc_left hL_nn))]
      have h1 : ∫ t in (0 : ℝ)..L, solitonDeriv R lam t = 0 := by
        rw [intervalIntegral.integral_of_le hL_nn,
          setIntegral_congr_fun measurableSet_Ioc (heq_Ioc le_rfl),
          ← intervalIntegral.integral_of_le hL_nn]
        have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := L)
          (fun y _ ↦ hasDerivAt_soliton_antideriv R lam y) (hf_cont.intervalIntegrable 0 L)
        rw [hftc, soliton_antideriv_zero, soliton_antideriv_end hlam, sub_self]
      have h2 : ∫ t in L..x, solitonDeriv R lam t = 0 := by
        rw [intervalIntegral.integral_of_le hLx.le]
        refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
        exact Set.indicator_of_notMem (fun (hmem : y ∈ Ioc 0 (2 * R * lam)) ↦
          not_lt.mpr hmem.2 hy.1) _
      rw [h1, h2, zero_add]
    · rw [intervalIntegral.integral_of_le hx]
      refine setIntegral_eq_zero_of_forall_eq_zero fun y _ ↦ ?_
      exact Set.indicator_of_notMem (fun (hmem : y ∈ Ioc 0 (2 * R * lam)) ↦
        hL_nn (hmem.1.le.trans hmem.2)) _

private lemma memLp_solitonDeriv {R lam : ℝ} (hlam : 0 < lam) :
    MemLp (solitonDeriv R lam) 2 airyMeasure := by
  have hf_cont : Continuous (fun y ↦ lam⁻¹ *
      (-Real.tanh (y / lam - R) * (Real.cosh (y / lam - R))⁻¹)) := by
    fun_prop (disch := intro t; exact (Real.cosh_pos _).ne')
  have hdom := memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet lam⁻¹
    (Or.inr (airyMeasure_Ioc_lt_top 0 (2 * R * lam)).ne)
  exact hdom.mono' (hf_cont.measurable.indicator measurableSet_Ioc).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ Real.norm_eq_abs _ ▸ abs_solitonDeriv_le hlam y)

private lemma memLp_solitonWeight {R lam : ℝ} (hlam : 0 < lam) :
    MemLp (fun x : ℝ ↦ Real.sqrt (1 + x) *
      ∫ t in (0 : ℝ)..x,
        ((memLp_solitonDeriv (R := R) hlam).toLp (solitonDeriv R lam) : ℝ → ℝ) t)
      2 airyMeasure := by
  let L : ℝ := 2 * R * lam
  let g : AiryL2 := (memLp_solitonDeriv (R := R) hlam).toLp (solitonDeriv R lam)
  have hprim (x : ℝ) (hx : 0 ≤ x) :
      ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t =
        if x ≤ L then solitonShape R (x / lam - R) else 0 := by
    have hae : (g : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)] solitonDeriv R lam :=
      ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc 0 x) ↦ ht.1) (MemLp.coeFn_toLp _)
    rw [intervalIntegral.integral_of_le hx, integral_congr_ae hae,
      ← intervalIntegral.integral_of_le hx]
    exact integral_solitonDeriv hlam hx
  have hcont_rhs : ContinuousOn (fun x : ℝ ↦
      if x ≤ L then solitonShape R (x / lam - R) else 0) (Ici 0) := by
    let ψ : ℝ → ℝ := fun x ↦ solitonShape R (min x L / lam - R)
    have hψ_cont : Continuous ψ := by
      dsimp only [ψ, solitonShape]
      fun_prop (disch := intro t; exact (Real.cosh_pos _).ne')
    refine hψ_cont.continuousOn.congr fun x _ ↦ ?_
    by_cases hxL : x ≤ L
    · simp only [ψ, hxL, ↓reduceIte, min_eq_left]
    · have hLx : L ≤ x := (not_le.mp hxL).le
      simp only [ψ, hxL, ↓reduceIte, min_eq_right hLx]
      exact (soliton_antideriv_end hlam).symm
  have hmeas_w : AEStronglyMeasurable
      (fun x : ℝ ↦ Real.sqrt (1 + x) * ∫ t in (0 : ℝ)..x, (g : ℝ → ℝ) t) airyMeasure :=
    aestronglyMeasurable_airyMeasure_of_continuousOn
      ((Continuous.continuousOn (by fun_prop)).mul
        ((hcont_rhs.congr fun x hx ↦ hprim x hx).mono Ioi_subset_Ici_self))
  refine (memLp_indicator_const 2 measurableSet_Ioc.nullMeasurableSet (Real.sqrt (1 + L))
    (Or.inr (airyMeasure_Ioc_lt_top 0 L).ne)).mono' hmeas_w ?_
  filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), hprim x hx.le]
  by_cases hxL : x ≤ L
  · simp only [hxL, ↓reduceIte]
    rw [Set.indicator_of_mem (show x ∈ Ioc 0 L from ⟨hx, hxL⟩)]
    have habs_z : |x / lam - R| ≤ R := abs_le.mpr
      ⟨by have : 0 ≤ x / lam := div_nonneg hx.le hlam.le; linarith,
       by have : x / lam ≤ 2 * R := (div_le_iff₀ hlam).mpr hxL; linarith⟩
    have hnn : 0 ≤ solitonShape R (x / lam - R) := solitonShape_nonneg habs_z
    have hle1 : solitonShape R (x / lam - R) ≤ 1 := by
      have h1 : solitonShape R (x / lam - R) ≤ (Real.cosh (x / lam - R))⁻¹ := by
        dsimp only [solitonShape]; linarith [inv_pos.mpr (Real.cosh_pos R)]
      exact h1.trans (inv_le_one_of_one_le₀ (Real.one_le_cosh _))
    rw [abs_of_nonneg hnn]
    calc Real.sqrt (1 + x) * solitonShape R (x / lam - R)
        ≤ Real.sqrt (1 + L) * 1 :=
          mul_le_mul (Real.sqrt_le_sqrt (by linarith)) hle1 hnn (Real.sqrt_nonneg _)
      _ = Real.sqrt (1 + L) := mul_one _
  · simp only [hxL, ↓reduceIte]
    rw [Set.indicator_of_notMem (fun (hmem : x ∈ Ioc 0 L) ↦ hxL hmem.2), abs_zero, mul_zero]

private def solitonTrial {R lam : ℝ} (hlam : 0 < lam) : AiryFormSpace :=
  mkAiryFormSpace ((memLp_solitonDeriv (R := R) hlam).toLp (solitonDeriv R lam))
    (memLp_solitonWeight hlam)

private lemma airyDeriv_solitonTrial_ae {R lam : ℝ} (hlam : 0 < lam) :
    (airyDeriv (solitonTrial (R := R) hlam) : ℝ → ℝ) =ᵐ[airyMeasure] solitonDeriv R lam := by
  rw [solitonTrial, airyDeriv_mkAiryFormSpace]; exact MemLp.coeFn_toLp _

private lemma airyEval_solitonTrial {R lam : ℝ} (hlam : 0 < lam) {x : ℝ} (hx : 0 ≤ x) :
    airyEval (solitonTrial (R := R) hlam) x =
      if x ≤ 2 * R * lam then solitonShape R (x / lam - R) else 0 := by
  rw [airyEval_def]
  have hae : (airyDeriv (solitonTrial (R := R) hlam) : ℝ → ℝ) =ᵐ[volume.restrict (Ioc 0 x)]
      solitonDeriv R lam :=
    ae_restrict_of_airyMeasure (fun t (ht : t ∈ Ioc 0 x) ↦ ht.1)
      (airyDeriv_solitonTrial_ae hlam)
  rw [intervalIntegral.integral_of_le hx, integral_congr_ae hae,
    ← intervalIntegral.integral_of_le hx]
  exact integral_solitonDeriv hlam hx

private lemma airyEval_solitonTrial_of_ge {R lam : ℝ} (hR : 0 < R) (hlam : 0 < lam) {x : ℝ}
    (hx : 2 * R * lam ≤ x) :
    airyEval (solitonTrial (R := R) hlam) x = 0 := by
  rw [airyEval_solitonTrial hlam ((by positivity : 0 ≤ 2 * R * lam).trans hx)]
  split_ifs with h
  · rw [le_antisymm h hx]; exact soliton_antideriv_end hlam
  · rfl

private def solitonI2 (R : ℝ) : ℝ := ∫ z in (-R)..R, solitonShape R z ^ 2

private def solitonID (R : ℝ) : ℝ := ∫ z in (-R)..R, (Real.tanh z * (Real.cosh z)⁻¹) ^ 2

private def solitonI4 (R : ℝ) : ℝ := ∫ z in (-R)..R, solitonShape R z ^ 4

private lemma solitonID_eq (R : ℝ) : solitonID R = (2 / 3 : ℝ) * Real.tanh R ^ 3 := by
  let G : ℝ → ℝ := fun z ↦ (1 / 3 : ℝ) * Real.tanh z ^ 3
  have hd (z : ℝ) : HasDerivAt G ((Real.tanh z * (Real.cosh z)⁻¹) ^ 2) z := by
    refine (((Real.hasDerivAt_tanh z).pow 3).const_mul (1 / 3 : ℝ)).congr_deriv ?_
    simp only [Nat.add_one_sub_one]; ring
  have hcont : Continuous (fun z ↦ (Real.tanh z * (Real.cosh z)⁻¹) ^ 2) := by
    fun_prop (disch := intro z; exact (Real.cosh_pos z).ne')
  rw [solitonID, intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
    (fun z _ ↦ hd z) (hcont.intervalIntegrable (-R) R)]
  dsimp only [G]; rw [Real.tanh_neg]; ring

private lemma solitonID_pos {R : ℝ} (hR : 0 < R) : 0 < solitonID R := by
  rw [solitonID_eq]
  have ht : 0 < Real.tanh R := by simpa only [Real.tanh_zero] using Real.tanh_strictMono hR
  positivity

private lemma solitonID_le (R : ℝ) (hR : 0 < R) : solitonID R ≤ 2 / 3 := by
  rw [solitonID_eq]
  have hpow : Real.tanh R ^ 3 ≤ 1 :=
    pow_le_one₀ (Real.tanh_nonneg_iff.mpr hR.le) (Real.tanh_lt_one R).le
  linarith

private lemma solitonShape_continuous (R : ℝ) : Continuous (solitonShape R) := by
  change Continuous (fun z ↦ (Real.cosh z)⁻¹ - (Real.cosh R)⁻¹)
  fun_prop (disch := intro z; exact (Real.cosh_pos z).ne')

private lemma integral_solitonShape_pow_pos {R : ℝ} (hR : 0 < R) (k : ℕ) :
    0 < ∫ z in (-R)..R, solitonShape R z ^ k := by
  have hle : -R ≤ R := by linarith
  rw [intervalIntegral.integral_of_le hle]
  let c : ℝ := solitonShape R (R / 2) ^ k
  have hc_pos : 0 < c := by
    dsimp only [c, solitonShape]
    have hlt := cosh_lt_cosh_of_nonneg (by positivity) (by linarith : R / 2 < R)
    exact pow_pos (sub_pos.mpr (inv_strictAnti₀ (Real.cosh_pos _) hlt)) k
  have hsub : Ioc (-R / 2) (R / 2) ⊆ Ioc (-R) R := Ioc_subset_Ioc (by linarith) (by linarith)
  have hint_full : IntegrableOn (fun z ↦ solitonShape R z ^ k) (Ioc (-R) R) volume :=
    ((solitonShape_continuous R).pow k).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have h1 : ∫ z in Ioc (-R / 2) (R / 2), c ≤
      ∫ z in Ioc (-R / 2) (R / 2), solitonShape R z ^ k := by
    refine setIntegral_mono_on (integrableOn_const (hs := by simp [Real.volume_Ioc]))
      (hint_full.mono_set hsub) measurableSet_Ioc fun z hz ↦ ?_
    have hz_abs : |z| ≤ R / 2 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have h0 : 0 ≤ solitonShape R (R / 2) :=
      solitonShape_nonneg (by rw [abs_of_pos (half_pos hR)]; linarith)
    have hge : solitonShape R (R / 2) ≤ solitonShape R z := by
      dsimp only [solitonShape]
      exact sub_le_sub_right (inv_anti₀ (Real.cosh_pos z) (cosh_le_cosh_of_abs_le hz_abs)) _
    exact pow_le_pow_left₀ h0 hge k
  have h2 : ∫ z in Ioc (-R / 2) (R / 2), solitonShape R z ^ k ≤
      ∫ z in Ioc (-R) R, solitonShape R z ^ k :=
    setIntegral_mono_set hint_full (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      exact pow_nonneg (solitonShape_nonneg (abs_le.mpr ⟨hz.1.le, hz.2⟩)) k)
      (Eventually.of_forall fun _ hz ↦ hsub hz)
  have hval : ∫ z in Ioc (-R / 2) (R / 2), c = c * R := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  linarith [mul_pos hc_pos hR]

private lemma solitonI2_le {R : ℝ} (hR : 0 < R) : solitonI2 R ≤ 2 := by
  have hle : -R ≤ R := by linarith
  rw [solitonI2, intervalIntegral.integral_of_le hle]
  have hint1 : IntegrableOn (fun z ↦ solitonShape R z ^ 2) (Ioc (-R) R) volume :=
    ((solitonShape_continuous R).pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hcont2 : Continuous (fun z : ℝ ↦ (Real.cosh z)⁻¹ ^ 2) := by
    fun_prop (disch := intro z; exact (Real.cosh_pos z).ne')
  have hint2 : IntegrableOn (fun z ↦ (Real.cosh z)⁻¹ ^ 2) (Ioc (-R) R) volume :=
    hcont2.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono : ∫ z in Ioc (-R) R, solitonShape R z ^ 2 ≤
      ∫ z in Ioc (-R) R, (Real.cosh z)⁻¹ ^ 2 := by
    refine setIntegral_mono_on hint1 hint2 measurableSet_Ioc fun z hz ↦ ?_
    have h1 : solitonShape R z ≤ (Real.cosh z)⁻¹ := by
      dsimp only [solitonShape]; linarith [inv_pos.mpr (Real.cosh_pos R)]
    exact pow_le_pow_left₀ (solitonShape_nonneg (abs_le.mpr ⟨hz.1.le, hz.2⟩)) h1 2
  have hval : ∫ z in Ioc (-R) R, (Real.cosh z)⁻¹ ^ 2 = 2 * Real.tanh R := by
    rw [← intervalIntegral.integral_of_le hle]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
      (fun z _ ↦ (Real.hasDerivAt_tanh z).congr_deriv (by simp [one_div, inv_pow]))
      (hcont2.intervalIntegrable (-R) R)
    rw [hftc, Real.tanh_neg]; ring
  linarith [Real.tanh_lt_one R]

private lemma solitonI4_ge {R : ℝ} (hR : 0 < R) :
    2 * Real.tanh R - (2 / 3 : ℝ) * Real.tanh R ^ 3 - 8 * R * (Real.cosh R)⁻¹ ≤ solitonI4 R := by
  have hle : -R ≤ R := by linarith
  rw [solitonI4, intervalIntegral.integral_of_le hle]
  have hcont4 : Continuous (fun z : ℝ ↦ (Real.cosh z)⁻¹ ^ 4) := by
    fun_prop (disch := intro z; exact (Real.cosh_pos z).ne')
  have hint_lb : IntegrableOn (fun z : ℝ ↦ (Real.cosh z)⁻¹ ^ 4 - 4 * (Real.cosh R)⁻¹)
      (Ioc (-R) R) volume :=
    (hcont4.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self).sub
      (integrableOn_const (hs := by simp [Real.volume_Ioc]))
  have hint_4 : IntegrableOn (fun z ↦ solitonShape R z ^ 4) (Ioc (-R) R) volume :=
    ((solitonShape_continuous R).pow 4).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hmono : ∫ z in Ioc (-R) R, ((Real.cosh z)⁻¹ ^ 4 - 4 * (Real.cosh R)⁻¹) ≤
      ∫ z in Ioc (-R) R, solitonShape R z ^ 4 := by
    refine setIntegral_mono_on hint_lb hint_4 measurableSet_Ioc fun z _ ↦ ?_
    let a : ℝ := (Real.cosh z)⁻¹; let b : ℝ := (Real.cosh R)⁻¹
    have ha1 : a ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_cosh z)
    have ha0 : 0 ≤ a := inv_nonneg.mpr (Real.cosh_pos z).le
    have hb0 : 0 ≤ b := inv_nonneg.mpr (Real.cosh_pos R).le
    have hpoly : a ^ 4 - 4 * a ^ 3 * b ≤ (a - b) ^ 4 := by
      have hid : (a - b) ^ 4 - (a ^ 4 - 4 * a ^ 3 * b) =
          b ^ 2 * ((2 * a - b) ^ 2 + 2 * a ^ 2) := by ring
      nlinarith [mul_nonneg (sq_nonneg b) (add_nonneg (sq_nonneg (2 * a - b))
        (mul_nonneg zero_le_two (sq_nonneg a)))]
    have hab : a ^ 3 * b ≤ b := mul_le_of_le_one_left hb0 (pow_le_one₀ ha0 ha1)
    change a ^ 4 - 4 * b ≤ (a - b) ^ 4; linarith
  have hval_cosh4 : ∫ z in Ioc (-R) R, (Real.cosh z)⁻¹ ^ 4 =
      2 * Real.tanh R - (2 / 3 : ℝ) * Real.tanh R ^ 3 := by
    rw [← intervalIntegral.integral_of_le hle]
    let H : ℝ → ℝ := fun z ↦ Real.tanh z - (1 / 3 : ℝ) * Real.tanh z ^ 3
    have hd (z : ℝ) : HasDerivAt H ((Real.cosh z)⁻¹ ^ 4) z := by
      have h1 := Real.hasDerivAt_tanh z
      have h2 := ((Real.hasDerivAt_tanh z).pow 3).const_mul (1 / 3 : ℝ)
      refine (h1.sub h2).congr_deriv ?_
      have hsq := Real.one_sub_tanh_sq z
      simp only [Nat.add_one_sub_one]
      rw [show 1 / Real.cosh z ^ 2 = (Real.cosh z)⁻¹ ^ 2 by ring] at hsq ⊢
      push_cast; linear_combination (Real.cosh z)⁻¹ ^ 2 * hsq
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -R) (b := R)
      (fun z _ ↦ hd z) (hcont4.intervalIntegrable (-R) R)
    rw [hftc]; dsimp only [H]; rw [Real.tanh_neg]; ring
  have hval_const : ∫ z in Ioc (-R) R, 4 * (Real.cosh R)⁻¹ = 8 * R * (Real.cosh R)⁻¹ := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  have hsub_int : ∫ z in Ioc (-R) R, ((Real.cosh z)⁻¹ ^ 4 - 4 * (Real.cosh R)⁻¹) =
      (∫ z in Ioc (-R) R, (Real.cosh z)⁻¹ ^ 4) - ∫ z in Ioc (-R) R, 4 * (Real.cosh R)⁻¹ :=
    integral_sub (hcont4.continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      (integrableOn_const (hs := by simp [Real.volume_Ioc]))
  rw [hsub_int, hval_cosh4, hval_const] at hmono
  exact hmono

private lemma tendsto_solitonI4_lb :
    Tendsto (fun R : ℝ ↦ 2 * Real.tanh R - (2 / 3 : ℝ) * Real.tanh R ^ 3 -
      8 * R * (Real.cosh R)⁻¹) atTop (𝓝 (4 / 3 : ℝ)) := by
  have h1 : Tendsto (fun R : ℝ ↦ 2 * Real.tanh R - (2 / 3 : ℝ) * Real.tanh R ^ 3)
      atTop (𝓝 (4 / 3 : ℝ)) := by
    have hlim := (tendsto_const_nhds (x := (2 : ℝ)).mul Real.tendsto_tanh_atTop).sub
      (tendsto_const_nhds (x := (2 / 3 : ℝ)).mul (Real.tendsto_tanh_atTop.pow 3))
    norm_num at hlim; exact hlim
  have h2 : Tendsto (fun R : ℝ ↦ 8 * R * (Real.cosh R)⁻¹) atTop (𝓝 0) := by
    have hpow := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).const_mul 16
    rw [mul_zero] at hpow
    refine squeeze_zero' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR; positivity)
      ?_ hpow
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have hcosh : Real.exp R / 2 ≤ Real.cosh R := by rw [Real.cosh_eq]; linarith [Real.exp_pos (-R)]
    have hinv : (Real.cosh R)⁻¹ ≤ 2 * Real.exp (-R) := by
      rw [Real.exp_neg]
      have hle := inv_anti₀ (by positivity : 0 < Real.exp R / 2) hcosh
      rw [inv_div, div_eq_mul_inv, mul_comm] at hle
      exact hle.trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left hinv (by positivity : 0 ≤ 8 * R)).trans_eq (by simp; ring)
  simpa only [sub_zero] using h1.sub h2

private lemma solitonTrial_change_of_vars {R lam : ℝ} (hlam : 0 < lam) (f : ℝ → ℝ) :
    ∫ x in (0 : ℝ)..(2 * R * lam), f (x / lam - R) = lam * ∫ z in (-R)..R, f z := by
  have hcomp := intervalIntegral.integral_comp_mul_add f (inv_ne_zero hlam.ne') (-R)
    (a := (0 : ℝ)) (b := 2 * R * lam)
  have h1 : lam⁻¹ * 0 + -R = -R := by ring
  have h2 : lam⁻¹ * (2 * R * lam) + -R = R := by field_simp [hlam.ne']; ring
  rw [h1, h2, smul_eq_mul, inv_inv] at hcomp
  simpa only [div_eq_mul_inv, mul_comm _ lam⁻¹, ← sub_eq_add_neg] using hcomp

private lemma norm_airyFormInclusion_solitonTrial_sq {R lam : ℝ} (hR : 0 < R) (hlam : 0 < lam) :
    ‖airyFormInclusion (solitonTrial (R := R) hlam)‖ ^ 2 = lam * solitonI2 R := by
  let u := solitonTrial (R := R) hlam; let L : ℝ := 2 * R * lam
  rw [← integral_airyEval_sq u]
  have hae : (fun x ↦ airyEval u x ^ 2) =ᵐ[airyMeasure]
      Set.indicator (Ioc 0 L) (fun x ↦ airyEval u x ^ 2) := by
    filter_upwards [ae_pos_airyMeasure] with x (hx : 0 < x)
    by_cases hxL : x ≤ L
    · rw [Set.indicator_of_mem (show x ∈ Ioc 0 L from ⟨hx, hxL⟩)]
    · rw [Set.indicator_of_notMem (fun (h : x ∈ Ioc 0 L) ↦ hxL h.2),
        airyEval_solitonTrial_of_ge hR hlam (not_le.mp hxL).le, zero_pow two_ne_zero]
  rw [integral_congr_ae hae, integral_indicator measurableSet_Ioc, airyMeasure_def,
    Measure.restrict_restrict measurableSet_Ioc, inter_eq_left.mpr Ioc_subset_Ioi_self]
  have hcongr : Set.EqOn (fun x ↦ airyEval u x ^ 2) (fun x ↦ solitonShape R (x / lam - R) ^ 2)
      (Ioc 0 L) := fun x hx ↦ by
    dsimp only [u]
    rw [airyEval_solitonTrial hlam hx.1.le, ite_eq_left_iff.mpr (fun h ↦ (h hx.2).elim)]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ L)]
  exact solitonTrial_change_of_vars hlam (fun z ↦ solitonShape R z ^ 2)

private lemma integral_pow_four_solitonTrial {R lam : ℝ} (hR : 0 < R) (hlam : 0 < lam) :
    ∫ x in (0 : ℝ)..(2 * R * lam), airyEval (solitonTrial (R := R) hlam) x ^ 4 =
      lam * solitonI4 R := by
  let u := solitonTrial (R := R) hlam; let L : ℝ := 2 * R * lam
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ L)]
  have hcongr : Set.EqOn (fun x ↦ airyEval u x ^ 4) (fun x ↦ solitonShape R (x / lam - R) ^ 4)
      (Ioc 0 L) := fun x hx ↦ by
    dsimp only [u]
    rw [airyEval_solitonTrial hlam hx.1.le, ite_eq_left_iff.mpr (fun h ↦ (h hx.2).elim)]
  rw [setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ L)]
  exact solitonTrial_change_of_vars hlam (fun z ↦ solitonShape R z ^ 4)

private lemma norm_airyDeriv_solitonTrial_sq {R lam : ℝ} (hR : 0 < R) (hlam : 0 < lam) :
    ‖airyDeriv (solitonTrial (R := R) hlam)‖ ^ 2 = lam⁻¹ * solitonID R := by
  let u := solitonTrial (R := R) hlam; let L : ℝ := 2 * R * lam
  rw [← integral_airyDeriv_sq u]
  have hae : (fun x ↦ (airyDeriv u : ℝ → ℝ) x ^ 2) =ᵐ[airyMeasure]
      fun x ↦ solitonDeriv R lam x ^ 2 := by
    filter_upwards [airyDeriv_solitonTrial_ae hlam] with x hx; rw [hx]
  have hae_ind : (fun x ↦ solitonDeriv R lam x ^ 2) =ᵐ[airyMeasure]
      Set.indicator (Ioc 0 L)
        (fun y ↦ (lam⁻¹ * (-Real.tanh (y / lam - R) * (Real.cosh (y / lam - R))⁻¹)) ^ 2) := by
    refine Eventually.of_forall fun y ↦ ?_
    dsimp only [solitonDeriv]
    by_cases hy : y ∈ Ioc 0 L
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_pow two_ne_zero]
  rw [integral_congr_ae hae, integral_congr_ae hae_ind, integral_indicator measurableSet_Ioc,
    airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr Ioc_subset_Ioi_self,
    ← intervalIntegral.integral_of_le (by positivity : 0 ≤ L)]
  have hf_eq : (fun y ↦ (lam⁻¹ * (-Real.tanh (y / lam - R) *
      (Real.cosh (y / lam - R))⁻¹)) ^ 2) =
      fun y ↦ lam⁻¹ ^ 2 * (Real.tanh (y / lam - R) * (Real.cosh (y / lam - R))⁻¹) ^ 2 :=
    funext fun y ↦ by ring
  rw [hf_eq, intervalIntegral.integral_const_mul,
    solitonTrial_change_of_vars hlam (fun z ↦ (Real.tanh z * (Real.cosh z)⁻¹) ^ 2)]
  dsimp only [solitonID]; field_simp [hlam.ne']

private lemma solitonTrial_tail_lower_bound {β R lam : ℝ} (hβ : 0 < β) (hR : 0 < R)
    (hlam : 0 < lam) (a : ℝ) :
    let L : ℝ := 2 * R * lam
    let d_u : ℝ := solitonID R / (lam ^ 2 * solitonI2 R) + L
    let σ_u : ℝ := Real.sqrt ((1 / 4 : ℝ) * lam * solitonI4 R)
    let t : ℝ := (Real.sqrt β * (lam * solitonI2 R) / (4 * σ_u)) * (a + d_u)
    gaussianQ t ≤ (twBetaLaw β).real (Ioi a) := by
  intro L d_u σ_u t
  let u := solitonTrial (R := R) hlam
  have hL : 0 < L := by positivity
  have hI2 : 0 < solitonI2 R := integral_solitonShape_pow_pos hR 2
  have hI4 : 0 < solitonI4 R := integral_solitonShape_pow_pos hR 4
  have hσ_pos : 0 < σ_u := by dsimp only [σ_u]; positivity
  have hJu_sq : ‖airyFormInclusion u‖ ^ 2 = lam * solitonI2 R :=
    norm_airyFormInclusion_solitonTrial_sq hR hlam
  have hDu_sq : ‖airyDeriv u‖ ^ 2 = lam⁻¹ * solitonID R :=
    norm_airyDeriv_solitonTrial_sq hR hlam
  have hu_ne : u ≠ 0 := by
    rw [← norm_airyFormInclusion_pos_iff]
    nlinarith [norm_nonneg (airyFormInclusion u), mul_pos hlam hI2]
  have hu_ge : ∀ x ≥ L, airyEval u x = 0 := fun _ hx ↦ airyEval_solitonTrial_of_ge hR hlam hx
  have heq_m : volume.restrict (Ioc 0 L) = airyMeasure.restrict (Ioc 0 L) := by
    rw [airyMeasure_def, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_left.mpr Ioc_subset_Ioi_self]
  have hdet_le : ∫ x in Ioc 0 L, (airyDeriv u x ^ 2 + x * airyEval u x ^ 2) ≤
      d_u * ‖airyFormInclusion u‖ ^ 2 := by
    have h1 : IntegrableOn (fun x ↦ airyDeriv u x ^ 2) (Ioc 0 L) volume :=
      (Lp.memLp (airyDeriv u)).integrable_sq.mono_measure
        (restrict_le_airyMeasure Ioc_subset_Ioi_self)
    have h2 : IntegrableOn (fun x ↦ x * airyEval u x ^ 2) (Ioc 0 L) volume :=
      (continuous_id.continuousOn.mul (((continuousOn_airyEval u).mono
        fun _ (hx : _ ∈ Icc 0 L) ↦ hx.1).pow 2)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [integral_add h1 h2]
    have hD_le : ∫ x in Ioc 0 L, (airyDeriv u : ℝ → ℝ) x ^ 2 ≤ ‖airyDeriv u‖ ^ 2 := by
      rw [← integral_airyDeriv_sq u, heq_m]
      exact setIntegral_le_integral (Lp.memLp (airyDeriv u)).integrable_sq
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
    have hx_le : ∫ x in Ioc 0 L, x * airyEval u x ^ 2 ≤ L * ‖airyFormInclusion u‖ ^ 2 := by
      have hm := setIntegral_mono_on h2 (((integrable_airyEval_sq u).mono_measure
        (restrict_le_airyMeasure Ioc_subset_Ioi_self)).const_mul L) measurableSet_Ioc
        fun x hx ↦ mul_le_mul_of_nonneg_right hx.2 (sq_nonneg _)
      rw [integral_const_mul] at hm
      have hJ_le : ∫ x in Ioc 0 L, airyEval u x ^ 2 ≤ ‖airyFormInclusion u‖ ^ 2 := by
        rw [← integral_airyEval_sq u, heq_m]
        exact setIntegral_le_integral (integrable_airyEval_sq u)
          (Eventually.of_forall fun _ ↦ sq_nonneg _)
      exact hm.trans (mul_le_mul_of_nonneg_left hJ_le hL.le)
    have hD_eq : ‖airyDeriv u‖ ^ 2 = (solitonID R / (lam ^ 2 * solitonI2 R)) *
        ‖airyFormInclusion u‖ ^ 2 := by
      rw [hDu_sq, hJu_sq]; field_simp [hlam.ne', hI2.ne']
    linarith
  let Q_fn : C(ℝ≥0, ℝ) → ℝ := fun γ ↦ wienerAiryQuadIntegral (fun x ↦ γ x.toNNReal) 0 L u
  let v₀ : ℝ≥0 := NNReal.mk ((1 / 4 : ℝ) * ∫ x in (0 : ℝ)..L, airyEval u x ^ 4)
    (mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hL.le fun _ _ ↦ by positivity))
  have hv₀_eq : (v₀ : ℝ) = σ_u ^ 2 := by
    change (1 / 4 : ℝ) * ∫ x in (0 : ℝ)..L, airyEval u x ^ 4 = σ_u ^ 2
    dsimp only [σ_u]
    rw [integral_pow_four_solitonTrial hR hlam, Real.sq_sqrt (by positivity)]; ring
  have hQ_law : HasLaw Q_fn (gaussianReal 0 v₀) canonicalWienerMeasure :=
    canonicalWienerMeasure_hasLaw_wienerAiryQuadIntegral_zero hL u (hu_ge L le_rfl)
  have hstd_law : HasLaw (fun γ ↦ -Q_fn γ / σ_u) (gaussianReal 0 1) canonicalWienerMeasure := by
    have hdiv := gaussianReal_div_const (by simpa only [neg_zero] using gaussianReal_neg hQ_law) σ_u
    have hvar1 : v₀ / NNReal.mk (σ_u ^ 2) (sq_nonneg σ_u) = (1 : ℝ≥0) :=
      NNReal.coe_injective (by simp [hv₀_eq, hσ_pos.ne'])
    rwa [zero_div, hvar1] at hdiv
  have htail_eq :
      gaussianQ t = canonicalWienerMeasure.real {γ : C(ℝ≥0, ℝ) | t < -Q_fn γ / σ_u} := by
    rw [gaussianQ_eq_measureReal_Ioi, hstd_law.measureReal_eq measurableSet_Ioi]; rfl
  have htw_eq : (twBetaLaw β).real (Ioi a) =
      canonicalWienerMeasure.real
        {γ : C(ℝ≥0, ℝ) | a < -betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0} := by
    have hlaw :=
      isBrownianReal_eval_canonicalWienerMeasure.hasLaw_neg_betaAiryPathEigenvalue_zero β
    rw [hlaw.measureReal_eq measurableSet_Ioi]; rfl
  rw [htail_eq, htw_eq]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [ae_admissible_canonicalWienerMeasure] with γ ⟨C, hγ⟩ ht_gt
  have hform := betaAiryForm_interval_eq_of_eqOn_zero β (fun x ↦ γ x.toNNReal) hγ le_rfl hL.le u
    (fun x hx ↦ by rw [show x = 0 from le_antisymm hx.2 hx.1, airyEval_zero_arg]) hu_ge
  have hray := betaAiryEigenvalue_zero_le_rayleigh β (fun x ↦ γ x.toNNReal) hγ hu_ne
  rw [← betaAiryPathEigenvalue_of_admissible β hγ 0] at hray
  have hJu_pos : 0 < ‖airyFormInclusion u‖ ^ 2 := by rw [hJu_sq]; positivity
  have hform_le : betaAiryPathEigenvalue β (fun x ↦ γ x.toNNReal) 0 ≤
      d_u + 4 * (Real.sqrt β)⁻¹ * Q_fn γ / ‖airyFormInclusion u‖ ^ 2 := by
    refine hray.trans ?_; rw [hform, add_div]; gcongr; exact (div_le_iff₀ hJu_pos).mpr hdet_le
  have hQ_gt : (Real.sqrt β * (lam * solitonI2 R) / 4) * (a + d_u) < -Q_fn γ := by
    have h1 := (lt_div_iff₀ hσ_pos).mp ht_gt
    have heq : t * σ_u = (Real.sqrt β * (lam * solitonI2 R) / 4) * (a + d_u) := by
      dsimp only [t]; field_simp [hσ_pos.ne']
    linarith
  have hmul := mul_lt_mul_of_pos_left hQ_gt
    (by rw [hJu_sq]; positivity : 0 < 4 * (Real.sqrt β)⁻¹ / ‖airyFormInclusion u‖ ^ 2)
  have hcancel : (4 * (Real.sqrt β)⁻¹ / ‖airyFormInclusion u‖ ^ 2) *
      ((Real.sqrt β * (lam * solitonI2 R) / 4) * (a + d_u)) = a + d_u := by
    rw [hJu_sq]; field_simp [(Real.sqrt_pos.mpr hβ).ne', hlam.ne', hI2.ne']
  rw [hcancel] at hmul
  have hneg_mul : (4 * (Real.sqrt β)⁻¹ / ‖airyFormInclusion u‖ ^ 2) * (-Q_fn γ) =
      -(4 * (Real.sqrt β)⁻¹ * Q_fn γ / ‖airyFormInclusion u‖ ^ 2) := by ring
  linarith

/-- **Strict positivity of Tracy--Widom `β` right-tail probabilities** for all `β > 0` and
`a : ℝ`. -/
theorem twBetaLaw_Ioi_pos {β : ℝ} (hβ : 0 < β) (a : ℝ) :
    0 < (twBetaLaw β).real (Ioi a) := by
  let a₀ : ℝ := max a 1
  have hmono : (twBetaLaw β).real (Ioi a₀) ≤ (twBetaLaw β).real (Ioi a) :=
    measureReal_mono (Ioi_subset_Ioi (le_max_left a 1))
  exact (gaussianQ_pos _).trans_le
    ((solitonTrial_tail_lower_bound hβ zero_lt_one zero_lt_one a₀).trans hmono)

/-- **Asymptotic Tracy--Widom `β` right-tail lower bound**: for every `β > 0` and `ε > 0`,
eventually as `a → +∞`, `-(2 / 3) * β - ε ≤ a ^ (-3 / 2) * Real.log ((twBetaLaw β).real (Ioi a))`.
-/
theorem eventually_le_rpow_neg_three_halves_mul_log_twBetaLaw_Ioi {β : ℝ} (hβ : 0 < β)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ a : ℝ in atTop,
      -((2 / 3 : ℝ) * β) - ε ≤ a ^ (-(3 : ℝ) / 2) * Real.log ((twBetaLaw β).real (Ioi a)) := by
  let thr : ℝ := (4 / 3 : ℝ) * ((2 / 3 : ℝ) * β) / ((2 / 3 : ℝ) * β + ε / 4)
  have hthresh : thr < 4 / 3 := by dsimp only [thr]; rw [div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨R, hR⟩ :=
    ((tendsto_solitonI4_lb.eventually (Ioi_mem_nhds hthresh)).and (eventually_gt_atTop 0)).exists
  have hR_pos : 0 < R := hR.2
  have hR_lb : thr < solitonI4 R := hR.1.trans_le (solitonI4_ge hR_pos)
  have hI2_pos : 0 < solitonI2 R := integral_solitonShape_pow_pos hR_pos 2
  have hID_pos : 0 < solitonID R := solitonID_pos hR_pos
  have hI4_pos : 0 < solitonI4 R := integral_solitonShape_pow_pos hR_pos 4
  let c : ℝ := Real.sqrt (3 * solitonID R / solitonI2 R)
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hc_sq : c ^ 2 = 3 * solitonID R / solitonI2 R := Real.sq_sqrt (by positivity)
  have hcoeff_ub : (2 / 9 : ℝ) * β * (c * solitonI2 R ^ 2) / solitonI4 R <
      (2 / 3 : ℝ) * β + ε / 4 := by
    have hc_prod_sq : (c * solitonI2 R ^ 2) ^ 2 ≤ 16 := by
      rw [mul_pow, hc_sq, show 3 * solitonID R / solitonI2 R * (solitonI2 R ^ 2) ^ 2 =
        3 * solitonID R * solitonI2 R ^ 3 by field_simp [hI2_pos.ne']]
      nlinarith [solitonID_le R hR_pos,
        pow_le_pow_left₀ hI2_pos.le (solitonI2_le hR_pos) 3]
    have hc_prod_le : c * solitonI2 R ^ 2 ≤ 4 := by nlinarith [hc_prod_sq, hI2_pos, hc_pos]
    have hdiv_le : (2 / 9 : ℝ) * β * (c * solitonI2 R ^ 2) / solitonI4 R ≤
        (8 / 9 : ℝ) * β / solitonI4 R :=
      div_le_div_of_nonneg_right (by nlinarith) hI4_pos.le
    have hthr_lt : (8 / 9 : ℝ) * β / solitonI4 R < (2 / 3 : ℝ) * β + ε / 4 := by
      rw [div_lt_iff₀ hI4_pos]
      have hmul := mul_lt_mul_of_pos_right hR_lb (by positivity : 0 < (2 / 3 : ℝ) * β + ε / 4)
      dsimp only [thr] at hmul; rw [div_mul_cancel₀ _ (by positivity)] at hmul; linarith
    exact hdiv_le.trans_lt hthr_lt
  let C_R : ℝ := (2 / 9 : ℝ) * β * (c * solitonI2 R ^ 2) / solitonI4 R
  let K : ℝ := Real.sqrt β * (c * solitonI2 R) / (2 * Real.sqrt (c * solitonI4 R)) *
    (4 / 3 + 2 * R * c)
  let C_pre : ℝ := Real.sqrt (2 * Real.pi) * (2 * K + 2)
  have hC_pre_pos : 0 < C_pre := by dsimp only [C_pre, K]; positivity
  have hCR_pos : 0 < C_R := by dsimp only [C_R]; positivity
  have h1 : ∀ᶠ a : ℝ in atTop,
      (4 / 3 + 2 * R * c * (a * Real.sqrt a)⁻¹) ^ 2 ≤
        ((2 / 3 : ℝ) * β + ε / 2) / ((9 / 16 : ℝ) * C_R) := by
    have hinv : Tendsto (fun a : ℝ ↦ (a * Real.sqrt a)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_id.atTop_mul_atTop₀ Real.tendsto_sqrt_atTop)
    have hlim : Tendsto (fun a : ℝ ↦ (4 / 3 + 2 * R * c * (a * Real.sqrt a)⁻¹) ^ 2)
        atTop (𝓝 ((4 / 3 : ℝ) ^ 2)) := by
      simpa using ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).pow 2)
    have hgt : (4 / 3 : ℝ) ^ 2 < ((2 / 3 : ℝ) * β + ε / 2) / ((9 / 16 : ℝ) * C_R) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [hcoeff_ub]
    exact (hlim.eventually (Iio_mem_nhds hgt)).mono fun _ h ↦ h.le
  have h2 : ∀ᶠ a : ℝ in atTop, C_pre / Real.sqrt a ≤ ε / 2 :=
    (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop).eventually
      (Iic_mem_nhds (by linarith))
  filter_upwards [eventually_ge_atTop (1 : ℝ), h1, h2] with a ha1 ha_sq ha_pre
  have ha_pos : 0 < a := zero_lt_one.trans_le ha1
  let lam : ℝ := c / Real.sqrt a
  have hlam_pos : 0 < lam := by dsimp only [lam]; positivity
  let d_u : ℝ := solitonID R / (lam ^ 2 * solitonI2 R) + 2 * R * lam
  let σ_u : ℝ := Real.sqrt ((1 / 4 : ℝ) * lam * solitonI4 R)
  let t : ℝ := (Real.sqrt β * (lam * solitonI2 R) / (4 * σ_u)) * (a + d_u)
  have hdu_eq : a + d_u = (4 / 3 : ℝ) * a + 2 * R * c / Real.sqrt a := by
    have hterm : solitonID R / (lam ^ 2 * solitonI2 R) = a / 3 := by
      dsimp only [lam]; rw [div_pow, Real.sq_sqrt ha_pos.le, div_mul_eq_mul_div,
        div_div_eq_mul_div, hc_sq]; field_simp [hI2_pos.ne', hID_pos.ne']
    dsimp only [d_u, lam]; rw [hterm]; ring
  have harpow_neg : a ^ (-(3 : ℝ) / 2) = (a * Real.sqrt a)⁻¹ := by
    rw [show -(3 : ℝ) / 2 = -((3 : ℝ) / 2) by ring, Real.rpow_neg ha_pos.le,
      show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha_pos, Real.rpow_one,
      Real.sqrt_eq_rpow]
  have ht_nn : 0 ≤ t := by dsimp only [t, σ_u]; rw [hdu_eq]; positivity
  have ht_ub : t ≤ K * a := by
    have hσ_eq : 4 * σ_u = 2 * Real.sqrt (c * solitonI4 R) / Real.sqrt (Real.sqrt a) := by
      dsimp only [σ_u, lam]
      rw [show (1 / 4 : ℝ) * (c / Real.sqrt a) * solitonI4 R =
          (2 : ℝ)⁻¹ ^ 2 * (c * solitonI4 R * (Real.sqrt a)⁻¹) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity),
        Real.sqrt_mul (by positivity), Real.sqrt_inv]
      ring
    have h1_eq : Real.sqrt β * (lam * solitonI2 R) / (4 * σ_u) =
        Real.sqrt β * (c * solitonI2 R) / (2 * Real.sqrt (c * solitonI4 R)) *
          (Real.sqrt (Real.sqrt a) / Real.sqrt a) := by
      rw [hσ_eq]; dsimp only [lam]
      field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < c * solitonI4 R)).ne',
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha_pos)).ne', (Real.sqrt_pos.mpr ha_pos).ne']
    have hs1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.mpr ha1
    have hratio : Real.sqrt (Real.sqrt a) / Real.sqrt a ≤ 1 := div_le_one_of_le₀
      (Real.sqrt_le_iff.mpr ⟨zero_le_one.trans hs1, by nlinarith⟩) (by positivity)
    have hdu_ub : a + d_u ≤ (4 / 3 + 2 * R * c) * a := by
      rw [hdu_eq]
      have : 2 * R * c / Real.sqrt a ≤ 2 * R * c * a := by
        rw [div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left ((inv_le_one_of_one_le₀ hs1).trans ha1) (by positivity)
      linarith
    have hpre : Real.sqrt β * (lam * solitonI2 R) / (4 * σ_u) ≤
        Real.sqrt β * (c * solitonI2 R) / (2 * Real.sqrt (c * solitonI4 R)) := by
      rw [h1_eq]; exact mul_le_of_le_one_right (by positivity) hratio
    dsimp only [t, K]
    exact (mul_le_mul hpre hdu_ub (by rw [hdu_eq]; positivity) (by positivity)).trans_eq (by ring)
  have ht2_ub : t ^ 2 / 2 ≤ ((2 / 3 : ℝ) * β + ε / 2) * (a * Real.sqrt a) := by
    have hσ_sq : σ_u ^ 2 = (1 / 4 : ℝ) * lam * solitonI4 R := by
      dsimp only [σ_u]; exact Real.sq_sqrt (by positivity)
    have hfactor : t ^ 2 / 2 = ((9 / 16 : ℝ) * C_R) * (a * Real.sqrt a) *
        (4 / 3 + 2 * R * c * (a * Real.sqrt a)⁻¹) ^ 2 := by
      dsimp only [t]
      rw [hdu_eq, mul_pow, div_pow, mul_pow, mul_pow, mul_pow, Real.sq_sqrt hβ.le, hσ_sq]
      dsimp only [C_R, lam]
      field_simp [hI4_pos.ne', ha_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne', hc_pos.ne']
      rw [Real.sq_sqrt ha_pos.le]; ring
    rw [hfactor]
    exact (mul_le_mul_of_nonneg_left ha_sq (by positivity :
      0 ≤ (9 / 16 : ℝ) * C_R * (a * Real.sqrt a))).trans_eq (by field_simp [hCR_pos.ne'])
  have hpdf : gaussianPDFReal 0 1 t = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2) := by
    rw [gaussianPDFReal_def]; simp [neg_div]
  have hsqrt_t_le : Real.sqrt (t ^ 2 + 4) ≤ t + 2 :=
    Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith [mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) ht_nn]⟩
  have hden_ub : Real.sqrt (2 * Real.pi) * (Real.sqrt (t ^ 2 + 4) + t) ≤ C_pre * a := by
    have h1' : Real.sqrt (t ^ 2 + 4) + t ≤ 2 * (K * a) + 2 := by linarith [hsqrt_t_le, ht_ub]
    have hsum : Real.sqrt (t ^ 2 + 4) + t ≤ (2 * K + 2) * a := by linarith
    dsimp only [C_pre]; rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg _)
  have hlower_le : Real.exp (-t ^ 2 / 2) / (C_pre * a) ≤ (twBetaLaw β).real (Ioi a) := by
    have h1_le : Real.exp (-t ^ 2 / 2) / (C_pre * a) ≤
        2 * gaussianPDFReal 0 1 t / (Real.sqrt (t ^ 2 + 4) + t) := by
      rw [hpdf, show 2 * ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-t ^ 2 / 2)) /
          (Real.sqrt (t ^ 2 + 4) + t) =
          2 * Real.exp (-t ^ 2 / 2) /
            (Real.sqrt (2 * Real.pi) * (Real.sqrt (t ^ 2 + 4) + t)) by
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']]
      exact div_le_div₀ (by positivity) (by linarith [Real.exp_pos (-t ^ 2 / 2)])
        (by positivity) hden_ub
    exact h1_le.trans
      ((two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ t).le.trans
        (solitonTrial_tail_lower_bound hβ hR_pos hlam_pos a))
  have hlog_ge : -t ^ 2 / 2 - Real.log (C_pre * a) ≤
      Real.log ((twBetaLaw β).real (Ioi a)) := by
    have hlog_mono := Real.log_le_log (by positivity : 0 < Real.exp (-t ^ 2 / 2) / (C_pre * a))
      hlower_le
    rw [Real.log_div (Real.exp_pos _).ne' (by positivity), Real.log_exp] at hlog_mono
    linarith
  have hlog_pre : Real.log (C_pre * a) ≤ C_pre * a :=
    (Real.log_le_sub_one_of_pos (mul_pos hC_pre_pos ha_pos)).trans (by linarith)
  have hmain : -(((2 / 3 : ℝ) * β + ε / 2) * (a * Real.sqrt a)) - C_pre * a ≤
      Real.log ((twBetaLaw β).real (Ioi a)) := by
    linarith [show -t ^ 2 / 2 = -(t ^ 2 / 2) by ring]
  rw [harpow_neg]
  have hmul := mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ (a * Real.sqrt a)⁻¹)
  have hlhs : (a * Real.sqrt a)⁻¹ *
      (-(((2 / 3 : ℝ) * β + ε / 2) * (a * Real.sqrt a)) - C_pre * a) =
      -((2 / 3 : ℝ) * β) - ε / 2 - C_pre / Real.sqrt a := by
    field_simp [ha_pos.ne', (Real.sqrt_pos.mpr ha_pos).ne']; ring
  linarith

end ProbabilityTheory

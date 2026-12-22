module

public import PaperLib.Probability.CentralLimitTheorem.MartingaleArray

import PaperLib.Probability.Martingale.OptionalStopping.DriftWaitingTime
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.BorelCantelli
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Rademacher.Basic

/-!
# Hall–Heyde Martingale Central Limit Theorem via Optional Quadratic Variation

This module proves the Hall–Heyde martingale central limit theorem under asymptotic negligibility
of the row maxima, convergence in probability of the **optional** (unconditioned) quadratic
variation `∑ j, ξ n j ^ 2 →^P v`, and uniform `L¹`-boundedness of `max_j ξ n j ^ 2`, via
McLeish's predictable-stopping trigonometric product method under standard Lean axioms.

## Main declarations

* `ProbabilityTheory.IsMartingaleDiffArray.tendsto_integral_exp_I_mul_sum_of_optQuadVar`:
  pointwise characteristic-function convergence `E[exp (I * t * ∑_{j < k n} ξ n j)] →
  exp (-v * t ^ 2 / 2)`.
* `ProbabilityTheory.IsMartingaleDiffArray.tendsto_charFun_sum_of_optQuadVar`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendsto_probabilityMeasure_map_sum_of_optQuadVar`,
  `ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_optQuadVar`: `charFun`,
  `ProbabilityMeasure`, and `TendstoInDistribution` forms of the optional-quadratic-variation
  martingale difference array central limit theorem.
* `ProbabilityTheory.tendstoInDistribution_Icc_of_optQuadVar`,
  `ProbabilityTheory.tendstoInDistribution_martingale_Icc_of_optQuadVar`: 1-indexed Hall–Heyde
  formulations for `Finset.Icc 1 (c n)` sums and martingale arrays `S n i` with `S n 0 = 0`.
* `ProbabilityTheory.exists_optQuadVar_clt_witness`,
  `ProbabilityTheory.exists_optQuadVar_not_max_prob_counterexample`: non-vacuity and
  max-negligibility sharpness witnesses on `(ℕ → ℝ)` and `ℝ`.

## References

* David Beck-Tiefenbach, Robin Kaiser, Julia Überbacher, *Limit shape of single-source
  stochastic sandpiles with $p$-topplings on $\mathbb{Z}$*, arXiv:2605.10361 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

section Helpers

private lemma fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma fold_max_zero_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma fold_max_zero_lt {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 < c)
    (hf : ∀ j ∈ s, f j < c) : s.fold max (0 : ℝ) f < c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_lt (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

private lemma fold_max_zero_mono {ι : Type*} {s t : Finset ι} (hst : s ⊆ t) (f : ι → ℝ) :
    s.fold max (0 : ℝ) f ≤ t.fold max (0 : ℝ) f :=
  fold_max_zero_le s (fold_max_zero_nonneg t f) fun _ hj ↦ le_fold_max_zero (hst hj)

private lemma fold_max_zero_le_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) : s.fold max (0 : ℝ) f ≤ ∑ j ∈ s, f j :=
  fold_max_zero_le s (Finset.sum_nonneg hf) fun _ hj ↦
    Finset.single_le_sum hf hj

private lemma stronglyMeasurable_fold_max_zero {ι Ω₀ : Type*} {m : MeasurableSpace Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ j ∈ s, StronglyMeasurable[m] (f j)) :
    StronglyMeasurable[m] (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ f j ω)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [stronglyMeasurable_const]
  | insert a t hat ih =>
    have heq : (fun ω ↦ (insert a t).fold max (0 : ℝ) (fun j ↦ f j ω)) =
        fun ω ↦ max (f a ω) (t.fold max (0 : ℝ) (fun j ↦ f j ω)) := by
      ext ω; exact Finset.fold_insert_idem
    rw [heq]
    exact (hf a (Finset.mem_insert_self a t)).sup
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma norm_sq_mcleishProd_eq (x : ℕ → ℝ) (m : ℕ) (t : ℝ) :
    ‖mcleishProd x m t‖ ^ 2 = ∏ j ∈ Finset.range m, (1 + t ^ 2 * x j ^ 2) := by
  rw [mcleishProd_def, norm_prod, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [← Complex.normSq_eq_norm_sq, show (1 : ℂ) + Complex.I * t * x j = ⟨1, t * x j⟩ by
    apply Complex.ext <;> simp, Complex.normSq_mk]
  ring

private lemma prod_one_add_sq_trunc_le {x : ℕ → ℝ} {m : ℕ} {P : ℕ → Prop} [DecidablePred P]
    {K t : ℝ} (hK : 0 ≤ K) (hP_anti : ∀ {i j}, i ≤ j → P j → P i)
    (hP_sum : ∀ j < m, P j → ∑ r ∈ Finset.range j, x r ^ 2 ≤ K) :
    ∏ j ∈ Finset.range m, (1 + t ^ 2 * (if P j then x j else 0) ^ 2) ≤
      Real.exp (t ^ 2 * K) *
        (1 + t ^ 2 * (Finset.range m).fold max (0 : ℝ) (fun j ↦ x j ^ 2)) := by
  classical
  let s : Finset ℕ := (Finset.range m).filter P
  have hM_nn : 0 ≤ (Finset.range m).fold max (0 : ℝ) (fun j ↦ x j ^ 2) :=
    fold_max_zero_nonneg _ _
  have hexp_ge : 1 ≤ Real.exp (t ^ 2 * K) := Real.one_le_exp (mul_nonneg (sq_nonneg t) hK)
  by_cases hs : s.Nonempty
  · let J : ℕ := s.max' hs
    have hJs : J ∈ s := s.max'_mem hs
    have hJm : J < m := Finset.mem_range.mp (Finset.mem_filter.mp hJs).1
    have hPJ : P J := (Finset.mem_filter.mp hJs).2
    have hsplit1 : Finset.range m = Finset.range (J + 1) ∪ Finset.Ico (J + 1) m := by
      ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range (J + 1)) (Finset.Ico (J + 1) m) :=
      Finset.disjoint_left.mpr fun r h1 h2 ↦ by
        simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
    have hprod_tail :
        ∏ j ∈ Finset.Ico (J + 1) m, (1 + t ^ 2 * (if P j then x j else 0) ^ 2) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hj_lo := (Finset.mem_Ico.mp hj).1
      have hj_hi := (Finset.mem_Ico.mp hj).2
      have hnot : ¬ P j := fun hPj ↦ by
        have hle := s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_hi, hPj⟩)
        exact absurd hle (by change ¬ j ≤ J; omega)
      simp [hnot]
    have hprod_pref :
        ∏ j ∈ Finset.range J, (1 + t ^ 2 * (if P j then x j else 0) ^ 2) ≤
          Real.exp (t ^ 2 * K) := by
      calc ∏ j ∈ Finset.range J, (1 + t ^ 2 * (if P j then x j else 0) ^ 2)
          = ∏ j ∈ Finset.range J, (1 + t ^ 2 * x j ^ 2) := by
            refine Finset.prod_congr rfl fun j hj ↦ ?_
            have hjJ : j ≤ J := (Finset.mem_range.mp hj).le
            simp [hP_anti hjJ hPJ]
        _ ≤ ∏ j ∈ Finset.range J, Real.exp (t ^ 2 * x j ^ 2) := by
            refine Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun j _ ↦ ?_
            linarith [Real.add_one_le_exp (t ^ 2 * x j ^ 2)]
        _ = Real.exp (∑ j ∈ Finset.range J, t ^ 2 * x j ^ 2) := (Real.exp_sum _ _).symm
        _ = Real.exp (t ^ 2 * ∑ j ∈ Finset.range J, x j ^ 2) := by rw [← Finset.mul_sum]
        _ ≤ Real.exp (t ^ 2 * K) := Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (hP_sum J hJm hPJ) (sq_nonneg t))
    have hlast : 1 + t ^ 2 * (if P J then x J else 0) ^ 2 ≤
        1 + t ^ 2 * (Finset.range m).fold max (0 : ℝ) (fun j ↦ x j ^ 2) := by
      simp only [hPJ, ↓reduceIte]
      gcongr
      exact le_fold_max_zero (f := fun j ↦ x j ^ 2) (Finset.mem_range.mpr hJm)
    conv_lhs =>
      rw [hsplit1, Finset.prod_union hdisj1, hprod_tail, mul_one, Finset.prod_range_succ]
    exact mul_le_mul hprod_pref hlast (by positivity) (Real.exp_pos _).le
  · have hzero : ∏ j ∈ Finset.range m, (1 + t ^ 2 * (if P j then x j else 0) ^ 2) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hnot : ¬ P j := fun hPj ↦ hs ⟨j, Finset.mem_filter.mpr ⟨hj, hPj⟩⟩
      simp [hnot]
    rw [hzero]
    exact one_le_mul_of_one_le_of_one_le hexp_ge (by nlinarith [sq_nonneg t])

private lemma integrable_compl_condExp_mul_of_memLp {Ω₀ : Type*} {m m₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] (hm : m ≤ m₀) {F : Ω₀ → ℂ} {Y : Ω₀ → ℝ}
    (hF_sm : StronglyMeasurable[m] F) (hF_mem : MemLp F 2 μ) (hY_mem : MemLp Y 2 μ)
    (hY0 : μ[Y | m] =ᵐ[μ] 0) :
    ∫ ω, F ω * (Y ω : ℂ) ∂μ = 0 := by
  have hY_int : Integrable Y μ := hY_mem.integrable one_le_two
  have hreal (h : Ω₀ → ℝ) (hh_sm : StronglyMeasurable[m] h) (hh_mem : MemLp h 2 μ) :
      ∫ ω, h ω * Y ω ∂μ = 0 := by
    have hprod_int : Integrable (h * Y) μ := hh_mem.integrable_mul hY_mem
    have hpull : μ[h * Y | m] =ᵐ[μ] 0 :=
      (condExp_mul_of_stronglyMeasurable_left hh_sm hprod_int hY_int).trans
        (hY0.mono fun _ hω ↦ by simp [hω])
    rw [← integral_condExp hm]
    change ∫ ω, μ[h * Y | m] ω ∂μ = 0
    rw [integral_congr_ae hpull]; simp
  have hre_sm : StronglyMeasurable[m] (fun ω ↦ (F ω).re) :=
    Complex.continuous_re.comp_stronglyMeasurable hF_sm
  have him_sm : StronglyMeasurable[m] (fun ω ↦ (F ω).im) :=
    Complex.continuous_im.comp_stronglyMeasurable hF_sm
  have hre_mem : MemLp (fun ω ↦ (F ω).re) 2 μ :=
    Complex.reCLM.comp_memLp' hF_mem
  have him_mem : MemLp (fun ω ↦ (F ω).im) 2 μ :=
    Complex.imCLM.comp_memLp' hF_mem
  have hint_re : Integrable (fun ω ↦ (((F ω).re * Y ω : ℝ) : ℂ)) μ :=
    Complex.ofRealCLM.integrable_comp (hre_mem.integrable_mul hY_mem)
  have hint_im : Integrable (fun ω ↦ Complex.I * (((F ω).im * Y ω : ℝ) : ℂ)) μ :=
    (Complex.ofRealCLM.integrable_comp (him_mem.integrable_mul hY_mem)).const_mul Complex.I
  have hsplit : (fun ω ↦ F ω * (Y ω : ℂ)) =
      fun ω ↦ (((F ω).re * Y ω : ℝ) : ℂ) + Complex.I * (((F ω).im * Y ω : ℝ) : ℂ) := by
    ext ω; nth_rw 1 [← Complex.re_add_im (F ω)]; push_cast; ring
  rw [hsplit, integral_add hint_re hint_im, integral_complex_ofReal, integral_const_mul,
    integral_complex_ofReal, hreal _ hre_sm hre_mem, hreal _ him_sm him_mem]
  simp

private lemma tendsto_norm_integral_exp_sub_mcleishProd_lt {Ω : ℕ → Type*}
    {mΩ : ∀ n, MeasurableSpace (Ω n)} {ξ : (n : ℕ) → ℕ → Ω n → ℝ}
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ} {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0} {B t ε : ℝ} (hε : 0 < ε)
    (hB_nn : 0 ≤ B) (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ (P n).real {ω | η ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) -
        (v : ℝ)|}) atTop (𝓝 0))
    (hmax_bdd : ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P n ≤ B) :
    ∀ᶠ n in atTop,
      ‖(∫ ω, Complex.exp (Complex.I * t * ∑ j ∈ Finset.range (k n), ξ n j ω) ∂P n) -
        Complex.exp (-(v : ℝ) * t ^ 2 / 2)‖ < ε := by
  classical
  let K : ℝ := (v : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  let δ : ℝ := ε / (8 * (|t| ^ 3 * K + 1))
  have hδ_pos : 0 < δ := by positivity
  have hδ_term : 2 * |t| ^ 3 * δ * K ≤ ε / 4 := by
    dsimp only [δ]
    have hpos : |t| ^ 3 * K + 1 ≠ 0 := by positivity
    rw [show 2 * |t| ^ 3 * (ε / (8 * (|t| ^ 3 * K + 1))) * K =
        (ε / 4) * ((|t| ^ 3 * K) / (|t| ^ 3 * K + 1)) by field_simp; ring]
    exact mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr (by linarith))
  let C_T : ℝ := Real.sqrt (Real.exp (t ^ 2 * K) * (1 + t ^ 2 * B))
  have hCT_nn : 0 ≤ C_T := Real.sqrt_nonneg _
  have hcont : ContinuousAt (fun x : ℝ ↦ Real.exp (-(t ^ 2 * x / 2))) (v : ℝ) := by fun_prop
  obtain ⟨η, hη_pos, hη_cont⟩ :=
    Metric.continuousAt_iff.mp hcont (ε / (4 * (C_T + 1))) (by positivity)
  let H : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if (∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K ∧ ∀ r < j, |ξ n r ω| ≤ δ) then 1 else 0
  have hH_sm (n j : ℕ) (hj : j < k n) : StronglyMeasurable[ℱ n j] (H n j) := by
    have hsum_sm : StronglyMeasurable[ℱ n j]
        (fun ω ↦ ∑ r ∈ Finset.range j, ξ n r ω ^ 2) :=
      Finset.stronglyMeasurable_fun_sum _ fun r hr ↦ by
        have hlt : r < j := Finset.mem_range.mp hr
        exact ((hξ.stronglyMeasurable n (hlt.trans hj)).mono
          ((ℱ n).mono (Nat.succ_le_of_lt hlt))).pow 2
    have hset1 : MeasurableSet[ℱ n j]
        {ω | ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K} :=
      hsum_sm.measurable measurableSet_Iic
    have hset2 : MeasurableSet[ℱ n j] {ω | ∀ r < j, |ξ n r ω| ≤ δ} := by
      have heq : {ω : Ω n | ∀ r < j, |ξ n r ω| ≤ δ} =
          ⋂ r : {r : ℕ // r < j}, {ω | |ξ n r.val ω| ≤ δ} := by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]
      rw [heq]
      refine MeasurableSet.iInter fun r ↦ ?_
      have hsm_r : StronglyMeasurable[ℱ n j] (ξ n r.val) :=
        (hξ.stronglyMeasurable n (r.property.trans hj)).mono
          ((ℱ n).mono (Nat.succ_le_of_lt r.property))
      exact (continuous_abs.comp_stronglyMeasurable hsm_r).measurable measurableSet_Iic
    have hHeq : H n j =
        ({ω | ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K} ∩
          {ω | ∀ r < j, |ξ n r ω| ≤ δ}).indicator (fun _ ↦ 1) := by
      ext ω
      dsimp only [H]
      rw [Set.indicator_apply]
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    rw [hHeq]; exact (@stronglyMeasurable_const _ _ (ℱ n j) _ _).indicator (hset1.inter hset2)
  have hH_abs (n j : ℕ) (ω : Ω n) : |H n j ω| ≤ 1 := by
    dsimp only [H]; split_ifs <;> norm_num
  let ξ' : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ H n j ω * ξ n j ω
  have hξ'_mda : IsMartingaleDiffArray ξ' ℱ k P :=
    hξ.bdd_mul (fun n j hj ↦ hH_sm n j hj) fun n j _ ↦ ⟨1, hH_abs n j⟩
  let T : (n : ℕ) → ℕ → Ω n → ℂ := fun n m ω ↦ mcleishProd (fun j ↦ ξ' n j ω) m t
  have hT_sm (n m : ℕ) (hm : m ≤ k n) : StronglyMeasurable[ℱ n m] (T n m) := by
    induction m with
    | zero =>
      simpa [T, mcleishProd_zero_horizon] using stronglyMeasurable_const
    | succ m ih =>
      have h1 : StronglyMeasurable[ℱ n (m + 1)] (T n m) :=
        (ih (Nat.le_of_succ_le hm)).mono ((ℱ n).mono (Nat.le_succ m))
      have h2 : StronglyMeasurable[ℱ n (m + 1)] (fun ω ↦ (1 : ℂ) +
          Complex.I * t * (ξ' n m ω : ℂ)) :=
        stronglyMeasurable_const.add
          ((Complex.continuous_ofReal.comp_stronglyMeasurable
            (hξ'_mda.stronglyMeasurable n (Nat.lt_of_succ_le hm))).const_mul (Complex.I * t))
      have hTsucc : T n (m + 1) = fun ω ↦ T n m ω * (1 + Complex.I * t * ξ' n m ω) := by
        ext ω; exact mcleishProd_succ _ m t
      rw [hTsucc]; exact h1.mul h2
  have hT_norm_sq (n m : ℕ) (hm : m ≤ k n) (ω : Ω n) :
      ‖T n m ω‖ ^ 2 ≤ Real.exp (t ^ 2 * K) *
        (1 + t ^ 2 * (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) := by
    have hfold_mono : (Finset.range m).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ≤
        (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) :=
      fold_max_zero_mono (Finset.range_mono hm) _
    have hP_anti : ∀ {i j : ℕ}, i ≤ j →
        (∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K ∧ ∀ r < j, |ξ n r ω| ≤ δ) →
        (∑ r ∈ Finset.range i, ξ n r ω ^ 2 ≤ K ∧ ∀ r < i, |ξ n r ω| ≤ δ) := by
      intro i j hij ⟨hs, ha⟩
      exact ⟨(Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
        fun _ _ _ ↦ sq_nonneg _).trans hs, fun r hr ↦ ha r (hr.trans_le hij)⟩
    have hprod_eq : ‖T n m ω‖ ^ 2 = ∏ j ∈ Finset.range m,
        (1 + t ^ 2 * (if (∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K ∧ ∀ r < j, |ξ n r ω| ≤ δ)
          then ξ n j ω else 0) ^ 2) := by
      rw [show T n m ω = mcleishProd (fun j ↦ ξ' n j ω) m t from rfl, norm_sq_mcleishProd_eq]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [ξ', H]; split_ifs <;> simp
    rw [hprod_eq]
    refine (prod_one_add_sq_trunc_le hK_pos.le hP_anti fun j _ h ↦ h.1).trans ?_
    gcongr
  have hmax_int (n : ℕ) :
      Integrable (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) (P n) := by
    have hsm : StronglyMeasurable
        (fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) :=
      stronglyMeasurable_fold_max_zero (Finset.range (k n)) fun j hj ↦
        (hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).pow 2
    have hsum_int : Integrable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) (P n) :=
      integrable_finsetSum _ fun j hj ↦ hξ.integrable_sq n (Finset.mem_range.mp hj)
    refine hsum_int.mono' hsm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (fold_max_zero_nonneg _ _)]
    exact fold_max_zero_le_sum _ fun _ _ ↦ sq_nonneg _
  have hT_mem (n m : ℕ) (hm : m ≤ k n) : MemLp (T n m) 2 (P n) := by
    refine (memLp_two_iff_integrable_sq_norm
      (((hT_sm n m hm).mono ((ℱ n).le m)).aestronglyMeasurable (μ := P n))).mpr ?_
    have hdom_int : Integrable (fun ω ↦ Real.exp (t ^ 2 * K) *
        (1 + t ^ 2 * (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2))) (P n) :=
      ((integrable_const (1 : ℝ)).add ((hmax_int n).const_mul (t ^ 2))).const_mul _
    refine hdom_int.mono' (((hT_sm n m hm).mono ((ℱ n).le m)).norm.pow 2).aestronglyMeasurable
      (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hT_norm_sq n m hm ω
  have hT_norm_l2 (n : ℕ) : ∫ ω, ‖T n (k n) ω‖ ^ 2 ∂P n ≤ C_T ^ 2 := by
    have hdom_int : Integrable (fun ω ↦ Real.exp (t ^ 2 * K) *
        (1 + t ^ 2 * (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2))) (P n) :=
      ((integrable_const (1 : ℝ)).add ((hmax_int n).const_mul (t ^ 2))).const_mul _
    have hT_sq_int : Integrable (fun ω ↦ ‖T n (k n) ω‖ ^ 2) (P n) := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hT_mem n (k n) le_rfl).norm.integrable_sq
    refine (integral_mono hT_sq_int hdom_int (hT_norm_sq n (k n) le_rfl)).trans ?_
    rw [integral_const_mul, integral_add (integrable_const _) ((hmax_int n).const_mul _),
      integral_const, integral_const_mul, probReal_univ, one_smul]
    rw [Real.sq_sqrt (by positivity)]
    exact mul_le_mul_of_nonneg_left (add_le_add_right
      (mul_le_mul_of_nonneg_left (hmax_bdd n) (sq_nonneg t)) 1) (Real.exp_pos _).le
  have hT_norm_l1 (n : ℕ) : ∫ ω, ‖T n (k n) ω‖ ∂P n ≤ C_T := by
    have hcs := integral_mul_indicator_le_sqrt_sq_mul_sqrt_measureReal
      (.of_forall fun ω ↦ norm_nonneg (T n (k n) ω)) (hT_mem n (k n) le_rfl).norm
      MeasurableSet.univ (measure_ne_top _ _)
    simp only [Set.indicator_univ, mul_one, probReal_univ, Real.sqrt_one] at hcs
    refine hcs.trans (Real.sqrt_le_iff.mpr ⟨hCT_nn, ?_⟩)
    simpa only [Real.norm_eq_abs, sq_abs] using hT_norm_l2 n
  have hT_integral (n m : ℕ) (hm : m ≤ k n) : ∫ ω, T n m ω ∂P n = 1 := by
    induction m with
    | zero =>
      simp only [T, mcleishProd_zero_horizon, integral_const, probReal_univ, one_smul]
    | succ m ih =>
      have hm_lt : m < k n := Nat.lt_of_succ_le hm
      have hT_int_m : Integrable (T n m) (P n) := (hT_mem n m hm_lt.le).integrable one_le_two
      have hprod_mem : Integrable (fun ω ↦ T n m ω * (ξ' n m ω : ℂ)) (P n) :=
        (hT_mem n m hm_lt.le).integrable_mul
          (Complex.ofRealCLM.comp_memLp' (hξ'_mda.memLp n hm_lt))
      have hstep : T n (m + 1) = fun ω ↦ T n m ω + (Complex.I * t) * (T n m ω * ξ' n m ω) := by
        ext ω; change mcleishProd _ (m + 1) t = _; rw [mcleishProd_succ]; ring
      rw [hstep, integral_add hT_int_m (hprod_mem.const_mul _), integral_const_mul,
        integrable_compl_condExp_mul_of_memLp ((ℱ n).le m) (hT_sm n m hm_lt.le)
          (hT_mem n m hm_lt.le) (hξ'_mda.memLp n hm_lt) (hξ'_mda.condExp_ae_eq_zero n hm_lt),
        mul_zero, add_zero, ih hm_lt.le]
  let V : (n : ℕ) → Ω n → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
  let M_abs : (n : ℕ) → Ω n → ℝ := fun n ω ↦
    (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)
  let G : (n : ℕ) → Set (Ω n) := fun n ↦ {ω | V n ω ≤ K ∧ M_abs n ω ≤ δ ∧ |V n ω - v| < η}
  have hG_meas (n : ℕ) : MeasurableSet (G n) := by
    have hV_sm : StronglyMeasurable (V n) :=
      Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
        (hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).pow 2
    have hM_sm : StronglyMeasurable (M_abs n) :=
      stronglyMeasurable_fold_max_zero (Finset.range (k n)) fun j hj ↦
        continuous_abs.comp_stronglyMeasurable
          (hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj))
    exact (hV_sm.measurable measurableSet_Iic).inter
      ((hM_sm.measurable measurableSet_Iic).inter
        ((continuous_abs.comp_stronglyMeasurable (hV_sm.sub stronglyMeasurable_const)).measurable
          measurableSet_Iio))
  have hGc_prob : Tendsto (fun n ↦ (P n).real (G n)ᶜ) atTop (𝓝 0) := by
    have h_union (n : ℕ) : (G n)ᶜ ⊆ {ω | (1 : ℝ) ≤ |V n ω - v|} ∪
        {ω | δ ≤ M_abs n ω} ∪ {ω | η ≤ |V n ω - v|} := by
      intro ω hω
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_lt, G] at hω
      by_cases h1 : V n ω ≤ K
      · by_cases h2 : M_abs n ω ≤ δ
        · exact Or.inr (hω h1 h2)
        · exact Or.inl (Or.inr (not_le.mp h2).le)
      · dsimp only [K] at h1
        have hgt : (1 : ℝ) + (v : ℝ) ≤ V n ω := by rw [add_comm]; exact (not_le.mp h1).le
        exact Or.inl (Or.inl (le_abs.mpr (Or.inl (le_sub_iff_add_le.mpr hgt))))
    have h_le (n : ℕ) : (P n).real (G n)ᶜ ≤
        ((P n).real {ω | (1 : ℝ) ≤ |V n ω - v|} + (P n).real {ω | δ ≤ M_abs n ω}) +
          (P n).real {ω | η ≤ |V n ω - v|} :=
      calc (P n).real (G n)ᶜ
          ≤ (P n).real ({ω | (1 : ℝ) ≤ |V n ω - v|} ∪ {ω | δ ≤ M_abs n ω} ∪
              {ω | η ≤ |V n ω - v|}) := measureReal_mono (h_union n)
        _ ≤ (P n).real ({ω | (1 : ℝ) ≤ |V n ω - v|} ∪ {ω | δ ≤ M_abs n ω}) +
              (P n).real {ω | η ≤ |V n ω - v|} := measureReal_union_le _ _
        _ ≤ ((P n).real {ω | (1 : ℝ) ≤ |V n ω - v|} + (P n).real {ω | δ ≤ M_abs n ω}) +
              (P n).real {ω | η ≤ |V n ω - v|} :=
            add_le_add (measureReal_union_le _ _) le_rfl
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) h_le ?_
    simpa only [add_zero] using ((hQV_prob 1 zero_lt_one).add (hmax_prob δ hδ_pos)).add
      (hQV_prob η hη_pos)
  have hbad_int_prob :
      Tendsto (fun n ↦ (P n).real (G n)ᶜ + C_T * Real.sqrt ((P n).real (G n)ᶜ))
        atTop (𝓝 0) := by
    simpa using hGc_prob.add (hGc_prob.sqrt.const_mul C_T)
  filter_upwards [(tendsto_order.mp hbad_int_prob).2 (ε / 2) (half_pos hε)] with n hn_bad
  let g_exp : ℂ := Complex.exp (-(v : ℝ) * t ^ 2 / 2)
  let S : Ω n → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω
  have hS_sm : StronglyMeasurable S :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)
  have hS_exp_int : Integrable (fun ω ↦ Complex.exp (Complex.I * t * (S ω : ℂ))) (P n) :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (Complex.continuous_exp.comp_stronglyMeasurable
        ((Complex.continuous_ofReal.comp_stronglyMeasurable hS_sm).const_mul
          (Complex.I * t))).aestronglyMeasurable
      (.of_forall fun ω ↦ by
        rw [show Complex.I * t * (S ω : ℂ) = (t * S ω : ℝ) * Complex.I by push_cast; ring]
        exact (Complex.norm_exp_ofReal_mul_I _).le)
  have hTg_int : Integrable (fun ω ↦ T n (k n) ω * g_exp) (P n) :=
    ((hT_mem n (k n) le_rfl).integrable one_le_two).mul_const g_exp
  have hdiff_eq :
      (∫ ω, Complex.exp (Complex.I * t * (S ω : ℂ)) ∂P n) - g_exp =
        ∫ ω, (Complex.exp (Complex.I * t * (S ω : ℂ)) - T n (k n) ω * g_exp) ∂P n := by
    rw [integral_sub hS_exp_int hTg_int, integral_mul_const, hT_integral n (k n) le_rfl, one_mul]
  let diff : Ω n → ℂ := fun ω ↦ Complex.exp (Complex.I * t * (S ω : ℂ)) - T n (k n) ω * g_exp
  have hdiff_int : Integrable diff (P n) := hS_exp_int.sub hTg_int
  have hgood_bound :
      ∫ ω in G n, ‖diff ω‖ ∂P n ≤ ε / 2 := by
    let bound : Ω n → ℝ := fun ω ↦ ε / 4 + (ε / (4 * (C_T + 1))) * ‖T n (k n) ω‖
    have hbound_int : Integrable bound (P n) :=
      (integrable_const (ε / 4)).add
        ((hT_mem n (k n) le_rfl).norm.integrable one_le_two |>.const_mul _)
    have hmono : ∫ ω in G n, ‖diff ω‖ ∂P n ≤ ∫ ω in G n, bound ω ∂P n := by
      refine setIntegral_mono_on hdiff_int.norm.integrableOn hbound_int.integrableOn
        (hG_meas n) fun ω hω ↦ ?_
      rcases hω with ⟨hV_le, hM_le, hV_close⟩
      have hξ'_eq (j : ℕ) (hj : j < k n) : ξ' n j ω = ξ n j ω := by
        have hp1 : ∑ r ∈ Finset.range j, ξ n r ω ^ 2 ≤ K :=
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le)
            fun _ _ _ ↦ sq_nonneg _).trans hV_le
        have hp2 : ∀ r < j, |ξ n r ω| ≤ δ := fun r hr ↦
          (le_fold_max_zero (Finset.mem_range.mpr (hr.trans hj))).trans hM_le
        dsimp only [ξ', H]
        split_ifs with h
        · ring
        · exact absurd ⟨hp1, hp2⟩ h
      have hT_eq : T n (k n) ω = mcleishProd (fun j ↦ ξ n j ω) (k n) t := by
        dsimp only [T]
        rw [mcleishProd_def, mcleishProd_def]
        refine Finset.prod_congr rfl fun j hj ↦ ?_
        rw [hξ'_eq j (Finset.mem_range.mp hj)]
      let eV : ℂ := Complex.exp (-((t : ℂ) ^ 2 / 2) * (V n ω : ℂ))
      have hterm1 : ‖Complex.exp (Complex.I * t * (S ω : ℂ)) - T n (k n) ω * eV‖ ≤ ε / 4 := by
        rw [hT_eq]
        refine (norm_exp_sum_sub_mcleishProd_mul_exp_le (fun j ↦ ξ n j ω) (k n)
          (fun j hj ↦ (le_fold_max_zero (Finset.mem_range.mpr hj)).trans hM_le) t).trans ?_
        calc 2 * |t| ^ 3 * δ * V n ω
            ≤ 2 * |t| ^ 3 * δ * K := mul_le_mul_of_nonneg_left hV_le (by positivity)
          _ ≤ ε / 4 := hδ_term
      have heV_diff : ‖eV - g_exp‖ ≤ ε / (4 * (C_T + 1)) := by
        have heV_real : eV = ((Real.exp (-(t ^ 2 * V n ω / 2)) : ℝ) : ℂ) := by
          dsimp only [eV]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        have hg_real : g_exp = ((Real.exp (-(t ^ 2 * (v : ℝ) / 2)) : ℝ) : ℂ) := by
          dsimp only [g_exp]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
        rw [heV_real, hg_real, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        exact (hη_cont (by simpa [Real.dist_eq] using hV_close)).le
      have hsplit : diff ω = (Complex.exp (Complex.I * t * (S ω : ℂ)) - T n (k n) ω * eV) +
          T n (k n) ω * (eV - g_exp) := by dsimp only [diff]; ring
      rw [hsplit]
      calc ‖(Complex.exp (Complex.I * t * (S ω : ℂ)) - T n (k n) ω * eV) +
              T n (k n) ω * (eV - g_exp)‖
          ≤ ‖Complex.exp (Complex.I * t * (S ω : ℂ)) - T n (k n) ω * eV‖ +
              ‖T n (k n) ω‖ * ‖eV - g_exp‖ :=
            (norm_add_le _ _).trans_eq (by rw [norm_mul])
        _ ≤ ε / 4 + ‖T n (k n) ω‖ * (ε / (4 * (C_T + 1))) :=
            add_le_add hterm1 (mul_le_mul_of_nonneg_left heV_diff (norm_nonneg _))
        _ = bound ω := by dsimp only [bound]; ring
    refine hmono.trans ?_
    refine (setIntegral_le_integral hbound_int (.of_forall fun ω ↦ by
      dsimp only [bound]; positivity)).trans ?_
    dsimp only [bound]
    rw [integral_add (integrable_const _)
      ((hT_mem n (k n) le_rfl).norm.integrable one_le_two |>.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have hCT_pos : C_T + 1 ≠ 0 := by positivity
    have hmul : (ε / (4 * (C_T + 1))) * ∫ ω, ‖T n (k n) ω‖ ∂P n ≤ ε / 4 := by
      calc (ε / (4 * (C_T + 1))) * ∫ ω, ‖T n (k n) ω‖ ∂P n
          ≤ (ε / (4 * (C_T + 1))) * C_T := mul_le_mul_of_nonneg_left (hT_norm_l1 n) (by positivity)
        _ = (ε / 4) * (C_T / (C_T + 1)) := by field_simp
        _ ≤ ε / 4 := mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr (by linarith))
    linarith
  have hbad_bound :
      ∫ ω in (G n)ᶜ, ‖diff ω‖ ∂P n < ε / 2 := by
    let dom : Ω n → ℝ := fun ω ↦ 1 + ‖T n (k n) ω‖
    have hdom_int : Integrable dom (P n) :=
      (integrable_const (1 : ℝ)).add ((hT_mem n (k n) le_rfl).norm.integrable one_le_two)
    have hmono : ∫ ω in (G n)ᶜ, ‖diff ω‖ ∂P n ≤ ∫ ω in (G n)ᶜ, dom ω ∂P n := by
      refine setIntegral_mono hdiff_int.norm.integrableOn hdom_int.integrableOn fun ω ↦ ?_
      have hS_norm : ‖Complex.exp (Complex.I * t * (S ω : ℂ))‖ = 1 := by
        rw [show Complex.I * t * (S ω : ℂ) = (t * S ω : ℝ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hg_norm : ‖g_exp‖ ≤ 1 := by
        dsimp only [g_exp]
        rw [show -((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 = (((-(v : ℝ) * t ^ 2 / 2 : ℝ) : ℂ)) by
            push_cast; ring,
          ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact Real.exp_le_one_iff.mpr (by nlinarith [v.coe_nonneg, sq_nonneg t])
      calc ‖diff ω‖ ≤ ‖Complex.exp (Complex.I * t * (S ω : ℂ))‖ + ‖T n (k n) ω * g_exp‖ :=
            norm_sub_le _ _
        _ ≤ 1 + ‖T n (k n) ω‖ * 1 := by
            rw [hS_norm, norm_mul]; gcongr
        _ = dom ω := by simp [dom]
    have hcs := integral_mul_indicator_le_sqrt_sq_mul_sqrt_measureReal
      (.of_forall fun ω ↦ norm_nonneg (T n (k n) ω)) (hT_mem n (k n) le_rfl).norm
      (hG_meas n).compl (measure_ne_top _ _)
    have hT_ind : ∫ ω in (G n)ᶜ, ‖T n (k n) ω‖ ∂P n ≤ C_T * Real.sqrt ((P n).real (G n)ᶜ) := by
      have hcs_eq : ∫ ω in (G n)ᶜ, ‖T n (k n) ω‖ ∂P n =
          ∫ ω, ‖T n (k n) ω‖ * (G n)ᶜ.indicator (fun _ ↦ (1 : ℝ)) ω ∂P n := by
        rw [← integral_indicator (hG_meas n).compl]
        refine integral_congr_ae (.of_forall fun ω ↦ ?_)
        by_cases hω : ω ∈ (G n)ᶜ <;> simp [hω]
      rw [hcs_eq]
      refine hcs.trans (mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.mpr ⟨hCT_nn, ?_⟩)
        (Real.sqrt_nonneg _))
      simpa only [Real.norm_eq_abs, sq_abs] using hT_norm_l2 n
    have hdom_eval : ∫ ω in (G n)ᶜ, dom ω ∂P n ≤
        (P n).real (G n)ᶜ + C_T * Real.sqrt ((P n).real (G n)ᶜ) := by
      dsimp only [dom]
      rw [integral_add integrableOn_const
        ((hT_mem n (k n) le_rfl).norm.integrable one_le_two).integrableOn,
        setIntegral_const, smul_eq_mul, mul_one]
      exact add_le_add le_rfl hT_ind
    exact (hmono.trans hdom_eval).trans_lt hn_bad
  have hsplit_int : ∫ ω, ‖diff ω‖ ∂P n =
      (∫ ω in G n, ‖diff ω‖ ∂P n) + ∫ ω in (G n)ᶜ, ‖diff ω‖ ∂P n :=
    (integral_add_compl (hG_meas n) hdiff_int.norm).symm
  rw [hdiff_eq]
  calc ‖∫ ω, diff ω ∂P n‖ ≤ ∫ ω, ‖diff ω‖ ∂P n := norm_integral_le_integral_norm _
    _ = (∫ ω in G n, ‖diff ω‖ ∂P n) + ∫ ω in (G n)ᶜ, ‖diff ω‖ ∂P n := hsplit_int
    _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt hgood_bound hbad_bound
    _ = ε := add_halves ε

end Helpers

/-! ### Hall–Heyde Martingale CLT via Optional Quadratic Variation -/

section OptionalQuadVarCLT

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

/-- **Hall–Heyde martingale difference array CLT (characteristic-function integral form)** using
optional quadratic variation: if `ξ` is a real square-integrable martingale difference array on
probability spaces `(P n)` satisfying asymptotic negligibility of `max_{j < k n} |ξ n j| →^P 0`,
convergence in probability of `∑_{j < k n} ξ n j ^ 2 →^P v`, and uniform `L¹`-boundedness of
`max_{j < k n} ξ n j ^ 2`, then `∫ exp (I * t * ∑_{j < k n} ξ n j) ∂P n → exp (-v * t^2 / 2)`. -/
theorem IsMartingaleDiffArray.tendsto_integral_exp_I_mul_sum_of_optQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) -
        (v : ℝ)|}) atTop (𝓝 0))
    (hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P n ≤ B)
    (t : ℝ) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (Complex.I * t * ∑ j ∈ Finset.range (k n), ξ n j ω) ∂P n)
      atTop (𝓝 (Complex.exp (-(v : ℝ) * t ^ 2 / 2))) := by
  obtain ⟨B, hB⟩ := hmax_bdd
  have hB_nn : 0 ≤ B :=
    (integral_nonneg fun _ ↦ fold_max_zero_nonneg _ _).trans (hB 0)
  rw [Metric.tendsto_nhds]; intro ε hε
  simpa only [dist_eq_norm] using
    tendsto_norm_integral_exp_sub_mcleishProd_lt hε hB_nn hξ hmax_prob hQV_prob hB

/-- **Hall–Heyde martingale difference array CLT (`charFun (gaussianReal 0 v)` form)** via
optional quadratic variation. -/
theorem IsMartingaleDiffArray.tendsto_charFun_sum_of_optQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) -
        (v : ℝ)|}) atTop (𝓝 0))
    (hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P n ≤ B)
    (t : ℝ) :
    Tendsto (fun n ↦ charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω)) t)
      atTop (𝓝 (charFun (gaussianReal 0 v) t)) := by
  have hgauss : charFun (gaussianReal 0 v) t = Complex.exp (-(v : ℝ) * t ^ 2 / 2) := by
    rw [charFun_gaussianReal]; simp [neg_div]
  rw [hgauss]
  refine (hξ.tendsto_integral_exp_I_mul_sum_of_optQuadVar hmax_prob hQV_prob hmax_bdd t).congr
    fun n ↦ ?_
  have hmeas : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) (P n) :=
    Finset.aemeasurable_fun_sum _ fun j hj ↦ (hξ.memLp n (Finset.mem_range.mp hj)).aemeasurable
  rw [charFun_apply_real, integral_map hmeas (by fun_prop)]
  exact integral_congr_ae (.of_forall fun _ ↦ by ring_nf)

/-- **Hall–Heyde martingale difference array CLT (`ProbabilityMeasure` weak-convergence form)** via
optional quadratic variation. -/
theorem IsMartingaleDiffArray.tendsto_probabilityMeasure_map_sum_of_optQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)] {v : ℝ≥0}
    (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) -
        (v : ℝ)|}) atTop (𝓝 0))
    (hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P n ≤ B) :
    Tendsto (β := ProbabilityMeasure ℝ)
      (fun n ↦ ⟨(P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω), inferInstance⟩)
      atTop (𝓝 ⟨gaussianReal 0 v, inferInstance⟩) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦
    hξ.tendsto_charFun_sum_of_optQuadVar hmax_prob hQV_prob hmax_bdd t

/-- **Hall–Heyde martingale difference array CLT (`TendstoInDistribution` form)** via optional
quadratic variation: if `ξ` is a real square-integrable martingale difference array on probability
spaces `(P n)` satisfying `max_{j < k n} |ξ n j| →^P 0`, `∑_{j < k n} ξ n j ^ 2 →^P v`, and
`sup_n E[max_{j < k n} ξ n j ^ 2] < ∞`, then `∑_{j < k n} ξ n j` converges in distribution to
any random variable `Z` with law `gaussianReal 0 v`. -/
theorem IsMartingaleDiffArray.tendstoInDistribution_sum_of_optQuadVar
    {ξ : (n : ℕ) → ℕ → Ω n → ℝ} {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0} (hξ : IsMartingaleDiffArray ξ ℱ k P)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) -
        (v : ℝ)|}) atTop (𝓝 0))
    (hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P n ≤ B)
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) atTop Z P P' := by
  refine TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ Finset.aemeasurable_fun_sum _ fun j hj ↦
      (hξ.memLp n (Finset.mem_range.mp hj)).aemeasurable) hZ.aemeasurable fun t ↦ ?_
  rw [hZ.map_eq]
  exact hξ.tendsto_charFun_sum_of_optQuadVar hmax_prob hQV_prob hmax_bdd t

end OptionalQuadVarCLT

/-! ### 1-Indexed Hall–Heyde Martingale Array Wrappers -/

section OneIndexedHallHeyde

variable {Ω : ℕ → Type*} {mΩ : ∀ n, MeasurableSpace (Ω n)}

private lemma image_add_one_range_eq_Icc (c : ℕ) :
    (Finset.range c).image (fun j ↦ j + 1) = Finset.Icc 1 c := by
  ext i
  simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨j, hj, hji⟩ ↦ by omega, fun ⟨h1, hc⟩ ↦ ⟨i - 1, by omega, by omega⟩⟩

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (c : ℕ) :
    ∑ i ∈ Finset.Icc 1 c, f i = ∑ j ∈ Finset.range c, f (j + 1) := by
  rw [← image_add_one_range_eq_Icc, Finset.sum_image]
  intro a _ b _ hab
  exact Nat.add_right_cancel hab

private lemma fold_max_Icc_one_eq_fold_range (f : ℕ → ℝ) (c : ℕ) :
    (Finset.Icc 1 c).fold max (0 : ℝ) f =
      (Finset.range c).fold max (0 : ℝ) (fun j ↦ f (j + 1)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    have hsplit1 : Finset.Icc 1 (c + 1) = insert (c + 1) (Finset.Icc 1 c) := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hsplit2 : Finset.range (c + 1) = insert c (Finset.range c) := Finset.range_add_one
    rw [hsplit1, hsplit2, Finset.fold_insert_idem, Finset.fold_insert_idem, ih]

/-- **1-indexed Hall–Heyde martingale difference array CLT** over `Finset.Icc 1 (c n)`:
reindexes `1 ≤ i ≤ c n` to `0 ≤ j < c n` in
`ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_optQuadVar`. -/
theorem tendstoInDistribution_Icc_of_optQuadVar
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {c : ℕ → ℕ} {X : (n : ℕ) → ℕ → Ω n → ℝ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0}
    (hX_sm : ∀ n, ∀ i ∈ Finset.Icc 1 (c n), StronglyMeasurable[ℱ n i] (X n i))
    (hX_mem : ∀ n, ∀ i ∈ Finset.Icc 1 (c n), MemLp (X n i) 2 (P n))
    (hX_cond : ∀ n, ∀ i ∈ Finset.Icc 1 (c n), (P n)[X n i | ℱ n (i - 1)] =ᵐ[P n] 0)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ (Finset.Icc 1 (c n)).fold max (0 : ℝ)
        (fun i ↦ |X n i ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(∑ i ∈ Finset.Icc 1 (c n), X n i ω ^ 2) -
        (v : ℝ)|}) atTop (𝓝 0))
    (hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.Icc 1 (c n)).fold max (0 : ℝ) (fun i ↦ X n i ω ^ 2) ∂P n ≤ B)
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ ∑ i ∈ Finset.Icc 1 (c n), X n i ω) atTop Z P P' := by
  let ξ : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ X n (j + 1) ω
  have hξ_mda : IsMartingaleDiffArray ξ ℱ c P := isMartingaleDiffArray_iff.mpr fun n j hj ↦ by
    have hi : j + 1 ∈ Finset.Icc 1 (c n) := Finset.mem_Icc.mpr ⟨Nat.succ_pos j, hj⟩
    refine ⟨hX_sm n _ hi, hX_mem n _ hi, (hX_mem n _ hi).integrable one_le_two, ?_⟩
    simpa [ξ, Nat.add_sub_cancel] using hX_cond n _ hi
  have hmax' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤
      (Finset.range (c n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0) :=
    fun ε hε ↦ (hmax_prob ε hε).congr fun n ↦ by
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, fold_max_Icc_one_eq_fold_range, ξ]
  have hQV' : ∀ ε : ℝ, 0 < ε → Tendsto (fun n ↦ (P n).real {ω | ε ≤
      |(∑ j ∈ Finset.range (c n), ξ n j ω ^ 2) - (v : ℝ)|}) atTop (𝓝 0) :=
    fun ε hε ↦ (hQV_prob ε hε).congr fun n ↦ by
      congr 1; ext ω; simp only [Set.mem_ofPred_eq, sum_Icc_one_eq_sum_range, ξ]
  have hbdd' : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (c n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P n ≤ B := by
    obtain ⟨B, hB⟩ := hmax_bdd
    exact ⟨B, fun n ↦ by simpa only [fold_max_Icc_one_eq_fold_range, ξ] using hB n⟩
  have hsum : (fun n ω ↦ ∑ i ∈ Finset.Icc 1 (c n), X n i ω) =
      fun n ω ↦ ∑ j ∈ Finset.range (c n), ξ n j ω := by
    ext n ω; exact sum_Icc_one_eq_sum_range (fun i ↦ X n i ω) (c n)
  rw [hsum]
  exact hξ_mda.tendstoInDistribution_sum_of_optQuadVar hmax' hQV' hbdd' hZ

/-- **Hall–Heyde martingale central limit theorem (martingale-array form)**:
for a zero-mean square-integrable martingale array `(S n i)_{0 ≤ i ≤ c n}` with `S n 0 = 0` and
differences `X n i = S n i - S n (i - 1)`, if `max_{1 ≤ i ≤ c n} |X n i| →^P 0`,
`∑_{1 ≤ i ≤ c n} X n i ^ 2 →^P v`, and `sup_n E[max_{1 ≤ i ≤ c n} X n i ^ 2] < ∞`, then both
`∑_{i=1}^{c n} (S n i - S n (i - 1))` and `S n (c n)` converge in distribution to `Z ~ N(0, v)`.
-/
theorem tendstoInDistribution_martingale_Icc_of_optQuadVar
    {ℱ : (n : ℕ) → Filtration ℕ (mΩ n)} {c : ℕ → ℕ} {S : (n : ℕ) → ℕ → Ω n → ℝ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} [IsProbabilityMeasure P']
    {Z : Ω' → ℝ} {v : ℝ≥0}
    (hS0 : ∀ n ω, S n 0 ω = 0)
    (hS_sm : ∀ n, ∀ i ≤ c n, StronglyMeasurable[ℱ n i] (S n i))
    (hS_mem : ∀ n, ∀ i ≤ c n, MemLp (S n i) 2 (P n))
    (hS_cond : ∀ n, ∀ i ∈ Finset.Icc 1 (c n),
      (P n)[fun ω ↦ S n i ω - S n (i - 1) ω | ℱ n (i - 1)] =ᵐ[P n] 0)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ (Finset.Icc 1 (c n)).fold max (0 : ℝ)
        (fun i ↦ |S n i ω - S n (i - 1) ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ (P n).real {ω | ε ≤ |(∑ i ∈ Finset.Icc 1 (c n),
        (S n i ω - S n (i - 1) ω) ^ 2) - (v : ℝ)|}) atTop (𝓝 0))
    (hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.Icc 1 (c n)).fold max (0 : ℝ)
        (fun i ↦ (S n i ω - S n (i - 1) ω) ^ 2) ∂P n ≤ B)
    (hZ : HasLaw Z (gaussianReal 0 v) P') :
    TendstoInDistribution (fun n ω ↦ S n (c n) ω) atTop Z P P' := by
  have hS_sm' : ∀ n, ∀ i ∈ Finset.Icc 1 (c n),
      StronglyMeasurable[ℱ n i] (fun ω ↦ S n i ω - S n (i - 1) ω) := fun n i hi ↦ by
    have hic := (Finset.mem_Icc.mp hi).2
    exact (hS_sm n i hic).sub
      ((hS_sm n (i - 1) (Nat.sub_le_of_le_add (hic.trans (Nat.le_succ _)))).mono
        ((ℱ n).mono (Nat.sub_le i 1)))
  have hS_mem' : ∀ n, ∀ i ∈ Finset.Icc 1 (c n),
      MemLp (fun ω ↦ S n i ω - S n (i - 1) ω) 2 (P n) := fun n i hi ↦ by
    have hic := (Finset.mem_Icc.mp hi).2
    exact (hS_mem n i hic).sub (hS_mem n (i - 1) (Nat.sub_le_of_le_add (hic.trans (Nat.le_succ _))))
  have htele : (fun n ω ↦ S n (c n) ω) =
      fun n ω ↦ ∑ i ∈ Finset.Icc 1 (c n), (S n i ω - S n (i - 1) ω) := by
    ext n ω
    rw [sum_Icc_one_eq_sum_range]
    have hsum := Finset.sum_range_sub (fun i ↦ S n i ω) (c n)
    simp only [hS0 n ω, sub_zero] at hsum
    exact hsum.symm
  rw [htele]
  exact tendstoInDistribution_Icc_of_optQuadVar hS_sm' hS_mem' hS_cond hmax_prob hQV_prob hmax_bdd
    hZ

end OneIndexedHallHeyde

/-! ### Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- **Non-vacuity witness** on `(ℕ → ℝ)`: standardized Rademacher product coordinates satisfy
every hypothesis of
`ProbabilityTheory.IsMartingaleDiffArray.tendstoInDistribution_sum_of_optQuadVar` with
optional quadratic variation identically equal to `1` and converge in distribution to
`gaussianReal 0 1`. -/
theorem exists_optQuadVar_clt_witness :
    Nontrivial (ℕ → ℝ) ∧ Nontrivial ℝ ∧
      ∃ (P : ProbabilityMeasure (ℕ → ℝ)) (ℱ : Filtration ℕ inferInstance) (k : ℕ → ℕ)
        (ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ),
        IsMartingaleDiffArray ξ (fun _ ↦ ℱ) k (fun _ ↦ (P : Measure (ℕ → ℝ))) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (P : Measure (ℕ → ℝ)).real {ω | ε ≤
          (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0)) ∧
        (∀ ε > 0, Tendsto (fun n ↦ (P : Measure (ℕ → ℝ)).real {ω | ε ≤
          |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - 1|}) atTop (𝓝 0)) ∧
        (∃ B : ℝ, ∀ n, ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)
          ∂(P : Measure (ℕ → ℝ)) ≤ B) ∧
        TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) atTop (id : ℝ → ℝ)
          (fun _ ↦ (P : Measure (ℕ → ℝ))) (gaussianReal 0 1) := by
  let ρ : Measure ℝ := TauCeti.Probability.rademacherMeasure
  let P : Measure (ℕ → ℝ) := Measure.infinitePi fun _ : ℕ ↦ ρ
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hX_sm (j : ℕ) : StronglyMeasurable (X j) := (measurable_pi_apply j).stronglyMeasurable
  have hind : iIndepFun X P :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ ρ) (X := fun _ (x : ℝ) ↦ x) fun _ ↦ measurable_id
  have hmp (j : ℕ) : MeasurePreserving (X j) P ρ :=
    measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ρ) j
  let ℱnat : Filtration ℕ inferInstance := Filtration.natural X hX_sm
  let ℱ : Filtration ℕ inferInstance :=
    { seq := fun j ↦ match j with | 0 => ⊥ | j + 1 => ℱnat j
      mono' := fun i j hij ↦ by
        cases i with
        | zero => exact bot_le
        | succ i =>
          cases j with
          | zero => omega
          | succ j => exact ℱnat.mono (Nat.le_of_succ_le_succ hij)
      le' := fun j ↦ by cases j with | zero => exact bot_le | succ j => exact ℱnat.le j }
  let ξ : ℕ → ℕ → (ℕ → ℝ) → ℝ := fun n j ω ↦ (√((n : ℝ) + 1))⁻¹ * X j ω
  let k : ℕ → ℕ := fun n ↦ n + 1
  have hX_sq_ae (j : ℕ) : ∀ᵐ ω ∂P, X j ω ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure (hmp j).map_eq).mono
      fun _ hω ↦ by rcases hω with h | h <;> simp [h]
  have hX_int (j : ℕ) : Integrable (X j) P :=
    (integrable_map_measure measurable_id.aestronglyMeasurable
      (measurable_pi_apply j).aemeasurable).mp
      ((hmp j).map_eq ▸ TauCeti.Probability.integrable_rademacherMeasure _)
  have hX_mean (j : ℕ) : ∫ ω, X j ω ∂P = 0 := by
    have hm := integral_map (μ := P) (φ := X j) (measurable_pi_apply j).aemeasurable
      (f := fun u : ℝ ↦ u) measurable_id.aestronglyMeasurable
    rw [(hmp j).map_eq] at hm; exact hm.symm.trans TauCeti.Probability.integral_id_rademacherMeasure
  have hmda : IsMartingaleDiffArray ξ (fun _ ↦ ℱ) k (fun _ ↦ P) :=
    isMartingaleDiffArray_iff.mpr fun n j _ ↦ by
      have hsm1 : StronglyMeasurable[ℱ (j + 1)] (X j) :=
        ((comap_measurable (X j)).mono (le_iSup₂ (f := fun i (_ : i ≤ j) ↦
          MeasurableSpace.comap (X i) inferInstance) j le_rfl) le_rfl).stronglyMeasurable
      have hX_mem : MemLp (X j) 2 P :=
        (memLp_two_iff_integrable_sq (hX_sm j).aestronglyMeasurable).mpr
          ((integrable_const (1 : ℝ)).congr ((hX_sq_ae j).mono fun _ h ↦ h.symm))
      have hcondX : P[X j | ℱ j] =ᵐ[P] 0 := by
        cases j with
        | zero =>
          change P[X 0 | ⊥] =ᵐ[P] 0
          rw [condExp_bot, hX_mean 0]; rfl
        | succ j =>
          change P[X (j + 1) | ℱnat j] =ᵐ[P] 0
          refine (hind.condExp_natural_ae_eq_of_lt hX_sm (Nat.lt_succ_self j)).trans ?_
          simp only [hX_mean (j + 1)]; rfl
      refine ⟨hsm1.const_mul _, hX_mem.const_mul _, (hX_int j).const_mul _, ?_⟩
      filter_upwards [condExp_smul (μ := P) (√((n : ℝ) + 1))⁻¹ (X j) (ℱ j), hcondX] with ω h1 h2
      simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
      change P[(√((n : ℝ) + 1))⁻¹ • X j | ℱ j] ω = 0
      rw [h1, h2, mul_zero]
  have hmax_prob : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤
      (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0) := by
    intro ε hε
    have hsqrt : Tendsto (fun n : ℕ ↦ (√((n : ℝ) + 1))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    refine tendsto_const_nhds.congr' ((hsqrt.eventually (gt_mem_nhds hε)).mono fun n hn ↦ ?_)
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P, |ξ n j.val ω| < ε := fun j ↦ by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (hmp j.val).map_eq] with ω hω
      simp only [ξ, abs_mul, abs_of_pos (by positivity : 0 < (√((n : ℝ) + 1))⁻¹)]
      rcases hω with h | h <;> simpa [X, h] using hn
    have hzero : P.real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)} = P.real (∅ : Set (ℕ → ℝ)) := by
      refine measureReal_congr ((eventually_all.mpr hall).mono fun ω hω ↦ ?_)
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      exact fold_max_zero_lt _ hε fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
    dsimp only
    rw [hzero, measureReal_empty]
  have hQV_prob : ∀ ε > 0, Tendsto (fun n ↦ P.real {ω | ε ≤
      |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - 1|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P, ξ n j.val ω ^ 2 = ((n : ℝ) + 1)⁻¹ := fun j ↦ by
      filter_upwards [hX_sq_ae j.val] with ω hω
      dsimp only [ξ]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), hω, mul_one]
    have hzero : P.real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - 1|} =
        P.real (∅ : Set (ℕ → ℝ)) := by
      refine measureReal_congr ((eventually_all.mpr hall).mono fun ω hω ↦ ?_)
      have hsum : ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2 = 1 := by
        calc ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
            = ∑ _ ∈ Finset.range (n + 1), ((n : ℝ) + 1)⁻¹ :=
              Finset.sum_congr rfl fun j hj ↦ hω ⟨j, Finset.mem_range.mp hj⟩
          _ = 1 := by simp; field_simp
      simp [hsum, not_le_of_gt hε]
    rw [hzero, measureReal_empty]
  have hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P ≤ B := by
    refine ⟨1, fun n ↦ ?_⟩
    have hae : ∀ᵐ ω ∂P, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ≤ 1 := by
      have hall : ∀ j : Fin (k n), ∀ᵐ ω ∂P, ξ n j.val ω ^ 2 = ((n : ℝ) + 1)⁻¹ := fun j ↦ by
        filter_upwards [hX_sq_ae j.val] with ω hω
        dsimp only [ξ]; rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), hω, mul_one]
      filter_upwards [eventually_all.mpr hall] with ω hω
      exact fold_max_zero_le _ zero_le_one fun j hj ↦ by
        rw [hω ⟨j, Finset.mem_range.mp hj⟩]; exact inv_le_one_of_one_le₀ (by linarith)
    have hint_f : Integrable (fun ω ↦
        (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)) P :=
      (integrable_const (1 : ℝ)).mono'
        (stronglyMeasurable_fold_max_zero (Finset.range (k n)) fun j _ ↦
          ((hX_sm j).const_mul _).pow 2).aestronglyMeasurable
        (hae.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (fold_max_zero_nonneg _ _)]; exact hω)
    exact (integral_mono_ae hint_f (integrable_const (1 : ℝ)) hae).trans_eq (by simp)
  have hclt :=
    hmda.tendstoInDistribution_sum_of_optQuadVar (v := 1) hmax_prob
      (by simpa using hQV_prob) hmax_bdd HasLaw.id
  exact ⟨inferInstance, inferInstance, ⟨P, inferInstance⟩, ℱ, k, ξ, hmda, hmax_prob,
    hQV_prob, hmax_bdd, hclt⟩

/-- **Hypothesis-sharpness counterexample** on `ℝ`: if the asymptotic max-negligibility hypothesis
`max_{j < k n} |ξ n j| →^P 0` is omitted, a single Rademacher martingale difference (`k n = 1`)
satisfies `IsMartingaleDiffArray`, `∑ ξ^2 = 1 →^P 1`, and `E[max ξ^2] = 1 ≤ 1`, yet its row sums
have the Rademacher distribution and do NOT converge in distribution to `gaussianReal 0 1`. -/
theorem exists_optQuadVar_not_max_prob_counterexample :
    ∃ (P : ProbabilityMeasure ℝ) (ℱ : Filtration ℕ inferInstance) (k : ℕ → ℕ)
      (ξ : ℕ → ℕ → ℝ → ℝ),
      IsMartingaleDiffArray ξ (fun _ ↦ ℱ) k (fun _ ↦ (P : Measure ℝ)) ∧
      (∀ ε > 0, Tendsto (fun n ↦ (P : Measure ℝ).real {ω | ε ≤
        |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - 1|}) atTop (𝓝 0)) ∧
      (∃ B : ℝ, ∀ n, ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)
        ∂(P : Measure ℝ) ≤ B) ∧
      ¬ TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω) atTop (id : ℝ → ℝ)
        (fun _ ↦ (P : Measure ℝ)) (gaussianReal 0 1) := by
  let μ := TauCeti.Probability.rademacherMeasure
  let ξ : ℕ → ℕ → ℝ → ℝ := fun _ _ x ↦ x
  let k : ℕ → ℕ := fun _ ↦ 1
  have hae_sq : ∀ᵐ x ∂μ, x ^ 2 = 1 :=
    (TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
      (Measure.map_id (μ := μ))).mono fun x hx ↦ by rcases hx with rfl | rfl <;> norm_num
  have hQV : ∀ ε > 0, Tendsto (fun n ↦ μ.real {x | ε ≤
      |(∑ j ∈ Finset.range (k n), ξ n j x ^ 2) - 1|}) atTop (𝓝 0) := by
    intro ε hε
    refine tendsto_const_nhds.congr fun n ↦ ?_
    have hzero : μ.real {x | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j x ^ 2) - 1|} =
        μ.real (∅ : Set ℝ) :=
      measureReal_congr (hae_sq.mono fun x hx ↦ by simp [k, ξ, hx, not_le_of_gt hε])
    rw [hzero, measureReal_empty]
  have hbdd : ∃ B : ℝ, ∀ n, ∫ x, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j x ^ 2)
      ∂μ ≤ B := by
    refine ⟨1, fun _ ↦ ?_⟩
    have hae_fold : ∀ᵐ x ∂μ,
        (Finset.range 1).fold max (0 : ℝ) (fun _ ↦ x ^ 2) = 1 :=
      hae_sq.mono fun x hx ↦ by simp [Finset.range_one, hx]
    rw [integral_congr_ae hae_fold, integral_const, probReal_univ, smul_eq_mul, mul_one]
  let P : ProbabilityMeasure ℝ := ⟨μ, inferInstance⟩
  refine ⟨P, rademacherStepFiltration, k, ξ,
    isMartingaleDiffArray_id_rademacherMeasure, hQV, hbdd, ?_⟩
  intro hclt
  have hconst : (fun _ : ℕ ↦ charFun (P : Measure ℝ) Real.pi) =
      fun n ↦ charFun ((P : Measure ℝ).map (fun x ↦ ∑ j ∈ Finset.range (k n), ξ n j x))
        Real.pi := by
    ext n; simp [P, k, ξ]
  have hcf_eq : charFun (P : Measure ℝ) Real.pi = charFun (gaussianReal 0 1) Real.pi := by
    have h1 := hclt.tendsto_charFun Real.pi
    rw [HasLaw.id.map_eq, ← hconst] at h1
    exact tendsto_nhds_unique tendsto_const_nhds h1
  have hcf_rad : charFun (P : Measure ℝ) Real.pi = -1 := by
    change charFun μ Real.pi = -1
    rw [charFun_apply_real]
    have hae : (fun x : ℝ ↦ Complex.exp ((Real.pi : ℂ) * (x : ℂ) * Complex.I)) =ᵐ[μ]
        fun _ ↦ (-1 : ℂ) := by
      filter_upwards [TauCeti.Probability.ae_eq_one_or_eq_neg_one_of_map_eq_rademacherMeasure
        (Measure.map_id (μ := μ))] with x hx
      rcases hx with rfl | rfl <;> simp
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  rw [hcf_rad, charFun_gaussianReal] at hcf_eq
  have hre := congrArg Complex.re hcf_eq
  have hgauss_re : (Complex.exp ((Real.pi : ℂ) * (0 : ℝ) * Complex.I -
      ((1 : ℝ≥0) : ℂ) * (Real.pi : ℂ) ^ 2 / 2)).re = Real.exp (-Real.pi ^ 2 / 2) := by
    rw [show (Real.pi : ℂ) * (0 : ℝ) * Complex.I - ((1 : ℝ≥0) : ℂ) * (Real.pi : ℂ) ^ 2 / 2 =
        ((-Real.pi ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  rw [hgauss_re] at hre
  have : (0 : ℝ) < Real.exp (-Real.pi ^ 2 / 2) := Real.exp_pos _
  simp only [Complex.neg_re, Complex.one_re] at hre
  linarith

end Witnesses

end ProbabilityTheory

end

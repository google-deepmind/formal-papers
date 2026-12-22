module

public import PaperLib.Probability.CentralLimitTheorem.FiltrationApproximation
public import PaperLib.Probability.CentralLimitTheorem.MartingaleArray

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Characteristic-Function Convergence for Nested Self-Normalized Martingales

This module proves pointwise characteristic-function convergence of the limit-variance-normalized
row sums `(∑_{j < k n} ξ n j) / √v` to `exp (-t ^ 2 / 2)` for square-integrable martingale
difference arrays `(ξ n j, ℱ n j)` on a common probability space `(Ω₀, P₀)` with nested
filtrations `ℱ n j ≤ ℱ (n + 1) j`, asymptotic jump negligibility, optional quadratic-variation
convergence `∑_{j < k n} ξ n j ^ 2 →^P v` to an a.e. positive finite random variable `v`, and
uniform `L¹`-boundedness of `max_{j < k n} ξ n j ^ 2`, under standard Lean axioms.

The proof approximates `v` by simple `ℱ m (K_m)`-measurable step functions via
`MeasureTheory.exists_partition_approx_of_aestronglyMeasurable`, isolates the post-`K_m` martingale
increments on each cell of the finite partition, and controls the remainder by McLeish's truncated
trigonometric product via
`ProbabilityTheory.IsMartingaleDiffArray.measureReal_abs_sum_ge_le_of_quadVar`.

## Main declarations

* `ProbabilityTheory.IsMartingaleDiffArray.tendsto_integral_exp_div_sqrt_of_optQuadVar_nested`:
  `Tendsto (fun n ↦ ∫ ω, Complex.exp (Complex.I * t * ((∑ j ∈ Finset.range (k n), ξ n j ω) /
  Real.sqrt (v ω))) ∂P₀) atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2)))`.

## References

* Gabriel Saco, *Fixed-Horizon Self-Normalized Inference for Adaptive Experiments via Martingale
  AIPW/DML with Logged Propensities*, arXiv:2602.15559 (2026) (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology symmDiff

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

private lemma le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

private lemma fold_max_zero_le_sum {ι : Type*} (s : Finset ι) {f : ι → ℝ}
    (hf : ∀ j ∈ s, 0 ≤ f j) : s.fold max (0 : ℝ) f ≤ ∑ j ∈ s, f j :=
  fold_max_zero_le s (Finset.sum_nonneg hf) fun _ hj ↦ Finset.single_le_sum hf hj

private lemma stronglyMeasurable_fold_max_zero {ι Ω₀ : Type*} {m : MeasurableSpace Ω₀}
    (s : Finset ι) {f : ι → Ω₀ → ℝ} (hf : ∀ j ∈ s, StronglyMeasurable[m] (f j)) :
    StronglyMeasurable[m] (fun ω ↦ s.fold max (0 : ℝ) (fun j ↦ f j ω)) := by
  classical
  induction s using Finset.induction with
  | empty => simp [stronglyMeasurable_const]
  | insert a t _ ih =>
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
        have hle : j ≤ s.max' hs :=
          s.le_max' j (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_hi, hPj⟩)
        have hle' : j ≤ J := hle
        omega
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
    have hnn : 0 ≤ (Finset.range m).fold max (0 : ℝ) (fun j ↦ x j ^ 2) :=
      fold_max_zero_nonneg _ _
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
  have hre_mem : MemLp (fun ω ↦ (F ω).re) 2 μ := Complex.reCLM.comp_memLp' hF_mem
  have him_mem : MemLp (fun ω ↦ (F ω).im) 2 μ := Complex.imCLM.comp_memLp' hF_mem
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

private lemma norm_exp_I_mul_sub_exp_I_mul_le (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ))‖ ≤ |a - b| := by
  have h1 : Complex.exp (Complex.I * (a : ℂ)) - Complex.exp (Complex.I * (b : ℂ)) =
      Complex.exp (Complex.I * (b : ℂ)) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, ← Complex.exp_add]; push_cast; ring_nf
  rw [h1, norm_mul, show Complex.I * (b : ℂ) = (b : ℝ) * Complex.I by ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]
  let u : ℝ := a - b
  have hsq : ‖Complex.exp (Complex.I * (u : ℂ)) - 1‖ ^ 2 = (2 * Real.sin (u / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, show Complex.I * (u : ℂ) = (u : ℝ) * Complex.I by ring,
      Complex.exp_mul_I, show (Complex.cos (u : ℂ) + Complex.sin (u : ℂ) * Complex.I - 1) =
        ⟨Real.cos u - 1, Real.sin u⟩ by
          apply Complex.ext <;> simp [← Complex.ofReal_cos, ← Complex.ofReal_sin],
      Complex.normSq_mk]
    have htrig : (Real.cos u - 1) ^ 2 + Real.sin u ^ 2 = 2 - 2 * Real.cos u := by
      have := Real.sin_sq_add_cos_sq u; nlinarith
    have hhalf : Real.cos u = 1 - 2 * Real.sin (u / 2) ^ 2 := by
      have hc := Real.cos_two_mul (u / 2)
      have hs := Real.sin_sq_add_cos_sq (u / 2)
      rw [show 2 * (u / 2) = u by ring] at hc
      linarith
    nlinarith [Real.sin_sq_add_cos_sq u, hhalf]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_sq_eq_abs, abs_mul, abs_two]
  have hsin := Real.abs_sin_le_abs (x := u / 2)
  rw [abs_div, abs_two] at hsin
  dsimp only [u]
  linarith

private lemma abs_exp_neg_sub_exp_neg_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · rw [abs_sub_comm (Real.exp (-a)), abs_sub_comm a b]
    exact this hb ha (le_of_not_ge hab)
  have hle : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (neg_le_neg hab)
  rw [abs_of_nonneg (sub_nonneg.mpr hle), abs_sub_comm a b, abs_of_nonneg (sub_nonneg.mpr hab)]
  have h1 : 1 - (b - a) ≤ Real.exp (-(b - a)) := by linarith [Real.add_one_le_exp (-(b - a))]
  have h2 : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have h3 : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h3]
  nlinarith [Real.exp_pos (-a), show 0 ≤ b - a by linarith]

private lemma setIntegral_le_sqrt_mul_sqrt_sq {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsFiniteMeasure μ] {s : Set Ω₀} (hs : MeasurableSet s)
    {f : Ω₀ → ℝ} (hf_int : IntegrableOn f s μ) (hf_sq : IntegrableOn (fun ω ↦ f ω ^ 2) s μ) :
    ∫ ω in s, |f ω| ∂μ ≤ Real.sqrt (μ.real s) * Real.sqrt (∫ ω in s, f ω ^ 2 ∂μ) := by
  let a : ℝ := μ.real s
  have ha_nn : 0 ≤ a := measureReal_nonneg
  by_cases ha0 : a = 0
  · have hμs : μ s = 0 := by
      have h0 : μ.real s = 0 := ha0
      rwa [measureReal_eq_zero_iff] at h0
    have hrest : μ.restrict s = 0 := Measure.restrict_eq_zero.mpr hμs
    have ha0' : μ.real s = 0 := ha0
    rw [ha0']; simp [hrest]
  · have ha_pos : 0 < a := lt_of_le_of_ne ha_nn (Ne.symm ha0)
    let b : ℝ := ∫ ω in s, |f ω| ∂μ
    have hb_nn : 0 ≤ b := setIntegral_nonneg hs fun _ _ ↦ abs_nonneg _
    have hint_abs : IntegrableOn (fun ω ↦ |f ω|) s μ := hf_int.abs
    have hint_sq : IntegrableOn (fun ω ↦ |f ω| ^ 2) s μ := by simpa only [sq_abs] using hf_sq
    have hquad_nn : 0 ≤ ∫ ω in s, (a * |f ω| - b) ^ 2 ∂μ :=
      setIntegral_nonneg hs fun _ _ ↦ sq_nonneg _
    have hint1 : IntegrableOn (fun ω ↦ a ^ 2 * |f ω| ^ 2) s μ := hint_sq.const_mul _
    have hint2 : IntegrableOn (fun ω ↦ 2 * a * b * |f ω|) s μ := hint_abs.const_mul _
    have hint3 : IntegrableOn (fun _ : Ω₀ ↦ b ^ 2) s μ := integrableOn_const
    have hcong : ∫ ω in s, (a * |f ω| - b) ^ 2 ∂μ =
        ∫ ω in s, ((a ^ 2 * |f ω| ^ 2 - 2 * a * b * |f ω|) + b ^ 2) ∂μ :=
      setIntegral_congr_fun hs fun ω _ ↦ by ring
    have hint12 : IntegrableOn (fun ω ↦ a ^ 2 * |f ω| ^ 2 - 2 * a * b * |f ω|) s μ :=
      hint1.sub hint2
    have heval : ∫ ω in s, (a * |f ω| - b) ^ 2 ∂μ =
        a ^ 2 * (∫ ω in s, f ω ^ 2 ∂μ) - 2 * a * b ^ 2 + b ^ 2 * a := by
      rw [hcong, integral_add hint12 hint3, integral_sub hint1 hint2,
        integral_const_mul, integral_const_mul, setIntegral_const, smul_eq_mul]
      simp only [sq_abs]
      change a ^ 2 * (∫ ω in s, f ω ^ 2 ∂μ) - 2 * a * b * b + a * b ^ 2 = _
      ring
    have hmul_le : b ^ 2 ≤ a * ∫ ω in s, f ω ^ 2 ∂μ := by
      have h1 : 0 ≤ a * (a * (∫ ω in s, f ω ^ 2 ∂μ) - b ^ 2) := by
        linarith [hquad_nn, heval]
      nlinarith
    calc b = Real.sqrt (b ^ 2) := (Real.sqrt_sq hb_nn).symm
      _ ≤ Real.sqrt (a * ∫ ω in s, f ω ^ 2 ∂μ) := Real.sqrt_le_sqrt hmul_le
      _ = Real.sqrt a * Real.sqrt (∫ ω in s, f ω ^ 2 ∂μ) := Real.sqrt_mul ha_nn _

private lemma sum_setIntegral_norm_le_sqrt_mul {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {L : ℕ} {S_fam : Fin L → Set Ω₀} {U_set : Set Ω₀}
    (hS_meas : ∀ ℓ, MeasurableSet (S_fam ℓ)) (hS_disj : Pairwise (Disjoint on S_fam))
    (hS_sub : ∀ ℓ, S_fam ℓ ⊆ U_set) (hU_meas : MeasurableSet U_set)
    {T_fn : Fin L → Ω₀ → ℂ} {dom : Ω₀ → ℝ} {C_T : ℝ} (hCT_nn : 0 ≤ C_T)
    (hT_int : ∀ ℓ, Integrable (T_fn ℓ) μ)
    (hT_sq : ∀ ℓ ω, ‖T_fn ℓ ω‖ ^ 2 ≤ dom ω)
    (hdom_int : Integrable dom μ) (hdom_nn : ∀ ω, 0 ≤ dom ω) (hdom_l1 : ∫ ω, dom ω ∂μ ≤ C_T ^ 2) :
    ∑ ℓ : Fin L, ∫ ω in S_fam ℓ, ‖T_fn ℓ ω‖ ∂μ ≤ C_T * Real.sqrt (μ.real U_set) := by
  have h1 (ℓ : Fin L) :
      ∫ ω in S_fam ℓ, ‖T_fn ℓ ω‖ ∂μ ≤
        Real.sqrt (μ.real (S_fam ℓ)) * Real.sqrt (∫ ω in S_fam ℓ, dom ω ∂μ) := by
    have hnorm_sq : Integrable (fun ω ↦ ‖T_fn ℓ ω‖ ^ 2) μ :=
      hdom_int.mono' ((hT_int ℓ).aestronglyMeasurable.norm.pow 2)
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hT_sq ℓ ω)
    have hcs := setIntegral_le_sqrt_mul_sqrt_sq (hS_meas ℓ)
      (hT_int ℓ).norm.integrableOn hnorm_sq.integrableOn
    have habs_eq : ∫ ω in S_fam ℓ, |‖T_fn ℓ ω‖| ∂μ = ∫ ω in S_fam ℓ, ‖T_fn ℓ ω‖ ∂μ :=
      setIntegral_congr_fun (hS_meas ℓ) fun ω _ ↦ abs_of_nonneg (norm_nonneg _)
    have hdom_mono : ∫ ω in S_fam ℓ, ‖T_fn ℓ ω‖ ^ 2 ∂μ ≤ ∫ ω in S_fam ℓ, dom ω ∂μ :=
      setIntegral_mono_on hnorm_sq.integrableOn hdom_int.integrableOn (hS_meas ℓ)
        fun ω _ ↦ hT_sq ℓ ω
    rw [habs_eq] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hdom_mono)
      (Real.sqrt_nonneg _))
  have hsum_le :
      (∑ ℓ : Fin L, Real.sqrt (μ.real (S_fam ℓ)) *
          Real.sqrt (∫ ω in S_fam ℓ, dom ω ∂μ)) ^ 2 ≤
        (∑ ℓ : Fin L, μ.real (S_fam ℓ)) * ∑ ℓ : Fin L, ∫ ω in S_fam ℓ, dom ω ∂μ := by
    have hcs_fin := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun ℓ : Fin L ↦ Real.sqrt (μ.real (S_fam ℓ)))
      (fun ℓ : Fin L ↦ Real.sqrt (∫ ω in S_fam ℓ, dom ω ∂μ))
    refine hcs_fin.trans_eq ?_
    congr 1
    · refine Finset.sum_congr rfl fun ℓ _ ↦ Real.sq_sqrt measureReal_nonneg
    · refine Finset.sum_congr rfl fun ℓ _ ↦ Real.sq_sqrt ?_
      exact setIntegral_nonneg (hS_meas ℓ) fun ω _ ↦ hdom_nn ω
  have hprob_sum : ∑ ℓ : Fin L, μ.real (S_fam ℓ) ≤ μ.real U_set := by
    rw [← measureReal_iUnion_fintype hS_disj hS_meas]
    exact measureReal_mono (Set.iUnion_subset hS_sub)
  have hdom_sum : ∑ ℓ : Fin L, ∫ ω in S_fam ℓ, dom ω ∂μ ≤ C_T ^ 2 := by
    rw [← integral_iUnion_fintype hS_meas hS_disj (fun _ ↦ hdom_int.integrableOn)]
    exact (setIntegral_le_integral hdom_int (.of_forall hdom_nn)).trans hdom_l1
  have hsum_sq :
      (∑ ℓ : Fin L, Real.sqrt (μ.real (S_fam ℓ)) *
          Real.sqrt (∫ ω in S_fam ℓ, dom ω ∂μ)) ^ 2 ≤
        (C_T * Real.sqrt (μ.real U_set)) ^ 2 := by
    calc (∑ ℓ : Fin L, Real.sqrt (μ.real (S_fam ℓ)) *
            Real.sqrt (∫ ω in S_fam ℓ, dom ω ∂μ)) ^ 2
        ≤ (∑ ℓ : Fin L, μ.real (S_fam ℓ)) * ∑ ℓ : Fin L, ∫ ω in S_fam ℓ, dom ω ∂μ := hsum_le
      _ ≤ μ.real U_set * C_T ^ 2 := by
          refine mul_le_mul hprob_sum hdom_sum ?_ measureReal_nonneg
          exact Finset.sum_nonneg fun ℓ _ ↦ setIntegral_nonneg (hS_meas ℓ) fun ω _ ↦ hdom_nn ω
      _ = (C_T * Real.sqrt (μ.real U_set)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg]; ring
  refine (Finset.sum_le_sum fun ℓ _ ↦ h1 ℓ).trans ?_
  have hrhs_nn : 0 ≤ C_T * Real.sqrt (μ.real U_set) :=
    mul_nonneg hCT_nn (Real.sqrt_nonneg _)
  have _ := hU_meas
  exact (le_of_sq_le_sq hsum_sq hrhs_nn)

private lemma norm_integral_exp_div_sqrt_sub_exp_fixed_n
    {Ω₀ : Type*} [mΩ₀ : MeasurableSpace Ω₀] {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : ℕ → ℕ → Ω₀ → ℝ} {ℱ : ℕ → Filtration ℕ mΩ₀} {k : ℕ → ℕ}
    {Gm : MeasurableSpace Ω₀} {vtilde : Ω₀ → ℝ}
    {B t ε c_lo c_hi K U C_T R δ₀ ε_bad δ : ℝ}
    {L K_m n : ℕ} {y : Fin L → ℝ} {A : Fin L → Set Ω₀} {A_cut : Set Ω₀}
    (hε : 0 < ε) (hc_lo_pos : 0 < c_lo) (hK_pos : 0 < K) (hU_pos : 0 < U)
    (hCT_nn : 0 ≤ C_T) (hR_pos : 0 < R) (hδ₀_pos : 0 < δ₀) (hδ₀_le_half : δ₀ ≤ 1 / 2)
    (hδ_pos : 0 < δ) (hK_eq : K = c_hi + 1) (hU_eq : U = |t| / √c_lo)
    (hCT_sq : C_T ^ 2 = Real.exp (U ^ 2 * K) * (1 + U ^ 2 * B))
    (hR_term : (K + B) / R ^ 2 < ε / 256)
    (hδ₀_term1 : |t| * R * (δ₀ / (2 * c_lo * √c_lo)) ≤ ε / 32)
    (hδ₀_term2 : (t ^ 2 / (2 * c_lo)) * (2 * δ₀) ≤ ε / (32 * (C_T + 1)))
    (hε_bad_1 : ε_bad ≤ ε / 64) (hε_bad_2 : ε_bad ≤ ε ^ 2 / (4096 * (C_T + 1) ^ 2 + 1))
    (hδ_term1 : 2 * U ^ 3 * δ * K ≤ ε / 32) (hδ_term2 : U * (K_m : ℝ) * δ ≤ ε / 32)
    (hδ_term3 : (t ^ 2 / (2 * c_lo)) * ((K_m : ℝ) * δ ^ 2) ≤ ε / (32 * (C_T + 1)))
    (hξ : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P₀))
    (hmax_bdd : ∀ r, ∫ ω, (Finset.range (k r)).fold max (0 : ℝ) (fun j ↦ ξ r j ω ^ 2) ∂P₀ ≤ B)
    (hGm_le : Gm ≤ mΩ₀) (hGm_le_ℱ : ∀ {j : ℕ}, K_m ≤ j → Gm ≤ ℱ n j)
    (hvtilde_sm : StronglyMeasurable[mΩ₀] vtilde) (hy_mem : ∀ ℓ, c_lo ≤ y ℓ ∧ y ℓ ≤ c_hi)
    (hAcut_m : MeasurableSet[Gm] A_cut) (hA_m : ∀ ℓ, MeasurableSet[Gm] (A ℓ))
    (hA_disj : Pairwise (Disjoint on A)) (hA_univ : ⋃ ℓ, A ℓ = Set.univ)
    (hA₀_lt : P₀.real A_cutᶜ < ε / 128 + ε / 128)
    (hAcut_diff_lt : P₀.real (A_cut \ {ω | c_lo ≤ vtilde ω ∧ vtilde ω ≤ c_hi}) < ε_bad / 2)
    (hA_bad_tilde : P₀.real ({ω | c_lo ≤ vtilde ω ∧ vtilde ω ≤ c_hi} ∩
      ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |vtilde ω - y ℓ|})) < ε_bad / 2)
    (hnKm : K_m ≤ k n)
    (hn_max : P₀.real {ω | δ ≤ (Finset.range (k n)).fold max (0 : ℝ)
      (fun j ↦ |ξ n j ω|)} < ε_bad / 2)
    (hn_qv : P₀.real {ω | δ₀ ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - vtilde ω|} <
      ε_bad / 2)
    (hn_qv1 : P₀.real {ω | (1 / 2 : ℝ) ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - vtilde ω|} <
      ε / 256)
    (hE_cut_c : P₀.real {ω | c_lo ≤ vtilde ω ∧ vtilde ω ≤ c_hi}ᶜ < ε / 128) :
    ‖(∫ ω, Complex.exp (Complex.I * t *
        ((∑ j ∈ Finset.range (k n), ξ n j ω) / √(vtilde ω))) ∂P₀) -
      Complex.exp (-(t : ℂ) ^ 2 / 2)‖ < ε := by
  classical
  let Q_n : Ω₀ → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
  let S_n : Ω₀ → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω
  let M_abs_n : Ω₀ → ℝ := fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)
  let M_sq_n : Ω₀ → ℝ := fun ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2)
  let E_cut : Set Ω₀ := {ω | c_lo ≤ vtilde ω ∧ vtilde ω ≤ c_hi}
  let A₀ : Set Ω₀ := A_cutᶜ
  let A' : Fin L → Set Ω₀ := fun ℓ ↦ A_cut ∩ A ℓ
  have hA'_m (ℓ : Fin L) : MeasurableSet[Gm] (A' ℓ) := hAcut_m.inter (hA_m ℓ)
  have hA'_disj : Pairwise (Disjoint on A') := fun i j hij ↦
    Set.disjoint_left.mpr fun ω hi hj ↦ Set.disjoint_left.mp (hA_disj hij) hi.2 hj.2
  have hA'_union : ⋃ ℓ, A' ℓ = A_cut := by
    ext ω; simp only [A', Set.mem_iUnion, Set.mem_inter_iff]
    refine ⟨fun ⟨_, h1, _⟩ ↦ h1, fun h1 ↦ ?_⟩
    obtain ⟨ℓ, h2⟩ := Set.mem_iUnion.mp (hA_univ ▸ Set.mem_univ ω)
    exact ⟨ℓ, h1, h2⟩
  let ξ_tail : ℕ → Ω₀ → ℝ := fun j ω ↦ if K_m ≤ j then ξ n j ω else 0
  let S_tail : Ω₀ → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), ξ_tail j ω
  let Q_tail : Ω₀ → ℝ := fun ω ↦ ∑ j ∈ Finset.range (k n), ξ_tail j ω ^ 2
  let H_tail : ℕ → Ω₀ → ℝ := fun j ω ↦
    if (∑ r ∈ Finset.range j, ξ_tail r ω ^ 2 ≤ K ∧ ∀ r < j, |ξ_tail r ω| ≤ δ) then 1 else 0
  have hH_sm (j : ℕ) (hj : j < k n) : StronglyMeasurable[ℱ n j] (H_tail j) := by
    have hxi_sm (r : ℕ) (hr : r < j) : StronglyMeasurable[ℱ n j] (ξ_tail r) := by
      dsimp only [ξ_tail]; split_ifs
      · exact (hξ.stronglyMeasurable n (hr.trans hj)).mono ((ℱ n).mono (Nat.succ_le_of_lt hr))
      · exact stronglyMeasurable_const
    have hsum_sm : StronglyMeasurable[ℱ n j] (fun ω ↦ ∑ r ∈ Finset.range j, ξ_tail r ω ^ 2) :=
      Finset.stronglyMeasurable_fun_sum _ fun r hr ↦ (hxi_sm r (Finset.mem_range.mp hr)).pow 2
    have hset1 : MeasurableSet[ℱ n j] {ω | ∑ r ∈ Finset.range j, ξ_tail r ω ^ 2 ≤ K} :=
      hsum_sm.measurable measurableSet_Iic
    have hset2 : MeasurableSet[ℱ n j] {ω | ∀ r < j, |ξ_tail r ω| ≤ δ} := by
      rw [show {ω : Ω₀ | ∀ r < j, |ξ_tail r ω| ≤ δ} =
          ⋂ r : {r : ℕ // r < j}, {ω | |ξ_tail r.val ω| ≤ δ} by
        ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Subtype.forall]]
      exact MeasurableSet.iInter fun r ↦
        (continuous_abs.comp_stronglyMeasurable
            (hxi_sm r.val r.property)).measurable measurableSet_Iic
    have hHeq : H_tail j =
        ({ω | ∑ r ∈ Finset.range j, ξ_tail r ω ^ 2 ≤ K} ∩
          {ω | ∀ r < j, |ξ_tail r ω| ≤ δ}).indicator (fun _ ↦ 1) := by
      ext ω; dsimp only [H_tail]; rw [Set.indicator_apply]; simp
    rw [hHeq]; exact (@stronglyMeasurable_const _ _ (ℱ n j) _ _).indicator (hset1.inter hset2)
  have hH_abs (j : ℕ) (ω : Ω₀) : |H_tail j ω| ≤ 1 := by
    dsimp only [H_tail]; split_ifs <;> norm_num
  have hξ_tail_mem (j : ℕ) (hj : j < k n) : MemLp (ξ_tail j) 2 P₀ := by
    dsimp only [ξ_tail]; split_ifs
    · exact hξ.memLp n hj
    · exact MemLp.zero
  have hξ_tail_cond (j : ℕ) (hj : j < k n) : P₀[ξ_tail j | ℱ n j] =ᵐ[P₀] 0 := by
    dsimp only [ξ_tail]; split_ifs
    · exact hξ.condExp_ae_eq_zero n hj
    · change P₀[(0 : Ω₀ → ℝ) | ℱ n j] =ᵐ[P₀] 0; rw [condExp_zero]
  have hξ_tail_sm (j : ℕ) (hj : j < k n) : StronglyMeasurable[ℱ n (j + 1)] (ξ_tail j) := by
    dsimp only [ξ_tail]; split_ifs
    · exact hξ.stronglyMeasurable n hj
    · exact stronglyMeasurable_const
  let T_fn : Fin L → ℕ → Ω₀ → ℂ := fun ℓ p ω ↦
    mcleishProd (fun j ↦ H_tail j ω * ξ_tail j ω) p (t / √(y ℓ))
  have hT_sm (ℓ : Fin L) (p : ℕ) (hp : p ≤ k n) : StronglyMeasurable[ℱ n p] (T_fn ℓ p) := by
    induction p with
    | zero => simpa [T_fn, mcleishProd_zero_horizon] using stronglyMeasurable_const
    | succ p ih =>
      have h1 : StronglyMeasurable[ℱ n (p + 1)] (T_fn ℓ p) :=
        (ih (Nat.le_of_succ_le hp)).mono ((ℱ n).mono (Nat.le_succ p))
      have hlt : p < k n := Nat.lt_of_succ_le hp
      have hprod_sm : StronglyMeasurable[ℱ n (p + 1)] (fun ω ↦ H_tail p ω * ξ_tail p ω) :=
        ((hH_sm p hlt).mono ((ℱ n).mono (Nat.le_succ p))).mul (hξ_tail_sm p hlt)
      have h2 : StronglyMeasurable[ℱ n (p + 1)]
          (fun ω ↦ (1 : ℂ) + Complex.I * ((t / √(y ℓ)) : ℂ) *
            ((H_tail p ω * ξ_tail p ω : ℝ) : ℂ)) :=
        stronglyMeasurable_const.add
          ((Complex.continuous_ofReal.comp_stronglyMeasurable hprod_sm).const_mul _)
      have hTsucc : T_fn ℓ (p + 1) = fun ω ↦ T_fn ℓ p ω *
          ((1 : ℂ) + Complex.I * ((t / √(y ℓ)) : ℂ) *
            ((H_tail p ω * ξ_tail p ω : ℝ) : ℂ)) := by
        ext ω; dsimp only [T_fn]; rw [mcleishProd_succ]; push_cast; ring
      rw [hTsucc]; exact h1.mul h2
  let dom : Ω₀ → ℝ := fun ω ↦ Real.exp (U ^ 2 * K) * (1 + U ^ 2 * M_sq_n ω)
  have hdom_nn (ω : Ω₀) : 0 ≤ dom ω :=
    mul_nonneg (Real.exp_pos _).le
      (add_nonneg zero_le_one (mul_nonneg (sq_nonneg U) (fold_max_zero_nonneg _ _)))
  have hT_norm_sq (ℓ : Fin L) (p : ℕ) (hp : p ≤ k n) (ω : Ω₀) : ‖T_fn ℓ p ω‖ ^ 2 ≤ dom ω := by
    let t_ℓ : ℝ := t / √(y ℓ)
    have htℓ_sq : t_ℓ ^ 2 ≤ U ^ 2 := by
      have hy_lo : c_lo ≤ y ℓ := (hy_mem ℓ).1
      rw [div_pow, Real.sq_sqrt (hc_lo_pos.le.trans hy_lo)]
      have hU_sq : U ^ 2 = t ^ 2 / c_lo := by
        rw [hU_eq, div_pow, sq_abs, Real.sq_sqrt hc_lo_pos.le]
      rw [hU_sq]; exact div_le_div_of_nonneg_left (sq_nonneg t) hc_lo_pos hy_lo
    have hP_anti : ∀ {i j : ℕ}, i ≤ j →
        (∑ r ∈ Finset.range j, ξ_tail r ω ^ 2 ≤ K ∧ ∀ r < j, |ξ_tail r ω| ≤ δ) →
        (∑ r ∈ Finset.range i, ξ_tail r ω ^ 2 ≤ K ∧ ∀ r < i, |ξ_tail r ω| ≤ δ) :=
      fun hij ⟨hs, ha⟩ ↦ ⟨(Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
        fun _ _ _ ↦ sq_nonneg _).trans hs, fun r hr ↦ ha r (hr.trans_le hij)⟩
    have hprod_eq : ‖T_fn ℓ p ω‖ ^ 2 = ∏ j ∈ Finset.range p,
        (1 + t_ℓ ^ 2 * (if (∑ r ∈ Finset.range j, ξ_tail r ω ^ 2 ≤ K ∧ ∀ r < j, |ξ_tail r ω| ≤ δ)
          then ξ_tail j ω else 0) ^ 2) := by
      rw [show T_fn ℓ p ω = mcleishProd (fun j ↦ H_tail j ω * ξ_tail j ω) p t_ℓ from rfl,
        norm_sq_mcleishProd_eq]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp only [H_tail]; split_ifs <;> simp
    rw [hprod_eq]
    have hM_le : (Finset.range p).fold max (0 : ℝ) (fun j ↦ ξ_tail j ω ^ 2) ≤ M_sq_n ω := by
      refine fold_max_zero_le _ (fold_max_zero_nonneg _ _) fun j hj ↦ ?_
      dsimp only [ξ_tail]; split_ifs
      · exact le_fold_max_zero (f := fun r ↦ ξ n r ω ^ 2) (Finset.range_mono hp hj)
      · simp only [zero_pow (by norm_num : 2 ≠ 0)]; exact fold_max_zero_nonneg _ _
    calc ∏ j ∈ Finset.range p, (1 + t_ℓ ^ 2 * (if (∑ r ∈ Finset.range j, ξ_tail r ω ^ 2 ≤ K ∧
            ∀ r < j, |ξ_tail r ω| ≤ δ) then ξ_tail j ω else 0) ^ 2)
        ≤ Real.exp (t_ℓ ^ 2 * K) *
            (1 + t_ℓ ^ 2 * (Finset.range p).fold max (0 : ℝ) (fun j ↦ ξ_tail j ω ^ 2)) :=
          prod_one_add_sq_trunc_le hK_pos.le hP_anti fun j _ h ↦ h.1
      _ ≤ Real.exp (U ^ 2 * K) * (1 + U ^ 2 * M_sq_n ω) := by
          refine mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right htℓ_sq hK_pos.le))
            (add_le_add le_rfl (mul_le_mul htℓ_sq hM_le (fold_max_zero_nonneg _ _) (sq_nonneg U)))
            (add_nonneg zero_le_one (mul_nonneg (sq_nonneg _) (fold_max_zero_nonneg _ _)))
            (Real.exp_pos _).le
  have hMsq_sm : StronglyMeasurable[mΩ₀] M_sq_n :=
    stronglyMeasurable_fold_max_zero (Finset.range (k n)) fun j hj ↦
      (hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).pow 2
  have hMsq_int : Integrable M_sq_n P₀ := by
    have hsum_int : Integrable Q_n P₀ :=
      integrable_finsetSum _ fun j hj ↦ hξ.integrable_sq n (Finset.mem_range.mp hj)
    refine hsum_int.mono' hMsq_sm.aestronglyMeasurable (.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (fold_max_zero_nonneg _ _)]
    exact fold_max_zero_le_sum _ fun _ _ ↦ sq_nonneg _
  have hdom_int : Integrable dom P₀ :=
    ((integrable_const (1 : ℝ)).add (hMsq_int.const_mul (U ^ 2))).const_mul _
  have hdom_l1 : ∫ ω, dom ω ∂P₀ ≤ C_T ^ 2 := by
    dsimp only [dom]
    rw [integral_const_mul, integral_add (integrable_const _) (hMsq_int.const_mul _),
      integral_const, integral_const_mul, probReal_univ, one_smul, hCT_sq]
    exact mul_le_mul_of_nonneg_left
      (add_le_add_right (mul_le_mul_of_nonneg_left (hmax_bdd n) (sq_nonneg U)) 1)
      (Real.exp_pos _).le
  have hT_mem (ℓ : Fin L) (p : ℕ) (hp : p ≤ k n) : MemLp (T_fn ℓ p) 2 P₀ :=
    (memLp_two_iff_integrable_sq_norm
      (((hT_sm ℓ p hp).mono ((ℱ n).le p)).aestronglyMeasurable (μ := P₀))).mpr <|
      hdom_int.mono' (((hT_sm ℓ p hp).mono ((ℱ n).le p)).norm.pow 2).aestronglyMeasurable
        (.of_forall fun ω ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hT_norm_sq ℓ p hp ω)
  have hT_int_A (ℓ : Fin L) : ∫ ω in A' ℓ, T_fn ℓ (k n) ω ∂P₀ = (P₀.real (A' ℓ) : ℂ) := by
    have hA_meas_amb : MeasurableSet[mΩ₀] (A' ℓ) := hGm_le _ (hA'_m ℓ)
    have hind_int (p : ℕ) (hp : p ≤ k n) :
        ∫ ω in A' ℓ, T_fn ℓ p ω ∂P₀ =
          ∫ ω, (A' ℓ).indicator (fun _ ↦ (1 : ℂ)) ω * T_fn ℓ p ω ∂P₀ := by
      rw [← integral_indicator hA_meas_amb]
      exact integral_congr_ae (.of_forall fun ω ↦ by by_cases hω : ω ∈ A' ℓ <;> simp [hω])
    have hstep (p : ℕ) (hpK : K_m ≤ p) (hp_hi : p < k n) :
        ∫ ω in A' ℓ, T_fn ℓ (p + 1) ω ∂P₀ = ∫ ω in A' ℓ, T_fn ℓ p ω ∂P₀ := by
      rw [hind_int (p + 1) hp_hi, hind_int p hp_hi.le]
      have hA_ℱ : MeasurableSet[ℱ n p] (A' ℓ) := hGm_le_ℱ hpK _ (hA'_m ℓ)
      let F : Ω₀ → ℂ := fun ω ↦
        (A' ℓ).indicator (fun _ ↦ (1 : ℂ)) ω * T_fn ℓ p ω *
          ((Complex.I * ((t / √(y ℓ)) : ℂ)) * (H_tail p ω : ℂ))
      have hF_sm : StronglyMeasurable[ℱ n p] F :=
        (((@stronglyMeasurable_const _ _ (ℱ n p) _ (1 : ℂ)).indicator hA_ℱ).mul
          (hT_sm ℓ p hp_hi.le)).mul
          ((Complex.continuous_ofReal.comp_stronglyMeasurable (hH_sm p hp_hi)).const_mul _)
      have hF_mem : MemLp F 2 P₀ := by
        have hF_bd : ∀ᵐ ω ∂P₀, ‖F ω‖ ≤ ‖(U • T_fn ℓ p) ω‖ := .of_forall fun ω ↦ by
          have h1 : ‖(A' ℓ).indicator (fun _ ↦ (1 : ℂ)) ω‖ ≤ 1 := by
            by_cases hω : ω ∈ A' ℓ <;> simp [hω]
          have h2 : ‖Complex.I * (((t / √(y ℓ)) : ℝ) : ℂ)‖ ≤ U := by
            rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_div,
              abs_of_pos (Real.sqrt_pos.mpr (hc_lo_pos.trans_le (hy_mem ℓ).1)), hU_eq]
            exact div_le_div_of_nonneg_left (abs_nonneg t) (Real.sqrt_pos.mpr hc_lo_pos)
              (Real.sqrt_le_sqrt (hy_mem ℓ).1)
          have h3 : ‖(H_tail p ω : ℂ)‖ ≤ 1 := by
            rw [Complex.norm_real, Real.norm_eq_abs]; exact hH_abs p ω
          rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hU_pos.le]
          calc ‖F ω‖
              = (‖(A' ℓ).indicator (fun _ ↦ (1 : ℂ)) ω‖ * ‖T_fn ℓ p ω‖) *
                  (‖Complex.I * (((t / √(y ℓ)) : ℝ) : ℂ)‖ * ‖(H_tail p ω : ℂ)‖) := by
                dsimp only [F]; rw [norm_mul, norm_mul, norm_mul, Complex.ofReal_div]
            _ ≤ (1 * ‖T_fn ℓ p ω‖) * (U * 1) := by gcongr
            _ = U * ‖T_fn ℓ p ω‖ := by ring
        exact ((hT_mem ℓ p hp_hi.le).const_smul U).norm.mono'
          (hF_sm.mono ((ℱ n).le p)).aestronglyMeasurable hF_bd
      have h1_int : Integrable (fun ω ↦ (A' ℓ).indicator (fun _ ↦ (1 : ℂ)) ω * T_fn ℓ p ω) P₀ :=
        ((hT_mem ℓ p hp_hi.le).norm.mono'
          ((((@stronglyMeasurable_const _ _ (ℱ n p) _ (1 : ℂ)).indicator hA_ℱ).mul
            (hT_sm ℓ p hp_hi.le)).mono ((ℱ n).le p)).aestronglyMeasurable
          (.of_forall fun ω ↦ by
            rw [Pi.mul_apply, norm_mul]; by_cases hω : ω ∈ A' ℓ <;> simp [hω])).integrable
          one_le_two
      have h2_int : Integrable (fun ω ↦ F ω * (ξ_tail p ω : ℂ)) P₀ :=
        hF_mem.integrable_mul (Complex.ofRealCLM.comp_memLp' (hξ_tail_mem p hp_hi))
      have hsplit : (fun ω ↦ (A' ℓ).indicator (fun _ ↦ (1 : ℂ)) ω * T_fn ℓ (p + 1) ω) =
          fun ω ↦ (A' ℓ).indicator (fun _ ↦ (1 : ℂ)) ω * T_fn ℓ p ω +
            F ω * (ξ_tail p ω : ℂ) := by
        ext ω
        change (A' ℓ).indicator (fun _ ↦ (1 : ℂ)) ω *
            mcleishProd (fun j ↦ H_tail j ω * ξ_tail j ω) (p + 1) (t / √(y ℓ)) = _
        rw [mcleishProd_succ]; dsimp only [F, T_fn]; push_cast; ring
      rw [hsplit, integral_add h1_int h2_int,
        integrable_compl_condExp_mul_of_memLp ((ℱ n).le p) hF_sm hF_mem
          (hξ_tail_mem p hp_hi) (hξ_tail_cond p hp_hi),
        add_zero]
    have hind : ∀ d : ℕ, K_m + d ≤ k n →
        ∫ ω in A' ℓ, T_fn ℓ (K_m + d) ω ∂P₀ = (P₀.real (A' ℓ) : ℂ) := by
      intro d
      induction d with
      | zero =>
        intro _
        have h1 : ∀ ω, T_fn ℓ (K_m + 0) ω = 1 := fun ω ↦ by
          dsimp only [T_fn]; rw [Nat.add_zero, mcleishProd_def]
          refine Finset.prod_eq_one fun j hj ↦ ?_
          simp [ξ_tail, Nat.not_le_of_gt (Finset.mem_range.mp hj)]
        simp_rw [h1]; rw [setIntegral_const, Complex.real_smul, mul_one]
      | succ d ih =>
        intro hle
        rw [← Nat.add_assoc, hstep (K_m + d) (Nat.le_add_right _ _) hle,
          ih (Nat.le_of_succ_le hle)]
    rw [show k n = K_m + (k n - K_m) by omega]
    exact hind (k n - K_m) (by omega)
  let g_exp : ℂ := Complex.exp (-(t : ℂ) ^ 2 / 2)
  let phi : Ω₀ → ℂ := fun ω ↦ Complex.exp (Complex.I * t * (S_n ω / √(vtilde ω)))
  have hS_sm : StronglyMeasurable[mΩ₀] S_n :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)
  have hphi_sm : StronglyMeasurable[mΩ₀] phi := by
    have hdiv : StronglyMeasurable[mΩ₀] (fun ω ↦ S_n ω / √(vtilde ω)) :=
      hS_sm.div (Real.continuous_sqrt.comp_stronglyMeasurable hvtilde_sm)
    simpa only [phi, Complex.ofReal_div] using
      Complex.continuous_exp.comp_stronglyMeasurable
        ((Complex.continuous_ofReal.comp_stronglyMeasurable hdiv).const_mul (Complex.I * t))
  have hphi_int : Integrable phi P₀ :=
    Integrable.mono' (integrable_const (1 : ℝ)) hphi_sm.aestronglyMeasurable
      (.of_forall fun ω ↦ by
        dsimp only [phi]
        rw [← Complex.ofReal_div,
          show Complex.I * (t : ℂ) * ((S_n ω / √(vtilde ω) : ℝ) : ℂ) =
            (t * (S_n ω / √(vtilde ω)) : ℝ) * Complex.I by push_cast; ring]
        exact (Complex.norm_exp_ofReal_mul_I _).le)
  have hAcut_meas : MeasurableSet[mΩ₀] A_cut := hGm_le _ hAcut_m
  have hA'_meas_amb (ℓ : Fin L) : MeasurableSet[mΩ₀] (A' ℓ) := hGm_le _ (hA'_m ℓ)
  have hsplit_phi : ∫ ω, phi ω ∂P₀ =
      (∫ ω in A₀, phi ω ∂P₀) + ∑ ℓ : Fin L, ∫ ω in A' ℓ, phi ω ∂P₀ := by
    have h1 := (integral_add_compl hAcut_meas hphi_int).symm
    have h2 : ∫ ω in A_cut, phi ω ∂P₀ = ∑ ℓ : Fin L, ∫ ω in A' ℓ, phi ω ∂P₀ := by
      rw [← hA'_union]
      exact integral_iUnion_fintype hA'_meas_amb hA'_disj (fun _ ↦ hphi_int.integrableOn)
    rw [add_comm] at h1
    change ∫ ω, phi ω ∂P₀ = (∫ ω in A₀, phi ω ∂P₀) + ∫ ω in A_cut, phi ω ∂P₀ at h1
    rw [h1, h2]
  have hsplit_one : (1 : ℂ) = (P₀.real A₀ : ℂ) + ∑ ℓ : Fin L, (P₀.real (A' ℓ) : ℂ) := by
    have h1 : P₀.real A₀ + P₀.real A_cut = 1 := by
      rw [add_comm]
      exact (measureReal_add_measureReal_compl hAcut_meas (μ := P₀)).trans probReal_univ
    have h2 : P₀.real A_cut = ∑ ℓ : Fin L, P₀.real (A' ℓ) := by
      rw [← hA'_union]; exact measureReal_iUnion_fintype hA'_disj hA'_meas_amb
    have h3 : (1 : ℝ) = P₀.real A₀ + ∑ ℓ : Fin L, P₀.real (A' ℓ) := by linarith only [h1, h2]
    exact_mod_cast h3
  have hdiff_split : (∫ ω, phi ω ∂P₀) - g_exp =
      (∫ ω in A₀, (phi ω - g_exp) ∂P₀) +
        ∑ ℓ : Fin L, ∫ ω in A' ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀ := by
    have hg_const : g_exp = (P₀.real A₀ : ℂ) * g_exp +
        ∑ ℓ : Fin L, (P₀.real (A' ℓ) : ℂ) * g_exp := by
      conv_lhs => rw [← one_mul g_exp, hsplit_one, add_mul, Finset.sum_mul]
    have hA₀_sub : ∫ ω in A₀, (phi ω - g_exp) ∂P₀ =
        (∫ ω in A₀, phi ω ∂P₀) - (P₀.real A₀ : ℂ) * g_exp := by
      rw [integral_sub hphi_int.integrableOn integrableOn_const, setIntegral_const,
        Complex.real_smul]
    have hA'_sub (ℓ : Fin L) : ∫ ω in A' ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀ =
        (∫ ω in A' ℓ, phi ω ∂P₀) - (P₀.real (A' ℓ) : ℂ) * g_exp := by
      have hint_T : Integrable (fun ω ↦ T_fn ℓ (k n) ω * g_exp) P₀ :=
        ((hT_mem ℓ (k n) le_rfl).integrable one_le_two).mul_const g_exp
      rw [integral_sub hphi_int.integrableOn hint_T.integrableOn, integral_mul_const, hT_int_A ℓ]
    have hlhs : (∫ ω, phi ω ∂P₀) - g_exp =
        ((∫ ω in A₀, phi ω ∂P₀) - (P₀.real A₀ : ℂ) * g_exp) +
          ∑ ℓ : Fin L, ((∫ ω in A' ℓ, phi ω ∂P₀) - (P₀.real (A' ℓ) : ℂ) * g_exp) := by
      rw [hsplit_phi]; conv_lhs => rhs; rw [hg_const]
      rw [Finset.sum_sub_distrib]; ring
    rw [hlhs, hA₀_sub]; simp_rw [hA'_sub]
  have hnorm_g : ‖g_exp‖ ≤ 1 := by
    dsimp only [g_exp]
    rw [show -((t : ℂ) ^ 2) / 2 = (((-t ^ 2 / 2 : ℝ) : ℂ)) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg t))
      zero_le_two)
  have hnorm_phi (ω : Ω₀) : ‖phi ω‖ = 1 := by
    dsimp only [phi]
    rw [← Complex.ofReal_div,
      show Complex.I * t * ((S_n ω / √(vtilde ω) : ℝ) : ℂ) =
        (t * (S_n ω / √(vtilde ω)) : ℝ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hA₀_err : ‖∫ ω in A₀, (phi ω - g_exp) ∂P₀‖ < ε / 8 := by
    have h1 : ∫ ω in A₀, ‖phi ω - g_exp‖ ∂P₀ ≤ ∫ _ in A₀, (2 : ℝ) ∂P₀ :=
      setIntegral_mono (hphi_int.integrableOn.sub integrableOn_const).norm integrableOn_const
        fun ω ↦ (norm_sub_le _ _).trans
          (by simpa only [one_add_one_eq_two] using add_le_add (hnorm_phi ω).le hnorm_g)
    have h2 : ∫ _ in A₀, (2 : ℝ) ∂P₀ = 2 * P₀.real A₀ := by
      rw [setIntegral_const, smul_eq_mul, mul_comm]
    calc ‖∫ ω in A₀, (phi ω - g_exp) ∂P₀‖
        ≤ ∫ ω in A₀, ‖phi ω - g_exp‖ ∂P₀ := norm_integral_le_integral_norm _
      _ ≤ 2 * P₀.real A₀ := h1.trans_eq h2
      _ < 2 * (ε / 128 + ε / 128) := by linarith only [hA₀_lt]
      _ < ε / 8 := by linarith only [hε]
  let G_ℓ : Fin L → Set Ω₀ := fun ℓ ↦
    {ω | ω ∈ E_cut ∧ |vtilde ω - y ℓ| ≤ δ₀ ∧ |Q_n ω - vtilde ω| < δ₀ ∧ M_abs_n ω ≤ δ}
  have hE_amb : MeasurableSet[mΩ₀] E_cut :=
    (measurableSet_le (measurable_const (a := c_lo)) hvtilde_sm.measurable).inter
      (measurableSet_le hvtilde_sm.measurable (measurable_const (a := c_hi)))
  have hQ_sm_amb : StronglyMeasurable[mΩ₀] Q_n :=
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      (hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj)).pow 2
  have hM_sm_amb : StronglyMeasurable[mΩ₀] M_abs_n :=
    stronglyMeasurable_fold_max_zero (Finset.range (k n)) fun j hj ↦
      continuous_abs.comp_stronglyMeasurable
        (hξ.stronglyMeasurable_ambient n (Finset.mem_range.mp hj))
  have hG_meas (ℓ : Fin L) : MeasurableSet[mΩ₀] (G_ℓ ℓ) :=
    hE_amb.inter <|
      (measurableSet_le
        (continuous_abs.comp_stronglyMeasurable
          (hvtilde_sm.sub stronglyMeasurable_const)).measurable
        (measurable_const (a := δ₀))).inter <|
      (measurableSet_lt
        (continuous_abs.comp_stronglyMeasurable (hQ_sm_amb.sub hvtilde_sm)).measurable
        (measurable_const (a := δ₀))).inter
      (measurableSet_le hM_sm_amb.measurable (measurable_const (a := δ)))
  let B_all : Set Ω₀ :=
    (A_cut \ E_cut) ∪
      (E_cut ∩ ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |vtilde ω - y ℓ|})) ∪
      {ω | δ₀ ≤ |Q_n ω - vtilde ω|} ∪
      {ω | δ ≤ M_abs_n ω}
  have hB_all_meas : MeasurableSet[mΩ₀] B_all :=
    (((hAcut_meas.diff hE_amb).union
      (hE_amb.inter (MeasurableSet.iUnion fun ℓ ↦ (hGm_le _ (hA_m ℓ)).inter
        (measurableSet_lt (measurable_const (a := δ₀))
          (continuous_abs.comp_stronglyMeasurable
            (hvtilde_sm.sub stronglyMeasurable_const)).measurable)))).union
      (measurableSet_le (measurable_const (a := δ₀))
        (continuous_abs.comp_stronglyMeasurable (hQ_sm_amb.sub hvtilde_sm)).measurable)).union
      (measurableSet_le (measurable_const (a := δ)) hM_sm_amb.measurable)
  have hBad_sub (ℓ : Fin L) : A' ℓ \ G_ℓ ℓ ⊆ A' ℓ ∩ B_all := by
    intro ω ⟨hA', hnG⟩
    refine ⟨hA', ?_⟩
    simp only [G_ℓ, Set.mem_ofPred_eq, not_and, not_le] at hnG
    by_cases hEc : ω ∈ E_cut
    · by_cases hvy : |vtilde ω - y ℓ| ≤ δ₀
      · by_cases hQv : |Q_n ω - vtilde ω| < δ₀
        · exact Or.inr (hnG hEc hvy hQv).le
        · exact Or.inl (Or.inr (not_lt.mp hQv))
      · exact Or.inl (Or.inl (Or.inr ⟨hEc, Set.mem_iUnion.mpr ⟨ℓ, hA'.2, not_le.mp hvy⟩⟩))
    · exact Or.inl (Or.inl (Or.inl ⟨hA'.1, hEc⟩))
  have hBall_prob : P₀.real B_all < 2 * ε_bad := by
    calc P₀.real B_all
        ≤ P₀.real ((A_cut \ E_cut) ∪
            (E_cut ∩ ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |vtilde ω - y ℓ|})) ∪
            {ω | δ₀ ≤ |Q_n ω - vtilde ω|}) + P₀.real {ω | δ ≤ M_abs_n ω} :=
          measureReal_union_le _ _
      _ ≤ P₀.real ((A_cut \ E_cut) ∪
            (E_cut ∩ ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |vtilde ω - y ℓ|}))) +
            P₀.real {ω | δ₀ ≤ |Q_n ω - vtilde ω|} + P₀.real {ω | δ ≤ M_abs_n ω} :=
          add_le_add (measureReal_union_le _ _) le_rfl
      _ ≤ P₀.real (A_cut \ E_cut) +
            P₀.real (E_cut ∩ ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |vtilde ω - y ℓ|})) +
            P₀.real {ω | δ₀ ≤ |Q_n ω - vtilde ω|} + P₀.real {ω | δ ≤ M_abs_n ω} :=
          add_le_add (add_le_add (measureReal_union_le _ _) le_rfl) le_rfl
      _ < ε_bad / 2 + ε_bad / 2 + ε_bad / 2 + ε_bad / 2 :=
          add_lt_add (add_lt_add (add_lt_add hAcut_diff_lt hA_bad_tilde) hn_qv) hn_max
      _ = 2 * ε_bad := by ring
  have hS_tight : P₀.real {ω | R < |S_n ω|} < ε / 64 := by
    have htight := hξ.measureReal_abs_sum_ge_le_of_quadVar hmax_bdd hK_pos.le hR_pos n
    have hsubQ : {ω | K < Q_n ω} ⊆ {ω | (1 / 2 : ℝ) ≤ |Q_n ω - vtilde ω|} ∪ E_cutᶜ := by
      intro ω hω
      by_cases hEc : ω ∈ E_cut
      · left; change K < Q_n ω at hω
        have h1 : (1 / 2 : ℝ) ≤ Q_n ω - vtilde ω := by
          have hv_le : vtilde ω ≤ c_hi := hEc.2
          linarith only [hK_eq, hω, hv_le]
        exact h1.trans (le_abs_self _)
      · exact Or.inr hEc
    have hQ_lt : P₀.real {ω | K < Q_n ω} < ε / 256 + ε / 128 :=
      ((measureReal_mono hsubQ).trans (measureReal_union_le _ _)).trans_lt
        (add_lt_add hn_qv1 hE_cut_c)
    have hsubR : {ω | R < |S_n ω|} ⊆ {ω | R ≤ |S_n ω|} :=
      fun ω h ↦ le_of_lt (show R < |S_n ω| from h)
    exact (measureReal_mono hsubR).trans_lt
      (htight.trans_lt (by linarith only [hQ_lt, hR_term]))
  let I_tail : Ω₀ → ℝ := {ω | R < |S_n ω|}.indicator (fun _ ↦ (2 : ℝ))
  have hR_set_meas : MeasurableSet[mΩ₀] {ω | R < |S_n ω|} :=
    measurableSet_lt (measurable_const (a := R))
      (continuous_abs.comp_stronglyMeasurable hS_sm).measurable
  have hI_tail_int : Integrable I_tail P₀ :=
    (integrable_const (2 : ℝ)).integrableOn.integrable_indicator hR_set_meas
  have hgood_pt (ℓ : Fin L) {ω : Ω₀} (hω : ω ∈ G_ℓ ℓ) :
      ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ≤
        (3 * ε / 32 + I_tail ω) + (ε / (16 * (C_T + 1))) * ‖T_fn ℓ (k n) ω‖ := by
    rcases hω with ⟨hEc, hvy, hQv, hM⟩
    let t_ℓ : ℝ := t / √(y ℓ)
    let phi_tail : ℂ := Complex.exp (Complex.I * t_ℓ * (S_tail ω : ℂ))
    have hy_lo : c_lo ≤ y ℓ := (hy_mem ℓ).1
    have hy_pos : 0 < y ℓ := hc_lo_pos.trans_le hy_lo
    have htℓ_abs : |t_ℓ| ≤ U := by
      dsimp only [t_ℓ]; rw [hU_eq, abs_div, abs_of_pos (Real.sqrt_pos.mpr hy_pos)]
      exact div_le_div_of_nonneg_left (abs_nonneg t) (Real.sqrt_pos.mpr hc_lo_pos)
        (Real.sqrt_le_sqrt hy_lo)
    have hQ_lt_K : Q_n ω ≤ K := by
      have hv_hi : vtilde ω ≤ c_hi := hEc.2; have h1 := (abs_lt.mp hQv).2
      linarith only [hK_eq, hv_hi, h1, hδ₀_le_half]
    have hH_eq (j : ℕ) (hj : j < k n) : H_tail j ω = 1 := by
      have hp1 : ∑ r ∈ Finset.range j, ξ_tail r ω ^ 2 ≤ K :=
        ((Finset.sum_le_sum fun r _ ↦ by dsimp only [ξ_tail]; split_ifs <;> simp [sq_nonneg]).trans
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj.le)
            fun _ _ _ ↦ sq_nonneg _)).trans hQ_lt_K
      have hp2 : ∀ r < j, |ξ_tail r ω| ≤ δ := fun r hr ↦ by
        have h1 : |ξ_tail r ω| ≤ |ξ n r ω| := by
          dsimp only [ξ_tail]; split_ifs <;> simp [abs_nonneg]
        exact h1.trans ((le_fold_max_zero (Finset.mem_range.mpr (hr.trans hj))).trans hM)
      dsimp only [H_tail]; split_ifs with h
      · rfl
      · exact absurd ⟨hp1, hp2⟩ h
    have hT_eq : T_fn ℓ (k n) ω = mcleishProd (fun j ↦ ξ_tail j ω) (k n) t_ℓ := by
      dsimp only [T_fn]; rw [mcleishProd_def, mcleishProd_def]
      exact Finset.prod_congr rfl fun j hj ↦ by rw [hH_eq j (Finset.mem_range.mp hj), one_mul]
    have hQtail_le : Q_tail ω ≤ Q_n ω :=
      Finset.sum_le_sum fun j _ ↦ by dsimp only [ξ_tail]; split_ifs <;> simp [sq_nonneg]
    let eQ : ℂ := Complex.exp (-((t_ℓ : ℂ) ^ 2 / 2) * (Q_tail ω : ℂ))
    have hterm_mc : ‖phi_tail - T_fn ℓ (k n) ω * eQ‖ ≤ ε / 32 := by
      rw [hT_eq]
      have hξ_tail_bd : ∀ j < k n, |ξ_tail j ω| ≤ δ := fun j hj ↦
        (by dsimp only [ξ_tail]; split_ifs <;> simp [abs_nonneg] : |ξ_tail j ω| ≤ |ξ n j ω|).trans
          ((le_fold_max_zero (Finset.mem_range.mpr hj)).trans hM)
      refine (norm_exp_sum_sub_mcleishProd_mul_exp_le (fun j ↦ ξ_tail j ω) (k n)
        hξ_tail_bd t_ℓ).trans ?_
      change 2 * |t_ℓ| ^ 3 * δ * Q_tail ω ≤ ε / 32
      have hQtail_nn : 0 ≤ Q_tail ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hQtail_K : Q_tail ω ≤ K := hQtail_le.trans hQ_lt_K
      exact (by gcongr : 2 * |t_ℓ| ^ 3 * δ * Q_tail ω ≤ 2 * U ^ 3 * δ * K).trans hδ_term1
    have heQ_g : ‖eQ - g_exp‖ ≤ ε / (16 * (C_T + 1)) := by
      have heQ_r : eQ = ((Real.exp (-(t_ℓ ^ 2 * Q_tail ω / 2)) : ℝ) : ℂ) := by
        dsimp only [eQ]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      have hg_r : g_exp = ((Real.exp (-(t ^ 2 / 2)) : ℝ) : ℂ) := by
        dsimp only [g_exp]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
      rw [heQ_r, hg_r, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hQtail_nn : 0 ≤ Q_tail ω := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hdiff_Q : |Q_n ω - Q_tail ω| ≤ (K_m : ℝ) * δ ^ 2 := by
        have hdisj : Disjoint (Finset.range K_m) (Finset.Ico K_m (k n)) :=
          Finset.disjoint_left.mpr fun r h1 h2 ↦ by
            simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
        have hu : Finset.range (k n) = Finset.range K_m ∪ Finset.Ico K_m (k n) := by
          ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
        have hsplit : Q_n ω = (∑ j ∈ Finset.range K_m, ξ n j ω ^ 2) + Q_tail ω := by
          have h1 : Q_tail ω = ∑ j ∈ Finset.Ico K_m (k n), ξ n j ω ^ 2 := by
            dsimp only [Q_tail]; rw [hu, Finset.sum_union hdisj]
            have hz : ∑ j ∈ Finset.range K_m, ξ_tail j ω ^ 2 = 0 := Finset.sum_eq_zero fun j hj ↦ by
              simp [ξ_tail, Nat.not_le_of_gt (Finset.mem_range.mp hj)]
            rw [hz, zero_add]
            exact Finset.sum_congr rfl fun j hj ↦ by simp [ξ_tail, (Finset.mem_Ico.mp hj).1]
          dsimp only [Q_n]; rw [hu, Finset.sum_union hdisj, h1]
        rw [hsplit, add_sub_cancel_right, abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
        calc ∑ j ∈ Finset.range K_m, ξ n j ω ^ 2
            ≤ ∑ _ ∈ Finset.range K_m, δ ^ 2 := Finset.sum_le_sum fun j hj ↦ by
              have hle := (le_fold_max_zero (Finset.mem_range.mpr
                ((Finset.mem_range.mp hj).trans_le hnKm))).trans hM
              have h0 := abs_nonneg (ξ n j ω)
              simpa only [sq_abs] using sq_le_sq' (by linarith only [h0, hδ_pos, hle]) hle
          _ = (K_m : ℝ) * δ ^ 2 := by simp
      have hQ_y : |Q_tail ω - y ℓ| ≤ (K_m : ℝ) * δ ^ 2 + 2 * δ₀ := by
        calc |Q_tail ω - y ℓ|
            = |(Q_tail ω - Q_n ω) + (Q_n ω - vtilde ω) + (vtilde ω - y ℓ)| := by ring_nf
          _ ≤ |Q_tail ω - Q_n ω| + |Q_n ω - vtilde ω| + |vtilde ω - y ℓ| :=
              (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ (K_m : ℝ) * δ ^ 2 + δ₀ + δ₀ := by
              rw [abs_sub_comm (Q_tail ω)]; exact add_le_add (add_le_add hdiff_Q hQv.le) hvy
          _ = (K_m : ℝ) * δ ^ 2 + 2 * δ₀ := by ring
      have hy_ne : y ℓ ≠ 0 := hy_pos.ne'
      have hfac : |t_ℓ ^ 2 * Q_tail ω / 2 - t ^ 2 / 2| =
          (t ^ 2 / (2 * y ℓ)) * |Q_tail ω - y ℓ| := by
        have htℓ_sq : t_ℓ ^ 2 = t ^ 2 / y ℓ := by
          dsimp only [t_ℓ]; rw [div_pow, Real.sq_sqrt hy_pos.le]
        rw [htℓ_sq, show (t ^ 2 / y ℓ * Q_tail ω / 2 - t ^ 2 / 2) =
            (t ^ 2 / (2 * y ℓ)) * (Q_tail ω - y ℓ) by field_simp,
          abs_mul, abs_of_nonneg (by positivity)]
      have hCT1_ne : C_T + 1 ≠ 0 := by positivity
      calc |Real.exp (-(t_ℓ ^ 2 * Q_tail ω / 2)) - Real.exp (-(t ^ 2 / 2))|
          ≤ |t_ℓ ^ 2 * Q_tail ω / 2 - t ^ 2 / 2| :=
            abs_exp_neg_sub_exp_neg_le (by positivity) (by positivity)
        _ = (t ^ 2 / (2 * y ℓ)) * |Q_tail ω - y ℓ| := hfac
        _ ≤ (t ^ 2 / (2 * c_lo)) * ((K_m : ℝ) * δ ^ 2 + 2 * δ₀) :=
            mul_le_mul
              (div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith only [hy_lo]))
              hQ_y (abs_nonneg _) (by positivity)
        _ = (t ^ 2 / (2 * c_lo)) * ((K_m : ℝ) * δ ^ 2) + (t ^ 2 / (2 * c_lo)) * (2 * δ₀) := by ring
        _ ≤ ε / (32 * (C_T + 1)) + ε / (32 * (C_T + 1)) := add_le_add hδ_term3 hδ₀_term2
        _ = ε / (16 * (C_T + 1)) := by field_simp; ring
    have hphi_diff : ‖phi ω - phi_tail‖ ≤ ε / 16 + I_tail ω := by
      by_cases hSR : |S_n ω| ≤ R
      · have hI0 : I_tail ω = 0 := Set.indicator_of_notMem (not_lt.mpr hSR) _
        rw [hI0, add_zero]
        have hv_lo : c_lo ≤ vtilde ω := hEc.1
        have hinv_sqrt : |1 / √(vtilde ω) - 1 / √(y ℓ)| ≤ δ₀ / (2 * c_lo * √c_lo) := by
          have hv_pos_ω : 0 < vtilde ω := hc_lo_pos.trans_le hv_lo
          have hsv_ge : √c_lo ≤ √(vtilde ω) := Real.sqrt_le_sqrt hv_lo
          have hsy_ge : √c_lo ≤ √(y ℓ) := Real.sqrt_le_sqrt hy_lo
          have hsv_pos : 0 < √(vtilde ω) := Real.sqrt_pos.mpr hv_pos_ω
          have hsy_pos : 0 < √(y ℓ) := Real.sqrt_pos.mpr hy_pos
          have hid : 1 / √(vtilde ω) - 1 / √(y ℓ) =
              (y ℓ - vtilde ω) / (√(vtilde ω) * √(y ℓ) * (√(y ℓ) + √(vtilde ω))) := by
            have hsq1 : √(y ℓ) ^ 2 = y ℓ := Real.sq_sqrt hy_pos.le
            have hsq2 : √(vtilde ω) ^ 2 = vtilde ω := Real.sq_sqrt hv_pos_ω.le
            have hadd_pos : √(y ℓ) + √(vtilde ω) ≠ 0 := by positivity
            field_simp; nlinarith only [hsq1, hsq2]
          have hden_ge : 2 * c_lo * √c_lo ≤ √(vtilde ω) * √(y ℓ) * (√(y ℓ) + √(vtilde ω)) := by
            have hprod : c_lo ≤ √(vtilde ω) * √(y ℓ) :=
              (Real.mul_self_sqrt hc_lo_pos.le).symm.trans_le
                (mul_le_mul hsv_ge hsy_ge (Real.sqrt_nonneg _) hsv_pos.le)
            have hsum : 2 * √c_lo ≤ √(y ℓ) + √(vtilde ω) := by linarith only [hsv_ge, hsy_ge]
            calc 2 * c_lo * √c_lo = c_lo * (2 * √c_lo) := by ring
              _ ≤ (√(vtilde ω) * √(y ℓ)) * (√(y ℓ) + √(vtilde ω)) :=
                  mul_le_mul hprod hsum (by positivity) (by positivity)
          have hden_pos : 0 < √(vtilde ω) * √(y ℓ) * (√(y ℓ) + √(vtilde ω)) :=
            mul_pos (mul_pos hsv_pos hsy_pos) (add_pos hsy_pos hsv_pos)
          rw [hid, abs_div, abs_of_pos hden_pos, abs_sub_comm (y ℓ)]
          exact div_le_div₀ hδ₀_pos.le hvy (by positivity) hden_ge
        have hS_tail_diff : |S_n ω - S_tail ω| ≤ (K_m : ℝ) * δ := by
          have hdisj : Disjoint (Finset.range K_m) (Finset.Ico K_m (k n)) :=
            Finset.disjoint_left.mpr fun r h1 h2 ↦ by
              simp only [Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
          have hu : Finset.range (k n) = Finset.range K_m ∪ Finset.Ico K_m (k n) := by
            ext r; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
          have hsplit : S_n ω = (∑ j ∈ Finset.range K_m, ξ n j ω) + S_tail ω := by
            have h1 : S_tail ω = ∑ j ∈ Finset.Ico K_m (k n), ξ n j ω := by
              dsimp only [S_tail]; rw [hu, Finset.sum_union hdisj]
              have hz : ∑ j ∈ Finset.range K_m, ξ_tail j ω = 0 := Finset.sum_eq_zero fun j hj ↦ by
                simp [ξ_tail, Nat.not_le_of_gt (Finset.mem_range.mp hj)]
              rw [hz, zero_add]
              exact Finset.sum_congr rfl fun j hj ↦ by simp [ξ_tail, (Finset.mem_Ico.mp hj).1]
            dsimp only [S_n]; rw [hu, Finset.sum_union hdisj, h1]
          rw [hsplit, add_sub_cancel_right]
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          calc ∑ j ∈ Finset.range K_m, |ξ n j ω|
              ≤ ∑ _ ∈ Finset.range K_m, δ := Finset.sum_le_sum fun j hj ↦
                (le_fold_max_zero (Finset.mem_range.mpr
                  ((Finset.mem_range.mp hj).trans_le hnKm))).trans hM
            _ = (K_m : ℝ) * δ := by simp
        have hphi_eq1 :
            phi ω = Complex.exp (Complex.I * ((t * (S_n ω / √(vtilde ω)) : ℝ) : ℂ)) := by
          dsimp only [phi]; congr 1; push_cast; ring
        have hphi_eq2 : phi_tail = Complex.exp (Complex.I * ((t_ℓ * S_tail ω : ℝ) : ℂ)) := by
          dsimp only [phi_tail]; congr 1; push_cast; ring
        rw [hphi_eq1, hphi_eq2]
        refine (norm_exp_I_mul_sub_exp_I_mul_le _ _).trans ?_
        have hrew : t * (S_n ω / √(vtilde ω)) - t_ℓ * S_tail ω =
            t * S_n ω * (1 / √(vtilde ω) - 1 / √(y ℓ)) + t_ℓ * (S_n ω - S_tail ω) := by
          dsimp only [t_ℓ]; ring
        rw [hrew]
        calc |t * S_n ω * (1 / √(vtilde ω) - 1 / √(y ℓ)) + t_ℓ * (S_n ω - S_tail ω)|
            ≤ |t| * |S_n ω| * |1 / √(vtilde ω) - 1 / √(y ℓ)| + |t_ℓ| * |S_n ω - S_tail ω| := by
              refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul, abs_mul]
          _ ≤ |t| * R * (δ₀ / (2 * c_lo * √c_lo)) + U * ((K_m : ℝ) * δ) := by gcongr
          _ ≤ ε / 32 + ε / 32 := add_le_add hδ₀_term1 (by rw [← mul_assoc]; exact hδ_term2)
          _ = ε / 16 := by ring
      · have hI2 : I_tail ω = 2 := Set.indicator_of_mem (lt_of_not_ge hSR) _
        have hpt_norm : ‖phi_tail‖ = 1 := by
          dsimp only [phi_tail]
          rw [show Complex.I * t_ℓ * (S_tail ω : ℂ) = (t_ℓ * S_tail ω : ℝ) * Complex.I by
            push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        rw [hI2]
        exact ((norm_sub_le _ _).trans
          (by rw [hnorm_phi ω, hpt_norm])).trans (by linarith only [hε])
    have hsplit_pt : phi ω - T_fn ℓ (k n) ω * g_exp =
        (phi ω - phi_tail) + (phi_tail - T_fn ℓ (k n) ω * eQ) + T_fn ℓ (k n) ω * (eQ - g_exp) := by
      ring
    rw [hsplit_pt]
    calc ‖(phi ω - phi_tail) + (phi_tail - T_fn ℓ (k n) ω * eQ) + T_fn ℓ (k n) ω * (eQ - g_exp)‖
        ≤ ‖phi ω - phi_tail‖ + ‖phi_tail - T_fn ℓ (k n) ω * eQ‖ +
            ‖T_fn ℓ (k n) ω‖ * ‖eQ - g_exp‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
          exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ (ε / 16 + I_tail ω) + ε / 32 + ‖T_fn ℓ (k n) ω‖ * (ε / (16 * (C_T + 1))) := by gcongr
      _ = (3 * ε / 32 + I_tail ω) + (ε / (16 * (C_T + 1))) * ‖T_fn ℓ (k n) ω‖ := by ring
  have hT_norm_univ : ∑ ℓ : Fin L, ∫ ω in A' ℓ, ‖T_fn ℓ (k n) ω‖ ∂P₀ ≤ C_T := by
    simpa [probReal_univ] using sum_setIntegral_norm_le_sqrt_mul hA'_meas_amb hA'_disj
      (fun _ ↦ Set.subset_univ _) MeasurableSet.univ hCT_nn
      (fun ℓ ↦ (hT_mem ℓ (k n) le_rfl).integrable one_le_two)
      (fun ℓ ω ↦ hT_norm_sq ℓ (k n) le_rfl ω) hdom_int hdom_nn hdom_l1
  have hT_norm_bad :
      ∑ ℓ : Fin L, ∫ ω in A' ℓ ∩ B_all, ‖T_fn ℓ (k n) ω‖ ∂P₀ ≤ C_T * Real.sqrt (P₀.real B_all) :=
    sum_setIntegral_norm_le_sqrt_mul (fun ℓ ↦ (hA'_meas_amb ℓ).inter hB_all_meas)
      (fun i j hij ↦ (hA'_disj hij).mono Set.inter_subset_left Set.inter_subset_left)
      (fun _ ↦ Set.inter_subset_right) hB_all_meas hCT_nn
      (fun ℓ ↦ (hT_mem ℓ (k n) le_rfl).integrable one_le_two)
      (fun ℓ ω ↦ hT_norm_sq ℓ (k n) le_rfl ω) hdom_int hdom_nn hdom_l1
  have hsum_good :
      ∑ ℓ : Fin L, ∫ ω in A' ℓ ∩ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀ < ε / 8 + ε / 16 := by
    have hcell (ℓ : Fin L) :
        ∫ ω in A' ℓ ∩ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀ ≤
          ∫ ω in A' ℓ, ((3 * ε / 32 + I_tail ω) +
            (ε / (16 * (C_T + 1))) * ‖T_fn ℓ (k n) ω‖) ∂P₀ := by
      have hint_diff : Integrable (fun ω ↦ phi ω - T_fn ℓ (k n) ω * g_exp) P₀ :=
        hphi_int.sub (((hT_mem ℓ (k n) le_rfl).integrable one_le_two).mul_const g_exp)
      have hint_rhs : Integrable (fun ω ↦ (3 * ε / 32 + I_tail ω) +
          (ε / (16 * (C_T + 1))) * ‖T_fn ℓ (k n) ω‖) P₀ :=
        ((integrable_const _).add hI_tail_int).add
          (((hT_mem ℓ (k n) le_rfl).norm.integrable one_le_two).const_mul _)
      refine (setIntegral_mono_on hint_diff.norm.integrableOn hint_rhs.integrableOn
        ((hA'_meas_amb ℓ).inter (hG_meas ℓ)) fun ω ⟨_, hG⟩ ↦ hgood_pt ℓ hG).trans
        (setIntegral_mono_set hint_rhs.integrableOn (.of_forall fun ω ↦ by
          have hI_nn : 0 ≤ I_tail ω := Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
          positivity) (.of_forall fun _ h ↦ h.1))
    have hsplit_rhs (ℓ : Fin L) :
        ∫ ω in A' ℓ, ((3 * ε / 32 + I_tail ω) +
            (ε / (16 * (C_T + 1))) * ‖T_fn ℓ (k n) ω‖) ∂P₀ =
          ∫ ω in A' ℓ, (3 * ε / 32 + I_tail ω) ∂P₀ +
            (ε / (16 * (C_T + 1))) * ∫ ω in A' ℓ, ‖T_fn ℓ (k n) ω‖ ∂P₀ := by
      have hadd : (∫ ω in A' ℓ, ((3 * ε / 32 + I_tail ω) +
            (ε / (16 * (C_T + 1))) * ‖T_fn ℓ (k n) ω‖) ∂P₀) =
          (∫ ω in A' ℓ, (3 * ε / 32 + I_tail ω) ∂P₀) +
            ∫ ω in A' ℓ, (ε / (16 * (C_T + 1))) * ‖T_fn ℓ (k n) ω‖ ∂P₀ :=
        integral_add ((integrable_const (3 * ε / 32)).add hI_tail_int).integrableOn
          (((hT_mem ℓ (k n) le_rfl).norm.integrable one_le_two).const_mul
            (ε / (16 * (C_T + 1)))).integrableOn
      rw [hadd, integral_const_mul]
    have hsum_I : ∑ ℓ : Fin L, ∫ ω in A' ℓ, (3 * ε / 32 + I_tail ω) ∂P₀ < ε / 8 := by
      have hint_L : Integrable (fun ω ↦ 3 * ε / 32 + I_tail ω) P₀ :=
        (integrable_const _).add hI_tail_int
      rw [← integral_iUnion_fintype hA'_meas_amb hA'_disj (fun _ ↦ hint_L.integrableOn), hA'_union]
      have hle_univ := setIntegral_le_integral (s := A_cut) hint_L (.of_forall fun ω ↦ by
        have : 0 ≤ I_tail ω := Set.indicator_nonneg (fun _ _ ↦ by norm_num) _
        positivity)
      have hev_I : ∫ ω, (3 * ε / 32 + I_tail ω) ∂P₀ =
          3 * ε / 32 + 2 * P₀.real {ω | R < |S_n ω|} := by
        rw [integral_add (integrable_const _) hI_tail_int, integral_const, probReal_univ, one_smul]
        dsimp only [I_tail]; rw [integral_indicator hR_set_meas, setIntegral_const, smul_eq_mul]
        ring
      linarith only [hle_univ, hev_I, hS_tight]
    have hsum_T :
        ∑ ℓ : Fin L, (ε / (16 * (C_T + 1))) * ∫ ω in A' ℓ, ‖T_fn ℓ (k n) ω‖ ∂P₀ ≤ ε / 16 := by
      rw [← Finset.mul_sum]
      have hne : C_T + 1 ≠ 0 := by positivity
      calc (ε / (16 * (C_T + 1))) * ∑ ℓ : Fin L, ∫ ω in A' ℓ, ‖T_fn ℓ (k n) ω‖ ∂P₀
          ≤ (ε / (16 * (C_T + 1))) * C_T := mul_le_mul_of_nonneg_left hT_norm_univ (by positivity)
        _ = (ε / 16) * (C_T / (C_T + 1)) := by field_simp
        _ ≤ ε / 16 := mul_le_of_le_one_right (by positivity)
            ((div_le_one (by positivity)).mpr (by linarith only [hCT_nn]))
    calc ∑ ℓ : Fin L, ∫ ω in A' ℓ ∩ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀
        ≤ ∑ ℓ : Fin L, (∫ ω in A' ℓ, (3 * ε / 32 + I_tail ω) ∂P₀ +
            (ε / (16 * (C_T + 1))) * ∫ ω in A' ℓ, ‖T_fn ℓ (k n) ω‖ ∂P₀) :=
          Finset.sum_le_sum fun ℓ _ ↦ (hcell ℓ).trans_eq (hsplit_rhs ℓ)
      _ = (∑ ℓ : Fin L, ∫ ω in A' ℓ, (3 * ε / 32 + I_tail ω) ∂P₀) +
            ∑ ℓ : Fin L, (ε / (16 * (C_T + 1))) * ∫ ω in A' ℓ, ‖T_fn ℓ (k n) ω‖ ∂P₀ :=
          Finset.sum_add_distrib
      _ < ε / 8 + ε / 16 := add_lt_add_of_lt_of_le hsum_I hsum_T
  have hsum_bad :
      ∑ ℓ : Fin L, ∫ ω in A' ℓ \ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀ < ε / 16 := by
    have hcell (ℓ : Fin L) :
        ∫ ω in A' ℓ \ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀ ≤
          P₀.real (A' ℓ ∩ B_all) + ∫ ω in A' ℓ ∩ B_all, ‖T_fn ℓ (k n) ω‖ ∂P₀ := by
      have hint_diff : Integrable (fun ω ↦ phi ω - T_fn ℓ (k n) ω * g_exp) P₀ :=
        hphi_int.sub (((hT_mem ℓ (k n) le_rfl).integrable one_le_two).mul_const g_exp)
      have hint_dom : Integrable (fun ω ↦ 1 + ‖T_fn ℓ (k n) ω‖) P₀ :=
        (integrable_const (1 : ℝ)).add ((hT_mem ℓ (k n) le_rfl).norm.integrable one_le_two)
      have h1 : ∫ ω in A' ℓ \ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀ ≤
          ∫ ω in A' ℓ \ G_ℓ ℓ, (1 + ‖T_fn ℓ (k n) ω‖) ∂P₀ :=
        setIntegral_mono_on hint_diff.norm.integrableOn hint_dom.integrableOn
          ((hA'_meas_amb ℓ).diff (hG_meas ℓ)) fun ω _ ↦
            (norm_sub_le _ _).trans (by
              rw [hnorm_phi ω, norm_mul]
              exact add_le_add le_rfl (mul_le_of_le_one_right (norm_nonneg _) hnorm_g))
      have h2 := setIntegral_mono_set hint_dom.integrableOn
        (.of_forall fun ω ↦ add_nonneg zero_le_one (norm_nonneg _))
        (.of_forall (hBad_sub ℓ))
      have h3 : ∫ ω in A' ℓ ∩ B_all, (1 + ‖T_fn ℓ (k n) ω‖) ∂P₀ =
          P₀.real (A' ℓ ∩ B_all) + ∫ ω in A' ℓ ∩ B_all, ‖T_fn ℓ (k n) ω‖ ∂P₀ := by
        rw [integral_add integrableOn_const
          ((hT_mem ℓ (k n) le_rfl).norm.integrable one_le_two).integrableOn,
          setIntegral_const, smul_eq_mul, mul_one]
      exact h1.trans (h2.trans_eq h3)
    have hsum_meas : ∑ ℓ : Fin L, P₀.real (A' ℓ ∩ B_all) ≤ P₀.real B_all := by
      have hd : Pairwise (Disjoint on fun ℓ : Fin L ↦ A' ℓ ∩ B_all) :=
        fun i j hij ↦ (hA'_disj hij).mono Set.inter_subset_left Set.inter_subset_left
      rw [← measureReal_iUnion_fintype hd fun ℓ ↦ (hA'_meas_amb ℓ).inter hB_all_meas]
      exact measureReal_mono (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)
    have hBall_err : P₀.real B_all + C_T * Real.sqrt (P₀.real B_all) < ε / 16 := by
      have h1 : P₀.real B_all < ε / 32 := by linarith only [hBall_prob, hε_bad_1]
      have h2 : C_T * Real.sqrt (P₀.real B_all) < ε / 32 := by
        have hsq_lt : (C_T * Real.sqrt (P₀.real B_all)) ^ 2 < (ε / 32) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt measureReal_nonneg]
          have hCT_lt : C_T ^ 2 < (C_T + 1) ^ 2 := by nlinarith only [hCT_nn]
          have hpos_d : 0 < 4096 * (C_T + 1) ^ 2 + 1 := by positivity
          calc C_T ^ 2 * P₀.real B_all
              ≤ (C_T + 1) ^ 2 * P₀.real B_all := by gcongr
            _ < (C_T + 1) ^ 2 * (2 * ε_bad) := by gcongr
            _ ≤ (C_T + 1) ^ 2 * (2 * (ε ^ 2 / (4096 * (C_T + 1) ^ 2 + 1))) := by gcongr
            _ = (ε ^ 2 / 1024) * ((2048 * (C_T + 1) ^ 2) / (4096 * (C_T + 1) ^ 2 + 1)) := by ring
            _ < (ε ^ 2 / 1024) * 1 := by
                refine mul_lt_mul_of_pos_left ?_ (by positivity)
                rw [div_lt_one hpos_d]; nlinarith only [sq_nonneg (C_T + 1)]
            _ = (ε / 32) ^ 2 := by ring
        have hlt := Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
        rwa [Real.sqrt_sq (mul_nonneg hCT_nn (Real.sqrt_nonneg _)), Real.sqrt_sq (by positivity)]
          at hlt
      linarith only [h1, h2]
    calc ∑ ℓ : Fin L, ∫ ω in A' ℓ \ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀
        ≤ ∑ ℓ : Fin L, (P₀.real (A' ℓ ∩ B_all) + ∫ ω in A' ℓ ∩ B_all, ‖T_fn ℓ (k n) ω‖ ∂P₀) :=
          Finset.sum_le_sum fun ℓ _ ↦ hcell ℓ
      _ = (∑ ℓ : Fin L, P₀.real (A' ℓ ∩ B_all)) +
            ∑ ℓ : Fin L, ∫ ω in A' ℓ ∩ B_all, ‖T_fn ℓ (k n) ω‖ ∂P₀ := Finset.sum_add_distrib
      _ ≤ P₀.real B_all + C_T * Real.sqrt (P₀.real B_all) := add_le_add hsum_meas hT_norm_bad
      _ < ε / 16 := hBall_err
  have hsum_cells :
      ‖∑ ℓ : Fin L, ∫ ω in A' ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀‖ <
        (ε / 8 + ε / 16) + ε / 16 := by
    have hsplit_cell (ℓ : Fin L) :
        ‖∫ ω in A' ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀‖ ≤
          ∫ ω in A' ℓ ∩ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀ +
            ∫ ω in A' ℓ \ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀ := by
      have hint_diff : Integrable (fun ω ↦ phi ω - T_fn ℓ (k n) ω * g_exp) P₀ :=
        hphi_int.sub (((hT_mem ℓ (k n) le_rfl).integrable one_le_two).mul_const g_exp)
      have hunion : A' ℓ ∩ G_ℓ ℓ ∪ (A' ℓ \ G_ℓ ℓ) = A' ℓ := Set.inter_union_sdiff _ _
      have hdisj : Disjoint (A' ℓ ∩ G_ℓ ℓ) (A' ℓ \ G_ℓ ℓ) :=
        disjoint_sdiff_self_right.mono_left Set.inter_subset_right
      have hadd := (setIntegral_union hdisj ((hA'_meas_amb ℓ).diff (hG_meas ℓ))
        hint_diff.integrableOn hint_diff.integrableOn).symm
      rw [hunion] at hadd
      calc ‖∫ ω in A' ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀‖
          = ‖(∫ ω in A' ℓ ∩ G_ℓ ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀) +
              (∫ ω in A' ℓ \ G_ℓ ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀)‖ := by rw [hadd]
        _ ≤ ‖∫ ω in A' ℓ ∩ G_ℓ ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀‖ +
              ‖∫ ω in A' ℓ \ G_ℓ ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀‖ := norm_add_le _ _
        _ ≤ (∫ ω in A' ℓ ∩ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀) +
              (∫ ω in A' ℓ \ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀) :=
            add_le_add (norm_integral_le_integral_norm _) (norm_integral_le_integral_norm _)
    calc ‖∑ ℓ : Fin L, ∫ ω in A' ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀‖
        ≤ ∑ ℓ : Fin L, ‖∫ ω in A' ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀‖ := norm_sum_le _ _
      _ ≤ ∑ ℓ : Fin L, (∫ ω in A' ℓ ∩ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀ +
            ∫ ω in A' ℓ \ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀) :=
          Finset.sum_le_sum fun ℓ _ ↦ hsplit_cell ℓ
      _ = (∑ ℓ : Fin L, ∫ ω in A' ℓ ∩ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀) +
            ∑ ℓ : Fin L, ∫ ω in A' ℓ \ G_ℓ ℓ, ‖phi ω - T_fn ℓ (k n) ω * g_exp‖ ∂P₀ :=
          Finset.sum_add_distrib
      _ < (ε / 8 + ε / 16) + ε / 16 := add_lt_add hsum_good hsum_bad
  rw [hdiff_split]
  calc ‖(∫ ω in A₀, (phi ω - g_exp) ∂P₀) +
          ∑ ℓ : Fin L, ∫ ω in A' ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀‖
      ≤ ‖∫ ω in A₀, (phi ω - g_exp) ∂P₀‖ +
          ‖∑ ℓ : Fin L, ∫ ω in A' ℓ, (phi ω - T_fn ℓ (k n) ω * g_exp) ∂P₀‖ := norm_add_le _ _
    _ < ε / 8 + ((ε / 8 + ε / 16) + ε / 16) := add_lt_add hA₀_err hsum_cells
    _ < ε := by linarith only [hε]

private lemma norm_integral_exp_div_sqrt_sub_exp_lt {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀}
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : ℕ → ℕ → Ω₀ → ℝ} {ℱ : ℕ → Filtration ℕ mΩ₀} {k : ℕ → ℕ} {v : Ω₀ → ℝ}
    {B t ε : ℝ} (hε : 0 < ε) (hB_nn : 0 ≤ B)
    (hξ : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P₀))
    (hℱ_nest : ∀ n j, ℱ n j ≤ ℱ (n + 1) j)
    (hmax_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P₀.real {ω | η ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P₀.real {ω | η ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|})
        atTop (𝓝 0))
    (hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω)
    (hmax_bdd : ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P₀ ≤ B) :
    ∀ᶠ n in atTop,
      ‖(∫ ω, Complex.exp (Complex.I * t *
          ((∑ j ∈ Finset.range (k n), ξ n j ω) / √(v ω))) ∂P₀) -
        Complex.exp (-(t : ℂ) ^ 2 / 2)‖ < ε := by
  classical
  by_cases ht0 : t = 0
  · refine .of_forall fun n ↦ ?_
    simpa [ht0] using hε
  let Q : ℕ → Ω₀ → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω ^ 2
  let S : ℕ → Ω₀ → ℝ := fun n ω ↦ ∑ j ∈ Finset.range (k n), ξ n j ω
  let M_abs : ℕ → Ω₀ → ℝ := fun n ω ↦ (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ |ξ n j ω|)
  let G : ℕ → MeasurableSpace Ω₀ := fun m ↦ ⨆ r ≤ m, ℱ r (k r)
  let K_seq : ℕ → ℕ := fun m ↦ (Finset.range (m + 1)).sup k
  have hG_mono : Monotone G := fun _ _ hij ↦ iSup₂_mono' fun r hr ↦ ⟨r, hr.trans hij, le_rfl⟩
  have hG_le : ∀ m, G m ≤ mΩ₀ := fun _ ↦ iSup₂_le fun r _ ↦ (ℱ r).le (k r)
  have hℱ_le_of_le : ∀ {m n j : ℕ}, m ≤ n → ℱ m j ≤ ℱ n j := by
    intro m n j hmn
    induction hmn with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hℱ_nest _ j)
  have hG_le_ℱ : ∀ {m n j : ℕ}, m ≤ n → K_seq m ≤ j → G m ≤ ℱ n j := by
    intro m n j hmn hKj
    exact iSup₂_le fun r hr ↦ (hℱ_le_of_le (hr.trans hmn)).trans
      ((ℱ n).mono ((Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))).trans hKj))
  have hQ_sm : ∀ n, StronglyMeasurable[G n] (Q n) := fun n ↦
    Finset.stronglyMeasurable_fun_sum _ fun j hj ↦
      ((hξ.stronglyMeasurable n (Finset.mem_range.mp hj)).mono
        (((ℱ n).mono (Nat.succ_le_of_lt (Finset.mem_range.mp hj))).trans
          (le_iSup_of_le n (le_iSup (fun _ : n ≤ n ↦ ℱ n (k n)) le_rfl)))).pow 2
  have hv_sm_sup : AEStronglyMeasurable[⨆ m, G m] v P₀ :=
    aestronglyMeasurable_iSup_of_tendsto_measure hQ_sm hQV_prob
  have hv_sm : AEStronglyMeasurable v P₀ := hv_sm_sup.mono (iSup_le hG_le)
  have hk_tendsto : Tendsto k atTop atTop :=
    tendsto_atTop_of_optQuadVar_pos hmax_prob hQV_prob hv_sm hv_pos
  let vtilde : Ω₀ → ℝ := hv_sm_sup.mk v
  have hvtilde_sm_sup : StronglyMeasurable[⨆ m, G m] vtilde := hv_sm_sup.stronglyMeasurable_mk
  have hvtilde_sm : StronglyMeasurable vtilde := hvtilde_sm_sup.mono (iSup_le hG_le)
  have hvtilde_ae : v =ᵐ[P₀] vtilde := hv_sm_sup.ae_eq_mk
  have hint_eq (n : ℕ) :
      (∫ ω, Complex.exp (Complex.I * t * (S n ω / √(v ω))) ∂P₀) =
        ∫ ω, Complex.exp (Complex.I * t * (S n ω / √(vtilde ω))) ∂P₀ :=
    integral_congr_ae (hvtilde_ae.mono fun ω hω ↦ by simp [hω])
  have hae_pos : ∀ᵐ ω ∂P₀, 0 < vtilde ω := by
    filter_upwards [hv_pos, hvtilde_ae] with ω h1 h2; rwa [← h2]
  have hQV_tilde : ∀ η : ℝ, 0 < η →
      Tendsto (fun n ↦ P₀.real {ω | η ≤ |Q n ω - vtilde ω|}) atTop (𝓝 0) := fun η hη ↦ by
    refine squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ ?_) (hQV_prob η hη)
    have hnull : P₀.real {ω | v ω ≠ vtilde ω} = 0 := by
      rw [measureReal_eq_zero_iff]; exact ae_iff.mp hvtilde_ae
    have hsub : {ω | η ≤ |Q n ω - vtilde ω|} ⊆
        {ω | η ≤ |Q n ω - v ω|} ∪ {ω | v ω ≠ vtilde ω} := fun ω hω ↦ by
      by_cases heq : v ω = vtilde ω
      · left; simpa only [Set.mem_ofPred_eq, heq] using hω
      · exact Or.inr heq
    exact (measureReal_mono hsub).trans
      ((measureReal_union_le _ _).trans_eq (by rw [hnull, add_zero]))
  have htend_lo : Tendsto (fun m : ℕ ↦ P₀.real {ω | ((m : ℝ) + 1)⁻¹ ≤ vtilde ω}) atTop (𝓝 1) := by
    have hU : {ω | 0 < vtilde ω} = ⋃ m : ℕ, {ω | ((m : ℝ) + 1)⁻¹ ≤ vtilde ω} := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun h ↦ (exists_nat_one_div_lt h).imp fun m hm ↦ by simpa [one_div] using hm.le,
        fun ⟨m, hm⟩ ↦ lt_of_lt_of_le (by positivity) hm⟩
    have hUp : P₀ (⋃ m : ℕ, {ω | ((m : ℝ) + 1)⁻¹ ≤ vtilde ω}) = 1 := by
      rw [← hU]
      have hc : P₀ {ω | 0 < vtilde ω}ᶜ = 0 := by rwa [ae_iff] at hae_pos
      have hadd := measure_add_measure_compl
        (measurableSet_lt (measurable_const (a := (0 : ℝ))) hvtilde_sm.measurable) (μ := P₀)
      rw [hc, add_zero, measure_univ] at hadd; exact hadd
    have h1 : Tendsto (fun m : ℕ ↦ P₀ {ω | ((m : ℝ) + 1)⁻¹ ≤ vtilde ω}) atTop (𝓝 1) := by
      rw [← hUp]
      exact tendsto_measure_iUnion_atTop fun i j hij ω (hω : ((i : ℝ) + 1)⁻¹ ≤ vtilde ω) ↦
        le_trans (inv_anti₀ (by positivity) (by gcongr)) hω
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_one] using
      (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp h1
  have htend_hi : Tendsto (fun m : ℕ ↦ P₀.real {ω | (m : ℝ) + 1 < vtilde ω}) atTop (𝓝 0) := by
    have hI : (⋂ m : ℕ, {ω | (m : ℝ) + 1 < vtilde ω}) = ∅ := by
      ext ω; simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false,
        not_forall, not_lt]
      exact exists_nat_gt (vtilde ω) |>.imp fun m hm ↦ hm.le.trans (by linarith)
    have h1 : Tendsto (fun m : ℕ ↦ P₀ {ω | (m : ℝ) + 1 < vtilde ω}) atTop (𝓝 0) := by
      rw [← measure_empty (μ := P₀), ← hI]
      exact tendsto_measure_iInter_atTop
        (fun m ↦ (measurableSet_lt measurable_const hvtilde_sm.measurable).nullMeasurableSet)
        (fun i j hij ω (hω : (j : ℝ) + 1 < vtilde ω) ↦ lt_of_le_of_lt (by gcongr) hω)
        ⟨0, measure_ne_top P₀ _⟩
    simpa only [Measure.real, Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp h1
  obtain ⟨m_lo, hm_lo⟩ := ((tendsto_order.mp htend_lo).1 (1 - ε / 256) (by linarith)).exists
  obtain ⟨m_hi, hm_hi⟩ := ((tendsto_order.mp htend_hi).2 (ε / 256) (by positivity)).exists
  let c_lo : ℝ := ((m_lo : ℝ) + 1)⁻¹
  let c_hi : ℝ := (m_hi : ℝ) + 2
  have hc_lo_pos : 0 < c_lo := by positivity
  have hc_lh : c_lo < c_hi := by
    have h1 : c_lo ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    have h2 : (2 : ℝ) ≤ c_hi := by dsimp only [c_hi]; linarith
    linarith
  let E_cut : Set Ω₀ := {ω | c_lo ≤ vtilde ω ∧ vtilde ω ≤ c_hi}
  have hE_cut_meas_sup : MeasurableSet[⨆ m, G m] E_cut :=
    (hvtilde_sm_sup.measurable (measurableSet_Ici (a := c_lo))).inter
      (hvtilde_sm_sup.measurable (measurableSet_Iic (a := c_hi)))
  have hE_cut_c : P₀.real E_cutᶜ < ε / 128 := by
    have hsub : E_cutᶜ ⊆ {ω | c_lo ≤ vtilde ω}ᶜ ∪ {ω | (m_hi : ℝ) + 1 < vtilde ω} := by
      intro ω hω
      simp only [E_cut, Set.mem_compl_iff, Set.mem_ofPred_eq, not_and, not_le] at hω ⊢
      by_cases h1 : c_lo ≤ vtilde ω
      · right; exact lt_trans (by dsimp only [c_hi]; linarith) (hω h1)
      · exact Or.inl h1
    have hcomp1 : P₀.real {ω | c_lo ≤ vtilde ω}ᶜ < ε / 256 := by
      have hadd := measureReal_add_measureReal_compl
        (measurableSet_le measurable_const hvtilde_sm.measurable :
          MeasurableSet {ω | c_lo ≤ vtilde ω}) (μ := P₀)
      change 1 - ε / 256 < P₀.real {ω | c_lo ≤ vtilde ω} at hm_lo
      rw [probReal_univ] at hadd; linarith
    exact (measureReal_mono hsub).trans_lt
      ((measureReal_union_le _ _).trans_lt ((add_lt_add hcomp1 hm_hi).trans_eq (by ring)))
  let K : ℝ := c_hi + 1
  have hK_pos : 0 < K := by positivity
  let U : ℝ := |t| / √c_lo
  have hU_pos : 0 < U := div_pos (abs_pos.mpr ht0) (Real.sqrt_pos.mpr hc_lo_pos)
  let C_T : ℝ := √(Real.exp (U ^ 2 * K) * (1 + U ^ 2 * B))
  have hCT_nn : 0 ≤ C_T := Real.sqrt_nonneg _
  have hCT_sq : C_T ^ 2 = Real.exp (U ^ 2 * K) * (1 + U ^ 2 * B) := Real.sq_sqrt (by positivity)
  let R : ℝ := √(256 * (K + B + 1) / ε)
  have hR_pos : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR_term : (K + B) / R ^ 2 < ε / 256 := by
    have hKB_ne : K + B + 1 ≠ 0 := by positivity
    rw [Real.sq_sqrt (by positivity),
      show (K + B) / (256 * (K + B + 1) / ε) = (ε / 256) * ((K + B) / (K + B + 1)) by
        field_simp]
    have hfrac : (K + B) / (K + B + 1) < 1 :=
      (div_lt_one (show (0 : ℝ) < K + B + 1 by positivity)).mpr (by linarith)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hfrac (show (0 : ℝ) < ε / 256 by positivity)
  let denom1 : ℝ := |t| * R / (2 * c_lo * √c_lo) + 1
  let denom2 : ℝ := (t ^ 2 / c_lo) * (C_T + 1) + 1
  let δ₀ : ℝ := min (1 / 2) (min (ε / (32 * denom1)) (ε / (32 * denom2)))
  have hδ₀_pos : 0 < δ₀ := by positivity
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := min_le_left _ _
  have hδ₀_term1 : |t| * R * (δ₀ / (2 * c_lo * √c_lo)) ≤ ε / 32 := by
    have h1 : δ₀ ≤ ε / (32 * denom1) := (min_le_right _ _).trans (min_le_left _ _)
    have hne : denom1 ≠ 0 := by positivity
    calc |t| * R * (δ₀ / (2 * c_lo * √c_lo))
        = (|t| * R / (2 * c_lo * √c_lo)) * δ₀ := by ring
      _ ≤ denom1 * (ε / (32 * denom1)) :=
          mul_le_mul (by dsimp only [denom1]; linarith) h1 hδ₀_pos.le (by positivity)
      _ = ε / 32 := by field_simp
  have hδ₀_term2 : (t ^ 2 / (2 * c_lo)) * (2 * δ₀) ≤ ε / (32 * (C_T + 1)) := by
    have h1 : δ₀ ≤ ε / (32 * denom2) := (min_le_right _ _).trans (min_le_right _ _)
    have hCT1 : (0 : ℝ) < C_T + 1 := by positivity
    have hne : denom2 ≠ 0 := by positivity
    calc (t ^ 2 / (2 * c_lo)) * (2 * δ₀) = ((t ^ 2 / c_lo) * (C_T + 1) * δ₀) / (C_T + 1) := by
          field_simp
      _ ≤ (denom2 * (ε / (32 * denom2))) / (C_T + 1) := by gcongr; dsimp only [denom2]; linarith
      _ = ε / (32 * (C_T + 1)) := by field_simp
  let ε_bad : ℝ := min (ε / 64) (ε ^ 2 / (4096 * (C_T + 1) ^ 2 + 1))
  have hε_bad_pos : 0 < ε_bad := by positivity
  let η : ℝ := ε_bad / 2
  have hη_pos : 0 < η := by positivity
  have hη_le_eps : η ≤ ε / 128 := by
    have h1 : ε_bad ≤ ε / 64 := min_le_left _ _; dsimp only [η]; linarith
  obtain ⟨m₁, A_cut, hAcut_m1, hAcut_lt⟩ :=
    exists_measurableSet_symmDiff_lt_of_iSup (P₀ := P₀) hG_mono hG_le hE_cut_meas_sup hη_pos
  obtain ⟨m₂, L, y, A, hy_mem, hA_m2, hA_disj, hA_univ, hA_bad⟩ :=
    exists_partition_approx_of_aestronglyMeasurable hG_mono hG_le hv_sm_sup
      hc_lh hδ₀_pos hη_pos
  let m : ℕ := max m₁ m₂
  let K_m : ℕ := K_seq m
  have hAcut_m : MeasurableSet[G m] A_cut := hG_mono (le_max_left m₁ m₂) _ hAcut_m1
  have hA_m (ℓ : Fin L) : MeasurableSet[G m] (A ℓ) := hG_mono (le_max_right m₁ m₂) _ (hA_m2 ℓ)
  have hA₀_lt : P₀.real A_cutᶜ < ε / 128 + ε / 128 := by
    have hsub : A_cutᶜ ⊆ E_cutᶜ ∪ (E_cut ∆ A_cut) := fun ω hω ↦ by
      by_cases hE : ω ∈ E_cut
      · exact Or.inr (Or.inl ⟨hE, hω⟩)
      · exact Or.inl hE
    exact (measureReal_mono hsub).trans_lt
      ((measureReal_union_le _ _).trans_lt (add_lt_add hE_cut_c (hAcut_lt.trans_le hη_le_eps)))
  have hAcut_diff_lt : P₀.real (A_cut \ E_cut) < ε_bad / 2 :=
    (measureReal_mono (show A_cut \ E_cut ⊆ E_cut ∆ A_cut from fun _ h ↦ Or.inr h)).trans_lt
      hAcut_lt
  have hA_bad_tilde : P₀.real (E_cut ∩ ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |vtilde ω - y ℓ|})) < ε_bad / 2 := by
    have hnull : P₀.real {ω | v ω ≠ vtilde ω} = 0 := by
      rw [measureReal_eq_zero_iff]; exact ae_iff.mp hvtilde_ae
    have hsub : E_cut ∩ ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |vtilde ω - y ℓ|}) ⊆
        ({ω | c_lo ≤ v ω ∧ v ω ≤ c_hi} ∩ ⋃ ℓ, (A ℓ ∩ {ω | δ₀ < |v ω - y ℓ|})) ∪
          {ω | v ω ≠ vtilde ω} := by
      intro ω ⟨hE, hU⟩
      by_cases heq : v ω = vtilde ω
      · left; refine ⟨⟨?_, ?_⟩, ?_⟩
        · exact (show c_lo ≤ v ω by rw [heq]; exact hE.1)
        · exact (show v ω ≤ c_hi by rw [heq]; exact hE.2)
        · obtain ⟨ℓ, hAℓ, hlt⟩ := Set.mem_iUnion.mp hU
          exact Set.mem_iUnion.mpr ⟨ℓ, hAℓ, by change δ₀ < |v ω - y ℓ|; rw [heq]; exact hlt⟩
      · exact Or.inr heq
    exact ((measureReal_mono hsub).trans ((measureReal_union_le _ _).trans_eq
      (by rw [hnull, add_zero]))).trans_lt hA_bad
  let d1 : ℝ := 2 * U ^ 3 * K + 1
  let d2 : ℝ := U * ((K_m : ℝ) + 1) + 1
  let d3 : ℝ := (t ^ 2 / (2 * c_lo)) * ((K_m : ℝ) + 1) * (C_T + 1) + 1
  let δ : ℝ := min 1 (min (ε / (32 * d1)) (min (ε / (32 * d2)) (ε / (32 * d3))))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_term1 : 2 * U ^ 3 * δ * K ≤ ε / 32 := by
    have h1 : δ ≤ ε / (32 * d1) := (min_le_right _ _).trans (min_le_left _ _)
    have hne : d1 ≠ 0 := by positivity
    calc 2 * U ^ 3 * δ * K = (2 * U ^ 3 * K) * δ := by ring
      _ ≤ d1 * (ε / (32 * d1)) :=
          mul_le_mul (by dsimp only [d1]; linarith) h1 hδ_pos.le (by positivity)
      _ = ε / 32 := by field_simp
  have hδ_term2 : U * (K_m : ℝ) * δ ≤ ε / 32 := by
    have h1 : δ ≤ ε / (32 * d2) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hne : d2 ≠ 0 := by positivity
    calc U * (K_m : ℝ) * δ ≤ d2 * (ε / (32 * d2)) :=
          mul_le_mul (by dsimp only [d2]; nlinarith [hU_pos]) h1 hδ_pos.le (by positivity)
      _ = ε / 32 := by field_simp
  have hδ_term3 : (t ^ 2 / (2 * c_lo)) * ((K_m : ℝ) * δ ^ 2) ≤ ε / (32 * (C_T + 1)) := by
    have h1 : δ ≤ ε / (32 * d3) :=
      (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    have hsq : δ ^ 2 ≤ δ := by nlinarith [hδ_pos, hδ_le1]
    have hCT1 : (0 : ℝ) < C_T + 1 := by positivity
    have hne : d3 ≠ 0 := by positivity
    have hd3_ge : (t ^ 2 / (2 * c_lo)) * (K_m : ℝ) * (C_T + 1) ≤ d3 := by
      have hk1 : (K_m : ℝ) ≤ (K_m : ℝ) + 1 := by linarith
      calc (t ^ 2 / (2 * c_lo)) * (K_m : ℝ) * (C_T + 1)
          ≤ (t ^ 2 / (2 * c_lo)) * ((K_m : ℝ) + 1) * (C_T + 1) := by gcongr
        _ ≤ d3 := by dsimp only [d3]; linarith
    calc (t ^ 2 / (2 * c_lo)) * ((K_m : ℝ) * δ ^ 2)
        ≤ (t ^ 2 / (2 * c_lo)) * ((K_m : ℝ) * δ) := by gcongr
      _ = ((t ^ 2 / (2 * c_lo)) * (K_m : ℝ) * (C_T + 1) * δ) / (C_T + 1) := by field_simp
      _ ≤ (d3 * (ε / (32 * d3))) / (C_T + 1) := by gcongr
      _ = ε / (32 * (C_T + 1)) := by field_simp
  have hev_Km : ∀ᶠ n in atTop, K_m ≤ k n := (tendsto_atTop.mp hk_tendsto) K_m
  have hev_m : ∀ᶠ n in atTop, m ≤ n := eventually_ge_atTop m
  have hev_max : ∀ᶠ n in atTop, P₀.real {ω | δ ≤ M_abs n ω} < ε_bad / 2 :=
    (hmax_prob δ hδ_pos).eventually (gt_mem_nhds (by positivity))
  have hev_qv : ∀ᶠ n in atTop, P₀.real {ω | δ₀ ≤ |Q n ω - vtilde ω|} < ε_bad / 2 :=
    (hQV_tilde δ₀ hδ₀_pos).eventually (gt_mem_nhds (by positivity))
  have hev_qv1 : ∀ᶠ n in atTop, P₀.real {ω | (1 / 2 : ℝ) ≤ |Q n ω - vtilde ω|} < ε / 256 :=
    (hQV_tilde (1 / 2) (by norm_num)).eventually (gt_mem_nhds (by positivity))
  filter_upwards [hev_Km, hev_m, hev_max, hev_qv, hev_qv1] with n hnKm hnm hn_max hn_qv hn_qv1
  rw [hint_eq n]
  exact norm_integral_exp_div_sqrt_sub_exp_fixed_n hε hc_lo_pos hK_pos hU_pos hCT_nn hR_pos
    hδ₀_pos hδ₀_le_half hδ_pos rfl rfl hCT_sq hR_term hδ₀_term1 hδ₀_term2 (min_le_left _ _)
    (min_le_right _ _) hδ_term1 hδ_term2 hδ_term3 hξ hmax_bdd (hG_le m)
    (fun hj ↦ hG_le_ℱ hnm hj) hvtilde_sm hy_mem hAcut_m hA_m hA_disj hA_univ hA₀_lt
    hAcut_diff_lt hA_bad_tilde hnKm hn_max hn_qv hn_qv1 hE_cut_c

end Helpers

/-- **Nested-filtration random-variance Hall–Heyde characteristic-function convergence**:
if a square-integrable martingale difference array `(ξ, ℱ, k)` on `(Ω₀, P₀)` has nested row
filtrations `ℱ n j ≤ ℱ (n + 1) j`, `max_{j < k n} |ξ n j| →^P 0`, optional quadratic variation
`∑_{j < k n} ξ n j ^ 2 →^P v` with `v > 0` a.e., and `sup_n E[max_{j < k n} ξ n j ^ 2] < ∞`, then
for every `t : ℝ`,
`∫ ω, exp (I * t * ((∑_{j < k n} ξ n j ω) / √(v ω))) ∂P₀ → exp (-t^2 / 2)`. -/
theorem IsMartingaleDiffArray.tendsto_integral_exp_div_sqrt_of_optQuadVar_nested
    {Ω₀ : Type*} {mΩ₀ : MeasurableSpace Ω₀} {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀]
    {ξ : ℕ → ℕ → Ω₀ → ℝ} {ℱ : ℕ → Filtration ℕ mΩ₀} {k : ℕ → ℕ} {v : Ω₀ → ℝ}
    (hξ : IsMartingaleDiffArray ξ ℱ k (fun _ ↦ P₀))
    (hℱ_nest : ∀ n j, ℱ n j ≤ ℱ (n + 1) j)
    (hmax_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ (Finset.range (k n)).fold max (0 : ℝ)
        (fun j ↦ |ξ n j ω|)}) atTop (𝓝 0))
    (hQV_prob : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P₀.real {ω | ε ≤ |(∑ j ∈ Finset.range (k n), ξ n j ω ^ 2) - v ω|})
        atTop (𝓝 0))
    (hv_pos : ∀ᵐ ω ∂P₀, 0 < v ω)
    (hmax_bdd : ∃ B : ℝ, ∀ n,
      ∫ ω, (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ξ n j ω ^ 2) ∂P₀ ≤ B)
    (t : ℝ) :
    Tendsto (fun n ↦ ∫ ω, Complex.exp (Complex.I * t *
        ((∑ j ∈ Finset.range (k n), ξ n j ω) / √(v ω))) ∂P₀)
      atTop (𝓝 (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
  obtain ⟨B, hB⟩ := hmax_bdd
  have hB_nn : 0 ≤ B := (integral_nonneg fun _ ↦ fold_max_zero_nonneg _ _).trans (hB 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  simpa only [dist_eq_norm] using
    norm_integral_exp_div_sqrt_sub_exp_lt hε hB_nn hξ hℱ_nest hmax_prob hQV_prob hv_pos hB

end ProbabilityTheory

end

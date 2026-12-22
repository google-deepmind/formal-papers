module

public import PaperLib.Statistics.Asymptotic.UStatisticDecoupling
public import PaperLib.Statistics.Asymptotic.UStatisticLaw
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.EReal.BigOperators
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-!
# Decoupled Multi-Sample Laplace Inequality and $U$-Statistic Cumulant Bounds

This module establishes the inductive multi-sample Hölder–Jensen Laplace inequality over
row-product probability spaces and combines it with de la Peña's convex decoupling inequality to
bound the scaled cumulant-generating function of an order-$k$ $U$-statistic in terms of a
single-block exponential moment (Liu and Wu, *Stochastic Process. Appl.* 130 (2020), 633–651):

1. **General decoupled multi-sample exponential-moment and Laplace bounds**: for $1 \le k \le n$,
   independent coordinate rows $(X^r_i)_{0 \le r < k,\, 0 \le i < n}$ with marginals $\mu_{i, r}$,
   and measurable functions $\Phi_e : (\mathrm{Fin}\,k \to S) \to \mathbb{R}$ indexed by
   $e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n$, the normalized exponential moment of
   $\sum_e \Phi_e(r \mapsto X^r_{e(r)})$ is bounded in both multiplicative
   $\mathbb{R}_{\ge 0\infty}$ and logarithmic $\mathrm{EReal}$ forms by products/sums of
   single-block exponential moments at scale $(n - k + 1)^{-1}$.
2. **$U$-statistic cumulant-generating function bounds**: for $2 \le k \le n$, any probability
   measure $\alpha$ on $S$, any measurable kernel $W \in L^1(\alpha^{\otimes k})$ (without
   assuming symmetry), and $\lambda > 0$, kernel symmetrization, de la Peña decoupling, the
   multi-sample Laplace inequality, and $L^p$ monotonicity yield
   $n^{-1} \log \int \exp(\lambda n U_n(W))\,\mathrm{d}\alpha^{\otimes n} \le
   k^{-1} \log \int \exp(k C_k \lambda |W|)\,\mathrm{d}\alpha^{\otimes k}$.
3. **Gaussian pair-kernel witness**: on $S = \mathbb{R}$ with $\alpha = \mathcal{N}(0, 1)$,
   $k = 2$, and unbounded kernel $W(y) = y_0 + y_1$, the scaled cumulant-generating function
   equals $2\lambda^2 > 0$ identically for all $n \ge 2$ while the upper bound is strictly
   finite.

## Main declarations

- `ProbabilityTheory.lintegral_exp_decoupled_le_prod_rpow`,
  `ProbabilityTheory.lintegral_exp_decoupled_le_prod_marginal_rpow`,
  `ProbabilityTheory.ereal_log_lintegral_exp_decoupled_le_sum`,
  `ProbabilityTheory.ereal_log_lintegral_exp_decoupled_le_sum_marginal`,
  `ProbabilityTheory.lintegral_exp_decoupled_le_prod_rpow_of_iIndepFun`,
  `ProbabilityTheory.ereal_log_lintegral_exp_decoupled_le_sum_of_iIndepFun`: multi-sample
  decoupled exponential-moment and Laplace bounds.
- `ProbabilityTheory.lintegral_exp_abs_symmetrizeKernel_le`,
  `ProbabilityTheory.lintegral_exp_abs_orderedUStatistic_rpow_le`,
  `ProbabilityTheory.lintegral_exp_orderedUStatistic_rpow_le`,
  `ProbabilityTheory.ereal_inv_mul_log_lintegral_exp_abs_orderedUStatistic_le`,
  `ProbabilityTheory.ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le`,
  `ProbabilityTheory.ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le_of_iIndepFun`:
  desymmetrization and $U$-statistic cumulant-generating function bounds.
- `ProbabilityTheory.orderedUStatistic_finTwo_add`,
  `ProbabilityTheory.ereal_inv_mul_log_lintegral_exp_orderedUStatistic_finTwo_add_gaussianReal`,
  `ProbabilityTheory.ereal_inv_mul_log_lintegral_exp_finTwo_add_gaussianReal_lt_top`,
  `ProbabilityTheory.gaussian_pair_laplace_witness`: concrete Gaussian pair-kernel identities and
  finiteness witness.

## References

* Wei Liu, Liming Wu, *Large deviations for empirical measures of mean field Gibbs measures*,
  arXiv:1804.02071 (2018) (source licensed under CC0 1.0).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace ProbabilityTheory

/-! ### 1. Multi-Sample Decoupled Exponential-Moment and Laplace Bounds -/

section DecoupledLaplace

private lemma card_emb_fin_zero (n : ℕ) : Fintype.card (Fin 0 ↪ Fin n) = 1 := by
  let _ : Unique (Fin 0 ↪ Fin n) :=
    { default := ⟨Fin.elim0, fun r ↦ Fin.elim0 r⟩
      uniq := fun e ↦ by ext r; exact Fin.elim0 r }
  exact Fintype.card_unique

private def embFinOneEquiv (n : ℕ) : Fin n ≃ (Fin 1 ↪ Fin n) where
  toFun i := ⟨fun _ ↦ i, fun a b _ ↦ Subsingleton.elim a b⟩
  invFun e := e 0
  left_inv _ := rfl
  right_inv e := by ext r; fin_cases r; rfl

private lemma card_emb_fin_one (n : ℕ) : Fintype.card (Fin 1 ↪ Fin n) = n := by
  rw [← Fintype.card_congr (embFinOneEquiv n), Fintype.card_fin]

private def snocEmb {m n : ℕ} (f : Fin m ↪ Fin n) (i : Fin n)
    (hi : i ∈ (Finset.univ.image f)ᶜ) : Fin (m + 1) ↪ Fin n where
  toFun := Fin.snoc (α := fun _ ↦ Fin n) f i
  inj' a b hab := by
    have hne : ∀ r : Fin m, f r ≠ i := by
      intro r hr
      exact Finset.mem_compl.mp hi (Finset.mem_image.mpr ⟨r, Finset.mem_univ r, hr⟩)
    induction a using Fin.lastCases with
    | last =>
      induction b using Fin.lastCases with
      | last => rfl
      | cast r₂ =>
        rw [Fin.snoc_last, Fin.snoc_castSucc] at hab
        exact (hne r₂ hab.symm).elim
    | cast r₁ =>
      induction b using Fin.lastCases with
      | last =>
        rw [Fin.snoc_castSucc, Fin.snoc_last] at hab
        exact (hne r₁ hab).elim
      | cast r₂ =>
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hab
        exact congrArg Fin.castSucc (f.injective hab)

private def initEmb {m n : ℕ} (e : Fin (m + 1) ↪ Fin n) : Fin m ↪ Fin n where
  toFun r := e r.castSucc
  inj' _ _ h := Fin.castSucc_inj.mp (e.injective h)

private lemma last_mem_compl_image_initEmb {m n : ℕ} (e : Fin (m + 1) ↪ Fin n) :
    e (Fin.last m) ∈ (Finset.univ.image (initEmb e))ᶜ := by
  rw [Finset.mem_compl, Finset.mem_image]
  rintro ⟨r, -, hr⟩
  exact Fin.castSucc_ne_last r (e.injective hr)

private def snocEmbEquiv (m n : ℕ) :
    ((f : Fin m ↪ Fin n) × ↥((Finset.univ.image f)ᶜ)) ≃ (Fin (m + 1) ↪ Fin n) where
  toFun p := snocEmb p.1 p.2.val p.2.property
  invFun e := ⟨initEmb e, ⟨e (Fin.last m), last_mem_compl_image_initEmb e⟩⟩
  left_inv p := by
    rcases p with ⟨f, ⟨i, hi⟩⟩
    have hf : initEmb (snocEmb f i hi) = f := by
      ext r
      exact congrArg Fin.val (Fin.snoc_castSucc (α := fun _ ↦ Fin n) i (⇑f) r)
    refine Sigma.ext hf ?_
    refine (Subtype.heq_iff_coe_eq (fun _ ↦ by simp [hf])).mpr ?_
    exact Fin.snoc_last (α := fun _ ↦ Fin n) i (⇑f)
  right_inv e := by
    ext r
    induction r using Fin.lastCases with
    | last =>
      exact congrArg Fin.val (Fin.snoc_last (α := fun _ ↦ Fin n) (e (Fin.last m)) (⇑(initEmb e)))
    | cast s =>
      exact congrArg Fin.val
        (Fin.snoc_castSucc (α := fun _ ↦ Fin n) (e (Fin.last m)) (⇑(initEmb e)) s)

private lemma card_compl_image_emb {m n : ℕ} (f : Fin m ↪ Fin n) :
    ((Finset.univ.image f)ᶜ : Finset (Fin n)).card = n - m := by
  rw [Finset.card_compl, Fintype.card_fin, Finset.card_image_of_injective _ f.injective,
    Finset.card_univ, Fintype.card_fin]

private lemma card_emb_succ (m n : ℕ) :
    Fintype.card (Fin (m + 1) ↪ Fin n) = Fintype.card (Fin m ↪ Fin n) * (n - m) := by
  rw [← Fintype.card_congr (snocEmbEquiv m n), Fintype.card_sigma]
  simp_rw [Fintype.card_coe, card_compl_image_emb, Finset.sum_const, Finset.card_univ,
    smul_eq_mul]

private lemma lintegral_prod_coord_eq_prod {ι : Type*} [Fintype ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)] (ν : ∀ i, Measure (X i))
    [∀ i, IsProbabilityMeasure (ν i)] (s : Finset ι) {g : ∀ i, X i → ℝ≥0∞}
    (hg : ∀ i ∈ s, Measurable (g i)) :
    ∫⁻ x : ∀ i, X i, ∏ i ∈ s, g i (x i) ∂(Measure.pi ν) =
      ∏ i ∈ s, ∫⁻ t : X i, g i t ∂(ν i) := by
  classical
  let h : ∀ i, X i → ℝ≥0∞ := fun i t ↦ if i ∈ s then g i t else 1
  have hh_meas : ∀ i, Measurable (h i) := fun i ↦ by
    by_cases hi : i ∈ s
    · simpa [h, hi] using hg i hi
    · simp [h, hi]
  let G : ι → (∀ j, X j) → ℝ≥0∞ := fun i x ↦ h i (x i)
  have hG_ind : iIndepFun G (Measure.pi ν) :=
    (iIndepFun_pi (μ := ν) fun _ ↦ aemeasurable_id).comp h hh_meas
  have hG_meas : ∀ i, Measurable (G i) := fun i ↦ (hh_meas i).comp (measurable_pi_apply i)
  have hprod : ∀ x : ∀ i, X i, (∏ i ∈ s, g i (x i)) = ∏ i ∈ s, G i x :=
    fun x ↦ Finset.prod_congr rfl fun i hi ↦ by simp [G, h, hi]
  simp_rw [hprod]
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun s G hG_ind hG_meas]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have heval : ∫⁻ x : ∀ j, X j, g i (x i) ∂(Measure.pi ν) = ∫⁻ t : X i, g i t ∂(ν i) :=
    (measurePreserving_eval ν i).lintegral_comp (hg i hi)
  simpa [G, h, hi] using heval

private lemma measurePreserving_proj_emb {k n : ℕ} {S : Type*} [MeasurableSpace S]
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    (e : Fin k ↪ Fin n) :
    MeasurePreserving (fun (y : Fin k → Fin n → S) (r : Fin k) ↦ y r (e r))
      (Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r)
      (Measure.pi fun r : Fin k ↦ μ (e r) r) := by
  have hm : Measurable (fun (y : Fin k → Fin n → S) (r : Fin k) ↦ y r (e r)) :=
    measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply (e r)).comp (measurable_pi_apply r)
  refine ⟨hm, (Measure.pi_eq fun s hs ↦ ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  have hpre : (fun (y : Fin k → Fin n → S) (r : Fin k) ↦ y r (e r)) ⁻¹' Set.univ.pi s =
      Set.univ.pi fun r : Fin k ↦ (fun x : Fin n → S ↦ x (e r)) ⁻¹' s r := by
    ext y; simp
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hmp := measurePreserving_eval (fun i : Fin n ↦ μ i r) (e r)
  rw [← hmp.map_eq, Measure.map_apply hmp.measurable (hs r)]

private lemma ofReal_exp_mul_eq_rpow {w t : ℝ} (hw : 0 ≤ w) :
    ENNReal.ofReal (Real.exp (w * t)) = ENNReal.ofReal (Real.exp t) ^ w := by
  rw [mul_comm, Real.exp_mul, ENNReal.ofReal_rpow_of_nonneg (Real.exp_nonneg t) hw]

private lemma inner_holder_jensen_step {m n : ℕ} (hmn : m + 1 ≤ n)
    {S : Type*} [MeasurableSpace S]
    (μ : Fin n → Fin (m + 1) → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    (Φ : (Fin (m + 1) ↪ Fin n) → (Fin (m + 1) → S) → ℝ) (hΦ : ∀ e, Measurable (Φ e))
    (f : Fin m ↪ Fin n) (y_last : Fin n → S) :
    let d : ℕ := n - m
    let ν_init : Measure (Fin m → Fin n → S) :=
      Measure.pi fun r : Fin m ↦ Measure.pi fun i : Fin n ↦ μ i r.castSucc
    let s_f : Finset (Fin n) := (Finset.univ.image f)ᶜ
    (∫⁻ y_init : Fin m → Fin n → S, ENNReal.ofReal (Real.exp (((d + 1 : ℕ) : ℝ)⁻¹ *
        ((d : ℝ)⁻¹ * ∑ i ∈ s_f.attach, Φ (snocEmb f i.val i.property)
          (Fin.snoc (fun r ↦ y_init r (f r)) (y_last i.val))))) ∂ν_init) ^ ((d + 1 : ℕ) : ℝ) ≤
      ∏ i ∈ s_f.attach, ∫⁻ y_init : Fin m → Fin n → S,
        ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ * Φ (snocEmb f i.val i.property)
          (Fin.snoc (fun r ↦ y_init r (f r)) (y_last i.val)))) ∂ν_init := by
  intro d ν_init s_f
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd1_pos : 0 < ((d + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw_nn : 0 ≤ (d : ℝ)⁻¹ := inv_nonneg.mpr hd_pos.le
  let h : {i // i ∈ s_f} → (Fin m → Fin n → S) → ℝ≥0∞ := fun i y_init ↦
    ENNReal.ofReal (Real.exp (((d + 1 : ℕ) : ℝ)⁻¹ *
      Φ (snocEmb f i.val i.property) (Fin.snoc (fun r ↦ y_init r (f r)) (y_last i.val))))
  have hh_meas : ∀ i ∈ s_f.attach, AEMeasurable (h i) ν_init := by
    intro i _
    refine (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((hΦ _).comp (measurable_pi_iff.mpr fun r ↦ ?_))))).aemeasurable
    induction r using Fin.lastCases with
    | last => simp
    | cast q =>
      simp only [Fin.snoc_castSucc]
      exact (measurable_pi_apply (f q)).comp (measurable_pi_apply q)
  have hrew : ∀ y_init : Fin m → Fin n → S,
      ENNReal.ofReal (Real.exp (((d + 1 : ℕ) : ℝ)⁻¹ * ((d : ℝ)⁻¹ * ∑ i ∈ s_f.attach,
        Φ (snocEmb f i.val i.property) (Fin.snoc (fun r ↦ y_init r (f r)) (y_last i.val))))) =
      ∏ i ∈ s_f.attach, h i y_init ^ (d : ℝ)⁻¹ := by
    intro y_init
    have hsum : ((d + 1 : ℕ) : ℝ)⁻¹ * ((d : ℝ)⁻¹ * ∑ i ∈ s_f.attach,
        Φ (snocEmb f i.val i.property) (Fin.snoc (fun r ↦ y_init r (f r)) (y_last i.val))) =
        ∑ i ∈ s_f.attach, (d : ℝ)⁻¹ * (((d + 1 : ℕ) : ℝ)⁻¹ *
          Φ (snocEmb f i.val i.property) (Fin.snoc (fun r ↦ y_init r (f r)) (y_last i.val))) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
    exact Finset.prod_congr rfl fun i _ ↦ ofReal_exp_mul_eq_rpow hw_nn
  have hsum_w : ∑ _i ∈ s_f.attach, (d : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_attach, card_compl_image_emb, nsmul_eq_mul,
      mul_inv_cancel₀ hd_pos.ne']
  have hholder : ∫⁻ y_init, ∏ i ∈ s_f.attach, h i y_init ^ (d : ℝ)⁻¹ ∂ν_init ≤
      ∏ i ∈ s_f.attach, (∫⁻ y_init, h i y_init ∂ν_init) ^ (d : ℝ)⁻¹ :=
    ENNReal.lintegral_prod_norm_pow_le s_f.attach hh_meas hsum_w fun _ _ ↦ hw_nn
  simp_rw [hrew]
  calc (∫⁻ y_init, ∏ i ∈ s_f.attach, h i y_init ^ (d : ℝ)⁻¹ ∂ν_init) ^ ((d + 1 : ℕ) : ℝ)
      ≤ (∏ i ∈ s_f.attach, (∫⁻ y_init, h i y_init ∂ν_init) ^ (d : ℝ)⁻¹) ^ ((d + 1 : ℕ) : ℝ) :=
        ENNReal.rpow_le_rpow hholder hd1_pos.le
    _ = ∏ i ∈ s_f.attach, (∫⁻ y_init, h i y_init ∂ν_init) ^ (((d + 1 : ℕ) : ℝ) / (d : ℝ)) := by
        rw [← ENNReal.prod_rpow_of_nonneg hd1_pos.le]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [← ENNReal.rpow_mul, inv_mul_eq_div]
    _ ≤ ∏ i ∈ s_f.attach, ∫⁻ y_init,
          ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ * Φ (snocEmb f i.val i.property)
            (Fin.snoc (fun r ↦ y_init r (f r)) (y_last i.val)))) ∂ν_init := by
        refine Finset.prod_le_prod fun i _ ↦ ?_
        have hr1 : 1 ≤ ((d + 1 : ℕ) : ℝ) / (d : ℝ) := by
          rw [one_le_div hd_pos]; exact_mod_cast Nat.le_succ d
        have hj := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul (μ := ν_init)
          (u := h i) hr1
        rw [measure_univ, ENNReal.one_rpow, one_mul] at hj
        refine hj.trans_eq (lintegral_congr fun y_init ↦ ?_)
        dsimp only [h]
        rw [← ofReal_exp_mul_eq_rpow (le_trans zero_le_one hr1)]
        congr 2
        field_simp [hd_pos.ne', hd1_pos.ne']

/-- **General Decoupled Multi-Sample Exponential-Moment Bound (Joint-Space Form)**.
For $1 \le k \le n$, independent coordinate rows $(X^r_i)$ with probability marginals
$\mu_{i, r}$, and measurable kernels $\Phi_e : (\mathrm{Fin}\,k \to S) \to \mathbb{R}$, the
normalized exponential moment of $\sum_{e : \mathrm{Fin}\,k \hookrightarrow \mathrm{Fin}\,n}
\Phi_e$ is bounded by the geometric-power product of single-block exponential moments at scale
$(n - k + 1)^{-1}$. -/
theorem lintegral_exp_decoupled_le_prod_rpow {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S]
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    {Φ : (Fin k ↪ Fin n) → (Fin k → S) → ℝ} (hΦ : ∀ e, Measurable (Φ e)) :
    ∫⁻ y : Fin k → Fin n → S,
        ENNReal.ofReal (Real.exp (((Fintype.card (Fin k ↪ Fin n) : ℝ))⁻¹ *
          ∑ e : Fin k ↪ Fin n, Φ e (fun r ↦ y r (e r))))
        ∂(Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r) ≤
      ∏ e : Fin k ↪ Fin n,
        (∫⁻ y : Fin k → Fin n → S,
          ENNReal.ofReal (Real.exp (((n - k + 1 : ℕ) : ℝ)⁻¹ * Φ e (fun r ↦ y r (e r))))
          ∂(Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r)) ^
          (((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ))⁻¹) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk1
  induction m generalizing n with
  | zero =>
    have hn1 : n - 1 + 1 = n := by omega
    simp_rw [Nat.zero_add, Nat.sub_self, card_emb_fin_zero, card_emb_fin_one, hn1,
      Nat.cast_one, inv_one, ENNReal.rpow_one]
    let e₀ : (Fin 1 → Fin n → S) ≃ᵐ (Fin n → S) := MeasurableEquiv.funUnique (Fin 1) (Fin n → S)
    have hmp₀ : MeasurePreserving e₀
        (Measure.pi fun _ : Fin 1 ↦ Measure.pi fun i : Fin n ↦ μ i 0)
        (Measure.pi fun i : Fin n ↦ μ i 0) :=
      measurePreserving_funUnique (Measure.pi fun i : Fin n ↦ μ i 0) (Fin 1)
    have hpi₀ : (Measure.pi fun r : Fin 1 ↦ Measure.pi fun i : Fin n ↦ μ i r) =
        Measure.pi fun _ : Fin 1 ↦ Measure.pi fun i : Fin n ↦ μ i 0 := by
      congr 1; funext r; fin_cases r; rfl
    let g : Fin n → S → ℝ≥0∞ := fun i s ↦
      ENNReal.ofReal (Real.exp ((n : ℝ)⁻¹ * Φ (embFinOneEquiv n i) (fun _ ↦ s)))
    have hg_meas : ∀ i ∈ (Finset.univ : Finset (Fin n)), Measurable (g i) := fun i _ ↦
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul ((hΦ _).comp (measurable_pi_iff.mpr fun _ ↦ measurable_id))))
    have hlhs : ∫⁻ y : Fin 1 → Fin n → S,
        ENNReal.ofReal (Real.exp ((n : ℝ)⁻¹ * ∑ e : Fin 1 ↪ Fin n, Φ e (fun r ↦ y r (e r))))
        ∂(Measure.pi fun r : Fin 1 ↦ Measure.pi fun i : Fin n ↦ μ i r) =
        ∫⁻ x : Fin n → S, ∏ i ∈ Finset.univ, g i (x i) ∂(Measure.pi fun i : Fin n ↦ μ i 0) := by
      rw [hpi₀]
      have hf_prod : Measurable (fun x : Fin n → S ↦ ∏ i ∈ Finset.univ, g i (x i)) :=
        Finset.measurable_prod Finset.univ fun i hi ↦ (hg_meas i hi).comp (measurable_pi_apply i)
      rw [← hmp₀.lintegral_comp hf_prod]
      refine lintegral_congr fun y ↦ ?_
      rw [← (embFinOneEquiv n).sum_comp, Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have harg : (fun r : Fin 1 ↦ y r (embFinOneEquiv n i r)) = fun _ ↦ y 0 i := by
        ext r; fin_cases r; rfl
      simp [g, e₀, harg]
    rw [hlhs, lintegral_prod_coord_eq_prod (fun i ↦ μ i 0) Finset.univ hg_meas,
      ← (embFinOneEquiv n).prod_comp]
    refine le_of_eq (Finset.prod_congr rfl fun i _ ↦ ?_)
    have hmp_e := measurePreserving_proj_emb μ (embFinOneEquiv n i)
    have hmp_u : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) S)
        (Measure.pi fun _ : Fin 1 ↦ μ i 0) (μ i 0) :=
      measurePreserving_funUnique (μ i 0) (Fin 1)
    have hpi_u : (Measure.pi fun r : Fin (0 + 1) ↦ μ (embFinOneEquiv n i r) r) =
        Measure.pi fun _ : Fin 1 ↦ μ i 0 := by
      congr 1; funext r; fin_cases r; rfl
    have hmeas_psi : Measurable (fun u : Fin (0 + 1) → S ↦
        ENNReal.ofReal (Real.exp ((n : ℝ)⁻¹ * Φ (embFinOneEquiv n i) u))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (hΦ _)))
    have hlhs_e : ∫⁻ u : Fin (0 + 1) → S,
          ENNReal.ofReal (Real.exp ((n : ℝ)⁻¹ * Φ (embFinOneEquiv n i) u))
          ∂(Measure.pi fun r : Fin (0 + 1) ↦ μ (embFinOneEquiv n i r) r) =
        ∫⁻ y : Fin (0 + 1) → Fin n → S,
          ENNReal.ofReal (Real.exp ((n : ℝ)⁻¹ *
            Φ (embFinOneEquiv n i) (fun r ↦ y r (embFinOneEquiv n i r))))
          ∂(Measure.pi fun r : Fin (0 + 1) ↦ Measure.pi fun i : Fin n ↦ μ i r) :=
      (hmp_e.lintegral_comp hmeas_psi).symm
    rw [← hlhs_e, hpi_u]
    have hmeas_g : Measurable (fun s : S ↦ g i s) := hg_meas i (Finset.mem_univ i)
    have hu : (∫⁻ t : S, g i t ∂μ i 0) =
        ∫⁻ u : Fin (0 + 1) → S, g i (u 0) ∂(Measure.pi fun _ : Fin 1 ↦ μ i 0) :=
      (hmp_u.lintegral_comp hmeas_g).symm
    refine Eq.trans hu (lintegral_congr fun u ↦ ?_)
    have hu_eq : (fun _ : Fin 1 ↦ u 0) = u := by ext r; fin_cases r; rfl
    simp [g, hu_eq]
  | succ m ih =>
    let k' : ℕ := m + 1
    have hk'1 : 1 ≤ k' := Nat.succ_le_succ (Nat.zero_le m)
    have hk'n : k' ≤ n := by omega
    have hsub : n - (k' + 1) + 1 = n - k' := by omega
    let d : ℕ := n - k'
    have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
    let ν : Fin (k' + 1) → Measure (Fin n → S) := fun r ↦ Measure.pi fun i : Fin n ↦ μ i r
    let ν_init : Measure (Fin k' → Fin n → S) :=
      Measure.pi fun r : Fin k' ↦ Measure.pi fun i : Fin n ↦ μ i r.castSucc
    let ν_last : Measure (Fin n → S) := Measure.pi fun i : Fin n ↦ μ i (Fin.last k')
    let e_split :=
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k' + 1) ↦ Fin n → S) (Fin.last k')).symm
    have hmp_split : MeasurePreserving e_split (ν_last.prod ν_init) (Measure.pi ν) := by
      have hsucc : (fun j : Fin k' ↦ ν ((Fin.last k').succAbove j)) =
          fun r : Fin k' ↦ Measure.pi fun i : Fin n ↦ μ i r.castSucc := by
        funext r
        rw [Fin.succAbove_last]
      have hbase := (measurePreserving_piFinSuccAbove ν (Fin.last k')).symm
      rwa [show (ν (Fin.last k')).prod
          (Measure.pi fun j : Fin k' ↦ ν ((Fin.last k').succAbove j)) =
        ν_last.prod ν_init by rw [hsucc]] at hbase
    have he_split_snoc : ∀ (y_last : Fin n → S) (y_init : Fin k' → Fin n → S)
        (f : Fin k' ↪ Fin n) (i : Fin n) (hi : i ∈ (Finset.univ.image f)ᶜ),
        (fun r : Fin (k' + 1) ↦ e_split (y_last, y_init) r (snocEmb f i hi r)) =
          Fin.snoc (fun r ↦ y_init r (f r)) (y_last i) := by
      intro y_last y_init f i hi
      ext r
      induction r using Fin.lastCases with
      | last =>
        have hlast : e_split (y_last, y_init) (Fin.last k') = y_last := by
          simp [e_split]
        change e_split (y_last, y_init) (Fin.last k')
            (Fin.snoc (α := fun _ ↦ Fin n) (⇑f) i (Fin.last k')) =
          Fin.snoc (α := fun _ ↦ S) (fun r ↦ y_init r (f r)) (y_last i) (Fin.last k')
        rw [hlast, Fin.snoc_last, Fin.snoc_last]
      | cast q =>
        have h1 : e_split (y_last, y_init) q.castSucc = y_init q := by
          have h0 := Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin n → S)
            (Fin.last k') y_last y_init q
          rw [Fin.succAbove_last] at h0
          exact h0
        change e_split (y_last, y_init) q.castSucc
            (Fin.snoc (α := fun _ ↦ Fin n) (⇑f) i q.castSucc) =
          Fin.snoc (α := fun _ ↦ S) (fun r ↦ y_init r (f r)) (y_last i) q.castSucc
        rw [h1, Fin.snoc_castSucc, Fin.snoc_castSucc]
    let Φ_tilde : (Fin n → S) → (Fin k' ↪ Fin n) → (Fin k' → S) → ℝ :=
      fun y_last f u ↦ (d : ℝ)⁻¹ * ∑ i ∈ ((Finset.univ.image f)ᶜ : Finset (Fin n)).attach,
        Φ (snocEmb f i.val i.property) (Fin.snoc u (y_last i.val))
    have hΦ_tilde_meas : ∀ y_last f, Measurable (Φ_tilde y_last f) := by
      intro y_last f
      refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ (hΦ _).comp ?_)
      refine measurable_pi_iff.mpr fun r ↦ ?_
      induction r using Fin.lastCases with
      | last => simp
      | cast q => simpa using measurable_pi_apply q
    have hcard_k : ((Fintype.card (Fin (k' + 1) ↪ Fin n) : ℝ))⁻¹ =
        ((Fintype.card (Fin k' ↪ Fin n) : ℝ))⁻¹ * (d : ℝ)⁻¹ := by
      rw [card_emb_succ k' n, Nat.cast_mul, mul_inv]
    have hcard_prev : ((Fintype.card (Fin (k' - 1) ↪ Fin n) : ℝ))⁻¹ =
        ((d + 1 : ℕ) : ℝ) * ((Fintype.card (Fin k' ↪ Fin n) : ℝ))⁻¹ := by
      have h1 : Fintype.card (Fin k' ↪ Fin n) = Fintype.card (Fin m ↪ Fin n) * (d + 1) := by
        simpa [k', d, show n - m = n - (m + 1) + 1 by omega] using card_emb_succ m n
      have hpos : (Fintype.card (Fin m ↪ Fin n) : ℝ) ≠ 0 := by
        have : Nonempty (Fin m ↪ Fin n) :=
          ⟨⟨Fin.castLE (by omega), Fin.castLE_injective _⟩⟩
        exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have hd1_ne : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [k', Nat.add_sub_cancel]
      rw [h1, Nat.cast_mul]
      field_simp [hpos, hd1_ne]
    let w : ℝ := ((Fintype.card (Fin k' ↪ Fin n) : ℝ))⁻¹
    have hw_nn : 0 ≤ w := inv_nonneg.mpr (Nat.cast_nonneg _)
    have hcard_pos : (Fintype.card (Fin k' ↪ Fin n) : ℝ) ≠ 0 := by
      have : Nonempty (Fin k' ↪ Fin n) := ⟨⟨Fin.castLE hk'n, Fin.castLE_injective _⟩⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hw_sum : ∑ _f ∈ (Finset.univ : Finset (Fin k' ↪ Fin n)), w = 1 := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos]
    let G : (Fin k' ↪ Fin n) → (Fin n → S) → ℝ≥0∞ := fun f y_last ↦
      ∫⁻ y_init : Fin k' → Fin n → S,
        ENNReal.ofReal (Real.exp (((d + 1 : ℕ) : ℝ)⁻¹ *
          Φ_tilde y_last f (fun r ↦ y_init r (f r)))) ∂ν_init
    have hG_meas : ∀ f, Measurable (G f) := by
      intro f
      refine Measurable.lintegral_prod_right ?_
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (hΦ _).comp ?_))))
      refine measurable_pi_iff.mpr fun r ↦ ?_
      induction r using Fin.lastCases with
      | last =>
        simp only [Fin.snoc_last]
        exact (measurable_pi_apply i.val).comp measurable_fst
      | cast q =>
        simp only [Fin.snoc_castSucc]
        exact ((measurable_pi_apply (f q)).comp
          (measurable_pi_apply (X := fun _ : Fin k' ↦ Fin n → S) q)).comp measurable_snd
    have hlhs_meas : Measurable (fun y : Fin (k' + 1) → Fin n → S ↦
        ENNReal.ofReal (Real.exp (((Fintype.card (Fin (k' + 1) ↪ Fin n) : ℝ))⁻¹ *
          ∑ e : Fin (k' + 1) ↪ Fin n, Φ e (fun r ↦ y r (e r))))) := by
      refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        (measurable_const.mul (Finset.measurable_sum _ fun e _ ↦ (hΦ e).comp ?_)))
      exact measurable_pi_iff.mpr fun r ↦ (measurable_pi_apply (e r)).comp (measurable_pi_apply r)
    have hlhs_split : ∫⁻ y : Fin (k' + 1) → Fin n → S,
        ENNReal.ofReal (Real.exp (((Fintype.card (Fin (k' + 1) ↪ Fin n) : ℝ))⁻¹ *
          ∑ e : Fin (k' + 1) ↪ Fin n, Φ e (fun r ↦ y r (e r)))) ∂(Measure.pi ν) =
        ∫⁻ y_last : Fin n → S, (∫⁻ y_init : Fin k' → Fin n → S,
          ENNReal.ofReal (Real.exp (w * ∑ f : Fin k' ↪ Fin n,
            Φ_tilde y_last f (fun r ↦ y_init r (f r)))) ∂ν_init) ∂ν_last := by
      rw [← hmp_split.lintegral_comp hlhs_meas,
        lintegral_prod (fun z ↦ ENNReal.ofReal (Real.exp
          (((Fintype.card (Fin (k' + 1) ↪ Fin n) : ℝ))⁻¹ *
            ∑ e : Fin (k' + 1) ↪ Fin n, Φ e (fun r ↦ e_split z r (e r)))))
          (hlhs_meas.comp e_split.measurable).aemeasurable]
      refine lintegral_congr fun y_last ↦ lintegral_congr fun y_init ↦ ?_
      congr 2
      rw [hcard_k, ← (snocEmbEquiv k' n).sum_comp, Fintype.sum_sigma]
      have hsnoc_eq : ∀ f : Fin k' ↪ Fin n, ∀ i : ↥((Finset.univ.image f)ᶜ),
          Φ (snocEmbEquiv k' n ⟨f, i⟩)
            (fun r ↦ e_split (y_last, y_init) r (snocEmbEquiv k' n ⟨f, i⟩ r)) =
          Φ (snocEmb f i.val i.property) (Fin.snoc (fun r ↦ y_init r (f r)) (y_last i.val)) :=
        fun f i ↦ congrArg (Φ (snocEmb f i.val i.property))
            (he_split_snoc y_last y_init f i.val i.property)
      simp_rw [hsnoc_eq]
      rw [mul_assoc, Finset.mul_sum]
      change (Fintype.card (Fin k' ↪ Fin n) : ℝ)⁻¹ * ∑ f : Fin k' ↪ Fin n, _ =
        w * ∑ f : Fin k' ↪ Fin n, Φ_tilde y_last f (fun r ↦ y_init r (f r))
      refine congrArg (w * ·) (Finset.sum_congr rfl fun f _ ↦ ?_)
      dsimp only [Φ_tilde]
      rw [Finset.univ_eq_attach]
    have hih_step : ∀ y_last : Fin n → S,
        ∫⁻ y_init : Fin k' → Fin n → S,
          ENNReal.ofReal (Real.exp (w * ∑ f : Fin k' ↪ Fin n,
            Φ_tilde y_last f (fun r ↦ y_init r (f r)))) ∂ν_init ≤
          ∏ f : Fin k' ↪ Fin n, (G f y_last ^ ((d + 1 : ℕ) : ℝ)) ^ w := by
      intro y_last
      have h0 := ih hk'1 hk'n (fun i (r : Fin k') ↦ μ i r.castSucc) (hΦ_tilde_meas y_last)
      refine h0.trans_eq ?_
      refine Finset.prod_congr rfl fun f _ ↦ ?_
      change G f y_last ^ _ = (G f y_last ^ ((d + 1 : ℕ) : ℝ)) ^ w
      rw [hcard_prev, ← ENNReal.rpow_mul]
    rw [hlhs_split]
    calc ∫⁻ y_last, (∫⁻ y_init, ENNReal.ofReal (Real.exp (w * ∑ f : Fin k' ↪ Fin n,
            Φ_tilde y_last f (fun r ↦ y_init r (f r)))) ∂ν_init) ∂ν_last
        ≤ ∫⁻ y_last, ∏ f ∈ Finset.univ, (G f y_last ^ ((d + 1 : ℕ) : ℝ)) ^ w ∂ν_last :=
          lintegral_mono hih_step
      _ ≤ ∏ f ∈ Finset.univ, (∫⁻ y_last, G f y_last ^ ((d + 1 : ℕ) : ℝ) ∂ν_last) ^ w :=
          ENNReal.lintegral_prod_norm_pow_le Finset.univ
            (fun f _ ↦ ((hG_meas f).pow_const _).aemeasurable) hw_sum fun _ _ ↦ hw_nn
      _ ≤ ∏ f : Fin k' ↪ Fin n,
            (∏ i ∈ ((Finset.univ.image f)ᶜ : Finset (Fin n)).attach,
              ∫⁻ y : Fin (k' + 1) → Fin n → S,
                ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ *
                  Φ (snocEmb f i.val i.property) (fun r ↦ y r
                      (snocEmb f i.val i.property r)))) ∂(Measure.pi ν)) ^
              w := by
          refine Finset.prod_le_prod fun f _ ↦ ENNReal.rpow_le_rpow ?_ hw_nn
          let s_f : Finset (Fin n) := (Finset.univ.image f)ᶜ
          let H : Fin n → S → ℝ≥0∞ := fun i z ↦
            if hi : i ∈ s_f then
              ∫⁻ y_init : Fin k' → Fin n → S,
                ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ *
                  Φ (snocEmb f i hi) (Fin.snoc (fun r ↦ y_init r (f r)) z))) ∂ν_init
            else 1
          have hH_meas : ∀ i ∈ s_f, Measurable (H i) := by
            intro i hi
            have heq : H i = fun z : S ↦ ∫⁻ y_init : Fin k' → Fin n → S,
                ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ *
                  Φ (snocEmb f i hi) (Fin.snoc (fun r ↦ y_init r (f r)) z))) ∂ν_init := by
              ext z; simp [H, hi]
            rw [heq]
            refine Measurable.lintegral_prod_right ?_
            refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul ((hΦ _).comp (measurable_pi_iff.mpr fun r ↦ ?_))))
            induction r using Fin.lastCases with
            | last => simp [measurable_fst]
            | cast q =>
              simp only [Fin.snoc_castSucc]
              exact ((measurable_pi_apply (f q)).comp
                (measurable_pi_apply (X := fun _ : Fin k' ↦ Fin n → S) q)).comp measurable_snd
          have hstep1 : ∀ y_last : Fin n → S,
              G f y_last ^ ((d + 1 : ℕ) : ℝ) ≤ ∏ i ∈ s_f, H i (y_last i) := by
            intro y_last
            have hinner := inner_holder_jensen_step (by omega) μ Φ hΦ f y_last
            refine hinner.trans_eq ?_
            rw [← Finset.prod_attach s_f (fun i ↦ H i (y_last i))]
            refine Finset.prod_congr rfl fun i _ ↦ ?_
            dsimp only [H]
            split_ifs with hi
            · rfl
            · exact absurd i.property hi
          calc ∫⁻ y_last, G f y_last ^ ((d + 1 : ℕ) : ℝ) ∂ν_last
              ≤ ∫⁻ y_last, ∏ i ∈ s_f, H i (y_last i) ∂ν_last := lintegral_mono hstep1
            _ = ∏ i ∈ s_f, ∫⁻ z : S, H i z ∂(μ i (Fin.last k')) :=
                lintegral_prod_coord_eq_prod (fun i ↦ μ i (Fin.last k')) s_f hH_meas
            _ = ∏ i ∈ s_f.attach, ∫⁻ y : Fin (k' + 1) → Fin n → S,
                  ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ *
                    Φ (snocEmb f i.val i.property) (fun r ↦ y r (snocEmb f i.val i.property r))))
                    ∂(Measure.pi ν) := by
                rw [← Finset.prod_attach s_f (fun i ↦ ∫⁻ z : S, H i z ∂(μ i (Fin.last k')))]
                refine Finset.prod_congr rfl fun i _ ↦ ?_
                have hHi : ∫⁻ z : S, H i.val z ∂(μ i.val (Fin.last k')) =
                    ∫⁻ y_last : Fin n → S, H i.val (y_last i.val) ∂ν_last :=
                  ((measurePreserving_eval (fun j ↦ μ j (Fin.last k')) i.val).lintegral_comp
                    (hH_meas i.val i.property)).symm
                rw [hHi]
                have hmeas_e : Measurable (fun y : Fin (k' + 1) → Fin n → S ↦
                    ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ *
                      Φ (snocEmb f i.val i.property) (fun r ↦ y r
                          (snocEmb f i.val i.property r))))) :=
                  ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
                    (measurable_const.mul ((hΦ _).comp (measurable_pi_iff.mpr fun r ↦
                      (measurable_pi_apply _).comp (measurable_pi_apply r)))))
                rw [← hmp_split.lintegral_comp hmeas_e,
                  lintegral_prod (fun z ↦ ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ *
                    Φ (snocEmb f i.val i.property) (fun r ↦ e_split z r
                        (snocEmb f i.val i.property r)))))
                    (hmeas_e.comp e_split.measurable).aemeasurable]
                refine lintegral_congr fun y_last ↦ ?_
                simp only [H, i.property, ↓reduceDIte]
                exact lintegral_congr fun y_init ↦ by rw [he_split_snoc]
      _ = ∏ e : Fin (k' + 1) ↪ Fin n,
            (∫⁻ y : Fin (k' + 1) → Fin n → S,
              ENNReal.ofReal (Real.exp (((n - (k' + 1) + 1 : ℕ) : ℝ)⁻¹ *
                Φ e (fun r ↦ y r (e r)))) ∂(Measure.pi ν)) ^
              (((Fintype.card (Fin ((k' + 1) - 1) ↪ Fin n) : ℝ))⁻¹) := by
          simp_rw [hsub, Nat.add_sub_cancel]
          rw [← (snocEmbEquiv k' n).prod_comp, Fintype.prod_sigma]
          refine Finset.prod_congr rfl fun f _ ↦ ?_
          rw [← ENNReal.prod_rpow_of_nonneg hw_nn, Finset.univ_eq_attach]
          rfl

/-- **General Decoupled Multi-Sample Exponential-Moment Bound (Marginal Form)**.
Each factor on the right-hand side of `lintegral_exp_decoupled_le_prod_rpow` integrates over
$\mathrm{Fin}\,k \to S$ against the coordinate marginal product $\bigotimes_{r=0}^{k-1}
\mu_{e(r), r}$. -/
theorem lintegral_exp_decoupled_le_prod_marginal_rpow {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S]
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    {Φ : (Fin k ↪ Fin n) → (Fin k → S) → ℝ} (hΦ : ∀ e, Measurable (Φ e)) :
    ∫⁻ y : Fin k → Fin n → S,
        ENNReal.ofReal (Real.exp (((Fintype.card (Fin k ↪ Fin n) : ℝ))⁻¹ *
          ∑ e : Fin k ↪ Fin n, Φ e (fun r ↦ y r (e r))))
        ∂(Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r) ≤
      ∏ e : Fin k ↪ Fin n,
        (∫⁻ u : Fin k → S,
          ENNReal.ofReal (Real.exp (((n - k + 1 : ℕ) : ℝ)⁻¹ * Φ e u))
          ∂(Measure.pi fun r : Fin k ↦ μ (e r) r)) ^
          (((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ))⁻¹) := by
  refine (lintegral_exp_decoupled_le_prod_rpow hk1 hkn μ hΦ).trans_eq ?_
  refine Finset.prod_congr rfl fun e _ ↦ congrArg (· ^ _) ?_
  exact (measurePreserving_proj_emb μ e).lintegral_comp
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hΦ e))))

private lemma ennreal_log_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞) :
    ENNReal.log (∏ i ∈ s, f i) = ∑ i ∈ s, ENNReal.log (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, ENNReal.log_mul_add, Finset.sum_insert ha, ih]

/-- **General Decoupled Multi-Sample Laplace Inequality (Logarithmic `EReal` Form)**.
Extended-real logarithmic form of `lintegral_exp_decoupled_le_prod_rpow`. -/
theorem ereal_log_lintegral_exp_decoupled_le_sum {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S]
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    {Φ : (Fin k ↪ Fin n) → (Fin k → S) → ℝ} (hΦ : ∀ e, Measurable (Φ e)) :
    ENNReal.log (∫⁻ y : Fin k → Fin n → S,
        ENNReal.ofReal (Real.exp (((Fintype.card (Fin k ↪ Fin n) : ℝ))⁻¹ *
          ∑ e : Fin k ↪ Fin n, Φ e (fun r ↦ y r (e r))))
        ∂(Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r)) ≤
      ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) : EReal)⁻¹ *
        ∑ e : Fin k ↪ Fin n, ENNReal.log (∫⁻ y : Fin k → Fin n → S,
          ENNReal.ofReal (Real.exp (((n - k + 1 : ℕ) : ℝ)⁻¹ * Φ e (fun r ↦ y r (e r))))
          ∂(Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r)) := by
  have hle := ENNReal.log_monotone (lintegral_exp_decoupled_le_prod_rpow hk1 hkn μ hΦ)
  rw [ennreal_log_finset_prod] at hle
  simp_rw [ENNReal.log_rpow, EReal.coe_inv] at hle
  refine hle.trans_eq ?_
  have hw_nn : (0 : EReal) ≤ ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) : EReal)⁻¹ :=
    EReal.inv_nonneg_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg _))
  have hw_top : ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) : EReal)⁻¹ ≠ ⊤ :=
    (EReal.inv_lt_top _).ne
  exact (EReal.mul_sum_of_nonneg_of_ne_top hw_nn hw_top).symm

/-- **General Decoupled Multi-Sample Laplace Inequality (Marginal Logarithmic Form)**.
Extended-real logarithmic form of `lintegral_exp_decoupled_le_prod_marginal_rpow`. -/
theorem ereal_log_lintegral_exp_decoupled_le_sum_marginal {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S]
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    {Φ : (Fin k ↪ Fin n) → (Fin k → S) → ℝ} (hΦ : ∀ e, Measurable (Φ e)) :
    ENNReal.log (∫⁻ y : Fin k → Fin n → S,
        ENNReal.ofReal (Real.exp (((Fintype.card (Fin k ↪ Fin n) : ℝ))⁻¹ *
          ∑ e : Fin k ↪ Fin n, Φ e (fun r ↦ y r (e r))))
        ∂(Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r)) ≤
      ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) : EReal)⁻¹ *
        ∑ e : Fin k ↪ Fin n, ENNReal.log (∫⁻ u : Fin k → S,
          ENNReal.ofReal (Real.exp (((n - k + 1 : ℕ) : ℝ)⁻¹ * Φ e u))
          ∂(Measure.pi fun r : Fin k ↦ μ (e r) r)) := by
  refine (ereal_log_lintegral_exp_decoupled_le_sum hk1 hkn μ hΦ).trans_eq ?_
  congr 1
  refine Finset.sum_congr rfl fun e _ ↦ congrArg ENNReal.log ?_
  exact (measurePreserving_proj_emb μ e).lintegral_comp
    (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (hΦ e))))

private lemma hasLaw_array_of_iIndepFun {k n : ℕ} {Ω S : Type*}
    [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    {X : Fin k → Fin n → Ω → S}
    (hX_ind : iIndepFun (fun p : Fin k × Fin n ↦ X p.1 p.2) P)
    (hX_law : ∀ (r : Fin k) (i : Fin n), HasLaw (X r i) (μ i r) P) :
    HasLaw (fun ω (r : Fin k) (i : Fin n) ↦ X r i ω)
      (Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r) P := by
  let Xflat : Ω → Fin k × Fin n → S := fun ω p ↦ X p.1 p.2 ω
  have hprod : HasLaw Xflat (Measure.pi fun p : Fin k × Fin n ↦ μ p.2 p.1) P :=
    { aemeasurable := aemeasurable_pi_iff.mpr fun p ↦ (hX_law p.1 p.2).aemeasurable
      map_eq := by
        have hm := hX_ind.map_fun_eq_pi_map (β := fun _ : Fin k × Fin n ↦ S)
          fun p ↦ (hX_law p.1 p.2).aemeasurable
        refine hm.trans ?_
        congr 1; funext p; exact (hX_law p.1 p.2).map_eq }
  let eσ : Fin k × Fin n ≃ (_ : Fin k) × Fin n := (Equiv.sigmaEquivProd (Fin k) (Fin n)).symm
  have hmpσ := measurePreserving_piCongrLeft (fun p : (_ : Fin k) × Fin n ↦ μ p.2 p.1) eσ
  have hmp := TauCeti.measurePreserving_piCurry (fun (r : Fin k) (i : Fin n) ↦ μ i r)
  have hlaw1 : HasLaw (fun ω ↦ MeasurableEquiv.piCongrLeft (fun _ ↦ S) eσ (Xflat ω))
      (Measure.pi fun p : (_ : Fin k) × Fin n ↦ μ p.2 p.1) P :=
    hmpσ.fun_comp_hasLaw hprod
  have hlaw2 : HasLaw (fun ω ↦ MeasurableEquiv.piCurry (fun (_ : Fin k) (_ : Fin n) ↦ S)
      (MeasurableEquiv.piCongrLeft (fun _ ↦ S) eσ (Xflat ω)))
      (Measure.pi fun r : Fin k ↦ Measure.pi fun i : Fin n ↦ μ i r) P :=
    hmp.fun_comp_hasLaw hlaw1
  convert hlaw2 using 1
  funext ω r i
  simp [Sigma.curry, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft, eσ, Xflat]

/-- Random-variable multiplicative exponential-moment bound for a mutually independent coordinate
array $(X^r_i)$ on $(\Omega, P)$ with marginals $\mu_{i, r}$. -/
theorem lintegral_exp_decoupled_le_prod_rpow_of_iIndepFun {k n : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    {X : Fin k → Fin n → Ω → S}
    (hX_ind : iIndepFun (fun p : Fin k × Fin n ↦ X p.1 p.2) P)
    (hX_law : ∀ (r : Fin k) (i : Fin n), HasLaw (X r i) (μ i r) P)
    {Φ : (Fin k ↪ Fin n) → (Fin k → S) → ℝ} (hΦ : ∀ e, Measurable (Φ e)) :
    ∫⁻ ω, ENNReal.ofReal (Real.exp (((Fintype.card (Fin k ↪ Fin n) : ℝ))⁻¹ *
        ∑ e : Fin k ↪ Fin n, Φ e (fun r ↦ X r (e r) ω))) ∂P ≤
      ∏ e : Fin k ↪ Fin n,
        (∫⁻ ω, ENNReal.ofReal (Real.exp (((n - k + 1 : ℕ) : ℝ)⁻¹ *
          Φ e (fun r ↦ X r (e r) ω))) ∂P) ^
          (((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ))⁻¹) := by
  have hlaw := hasLaw_array_of_iIndepFun μ hX_ind hX_law
  let fL : (Fin k → Fin n → S) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (Real.exp (((Fintype.card (Fin k ↪ Fin n) : ℝ))⁻¹ *
      ∑ e : Fin k ↪ Fin n, Φ e (fun r ↦ y r (e r))))
  have hfL : Measurable fL :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (Finset.measurable_sum _ fun e _ ↦ (hΦ e).comp
        (measurable_pi_iff.mpr fun r ↦
          (measurable_pi_apply (e r)).comp (measurable_pi_apply r)))))
  change ∫⁻ ω, fL (fun r i ↦ X r i ω) ∂P ≤ _
  rw [hlaw.lintegral_comp hfL.aemeasurable]
  refine (lintegral_exp_decoupled_le_prod_rpow hk1 hkn μ hΦ).trans_eq ?_
  refine Finset.prod_congr rfl fun e _ ↦ congrArg (· ^ _) ?_
  let fR : (Fin k → Fin n → S) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (Real.exp (((n - k + 1 : ℕ) : ℝ)⁻¹ * Φ e (fun r ↦ y r (e r))))
  have hfR : Measurable fR :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul ((hΦ e).comp
        (measurable_pi_iff.mpr fun r ↦
          (measurable_pi_apply (e r)).comp (measurable_pi_apply r)))))
  exact (hlaw.lintegral_comp hfR.aemeasurable).symm

/-- Random-variable logarithmic Laplace bound for a mutually independent coordinate array
$(X^r_i)$ on $(\Omega, P)$ with marginals $\mu_{i, r}$. -/
theorem ereal_log_lintegral_exp_decoupled_le_sum_of_iIndepFun {k n : ℕ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    (μ : Fin n → Fin k → Measure S) [∀ i r, IsProbabilityMeasure (μ i r)]
    {X : Fin k → Fin n → Ω → S}
    (hX_ind : iIndepFun (fun p : Fin k × Fin n ↦ X p.1 p.2) P)
    (hX_law : ∀ (r : Fin k) (i : Fin n), HasLaw (X r i) (μ i r) P)
    {Φ : (Fin k ↪ Fin n) → (Fin k → S) → ℝ} (hΦ : ∀ e, Measurable (Φ e)) :
    ENNReal.log (∫⁻ ω, ENNReal.ofReal (Real.exp (((Fintype.card (Fin k ↪ Fin n) : ℝ))⁻¹ *
        ∑ e : Fin k ↪ Fin n, Φ e (fun r ↦ X r (e r) ω))) ∂P) ≤
      ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) : EReal)⁻¹ *
        ∑ e : Fin k ↪ Fin n, ENNReal.log (∫⁻ ω, ENNReal.ofReal
          (Real.exp (((n - k + 1 : ℕ) : ℝ)⁻¹ * Φ e (fun r ↦ X r (e r) ω))) ∂P) := by
  have hle := ENNReal.log_monotone
    (lintegral_exp_decoupled_le_prod_rpow_of_iIndepFun hk1 hkn μ hX_ind hX_law hΦ)
  rw [ennreal_log_finset_prod] at hle
  simp_rw [ENNReal.log_rpow, EReal.coe_inv] at hle
  refine hle.trans_eq ?_
  have hw_nn : (0 : EReal) ≤ ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) : EReal)⁻¹ :=
    EReal.inv_nonneg_of_nonneg (EReal.coe_nonneg.mpr (Nat.cast_nonneg _))
  have hw_top : ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) : EReal)⁻¹ ≠ ⊤ :=
    (EReal.inv_lt_top _).ne
  exact (EReal.mul_sum_of_nonneg_of_ne_top hw_nn hw_top).symm

end DecoupledLaplace

/-! ### 2. $U$-Statistic Cumulant-Generating Function Bounds -/

section UStatisticCumulant

private lemma measurePreserving_pi_perm {k : ℕ} {S : Type*} [MeasurableSpace S]
    (α : Measure S) [SigmaFinite α] (σ : Equiv.Perm (Fin k)) :
    MeasurePreserving (fun y : Fin k → S ↦ y ∘ σ)
      (Measure.pi fun _ : Fin k ↦ α) (Measure.pi fun _ : Fin k ↦ α) := by
  convert measurePreserving_piCongrLeft (α := fun _ : Fin k ↦ S)
    (μ := fun _ : Fin k ↦ α) σ.symm using 1
  ext y i
  simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft]

/-- Desymmetrization bound for exponential moments: for any $\sigma$-finite measure $\alpha$,
measurable kernel $W : (\mathrm{Fin}\,k \to S) \to \mathbb{R}$, and $c \ge 0$, convexity of
$t \mapsto \exp(ct)$ and permutation invariance of $\alpha^{\otimes k}$ bound the exponential
moment of $|\widetilde{W}|$ (`symmetrizeKernel W`) by that of $|W|$. -/
theorem lintegral_exp_abs_symmetrizeKernel_le {k : ℕ} {S : Type*} [MeasurableSpace S]
    (α : Measure S) [SigmaFinite α] {W : (Fin k → S) → ℝ} (hW : Measurable W)
    {c : ℝ} (hc : 0 ≤ c) :
    ∫⁻ y : Fin k → S, ENNReal.ofReal (Real.exp (c * |symmetrizeKernel W y|))
        ∂(Measure.pi fun _ : Fin k ↦ α) ≤
      ∫⁻ y : Fin k → S, ENNReal.ofReal (Real.exp (c * |W y|))
        ∂(Measure.pi fun _ : Fin k ↦ α) := by
  have hfac_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr k.factorial_pos
  have hw_nn : 0 ≤ (k.factorial : ℝ)⁻¹ := inv_nonneg.mpr hfac_pos.le
  have hw_sum : ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))), (k.factorial : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
      mul_inv_cancel₀ hfac_pos.ne']
  have hconv : ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.exp (c * t)) :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      have hlin : c * (a * x + b * y) = a * (c * x) + b * (c * y) := by ring
      simpa [hlin, smul_eq_mul] using convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab⟩
  have hpt : ∀ y : Fin k → S,
      ENNReal.ofReal (Real.exp (c * |symmetrizeKernel W y|)) ≤
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
            ENNReal.ofReal (Real.exp (c * |W (y ∘ σ)|)) := by
    intro y
    have habs : |symmetrizeKernel W y| ≤
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          (k.factorial : ℝ)⁻¹ * |W (y ∘ σ)| := by
      rw [symmetrizeKernel_apply, abs_mul, abs_of_nonneg hw_nn]
      refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hw_nn).trans_eq ?_
      rw [Finset.mul_sum]
    have hexp1 : Real.exp (c * |symmetrizeKernel W y|) ≤
        Real.exp (c * ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          (k.factorial : ℝ)⁻¹ * |W (y ∘ σ)|) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left habs hc)
    have hexp2 : Real.exp (c * ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          (k.factorial : ℝ)⁻¹ * |W (y ∘ σ)|) ≤
        ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          (k.factorial : ℝ)⁻¹ * Real.exp (c * |W (y ∘ σ)|) := by
      have hmap := hconv.map_sum_le (t := (Finset.univ : Finset (Equiv.Perm (Fin k))))
        (w := fun _ ↦ (k.factorial : ℝ)⁻¹) (p := fun σ ↦ |W (y ∘ σ)|)
        (fun _ _ ↦ hw_nn) hw_sum (fun _ _ ↦ Set.mem_univ _)
      simpa only [smul_eq_mul] using hmap
    refine (ENNReal.ofReal_le_ofReal (hexp1.trans hexp2)).trans_eq ?_
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg hw_nn (Real.exp_nonneg _)]
    exact Finset.sum_congr rfl fun _ _ ↦ ENNReal.ofReal_mul hw_nn
  calc ∫⁻ y, ENNReal.ofReal (Real.exp (c * |symmetrizeKernel W y|))
          ∂(Measure.pi fun _ : Fin k ↦ α)
      ≤ ∫⁻ y, ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
            ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
              ENNReal.ofReal (Real.exp (c * |W (y ∘ σ)|)) ∂(Measure.pi fun _ : Fin k ↦ α) :=
        lintegral_mono hpt
    _ = ∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
          ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
            ∫⁻ y, ENNReal.ofReal (Real.exp (c * |W (y ∘ σ)|))
              ∂(Measure.pi fun _ : Fin k ↦ α) := by
        rw [lintegral_finsetSum Finset.univ]
        · refine Finset.sum_congr rfl fun σ _ ↦ lintegral_const_mul _ ?_
          exact ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
            (measurable_const.mul (continuous_abs.measurable.comp
              (hW.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i))))))
        · intro σ _
          exact measurable_const.mul (ENNReal.measurable_ofReal.comp
            (Real.continuous_exp.measurable.comp (measurable_const.mul
              (continuous_abs.measurable.comp
                (hW.comp (measurable_pi_iff.mpr fun i ↦ measurable_pi_apply (σ i)))))))
    _ = ∫⁻ y, ENNReal.ofReal (Real.exp (c * |W y|)) ∂(Measure.pi fun _ : Fin k ↦ α) := by
        have hperm : ∀ σ : Equiv.Perm (Fin k),
            ∫⁻ y, ENNReal.ofReal (Real.exp (c * |W (y ∘ σ)|)) ∂(Measure.pi fun _ : Fin k ↦ α) =
              ∫⁻ y, ENNReal.ofReal (Real.exp (c * |W y|)) ∂(Measure.pi fun _ : Fin k ↦ α) :=
          fun σ ↦ (measurePreserving_pi_perm α σ).lintegral_comp
            (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (measurable_const.mul (continuous_abs.measurable.comp hW))))
        have hsum_eq : (∑ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
            ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
              ∫⁻ y, ENNReal.ofReal (Real.exp (c * |W (y ∘ σ)|)) ∂(Measure.pi fun _ : Fin k ↦ α)) =
            (k.factorial : ℝ≥0∞) * ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
              ∫⁻ y, ENNReal.ofReal (Real.exp (c * |W y|)) ∂(Measure.pi fun _ : Fin k ↦ α) := by
          trans ∑ _σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin k))),
              ENNReal.ofReal ((k.factorial : ℝ)⁻¹) *
                ∫⁻ y, ENNReal.ofReal (Real.exp (c * |W y|))
                  ∂(Measure.pi fun _ : Fin k ↦ α)
          · exact Finset.sum_congr rfl fun σ _ ↦ congrArg _ (hperm σ)
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
              nsmul_eq_mul, mul_assoc]
        rw [hsum_eq]
        have hmul : (k.factorial : ℝ≥0∞) * ENNReal.ofReal ((k.factorial : ℝ)⁻¹) = 1 := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
            mul_inv_cancel₀ hfac_pos.ne', ENNReal.ofReal_one]
        rw [hmul, one_mul]

/-- **Two-Sided Multiplicative $U$-Statistic Exponential-Moment Bound**.
For $2 \le k \le n$, any probability measure $\alpha$ on $S$, any measurable kernel
$W \in L^1(\alpha^{\otimes k})$ (symmetry not required), and $\lambda \ge 0$, the $n$-th root of
$\int \exp(\lambda n |U_n(W)|)\,\mathrm{d}\alpha^{\otimes n}$ is bounded by the $k$-th root of
$\int \exp(k C_k \lambda |W|)\,\mathrm{d}\alpha^{\otimes k}$. -/
theorem lintegral_exp_abs_orderedUStatistic_rpow_le {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {W : (Fin k → S) → ℝ} (hW_meas : Measurable W)
    (hW_int : Integrable W (Measure.pi fun _ : Fin k ↦ α))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (∫⁻ x : Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * |orderedUStatistic W x|))
        ∂(Measure.pi fun _ : Fin n ↦ α)) ^ ((n : ℝ)⁻¹) ≤
      (∫⁻ y : Fin k → S,
        ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |W y|))
        ∂(Measure.pi fun _ : Fin k ↦ α)) ^ ((k : ℝ)⁻¹) := by
  have hk1 : 1 ≤ k := by omega
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : 0 < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  let d : ℕ := n - k + 1
  have hd_pos : 0 < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  let Wsym := symmetrizeKernel W
  have hWsym_sym : IsSymmetricKernel Wsym := isSymmetricKernel_symmetrizeKernel W
  have hWsym_meas : Measurable Wsym := measurable_symmetrizeKernel hW_meas
  have hWsym_int : Integrable Wsym (Measure.pi fun _ : Fin k ↦ α) :=
    integrable_symmetrizeKernel_pi hW_int
  have hdec := lintegral_exp_orderedUStatistic_le_decoupled hkn α hWsym_sym hWsym_meas
    hWsym_int (mul_nonneg hlam hn_pos.le)
  have hdec' : ∫⁻ x : Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * |orderedUStatistic W x|))
        ∂(Measure.pi fun _ : Fin n ↦ α) ≤
      ∫⁻ y : Fin k → Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * (deLaPenaConst k : ℝ) *
          |((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ)⁻¹ * decoupledUStatOffDiagSum Wsym y|))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
    refine le_trans (le_of_eq ?_) hdec
    refine lintegral_congr fun x ↦ ?_
    rw [orderedUStatistic_symmetrizeKernel W x]
  let c : ℝ := lam * (n : ℝ) * (deLaPenaConst k : ℝ)
  have hc_nn : 0 ≤ c := mul_nonneg (mul_nonneg hlam hn_pos.le) (Nat.cast_nonneg _)
  let N : ℝ := (Fintype.card (Fin k ↪ Fin n) : ℝ)
  have hN_nn : 0 ≤ N⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  have htri : ∫⁻ y : Fin k → Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * (deLaPenaConst k : ℝ) *
          |N⁻¹ * decoupledUStatOffDiagSum Wsym y|))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) ≤
      ∫⁻ y : Fin k → Fin n → S,
        ENNReal.ofReal (Real.exp (N⁻¹ * ∑ e : Fin k ↪ Fin n, c * |Wsym (fun r ↦ y r (e r))|))
        ∂(Measure.pi fun _ : Fin k ↦ Measure.pi fun _ : Fin n ↦ α) := by
    refine lintegral_mono fun y ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    rw [abs_mul, abs_of_nonneg hN_nn, decoupledUStatOffDiagSum_apply]
    have h1 : |∑ e : Fin k ↪ Fin n, Wsym (fun r ↦ y r (e r))| ≤
        ∑ e : Fin k ↪ Fin n, |Wsym (fun r ↦ y r (e r))| := Finset.abs_sum_le_sum_abs _ _
    have h2 : c * (N⁻¹ * |∑ e : Fin k ↪ Fin n, Wsym (fun r ↦ y r (e r))|) ≤
        c * (N⁻¹ * ∑ e : Fin k ↪ Fin n, |Wsym (fun r ↦ y r (e r))|) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hN_nn) hc_nn
    refine h2.trans_eq ?_
    rw [mul_left_comm c N⁻¹, Finset.mul_sum, Finset.mul_sum]
  have hlap := lintegral_exp_decoupled_le_prod_marginal_rpow hk1 hkn (fun _ _ ↦ α)
    (Φ := fun _ u ↦ c * |Wsym u|)
    (fun _ ↦ measurable_const.mul (continuous_abs.measurable.comp hWsym_meas))
  let M : ℝ≥0∞ := ∫⁻ u : Fin k → S,
    ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ * (c * |Wsym u|))) ∂(Measure.pi fun _ : Fin k ↦ α)
  have hcard_ratio : N * ((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ))⁻¹ = (d : ℝ) := by
    have hk_eq : k = (k - 1) + 1 := (Nat.sub_add_cancel hk1).symm
    have hcard : Fintype.card (Fin k ↪ Fin n) = Fintype.card (Fin (k - 1) ↪ Fin n) * d := by
      have h0 := card_emb_succ (k - 1) n
      rw [← hk_eq] at h0
      simpa [d, show n - (k - 1) = n - k + 1 by omega] using h0
    have hprev_ne : (Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ) ≠ 0 := by
      have : Nonempty (Fin (k - 1) ↪ Fin n) :=
        ⟨⟨Fin.castLE (by omega), Fin.castLE_injective _⟩⟩
      exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    dsimp only [N]
    rw [hcard, Nat.cast_mul]
    field_simp [hprev_ne]
  have hprod_M : (∏ _e : Fin k ↪ Fin n,
        M ^ (((Fintype.card (Fin (k - 1) ↪ Fin n) : ℝ))⁻¹)) = M ^ (d : ℝ) := by
    rw [Finset.prod_const, Finset.card_univ, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      mul_comm _ N, hcard_ratio]
  have hbound_n : (∫⁻ x : Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * |orderedUStatistic W x|))
        ∂(Measure.pi fun _ : Fin n ↦ α)) ^ ((n : ℝ)⁻¹) ≤ M ^ ((d : ℝ) / (n : ℝ)) := by
    calc _ ≤ (M ^ (d : ℝ)) ^ ((n : ℝ)⁻¹) :=
          ENNReal.rpow_le_rpow (hdec'.trans (htri.trans (hlap.trans_eq hprod_M)))
            (inv_nonneg.mpr hn_pos.le)
      _ = M ^ ((d : ℝ) / (n : ℝ)) := by rw [← ENNReal.rpow_mul, div_eq_mul_inv]
  let a : ℝ := (n : ℝ) / (d : ℝ)
  have ha_pos : 0 < a := div_pos hn_pos hd_pos
  have ha_le_k : a ≤ (k : ℝ) := by
    rw [div_le_iff₀ hd_pos]
    have hnat : n ≤ k * d := by
      have : (k - 1) * (n - k) ≥ 0 := Nat.zero_le _
      dsimp only [d]
      nlinarith [Nat.sub_add_cancel hk1, Nat.sub_add_cancel hkn]
    exact_mod_cast hnat
  have hr1 : 1 ≤ (k : ℝ) / a := (one_le_div ha_pos).mpr ha_le_k
  have hlyap : M ^ ((k : ℝ) / a) ≤ ∫⁻ y : Fin k → S,
      ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |Wsym y|))
      ∂(Measure.pi fun _ : Fin k ↦ α) := by
    have hj := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
      (μ := Measure.pi fun _ : Fin k ↦ α)
      (u := fun u ↦ ENNReal.ofReal (Real.exp ((d : ℝ)⁻¹ * (c * |Wsym u|)))) hr1
    rw [measure_univ, ENNReal.one_rpow, one_mul] at hj
    refine hj.trans_eq (lintegral_congr fun y ↦ ?_)
    rw [← ofReal_exp_mul_eq_rpow (le_trans zero_le_one hr1)]
    congr 2
    dsimp only [a, c]
    field_simp [hn_pos.ne', hd_pos.ne']
  calc _ ≤ M ^ ((d : ℝ) / (n : ℝ)) := hbound_n
    _ = (M ^ ((k : ℝ) / a)) ^ ((k : ℝ)⁻¹) := by
        rw [← ENNReal.rpow_mul]
        congr 1
        dsimp only [a]
        field_simp [hn_pos.ne', hd_pos.ne', hk_pos.ne']
    _ ≤ (∫⁻ y : Fin k → S,
          ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |Wsym y|))
          ∂(Measure.pi fun _ : Fin k ↦ α)) ^ ((k : ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow hlyap (inv_nonneg.mpr hk_pos.le)
    _ ≤ (∫⁻ y : Fin k → S,
          ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |W y|))
          ∂(Measure.pi fun _ : Fin k ↦ α)) ^ ((k : ℝ)⁻¹) :=
        ENNReal.rpow_le_rpow (lintegral_exp_abs_symmetrizeKernel_le α hW_meas
          (mul_nonneg (mul_nonneg hk_pos.le (Nat.cast_nonneg _)) hlam))
          (inv_nonneg.mpr hk_pos.le)

/-- **One-Sided Multiplicative $U$-Statistic Exponential-Moment Bound**.
For $2 \le k \le n$, any probability measure $\alpha$ on $S$, any measurable kernel
$W \in L^1(\alpha^{\otimes k})$, and $\lambda \ge 0$, the $n$-th root of
$\int \exp(\lambda n U_n(W))\,\mathrm{d}\alpha^{\otimes n}$ is bounded by the $k$-th root of
$\int \exp(k C_k \lambda |W|)\,\mathrm{d}\alpha^{\otimes k}$. -/
theorem lintegral_exp_orderedUStatistic_rpow_le {k n : ℕ} (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {W : (Fin k → S) → ℝ} (hW_meas : Measurable W)
    (hW_int : Integrable W (Measure.pi fun _ : Fin k ↦ α))
    {lam : ℝ} (hlam : 0 ≤ lam) :
    (∫⁻ x : Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W x))
        ∂(Measure.pi fun _ : Fin n ↦ α)) ^ ((n : ℝ)⁻¹) ≤
      (∫⁻ y : Fin k → S,
        ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |W y|))
        ∂(Measure.pi fun _ : Fin k ↦ α)) ^ ((k : ℝ)⁻¹) := by
  refine (ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal
    (Real.exp_le_exp.mpr ?_)) (inv_nonneg.mpr (Nat.cast_nonneg n))).trans
      (lintegral_exp_abs_orderedUStatistic_rpow_le hk2 hkn α hW_meas hW_int hlam)
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (mul_nonneg hlam (Nat.cast_nonneg n))

/-- **Two-Sided $U$-Statistic Scaled Cumulant-Generating Function Bound**. -/
theorem ereal_inv_mul_log_lintegral_exp_abs_orderedUStatistic_le {k n : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {W : (Fin k → S) → ℝ} (hW_meas : Measurable W)
    (hW_int : Integrable W (Measure.pi fun _ : Fin k ↦ α))
    {lam : ℝ} (hlam : 0 < lam) :
    ((n : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ x : Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * |orderedUStatistic W x|))
        ∂(Measure.pi fun _ : Fin n ↦ α)) ≤
      ((k : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin k → S,
        ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |W y|))
        ∂(Measure.pi fun _ : Fin k ↦ α)) := by
  have hle := ENNReal.log_monotone
    (lintegral_exp_abs_orderedUStatistic_rpow_le hk2 hkn α hW_meas hW_int hlam.le)
  simpa [ENNReal.log_rpow, EReal.coe_inv] using hle

/-- **$U$-Statistic Scaled Cumulant-Generating Function Bound**.
For $2 \le k \le n$, any probability measure $\alpha$ on $S$, any measurable kernel
$W \in L^1(\alpha^{\otimes k})$ (symmetry of $W$ is not required), and $\lambda > 0$,
$n^{-1} \log \int \exp(\lambda n U_n(W))\,\mathrm{d}\alpha^{\otimes n} \le
k^{-1} \log \int \exp(k C_k \lambda |W|)\,\mathrm{d}\alpha^{\otimes k}$. -/
theorem ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le {k n : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {S : Type*} [MeasurableSpace S] (α : Measure S) [IsProbabilityMeasure α]
    {W : (Fin k → S) → ℝ} (hW_meas : Measurable W)
    (hW_int : Integrable W (Measure.pi fun _ : Fin k ↦ α))
    {lam : ℝ} (hlam : 0 < lam) :
    ((n : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ x : Fin n → S,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W x))
        ∂(Measure.pi fun _ : Fin n ↦ α)) ≤
      ((k : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin k → S,
        ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |W y|))
        ∂(Measure.pi fun _ : Fin k ↦ α)) := by
  have hle := ENNReal.log_monotone
    (lintegral_exp_orderedUStatistic_rpow_le hk2 hkn α hW_meas hW_int hlam.le)
  simpa [ENNReal.log_rpow, EReal.coe_inv] using hle

/-- Random-variable $U$-statistic scaled cumulant-generating function bound for an i.i.d. sample
$X_0, \dots, X_{n-1}$ with common law $\alpha$ on $(\Omega, P)$. -/
theorem ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le_of_iIndepFun {k n : ℕ}
    (hk2 : 2 ≤ k) (hkn : k ≤ n)
    {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    (α : Measure S) [IsProbabilityMeasure α]
    {X : Fin n → Ω → S} (hX_ind : iIndepFun X P) (hX_law : ∀ i : Fin n, HasLaw (X i) α P)
    {W : (Fin k → S) → ℝ} (hW_meas : Measurable W)
    (hW_int : Integrable W (Measure.pi fun _ : Fin k ↦ α))
    {lam : ℝ} (hlam : 0 < lam) :
    ((n : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ ω,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W (fun i ↦ X i ω))) ∂P) ≤
      ((k : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin k → S,
        ENNReal.ofReal (Real.exp ((k : ℝ) * (deLaPenaConst k : ℝ) * lam * |W y|))
        ∂(Measure.pi fun _ : Fin k ↦ α)) := by
  have hlaw : HasLaw (fun ω (i : Fin n) ↦ X i ω) (Measure.pi fun _ : Fin n ↦ α) P :=
    { aemeasurable := aemeasurable_pi_iff.mpr fun i ↦ (hX_law i).aemeasurable
      map_eq := by
        rw [hX_ind.map_fun_eq_pi_map fun i ↦ (hX_law i).aemeasurable]
        congr 1; funext i; exact (hX_law i).map_eq }
  have hmeas_u : Measurable (fun x : Fin n → S ↦
      ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W x))) := by
    refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul ?_))
    have heq : (orderedUStatistic (κ := Fin n) W) = fun x : Fin n → S ↦
        ((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ)⁻¹ • ∑ e : Fin k ↪ Fin n, W (x ∘ e) := by
      ext x; exact orderedUStatistic_def W x
    change Measurable (orderedUStatistic (κ := Fin n) W)
    rw [heq]
    refine (Finset.measurable_sum _ fun e _ ↦ hW_meas.comp ?_).const_smul
      (((Fintype.card (Fin k ↪ Fin n) : ℕ) : ℝ)⁻¹)
    exact measurable_pi_iff.mpr fun r ↦ measurable_pi_apply (e r)
  change ((n : ℝ) : EReal)⁻¹ * ENNReal.log
    (∫⁻ ω, (fun x : Fin n → S ↦
      ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W x))) (fun i ↦ X i ω) ∂P) ≤ _
  rw [hlaw.lintegral_comp hmeas_u.aemeasurable]
  exact ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le hk2 hkn α hW_meas hW_int hlam

end UStatisticCumulant

/-! ### 3. Concrete Gaussian Pair-Kernel Witness -/

section GaussianWitness

/-- For $n \ge 2$ and the additive pair kernel $W(y) = y_0 + y_1$, the complete ordered
$U$-statistic reduces to twice the sample mean: $U_n(W; x) = (2 / n) \sum_{i=0}^{n-1} x_i$. -/
theorem orderedUStatistic_finTwo_add {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    orderedUStatistic (fun y : Fin 2 → ℝ ↦ y 0 + y 1) x =
      (2 / (n : ℝ)) * ∑ i : Fin n, x i := by
  have hcard : Fintype.card (Fin 2 ↪ Fin n) = n * (n - 1) := by
    simpa [card_emb_fin_one] using card_emb_succ 1 n
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [orderedUStatistic_eq_inv_card_mul_uStatOffDiagSum, uStatOffDiagSum_apply, hcard]
  have hsum : (∑ e : Fin 2 ↪ Fin n, (x (e 0) + x (e 1))) =
      2 * ((n - 1 : ℕ) : ℝ) * ∑ i : Fin n, x i := by
    rw [← (snocEmbEquiv 1 n).sum_comp, Fintype.sum_sigma,
      ← (embFinOneEquiv n).sum_comp]
    have hinner : ∀ i : Fin n,
        (∑ j : ↥((Finset.univ.image (embFinOneEquiv n i))ᶜ),
          (x (snocEmb (embFinOneEquiv n i) j.val j.property 0) +
            x (snocEmb (embFinOneEquiv n i) j.val j.property 1))) =
        ((n - 1 : ℕ) : ℝ) * x i + ((∑ j : Fin n, x j) - x i) := by
      intro i
      have himg : Finset.univ.image (embFinOneEquiv n i) = {i} := by
        ext j
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · rintro ⟨r, rfl⟩; rfl
        · intro hj; exact ⟨0, hj.symm⟩
      have hcompl : ((Finset.univ.image (embFinOneEquiv n i))ᶜ : Finset (Fin n)) =
          Finset.univ.erase i := by
        rw [himg]; ext j; simp [Finset.mem_erase]
      have h0 : ∀ j : ↥((Finset.univ.image (embFinOneEquiv n i))ᶜ),
          snocEmb (embFinOneEquiv n i) j.val j.property 0 = i := fun j ↦ by
        change Fin.snoc (α := fun _ ↦ Fin n) (embFinOneEquiv n i) j.val (0 : Fin 1).castSucc = i
        rw [Fin.snoc_castSucc]; rfl
      have h1 : ∀ j : ↥((Finset.univ.image (embFinOneEquiv n i))ᶜ),
          snocEmb (embFinOneEquiv n i) j.val j.property 1 = j.val := fun j ↦ by
        change Fin.snoc (α := fun _ ↦ Fin n) (embFinOneEquiv n i) j.val (Fin.last 1) = j.val
        exact Fin.snoc_last _ _
      simp_rw [h0, h1]
      rw [Finset.univ_eq_attach, Finset.sum_attach _ (fun j ↦ x i + x j), hcompl,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_erase_eq_sub (Finset.mem_univ i)]
    have hsigma : (∑ i : Fin n, ∑ j : ↥((Finset.univ.image (embFinOneEquiv n i))ᶜ),
        (x (snocEmbEquiv 1 n ⟨embFinOneEquiv n i, j⟩ 0) +
          x (snocEmbEquiv 1 n ⟨embFinOneEquiv n i, j⟩ 1))) =
        ∑ i : Fin n, (((n - 1 : ℕ) : ℝ) * x i + ((∑ j : Fin n, x j) - x i)) :=
      Finset.sum_congr rfl fun i _ ↦ hinner i
    rw [hsigma, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have h1n : 1 ≤ n := by omega
      simpa using Nat.cast_sub h1n
    rw [hcast]
    ring
  change ((n * (n - 1) : ℕ) : ℝ)⁻¹ * (∑ e : Fin 2 ↪ Fin n, (x (e 0) + x (e 1))) = _
  rw [hsum, Nat.cast_mul]
  field_simp [hn0, hn1]

/-- For $n \ge 2$ and $\lambda \in \mathbb{R}$, the scaled cumulant-generating function of the
additive pair kernel $W(y) = y_0 + y_1$ under $\mathcal{N}(0, 1)^{\otimes n}$ equals
$2\lambda^2$. -/
theorem ereal_inv_mul_log_lintegral_exp_orderedUStatistic_finTwo_add_gaussianReal
    {n : ℕ} (hn : 2 ≤ n) (lam : ℝ) :
    ((n : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ x : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) *
          orderedUStatistic (fun y : Fin 2 → ℝ ↦ y 0 + y 1) x))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) =
      ((2 * lam ^ 2 : ℝ) : EReal) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hexp_rew : ∀ x : Fin n → ℝ,
      ENNReal.ofReal (Real.exp (lam * (n : ℝ) *
        orderedUStatistic (fun y : Fin 2 → ℝ ↦ y 0 + y 1) x)) =
      ∏ i ∈ Finset.univ, ENNReal.ofReal (Real.exp ((2 * lam) * x i)) := by
    intro x
    rw [orderedUStatistic_finTwo_add hn x]
    have hlin : lam * (n : ℝ) * (2 / (n : ℝ) * ∑ i : Fin n, x i) =
        ∑ i ∈ Finset.univ, (2 * lam) * x i := by
      rw [← Finset.mul_sum]; field_simp [hn0]
    rw [hlin, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ Real.exp_nonneg _]
  simp_rw [hexp_rew]
  have hg_meas : ∀ _i ∈ (Finset.univ : Finset (Fin n)),
      Measurable (fun t : ℝ ↦ ENNReal.ofReal (Real.exp ((2 * lam) * t))) := fun _ _ ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul measurable_id))
  rw [lintegral_prod_coord_eq_prod (fun _ : Fin n ↦ gaussianReal 0 1) Finset.univ hg_meas]
  have h1d : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp ((2 * lam) * t)) ∂(gaussianReal 0 1) =
      ENNReal.ofReal (Real.exp (2 * lam ^ 2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (integrable_exp_mul_gaussianReal (2 * lam))
      (ae_of_all _ fun _ ↦ Real.exp_nonneg _)]
    have hmgf := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := 1)) (2 * lam)
    simpa [mgf, show (2 * lam) ^ 2 / 2 = 2 * lam ^ 2 by ring] using congrArg ENNReal.ofReal hmgf
  simp_rw [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.log_pow,
    ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp]
  rw [← EReal.coe_natCast, ← EReal.coe_inv, ← EReal.coe_mul, ← EReal.coe_mul]
  congr 1
  rw [← mul_assoc (n : ℝ)⁻¹ (n : ℝ) (2 * lam ^ 2), inv_mul_cancel₀ hn0, one_mul]

/-- For $\lambda > 0$, the single-block exponential moment upper bound from
`ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le` on $W(y) = y_0 + y_1$, $k = 2$, and
$\alpha = \mathcal{N}(0, 1)$ equals $\frac{1}{2} \log \int \exp(16\lambda |y_0 + y_1|)\,
\mathrm{d}\mathcal{N}(0, 1)^{\otimes 2}$ and is strictly finite. -/
theorem ereal_inv_mul_log_lintegral_exp_finTwo_add_gaussianReal_lt_top
    {lam : ℝ} (hlam : 0 < lam) :
    ((2 : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin 2 → ℝ,
        ENNReal.ofReal (Real.exp (16 * lam * |y 0 + y 1|))
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) < ⊤ := by
  let c : ℝ := 16 * lam
  have hc : 0 ≤ c := by positivity
  have h1d_fin : ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (c * |t|)) ∂(gaussianReal 0 1) < ⊤ := by
    have hdom : ∀ t : ℝ, Real.exp (c * |t|) ≤ Real.exp (c * t) + Real.exp ((-c) * t) := by
      intro t
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht]; linarith [Real.exp_pos ((-c) * t)]
      · rw [abs_of_nonpos ht]
        have : c * -t = (-c) * t := by ring
        rw [this]; linarith [Real.exp_pos (c * t)]
    have hint : Integrable (fun t : ℝ ↦ Real.exp (c * t) + Real.exp ((-c) * t))
        (gaussianReal 0 1) :=
      (integrable_exp_mul_gaussianReal c).add (integrable_exp_mul_gaussianReal (-c))
    refine (lintegral_mono fun t ↦ ENNReal.ofReal_le_ofReal (hdom t)).trans_lt ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun _ ↦ add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _))]
    exact ENNReal.ofReal_lt_top
  have h2d_fin : ∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (Real.exp (c * |y 0 + y 1|))
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) < ⊤ := by
    have hpt : ∀ y : Fin 2 → ℝ, ENNReal.ofReal (Real.exp (c * |y 0 + y 1|)) ≤
        ∏ i ∈ (Finset.univ : Finset (Fin 2)), ENNReal.ofReal (Real.exp (c * |y i|)) := by
      intro y
      rw [Fin.prod_univ_two, ← ENNReal.ofReal_mul (Real.exp_nonneg _), ← Real.exp_add]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have := mul_le_mul_of_nonneg_left (abs_add_le (y 0) (y 1)) hc
      linarith
    refine (lintegral_mono hpt).trans_lt ?_
    have hprod : (∫⁻ y : Fin 2 → ℝ, ∏ i ∈ (Finset.univ : Finset (Fin 2)),
        ENNReal.ofReal (Real.exp (c * |y i|)) ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) =
        ∏ i ∈ (Finset.univ : Finset (Fin 2)),
          ∫⁻ t : ℝ, ENNReal.ofReal (Real.exp (c * |t|)) ∂(gaussianReal 0 1) :=
      lintegral_prod_coord_eq_prod (fun _ : Fin 2 ↦ gaussianReal 0 1) Finset.univ
        (fun _ _ ↦ ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul continuous_abs.measurable)))
    rw [hprod, Fin.prod_univ_two]
    exact ENNReal.mul_lt_top h1d_fin h1d_fin
  have hlog_lt : ENNReal.log (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (Real.exp (c * |y 0 + y 1|))
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) < ⊤ :=
    ENNReal.log_lt_top_iff.mpr h2d_fin
  have hlog_ne_top : ENNReal.log (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (Real.exp (c * |y 0 + y 1|))
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) ≠ ⊤ := hlog_lt.ne
  set L : EReal := ENNReal.log (∫⁻ y : Fin 2 → ℝ, ENNReal.ofReal (Real.exp (c * |y 0 + y 1|))
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1))
  change ((2 : ℝ) : EReal)⁻¹ * L < ⊤
  rw [← EReal.coe_inv]
  cases hL : L with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.mpr (by norm_num))]; exact bot_lt_top
  | top => exact absurd hL hlog_ne_top
  | coe r => rw [← EReal.coe_mul]; exact EReal.coe_lt_top _

/-- **Gaussian Pair-Kernel Witness**.
On $S = \mathbb{R}$ with $\alpha = \mathcal{N}(0, 1)$, $k = 2$, and unbounded kernel
$W(y) = y_0 + y_1$, for every $n \ge 2$ and $\lambda > 0$:
1. $U_n(W; x) = (2 / n) \sum_{i=0}^{n-1} x_i$;
2. the scaled cumulant-generating function equals $2\lambda^2 > 0$;
3. the single-block upper bound equals $\frac{1}{2} \log \int \exp(16\lambda |y_0 + y_1|)\,
   \mathrm{d}\mathcal{N}(0, 1)^{\otimes 2}$, dominates $2\lambda^2$, and is strictly finite. -/
theorem gaussian_pair_laplace_witness {n : ℕ} (hn : 2 ≤ n) {lam : ℝ} (hlam : 0 < lam) :
    let W : (Fin 2 → ℝ) → ℝ := fun y ↦ y 0 + y 1
    (∀ x : Fin n → ℝ, orderedUStatistic W x = (2 / (n : ℝ)) * ∑ i : Fin n, x i) ∧
    (((n : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ x : Fin n → ℝ,
        ENNReal.ofReal (Real.exp (lam * (n : ℝ) * orderedUStatistic W x))
        ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1)) = ((2 * lam ^ 2 : ℝ) : EReal)) ∧
    ((0 : EReal) < ((2 * lam ^ 2 : ℝ) : EReal)) ∧
    (((2 * lam ^ 2 : ℝ) : EReal) ≤
      ((2 : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin 2 → ℝ,
        ENNReal.ofReal (Real.exp (16 * lam * |W y|))
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1))) ∧
    (((2 : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin 2 → ℝ,
        ENNReal.ofReal (Real.exp (16 * lam * |W y|))
        ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) < ⊤) := by
  intro W
  have hW_meas : Measurable W := (measurable_pi_apply 0).add (measurable_pi_apply 1)
  have hW_int : Integrable W (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    have hid : Integrable id (gaussianReal 0 1) := (memLp_id_gaussianReal 1).integrable le_rfl
    exact (MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) (i := 0) hid) |>.add
      (MeasureTheory.integrable_comp_eval
        (μ := fun _ : Fin 2 ↦ gaussianReal 0 1) (i := 1) hid)
  have hcgf := ereal_inv_mul_log_lintegral_exp_orderedUStatistic_finTwo_add_gaussianReal hn lam
  have hbound := ereal_inv_mul_log_lintegral_exp_orderedUStatistic_le
    (le_rfl : 2 ≤ 2) hn (gaussianReal 0 1) hW_meas hW_int hlam
  have h16 : ((2 : ℕ) : ℝ) * (deLaPenaConst 2 : ℝ) * lam = 16 * lam := by
    rw [deLaPenaConst_two]; norm_num
  rw [hcgf] at hbound
  change ((2 * lam ^ 2 : ℝ) : EReal) ≤
    ((2 : ℝ) : EReal)⁻¹ * ENNReal.log (∫⁻ y : Fin 2 → ℝ,
      ENNReal.ofReal (Real.exp (((2 : ℕ) : ℝ) * (deLaPenaConst 2 : ℝ) * lam * |W y|))
      ∂(Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1)) at hbound
  rw [h16] at hbound
  exact ⟨orderedUStatistic_finTwo_add hn, hcgf, EReal.coe_pos.mpr (by positivity), hbound,
    ereal_inv_mul_log_lintegral_exp_finTwo_add_gaussianReal_lt_top hlam⟩

end GaussianWitness

end ProbabilityTheory

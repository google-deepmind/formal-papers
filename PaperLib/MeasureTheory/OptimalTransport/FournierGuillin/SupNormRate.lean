module

public import PaperLib.MeasureTheory.OptimalTransport.FournierGuillin.MidLevelConcentration

/-!
# Sup-Norm Fournier–Guillin Empirical $1$-Wasserstein Concentration Rate

This module establishes the non-asymptotic concentration inequality of Fournier and Guillin (2015)
for the $1$-Wasserstein distance between a Borel probability measure $\mu$ on
$(\mathrm{Fin}\,p \to \mathbb{R}, \lVert \cdot \rVert_\infty)$ ($p \ne 2$) with finite
stretched-exponential moments $\int \exp(\lVert x \rVert_\infty^a)\,d\mu(x) \le A$ ($a > 1$,
$A \ge 1$) and its empirical measure $\hat{\mu}_\omega$ of $K \ge 1$ independent samples:

1. **Negligible outer-shell concentration**: `fg_far_shell_prob_le` controls direct shell
   deviations on negligible far shells ($n > n_0$ with $p_n \le u_{\mathrm{far}}(n)$) via
   Bernstein concentration.
2. **Small and moderate deviation regime ($0 < \varepsilon \le 1$)**:
   `exists_fournierGuillin_supNorm_small_eps` combines the Kantorovich–Rubinstein shell-and-tail
   decomposition at radius $R_\star = 2^{N_\star}$ with the inner, intermediate, and far shell
   probability bounds and Cramér–Chernoff tail estimates to achieve rate
   $c_1 \exp(-q_1 K \varepsilon^{\max(p, 2)})$.
3. **Full-range sup-norm concentration ($\varepsilon > 0$)**:
   `exists_fournierGuillin_supNorm_concentration` extends the bound to $\varepsilon > 1$ via
   monotonicity on $1 < \varepsilon \le 2 C_{\mathrm{mom}}$ and the stretched-exponential
   empirical mean bound on $\varepsilon > 2 C_{\mathrm{mom}}$, yielding
   $(\mu^{\otimes K})\{\omega : W_1(\mu, \hat{\mu}_\omega) > \varepsilon\}
     \le \Phi_{c, q, p, a}(K, \varepsilon)$.

## Main declarations

- `MeasureTheory.fg_far_shell_prob_le`
- `MeasureTheory.exists_fournierGuillin_supNorm_small_eps`
- `MeasureTheory.exists_fournierGuillin_supNorm_concentration`

## References

* Francesco Micheli, Anastasios Tsiamis, John Lygeros, *Data-Driven Distributionally Robust
  System Level Synthesis*, arXiv:2405.18142 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped ENNReal NNReal Topology

namespace MeasureTheory

/-! ### Outer-Shell Level Concentration and Small-Deviation Sup-Norm Rate ($\varepsilon \le 1$) -/

section SupNormSmallEps

private lemma fg_far_exp_le {p n N_star K : ℕ} {ε C_R q_A : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hCR_ge2 : 2 ≤ C_R)
    (h2n_le : (2 : ℝ) ^ n ≤ C_R * ε ^ (-(1 / 4 : ℝ)))
    (hN_card_le : ((N_star + 1 : ℕ) : ℝ) ≤ (2 * C_R) * ε ^ (-(1 / 4 : ℝ)))
    (hqA_far : 2 * q_A ≤ 1 / (256 * C_R ^ 2))
    (hqA_log : 2 * Real.log (2 * C_R) + 4 ≤ q_A * ((K : ℝ) * ε ^ max p 2)) :
    -(K : ℝ) * (ε / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n)) / 8 ≤
      -q_A * ((K : ℝ) * ε ^ max p 2) - Real.log ((N_star + 1 : ℕ) : ℝ) := by
  let X : ℝ := (K : ℝ) * ε ^ max p 2
  let u : ℝ := ε / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n)
  have hε_q_ge1 : 1 ≤ ε ^ (-(1 / 4 : ℝ)) := by
    rw [Real.rpow_neg hε0.le, one_le_inv₀ (Real.rpow_pos_of_pos hε0 _)]
    exact Real.rpow_le_one hε0.le hε1 (by norm_num)
  have hε_half_ge : ε ^ (-(1 / 4 : ℝ)) ≤ ε ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by norm_num)
  have hu_ge : ε ^ (3 / 2 : ℝ) / (32 * C_R ^ 2) ≤ u := by
    have hdenom : 16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n ≤
        32 * C_R ^ 2 * ε ^ (-(1 / 2 : ℝ)) := by
      have h2 : ε ^ (-(1 / 4 : ℝ)) * ε ^ (-(1 / 4 : ℝ)) = ε ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hε0]; congr 1; ring
      calc 16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n
          ≤ 16 * ((2 * C_R) * ε ^ (-(1 / 4 : ℝ))) * (C_R * ε ^ (-(1 / 4 : ℝ))) := by gcongr
        _ = 32 * C_R ^ 2 * ε ^ (-(1 / 2 : ℝ)) := by rw [← h2]; ring
    have hnum : ε / (32 * C_R ^ 2 * ε ^ (-(1 / 2 : ℝ))) = ε ^ (3 / 2 : ℝ) / (32 * C_R ^ 2) := by
      conv_lhs => arg 1; rw [← Real.rpow_one ε]
      rw [Real.rpow_neg hε0.le, div_mul_eq_div_div, div_inv_eq_mul, div_mul_eq_mul_div,
        ← Real.rpow_add hε0]
      congr 1; norm_num
    exact hnum.symm.trans_le (div_le_div_of_nonneg_left hε0.le (by positivity) hdenom)
  have hε32 : ε ^ max p 2 * ε ^ (-(1 / 2 : ℝ)) ≤ ε ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hε0]
    have hmax2 : (2 : ℝ) ≤ (max p 2 : ℕ) := by exact_mod_cast le_max_right p 2
    exact Real.rpow_le_rpow_of_exponent_ge hε0 hε1 (by linarith)
  have h2 : (1 / (256 * C_R ^ 2)) * X * ε ^ (-(1 / 2 : ℝ)) ≤ (K : ℝ) * u / 8 := by
    dsimp only [X]
    calc 1 / (256 * C_R ^ 2) * ((K : ℝ) * ε ^ max p 2) * ε ^ (-(1 / 2 : ℝ))
        = (K : ℝ) * (ε ^ max p 2 * ε ^ (-(1 / 2 : ℝ))) / (256 * C_R ^ 2) := by ring
      _ ≤ (K : ℝ) * ε ^ (3 / 2 : ℝ) / (256 * C_R ^ 2) := by gcongr
      _ = (K : ℝ) * (ε ^ (3 / 2 : ℝ) / (32 * C_R ^ 2)) / 8 := by ring
      _ ≤ (K : ℝ) * u / 8 := by gcongr
  have hlogN_le : Real.log ((N_star + 1 : ℕ) : ℝ) ≤ Real.log (2 * C_R) + ε ^ (-(1 / 4 : ℝ)) := by
    calc Real.log ((N_star + 1 : ℕ) : ℝ)
        ≤ Real.log ((2 * C_R) * ε ^ (-(1 / 4 : ℝ))) := Real.log_le_log (by positivity) hN_card_le
      _ = Real.log (2 * C_R) + Real.log (ε ^ (-(1 / 4 : ℝ))) :=
          Real.log_mul (by positivity) (by positivity)
      _ ≤ Real.log (2 * C_R) + ε ^ (-(1 / 4 : ℝ)) := by
          linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hε0 (-(1 / 4 : ℝ)))]
  have hlog2CR : 0 < Real.log (2 * C_R) := Real.log_pos (by linarith)
  have hqA_ge2 : 2 ≤ q_A * X := by dsimp only [X]; linarith
  have hX_nonneg : 0 ≤ X := by dsimp only [X]; positivity
  have hqA_ub : q_A * X ≤ ((1 / (256 * C_R ^ 2)) / 2) * X :=
    mul_le_mul_of_nonneg_right (by linarith) hX_nonneg
  have hfac_ub : 1 + ε ^ (-(1 / 4 : ℝ)) ≤ 2 * ε ^ (-(1 / 2 : ℝ)) := by linarith
  have hsplit : q_A * X + Real.log ((N_star + 1 : ℕ) : ℝ) ≤
      (1 / (256 * C_R ^ 2)) * X * ε ^ (-(1 / 2 : ℝ)) := by
    calc q_A * X + Real.log ((N_star + 1 : ℕ) : ℝ)
        ≤ q_A * X + Real.log (2 * C_R) + ε ^ (-(1 / 4 : ℝ)) := by linarith
      _ ≤ q_A * X + q_A * X * ε ^ (-(1 / 4 : ℝ)) := by
          nlinarith [mul_le_mul_of_nonneg_left hε_q_ge1 hlog2CR.le]
      _ = (q_A * X) * (1 + ε ^ (-(1 / 4 : ℝ))) := by ring
      _ ≤ (((1 / (256 * C_R ^ 2)) / 2) * X) * (2 * ε ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul hqA_ub hfac_ub (by positivity) (by positivity)
      _ = (1 / (256 * C_R ^ 2)) * X * ε ^ (-(1 / 2 : ℝ)) := by ring
  dsimp only [u, X] at h2 hsplit ⊢; rw [neg_mul, neg_div]; linarith

/-- **Outer-shell direct frequency concentration.**
For $0 < \varepsilon \le 1$ and $v \ge \max(\mu(B_n), \varepsilon / (16 (N_\star + 1) 2^n))$,
Bernstein concentration bounds the deviation probability of $\hat{\mu}_\omega(B_n)$ by
$2 \exp(-q_A K \varepsilon^{\max(p, 2)}) / (N_\star + 1)$. -/
theorem fg_far_shell_prob_le {p n N_star K : ℕ} {ε C_R q_A v : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hCR_ge2 : 2 ≤ C_R) (hK : 0 < K)
    (h2n_le : (2 : ℝ) ^ n ≤ C_R * ε ^ (-(1 / 4 : ℝ)))
    (hN_card_le : ((N_star + 1 : ℕ) : ℝ) ≤ (2 * C_R) * ε ^ (-(1 / 4 : ℝ)))
    (hqA_far : 2 * q_A ≤ 1 / (256 * C_R ^ 2))
    (hqA_log : 2 * Real.log (2 * C_R) + 4 ≤ q_A * ((K : ℝ) * ε ^ max p 2))
    (hv_ge : ε / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n) ≤ v)
    (μ : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ]
    (hμ_le_v : μ.real (fgDyadicShell p n) ≤ v) :
    (Measure.pi fun _ : Fin K ↦ μ).real
      {ω | v ≤ |empiricalFreq (fgDyadicShell p n) ω - μ.real (fgDyadicShell p n)|} ≤
      2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) / ((N_star + 1 : ℕ) : ℝ) := by
  let X : ℝ := (K : ℝ) * ε ^ max p 2
  let u : ℝ := ε / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n)
  have hu_pos : 0 < u := by dsimp only [u]; positivity
  have hv_pos : 0 < v := hu_pos.trans_le hv_ge
  have hbern := measureReal_abs_empiricalFreq_sub_ge_le_bernstein μ
    (measurableSet_fgDyadicShell p n) hK hv_pos
  have hmax_le : max (μ.real (fgDyadicShell p n)) (v / 2) ≤ v := max_le hμ_le_v (by linarith)
  have h1 : -(K : ℝ) * v ^ 2 / (8 * max (μ.real (fgDyadicShell p n)) (v / 2)) ≤
      -(K : ℝ) * u / 8 := by
    rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
    calc (K : ℝ) * u / 8 ≤ (K : ℝ) * v / 8 := by nlinarith [Nat.cast_nonneg (α := ℝ) K]
      _ = (K : ℝ) * v ^ 2 / (8 * v) := by field_simp [hv_pos.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity)
          (mul_pos (by norm_num) (lt_of_lt_of_le (half_pos hv_pos) (le_max_right _ _)))
          (mul_le_mul_of_nonneg_left hmax_le (by norm_num))
  have hexp_le := h1.trans (fg_far_exp_le hε0 hε1 hCR_ge2 h2n_le hN_card_le hqA_far hqA_log)
  have hexp_div : Real.exp (-q_A * X - Real.log ((N_star + 1 : ℕ) : ℝ)) =
      Real.exp (-q_A * X) / ((N_star + 1 : ℕ) : ℝ) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity), div_eq_mul_inv]
  exact hbern.trans ((mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) zero_le_two).trans_eq
    (by rw [mul_div_assoc, hexp_div]))

private lemma supNorm_measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (s : Finset ι) (f : ι → Set α) :
    μ.real (⋃ i ∈ s, f i) ≤ ∑ i ∈ s, μ.real (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    exact (measureReal_union_le _ _).trans (add_le_add_right ih _)

private lemma fg_small_eps_event_subset
    {p : ℕ} {a A : ℝ} (ha : 1 < a) (_hA : 1 ≤ A)
    {μ : Measure (Fin p → ℝ)} [IsProbabilityMeasure μ]
    (hint : Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ)
    (hA_int : ∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A)
    (hμ_mom : TauCeti.HasFiniteMoment 1 μ)
    {n₀ N_star K : ℕ} [NeZero K]
    (_hn₀_bound : ∀ n : ℕ, n₀ < n →
      A * Real.exp (-((2 : ℝ) ^ (n - 1)) ^ a) ≤ 1 ∧
      A * Real.exp (-((2 : ℝ) ^ (n - 1)) ^ a) * (2 : ℝ) ^ ((p + 6) * n) * (n + 1 : ℝ) ^ 4 ≤ 1)
    {ε_raw : ℝ} (hεr0 : 0 < ε_raw)
    (hdet_tail : ∫ x in (Metric.closedBall (0 : Fin p → ℝ) ((2 : ℝ) ^ N_star))ᶜ, ‖x‖ ∂μ ≤
      (ε_raw / 2) / 8)
    (L₁ L₃ : Fin (N_star + 1) → ℕ)
    (hL₁_spec : ∀ n : Fin (N_star + 1),
      (2 : ℝ) ^ n.val / (2 : ℝ) ^ (L₁ n) ≤ (ε_raw / 2) / 16 ∧
      (L₁ n = 0 ∨ (2 : ℝ) ^ (L₁ n) ≤ 2 * (2 : ℝ) ^ n.val / ((ε_raw / 2) / 16)))
    (hL₃_spec : ∀ n : Fin (N_star + 1),
      (2 : ℝ) ^ n.val / (2 : ℝ) ^ (L₃ n) *
        (2 * (A * Real.exp (-((2 : ℝ) ^ (n.val - 1)) ^ a)) +
          (ε_raw / 2) / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n.val)) ≤
        (ε_raw / 2) / (16 * (n.val + 1 : ℝ) ^ 2) ∧
      (L₃ n = 0 ∨ (2 : ℝ) ^ (L₃ n) ≤
        2 * ((2 : ℝ) ^ n.val * (2 * (A * Real.exp (-((2 : ℝ) ^ (n.val - 1)) ^ a)) +
          (ε_raw / 2) / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n.val))) /
          ((ε_raw / 2) / (16 * (n.val + 1 : ℝ) ^ 2)))) :
    let ε : ℝ := ε_raw / 2
    let R_star : ℝ := (2 : ℝ) ^ N_star
    let p_bound : ℕ → ℝ := fun n ↦ A * Real.exp (-((2 : ℝ) ^ (n - 1)) ^ a)
    let u_far : Fin (N_star + 1) → ℝ := fun n ↦
      ε / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n.val)
    let S_in : Finset (Fin (N_star + 1)) :=
      Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n.val ≤ n₀)
    let S_out : Finset (Fin (N_star + 1)) :=
      Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n₀ < n.val)
    let S_mid : Finset (Fin (N_star + 1)) :=
      S_out.filter (fun n : Fin (N_star + 1) ↦ u_far n < p_bound n.val)
    let E_tail : Set (Fin K → (Fin p → ℝ)) :=
      {ω | ε / 8 < ∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂
        (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin p → ℝ))}
    let E_in : Fin (N_star + 1) → ℕ → Set (Fin K → (Fin p → ℝ)) := fun n m ↦
      {ω | fgInnerTol p n₀ ε (L₁ n) n.val m < dyadicCellL1Err μ n.val m ω}
    let E_mid : Fin (N_star + 1) → ℕ → Set (Fin K → (Fin p → ℝ)) := fun n m ↦
      {ω | fgMidTol p ε (L₃ n) n.val m < dyadicCellL1Err μ n.val m ω}
    let E_out : Fin (N_star + 1) → Set (Fin K → (Fin p → ℝ)) := fun n ↦
      {ω | max (p_bound n.val) (u_far n) ≤
        |empiricalFreq (fgDyadicShell p n.val) ω - μ.real (fgDyadicShell p n.val)|}
    {ω : Fin K → (Fin p → ℝ) | ENNReal.ofReal ε_raw <
      TauCeti.wassersteinEDist 1 μ
        (TauCeti.Probability.empiricalMeasureOfFintype ω)} ⊆
      E_tail ∪ (⋃ n ∈ S_in, ⋃ m ∈ Finset.range (L₁ n), E_in n m) ∪
        (⋃ n ∈ S_mid, ⋃ m ∈ Finset.range (L₃ n), E_mid n m) ∪
        (⋃ n ∈ S_out, E_out n) := by
  intro ε R_star p_bound u_far S_in S_out S_mid E_tail E_in E_mid E_out ω hω
  have hε0 : 0 < ε := half_pos hεr0
  by_contra hnot
  simp only [Set.mem_union, Set.mem_iUnion, exists_prop, not_or, not_exists,
    not_and, E_tail, E_in, E_mid, E_out, Set.mem_ofPred_eq, not_lt, not_le] at hω hnot
  rcases hnot with ⟨⟨⟨htail_ok, hin_ok⟩, hmid_ok⟩, hout_ok⟩
  let ν : Measure (Fin p → ℝ) :=
    (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin p → ℝ))
  have : IsProbabilityMeasure ν := by
    dsimp only [ν]; infer_instance
  have hν_mom : TauCeti.HasFiniteMoment 1 ν :=
    hasFiniteMoment_one_empirical measurable_edist ω
  have hfin_W : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
    (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist hμ_mom).1 hν_mom
  have hW_gt : ε_raw < (TauCeti.wassersteinEDist 1 ν μ).toReal := by
    rw [← TauCeti.wassersteinEDist_comm measurable_edist 1 μ ν]
    by_contra hle; push Not at hle
    have h1 : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal ε_raw :=
      (ENNReal.ofReal_toReal hfin_W) ▸ ENNReal.ofReal_le_ofReal hle
    exact not_lt_of_ge h1 hω
  have hkr := toReal_wassersteinEDist_one_le_sum_sSup_add_tail hμ_mom hν_mom
    (R_star := R_star) (B := fun n : Fin (N_star + 1) ↦ fgDyadicShell p n.val)
    (fun n ↦ measurableSet_fgDyadicShell p n.val)
    (fun i j hij ↦ pairwise_disjoint_fgDyadicShell p (Fin.val_ne_of_ne hij))
    (closedBall_subset_iUnion_fgDyadicShell p N_star)
  have hsum_in : ∑ n ∈ S_in, shellSupDiff μ ν n.val ≤ 3 * ε / 8 := by
    have h1 (n : Fin (N_star + 1)) (hn : n ∈ S_in) :
        shellSupDiff μ ν n.val ≤
          (∑ m ∈ Finset.range (L₁ n),
            ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgInnerTol p n₀ ε (L₁ n) n.val m) +
          (ε / 16) * (empiricalFreq (fgDyadicShell p n.val) ω +
            μ.real (fgDyadicShell p n.val)) := by
      refine (shellSupDiff_le_dyadicCellL1Err μ n.val (L₁ n) ω).trans ?_
      refine add_le_add ?_ ?_
      · exact Finset.sum_le_sum fun m hm ↦
          mul_le_mul_of_nonneg_left (hin_ok n hn m hm) (by positivity)
      · exact mul_le_mul_of_nonneg_right (hL₁_spec n).1
          (add_nonneg (empiricalFreq_nonneg _ _) measureReal_nonneg)
    have hdisj : (S_in : Set (Fin (N_star + 1))).Pairwise
        (Disjoint on fun n : Fin (N_star + 1) ↦ fgDyadicShell p n.val) :=
      fun _ _ _ _ hij ↦ pairwise_disjoint_fgDyadicShell p (Fin.val_ne_of_ne hij)
    have hmass_emp : ∑ n ∈ S_in, empiricalFreq (fgDyadicShell p n.val) ω ≤ 1 := by
      simp_rw [← measureReal_empiricalMeasureOfFintype_eq_empiricalFreq
        (measurableSet_fgDyadicShell p _) ω]
      rw [← measureReal_biUnion_finset hdisj (fun n _ ↦ measurableSet_fgDyadicShell p n.val)]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    have hmass_μ : ∑ n ∈ S_in, μ.real (fgDyadicShell p n.val) ≤ 1 := by
      rw [← measureReal_biUnion_finset hdisj (fun n _ ↦ measurableSet_fgDyadicShell p n.val)]
      exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
    calc ∑ n ∈ S_in, shellSupDiff μ ν n.val
        ≤ (∑ n ∈ S_in, ∑ m ∈ Finset.range (L₁ n),
            ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgInnerTol p n₀ ε (L₁ n) n.val m) +
          (ε / 16) * (∑ n ∈ S_in, empiricalFreq (fgDyadicShell p n.val) ω +
            ∑ n ∈ S_in, μ.real (fgDyadicShell p n.val)) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum S_in _ (ε / 16), ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum h1
      _ ≤ ε / 4 + (ε / 16) * (1 + 1) := by gcongr; exact sum_fgInnerTol_le hε0 L₁
      _ = 3 * ε / 8 := by ring
  have hsum_out : ∑ n ∈ S_out, shellSupDiff μ ν n.val ≤ 10 * ε / 16 := by
    let S_far : Finset (Fin (N_star + 1)) :=
      S_out.filter (fun n : Fin (N_star + 1) ↦ p_bound n.val ≤ u_far n)
    have hout_split : ∑ n ∈ S_out, shellSupDiff μ ν n.val =
        ∑ n ∈ S_mid, shellSupDiff μ ν n.val + ∑ n ∈ S_far, shellSupDiff μ ν n.val := by
      have hsplit := (Finset.sum_filter_add_sum_filter_not S_out
        (fun n : Fin (N_star + 1) ↦ p_bound n.val ≤ u_far n)
        (fun n : Fin (N_star + 1) ↦ shellSupDiff μ ν n.val)).symm.trans (add_comm _ _)
      refine hsplit.trans ?_
      dsimp only [S_mid, S_far]
      congr 1
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext n; simp [not_le]
    have hmid_bound : ∑ n ∈ S_mid, shellSupDiff μ ν n.val ≤ 7 * ε / 16 := by
      have h1 (n : Fin (N_star + 1)) (hn : n ∈ S_mid) :
          shellSupDiff μ ν n.val ≤
            (∑ m ∈ Finset.range (L₃ n),
              ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m) +
            3 * ε / (16 * (n.val + 1 : ℝ) ^ 2) := by
        have hn_out : n ∈ S_out := (Finset.mem_filter.1 hn).1
        have hn_gt : n₀ < n.val := (Finset.mem_filter.1 hn_out).2
        have hu_lt : u_far n < p_bound n.val := (Finset.mem_filter.1 hn).2
        have hv_eq : max (p_bound n.val) (u_far n) = p_bound n.val := max_eq_left hu_lt.le
        have hμ_le : μ.real (fgDyadicShell p n.val) ≤ p_bound n.val :=
          measureReal_fgDyadicShell_le (by linarith) hint hA_int (by omega)
        have hemp_le : empiricalFreq (fgDyadicShell p n.val) ω ≤ 2 * p_bound n.val := by
          have hdiff := hout_ok n hn_out
          rw [hv_eq, abs_lt] at hdiff; linarith
        refine (shellSupDiff_le_dyadicCellL1Err μ n.val (L₃ n) ω).trans ?_
        refine add_le_add ?_ ?_
        · exact Finset.sum_le_sum fun m hm ↦
            mul_le_mul_of_nonneg_left (hmid_ok n hn m hm) (by positivity)
        · have hrem : ((2 : ℝ) ^ n.val / (2 ^ (L₃ n) : ℝ)) *
              (empiricalFreq (fgDyadicShell p n.val) ω + μ.real (fgDyadicShell p n.val)) ≤
              3 * (((2 : ℝ) ^ n.val / (2 : ℝ) ^ (L₃ n)) *
                (2 * p_bound n.val + u_far n)) := by
            have hpos_f : 0 ≤ (2 : ℝ) ^ n.val / (2 : ℝ) ^ (L₃ n) := by positivity
            have hsum_le : empiricalFreq (fgDyadicShell p n.val) ω +
                μ.real (fgDyadicShell p n.val) ≤ 3 * (2 * p_bound n.val + u_far n) := by
              have : 0 < u_far n := by positivity
              linarith
            exact (mul_le_mul_of_nonneg_left hsum_le hpos_f).trans_eq (by ring)
          exact hrem.trans ((mul_le_mul_of_nonneg_left (hL₃_spec n).1 (by norm_num)).trans_eq
            (by ring))
      calc ∑ n ∈ S_mid, shellSupDiff μ ν n.val
          ≤ (∑ n ∈ S_mid, ∑ m ∈ Finset.range (L₃ n),
              ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m) +
            (3 * ε / 16) * ∑ n ∈ S_mid, ((n.val + 1 : ℝ) ^ (-2 : ℝ)) := by
            rw [Finset.mul_sum S_mid _ (3 * ε / 16), ← Finset.sum_add_distrib]
            refine Finset.sum_le_sum fun n hn ↦ (h1 n hn).trans_eq ?_
            congr 1
            rw [Real.rpow_neg (by positivity), div_eq_mul_inv, mul_inv]; norm_cast; ring
        _ ≤ (∑ n : Fin (N_star + 1), ∑ m ∈ Finset.range (L₃ n),
              ((2 : ℝ) ^ n.val / (2 ^ (m + 1) : ℝ)) * fgMidTol p ε (L₃ n) n.val m) +
            (3 * ε / 16) * ∑ n ∈ Finset.range (N_star + 1), ((n + 1 : ℝ) ^ (-2 : ℝ)) := by
            refine add_le_add
              (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦
                  mul_nonneg (by positivity) (fgMidTol_pos hε0).le)
              (mul_le_mul_of_nonneg_left
                ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  fun _ _ _ ↦ Real.rpow_nonneg (by positivity) _).trans_eq
                  (Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((k + 1 : ℝ) ^ (-2 : ℝ)))
                    (N_star + 1)))
                (by positivity))
        _ ≤ ε / 16 + (3 * ε / 16) * 2 := by
            gcongr
            · exact sum_fgMidTol_le hε0 L₃
            · exact sum_inv_sq_le _
        _ = 7 * ε / 16 := by ring
    have hfar_bound : ∑ n ∈ S_far, shellSupDiff μ ν n.val ≤ 3 * ε / 16 := by
      have h1 (n : Fin (N_star + 1)) (hn : n ∈ S_far) :
          shellSupDiff μ ν n.val ≤ 3 * ε / (16 * ((N_star + 1 : ℕ) : ℝ)) := by
        have hn_out : n ∈ S_out := (Finset.mem_filter.1 hn).1
        have hn_gt : n₀ < n.val := (Finset.mem_filter.1 hn_out).2
        have hpu : p_bound n.val ≤ u_far n := (Finset.mem_filter.1 hn).2
        have hv_eq : max (p_bound n.val) (u_far n) = u_far n := max_eq_right hpu
        have hμ_le : μ.real (fgDyadicShell p n.val) ≤ u_far n :=
          (measureReal_fgDyadicShell_le (by linarith) hint hA_int (by omega)).trans hpu
        have hemp_le : empiricalFreq (fgDyadicShell p n.val) ω ≤ 2 * u_far n := by
          have hdiff := hout_ok n hn_out
          rw [hv_eq, abs_lt] at hdiff; linarith
        refine (shellSupDiff_le_two_pow_mul μ n.val ω).trans ?_
        calc (2 : ℝ) ^ n.val *
              (empiricalFreq (fgDyadicShell p n.val) ω + μ.real (fgDyadicShell p n.val))
            ≤ (2 : ℝ) ^ n.val * (3 * u_far n) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 3 * ε / (16 * ((N_star + 1 : ℕ) : ℝ)) := by
              dsimp only [u_far]
              have h2n_ne : (2 : ℝ) ^ n.val ≠ 0 := by positivity
              have hN_ne : ((N_star + 1 : ℕ) : ℝ) ≠ 0 := by positivity
              field_simp [h2n_ne, hN_ne]
      calc ∑ n ∈ S_far, shellSupDiff μ ν n.val
          ≤ ∑ _ ∈ S_far, 3 * ε / (16 * ((N_star + 1 : ℕ) : ℝ)) := Finset.sum_le_sum h1
        _ = (S_far.card : ℝ) * (3 * ε / (16 * ((N_star + 1 : ℕ) : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((N_star + 1 : ℕ) : ℝ) * (3 * ε / (16 * ((N_star + 1 : ℕ) : ℝ))) := by
            have hcard : S_far.card ≤ N_star + 1 :=
              (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)
        _ = 3 * ε / 16 := by
            have hN_ne : ((N_star + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hN_ne]
    rw [hout_split]; linarith
  have hsum_all : ∑ n : Fin (N_star + 1), shellSupDiff μ ν n.val ≤ 16 * ε / 16 := by
    have hsplit : ∑ n : Fin (N_star + 1), shellSupDiff μ ν n.val =
        ∑ n ∈ S_in, shellSupDiff μ ν n.val + ∑ n ∈ S_out, shellSupDiff μ ν n.val := by
      exact (Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun n : Fin (N_star + 1) ↦ n.val ≤ n₀) _).symm.trans (by
        congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext n; simp [S_out])
    rw [hsplit]; linarith
  have htot : (TauCeti.wassersteinEDist 1 ν μ).toReal ≤ 5 * ε / 4 := by
    have hkr' : (TauCeti.wassersteinEDist 1 ν μ).toReal ≤
        (∑ n : Fin (N_star + 1), shellSupDiff μ ν n.val) +
          ((∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂ν) +
            (∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂μ)) := by
      simpa only [shellSupDiff_def, add_assoc] using hkr
    linarith
  dsimp only [ε] at htot
  linarith

private lemma fg_outer_shell_union_prob_le {p N_star K : ℕ} {ε C_R q_A : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hCR_ge2 : 2 ≤ C_R) (hK : 0 < K)
    (hN_upper : (2 : ℝ) ^ N_star ≤ C_R * ε ^ (-(1 / 4 : ℝ)))
    (hN_card_le : ((N_star + 1 : ℕ) : ℝ) ≤ 2 * C_R * ε ^ (-(1 / 4 : ℝ)))
    (hqA_far : 2 * q_A ≤ 1 / (256 * C_R ^ 2))
    (hqAX_far : 2 * Real.log (2 * C_R) + 4 ≤ q_A * ((K : ℝ) * ε ^ max p 2))
    (μ : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ]
    (p_bound : ℕ → ℝ) (S_out : Finset (Fin (N_star + 1)))
    (hμ_le : ∀ n ∈ S_out, μ.real (fgDyadicShell p n.val) ≤ p_bound n.val) :
    (Measure.pi fun _ : Fin K ↦ μ).real
      (⋃ n ∈ S_out, {ω | max (p_bound n.val)
        (ε / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n.val)) ≤
          |empiricalFreq (fgDyadicShell p n.val) ω - μ.real (fgDyadicShell p n.val)|}) ≤
      2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) := by
  let P : Measure (Fin K → (Fin p → ℝ)) := Measure.pi fun _ : Fin K ↦ μ
  let u_far : Fin (N_star + 1) → ℝ := fun n ↦ ε / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n.val)
  let E_out : Fin (N_star + 1) → Set (Fin K → (Fin p → ℝ)) := fun n ↦
    {ω | max (p_bound n.val) (u_far n) ≤
      |empiricalFreq (fgDyadicShell p n.val) ω - μ.real (fgDyadicShell p n.val)|}
  have hstep1 := supNorm_measureReal_biUnion_finset_le P S_out E_out
  have hstep2 (n : Fin (N_star + 1)) (hn : n ∈ S_out) :
      P.real (E_out n) ≤
        2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) / ((N_star + 1 : ℕ) : ℝ) := by
    have h2n_le : (2 : ℝ) ^ n.val ≤ C_R * ε ^ (-(1 / 4 : ℝ)) :=
      (pow_le_pow_right₀ one_le_two (Nat.lt_succ_iff.1 n.isLt)).trans hN_upper
    rcases le_total (p_bound n.val) (u_far n) with hpu | hup
    · have hE_eq : E_out n = {ω | ε / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n.val) ≤
          |empiricalFreq (fgDyadicShell p n.val) ω - μ.real (fgDyadicShell p n.val)|} := by
        ext ω; simp only [E_out, Set.mem_ofPred_eq, max_eq_right hpu, u_far]
      rw [hE_eq]
      exact fg_far_shell_prob_le hε0 hε1 hCR_ge2 hK h2n_le hN_card_le hqA_far
        hqAX_far le_rfl μ ((hμ_le n hn).trans hpu)
    · have hv_pos : 0 < p_bound n.val := lt_of_lt_of_le (by dsimp only [u_far]; positivity) hup
      have hE_eq : E_out n = {ω | p_bound n.val ≤
          |empiricalFreq (fgDyadicShell p n.val) ω - μ.real (fgDyadicShell p n.val)|} := by
        ext ω; simp only [E_out, Set.mem_ofPred_eq, max_eq_left hup]
      rw [hE_eq]
      have hbern := measureReal_abs_empiricalFreq_sub_ge_le_bernstein μ
        (measurableSet_fgDyadicShell p n.val) hK hv_pos
      have hmax : max (μ.real (fgDyadicShell p n.val)) (p_bound n.val / 2) ≤ p_bound n.val :=
        max_le (hμ_le n hn) (by linarith)
      have hu_pos : 0 < u_far n := by dsimp only [u_far]; positivity
      have hexp_mon :
          -(K : ℝ) * (p_bound n.val) ^ 2 /
              (8 * max (μ.real (fgDyadicShell p n.val)) (p_bound n.val / 2)) ≤
            -(K : ℝ) * (u_far n) ^ 2 / (8 * u_far n) := by
        calc -(K : ℝ) * (p_bound n.val) ^ 2 /
                (8 * max (μ.real (fgDyadicShell p n.val)) (p_bound n.val / 2))
            = (-(K : ℝ) * (p_bound n.val) ^ 2) *
                (8 * max (μ.real (fgDyadicShell p n.val)) (p_bound n.val / 2))⁻¹ :=
              div_eq_mul_inv _ _
          _ ≤ (-(K : ℝ) * (p_bound n.val) ^ 2) * (8 * p_bound n.val)⁻¹ := by
              refine mul_le_mul_of_nonpos_left ?_
                (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Nat.cast_nonneg K)) (sq_nonneg _))
              exact inv_anti₀
                (mul_pos (by norm_num) (lt_of_lt_of_le (half_pos hv_pos) (le_max_right _ _)))
                (mul_le_mul_of_nonneg_left hmax (by norm_num))
          _ = -(K : ℝ) * (p_bound n.val) ^ 2 / (8 * p_bound n.val) := (div_eq_mul_inv _ _).symm
          _ = -(K : ℝ) * p_bound n.val / 8 := by
              rw [sq, ← mul_assoc, mul_div_mul_right _ _ hv_pos.ne']
          _ ≤ -(K : ℝ) * u_far n / 8 := by
              rw [neg_mul, neg_div, neg_mul, neg_div, neg_le_neg_iff]
              exact div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg K)) (by norm_num)
          _ = -(K : ℝ) * (u_far n) ^ 2 / (8 * u_far n) := by
              rw [sq, ← mul_assoc, mul_div_mul_right _ _ hu_pos.ne']
      have hexp_far : -(K : ℝ) * (u_far n) ^ 2 / (8 * u_far n) ≤
          -q_A * ((K : ℝ) * ε ^ max p 2) - Real.log ((N_star + 1 : ℕ) : ℝ) := by
        have hdiv_eq : -(K : ℝ) * (u_far n) ^ 2 / (8 * u_far n) = -(K : ℝ) * u_far n / 8 := by
          rw [sq, ← mul_assoc, mul_div_mul_right _ _ hu_pos.ne']
        rw [hdiv_eq]
        exact fg_far_exp_le hε0 hε1 hCR_ge2 h2n_le hN_card_le hqA_far hqAX_far
      have hexp_div : Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2) - Real.log ((N_star + 1 : ℕ) : ℝ)) =
          Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) / ((N_star + 1 : ℕ) : ℝ) := by
        rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log (by positivity),
          div_eq_mul_inv]
      exact hbern.trans ((mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.2 (hexp_mon.trans hexp_far)) zero_le_two).trans_eq
        (by rw [mul_div_assoc, hexp_div]))
  calc P.real (⋃ n ∈ S_out, E_out n)
      ≤ ∑ _ ∈ S_out, 2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) / ((N_star + 1 : ℕ) : ℝ) :=
        hstep1.trans (Finset.sum_le_sum hstep2)
    _ = (S_out.card : ℝ) *
          (2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) / ((N_star + 1 : ℕ) : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((N_star + 1 : ℕ) : ℝ) *
          (2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) / ((N_star + 1 : ℕ) : ℝ)) := by
        have hcard : S_out.card ≤ N_star + 1 :=
          (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard) (by positivity)
    _ = 2 * Real.exp (-q_A * ((K : ℝ) * ε ^ max p 2)) := by
        have hne : ((N_star + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp [hne]

/-- **Main small-radius ($\varepsilon \in (0, 1]$) Fournier–Guillin concentration bound.**
For $p \ge 1$ ($p \ne 2$), $a > 1$, and $A \ge 1$, there exist constants $c > 1$ and $q > 0$
depending only on $(p, a, A)$ such that for every Borel probability measure $\mu$ on
$\mathrm{Fin}\,p \to \mathbb{R}$ with $\int \exp(\lVert x \rVert_\infty^a)\,d\mu(x) \le A$, every
$K \ge 1$, and every $0 < \varepsilon \le 1$,
$$(\mu^{\otimes K})\bigl\{\omega : W_1(\mu, \hat{\mu}_\omega) > \varepsilon\bigr\}
  \le c \exp(-q K \varepsilon^{\max(p, 2)}).$$ -/
theorem exists_fournierGuillin_supNorm_small_eps
    {p : ℕ} (hp : p ≠ 2) {a A : ℝ} (ha : 1 < a) (hA : 1 ≤ A) :
    ∃ c q : ℝ, 1 < c ∧ 0 < q ∧
      ∀ (μ : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ],
        Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ →
        (∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A) →
        ∀ {K : ℕ} [NeZero K], ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
          (Measure.pi fun _ : Fin K ↦ μ).real
            {ω | ENNReal.ofReal ε <
              TauCeti.wassersteinEDist 1 μ
                (TauCeti.Probability.empiricalMeasureOfFintype ω)} ≤
            c * Real.exp (-q * (K : ℝ) * ε ^ max p 2) := by
  by_cases hp0 : p = 0
  · subst hp0
    refine ⟨2, 1, by norm_num, zero_lt_one, fun μ _ _ _ {K} _ {ε} _ _ ↦ ?_⟩
    have hemp_eq : ∀ ω : Fin K → (Fin 0 → ℝ),
        (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin 0 → ℝ)) = μ := by
      intro ω; ext s _
      rcases Set.eq_empty_or_nonempty s with rfl | ⟨x, hx⟩
      · simp
      · have hs : s = Set.univ := by
          ext y; rw [Subsingleton.elim y x]; simp [hx]
        rw [hs, measure_univ, measure_univ]
    have hevent : {ω : Fin K → (Fin 0 → ℝ) | ENNReal.ofReal ε <
        TauCeti.wassersteinEDist 1 μ
          (TauCeti.Probability.empiricalMeasureOfFintype ω)} = ∅ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, hemp_eq ω,
        TauCeti.wassersteinEDist_self_of_measurable_edist measurable_edist]
      exact bot_le
    rw [hevent, measureReal_empty]; positivity
  · have hp_pos : 1 ≤ p := Nat.pos_of_ne_zero hp0
    let d : ℕ := max p 2
    obtain ⟨N₀_min, hN₀_min⟩ := exists_nat_rpow_sub_one_ge ha
    let C_R : ℝ := max ((2 : ℝ) ^ N₀_min) (16 * (16 * A) ^ ((1 / 4 : ℝ)))
    have hCR_ge2 : 2 ≤ C_R :=
      (by simpa using pow_le_pow_right₀ one_le_two hN₀_min.1 : (2 : ℝ) ≤ (2 : ℝ) ^ N₀_min).trans
        (le_max_left _ _)
    obtain ⟨n₀, hn₀_pos, hn₀_bound⟩ := exists_outer_shell_cutoff p ha hA
    let p_bound : ℕ → ℝ := fun n ↦ A * Real.exp (-((2 : ℝ) ^ (n - 1)) ^ a)
    let c_p : ℝ := 1 / (32 * ((n₀ + 1 : ℕ) : ℝ))
    let q_inner : ℝ := if p = 1 then (1 / 32768 : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) * n₀)
      else (1 / 2 : ℝ) * (c_p ^ 2 / (32 : ℝ) ^ (p - 2)) * (2 : ℝ) ^ (-(p : ℝ) * n₀)
    let q_far : ℝ := 1 / (256 * C_R ^ 2)
    let q_mid_tree : ℝ := if p = 1 then min ((1 / 384 : ℝ) ^ 2 / 8) ((1 / 1536 : ℝ) / 32)
      else min ((1 / 896 : ℝ) ^ 2 / (8 * (128 : ℝ) ^ (p + 1)))
        ((1 / 3584 : ℝ) / (128 : ℝ) ^ (p + 1))
    obtain ⟨q_A, hqA_pos, hqA_le16, hqA_in, hqA_mid, hqA_far⟩ :
        ∃ q_A : ℝ, 0 < q_A ∧ q_A ≤ 1 / 16 ∧
          (2 * q_A ≤ if p = 1 then (1 / 32768 : ℝ) * (2 : ℝ) ^ (-(3 : ℝ) * n₀)
            else (1 / 2 : ℝ) * (c_p ^ 2 / (32 : ℝ) ^ (p - 2)) * (2 : ℝ) ^ (-(p : ℝ) * n₀)) ∧
          (2 * q_A ≤ if p = 1 then min ((1 / 384 : ℝ) ^ 2 / 8) ((1 / 1536 : ℝ) / 32)
            else min ((1 / 896 : ℝ) ^ 2 / (8 * (128 : ℝ) ^ (p + 1)))
              ((1 / 3584 : ℝ) / (128 : ℝ) ^ (p + 1))) ∧
          (2 * q_A ≤ 1 / (256 * C_R ^ 2)) := by
      let q₀ : ℝ := min (1 / 16 : ℝ) (min q_inner (min q_far q_mid_tree))
      have hq₀_pos : 0 < q₀ := by
        dsimp only [q₀, q_inner, q_far, q_mid_tree, c_p]; split_ifs <;> positivity
      refine ⟨q₀ / 2, half_pos hq₀_pos, ?_, ?_, ?_, ?_⟩
      · have : q₀ ≤ 1 / 16 := min_le_left _ _; linarith
      · have : q₀ ≤ q_inner := (min_le_right _ _).trans (min_le_left _ _)
        dsimp only [q_inner] at this; linarith
      · have : q₀ ≤ q_mid_tree :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
        dsimp only [q_mid_tree] at this; linarith
      · have : q₀ ≤ q_far :=
          (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        dsimp only [q_far] at this; linarith
    let q_fin : ℝ := q_A * ((1 / 2 : ℝ) ^ d)
    have hq_fin_pos : 0 < q_fin := by dsimp only [q_fin]; positivity
    let M₁ : ℝ := max 1 ((4 * Real.log 2 + 8 + 4 * Real.log (2 * C_R)) / (2 * q_A))
    let c_A : ℝ := Real.exp (q_A * M₁) + 2 * ((n₀ + 1 : ℕ) : ℝ) + 12
    have hcA_gt1 : 1 < c_A := by
      have : 0 < Real.exp (q_A * M₁) := Real.exp_pos _
      have : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
      linarith
    have hM1_ge1 : 1 ≤ M₁ := le_max_left _ _
    have hM1_ge2 : (4 * Real.log 2 + 8 + 4 * Real.log (2 * C_R)) / (2 * q_A) ≤ M₁ :=
      le_max_right _ _
    have hcA_ge : Real.exp (q_A * M₁) + 2 * ((n₀ + 1 : ℕ) : ℝ) + 12 ≤ c_A := le_rfl
    clear_value q_inner q_far q_mid_tree M₁ c_A
    refine ⟨c_A, q_fin, hcA_gt1, hq_fin_pos, fun μ _ hint hA_int {K} _ {ε_raw} hεr0 hεr1 ↦ ?_⟩
    have hK : 0 < K := NeZero.pos K
    let P : Measure (Fin K → (Fin p → ℝ)) := Measure.pi fun _ : Fin K ↦ μ
    let ε : ℝ := ε_raw / 2
    have hε0 : 0 < ε := half_pos hεr0
    have hε1 : ε ≤ 1 := by dsimp only [ε]; linarith
    let X : ℝ := (K : ℝ) * ε ^ d
    have hX_eq : -q_fin * (K : ℝ) * ε_raw ^ max p 2 = -q_A * X := by
      dsimp only [q_fin, X, ε, d]
      rw [div_pow, div_eq_mul_inv, div_pow, div_eq_mul_inv]; ring
    rw [hX_eq]
    by_cases hsmall : X ≤ M₁
    · have hexp_ge : Real.exp (-q_A * M₁) ≤ Real.exp (-q_A * X) :=
        Real.exp_le_exp.2 (by nlinarith)
      have hc_ge : Real.exp (q_A * M₁) + 1 ≤ c_A := by
        have : (0 : ℝ) < ((n₀ + 1 : ℕ) : ℝ) := by positivity
        linarith
      have hunit : (Real.exp (q_A * M₁) + 1) * Real.exp (-q_A * M₁) =
          1 + Real.exp (-q_A * M₁) := by
        rw [add_mul, ← Real.exp_add, show q_A * M₁ + -q_A * M₁ = 0 by ring, Real.exp_zero, one_mul]
      have h1_le : 1 ≤ c_A * Real.exp (-q_A * X) := by
        calc (1 : ℝ) ≤ 1 + Real.exp (-q_A * M₁) := by linarith [(Real.exp_pos (-q_A * M₁)).le]
          _ = (Real.exp (q_A * M₁) + 1) * Real.exp (-q_A * M₁) := hunit.symm
          _ ≤ c_A * Real.exp (-q_A * X) :=
              mul_le_mul hc_ge hexp_ge (Real.exp_pos _).le (by positivity)
      exact ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ).trans h1_le
    · push Not at hsmall
      have hqAX_big : 2 * Real.log 2 + 4 + 2 * Real.log (2 * C_R) ≤ q_A * X := by
        have h1 : (4 * Real.log 2 + 8 + 4 * Real.log (2 * C_R)) / (2 * q_A) ≤ X :=
          hM1_ge2.trans hsmall.le
        have h2 := (div_le_iff₀ (by positivity : 0 < 2 * q_A)).1 h1
        linarith
      obtain ⟨N_star, hN_pos, hN_log, hN_sub1, hN_upper⟩ :=
        exists_truncation_scale ha hA hε0 hε1 N₀_min hN₀_min
      let R_star : ℝ := (2 : ℝ) ^ N_star
      have hR_ge2 : 2 ≤ R_star := by
        simpa [R_star] using pow_le_pow_right₀ one_le_two hN_pos
      have hR_pos : 0 < R_star := by linarith
      have hN_card_le : ((N_star + 1 : ℕ) : ℝ) ≤ (2 * C_R) * ε ^ (-(1 / 4 : ℝ)) := by
        have hnat : N_star + 1 ≤ 2 * 2 ^ N_star := by
          have := Nat.lt_two_pow_self (n := N_star); omega
        have h1 : ((N_star + 1 : ℕ) : ℝ) ≤ 2 * R_star := by dsimp only [R_star]; exact_mod_cast hnat
        calc ((N_star + 1 : ℕ) : ℝ) ≤ 2 * R_star := h1
          _ ≤ 2 * (C_R * ε ^ (-(1 / 4 : ℝ))) := mul_le_mul_of_nonneg_left hN_upper zero_le_two
          _ = (2 * C_R) * ε ^ (-(1 / 4 : ℝ)) := by ring
      have hA_tail : A * Real.exp (-R_star ^ a / 2) ≤ ε / 16 := by
        have h2 : 16 * A / ε ≤ Real.exp (R_star ^ a / 2) :=
          (Real.log_le_iff_le_exp (div_pos (by positivity) hε0)).1 (by linarith)
        rw [neg_div, Real.exp_neg]
        have hA_ne : A ≠ 0 := by linarith
        calc A * (Real.exp (R_star ^ a / 2))⁻¹ ≤ A * (16 * A / ε)⁻¹ := by gcongr
          _ = ε / 16 := by field_simp [hA_ne, hε0.ne']
      have hdet_tail :
          ∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂μ ≤ ε / 8 := by
        calc ∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂μ
            ≤ 2 * A * Real.exp (-R_star ^ a / 2) :=
              setIntegral_norm_gt_closedBall_le μ ha hint hA_int (by linarith)
          _ ≤ ε / 8 := by linarith
      let E_tail : Set (Fin K → (Fin p → ℝ)) :=
        {ω | ε / 8 < ∫ x in (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ, ‖x‖ ∂
          (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin p → ℝ))}
      have hemp_tail_prob : P.real E_tail ≤ Real.exp (-q_A * X) := by
        have hsub_ev : E_tail ⊆ {ω : Fin K → (Fin p → ℝ) | ε / 8 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K,
            (Metric.closedBall (0 : Fin p → ℝ) R_star)ᶜ.indicator (fun x ↦ ‖x‖) (ω k)} := by
          intro ω hω
          simp only [E_tail, Set.mem_ofPred_eq] at hω ⊢
          rw [← setIntegral_norm_empiricalMeasureOfFintype measurableSet_closedBall.compl ω]
          exact hω.le
        have hεd_le : ε ^ d ≤ ε := by
          simpa using pow_le_pow_of_le_one hε0.le hε1 (by omega : 1 ≤ d)
        have hexp_le : -(1 / 2 : ℝ) * (K : ℝ) * (ε / 8) * R_star ^ (a - 1) +
            (K : ℝ) * A * Real.exp (-R_star ^ a / 2) ≤ -q_A * X := by
          have h1 : (K : ℝ) * A * Real.exp (-R_star ^ a / 2) ≤ (K : ℝ) * (ε / 16) := by
            calc (K : ℝ) * A * Real.exp (-R_star ^ a / 2)
                = (K : ℝ) * (A * Real.exp (-R_star ^ a / 2)) := by ring
              _ ≤ (K : ℝ) * (ε / 16) := mul_le_mul_of_nonneg_left hA_tail (Nat.cast_nonneg K)
          have h2 : (1 / 16 : ℝ) * (K : ℝ) * ε ≤
              (1 / 16 : ℝ) * (K : ℝ) * ε * R_star ^ (a - 1) - (1 / 16 : ℝ) * (K : ℝ) * ε := by
            have := mul_le_mul_of_nonneg_left (by linarith : 1 ≤ R_star ^ (a - 1) - 1)
              (by positivity : 0 ≤ (1 / 16 : ℝ) * (K : ℝ) * ε)
            linarith
          have h3 : q_A * X ≤ (1 / 16 : ℝ) * (K : ℝ) * ε := by
            calc q_A * ((K : ℝ) * ε ^ d)
                ≤ (1 / 16 : ℝ) * ((K : ℝ) * ε) :=
                  mul_le_mul hqA_le16 (mul_le_mul_of_nonneg_left hεd_le (Nat.cast_nonneg K))
                    (by positivity) (by norm_num)
              _ = (1 / 16 : ℝ) * (K : ℝ) * ε := by ring
          linarith
        exact (measureReal_mono hsub_ev).trans
          ((measureReal_empirical_tail_norm_ge_le μ ha hint hA_int hR_pos hK).trans
            (Real.exp_le_exp.2 hexp_le))
      have hμ_mom : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_exp_rpow ha hint
      let u_far : Fin (N_star + 1) → ℝ := fun n ↦
        ε / (16 * ((N_star + 1 : ℕ) : ℝ) * (2 : ℝ) ^ n.val)
      have hL₁_ex : ∀ n : Fin (N_star + 1),
          ∃ L : ℕ, (2 : ℝ) ^ n.val / (2 : ℝ) ^ L ≤ ε / 16 ∧
            (L = 0 ∨ (2 : ℝ) ^ L ≤ 2 * (2 : ℝ) ^ n.val / (ε / 16)) :=
        fun _ ↦ exists_dyadic_depth_bound (by positivity)
      let L₁ : Fin (N_star + 1) → ℕ := fun n ↦ Classical.choose (hL₁_ex n)
      have hL₁_spec (n : Fin (N_star + 1)) := Classical.choose_spec (hL₁_ex n)
      have hL₃_ex : ∀ n : Fin (N_star + 1),
          ∃ L : ℕ,
            (2 : ℝ) ^ n.val / (2 : ℝ) ^ L * (2 * p_bound n.val + u_far n) ≤
              ε / (16 * (n.val + 1 : ℝ) ^ 2) ∧
            (L = 0 ∨ (2 : ℝ) ^ L ≤
              2 * ((2 : ℝ) ^ n.val * (2 * p_bound n.val + u_far n)) /
                (ε / (16 * (n.val + 1 : ℝ) ^ 2))) := by
        intro n
        simpa only [mul_div_right_comm] using
          exists_dyadic_depth_bound (R := (2 : ℝ) ^ n.val * (2 * p_bound n.val + u_far n))
            (T := ε / (16 * (n.val + 1 : ℝ) ^ 2)) (by positivity)
      let L₃ : Fin (N_star + 1) → ℕ := fun n ↦ Classical.choose (hL₃_ex n)
      have hL₃_spec (n : Fin (N_star + 1)) := Classical.choose_spec (hL₃_ex n)
      let S_in : Finset (Fin (N_star + 1)) :=
        Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n.val ≤ n₀)
      let S_out : Finset (Fin (N_star + 1)) :=
        Finset.univ.filter (fun n : Fin (N_star + 1) ↦ n₀ < n.val)
      let S_mid : Finset (Fin (N_star + 1)) :=
        S_out.filter (fun n : Fin (N_star + 1) ↦ u_far n < p_bound n.val)
      let E_in : Fin (N_star + 1) → ℕ → Set (Fin K → (Fin p → ℝ)) := fun n m ↦
        {ω | fgInnerTol p n₀ ε (L₁ n) n.val m < dyadicCellL1Err μ n.val m ω}
      let E_mid : Fin (N_star + 1) → ℕ → Set (Fin K → (Fin p → ℝ)) := fun n m ↦
        {ω | fgMidTol p ε (L₃ n) n.val m < dyadicCellL1Err μ n.val m ω}
      let v_out : Fin (N_star + 1) → ℝ := fun n ↦ max (p_bound n.val) (u_far n)
      let E_out : Fin (N_star + 1) → Set (Fin K → (Fin p → ℝ)) := fun n ↦
        {ω | v_out n ≤ |empiricalFreq (fgDyadicShell p n.val) ω - μ.real (fgDyadicShell p n.val)|}
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      have hlog2_lt1 : Real.log 2 < 1 := by
        have := Real.log_lt_sub_one_of_pos zero_lt_two (by norm_num); linarith
      have hlog2CR_pos : 0 < Real.log (2 * C_R) := Real.log_pos (by linarith)
      have hE_in_prob : P.real (⋃ n ∈ S_in, ⋃ m ∈ Finset.range (L₁ n), E_in n m) ≤
          2 * ((n₀ + 1 : ℕ) : ℝ) * Real.exp (-q_A * X) := by
        have hstep1 : P.real (⋃ n ∈ S_in, ⋃ m ∈ Finset.range (L₁ n), E_in n m) ≤
            ∑ n ∈ S_in, P.real (⋃ m ∈ Finset.range (L₁ n), E_in n m) :=
          supNorm_measureReal_biUnion_finset_le P S_in _
        have hstep2 (n : Fin (N_star + 1)) (hn : n ∈ S_in) :
            P.real (⋃ m ∈ Finset.range (L₁ n), E_in n m) ≤ 2 * Real.exp (-q_A * X) := by
          refine (supNorm_measureReal_biUnion_finset_le P (Finset.range (L₁ n)) (E_in n)).trans ?_
          have hL₁_ub : ε * (2 : ℝ) ^ ((L₁ n : ℝ) - n.val) ≤ 32 := by
            rcases (hL₁_spec n).2 with h0 | hub
            · have hle := (hL₁_spec n).1
              rw [h0, pow_zero, div_one] at hle
              have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n.val := one_le_pow₀ one_le_two
              linarith
            · have hmul : ε * (2 : ℝ) ^ (L₁ n) ≤ 32 * (2 : ℝ) ^ n.val := by
                have hub' : (2 : ℝ) ^ (L₁ n) ≤ 2 * (2 : ℝ) ^ n.val / (ε / 16) := hub
                have h1 : (2 : ℝ) ^ (L₁ n) * (ε / 16) ≤
                    (2 * (2 : ℝ) ^ n.val / (ε / 16)) * (ε / 16) :=
                  mul_le_mul_of_nonneg_right hub' (by positivity)
                have h2 : (2 * (2 : ℝ) ^ n.val / (ε / 16)) * (ε / 16) = 2 * (2 : ℝ) ^ n.val :=
                  div_mul_cancel₀ _ (by positivity)
                linarith
              have hsplit : (2 : ℝ) ^ (L₁ n) =
                  (2 : ℝ) ^ (n.val : ℝ) * (2 : ℝ) ^ ((L₁ n : ℝ) - n.val) := by
                rw [← Real.rpow_natCast, ← Real.rpow_add zero_lt_two]; congr 1; ring
              rw [hsplit, Real.rpow_natCast] at hmul
              nlinarith [show (0 : ℝ) < (2 : ℝ) ^ n.val by positivity]
          have hqAX_in : 2 * Real.log 2 ≤ q_A * X := by linarith
          have hm (m : ℕ) (hm_mem : m ∈ Finset.range (L₁ n)) :
              P.real (E_in n m) ≤ 2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (m + 1)) :=
            fg_inner_level_prob_le hp0 hp (Finset.mem_filter.1 hn).2 (Finset.mem_range.1 hm_mem)
              hε0 hL₁_ub hK hqA_in hqAX_in μ
          calc ∑ m ∈ Finset.range (L₁ n), P.real (E_in n m)
              ≤ ∑ m ∈ Finset.range (L₁ n),
                  2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (m + 1)) := Finset.sum_le_sum hm
            _ = 2 * Real.exp (-q_A * X) *
                  ∑ m ∈ Finset.range (L₁ n), ((1 / 2 : ℝ) ^ (m + 1)) := by rw [← Finset.mul_sum]
            _ ≤ 2 * Real.exp (-q_A * X) * 1 :=
                mul_le_mul_of_nonneg_left (sum_half_pow_succ_le _) (by positivity)
            _ = 2 * Real.exp (-q_A * X) := mul_one _
        have hcard_le : S_in.card ≤ n₀ + 1 := by
          have hsub : S_in.image Fin.val ⊆ Finset.range (n₀ + 1) := by
            intro x hx
            rcases Finset.mem_image.1 hx with ⟨n, hn, rfl⟩
            exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.mem_filter.1 hn).2)
          rw [← Finset.card_image_of_injective _ Fin.val_injective]
          exact (Finset.card_le_card hsub).trans_eq (Finset.card_range _)
        calc P.real (⋃ n ∈ S_in, ⋃ m ∈ Finset.range (L₁ n), E_in n m)
            ≤ ∑ _ ∈ S_in, 2 * Real.exp (-q_A * X) := hstep1.trans (Finset.sum_le_sum hstep2)
          _ = (S_in.card : ℝ) * (2 * Real.exp (-q_A * X)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((n₀ + 1 : ℕ) : ℝ) * (2 * Real.exp (-q_A * X)) :=
              mul_le_mul_of_nonneg_right (Nat.cast_le.2 hcard_le) (by positivity)
          _ = 2 * ((n₀ + 1 : ℕ) : ℝ) * Real.exp (-q_A * X) := by ring
      have hE_mid_prob : P.real (⋃ n ∈ S_mid, ⋃ m ∈ Finset.range (L₃ n), E_mid n m) ≤
          2 * Real.exp (-q_A * X) := by
        have hstep1 := supNorm_measureReal_biUnion_finset_le P S_mid
          (fun n ↦ ⋃ m ∈ Finset.range (L₃ n), E_mid n m)
        have hstep2 (n : Fin (N_star + 1)) (hn : n ∈ S_mid) :
            P.real (⋃ m ∈ Finset.range (L₃ n), E_mid n m) ≤
              2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (n.val + 1)) := by
          cases hL3 : L₃ n with
          | zero =>
            rw [Finset.range_zero]
            simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, measureReal_empty]
            positivity
          | succ L =>
            refine (supNorm_measureReal_biUnion_finset_le P (Finset.range (L + 1))
              (E_mid n)).trans ?_
            have hn_gt : n₀ < n.val := (Finset.mem_filter.1 (Finset.mem_filter.1 hn).1).2
            have hu_lt : u_far n < p_bound n.val := (Finset.mem_filter.1 hn).2
            have hL3_ub : (2 : ℝ) ^ (L + 1) ≤
                96 * (n.val + 1 : ℝ) ^ 2 * (2 : ℝ) ^ n.val * p_bound n.val / ε := by
              have hspec : L + 1 = 0 ∨ (2 : ℝ) ^ (L + 1) ≤
                  2 * ((2 : ℝ) ^ n.val * (2 * p_bound n.val + u_far n)) /
                    (ε / (16 * (n.val + 1 : ℝ) ^ 2)) := hL3 ▸ (hL₃_spec n).2
              rcases hspec with h0 | hub
              · omega
              · have hnum : 2 * ((2 : ℝ) ^ n.val * (2 * p_bound n.val + u_far n)) ≤
                    3 * (2 * p_bound n.val) * (2 : ℝ) ^ n.val := by
                  calc 2 * ((2 : ℝ) ^ n.val * (2 * p_bound n.val + u_far n))
                      ≤ 2 * ((2 : ℝ) ^ n.val * (2 * p_bound n.val + p_bound n.val)) := by
                        gcongr
                    _ = 3 * (2 * p_bound n.val) * (2 : ℝ) ^ n.val := by ring
                have hdiv : 2 * ((2 : ℝ) ^ n.val * (2 * p_bound n.val + u_far n)) /
                    (ε / (16 * (n.val + 1 : ℝ) ^ 2)) ≤
                    (3 * (2 * p_bound n.val) * (2 : ℝ) ^ n.val) /
                      (ε / (16 * (n.val + 1 : ℝ) ^ 2)) :=
                  div_le_div_of_nonneg_right hnum (by positivity)
                exact hub.trans (hdiv.trans_eq (by
                  have hε_ne : ε ≠ 0 := hε0.ne'
                  have hn_ne : (n.val + 1 : ℝ) ^ 2 ≠ 0 := by positivity
                  field_simp [hε_ne, hn_ne]; ring))
            have hqAX_mid : 4 * Real.log 2 ≤ q_A * X := by linarith
            have hm (m : ℕ) (hm_mem : m ∈ Finset.range (L + 1)) :
                P.real (E_mid n m) ≤
                  (2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (n.val + 1))) *
                    ((1 / 2 : ℝ) ^ (m + 1)) := by
              simpa only [E_mid, hL3] using
                fg_mid_level_prob_le hp0 hp (Finset.mem_range.1 hm_mem) hε0 hε1
                  (by positivity) (hn₀_bound n.val hn_gt).2 hL3_ub hK
                  hqA_mid hqAX_mid μ
                  (measureReal_fgDyadicShell_le (by linarith) hint hA_int (by omega))
            calc ∑ m ∈ Finset.range (L + 1), P.real (E_mid n m)
                ≤ ∑ m ∈ Finset.range (L + 1),
                    (2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (n.val + 1))) *
                      ((1 / 2 : ℝ) ^ (m + 1)) := Finset.sum_le_sum hm
              _ = (2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (n.val + 1))) *
                    ∑ m ∈ Finset.range (L + 1), ((1 / 2 : ℝ) ^ (m + 1)) := by rw [← Finset.mul_sum]
              _ ≤ (2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (n.val + 1))) * 1 :=
                  mul_le_mul_of_nonneg_left (sum_half_pow_succ_le _) (by positivity)
              _ = 2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (n.val + 1)) := mul_one _
        calc P.real (⋃ n ∈ S_mid, ⋃ m ∈ Finset.range (L₃ n), E_mid n m)
            ≤ ∑ n ∈ S_mid, 2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (n.val + 1)) :=
              hstep1.trans (Finset.sum_le_sum hstep2)
          _ ≤ ∑ n : Fin (N_star + 1), 2 * Real.exp (-q_A * X) * ((1 / 2 : ℝ) ^ (n.val + 1)) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
          _ = 2 * Real.exp (-q_A * X) *
                ∑ n ∈ Finset.range (N_star + 1), ((1 / 2 : ℝ) ^ (n + 1)) := by
              rw [← Finset.mul_sum,
                Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ ((1 / 2 : ℝ) ^ (k + 1)))]
          _ ≤ 2 * Real.exp (-q_A * X) * 1 :=
              mul_le_mul_of_nonneg_left (sum_half_pow_succ_le _) (by positivity)
          _ = 2 * Real.exp (-q_A * X) := mul_one _
      have hE_out_prob : P.real (⋃ n ∈ S_out, E_out n) ≤ 2 * Real.exp (-q_A * X) := by
        have hqAX_far : 2 * Real.log (2 * C_R) + 4 ≤ q_A * X := by linarith
        simpa only [P, E_out, v_out, u_far] using
          fg_outer_shell_union_prob_le hε0 hε1 hCR_ge2 hK hN_upper hN_card_le hqA_far
            hqAX_far μ p_bound S_out fun n hn ↦
            measureReal_fgDyadicShell_le (by linarith) hint hA_int (by
              have : n₀ < n.val := (Finset.mem_filter.1 hn).2; omega)
      let E_all : Set (Fin K → (Fin p → ℝ)) :=
        E_tail ∪ (⋃ n ∈ S_in, ⋃ m ∈ Finset.range (L₁ n), E_in n m) ∪
          (⋃ n ∈ S_mid, ⋃ m ∈ Finset.range (L₃ n), E_mid n m) ∪
          (⋃ n ∈ S_out, E_out n)
      have hsub_all : {ω : Fin K → (Fin p → ℝ) | ENNReal.ofReal ε_raw <
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype ω)} ⊆ E_all :=
        fg_small_eps_event_subset ha hA hint hA_int hμ_mom hn₀_bound hεr0 hdet_tail
          L₁ L₃ hL₁_spec hL₃_spec
      have hunion_prob : P.real E_all ≤
          (1 + 2 * ((n₀ + 1 : ℕ) : ℝ) + 2 + 2) * Real.exp (-q_A * X) := by
        let U₁ : Set (Fin K → (Fin p → ℝ)) :=
          ⋃ n ∈ S_in, ⋃ m ∈ Finset.range (L₁ n), E_in n m
        let U₂ : Set (Fin K → (Fin p → ℝ)) :=
          ⋃ n ∈ S_mid, ⋃ m ∈ Finset.range (L₃ n), E_mid n m
        let U₃ : Set (Fin K → (Fin p → ℝ)) := ⋃ n ∈ S_out, E_out n
        have hE_eq : E_all = ((E_tail ∪ U₁) ∪ U₂) ∪ U₃ := rfl
        have hU1_le : P.real U₁ ≤ 2 * ((n₀ + 1 : ℕ) : ℝ) * Real.exp (-q_A * X) := hE_in_prob
        have hU2_le : P.real U₂ ≤ 2 * Real.exp (-q_A * X) := hE_mid_prob
        have hU3_le : P.real U₃ ≤ 2 * Real.exp (-q_A * X) := hE_out_prob
        rw [hE_eq]
        clear_value P E_tail U₁ U₂ U₃ E_all
        have h1 := measureReal_union_le (μ := P) ((E_tail ∪ U₁) ∪ U₂) U₃
        have h2 := measureReal_union_le (μ := P) (E_tail ∪ U₁) U₂
        have h3 := measureReal_union_le (μ := P) E_tail U₁
        linarith [hemp_tail_prob, hU1_le, hU2_le, hU3_le]
      have hc_le : 1 + 2 * ((n₀ + 1 : ℕ) : ℝ) + 2 + 2 ≤ c_A := by
        have : 0 < Real.exp (q_A * M₁) := Real.exp_pos _
        linarith
      exact (measureReal_mono hsub_all).trans (hunion_prob.trans
        (mul_le_mul_of_nonneg_right hc_le (Real.exp_pos _).le))

end SupNormSmallEps

/-! ### Full-Range Sup-Norm Concentration ($\varepsilon > 0$) -/

section SupNormMain

/-- **Fournier–Guillin empirical $1$-Wasserstein concentration in the supremum norm.**
For every coordinate dimension $p \ne 2$, stretched-exponential exponent $a > 1$, and moment bound
$A \ge 1$, there exist constants $c > 1$ and $q > 0$ depending only on $(p, a, A)$ such that for
every Borel probability measure $\mu$ on $\mathrm{Fin}\,p \to \mathbb{R}$ satisfying
$\int \exp(\lVert x \rVert_\infty^a)\,d\mu(x) \le A$, every nonempty sample size $K \ge 1$, and
every deviation level $\varepsilon > 0$,
$$(\mu^{\otimes K})\bigl\{\omega : W_1(\mu, \hat{\mu}_\omega) > \varepsilon\bigr\}
  \le \Phi_{c, q, p, a}(K, \varepsilon).$$ -/
theorem exists_fournierGuillin_supNorm_concentration
    {p : ℕ} (hp : p ≠ 2) {a A : ℝ} (ha : 1 < a) (hA : 1 ≤ A) :
    ∃ c q : ℝ, 1 < c ∧ 0 < q ∧
      ∀ (μ : Measure (Fin p → ℝ)) [IsProbabilityMeasure μ],
        Integrable (fun x ↦ Real.exp (‖x‖ ^ a)) μ →
        (∫ x, Real.exp (‖x‖ ^ a) ∂μ ≤ A) →
        ∀ {K : ℕ} [NeZero K], ∀ {ε : ℝ}, 0 < ε →
          (Measure.pi fun _ : Fin K ↦ μ).real
            {ω | ENNReal.ofReal ε <
              TauCeti.wassersteinEDist 1 μ
                (TauCeti.Probability.empiricalMeasureOfFintype ω)} ≤
            fournierGuillinTailBound c q p a K ε := by
  obtain ⟨c₁, q₁, hc₁, hq₁, hsmall⟩ := exists_fournierGuillin_supNorm_small_eps hp ha hA
  have ha0 : 0 < a := zero_lt_one.trans ha
  let q_mean : ℝ := ((a + 1) / (a * (2 : ℝ) ^ a)) / (2 : ℝ) ^ a
  have hq_mean_pos : 0 < q_mean := by dsimp only [q_mean]; positivity
  let C_mom : ℝ := max (4 + 2 * A) (((2 * Real.log A) / q_mean) ^ (1 / a) + 2)
  have hC_mom_ge6 : 6 ≤ C_mom := (by linarith : 6 ≤ 4 + 2 * A).trans (le_max_left _ _)
  have hC_mom_pos : 0 < C_mom := by linarith
  let q : ℝ := min (min q₁ (q_mean / 2)) (q₁ / (2 * C_mom) ^ a)
  have hq_pos : 0 < q := by dsimp only [q]; positivity
  refine ⟨c₁, q, hc₁, hq_pos, fun μ _ hint hA_int {K} _ {ε} hε0 ↦ ?_⟩
  have hK : 0 < K := NeZero.pos K
  by_cases hε1 : ε ≤ 1
  · rw [fournierGuillinTailBound_of_le_one hε1]
    refine (hsmall μ hint hA_int hε0 hε1).trans ?_
    have hq_le : q ≤ q₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hexp_le : -q₁ * (K : ℝ) * ε ^ max p 2 ≤ -q * (K : ℝ) * ε ^ max p 2 := by
      have : 0 ≤ (K : ℝ) * ε ^ max p 2 := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) (by linarith)
  · push Not at hε1
    rw [fournierGuillinTailBound_of_one_lt hε1]
    by_cases hε_mid : ε ≤ 2 * C_mom
    · have hsub : {ω : Fin K → (Fin p → ℝ) | ENNReal.ofReal ε <
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype ω)} ⊆
          {ω : Fin K → (Fin p → ℝ) | ENNReal.ofReal 1 <
            TauCeti.wassersteinEDist 1 μ
              (TauCeti.Probability.empiricalMeasureOfFintype ω)} := by
        intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
        exact (ENNReal.ofReal_le_ofReal hε1.le).trans_lt hω
      have hq_le : q ≤ q₁ / (2 * C_mom) ^ a := min_le_right _ _
      have hεa_le : ε ^ a ≤ (2 * C_mom) ^ a := Real.rpow_le_rpow hε0.le hε_mid ha0.le
      have hqε_le : q * ε ^ a ≤ q₁ := by
        have h1 : q * (2 * C_mom) ^ a ≤ q₁ := (le_div_iff₀ (by positivity)).1 hq_le
        nlinarith
      have hexp_le : -q₁ * (K : ℝ) * (1 : ℝ) ^ max p 2 ≤ -q * (K : ℝ) * ε ^ a := by
        simp only [one_pow, mul_one]; nlinarith [Nat.cast_nonneg (α := ℝ) K]
      exact (measureReal_mono hsub).trans
        ((hsmall μ hint hA_int zero_lt_one le_rfl).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hexp_le) (by linarith)))
    · push Not at hε_mid
      have hμ_mom : TauCeti.HasFiniteMoment 1 μ := hasFiniteMoment_one_of_exp_rpow ha hint
      have hsub : {ω : Fin K → (Fin p → ℝ) | ENNReal.ofReal ε <
          TauCeti.wassersteinEDist 1 μ
            (TauCeti.Probability.empiricalMeasureOfFintype ω)} ⊆
          {ω : Fin K → (Fin p → ℝ) | ε / 2 ≤ (K : ℝ)⁻¹ * ∑ k : Fin K, ‖ω k‖} := by
        intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
        let ν : Measure (Fin p → ℝ) :=
          (TauCeti.Probability.empiricalMeasureOfFintype ω : Measure (Fin p → ℝ))
        have hν_mom : TauCeti.HasFiniteMoment 1 ν :=
          hasFiniteMoment_one_empirical measurable_edist ω
        have hfin_W : TauCeti.wassersteinEDist 1 μ ν ≠ ⊤ :=
          (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
            measurable_edist hμ_mom).1 hν_mom
        have hW_gt : ε < (TauCeti.wassersteinEDist 1 ν μ).toReal := by
          rw [← TauCeti.wassersteinEDist_comm measurable_edist 1 μ ν]
          by_contra hle; push Not at hle
          have h1 : TauCeti.wassersteinEDist 1 μ ν ≤ ENNReal.ofReal ε :=
            (ENNReal.ofReal_toReal hfin_W) ▸ ENNReal.ofReal_le_ofReal hle
          exact not_lt_of_ge h1 hω
        have hkr := toReal_wassersteinEDist_one_le_sum_sSup_add_tail hμ_mom hν_mom
          (R_star := 1) (B := fun _ : Fin 1 ↦ Metric.closedBall (0 : Fin p → ℝ) 1)
          (fun _ ↦ measurableSet_closedBall)
          (fun i j hij ↦ absurd (Subsingleton.elim i j) hij)
          (fun x hx ↦ Set.mem_iUnion.2 ⟨0, hx⟩)
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at hkr
        have hsup_le :
            sSup ((fun f : (Fin p → ℝ) → ℝ ↦
              |(∫ x in Metric.closedBall (0 : Fin p → ℝ) 1, f x ∂ν) -
                (∫ x in Metric.closedBall (0 : Fin p → ℝ) 1, f x ∂μ)|) ''
              {f | LipschitzWith 1 f ∧ f 0 = 0}) ≤ 2 := by
          have hball := shellSupDiff_le_two_pow_mul μ 0 ω
          rw [shellSupDiff_def, fgDyadicShell_zero, pow_zero, one_mul] at hball
          have hf1 : empiricalFreq (Metric.closedBall (0 : Fin p → ℝ) 1) ω ≤ 1 := by
            rw [← measureReal_empiricalMeasureOfFintype_eq_empiricalFreq measurableSet_closedBall ω]
            exact (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
          have hf2 : μ.real (Metric.closedBall (0 : Fin p → ℝ) 1) ≤ 1 :=
            (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
          linarith
        have htail_ν : ∫ x in (Metric.closedBall (0 : Fin p → ℝ) 1)ᶜ, ‖x‖ ∂ν ≤
            (K : ℝ)⁻¹ * ∑ k : Fin K, ‖ω k‖ := by
          rw [← integral_norm_empiricalMeasureOfFintype ω]
          exact setIntegral_le_integral (hν_mom.integrable_of_lipschitzWith lipschitzWith_one_norm)
            (ae_of_all _ fun _ ↦ norm_nonneg _)
        have htail_μ : ∫ x in (Metric.closedBall (0 : Fin p → ℝ) 1)ᶜ, ‖x‖ ∂μ ≤ A :=
          (setIntegral_le_integral (integrable_norm_of_exp_rpow ha hint)
            (ae_of_all _ fun _ ↦ norm_nonneg _)).trans
            (integral_norm_le_of_exp_rpow ha hint hA_int)
        have hC_ge : 4 + 2 * A ≤ 2 * C_mom := by
          have := le_max_left (4 + 2 * A) (((2 * Real.log A) / q_mean) ^ (1 / a) + 2)
          linarith
        linarith
      have hmean := measureReal_empirical_mean_norm_ge_le μ ha hint hA_int (half_pos hε0) hK
      have hlogA_le : Real.log A ≤ (q_mean / 2) * ε ^ a := by
        have hbase_nonneg : 0 ≤ (2 * Real.log A) / q_mean :=
          div_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hA)) hq_mean_pos.le
        have hroot_le : ((2 * Real.log A) / q_mean) ^ (1 / a) ≤ ε := by
          have : ((2 * Real.log A) / q_mean) ^ (1 / a) ≤ C_mom :=
            (by linarith : ((2 * Real.log A) / q_mean) ^ (1 / a) ≤
              ((2 * Real.log A) / q_mean) ^ (1 / a) + 2).trans (le_max_right _ _)
          linarith
        have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nonneg _) hroot_le ha0.le
        rw [← Real.rpow_mul hbase_nonneg, one_div_mul_cancel ha0.ne', Real.rpow_one,
          div_le_iff₀ hq_mean_pos] at hrpow
        linarith
      have hq_le_half : q ≤ q_mean / 2 := (min_le_left _ _).trans (min_le_right _ _)
      have hAK_eq : A ^ K *
          Real.exp (-((a + 1) / (a * (2 : ℝ) ^ a)) * (K : ℝ) * (ε / 2) ^ a) ≤
          c₁ * Real.exp (-q * (K : ℝ) * ε ^ a) := by
        have hA_pos : 0 < A := by linarith
        have hpow_eq : A ^ K = Real.exp ((K : ℝ) * Real.log A) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hA_pos, mul_comm]
        have hdiv_eq : -((a + 1) / (a * (2 : ℝ) ^ a)) * (K : ℝ) * (ε / 2) ^ a =
            -q_mean * (K : ℝ) * ε ^ a := by
          rw [Real.div_rpow hε0.le zero_le_two]; dsimp only [q_mean]; ring
        rw [hpow_eq, hdiv_eq, ← Real.exp_add]
        have hexp_le : (K : ℝ) * Real.log A + -q_mean * (K : ℝ) * ε ^ a ≤
            -q * (K : ℝ) * ε ^ a := by
          have h1 : (K : ℝ) * Real.log A ≤ (K : ℝ) * ((q_mean / 2) * ε ^ a) :=
            mul_le_mul_of_nonneg_left hlogA_le (Nat.cast_nonneg K)
          have h2 : 0 ≤ (K : ℝ) * ε ^ a := by positivity
          nlinarith
        calc Real.exp ((K : ℝ) * Real.log A + -q_mean * (K : ℝ) * ε ^ a)
            = 1 * Real.exp ((K : ℝ) * Real.log A + -q_mean * (K : ℝ) * ε ^ a) := (one_mul _).symm
          _ ≤ c₁ * Real.exp (-q * (K : ℝ) * ε ^ a) :=
              mul_le_mul hc₁.le (Real.exp_le_exp.2 hexp_le) (Real.exp_pos _).le (by positivity)
      exact (measureReal_mono hsub).trans (hmean.trans hAK_eq)

end SupNormMain

end MeasureTheory

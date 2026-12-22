module

public import PaperLib.Topology.FixedPoint.ComparisonFunction
public import Mathlib.Analysis.SpecialFunctions.Exp

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Geraghty Auxiliary Function Classes and Geraghty's Fixed-Point Theorem

This module develops Geraghty's auxiliary function classes on $(0, \infty)$ and $[0, \infty)$,
their equivalence up to the value at $0$, canonical exponential and rational Geraghty models,
subsequence extraction for non-Cauchy sequences with vanishing consecutive displacements on
pseudometric spaces, and Geraghty's fixed-point and global Picard convergence theorem on nonempty
complete metric spaces.

## Main declarations

- `IsGeraghtyFunctionPos`, `IsGeraghtyFunction`: Geraghty's positive-domain auxiliary class and
  nonnegative-domain class $\mathcal{P}$, linked by `isGeraghtyFunction_iff_pos_and_zero`.
- `expGeraghty`, `invAddOneGeraghty`: canonical zero-clamped exponential and rational models in
  Geraghty's class $\mathcal{P}$.
- `exists_subseq_dist_tendsto_of_not_cauchySeq`: subsequence extraction lemma for non-Cauchy
  sequences with $d(x_n, x_{n+1}) \to 0$.
- `IsGeraghtyFunctionPos.existsUnique_fixedPt`, `IsGeraghtyFunctionPos.fixedPoint`,
  `IsGeraghtyFunctionPos.tendsto_iterate`, `IsGeraghtyFunction.existsUnique_fixedPt`: Geraghty's
  fixed-point theorem and global Picard convergence.

## References

* Abdullah Eqal Al-Mazrooei, Azhar Hussain, Muhammad Ishfaq, Jamshaid Ahmad, *Simulative
  Suzuki-Gerghaty type contraction with $\mathcal{C}$-class functions and applications*,
  arXiv:1810.09969 (2018) (source licensed under CC BY 4.0).
-/

@[expose] public section

section GeraghtyFunctions

open Set Filter

variable {ψ : ℝ → ℝ}

/-- A function $\psi : \mathbb{R} \to \mathbb{R}$ belongs to *Geraghty's positive-domain class* if
$\psi(t) \in [0, 1)$ for all $t > 0$ and, for every sequence $(u_n)$ in $(0, \infty)$,
$\lim_{n \to \infty} \psi(u_n) = 1$ implies $\lim_{n \to \infty} u_n = 0$. -/
def IsGeraghtyFunctionPos (ψ : ℝ → ℝ) : Prop :=
  (∀ t > 0, 0 ≤ ψ t ∧ ψ t < 1) ∧
    ∀ u : ℕ → ℝ, (∀ n, 0 < u n) → Tendsto (fun n ↦ ψ (u n)) atTop (nhds 1) →
      Tendsto u atTop (nhds 0)

/-- Unfolding identity for `IsGeraghtyFunctionPos ψ`. -/
lemma isGeraghtyFunctionPos_def (ψ : ℝ → ℝ) :
    IsGeraghtyFunctionPos ψ = ((∀ t > 0, 0 ≤ ψ t ∧ ψ t < 1) ∧
      ∀ u : ℕ → ℝ, (∀ n, 0 < u n) → Tendsto (fun n ↦ ψ (u n)) atTop (nhds 1) →
        Tendsto u atTop (nhds 0)) := rfl

/-- Unfolding characterization of `IsGeraghtyFunctionPos ψ`. -/
@[grind =]
lemma isGeraghtyFunctionPos_iff : IsGeraghtyFunctionPos ψ ↔
    (∀ t > 0, 0 ≤ ψ t ∧ ψ t < 1) ∧
      ∀ u : ℕ → ℝ, (∀ n, 0 < u n) → Tendsto (fun n ↦ ψ (u n)) atTop (nhds 1) →
        Tendsto u atTop (nhds 0) := Iff.rfl

/-- A function $\psi : \mathbb{R} \to \mathbb{R}$ belongs to *Geraghty's class $\mathcal{P}$ on
$[0, \infty)$* if $\psi(t) \in [0, 1)$ for all $t \ge 0$ and, for every nonnegative sequence
$(u_n)$, $\lim_{n \to \infty} \psi(u_n) = 1$ implies $\lim_{n \to \infty} u_n = 0$. -/
def IsGeraghtyFunction (ψ : ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, 0 ≤ ψ t ∧ ψ t < 1) ∧
    ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Tendsto (fun n ↦ ψ (u n)) atTop (nhds 1) →
      Tendsto u atTop (nhds 0)

/-- Unfolding identity for `IsGeraghtyFunction ψ`. -/
lemma isGeraghtyFunction_def (ψ : ℝ → ℝ) :
    IsGeraghtyFunction ψ = ((∀ t ≥ 0, 0 ≤ ψ t ∧ ψ t < 1) ∧
      ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Tendsto (fun n ↦ ψ (u n)) atTop (nhds 1) →
        Tendsto u atTop (nhds 0)) := rfl

/-- Unfolding characterization of `IsGeraghtyFunction ψ`. -/
@[grind =]
lemma isGeraghtyFunction_iff : IsGeraghtyFunction ψ ↔
    (∀ t ≥ 0, 0 ≤ ψ t ∧ ψ t < 1) ∧
      ∀ u : ℕ → ℝ, (∀ n, 0 ≤ u n) → Tendsto (fun n ↦ ψ (u n)) atTop (nhds 1) →
        Tendsto u atTop (nhds 0) := Iff.rfl

/-- Every function in Geraghty's positive-domain class is nonnegative on $(0, \infty)$. -/
lemma IsGeraghtyFunctionPos.nonneg_of_pos (hψ : IsGeraghtyFunctionPos ψ) {t : ℝ} (ht : 0 < t) :
    0 ≤ ψ t := (hψ.1 t ht).1

/-- Every function in Geraghty's positive-domain class is strictly less than $1$ on $(0, \infty)$.
-/
lemma IsGeraghtyFunctionPos.lt_one_of_pos (hψ : IsGeraghtyFunctionPos ψ) {t : ℝ} (ht : 0 < t) :
    ψ t < 1 := (hψ.1 t ht).2

/-- Congruence of `IsGeraghtyFunctionPos` under pointwise agreement on $(0, \infty)$. -/
lemma IsGeraghtyFunctionPos.congr {ψ₁ ψ₂ : ℝ → ℝ} (hψ : IsGeraghtyFunctionPos ψ₁)
    (heq : EqOn ψ₁ ψ₂ (Ioi 0)) : IsGeraghtyFunctionPos ψ₂ := by
  refine ⟨fun t ht ↦ heq ht ▸ hψ.1 t ht, fun u hu htend ↦ hψ.2 u hu ?_⟩
  have hu_eq : (fun n ↦ ψ₁ (u n)) = fun n ↦ ψ₂ (u n) := funext fun n ↦ heq (hu n)
  rwa [hu_eq]

/-- Every function in Geraghty's class $\mathcal{P}$ on $[0, \infty)$ belongs to Geraghty's
positive-domain class on $(0, \infty)$. -/
theorem IsGeraghtyFunction.isGeraghtyFunctionPos (hψ : IsGeraghtyFunction ψ) :
    IsGeraghtyFunctionPos ψ :=
  ⟨fun t ht ↦ hψ.1 t (le_of_lt ht), fun u hu htend ↦ hψ.2 u (fun n ↦ le_of_lt (hu n)) htend⟩

/-- Exact equivalence between Geraghty's class $\mathcal{P}$ on $[0, \infty)$ and Geraghty's
positive-domain class supplemented with $0 \le \psi(0) < 1$. -/
theorem isGeraghtyFunction_iff_pos_and_zero :
    IsGeraghtyFunction ψ ↔ IsGeraghtyFunctionPos ψ ∧ 0 ≤ ψ 0 ∧ ψ 0 < 1 := by
  refine ⟨fun hψ ↦ ⟨hψ.isGeraghtyFunctionPos, (hψ.1 0 le_rfl).1, (hψ.1 0 le_rfl).2⟩, ?_⟩
  rintro ⟨hpos, h0, h1⟩
  refine ⟨fun t ht ↦ ?_, fun u hu htend ↦ ?_⟩
  · rcases eq_or_lt_of_le ht with rfl | hgt
    · exact ⟨h0, h1⟩
    · exact hpos.1 t hgt
  · obtain ⟨N, hN⟩ := eventually_atTop.mp (htend.eventually (isOpen_Ioi.mem_nhds h1))
    have hu_pos : ∀ k, 0 < u (k + N) := fun k ↦ by
      rcases eq_or_lt_of_le (hu (k + N)) with heq | hgt
      · exfalso
        have hlt : ψ 0 < ψ (u (k + N)) := hN (k + N) (Nat.le_add_left N k)
        rw [← heq] at hlt
        exact lt_irrefl _ hlt
      · exact hgt
    exact (tendsto_add_atTop_iff_nat N).mp
      (hpos.2 _ hu_pos ((tendsto_add_atTop_iff_nat N).mpr htend))

/-- The exponential decay function $t \mapsto e^{-t}$ belongs to Geraghty's positive-domain class
on $(0, \infty)$. -/
theorem isGeraghtyFunctionPos_exp_neg : IsGeraghtyFunctionPos (fun t ↦ Real.exp (-t)) := by
  rw [isGeraghtyFunctionPos_iff]
  refine ⟨fun t ht ↦ ⟨Real.exp_nonneg (-t), Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)⟩,
    fun u _ htend ↦ ?_⟩
  have hlog : Tendsto (fun n ↦ Real.log (Real.exp (-u n))) atTop (nhds (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp htend
  simp only [Real.log_exp, Real.log_one] at hlog
  simpa only [neg_neg, neg_zero] using hlog.neg

/-- Because $e^{-0} = 1$, the unmodified exponential decay map $t \mapsto e^{-t}$ does not belong
to Geraghty's class $\mathcal{P}$ on $[0, \infty)$. -/
theorem not_isGeraghtyFunction_exp_neg : ¬ IsGeraghtyFunction (fun t ↦ Real.exp (-t)) := by
  intro h
  have hlt := ((isGeraghtyFunction_iff.mp h).1 0 le_rfl).2
  simp at hlt

/-- Zero-clamped exponential Geraghty function $\psi_{\exp}(t) = e^{-t}$ for $t > 0$ and $0$ for
$t \le 0$. -/
noncomputable def expGeraghty (t : ℝ) : ℝ := if 0 < t then Real.exp (-t) else 0

/-- Unfolding identity for `expGeraghty`. -/
lemma expGeraghty_def : expGeraghty = fun t : ℝ ↦ if 0 < t then Real.exp (-t) else 0 := rfl

/-- Evaluation formula for `expGeraghty t`. -/
lemma expGeraghty_apply (t : ℝ) : expGeraghty t = if 0 < t then Real.exp (-t) else 0 := rfl

/-- On $(0, \infty)$, `expGeraghty t` equals $e^{-t}$. -/
@[simp, grind =]
lemma expGeraghty_of_pos {t : ℝ} (ht : 0 < t) : expGeraghty t = Real.exp (-t) := by
  simp [expGeraghty, ht]

/-- On $(-\infty, 0]$, `expGeraghty t` equals $0$. -/
@[simp, grind =]
lemma expGeraghty_of_nonpos {t : ℝ} (ht : t ≤ 0) : expGeraghty t = 0 := by
  simp [expGeraghty, not_lt.mpr ht]

/-- The zero-clamped exponential map $\psi_{\exp}$ belongs to Geraghty's class $\mathcal{P}$ on
$[0, \infty)$. -/
theorem isGeraghtyFunction_expGeraghty : IsGeraghtyFunction expGeraghty := by
  rw [isGeraghtyFunction_iff_pos_and_zero]
  exact ⟨isGeraghtyFunctionPos_exp_neg.congr fun t ht ↦ by simp [mem_Ioi.mp ht],
    by simp, by simp⟩

/-- Rational auxiliary function $\psi_{\mathrm{rat}}(t) = 1 / (t + 1)$ for $t > 0$ and $0$ for
$t \le 0$. -/
noncomputable def invAddOneGeraghty (t : ℝ) : ℝ := if 0 < t then 1 / (t + 1) else 0

/-- Unfolding identity for `invAddOneGeraghty`. -/
lemma invAddOneGeraghty_def :
    invAddOneGeraghty = fun t : ℝ ↦ if 0 < t then 1 / (t + 1) else 0 := rfl

/-- Evaluation formula for `invAddOneGeraghty t`. -/
lemma invAddOneGeraghty_apply (t : ℝ) :
    invAddOneGeraghty t = if 0 < t then 1 / (t + 1) else 0 := rfl

/-- On $(0, \infty)$, `invAddOneGeraghty t` equals $1 / (t + 1)$. -/
@[simp, grind =]
lemma invAddOneGeraghty_of_pos {t : ℝ} (ht : 0 < t) : invAddOneGeraghty t = 1 / (t + 1) := by
  simp [invAddOneGeraghty, ht]

/-- On $(-\infty, 0]$, `invAddOneGeraghty t` equals $0$. -/
@[simp, grind =]
lemma invAddOneGeraghty_of_nonpos {t : ℝ} (ht : t ≤ 0) : invAddOneGeraghty t = 0 := by
  simp [invAddOneGeraghty, not_lt.mpr ht]

/-- The rational auxiliary function $\psi_{\mathrm{rat}}$ belongs to Geraghty's class $\mathcal{P}$
on $[0, \infty)$. -/
theorem isGeraghtyFunction_invAddOneGeraghty : IsGeraghtyFunction invAddOneGeraghty := by
  rw [isGeraghtyFunction_iff_pos_and_zero]
  refine ⟨⟨fun t ht ↦ ?_, fun u hu htend ↦ ?_⟩, by simp, by simp⟩
  · simp only [invAddOneGeraghty_of_pos ht]
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  · have heq : (fun n ↦ invAddOneGeraghty (u n)) = fun n ↦ (u n + 1)⁻¹ :=
      funext fun n ↦ by simp [invAddOneGeraghty_of_pos (hu n)]
    rw [heq] at htend
    have hinv : Tendsto (fun n ↦ ((u n + 1)⁻¹)⁻¹) atTop (nhds (1⁻¹ : ℝ)) :=
      htend.inv₀ one_ne_zero
    simp only [inv_inv, inv_one] at hinv
    simpa using hinv.sub (tendsto_const_nhds (x := (1 : ℝ)))

/-- The constant map $t \mapsto 1$ does not belong to Geraghty's positive-domain class. -/
theorem not_isGeraghtyFunctionPos_const_one : ¬ IsGeraghtyFunctionPos (fun _ ↦ (1 : ℝ)) :=
  fun h ↦ lt_irrefl (1 : ℝ) (h.lt_one_of_pos zero_lt_one)

end GeraghtyFunctions

section GeraghtyFixedPoint

open Set Filter Function

variable {X : Type*} {ψ : ℝ → ℝ} {T : X → X}

/-- Subsequence extraction for non-Cauchy sequences with vanishing consecutive steps: if
$d(x_n, x_{n+1}) \to 0$ and $(x_n)$ is not Cauchy on a pseudometric space, there exist
$\varepsilon > 0$ and index sequences $(m_k)$, $(n_k)$ such that $d(x_{m_k}, x_{n_k}) \ge
\varepsilon$ for all $k$ while both $d(x_{m_k}, x_{n_k})$ and $d(x_{m_k+1}, x_{n_k+1})$ converge to
$\varepsilon$. -/
theorem exists_subseq_dist_tendsto_of_not_cauchySeq [PseudoMetricSpace X] {x : ℕ → X}
    (hstep : Tendsto (fun n ↦ dist (x n) (x (n + 1))) atTop (nhds 0))
    (hcauchy : ¬ CauchySeq x) :
    ∃ ε > 0, ∃ m n : ℕ → ℕ, (∀ k, ε ≤ dist (x (m k)) (x (n k))) ∧
      Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) ∧
      Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (nhds ε) := by
  classical
  rw [Metric.cauchySeq_iff] at hcauchy
  push Not at hcauchy
  obtain ⟨ε, hε, hbad⟩ := hcauchy
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hstep (ε / 2) (half_pos hε)
  have hstep_lt : ∀ j ≥ N₀, dist (x j) (x (j + 1)) < ε / 2 := fun j hj ↦ by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN₀ j hj
  have hmin_nat : ∀ {P : ℕ → Prop}, (∃ d, P d) → ∃ d, P d ∧ ∀ j < d, ¬ P j := by
    intro P ⟨d₀, hd₀⟩
    induction d₀ using Nat.strong_induction_on with
    | ind d ih =>
      by_cases hlt : ∃ j < d, P j
      · obtain ⟨j, hjd, hj⟩ := hlt
        exact ih j hjd hj
      · push Not at hlt
        exact ⟨d, hd₀, hlt⟩
  have hex : ∀ k : ℕ, ∃ m prev : ℕ, k ≤ m ∧ k ≤ prev ∧
      ε ≤ dist (x m) (x (prev + 1)) ∧ dist (x m) (x prev) < ε := fun k ↦ by
    obtain ⟨a, ha, b, hb, hab_dist⟩ := hbad (k + N₀)
    have hab_ne : a ≠ b := by
      rintro rfl
      rw [dist_self] at hab_dist
      linarith
    have hmin_lt : min a b < max a b := min_lt_max.mpr hab_ne
    have hdist_mm : ε ≤ dist (x (min a b)) (x (max a b)) := by
      rcases le_total a b with hle | hle
      · simpa [min_eq_left hle, max_eq_right hle] using hab_dist
      · simpa [min_eq_right hle, max_eq_left hle, dist_comm] using hab_dist
    have hmin_ge : k + N₀ ≤ min a b := le_min ha hb
    obtain ⟨d, hd, hmin_d⟩ := hmin_nat
      (P := fun d ↦ ε ≤ dist (x (min a b)) (x (min a b + d + 1)))
      ⟨max a b - min a b - 1, by
        have heq : min a b + (max a b - min a b - 1) + 1 = max a b := by omega
        rwa [heq]⟩
    rcases d with _ | e
    · exfalso
      simp only [Nat.add_zero] at hd
      linarith [hstep_lt (min a b) (le_trans (Nat.le_add_left N₀ k) hmin_ge)]
    · exact ⟨min a b, min a b + e + 1, by omega, by omega, hd, not_le.mp (hmin_d e (by omega))⟩
  choose m prev hm_ge hprev_ge hge_eps hlt_prev using hex
  let n : ℕ → ℕ := fun k ↦ prev k + 1
  have hm_top := tendsto_atTop_mono hm_ge tendsto_id
  have hprev_top := tendsto_atTop_mono hprev_ge tendsto_id
  have hn_top : Tendsto n atTop atTop :=
    tendsto_atTop_mono (fun k ↦ le_trans (hprev_ge k) (Nat.le_succ _)) tendsto_id
  have htend1 : Tendsto (fun k ↦ dist (x (m k)) (x (n k))) atTop (nhds ε) := by
    have hup : Tendsto (fun k ↦ ε + dist (x (prev k)) (x (prev k + 1))) atTop (nhds ε) := by
      simpa using (tendsto_const_nhds (x := ε)).add (hstep.comp hprev_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup hge_eps fun k ↦ ?_
    exact le_trans (dist_triangle _ _ _) (add_le_add_left (le_of_lt (hlt_prev k)) _)
  have htend2 : Tendsto (fun k ↦ dist (x (m k + 1)) (x (n k + 1))) atTop (nhds ε) := by
    have hlow : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) -
        dist (x (m k)) (x (m k + 1)) - dist (x (n k)) (x (n k + 1))) atTop (nhds ε) := by
      simpa using (htend1.sub (hstep.comp hm_top)).sub (hstep.comp hn_top)
    have hup : Tendsto (fun k ↦ dist (x (m k)) (x (n k)) +
        dist (x (m k)) (x (m k + 1)) + dist (x (n k)) (x (n k + 1))) atTop (nhds ε) := by
      simpa using (htend1.add (hstep.comp hm_top)).add (hstep.comp hn_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
    · have h1 := dist_triangle (x (m k)) (x (m k + 1)) (x (n k + 1))
      have h2 := dist_triangle (x (m k)) (x (n k + 1)) (x (n k))
      rw [dist_comm (x (n k + 1)) (x (n k))] at h2
      linarith
    · have h1 := dist_triangle (x (m k + 1)) (x (m k)) (x (n k + 1))
      have h2 := dist_triangle (x (m k)) (x (n k)) (x (n k + 1))
      rw [dist_comm (x (m k + 1)) (x (m k))] at h1
      linarith
  exact ⟨ε, hε, m, n, hge_eps, htend1, htend2⟩

private lemma IsGeraghtyFunctionPos.tendsto_zero_of_step_le (hψ : IsGeraghtyFunctionPos ψ)
    {d : ℕ → ℝ} (hd_nn : ∀ n, 0 ≤ d n) (hd_anti : Antitone d)
    (hd_step : ∀ n, d (n + 1) ≤ ψ (d n) * d n) : Tendsto d atTop (nhds 0) := by
  have hbdd : BddBelow (range d) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hd_nn n⟩
  let r := ⨅ n, d n
  have htend : Tendsto d atTop (nhds r) := tendsto_atTop_ciInf hd_anti hbdd
  have hr_nn : 0 ≤ r := le_ciInf hd_nn
  rcases eq_or_lt_of_le hr_nn with hr0 | hr_pos
  · rwa [← hr0] at htend
  · exfalso
    have hd_ge : ∀ n, r ≤ d n := ciInf_le hbdd
    have hd_pos : ∀ n, 0 < d n := fun n ↦ lt_of_lt_of_le hr_pos (hd_ge n)
    have hlow : Tendsto (fun n ↦ r / d n) atTop (nhds 1) := by
      have h := (tendsto_const_nhds (x := r)).div htend hr_pos.ne'
      rwa [div_self hr_pos.ne'] at h
    have hψ_tend : Tendsto (fun n ↦ ψ (d n)) atTop (nhds 1) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
        (fun n ↦ (div_le_iff₀ (hd_pos n)).mpr (le_trans (hd_ge (n + 1)) (hd_step n)))
        (fun n ↦ le_of_lt (hψ.lt_one_of_pos (hd_pos n)))
    exact hr_pos.ne' (tendsto_nhds_unique htend (hψ.2 d hd_pos hψ_tend))

/-- A Geraghty contraction strictly decreases distances between distinct points. -/
lemma IsGeraghtyFunctionPos.dist_lt_of_ne [MetricSpace X] (hψ : IsGeraghtyFunctionPos ψ)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y) {x y : X} (hxy : x ≠ y) :
    dist (T x) (T y) < dist x y := by
  have hpos : 0 < dist x y := dist_pos.mpr hxy
  exact lt_of_le_of_lt (hT x y)
    (by simpa using mul_lt_mul_of_pos_right (hψ.lt_one_of_pos hpos) hpos)

/-- Every Geraghty contraction is nonexpansive ($1$-Lipschitz). -/
lemma IsGeraghtyFunctionPos.dist_le [MetricSpace X] (hψ : IsGeraghtyFunctionPos ψ)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y) (x y : X) :
    dist (T x) (T y) ≤ dist x y :=
  (eq_or_ne x y).elim (fun h ↦ by simp [h]) fun h ↦ (hψ.dist_lt_of_ne hT h).le

/-- Every Picard orbit of a Geraghty contraction on a metric space is a Cauchy sequence. -/
lemma IsGeraghtyFunctionPos.cauchySeq_iterate [MetricSpace X] (hψ : IsGeraghtyFunctionPos ψ)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y) (x₀ : X) :
    CauchySeq (fun n ↦ T^[n] x₀) := by
  have hstep : Tendsto (fun n ↦ dist (T^[n] x₀) (T^[n + 1] x₀)) atTop (nhds 0) :=
    hψ.tendsto_zero_of_step_le (fun _ ↦ dist_nonneg)
      (antitone_nat_of_succ_le fun n ↦ by
        simp only [Function.iterate_succ_apply']
        exact hψ.dist_le hT _ _)
      (fun n ↦ by simp only [Function.iterate_succ_apply']; exact hT _ _)
  by_contra hnot
  obtain ⟨ε, hε, m, n, hge, ht1, ht2⟩ := exists_subseq_dist_tendsto_of_not_cauchySeq hstep hnot
  let u : ℕ → ℝ := fun k ↦ dist (T^[m k] x₀) (T^[n k] x₀)
  have hu_pos : ∀ k, 0 < u k := fun k ↦ lt_of_lt_of_le hε (hge k)
  have hlow : Tendsto (fun k ↦ dist (T^[m k + 1] x₀) (T^[n k + 1] x₀) / u k) atTop (nhds 1) := by
    have h := ht2.div ht1 hε.ne'
    rwa [div_self hε.ne'] at h
  have hψ_tend : Tendsto (fun k ↦ ψ (u k)) atTop (nhds 1) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun k ↦ (div_le_iff₀ (hu_pos k)).mpr (by
        simpa only [Function.iterate_succ_apply'] using hT (T^[m k] x₀) (T^[n k] x₀)))
      (fun k ↦ le_of_lt (hψ.lt_one_of_pos (hu_pos k)))
  exact hε.ne' (tendsto_nhds_unique ht1 (hψ.2 u hu_pos hψ_tend))

/-- **Geraghty's Fixed-Point Theorem** for `IsGeraghtyFunctionPos`: on a nonempty complete metric
space, every mapping $T : X \to X$ satisfying $d(Tx, Ty) \le \psi(d(x, y)) \, d(x, y)$ with $\psi$
in Geraghty's positive-domain class admits a unique fixed point. -/
theorem IsGeraghtyFunctionPos.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hψ : IsGeraghtyFunctionPos ψ) (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y) :
    ∃! p : X, IsFixedPt T p := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete (hψ.cauchySeq_iterate hT x₀)
  have hcont : Continuous T :=
    (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by simpa using hψ.dist_le hT x y).continuous
  have hfp : IsFixedPt T p := by
    have hc : Tendsto (fun n ↦ T (T^[n] x₀)) atTop (nhds (T p)) := (hcont.tendsto p).comp hp
    have ht1 : Tendsto (fun n ↦ T^[n + 1] x₀) atTop (nhds (T p)) := by
      simpa only [Function.iterate_succ_apply'] using hc
    exact tendsto_nhds_unique ht1 ((tendsto_add_atTop_iff_nat 1).mpr hp)
  refine ⟨p, hfp, fun q hq ↦ ?_⟩
  by_contra hne
  have hlt := hψ.dist_lt_of_ne hT hne
  rw [hq.eq, hfp.eq] at hlt
  exact lt_irrefl _ hlt

/-- Distinguished fixed point of a Geraghty contraction on a nonempty complete metric space. -/
noncomputable def IsGeraghtyFunctionPos.fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hψ : IsGeraghtyFunctionPos ψ) (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y) :
    X :=
  (hψ.existsUnique_fixedPt hT).choose

/-- Unfolding identity for `IsGeraghtyFunctionPos.fixedPoint`. -/
lemma IsGeraghtyFunctionPos.fixedPoint_def [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hψ : IsGeraghtyFunctionPos ψ) (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y) :
    hψ.fixedPoint hT = (hψ.existsUnique_fixedPt hT).choose := rfl

/-- `IsGeraghtyFunctionPos.fixedPoint` is fixed by $T$. -/
theorem IsGeraghtyFunctionPos.isFixedPt_fixedPoint [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hψ : IsGeraghtyFunctionPos ψ) (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y) :
    IsFixedPt T (hψ.fixedPoint hT) :=
  (hψ.existsUnique_fixedPt hT).choose_spec.1

/-- Uniqueness characterization of `IsGeraghtyFunctionPos.fixedPoint`. -/
theorem IsGeraghtyFunctionPos.eq_fixedPoint_of_isFixedPt [MetricSpace X] [CompleteSpace X]
    [Nonempty X] (hψ : IsGeraghtyFunctionPos ψ)
    (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y) {q : X} (hq : IsFixedPt T q) :
    q = hψ.fixedPoint hT :=
  (hψ.existsUnique_fixedPt hT).choose_spec.2 q hq

/-- Global Picard convergence for Geraghty contractions under `IsGeraghtyFunctionPos`: on a metric
space, every orbit $n \mapsto T^{[n]}(x_0)$ converges to any fixed point $p$ of $T$. -/
theorem IsGeraghtyFunctionPos.tendsto_iterate_of_isFixedPt [MetricSpace X]
    (hψ : IsGeraghtyFunctionPos ψ) (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y)
    {p : X} (hp : IsFixedPt T p) (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds p) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine hψ.tendsto_zero_of_step_le (fun _ ↦ dist_nonneg)
    (antitone_nat_of_succ_le fun n ↦ ?_) (fun n ↦ ?_)
  · conv_lhs => rw [Function.iterate_succ_apply', ← hp.eq]
    exact hψ.dist_le hT _ _
  · conv_lhs => rw [Function.iterate_succ_apply', ← hp.eq]
    exact hT _ _

/-- Every Picard orbit of a Geraghty contraction on a nonempty complete metric space converges to
`IsGeraghtyFunctionPos.fixedPoint`. -/
theorem IsGeraghtyFunctionPos.tendsto_iterate [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hψ : IsGeraghtyFunctionPos ψ) (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y)
    (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds (hψ.fixedPoint hT)) :=
  hψ.tendsto_iterate_of_isFixedPt hT (hψ.isFixedPt_fixedPoint hT) x₀

/-- **Geraghty's Fixed-Point Theorem** for `IsGeraghtyFunction` ($\psi \in \mathcal{P}$ on
$[0, \infty)$): unique fixed point on any nonempty complete metric space. -/
theorem IsGeraghtyFunction.existsUnique_fixedPt [MetricSpace X] [CompleteSpace X] [Nonempty X]
    (hψ : IsGeraghtyFunction ψ) (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y) :
    ∃! p : X, IsFixedPt T p :=
  hψ.isGeraghtyFunctionPos.existsUnique_fixedPt hT

/-- Global Picard convergence for Geraghty contractions with $\psi \in \mathcal{P}$ on
$[0, \infty)$. -/
theorem IsGeraghtyFunction.tendsto_iterate_of_isFixedPt [MetricSpace X]
    (hψ : IsGeraghtyFunction ψ) (hT : ∀ x y : X, dist (T x) (T y) ≤ ψ (dist x y) * dist x y)
    {p : X} (hp : IsFixedPt T p) (x₀ : X) : Tendsto (fun n ↦ T^[n] x₀) atTop (nhds p) :=
  hψ.isGeraghtyFunctionPos.tendsto_iterate_of_isFixedPt hT hp x₀

/-- Nonlinear non-Banach witness for Geraghty's fixed-point theorem on $\mathbb{R}$: `absDivMap`
satisfies the Geraghty contraction inequality with `invAddOneGeraghty`. -/
theorem dist_absDivMap_le_invAddOneGeraghty_mul (x y : ℝ) :
    dist (absDivMap x) (absDivMap y) ≤ invAddOneGeraghty (dist x y) * dist x y := by
  rcases eq_or_ne x y with rfl | hne
  · simp
  · have hpos : 0 < dist x y := dist_pos.mpr hne
    rw [invAddOneGeraghty_of_pos hpos]
    exact le_trans (dist_absDivMap_le x y) (by ring_nf; rfl)

end GeraghtyFixedPoint

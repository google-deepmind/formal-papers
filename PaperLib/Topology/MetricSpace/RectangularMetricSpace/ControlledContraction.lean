module

public import PaperLib.Topology.MetricSpace.RectangularMetricSpace.Controlled

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Contractive Fixed-Point Theorems on Complete Controlled Rectangular Metric Spaces

This module proves fixed-point existence and uniqueness theorems on complete controlled rectangular
metric spaces $(X, \alpha, d)$, covering Banach-type, Kannan, Reich, and Dass–Gupta / Fisher
contractive self-mappings under asymptotic edge-weight hypotheses along Picard orbits $(T^n x_0)$.

## Main results

- **Banach-type contractions**:
  `PaperLib.RectangularMetric.IsControlledRectangularMetric.existsUnique_fixedPt_of_banach_offDiag`,
  `PaperLib.RectangularMetric.IsControlledRectangularMetric.existsUnique_fixedPt_of_banach`,
  `PaperLib.RectangularMetric.IsControlledRectangularMetric.convergesTo_iterate_of_banach`.
- **Kannan contractions**:
  `PaperLib.RectangularMetric.IsControlledRectangularMetric.existsUnique_fixedPt_of_kannan`.
- **Reich contractions**:
  `PaperLib.RectangularMetric.IsControlledRectangularMetric.existsUnique_fixedPt_of_reich`,
  `PaperLib.RectangularMetric.IsControlledRectangularMetric.existsUnique_fixedPt_of_reich_supLim`.
- **Dass–Gupta / Fisher rational contractions**:
  `PaperLib.RectangularMetric.IsControlledRectangularMetric.existsUnique_fixedPt_of_fisher_offDiag`,
  `PaperLib.RectangularMetric.IsControlledRectangularMetric.existsUnique_fixedPt_of_fisher_supLim`.

## References

- W. Kirk and N. Shahzad, *Fixed Point Theory in Distance Spaces*, Springer International
  Publishing, 2014, doi:10.1007/978-3-319-10927-5, ISBN 978-3-319-10926-8.
- R. Kannan, *Some results on fixed points*, Bull. Calcutta Math. Soc. (1968).
- S. Reich, *Some Remarks Concerning Contraction Mappings*, Canad. Math. Bull. (1971),
  doi:10.4153/cmb-1971-024-9.
- B. K. Dass and S. Gupta, *An extension of Banach contraction principle through rational
  expression*, Indian J. Pure Appl. Math. (1975), zbMATH 3578013.
- B. Fisher, *Mappings on a metric space*, Boll. Unione Mat. Ital. (1975), zbMATH 3491855.
- N. Mlaiki, H. Aydi, N. Souayah, and T. Abdeljawad, *Controlled Metric Type Spaces and the
  Related Contraction Principle*, Mathematics (2018), doi:10.3390/math6100194.
- Z. Mustafa, V. Parvaneh, M. M. M. Jaradat, and Z. Kadelburg, *Extended Rectangular b-Metric
  Spaces and Some Fixed Point Theorems for Contractive Mappings*, Symmetry (2019),
  doi:10.3390/sym11040594.
* Mohamed Rossafi, Abdelkarim Kari, *Fixed point theorems in controlled rectangular metric
  spaces*, arXiv:2201.05691 (2022) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Function
open scoped Topology

namespace PaperLib.RectangularMetric

section FixedPointTheorems

variable {X : Type*}

section Helpers

private lemma tendsto_ratio_self {α : X → X → ℝ} (hα_ge : ∀ x y, 1 ≤ α x y) {u : ℕ → X}
    {L : ℝ} (hL : TendstoOffDiag (fun n m ↦ α (u n) (u m)) L) :
    Tendsto (fun i ↦ (α (u (i + 1)) (u (i + 2)) + α (u (i + 2)) (u (i + 3))) /
        (α (u i) (u (i + 1)) + α (u (i + 1)) (u (i + 2)))) atTop (nhds 1) := by
  have h01 : Tendsto (fun i ↦ α (u i) (u (i + 1))) atTop (nhds L) := hL.tendsto_succ
  have h12 : Tendsto (fun i ↦ α (u (i + 1)) (u (i + 2))) atTop (nhds L) := by
    simpa only [Function.comp_def] using h01.comp (tendsto_add_atTop_nat 1)
  have h23 : Tendsto (fun i ↦ α (u (i + 2)) (u (i + 3))) atTop (nhds L) := by
    simpa only [Function.comp_def] using h01.comp (tendsto_add_atTop_nat 2)
  have hL_ge : 1 ≤ L := ge_of_tendsto h01 (Eventually.of_forall fun i ↦ hα_ge (u i) (u (i + 1)))
  have hden_ne : L + L ≠ 0 := by linarith
  have hdiv : Tendsto (fun i ↦ (α (u (i + 1)) (u (i + 2)) + α (u (i + 2)) (u (i + 3))) /
      (α (u i) (u (i + 1)) + α (u (i + 1)) (u (i + 2)))) atTop (nhds ((L + L) / (L + L))) :=
    (h12.add h23).div (h01.add h12) hden_ne
  rwa [div_self hden_ne] at hdiv

private lemma tendstoOffDiag_lt_of_hasLimSup {α : X → X → ℝ} (hα_ge : ∀ x y, 1 ≤ α x y)
    {u : ℕ → X} {L C : ℝ} (hL : TendstoOffDiag (fun n m ↦ α (u n) (u m)) L)
    (h_ratio : HasLimSupGeOneLt (fun i m ↦ α (u (i + 1)) (u m) *
      ((α (u (i + 1)) (u (i + 2)) + α (u (i + 2)) (u (i + 3))) /
        (α (u i) (u (i + 1)) + α (u (i + 1)) (u (i + 2))))) C) : L < C := by
  rcases h_ratio with ⟨hbdd, Lsup, hLsupC, hsup⟩
  have hQ := tendsto_ratio_self hα_ge hL
  have h12 : Tendsto (fun i ↦ α (u (i + 1)) (u (i + 2))) atTop (nhds L) := by
    simpa only [Function.comp_def] using hL.tendsto_succ.comp (tendsto_add_atTop_nat 1)
  have hdiag : Tendsto (fun i ↦ α (u (i + 1)) (u (i + 2)) *
      ((α (u (i + 1)) (u (i + 2)) + α (u (i + 2)) (u (i + 3))) /
        (α (u i) (u (i + 1)) + α (u (i + 1)) (u (i + 2))))) atTop (nhds L) := by
    simpa only [mul_one] using h12.mul hQ
  have hle : ∀ᶠ i in atTop,
      α (u (i + 1)) (u (i + 2)) *
        ((α (u (i + 1)) (u (i + 2)) + α (u (i + 2)) (u (i + 3))) /
          (α (u i) (u (i + 1)) + α (u (i + 1)) (u (i + 2)))) ≤
      ⨆ m : {m : ℕ // 1 ≤ m}, α (u (i + 1)) (u m.val) *
        ((α (u (i + 1)) (u (i + 2)) + α (u (i + 2)) (u (i + 3))) /
          (α (u i) (u (i + 1)) + α (u (i + 1)) (u (i + 2)))) :=
    hbdd.mono fun i hi ↦ le_ciSup hi ⟨i + 2, by omega⟩
  exact (le_of_tendsto_of_tendsto hdiag hsup hle).trans_lt hLsupC

private lemma tendstoOffDiag_lt_of_hasSupLim {α : X → X → ℝ} (hα_ge : ∀ x y, 1 ≤ α x y)
    {u : ℕ → X} {L C : ℝ} (hL : TendstoOffDiag (fun n m ↦ α (u n) (u m)) L) (δ : ℕ)
    (h_col : ∀ m : ℕ, ∃ L' : ℝ, Tendsto (fun n ↦ α (u n) (u m)) atTop (nhds L'))
    (h_ratio : HasSupLimGeOneLt (fun i m ↦ α (u (i + δ)) (u m) *
      ((α (u (i + 1)) (u (i + 2)) + α (u (i + 2)) (u (i + 3))) /
        (α (u i) (u (i + 1)) + α (u (i + 1)) (u (i + 2))))) C) : L < C := by
  rcases h_ratio with ⟨B, hBC, hcol_le⟩
  have hQ := tendsto_ratio_self hα_ge hL
  have hAm_le : ∀ m ≥ 1, ∀ A : ℝ, Tendsto (fun n ↦ α (u n) (u m)) atTop (nhds A) → A ≤ B := by
    intro m hm A hA
    rcases hcol_le m hm with ⟨L', hL'B, hL'⟩
    have hA' : Tendsto (fun i ↦ α (u (i + δ)) (u m)) atTop (nhds A) := by
      simpa only [Function.comp_def] using hA.comp (tendsto_add_atTop_nat δ)
    have hprod : Tendsto (fun i ↦ α (u (i + δ)) (u m) *
        ((α (u (i + 1)) (u (i + 2)) + α (u (i + 2)) (u (i + 3))) /
          (α (u i) (u (i + 1)) + α (u (i + 1)) (u (i + 2))))) atTop (nhds A) := by
      simpa only [mul_one] using hA'.mul hQ
    exact (tendsto_nhds_unique hprod hL').symm ▸ hL'B
  have hLB : L ≤ B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases hL ε hε with ⟨N, hN⟩
    let m := max N 1
    rcases h_col m with ⟨Am, hAm⟩
    have hAmB : Am ≤ B := hAm_le m (le_max_right N 1) Am hAm
    have hlev : ∀ᶠ n in atTop, L - ε ≤ α (u n) (u m) := by
      refine eventually_atTop.mpr ⟨max N (m + 1), fun n hn ↦ ?_⟩
      have h1 := hN n ((le_max_left _ _).trans hn) m (le_max_left N 1) (by omega)
      linarith [(abs_lt.mp h1).1]
    linarith [ge_of_tendsto hAm hlev]
  exact hLB.trans_lt hBC

private lemma iterate_step_le_pow {d : X → X → ℝ} (T : X → X) {γ : ℝ} (hγ₀ : 0 ≤ γ) (x₀ : X)
    (hstep : ∀ n : ℕ, d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ γ * d (T^[n] x₀) (T^[n + 1] x₀)) :
    ∀ n : ℕ, d (T^[n] x₀) (T^[n + 1] x₀) ≤ γ ^ n * d x₀ (T x₀) := fun n ↦ by
  induction n with
  | zero => simp
  | succ k ih =>
    calc d (T^[k + 1] x₀) (T^[k + 2] x₀) ≤ γ * d (T^[k] x₀) (T^[k + 1] x₀) := hstep k
      _ ≤ γ * (γ ^ k * d x₀ (T x₀)) := mul_le_mul_of_nonneg_left ih hγ₀
      _ = γ ^ (k + 1) * d x₀ (T x₀) := by rw [pow_succ', mul_assoc]

private lemma pairwise_ne_or_fixedPt {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (T : X → X) (x₀ : X) {γ : ℝ} (hγ₀ : 0 ≤ γ)
    (hγ₁ : γ < 1)
    (hstep : ∀ n : ℕ, d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ γ * d (T^[n] x₀) (T^[n + 1] x₀)) :
    (∃ m : ℕ, IsFixedPt T (T^[m] x₀)) ∨ Pairwise (fun i j ↦ T^[i] x₀ ≠ T^[j] x₀) := by
  by_cases hfix : ∃ m : ℕ, T^[m] x₀ = T^[m + 1] x₀
  · rcases hfix with ⟨m, hm⟩
    exact Or.inl ⟨m, by simpa [IsFixedPt, iterate_succ_apply'] using hm.symm⟩
  · right; push Not at hfix
    have hle_diff : ∀ m p : ℕ, 1 ≤ p → T^[m] x₀ ≠ T^[m + p] x₀ := fun m p hp heq ↦ by
      have hsucc : T^[m + 1] x₀ = T^[m + p + 1] x₀ := by
        simpa only [iterate_succ_apply'] using congrArg T heq
      have hpow_le : ∀ q : ℕ,
          d (T^[m + q] x₀) (T^[m + q + 1] x₀) ≤ γ ^ q * d (T^[m] x₀) (T^[m + 1] x₀) := by
        intro q
        induction q with
        | zero => simp
        | succ k ih =>
          calc d (T^[m + (k + 1)] x₀) (T^[m + (k + 1) + 1] x₀)
              = d (T^[m + k + 1] x₀) (T^[m + k + 2] x₀) := by ring_nf
            _ ≤ γ * d (T^[m + k] x₀) (T^[m + k + 1] x₀) := hstep (m + k)
            _ ≤ γ * (γ ^ k * d (T^[m] x₀) (T^[m + 1] x₀)) := mul_le_mul_of_nonneg_left ih hγ₀
            _ = γ ^ (k + 1) * d (T^[m] x₀) (T^[m + 1] x₀) := by rw [pow_succ', mul_assoc]
      have hpos := hd.pos_of_ne (hfix m)
      have hpow_lt : γ ^ p < 1 := pow_lt_one₀ hγ₀ hγ₁ (by omega)
      have hle := hpow_le p
      rw [← show d (T^[m] x₀) (T^[m + 1] x₀) = d (T^[m + p] x₀) (T^[m + p + 1] x₀) from by
        rw [heq, hsucc]] at hle
      nlinarith
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · rw [show j = i + (j - i) from by omega]; exact hle_diff i (j - i) (by omega)
    · rw [show i = j + (i - j) from by omega]; exact (hle_diff j (i - j) (by omega)).symm

private lemma isCauchySeq_of_two_step_contraction {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {u : ℕ → X} (hpair : Pairwise (fun i j ↦ u i ≠ u j))
    {γ μ D : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1) (hμ₀ : 0 ≤ μ) (_hD : 0 ≤ D)
    {C₁ C₂ M : ℝ} (hC₁ : 0 ≤ C₁) (_hC₂ : 0 ≤ C₂) (_hM₁ : 1 ≤ M) (hMμ : M * μ ^ 2 < 1)
    (N₀ : ℕ) (hαM : ∀ n ≥ N₀, ∀ m ≥ N₀, n ≠ m → α (u n) (u m) ≤ M)
    (h1 : ∀ n : ℕ, d (u n) (u (n + 1)) ≤ C₁ * γ ^ n)
    (h2 : ∀ n : ℕ, d (u n) (u (n + 2)) ≤ C₂ * γ ^ n)
    (htwo : ∀ j m : ℕ, j ≤ m → d (u (j + 1)) (u (m + 1)) ≤ μ * d (u j) (u m) + D * γ ^ j) :
    IsCauchySeq d u := by
  let K₀ : ℝ := M * C₁ * (1 + γ) + M * D * (μ + γ)
  let B : ℝ := max (max C₁ C₂) (K₀ / (1 - M * μ ^ 2))
  have h1Mμ : 0 < 1 - M * μ ^ 2 := sub_pos.mpr hMμ
  have hB : 0 ≤ B := le_trans hC₁ (le_trans (le_max_left C₁ C₂) (le_max_left _ _))
  have hBC₁ : C₁ ≤ B := (le_max_left C₁ C₂).trans (le_max_left _ _)
  have hBC₂ : C₂ ≤ B := (le_max_right C₁ C₂).trans (le_max_left _ _)
  have hBK : K₀ + M * μ ^ 2 * B ≤ B := by
    have hmul := (div_le_iff₀ h1Mμ).mp (le_max_right (max C₁ C₂) (K₀ / (1 - M * μ ^ 2)))
    linarith
  have hgap : ∀ p : ℕ, ∀ n ≥ N₀, d (u n) (u (n + p)) ≤ B * γ ^ n := by
    intro p
    induction p using Nat.strong_induction_on with
    | ind p ih =>
      intro n hn
      rcases p with _ | _ | _ | p'
      · simp only [add_zero, hd.self]; exact mul_nonneg hB (pow_nonneg hγ₀ n)
      · exact (h1 n).trans (mul_le_mul_of_nonneg_right hBC₁ (pow_nonneg hγ₀ n))
      · exact (h2 n).trans (mul_le_mul_of_nonneg_right hBC₂ (pow_nonneg hγ₀ n))
      · let p := p' + 3
        have hrect := hd.rect (hpair (by omega : n + 1 ≠ n))
          (hpair (by omega : n + 1 ≠ n + p)) (hpair (by omega : n + 2 ≠ n))
          (hpair (by omega : n + 2 ≠ n + p)) (hpair (by omega : n + 1 ≠ n + 2))
        have hM0 : 0 ≤ M := by linarith
        have ht1 := mul_le_mul (hαM n hn (n + 1) (by omega) (by omega)) (h1 n)
          (hd.nonneg _ _) hM0
        have ht2 := mul_le_mul (hαM (n + 1) (by omega) (n + 2) (by omega) (by omega))
          (h1 (n + 1)) (hd.nonneg _ _) hM0
        have hstep1 : d (u (n + 2)) (u (n + p)) ≤
            μ * d (u (n + 1)) (u (n + p - 1)) + D * γ ^ (n + 1) := by
          rw [show n + p = (n + p - 1) + 1 from by omega]; exact htwo (n + 1) (n + p - 1) (by omega)
        have hstep2 : d (u (n + 1)) (u (n + p - 1)) ≤
            μ * d (u n) (u (n + p - 2)) + D * γ ^ n := by
          rw [show n + p - 1 = (n + p - 2) + 1 from by omega]; exact htwo n (n + p - 2) (by omega)
        have hih : d (u n) (u (n + p - 2)) ≤ B * γ ^ n := by
          rw [show n + p - 2 = n + (p' + 1) from by omega]; exact ih (p' + 1) (by omega) n hn
        have hmid : d (u (n + 2)) (u (n + p)) ≤ μ ^ 2 * (B * γ ^ n) + D * (μ + γ) * γ ^ n := by
          have hmul1 := mul_le_mul_of_nonneg_left hstep2 hμ₀
          have hmul2 := mul_le_mul_of_nonneg_left hih (sq_nonneg μ)
          have hpow1 : γ ^ (n + 1) = γ * γ ^ n := pow_succ' γ n
          calc d (u (n + 2)) (u (n + p))
              ≤ μ * (μ * d (u n) (u (n + p - 2)) + D * γ ^ n) + D * γ ^ (n + 1) := by linarith
            _ = μ ^ 2 * d (u n) (u (n + p - 2)) + D * μ * γ ^ n + D * γ ^ (n + 1) := by ring
            _ ≤ μ ^ 2 * (B * γ ^ n) + D * μ * γ ^ n + D * (γ * γ ^ n) := by rw [hpow1]; linarith
            _ = μ ^ 2 * (B * γ ^ n) + D * (μ + γ) * γ ^ n := by ring
        have ht3 := mul_le_mul (hαM (n + 2) (by omega) (n + p) (by omega) (by omega))
          hmid (hd.nonneg _ _) hM0
        have hsum : M * (C₁ * γ ^ n) + M * (C₁ * γ ^ (n + 1)) +
            M * (μ ^ 2 * (B * γ ^ n) + D * (μ + γ) * γ ^ n) =
            (K₀ + M * μ ^ 2 * B) * γ ^ n := by
          rw [pow_succ' γ n]; dsimp [K₀]; ring
        have hfinal := mul_le_mul_of_nonneg_right hBK (pow_nonneg hγ₀ n)
        linarith
  intro ε hε
  have hlim : Tendsto (fun n ↦ B * γ ^ n) atTop (nhds 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hγ₀ hγ₁).const_mul B
  rcases Metric.tendsto_atTop.mp hlim ε hε with ⟨N₁, hN₁⟩
  refine ⟨max N₀ N₁, fun m hm n hn ↦ ?_⟩
  have hBpow : ∀ k ≥ N₁, B * γ ^ k < ε := fun k hk ↦ by
    have hdist := hN₁ k hk
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hB (pow_nonneg hγ₀ k))] at hdist
  rcases le_total m n with hmn | hnm
  · rw [show n = m + (n - m) from by omega]
    exact (hgap (n - m) m ((le_max_left _ _).trans hm)).trans_lt
      (hBpow m ((le_max_right _ _).trans hm))
  · rw [hd.symm (u m) (u n), show m = n + (m - n) from by omega]
    exact (hgap (m - n) n ((le_max_left _ _).trans hn)).trans_lt
      (hBpow n ((le_max_right _ _).trans hn))

private lemma two_step_gap_of_step {d : X → X → ℝ} (u : ℕ → X) {μ β D : ℝ}
    (hμ₀ : 0 ≤ μ) (hμβ : μ < β)
    (htwo : ∀ j m : ℕ, j ≤ m → d (u (j + 1)) (u (m + 1)) ≤ μ * d (u j) (u m) + D * β ^ j) :
    ∀ n : ℕ, d (u n) (u (n + 2)) ≤ max (d (u 0) (u 2)) (D / (β - μ)) * β ^ n := by
  let C₂ : ℝ := max (d (u 0) (u 2)) (D / (β - μ))
  have hC₂D : μ * C₂ + D ≤ C₂ * β := by
    have h2 := (div_le_iff₀ (sub_pos.mpr hμβ)).mp (le_max_right (d (u 0) (u 2)) (D / (β - μ)))
    linarith
  intro n
  induction n with
  | zero => simpa only [pow_zero, mul_one] using le_max_left (d (u 0) (u 2)) (D / (β - μ))
  | succ j ih =>
    have hmul := mul_le_mul_of_nonneg_left ih hμ₀
    have hβj : 0 ≤ β ^ j := pow_nonneg (hμ₀.trans hμβ.le) j
    calc d (u (j + 1)) (u (j + 3))
        ≤ μ * d (u j) (u (j + 2)) + D * β ^ j := htwo j (j + 2) (by omega)
      _ ≤ (μ * C₂ + D) * β ^ j := by linarith
      _ ≤ (C₂ * β) * β ^ j := mul_le_mul_of_nonneg_right hC₂D hβj
      _ = C₂ * β ^ (j + 1) := by rw [pow_succ', mul_assoc]

private lemma isFixedPt_of_convergesTo_iterate {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) {T : X → X} {x₀ z : X}
    (hcauchy : IsCauchySeq d (fun n ↦ T^[n] x₀))
    (hz : ConvergesTo d (fun n ↦ T^[n] x₀) z)
    (hαx : ∃ L : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) z) atTop (nhds L))
    (hαl : ∃ L : ℝ, Tendsto (fun n ↦ α z (T^[n] x₀)) atTop (nhds L))
    (hαd : ∃ L : ℝ, TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L)
    (h_tail : ∃ b : ℕ → ℝ, (∃ c < d z (T z), ∀ᶠ n in atTop, b n ≤ c) ∧
      ∀ n : ℕ, α (T^[n + 1] x₀) (T z) * d (T^[n + 1] x₀) (T z) ≤ b n) :
    IsFixedPt T z := by
  by_contra hfix
  have hTz_ne : z ≠ T z := fun h ↦ hfix h.symm
  have hδ : 0 < d z (T z) := hd.pos_of_ne hTz_ne
  let u : ℕ → X := fun n ↦ T^[n] x₀
  have hnot_z : ¬ (∃ᶠ n in atTop, u n = z) := fun hfreq ↦ by
    rcases Metric.tendsto_atTop.mp (hd.tendsto_succ_of_isCauchySeq hcauchy) (d z (T z)) hδ with
      ⟨N, hN⟩
    rcases frequently_atTop.mp hfreq N with ⟨n, hn, hun⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hd.nonneg _ _)] at hdist
    have hu1 : T^[n + 1] x₀ = T z := by simpa only [iterate_succ_apply'] using congrArg T hun
    have hun' : T^[n] x₀ = z := hun
    rw [hun', hu1] at hdist
    exact lt_irrefl _ hdist
  have hnot_Tz : ¬ (∃ᶠ n in atTop, u n = T z) := fun hfreq ↦ by
    rcases extraction_of_frequently_atTop hfreq with ⟨φ, hφ_mono, hφ_eq⟩
    have hαTz_sub : ∃ L : ℝ, Tendsto (fun k ↦ α (u (φ k)) (T z)) atTop (nhds L) :=
      ⟨α (T z) (T z), tendsto_const_nhds.congr' (Eventually.of_forall fun k ↦ by
        dsimp only; rw [hφ_eq k])⟩
    exact hTz_ne (hd.convergesTo_unique_of_isCauchySeq (hcauchy.subseq_strictMono hφ_mono)
      (hz.subseq_strictMono hφ_mono) (hd.convergesTo_of_eventually_eq (Eventually.of_forall hφ_eq))
      (let ⟨L, hL⟩ := hαl; ⟨L, hL.comp hφ_mono.tendsto_atTop⟩) hαTz_sub
      (let ⟨L, hL⟩ := hαd; ⟨L, hL.subseq_strictMono hφ_mono⟩))
  rw [Filter.not_frequently] at hnot_z hnot_Tz
  rcases eventually_atTop.mp (hnot_z.and hnot_Tz) with ⟨N₀, hN₀⟩
  have hfreq_succ : ∃ᶠ n in atTop, u n ≠ u (n + 1) := by
    by_contra hnot
    rw [Filter.not_frequently] at hnot
    rcases eventually_atTop.mp hnot with ⟨N₁, hN₁⟩
    let M := max N₀ N₁
    have hconst : ∀ n ≥ M, u n = u M := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        have hkk := hN₁ k ((le_max_right N₀ N₁).trans hk)
        push Not at hkk; exact hkk.symm.trans ih
    rcases (hd.convergesTo_iff_eps.mp hz) (d (u M) z)
      (hd.pos_of_ne (hN₀ M (le_max_left N₀ N₁)).1) with ⟨N₂, hN₂⟩
    have hlt := hN₂ (max M N₂) (le_max_right M N₂)
    have hEq : T^[max M N₂] x₀ = u M := hconst (max M N₂) (le_max_left M N₂)
    rw [hEq] at hlt
    exact lt_irrefl _ hlt
  rcases hαl with ⟨Ll, hLl⟩
  rcases hαd with ⟨Ld, hLd⟩
  rcases hαx with ⟨_, _⟩
  rcases h_tail with ⟨b, ⟨c, hcδ, hbc⟩, hb_bound⟩
  have hdz : Tendsto (fun n ↦ d z (u n)) atTop (nhds 0) := by
    simpa only [hd.symm z] using convergesTo_iff.mp hz
  have hfront : Tendsto (fun n ↦
      α z (u n) * d z (u n) + α (u n) (u (n + 1)) * d (u n) (u (n + 1))) atTop (nhds 0) := by
    simpa only [mul_zero, add_zero] using
      (hLl.mul hdz).add (hLd.tendsto_succ.mul (hd.tendsto_succ_of_isCauchySeq hcauchy))
  have hfront_ev : ∀ᶠ n in atTop,
      α z (u n) * d z (u n) + α (u n) (u (n + 1)) * d (u n) (u (n + 1)) < d z (T z) - c := by
    rcases Metric.tendsto_atTop.mp hfront (d z (T z) - c) (sub_pos.mpr hcδ) with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact (le_abs_self _).trans_lt hdist
  rcases (((eventually_ge_atTop N₀).and hfront_ev).and hbc).and_frequently hfreq_succ
      |>.exists with ⟨n, ⟨⟨hn₀, hfront_lt⟩, hbn⟩, hne_succ⟩
  have hn1 : n + 1 ≥ N₀ := Nat.le_succ_of_le hn₀
  have hrect := hd.rect (hN₀ n hn₀).1 (hN₀ n hn₀).2 (hN₀ (n + 1) hn1).1
    (hN₀ (n + 1) hn1).2 hne_succ
  have hterm3 : α (u (n + 1)) (T z) * d (u (n + 1)) (T z) ≤ c := (hb_bound n).trans hbn
  linarith

private lemma tail_bound_zero_of_tendsto {α : X → X → ℝ} {d : X → X → ℝ}
    {f : ℕ → X} {z T' : X}
    (hf : ∃ L : ℝ, Tendsto (fun n ↦ α (f n) T') atTop (nhds L))
    (hdf : Tendsto (fun n ↦ d (f n) T') atTop (nhds 0)) (hδ : 0 < d z T') :
    ∃ b : ℕ → ℝ, (∃ c < d z T', ∀ᶠ n in atTop, b n ≤ c) ∧
      ∀ n : ℕ, α (f n) T' * d (f n) T' ≤ b n := by
  let b : ℕ → ℝ := fun n ↦ α (f n) T' * d (f n) T'
  rcases hf with ⟨L, hL⟩
  have hb0 : Tendsto b atTop (nhds 0) := by simpa only [mul_zero] using hL.mul hdf
  have hbe : ∀ᶠ n in atTop, b n ≤ d z T' / 2 := by
    rcases Metric.tendsto_atTop.mp hb0 (d z T' / 2) (by linarith) with ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq, sub_zero] at hdist
    exact ((le_abs_self _).trans_lt hdist).le
  exact ⟨b, ⟨d z T' / 2, by linarith, hbe⟩, fun _ ↦ le_rfl⟩

private lemma tail_bound_linear_of_tendsto {α : X → X → ℝ} {d : X → X → ℝ}
    {T : X → X} {x₀ z : X} {μ : ℝ} (hμ₀ : 0 < μ)
    (h_lim_T : ∃ L' < 1 / μ, Tendsto (fun n ↦ α (T (T^[n] x₀)) (T z)) atTop (nhds L'))
    (hrem_lim : Tendsto (fun n ↦ α (T (T^[n] x₀)) (T z) *
      (μ * (d (T^[n] x₀) z + d (T^[n] x₀) (T^[n + 1] x₀)))) atTop (nhds 0))
    (hstep_pt : ∀ n : ℕ, d (T^[n + 1] x₀) (T z) ≤
      μ * (d (T^[n] x₀) z + d (T^[n] x₀) (T^[n + 1] x₀) + d z (T z)))
    (hα_nonneg : ∀ n : ℕ, 0 ≤ α (T^[n + 1] x₀) (T z)) (hδ : 0 < d z (T z)) :
    ∃ b : ℕ → ℝ, (∃ c < d z (T z), ∀ᶠ n in atTop, b n ≤ c) ∧
      ∀ n : ℕ, α (T^[n + 1] x₀) (T z) * d (T^[n + 1] x₀) (T z) ≤ b n := by
  rcases h_lim_T with ⟨LT, hLT_lt, hLT⟩
  have hLTμ : LT * μ < 1 := by
    have := mul_lt_mul_of_pos_right hLT_lt hμ₀
    rwa [one_div_mul_cancel hμ₀.ne'] at this
  let c : ℝ := (LT * μ + 1) / 2 * d z (T z)
  have hcδ : c < d z (T z) := by dsimp [c]; nlinarith
  let b : ℕ → ℝ := fun n ↦
    α (T^[n + 1] x₀) (T z) * μ * d z (T z) +
      α (T^[n + 1] x₀) (T z) * (μ * (d (T^[n] x₀) z + d (T^[n] x₀) (T^[n + 1] x₀)))
  have hb_eq : b = fun n ↦ α (T (T^[n] x₀)) (T z) * μ * d z (T z) +
      α (T (T^[n] x₀)) (T z) * (μ * (d (T^[n] x₀) z + d (T^[n] x₀) (T^[n + 1] x₀))) := by
    ext n; simp only [b, ← iterate_succ_apply' T n x₀]
  have hb_lim : Tendsto b atTop (nhds (LT * μ * d z (T z))) := by
    rw [hb_eq]
    simpa only [add_zero] using ((hLT.mul_const μ).mul_const (d z (T z))).add hrem_lim
  have hbc : ∀ᶠ n in atTop, b n ≤ c := by
    rcases Metric.tendsto_atTop.mp hb_lim (c - LT * μ * d z (T z)) (by dsimp [c]; nlinarith) with
      ⟨N, hN⟩
    refine eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩
    have hdist := hN n hn
    rw [Real.dist_eq] at hdist
    linarith [(abs_lt.mp hdist).2]
  refine ⟨b, ⟨c, hcδ, hbc⟩, fun n ↦ ?_⟩
  calc α (T^[n + 1] x₀) (T z) * d (T^[n + 1] x₀) (T z)
      ≤ α (T^[n + 1] x₀) (T z) * (μ * (d (T^[n] x₀) z + d (T^[n] x₀) (T^[n + 1] x₀) + d z (T z))) :=
        mul_le_mul_of_nonneg_left (hstep_pt n) (hα_nonneg n)
    _ = b n := by dsimp [b]; ring

private lemma existsUnique_fixedPt_of_two_step_aux {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) (T : X → X) (x₀ : X)
    {γ μ D : ℝ} (hγ₀ : 0 < γ) (hγ₁ : γ < 1) (hμ₀ : 0 ≤ μ) (hμβ : μ < γ) (hD : 0 ≤ D)
    {L : ℝ} (h_lim_diag : TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L)
    (hL_lt : L < 1 / μ ^ 2) (hμ_pos : 0 < μ)
    (huniq : ∀ z w : X, IsFixedPt T z → IsFixedPt T w → z = w)
    (hstep : ∀ n : ℕ, d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ γ * d (T^[n] x₀) (T^[n + 1] x₀))
    (htwo : ∀ j m : ℕ, j ≤ m →
      d (T^[j + 1] x₀) (T^[m + 1] x₀) ≤ μ * d (T^[j] x₀) (T^[m] x₀) + D * γ ^ j)
    (hfix : ∀ z : X, IsCauchySeq d (fun n ↦ T^[n] x₀) →
      ConvergesTo d (fun n ↦ T^[n] x₀) z → IsFixedPt T z) :
    ∃! z : X, IsFixedPt T z := by
  rcases pairwise_ne_or_fixedPt hd T x₀ hγ₀.le hγ₁ hstep with ⟨m, hm⟩ | hpair
  · exact ⟨T^[m] x₀, hm, fun y hy ↦ huniq y (T^[m] x₀) hy hm⟩
  · have hL_ge1 : 1 ≤ L := ge_of_tendsto h_lim_diag.tendsto_succ
      (Eventually.of_forall fun n ↦ hd.one_le (T^[n] x₀) (T^[n + 1] x₀))
    let M : ℝ := (L + 1 / μ ^ 2) / 2
    have hLM : L < M := by dsimp [M]; linarith
    have hMμ : M * μ ^ 2 < 1 := (lt_div_iff₀ (sq_pos_of_pos hμ_pos)).mp (by dsimp [M]; linarith)
    rcases h_lim_diag.eventually_lt hLM with ⟨N₀, hαM⟩
    let C₁ : ℝ := d x₀ (T x₀)
    have h1 : ∀ n : ℕ, d (T^[n] x₀) (T^[n + 1] x₀) ≤ C₁ * γ ^ n :=
      fun n ↦ by rw [mul_comm]; exact iterate_step_le_pow T hγ₀.le x₀ hstep n
    have hcauchy := isCauchySeq_of_two_step_contraction hd hpair hγ₀.le hγ₁ hμ₀ hD
      (hd.nonneg x₀ (T x₀)) (le_trans (hd.nonneg _ _) (le_max_left _ _)) (by linarith) hMμ N₀
      (fun n hn m hm hnm ↦ (hαM n hn m hm hnm).le) h1
      (two_step_gap_of_step (fun n ↦ T^[n] x₀) hμ₀ hμβ htwo) htwo
    rcases isComplete_iff.mp hc _ hcauchy with ⟨z, hz⟩
    exact ⟨z, hfix z hcauchy hz, fun y hy ↦ huniq y z hy (hfix z hcauchy hz)⟩

private lemma existsUnique_fixedPt_of_banach_aux {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) (T : X → X) (x₀ : X)
    {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hT : ∀ x y : X, 0 < d (T y) (T x) → d (T y) (T x) ≤ k * d x y)
    {L : ℝ} (h_lim_diag : TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L)
    (hL_lt : L < 1 / k ^ 2)
    (h_lim_right : ∀ x : X, ∃ L' : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) x) atTop (nhds L'))
    (h_lim_left : ∀ x : X, ∃ L' : ℝ, Tendsto (fun n ↦ α x (T^[n] x₀)) atTop (nhds L')) :
    ∃! z : X, IsFixedPt T z := by
  have huniq : ∀ z w : X, IsFixedPt T z → IsFixedPt T w → z = w := fun z w hz hw ↦ by
    by_contra hne
    have hpos : 0 < d (T w) (T z) := by rw [hw.eq, hz.eq]; exact hd.pos_of_ne (Ne.symm hne)
    have hle := hT z w hpos; rw [hw.eq, hz.eq, hd.symm w z] at hle; nlinarith [hd.pos_of_ne hne]
  have hle_any : ∀ x y : X, d (T y) (T x) ≤ k * d x y := fun x y ↦ by
    by_cases h0 : 0 < d (T y) (T x)
    · exact hT x y h0
    · rw [le_antisymm (not_lt.mp h0) (hd.nonneg _ _)]; exact mul_nonneg hk₀.le (hd.nonneg x y)
  have hstep : ∀ n : ℕ, d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ k * d (T^[n] x₀) (T^[n + 1] x₀) :=
    fun n ↦ by simpa only [iterate_succ_apply', hd.symm] using hle_any (T^[n] x₀) (T^[n + 1] x₀)
  rcases pairwise_ne_or_fixedPt hd T x₀ hk₀.le hk₁ hstep with ⟨m, hm⟩ | hpair
  · exact ⟨T^[m] x₀, hm, fun y hy ↦ huniq y (T^[m] x₀) hy hm⟩
  · have hL_ge1 : 1 ≤ L := ge_of_tendsto h_lim_diag.tendsto_succ
      (Eventually.of_forall fun n ↦ hd.one_le (T^[n] x₀) (T^[n + 1] x₀))
    let M : ℝ := (L + 1 / k ^ 2) / 2
    have hM1 : 1 ≤ M := by dsimp [M]; linarith
    have hMk : M * k ^ 2 < 1 := (lt_div_iff₀ (sq_pos_of_pos hk₀)).mp (by dsimp [M]; linarith)
    rcases h_lim_diag.eventually_lt (show L < M by dsimp [M]; linarith) with ⟨N₀, hαM⟩
    have h1 : ∀ n : ℕ, d (T^[n] x₀) (T^[n + 1] x₀) ≤ d x₀ (T x₀) * k ^ n :=
      fun n ↦ by rw [mul_comm]; exact iterate_step_le_pow T hk₀.le x₀ hstep n
    have htwo : ∀ j m : ℕ, j ≤ m →
        d (T^[j + 1] x₀) (T^[m + 1] x₀) ≤ k * d (T^[j] x₀) (T^[m] x₀) + 0 * k ^ j := fun j m _ ↦ by
      rw [zero_mul, add_zero, iterate_succ_apply', iterate_succ_apply', hd.symm (T (T^[j] x₀))]
      exact hle_any (T^[j] x₀) (T^[m] x₀)
    have h2 : ∀ n : ℕ, d (T^[n] x₀) (T^[n + 2] x₀) ≤ d x₀ (T^[2] x₀) * k ^ n := fun n ↦ by
      induction n with
      | zero => simp
      | succ j ih =>
        calc d (T^[j + 1] x₀) (T^[j + 3] x₀)
            ≤ k * d (T^[j] x₀) (T^[j + 2] x₀) := by
              simpa only [zero_mul, add_zero] using htwo j (j + 2) (by omega)
          _ ≤ k * (d x₀ (T^[2] x₀) * k ^ j) := mul_le_mul_of_nonneg_left ih hk₀.le
          _ = d x₀ (T^[2] x₀) * k ^ (j + 1) := by rw [pow_succ']; ring
    have hcauchy := isCauchySeq_of_two_step_contraction hd hpair hk₀.le hk₁ hk₀.le le_rfl
      (hd.nonneg x₀ (T x₀)) (hd.nonneg x₀ (T^[2] x₀)) hM1 hMk N₀
      (fun n hn m hm hnm ↦ (hαM n hn m hm hnm).le) h1 h2 htwo
    rcases isComplete_iff.mp hc _ hcauchy with ⟨z, hz⟩
    have hz_fix : IsFixedPt T z := by
      by_contra hne
      have hδ : 0 < d z (T z) := hd.pos_of_ne (fun h ↦ hne h.symm)
      have hdf : Tendsto (fun n ↦ d (T^[n + 1] x₀) (T z)) atTop (nhds 0) := by
        have h0 : Tendsto (fun n ↦ k * d (T^[n] x₀) z) atTop (nhds 0) := by
          simpa only [mul_zero] using (convergesTo_iff.mp hz).const_mul k
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun _ ↦ hd.nonneg _ _) (fun n ↦ ?_)
        rw [iterate_succ_apply', hd.symm (T (T^[n] x₀)) (T z)]; exact hle_any (T^[n] x₀) z
      rcases h_lim_right (T z) with ⟨LTz, hLTz⟩
      exact hne (isFixedPt_of_convergesTo_iterate hd hcauchy hz (h_lim_right z) (h_lim_left z)
        ⟨L, h_lim_diag⟩ (tail_bound_zero_of_tendsto ⟨LTz, hLTz.comp (tendsto_add_atTop_nat 1)⟩
          hdf hδ))
    exact ⟨z, hz_fix, fun y hy ↦ huniq y z hy hz_fix⟩

end Helpers

/-- **Banach fixed-point theorem on a complete controlled rectangular metric space** (off-diagonal
weight limit $< 1 / k^2$). -/
theorem IsControlledRectangularMetric.existsUnique_fixedPt_of_banach_offDiag {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) {T : X → X}
    (x₀ : X) {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hT : ∀ x y : X, 0 < d (T y) (T x) → d (T y) (T x) ≤ k * d x y)
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x (T^[n] x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L < 1 / k ^ 2, TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L) :
    ∃! z : X, IsFixedPt T z :=
  let ⟨_, hL, hdiag⟩ := h_lim_diag
  existsUnique_fixedPt_of_banach_aux hd hc T x₀ hk₀ hk₁ hT hdiag hL h_lim_right h_lim_left

/-- **Banach fixed-point theorem on a complete controlled rectangular metric space** under the
$\lim_{i \to \infty} \sup_{m \ge 1}$ ratio condition on edge weights along $(T^n x_0)$. -/
theorem IsControlledRectangularMetric.existsUnique_fixedPt_of_banach {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) {T : X → X}
    (x₀ : X) {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1)
    (hT : ∀ x y : X, 0 < d (T y) (T x) → d (T y) (T x) ≤ k * d x y)
    (h_ratio : HasLimSupGeOneLt (fun i m ↦ α ((T^[i + 1]) x₀) ((T^[m]) x₀) *
      ((α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀) + α ((T^[i + 2]) x₀) ((T^[i + 3]) x₀)) /
        (α ((T^[i]) x₀) ((T^[i + 1]) x₀) + α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀)))) (1 / k ^ 2))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α ((T^[n]) x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x ((T^[n]) x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ, TendstoOffDiag (fun n m ↦ α ((T^[n]) x₀) ((T^[m]) x₀)) L) :
    ∃! z : X, IsFixedPt T z :=
  let ⟨_, hdiag⟩ := h_lim_diag
  existsUnique_fixedPt_of_banach_aux hd hc T x₀ hk₀ hk₁ hT hdiag
    (tendstoOffDiag_lt_of_hasLimSup hd.one_le hdiag h_ratio) h_lim_right h_lim_left

/-- Global Picard iterate convergence $\lim_{n \to \infty} d(T^n y_0, z) = 0$ to any fixed point
$z$ of a Banach-type contraction on $(X, \alpha, d)$. -/
theorem IsControlledRectangularMetric.convergesTo_iterate_of_banach {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) {T : X → X} {k : ℝ}
    (hk₀ : 0 < k) (hk₁ : k < 1)
    (hT : ∀ x y : X, 0 < d (T y) (T x) → d (T y) (T x) ≤ k * d x y)
    {z : X} (hz : IsFixedPt T z) (y₀ : X) : ConvergesTo d (fun n ↦ T^[n] y₀) z := by
  have hle_any : ∀ x y : X, d (T y) (T x) ≤ k * d x y := fun x y ↦ by
    by_cases h0 : 0 < d (T y) (T x)
    · exact hT x y h0
    · rw [le_antisymm (not_lt.mp h0) (hd.nonneg _ _)]; exact mul_nonneg hk₀.le (hd.nonneg x y)
  have hpow : ∀ n : ℕ, d (T^[n] y₀) z ≤ k ^ n * d y₀ z := fun n ↦ by
    induction n with
    | zero => simp
    | succ m ih =>
      calc d (T^[m + 1] y₀) z = d (T z) (T (T^[m] y₀)) := by
            rw [hz.eq, hd.symm, iterate_succ_apply']
        _ ≤ k * d (T^[m] y₀) z := hle_any (T^[m] y₀) z
        _ ≤ k * (k ^ m * d y₀ z) := mul_le_mul_of_nonneg_left ih hk₀.le
        _ = k ^ (m + 1) * d y₀ z := by rw [pow_succ', mul_assoc]
  rw [convergesTo_iff]
  have hlim : Tendsto (fun n ↦ k ^ n * d y₀ z) atTop (nhds 0) := by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hk₀.le hk₁).mul_const _
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ ↦ hd.nonneg _ _) hpow

/-- **Kannan fixed-point theorem on a complete controlled rectangular metric space**:
if $0 < k < 1/2$, $d(Tx, Ty) \le k (d(x, Tx) + d(y, Ty))$, and $\lim_{n \to \infty}
\alpha(T(T^n x_0), Tx) < 1/k$ along with finite limits of $\alpha(x, T^n x_0)$,
$\alpha(T^n x_0, x)$, and off-diagonal $\alpha(T^n x_0, T^m x_0)$, then $T$ has a unique fixed
point in $X$. -/
theorem IsControlledRectangularMetric.existsUnique_fixedPt_of_kannan {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) {T : X → X}
    (x₀ : X) {k : ℝ} (hk₀ : 0 < k) (hk₁ : k < 1 / 2)
    (hT : ∀ x y : X, d (T x) (T y) ≤ k * (d x (T x) + d y (T y)))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x (T^[n] x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ, TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L)
    (h_lim_T : ∀ x : X, ∃ L < 1 / k, Tendsto (fun n ↦ α (T ((T^[n]) x₀)) (T x)) atTop (nhds L)) :
    ∃! z : X, IsFixedPt T z := by
  have huniq : ∀ z w : X, IsFixedPt T z → IsFixedPt T w → z = w := fun z w hz hw ↦ by
    rw [← hd.eq_zero_iff]; refine le_antisymm ?_ (hd.nonneg z w)
    have hle := hT z w; rwa [hz.eq, hw.eq, hd.self z, hd.self w, add_zero, mul_zero] at hle
  let r : ℝ := k / (1 - k)
  have h1k : 0 < 1 - k := by linarith
  have hr₀ : 0 ≤ r := div_nonneg hk₀.le h1k.le
  have hr₁ : r < 1 := (div_lt_one h1k).mpr (by linarith)
  have hstep : ∀ n : ℕ, d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ r * d (T^[n] x₀) (T^[n + 1] x₀) :=
    fun n ↦ by
      have hkn := hT (T^[n] x₀) (T^[n + 1] x₀)
      rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀] at hkn
      calc d (T^[n + 1] x₀) (T^[n + 2] x₀)
          ≤ k * d (T^[n] x₀) (T^[n + 1] x₀) / (1 - k) := (le_div_iff₀' h1k).mpr (by linarith)
        _ = r * d (T^[n] x₀) (T^[n + 1] x₀) := by dsimp [r]; ring
  have hpow := iterate_step_le_pow T hr₀ x₀ hstep
  have htwo_idx : ∀ m n : ℕ, d (T^[m + 1] x₀) (T^[n + 1] x₀) ≤ k * (r ^ m + r ^ n) * d x₀ (T x₀) :=
    fun m n ↦ by
      have hkn := hT (T^[m] x₀) (T^[n] x₀)
      rw [← iterate_succ_apply' T m x₀, ← iterate_succ_apply' T n x₀] at hkn
      have hm := hpow m; have hn := hpow n; nlinarith
  have hcauchy : IsCauchySeq d (fun n ↦ T^[n] x₀) := fun ε hε ↦ by
    let C : ℝ := k * d x₀ (T x₀)
    have hC : 0 ≤ C := mul_nonneg hk₀.le (hd.nonneg x₀ (T x₀))
    have hlim : Tendsto (fun n ↦ C * r ^ n) atTop (nhds 0) := by
      simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hr₀ hr₁).const_mul C
    rcases Metric.tendsto_atTop.mp hlim (ε / 2) (by linarith) with ⟨K, hK⟩
    refine ⟨K + 1, fun p hp q hq ↦ ?_⟩
    have hdp := hK (p - 1) (by omega); have hdq := hK (q - 1) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC (pow_nonneg hr₀ _))] at hdp hdq
    rw [show p = (p - 1) + 1 from by omega, show q = (q - 1) + 1 from by omega]
    have hle := htwo_idx (p - 1) (q - 1); dsimp [C] at hdp hdq; linarith
  rcases isComplete_iff.mp hc _ hcauchy with ⟨z, hz⟩
  have hz_fix : IsFixedPt T z := by
    by_contra hne
    have hδ : 0 < d z (T z) := hd.pos_of_ne (fun h ↦ hne h.symm)
    rcases h_lim_T z with ⟨LT, hLT_lt, hLT⟩
    have hrem : Tendsto (fun n ↦ α (T (T^[n] x₀)) (T z) *
        (k * (d (T^[n] x₀) z + d (T^[n] x₀) (T^[n + 1] x₀)))) atTop (nhds 0) := by
      simpa only [mul_zero, add_zero] using hLT.mul
        (((convergesTo_iff.mp hz).add (hd.tendsto_succ_of_isCauchySeq hcauchy)).const_mul k)
    have hstep_pt : ∀ n : ℕ, d (T^[n + 1] x₀) (T z) ≤
        k * (d (T^[n] x₀) z + d (T^[n] x₀) (T^[n + 1] x₀) + d z (T z)) := fun n ↦ by
      have hkn := hT (T^[n] x₀) z
      rw [← iterate_succ_apply' T n x₀] at hkn
      have hz_nn := mul_nonneg hk₀.le (hd.nonneg (T^[n] x₀) z); linarith
    exact hne (isFixedPt_of_convergesTo_iterate hd hcauchy hz (h_lim_right z) (h_lim_left z)
      h_lim_diag (tail_bound_linear_of_tendsto hk₀ ⟨LT, hLT_lt, hLT⟩ hrem hstep_pt
        (fun _ ↦ hd.nonneg_weight _ _) hδ))
  exact ⟨z, hz_fix, fun y hy ↦ huniq y z hy hz_fix⟩

private lemma existsUnique_fixedPt_of_reich_aux {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) (T : X → X) (x₀ : X)
    {lam : ℝ} (hlam₀ : 0 < lam) (_hlam₁ : lam < 1 / 3)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * (d x y + d x (T x) + d y (T y)))
    {L : ℝ} (h_lim_diag : TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L)
    (hL_lt : L < 1 / lam ^ 2)
    (h_lim_right : ∀ x : X, ∃ L' : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) x) atTop (nhds L'))
    (h_lim_left : ∀ x : X, ∃ L' : ℝ, Tendsto (fun n ↦ α x (T^[n] x₀)) atTop (nhds L'))
    (h_lim_T : ∀ x : X, ∃ L' < 1 / lam, Tendsto (fun n ↦ α (T (T^[n] x₀)) (T x)) atTop (nhds L')) :
    ∃! z : X, IsFixedPt T z := by
  let β : ℝ := 2 * lam / (1 - lam)
  have h1lam : 0 < 1 - lam := by linarith
  have hβ₀ : 0 < β := div_pos (by linarith) h1lam
  have hβ₁ : β < 1 := (div_lt_one h1lam).mpr (by linarith)
  have hstep : ∀ n : ℕ, d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ β * d (T^[n] x₀) (T^[n + 1] x₀) :=
    fun n ↦ by
      have hr := hT (T^[n] x₀) (T^[n + 1] x₀)
      rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀] at hr
      calc d (T^[n + 1] x₀) (T^[n + 2] x₀)
          ≤ 2 * lam * d (T^[n] x₀) (T^[n + 1] x₀) / (1 - lam) :=
            (le_div_iff₀' h1lam).mpr (by linarith)
        _ = β * d (T^[n] x₀) (T^[n + 1] x₀) := by dsimp [β]; ring
  let C₁ : ℝ := d x₀ (T x₀)
  have h1 := iterate_step_le_pow T hβ₀.le x₀ hstep
  refine existsUnique_fixedPt_of_two_step_aux hd hc T x₀ (γ := β) (μ := lam) (D := 2 * lam * C₁)
    hβ₀ hβ₁ hlam₀.le ((lt_div_iff₀ h1lam).mpr (by nlinarith))
    (mul_nonneg (by linarith) (hd.nonneg x₀ (T x₀))) h_lim_diag hL_lt hlam₀
    (fun z w hz hw ↦ by
      by_contra hne; have hle := hT z w
      rw [hz.eq, hw.eq, hd.self z, hd.self w, add_zero, add_zero] at hle
      nlinarith [hd.pos_of_ne hne]) hstep
    (fun j m hjm ↦ by
      have hr := hT (T^[j] x₀) (T^[m] x₀)
      rw [← iterate_succ_apply' T j x₀, ← iterate_succ_apply' T m x₀] at hr
      have hj := h1 j; rw [mul_comm] at hj
      have hm' := (h1 m).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hβ₀.le hβ₁.le hjm) (hd.nonneg x₀ (T x₀)))
      rw [mul_comm (β ^ j) C₁] at hm'
      have hsum : d (T^[j] x₀) (T^[m] x₀) + d (T^[j] x₀) (T^[j + 1] x₀) +
          d (T^[m] x₀) (T^[m + 1] x₀) ≤ d (T^[j] x₀) (T^[m] x₀) + C₁ * β ^ j + C₁ * β ^ j := by
        linarith
      calc d (T^[j + 1] x₀) (T^[m + 1] x₀)
          ≤ lam * (d (T^[j] x₀) (T^[m] x₀) + C₁ * β ^ j + C₁ * β ^ j) :=
            hr.trans (mul_le_mul_of_nonneg_left hsum hlam₀.le)
        _ = lam * d (T^[j] x₀) (T^[m] x₀) + (2 * lam * C₁) * β ^ j := by ring)
    (fun z hcauchy hz ↦ by
      by_contra hne
      have hδ : 0 < d z (T z) := hd.pos_of_ne (fun h ↦ hne h.symm)
      rcases h_lim_T z with ⟨LT, hLT_lt, hLT⟩
      have hrem : Tendsto (fun n ↦ α (T (T^[n] x₀)) (T z) *
          (lam * (d (T^[n] x₀) z + d (T^[n] x₀) (T^[n + 1] x₀)))) atTop (nhds 0) := by
        simpa only [mul_zero, add_zero] using hLT.mul
          (((convergesTo_iff.mp hz).add (hd.tendsto_succ_of_isCauchySeq hcauchy)).const_mul lam)
      have hstep_pt : ∀ n : ℕ, d (T^[n + 1] x₀) (T z) ≤
          lam * (d (T^[n] x₀) z + d (T^[n] x₀) (T^[n + 1] x₀) + d z (T z)) := fun n ↦ by
        have hr := hT (T^[n] x₀) z; rwa [← iterate_succ_apply' T n x₀] at hr
      exact hne (isFixedPt_of_convergesTo_iterate hd hcauchy hz (h_lim_right z) (h_lim_left z)
        ⟨L, h_lim_diag⟩ (tail_bound_linear_of_tendsto hlam₀ ⟨LT, hLT_lt, hLT⟩ hrem hstep_pt
          (fun _ ↦ hd.nonneg_weight _ _) hδ)))

/-- **Reich fixed-point theorem on a complete controlled rectangular metric space** (assuming
$\lim_{n \to \infty} \alpha(x_n, T^2 x_n) < 1 / \lambda$ and
$\lim_{n \to \infty} \alpha(T x_n, T x) < 1 / \lambda$). -/
theorem IsControlledRectangularMetric.existsUnique_fixedPt_of_reich {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) {T : X → X}
    (x₀ : X) {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1 / 3)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * (d x y + d x (T x) + d y (T y)))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x (T^[n] x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ, TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L)
    (h_lim_T2 : ∃ L < 1 / lam, Tendsto (fun n ↦ α ((T^[n]) x₀) (T (T ((T^[n]) x₀)))) atTop (nhds L))
    (h_lim_T : ∀ x : X, ∃ L < 1 / lam, Tendsto (fun n ↦ α (T ((T^[n]) x₀)) (T x)) atTop (nhds L)) :
    ∃! z : X, IsFixedPt T z := by
  rcases h_lim_diag with ⟨L, hdiag⟩
  rcases h_lim_T2 with ⟨LT2, hLT2_lt, hLT2⟩
  have hdiag2 : Tendsto (fun n ↦ α (T^[n] x₀) (T (T (T^[n] x₀)))) atTop (nhds L) := by
    simpa only [← iterate_succ_apply' T] using hdiag.tendsto_add_two
  have hL_lt : L < 1 / lam ^ 2 := by
    have h1 : 1 / lam < 1 / lam ^ 2 := by
      rw [div_lt_div_iff₀ hlam₀ (sq_pos_of_pos hlam₀)]; nlinarith
    exact ((tendsto_nhds_unique hdiag2 hLT2) ▸ hLT2_lt).trans h1
  exact existsUnique_fixedPt_of_reich_aux hd hc T x₀ hlam₀ hlam₁ hT hdiag hL_lt h_lim_right
    h_lim_left h_lim_T

/-- **Reich fixed-point theorem on a complete controlled rectangular metric space** under the
`HasSupLimGeOneLt` weight ratio condition $< 1 / \lambda^2$. -/
theorem IsControlledRectangularMetric.existsUnique_fixedPt_of_reich_supLim {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) {T : X → X}
    (x₀ : X) {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1 / 3)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * (d x y + d x (T x) + d y (T y)))
    (h_ratio : HasSupLimGeOneLt (fun i m ↦ α ((T^[i]) x₀) ((T^[m]) x₀) *
      ((α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀) + α ((T^[i + 2]) x₀) ((T^[i + 3]) x₀)) /
        (α ((T^[i]) x₀) ((T^[i + 1]) x₀) + α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀)))) (1 / lam ^ 2))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x (T^[n] x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ, TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L)
    (h_lim_T : ∀ x : X, ∃ L < 1 / lam, Tendsto (fun n ↦ α (T ((T^[n]) x₀)) (T x)) atTop (nhds L)) :
    ∃! z : X, IsFixedPt T z :=
  let ⟨_, hdiag⟩ := h_lim_diag
  existsUnique_fixedPt_of_reich_aux hd hc T x₀ hlam₀ hlam₁ hT hdiag
    (tendstoOffDiag_lt_of_hasSupLim hd.one_le hdiag 0 (fun m ↦ h_lim_right (T^[m] x₀)) h_ratio)
    h_lim_right h_lim_left h_lim_T

private lemma existsUnique_fixedPt_of_fisher_aux {α : X → X → ℝ} {d : X → X → ℝ}
    (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) (T : X → X) (x₀ : X)
    {lam β : ℝ} (hlam₀ : 0 < lam) (hβ₀ : 0 < β) (hsum : lam + β < 1)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * d x y + β * (d x (T x) * d y (T y) / (1 + d x y)))
    {L : ℝ} (h_lim_diag : TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L)
    (hL_lt : L < 1 / (β + lam) ^ 2)
    (h_lim_right : ∀ x : X, ∃ L' : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) x) atTop (nhds L'))
    (h_lim_left : ∀ x : X, ∃ L' : ℝ, Tendsto (fun n ↦ α x (T^[n] x₀)) atTop (nhds L')) :
    ∃! z : X, IsFixedPt T z := by
  let γ : ℝ := lam / (1 - β)
  have h1β : 0 < 1 - β := by linarith
  have hγ₀ : 0 < γ := div_pos hlam₀ h1β
  have hγ₁ : γ < 1 := (div_lt_one h1β).mpr (by linarith)
  have hstep : ∀ n : ℕ, d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤ γ * d (T^[n] x₀) (T^[n + 1] x₀) :=
    fun n ↦ by
      have hf := hT (T^[n] x₀) (T^[n + 1] x₀)
      rw [← iterate_succ_apply' T n x₀, ← iterate_succ_apply' T (n + 1) x₀] at hf
      have hden : 0 < 1 + d (T^[n] x₀) (T^[n + 1] x₀) := by
        linarith [hd.nonneg (T^[n] x₀) (T^[n + 1] x₀)]
      have hfrac : d (T^[n] x₀) (T^[n + 1] x₀) * d (T^[n + 1] x₀) (T^[n + 2] x₀) /
          (1 + d (T^[n] x₀) (T^[n + 1] x₀)) ≤ d (T^[n + 1] x₀) (T^[n + 2] x₀) := by
        rw [div_le_iff₀ hden]; nlinarith [hd.nonneg (T^[n + 1] x₀) (T^[n + 2] x₀)]
      have h1 : (1 - β) * d (T^[n + 1] x₀) (T^[n + 2] x₀) ≤
          lam * d (T^[n] x₀) (T^[n + 1] x₀) := by nlinarith [mul_le_mul_of_nonneg_left hfrac hβ₀.le]
      calc d (T^[n + 1] x₀) (T^[n + 2] x₀)
          ≤ lam * d (T^[n] x₀) (T^[n + 1] x₀) / (1 - β) := (le_div_iff₀' h1β).mpr h1
        _ = γ * d (T^[n] x₀) (T^[n + 1] x₀) := by dsimp [γ]; ring
  let C₁ : ℝ := d x₀ (T x₀)
  have hC₁ : 0 ≤ C₁ := hd.nonneg x₀ (T x₀)
  have h1 := iterate_step_le_pow T hγ₀.le x₀ hstep
  have hL_lam : L < 1 / lam ^ 2 := hL_lt.trans_le (one_div_le_one_div_of_le
    (sq_pos_of_pos hlam₀) (pow_le_pow_left₀ hlam₀.le (by linarith) 2))
  refine existsUnique_fixedPt_of_two_step_aux hd hc T x₀ (γ := γ) (μ := lam) (D := β * C₁ ^ 2)
    hγ₀ hγ₁ hlam₀.le ((lt_div_iff₀ h1β).mpr (by nlinarith)) (by positivity) h_lim_diag hL_lam hlam₀
    (fun z w hz hw ↦ by
      by_contra hne; have hle := hT z w
      rw [hz.eq, hw.eq, hd.self z, hd.self w, mul_zero, zero_div, mul_zero, add_zero] at hle
      nlinarith [hd.pos_of_ne hne]) hstep
    (fun j m hjm ↦ by
      have hf := hT (T^[j] x₀) (T^[m] x₀)
      rw [← iterate_succ_apply' T j x₀, ← iterate_succ_apply' T m x₀] at hf
      have hj := h1 j; rw [mul_comm] at hj
      have hm' := (h1 m).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_of_le_one hγ₀.le hγ₁.le hjm) hC₁)
      rw [mul_comm (γ ^ j) C₁] at hm'
      have hfrac : d (T^[j] x₀) (T^[j + 1] x₀) * d (T^[m] x₀) (T^[m + 1] x₀) /
          (1 + d (T^[j] x₀) (T^[m] x₀)) ≤
          d (T^[j] x₀) (T^[j + 1] x₀) * d (T^[m] x₀) (T^[m + 1] x₀) :=
        div_le_self (mul_nonneg (hd.nonneg _ _) (hd.nonneg _ _))
          (by linarith [hd.nonneg (T^[j] x₀) (T^[m] x₀)])
      have hprod := mul_le_mul hj hm' (hd.nonneg _ _) (mul_nonneg hC₁ (pow_nonneg hγ₀.le j))
      have hprod3 : (C₁ * γ ^ j) * (C₁ * γ ^ j) ≤ C₁ ^ 2 * γ ^ j := by
        calc (C₁ * γ ^ j) * (C₁ * γ ^ j) = C₁ ^ 2 * γ ^ j * γ ^ j := by ring
          _ ≤ C₁ ^ 2 * γ ^ j * 1 := mul_le_mul_of_nonneg_left
              (pow_le_one₀ hγ₀.le hγ₁.le) (mul_nonneg (sq_nonneg C₁) (pow_nonneg hγ₀.le j))
          _ = C₁ ^ 2 * γ ^ j := mul_one _
      have hprod4 : β * (d (T^[j] x₀) (T^[j + 1] x₀) * d (T^[m] x₀) (T^[m + 1] x₀) /
          (1 + d (T^[j] x₀) (T^[m] x₀))) ≤ (β * C₁ ^ 2) * γ ^ j := by
        calc β * (d (T^[j] x₀) (T^[j + 1] x₀) * d (T^[m] x₀) (T^[m + 1] x₀) /
              (1 + d (T^[j] x₀) (T^[m] x₀)))
            ≤ β * (d (T^[j] x₀) (T^[j + 1] x₀) * d (T^[m] x₀) (T^[m + 1] x₀)) :=
              mul_le_mul_of_nonneg_left hfrac hβ₀.le
          _ ≤ β * (C₁ ^ 2 * γ ^ j) := mul_le_mul_of_nonneg_left (hprod.trans hprod3) hβ₀.le
          _ = (β * C₁ ^ 2) * γ ^ j := by ring
      linarith)
    (fun z hcauchy hz ↦ by
      by_contra hne
      have hδ : 0 < d z (T z) := hd.pos_of_ne (fun h ↦ hne h.symm)
      have hdf : Tendsto (fun n ↦ d (T^[n + 1] x₀) (T z)) atTop (nhds 0) := by
        have h0 : Tendsto (fun n ↦ lam * d (T^[n] x₀) z +
            β * (d (T^[n] x₀) (T^[n + 1] x₀) * d z (T z))) atTop (nhds 0) := by
          simpa only [mul_zero, zero_mul, add_zero] using
            ((convergesTo_iff.mp hz).const_mul lam).add
              (((hd.tendsto_succ_of_isCauchySeq hcauchy).mul_const (d z (T z))).const_mul β)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0
          (fun _ ↦ hd.nonneg _ _) (fun n ↦ ?_)
        have hf := hT (T^[n] x₀) z; rw [← iterate_succ_apply' T n x₀] at hf
        have hfrac : d (T^[n] x₀) (T^[n + 1] x₀) * d z (T z) / (1 + d (T^[n] x₀) z) ≤
            d (T^[n] x₀) (T^[n + 1] x₀) * d z (T z) :=
          div_le_self (mul_nonneg (hd.nonneg _ _) (hd.nonneg _ _))
            (by linarith [hd.nonneg (T^[n] x₀) z])
        nlinarith
      rcases h_lim_right (T z) with ⟨LTz, hLTz⟩
      exact hne (isFixedPt_of_convergesTo_iterate hd hcauchy hz (h_lim_right z) (h_lim_left z)
        ⟨L, h_lim_diag⟩ (tail_bound_zero_of_tendsto ⟨LTz, hLTz.comp (tendsto_add_atTop_nat 1)⟩
          hdf hδ)))

/-- **Dass–Gupta / Fisher rational contraction theorem on a complete controlled rectangular metric
space** (off-diagonal weight limit $< 1 / (\beta + \lambda)$). -/
theorem IsControlledRectangularMetric.existsUnique_fixedPt_of_fisher_offDiag {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) {T : X → X}
    (x₀ : X) {lam β : ℝ} (hlam₀ : 0 < lam) (hβ₀ : 0 < β) (hsum : lam + β < 1)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * d x y + β * (d x (T x) * d y (T y) / (1 + d x y)))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x (T^[n] x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L < 1 / (β + lam), TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L) :
    ∃! z : X, IsFixedPt T z := by
  rcases h_lim_diag with ⟨L, hL, hdiag⟩
  have hL_lt : L < 1 / (β + lam) ^ 2 := by
    have hpos1 : 0 < β + lam := by linarith
    have hlt1 : 1 / (β + lam) < 1 / (β + lam) ^ 2 := by
      rw [div_lt_div_iff₀ hpos1 (sq_pos_of_pos hpos1)]; nlinarith
    exact hL.trans hlt1
  exact existsUnique_fixedPt_of_fisher_aux hd hc T x₀ hlam₀ hβ₀ hsum hT hdiag hL_lt h_lim_right
    h_lim_left

/-- **Dass–Gupta / Fisher rational contraction theorem on a complete controlled rectangular metric
space** under the `HasSupLimGeOneLt` weight ratio condition $< 1 / (\beta + \lambda)^2$. -/
theorem IsControlledRectangularMetric.existsUnique_fixedPt_of_fisher_supLim {α : X → X → ℝ}
    {d : X → X → ℝ} (hd : IsControlledRectangularMetric α d) (hc : IsComplete d) {T : X → X}
    (x₀ : X) {lam β : ℝ} (hlam₀ : 0 < lam) (hβ₀ : 0 < β) (hsum : lam + β < 1)
    (hT : ∀ x y : X, d (T x) (T y) ≤ lam * d x y + β * (d x (T x) * d y (T y) / (1 + d x y)))
    (h_ratio : HasSupLimGeOneLt (fun i m ↦ α ((T^[i + 1]) x₀) ((T^[m]) x₀) *
      ((α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀) + α ((T^[i + 2]) x₀) ((T^[i + 3]) x₀)) /
        (α ((T^[i]) x₀) ((T^[i + 1]) x₀) + α ((T^[i + 1]) x₀) ((T^[i + 2]) x₀))))
      (1 / (β + lam) ^ 2))
    (h_lim_right : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α (T^[n] x₀) x) atTop (nhds L))
    (h_lim_left : ∀ x : X, ∃ L : ℝ, Tendsto (fun n ↦ α x (T^[n] x₀)) atTop (nhds L))
    (h_lim_diag : ∃ L : ℝ, TendstoOffDiag (fun n m ↦ α (T^[n] x₀) (T^[m] x₀)) L) :
    ∃! z : X, IsFixedPt T z :=
  let ⟨_, hdiag⟩ := h_lim_diag
  existsUnique_fixedPt_of_fisher_aux hd hc T x₀ hlam₀ hβ₀ hsum hT hdiag
    (tendstoOffDiag_lt_of_hasSupLim hd.one_le hdiag 1 (fun m ↦ h_lim_right (T^[m] x₀)) h_ratio)
    h_lim_right h_lim_left

end FixedPointTheorems

end PaperLib.RectangularMetric

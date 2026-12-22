module

public import PaperLib.Analysis.QuantitativeRates.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quantitative Product-Decay Moduli and Xu's Product-Form Recurrence

This module develops quantitative product-decay moduli (Kohlenbach 2020; Pinto 2021;
Kohlenbach--Pinto 2022; Dinis--Pinto 2023) over `PaperLib.Analysis.QuantitativeRates.Basic`:

- `QuantitativeRates.IsProductDecayModulus`: predicate characterizing maps
  $A : \mathbb{N} \times \mathbb{N} \to \mathbb{N}$ satisfying $A(m, k) \ge m$ and
  $\prod_{i=m}^{A(m, k)} (1 - a_i) \le (k + 1)^{-1}$ for all $m, k \in \mathbb{N}$.
- Qualitative equivalence (`QuantitativeRates.isProductDecayModulus_of_tendsto_prod_zero` and
  `QuantitativeRates.tendsto_prod_zero_of_isProductDecayModulus`) connecting product-decay
  moduli for $(a_n) \subseteq [0, 1]$ to tail convergence
  $\lim_{N \to \infty} \prod_{i=m}^{N} (1 - a_i) = 0$.
- `QuantitativeRates.isRateOfConvergence_xu_prod`: quantitative Xu contraction-perturbation lemma in
  product-decay form for $s_{n+1} \le (1 - a_n) s_n + c_n$, yielding the rate
  $\Sigma^*(k) = A(\chi(2k + 1) + 1, 2 L (k + 1) - 1) + 1$.
- `QuantitativeRates.isProductDecayModulus_div_add`: explicit polynomial product-decay modulus
  $A(m, k) = \lceil (m + J) (k + 1)^{1 / \gamma} \rceil - J$ for rational schedules
  $a_n = \gamma / (n + J)$ with $J \ge 1$ and $\gamma \in (0, 1]$.
- Concrete positive and sharpness witnesses.

## Main declarations

- `QuantitativeRates.IsProductDecayModulus`
- `QuantitativeRates.isProductDecayModulus_of_tendsto_prod_zero`,
  `QuantitativeRates.tendsto_prod_zero_of_isProductDecayModulus`
- `QuantitativeRates.isRateOfConvergence_xu_prod`
- `QuantitativeRates.isProductDecayModulus_div_add`
- `QuantitativeRates.isProductDecayModulus_inv_add_two_witness`,
  `QuantitativeRates.not_isProductDecayModulus_geom_quarter`

## References

* Nicoleta Dumitru, Laurentiu Leustean, *Quantitative asymptotic regularity and $T$-asymptotic
  regularity for the inexact generalized Halpern iteration*, arXiv:2603.17105 (2026) (source
  licensed under CC BY 4.0).
-/

public section

namespace QuantitativeRates

open Filter Finset Set Topology

section Definitions

/-- A mapping $A : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ is a *product-decay modulus* for
a real sequence $(a_n)_{n \in \mathbb{N}}$ if for all $m, k \in \mathbb{N}$, $m \le A(m, k)$ and
$\prod_{i=m}^{A(m, k)} (1 - a_i) \le (k + 1)^{-1}$. -/
@[expose]
def IsProductDecayModulus (a : ℕ → ℝ) (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ m k : ℕ, m ≤ A m k ∧ ∏ i ∈ Finset.Icc m (A m k), (1 - a i) ≤ 1 / ((k : ℝ) + 1)

/-- Definitional equality for `QuantitativeRates.IsProductDecayModulus`. -/
theorem isProductDecayModulus_def (a : ℕ → ℝ) (A : ℕ → ℕ → ℕ) :
    IsProductDecayModulus a A =
      (∀ m k : ℕ, m ≤ A m k ∧ ∏ i ∈ Finset.Icc m (A m k), (1 - a i) ≤ 1 / ((k : ℝ) + 1)) :=
  rfl

/-- Characterization of `QuantitativeRates.IsProductDecayModulus`. -/
@[simp, grind =]
theorem isProductDecayModulus_iff {a : ℕ → ℝ} {A : ℕ → ℕ → ℕ} :
    IsProductDecayModulus a A ↔
      ∀ m k : ℕ, m ≤ A m k ∧ ∏ i ∈ Finset.Icc m (A m k), (1 - a i) ≤ 1 / ((k : ℝ) + 1) :=
  Iff.rfl

/-- Index lower bound `m ≤ A m k` from a product-decay modulus. -/
theorem IsProductDecayModulus.le_apply {a : ℕ → ℝ} {A : ℕ → ℕ → ℕ}
    (hA : IsProductDecayModulus a A) (m k : ℕ) : m ≤ A m k :=
  (hA m k).1

/-- Product upper bound `∏ i ∈ Icc m (A m k), (1 - a i) ≤ (k + 1)⁻¹`. -/
theorem IsProductDecayModulus.prod_le {a : ℕ → ℝ} {A : ℕ → ℕ → ℕ}
    (hA : IsProductDecayModulus a A) (m k : ℕ) :
    ∏ i ∈ Finset.Icc m (A m k), (1 - a i) ≤ 1 / ((k : ℝ) + 1) :=
  (hA m k).2

private lemma prod_Icc_mono_of_mem_Icc {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1)
    {m M N : ℕ} (hmM : m ≤ M) (hMN : M ≤ N) :
    ∏ i ∈ Finset.Icc m N, (1 - a i) ≤ ∏ i ∈ Finset.Icc m M, (1 - a i) := by
  have hdisj : Disjoint (Finset.Icc m M) (Finset.Icc (M + 1) N) := by
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    simp only [Finset.mem_Icc] at hi₁ hi₂
    omega
  have hunion : Finset.Icc m N = Finset.Icc m M ∪ Finset.Icc (M + 1) N := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_union]
    omega
  rw [hunion, Finset.prod_union hdisj]
  have hleft_nonneg : 0 ≤ ∏ i ∈ Finset.Icc m M, (1 - a i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (ha i).2
  have hright_le_one : ∏ i ∈ Finset.Icc (M + 1) N, (1 - a i) ≤ 1 :=
    Finset.prod_le_one₀ (fun i _ ↦ sub_nonneg.mpr (ha i).2)
      (fun i _ ↦ sub_le_self _ (ha i).1)
  exact mul_le_of_le_one_right hleft_nonneg hright_le_one

/-- Pointwise larger moduli preserve `QuantitativeRates.IsProductDecayModulus` when
$a_n \in [0, 1]$ for all $n$. -/
theorem IsProductDecayModulus.mono {a : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1)
    {A B : ℕ → ℕ → ℕ} (hA : IsProductDecayModulus a A) (hAB : ∀ m k, A m k ≤ B m k) :
    IsProductDecayModulus a B := by
  intro m k
  refine ⟨(hA.le_apply m k).trans (hAB m k), ?_⟩
  exact (prod_Icc_mono_of_mem_Icc ha (hA.le_apply m k) (hAB m k)).trans (hA.prod_le m k)

end Definitions

section QualitativeEquivalence

/-- Existence of a product-decay modulus from tail product convergence
$\prod_{i=m}^N (1 - a_i) \to 0$ for $(a_n) \subseteq [0, 1]$. -/
theorem isProductDecayModulus_of_tendsto_prod_zero {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1)
    (hprod : ∀ m : ℕ,
      Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - a i)) Filter.atTop (𝓝 0)) :
    ∃ A : ℕ → ℕ → ℕ, IsProductDecayModulus a A := by
  classical
  have hex : ∀ m k : ℕ, ∃ N : ℕ,
      m ≤ N ∧ ∏ i ∈ Finset.Icc m N, (1 - a i) ≤ 1 / ((k : ℝ) + 1) := by
    intro m k
    have hlt := Metric.tendsto_atTop.mp (hprod m) (1 / ((k : ℝ) + 1)) (by positivity)
    obtain ⟨N₀, hN₀⟩ := hlt
    refine ⟨max m N₀, le_max_left m N₀, ?_⟩
    have hdist := hN₀ (max m N₀) (le_max_right m N₀)
    rw [Real.dist_eq, sub_zero,
      abs_of_nonneg (Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (ha i).2)] at hdist
    exact hdist.le
  exact ⟨fun m k ↦ (hex m k).choose, fun m k ↦ (hex m k).choose_spec⟩

/-- Conversely, any product-decay modulus for $(a_n) \subseteq [0, 1]$ implies tail product
convergence $\prod_{i=m}^N (1 - a_i) \to 0$ as $N \to \infty$ for every $m \in \mathbb{N}$. -/
theorem tendsto_prod_zero_of_isProductDecayModulus {a : ℕ → ℝ}
    (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) {A : ℕ → ℕ → ℕ} (hA : IsProductDecayModulus a A)
    (m : ℕ) :
    Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - a i)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  refine ⟨A m k, fun N hN ↦ ?_⟩
  have hnonneg : 0 ≤ ∏ i ∈ Finset.Icc m N, (1 - a i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (ha i).2
  have hle : ∏ i ∈ Finset.Icc m N, (1 - a i) ≤ 1 / ((k : ℝ) + 1) :=
    (prod_Icc_mono_of_mem_Icc ha (hA.le_apply m k) hN).trans (hA.prod_le m k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
  exact hle.trans_lt hk

end QualitativeEquivalence

section XuProduct

private lemma xu_prod_rec_step {a c s : ℕ → ℝ} (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1)
    (hc₀ : ∀ n, 0 ≤ c n) (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + c n) (N m : ℕ) :
    s (N + m) ≤
      (∏ i ∈ Finset.Ico N (N + m), (1 - a i)) * s N + ∑ i ∈ Finset.Ico N (N + m), c i := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcoeff0 : 0 ≤ 1 - a (N + m) := sub_nonneg.mpr (ha (N + m)).2
    have hcoeff1 : 1 - a (N + m) ≤ 1 := sub_le_self _ (ha (N + m)).1
    have hsum0 : 0 ≤ ∑ i ∈ Finset.Ico N (N + m), c i :=
      Finset.sum_nonneg fun i _ ↦ hc₀ i
    have hmul := mul_le_mul_of_nonneg_left ih hcoeff0
    have hrec_m := hrec (N + m)
    have hprod_eq :
        ∏ i ∈ Finset.Ico N (N + (m + 1)), (1 - a i) =
          (1 - a (N + m)) * ∏ i ∈ Finset.Ico N (N + m), (1 - a i) := by
      have hico : Finset.Ico N (N + (m + 1)) = insert (N + m) (Finset.Ico N (N + m)) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.prod_insert (by simp)]
    have hsum_eq :
        ∑ i ∈ Finset.Ico N (N + (m + 1)), c i =
          (∑ i ∈ Finset.Ico N (N + m), c i) + c (N + m) := by
      have hico : Finset.Ico N (N + (m + 1)) = insert (N + m) (Finset.Ico N (N + m)) := by
        ext i
        simp only [Finset.mem_Ico, Finset.mem_insert]
        omega
      rw [hico, Finset.sum_insert (by simp), add_comm]
    have hsum_le :
        (1 - a (N + m)) * (∑ i ∈ Finset.Ico N (N + m), c i) ≤
          ∑ i ∈ Finset.Ico N (N + m), c i :=
      mul_le_of_le_one_left hsum0 hcoeff1
    rw [hprod_eq, hsum_eq, show N + (m + 1) = (N + m) + 1 by omega]
    nlinarith

/-- **Quantitative Xu Lemma (Product-Decay Form)**: if $(a_n) \subseteq [0, 1]$ has product-decay
modulus $A$, $0 \le c_n$ has series Cauchy modulus $\chi$, $0 \le s_n \le L$ with $L \ge 1$, and
$s_{n+1} \le (1 - a_n) s_n + c_n$ for all $n \in \mathbb{N}$, then $s_n \to 0$ with rate
$\Sigma^*(k) = A(\chi(2k + 1) + 1, 2 L (k + 1) - 1) + 1$. -/
theorem isRateOfConvergence_xu_prod {a c s : ℕ → ℝ} {A : ℕ → ℕ → ℕ} {χ : ℕ → ℕ} {L : ℕ}
    (hL : 1 ≤ L) (ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1) (hc₀ : ∀ n, 0 ≤ c n)
    (hs₀ : ∀ n, 0 ≤ s n) (hsL : ∀ n, s n ≤ L)
    (hrec : ∀ n, s (n + 1) ≤ (1 - a n) * s n + c n)
    (hχ : IsSeriesCauchyModulus c χ) (hA : IsProductDecayModulus a A) :
    IsRateOfConvergence s 0
      (fun k ↦ A (χ (2 * k + 1) + 1) (2 * L * (k + 1) - 1) + 1) := by
  intro k n hn
  set N : ℕ := χ (2 * k + 1) + 1
  set R : ℕ := 2 * L * (k + 1) - 1
  set M : ℕ := A N R
  have hNM : N ≤ M := hA.le_apply N R
  have hMn : M + 1 ≤ n := hn
  have hNn : N ≤ n := hNM.trans (Nat.le_succ_of_le (Nat.le_refl M) |>.trans hMn)
  have hstep := xu_prod_rec_step ha hc₀ hrec N (n - N)
  rw [Nat.add_sub_of_le hNn] at hstep
  have hprod_mono :
      ∏ i ∈ Finset.Ico N n, (1 - a i) ≤ ∏ i ∈ Finset.Icc N M, (1 - a i) := by
    have heq_l : Finset.Ico N n = Finset.Icc N (n - 1) := by
      ext i; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    rw [heq_l]
    exact prod_Icc_mono_of_mem_Icc ha hNM (by omega)
  have hR_pos : 1 ≤ 2 * L * (k + 1) :=
    Nat.mul_pos (Nat.mul_pos (by omega) hL) (Nat.succ_pos k)
  have hR_cast : ((R : ℕ) : ℝ) + 1 = 2 * (L : ℝ) * ((k : ℝ) + 1) := by
    have hnat : R + 1 = 2 * L * (k + 1) := Nat.sub_add_cancel hR_pos
    exact_mod_cast (by
      calc R + 1 = 2 * L * (k + 1) := hnat)
  have hprod_le : ∏ i ∈ Finset.Ico N n, (1 - a i) ≤ 1 / (2 * (L : ℝ) * ((k : ℝ) + 1)) := by
    refine hprod_mono.trans ?_
    simpa only [hR_cast] using hA.prod_le N R
  have hprod_nonneg : 0 ≤ ∏ i ∈ Finset.Ico N n, (1 - a i) :=
    Finset.prod_nonneg fun i _ ↦ sub_nonneg.mpr (ha i).2
  have hterm1 : (∏ i ∈ Finset.Ico N n, (1 - a i)) * s N ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    have hmul : (∏ i ∈ Finset.Ico N n, (1 - a i)) * s N ≤
        (1 / (2 * (L : ℝ) * ((k : ℝ) + 1))) * (L : ℝ) :=
      mul_le_mul hprod_le (hsL N) (hs₀ N) (by positivity)
    refine hmul.trans_eq ?_
    have hL_ne : (L : ℝ) ≠ 0 := by exact_mod_cast (by omega : L ≠ 0)
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
  have hterm2 : ∑ i ∈ Finset.Ico N n, c i ≤ 1 / (2 * ((k : ℝ) + 1)) := by
    obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_le hNn
    have hIcc : Finset.Ico N n = Finset.Icc (χ (2 * k + 1) + 1) (χ (2 * k + 1) + p) := by
      ext i
      simp only [Finset.mem_Ico, Finset.mem_Icc]
      omega
    rw [hIcc]
    have htail := sum_Icc_le_of_isSeriesCauchyModulus hc₀ hχ (k := 2 * k + 1)
      (n := χ (2 * k + 1)) le_rfl p
    have hcast : 1 / ((2 * k + 1 : ℕ) + 1 : ℝ) = 1 / (2 * ((k : ℝ) + 1)) := by
      push_cast; ring
    exact htail.trans_eq hcast
  have hhalf : 1 / (2 * ((k : ℝ) + 1)) + 1 / (2 * ((k : ℝ) + 1)) = 1 / ((k : ℝ) + 1) := by
    have hk_ne : ((k : ℝ) + 1) ≠ 0 := by positivity
    field_simp
    ring
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs₀ n)]
  linarith

end XuProduct

section RationalSchedule

private lemma log_succ_sub_log_le_inv {r : ℝ} (hr : 0 < r) :
    Real.log (r + 1) - Real.log r ≤ 1 / r := by
  have hdiv : (r + 1) / r = 1 + 1 / r := by field_simp
  have hpos : 0 < (r + 1) / r := by positivity
  rw [← Real.log_div (by positivity) hr.ne', hdiv]
  linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / r)]

private lemma log_sub_log_le_sum_Icc {m M J : ℕ} (hmM : m ≤ M) (hJ : 1 ≤ J) :
    Real.log (((M : ℝ) + (J : ℝ) + 1)) - Real.log ((m : ℝ) + (J : ℝ)) ≤
      ∑ i ∈ Finset.Icc m M, (1 : ℝ) / ((i : ℝ) + (J : ℝ)) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hmM
  induction p with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    have hJ_pos : (0 : ℝ) < (m : ℝ) + (J : ℝ) := by
      have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      positivity
    exact log_succ_sub_log_le_inv hJ_pos
  | succ p ih =>
    have ihp := ih (Nat.le_add_right m p)
    have hIcc : Finset.Icc m (m + (p + 1)) = insert (m + (p + 1)) (Finset.Icc m (m + p)) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp)]
    have hJ_pos : (0 : ℝ) < ((m + (p + 1) : ℕ) : ℝ) + (J : ℝ) := by
      have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
      positivity
    have hstep := log_succ_sub_log_le_inv hJ_pos
    have hcast1 : (((m + (p + 1) : ℕ) : ℝ) + (J : ℝ)) + 1 =
        (((m + (p + 1) : ℕ) : ℝ) + (J : ℝ) + 1) := by ring
    have hcast2 : (((m + p : ℕ) : ℝ) + (J : ℝ) + 1) =
        (((m + (p + 1) : ℕ) : ℝ) + (J : ℝ)) := by push_cast; ring
    rw [hcast1] at hstep
    rw [hcast2] at ihp
    linarith

/-- Explicit polynomial product-decay modulus for $a_n = \frac{\gamma}{n + J}$ ($J \ge 1$,
$\gamma \in (0, 1]$):
$A(m, k) = \lceil (m + J)(k + 1)^{1/\gamma} \rceil - J$. -/
theorem isProductDecayModulus_div_add {J : ℕ} {γ : ℝ} (hJ : 1 ≤ J) (hγ₀ : 0 < γ) (hγ₁ : γ ≤ 1) :
    IsProductDecayModulus (fun n : ℕ ↦ γ / ((n : ℝ) + (J : ℝ)))
      (fun m k ↦ Nat.ceil (((m : ℝ) + (J : ℝ)) * ((k : ℝ) + 1) ^ (1 / γ)) - J) := by
  intro m k
  set M : ℕ := Nat.ceil (((m : ℝ) + (J : ℝ)) * ((k : ℝ) + 1) ^ (1 / γ)) - J
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hexp_nonneg : 0 ≤ 1 / γ := div_nonneg zero_le_one hγ₀.le
  have hrpow_ge1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ (1 / γ) := Real.one_le_rpow hk1 hexp_nonneg
  have hmJ_pos : (0 : ℝ) < (m : ℝ) + (J : ℝ) := by
    have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
    positivity
  have hmJ_le : ((m + J : ℕ) : ℝ) ≤ ((m : ℝ) + (J : ℝ)) * ((k : ℝ) + 1) ^ (1 / γ) := by
    push_cast
    exact le_mul_of_one_le_right hmJ_pos.le hrpow_ge1
  have hmJ_ceil : m + J ≤ Nat.ceil (((m : ℝ) + (J : ℝ)) * ((k : ℝ) + 1) ^ (1 / γ)) :=
    Nat.cast_le.mp (hmJ_le.trans (Nat.le_ceil _))
  have hmM : m ≤ M := by omega
  refine ⟨hmM, ?_⟩
  by_cases hzero : γ = 1 ∧ J = 1 ∧ m = 0
  · obtain ⟨rfl, rfl, rfl⟩ := hzero
    have h0_mem : (0 : ℕ) ∈ Finset.Icc 0 M := Finset.mem_Icc.mpr ⟨le_rfl, hmM⟩
    have hprod0 : ∏ i ∈ Finset.Icc 0 M, (1 - (1 : ℝ) / ((i : ℝ) + (1 : ℕ))) = 0 :=
      Finset.prod_eq_zero h0_mem (by norm_num)
    rw [hprod0]
    positivity
  · have hpos_fac : ∀ i ∈ Finset.Icc m M, 0 < 1 - γ / ((i : ℝ) + (J : ℝ)) := by
      intro i hi
      rw [Finset.mem_Icc] at hi
      have hden_pos : (0 : ℝ) < (i : ℝ) + (J : ℝ) := by
        have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
        positivity
      rw [sub_pos, div_lt_one hden_pos]
      rcases lt_or_eq_of_le hγ₁ with hγlt | rfl
      · have h1 : (1 : ℝ) ≤ (i : ℝ) + (J : ℝ) := by
          have : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast hJ
          linarith [Nat.cast_nonneg (α := ℝ) i]
        linarith
      · have hgt : 1 < i + J := by
          rcases Nat.eq_zero_or_pos m with rfl | hm_pos
          · have hJne : J ≠ 1 := fun hJ1 ↦ hzero ⟨rfl, hJ1, rfl⟩
            omega
          · omega
        exact_mod_cast hgt
    have hP_pos : 0 < ∏ i ∈ Finset.Icc m M, (1 - γ / ((i : ℝ) + (J : ℝ))) :=
      Finset.prod_pos hpos_fac
    have hlog_prod :
        Real.log (∏ i ∈ Finset.Icc m M, (1 - γ / ((i : ℝ) + (J : ℝ)))) =
          ∑ i ∈ Finset.Icc m M, Real.log (1 - γ / ((i : ℝ) + (J : ℝ))) :=
      Real.log_prod fun i hi ↦ (hpos_fac i hi).ne'
    have hlog_fac : ∀ i ∈ Finset.Icc m M,
        Real.log (1 - γ / ((i : ℝ) + (J : ℝ))) ≤ -γ * (1 / ((i : ℝ) + (J : ℝ))) := by
      intro i hi
      have hle := Real.log_le_sub_one_of_pos (hpos_fac i hi)
      linarith [show -(γ / ((i : ℝ) + (J : ℝ))) = -γ * (1 / ((i : ℝ) + (J : ℝ))) by ring]
    have hlog_sum :
        Real.log (∏ i ∈ Finset.Icc m M, (1 - γ / ((i : ℝ) + (J : ℝ)))) ≤
          -γ * ∑ i ∈ Finset.Icc m M, (1 : ℝ) / ((i : ℝ) + (J : ℝ)) := by
      rw [hlog_prod, Finset.mul_sum]
      exact Finset.sum_le_sum hlog_fac
    have hM_J_eq : M + J = Nat.ceil (((m : ℝ) + (J : ℝ)) * ((k : ℝ) + 1) ^ (1 / γ)) := by omega
    have hceil_lt :
        ((m : ℝ) + (J : ℝ)) * ((k : ℝ) + 1) ^ (1 / γ) < (M : ℝ) + (J : ℝ) + 1 := by
      have hle : ((m : ℝ) + (J : ℝ)) * ((k : ℝ) + 1) ^ (1 / γ) ≤ ((M + J : ℕ) : ℝ) := by
        rw [hM_J_eq]
        exact Nat.le_ceil _
      push_cast at hle
      linarith
    have hratio : ((k : ℝ) + 1) ^ (1 / γ) < ((M : ℝ) + (J : ℝ) + 1) / ((m : ℝ) + (J : ℝ)) := by
      rw [lt_div_iff₀ hmJ_pos, mul_comm]
      exact hceil_lt
    have hrpow_pos : 0 < ((k : ℝ) + 1) ^ (1 / γ) := Real.rpow_pos_of_pos (by positivity) _
    have hlog_ratio :
        (1 / γ) * Real.log ((k : ℝ) + 1) ≤
          Real.log ((M : ℝ) + (J : ℝ) + 1) - Real.log ((m : ℝ) + (J : ℝ)) := by
      rw [← Real.log_rpow (by positivity), ← Real.log_div (by positivity) hmJ_pos.ne']
      exact (Real.log_lt_log hrpow_pos hratio).le
    have htel := log_sub_log_le_sum_Icc hmM hJ
    have hlog_final :
        Real.log (∏ i ∈ Finset.Icc m M, (1 - γ / ((i : ℝ) + (J : ℝ)))) ≤
          Real.log (1 / ((k : ℝ) + 1)) := by
      have hmul_neg : -γ * ∑ i ∈ Finset.Icc m M, (1 : ℝ) / ((i : ℝ) + (J : ℝ)) ≤
          -γ * ((1 / γ) * Real.log ((k : ℝ) + 1)) := by
        have hsum_ge : (1 / γ) * Real.log ((k : ℝ) + 1) ≤
            ∑ i ∈ Finset.Icc m M, (1 : ℝ) / ((i : ℝ) + (J : ℝ)) :=
          hlog_ratio.trans htel
        nlinarith
      have hsimp :
          -γ * ((1 / γ) * Real.log ((k : ℝ) + 1)) = Real.log (1 / ((k : ℝ) + 1)) := by
        have hlog_inv : Real.log (1 / ((k : ℝ) + 1)) = -Real.log ((k : ℝ) + 1) := by
          rw [one_div, Real.log_inv]
        rw [hlog_inv]
        field_simp
      linarith
    exact (Real.log_le_log_iff hP_pos (by positivity)).mp hlog_final

end RationalSchedule

section Witnesses

/-- Positive witness for `QuantitativeRates.IsProductDecayModulus` and
`QuantitativeRates.tendsto_prod_zero_of_isProductDecayModulus`: the shifted harmonic step size
$a_n = \frac{1}{n + 2}$ has product-decay modulus $A(m, k) = (m + 2)(k + 1) - 2$, and its
tail products vanish at infinity. -/
theorem isProductDecayModulus_inv_add_two_witness :
    let a : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 2)
    let A : ℕ → ℕ → ℕ := fun m k ↦ (m + 2) * (k + 1) - 2
    (∀ n, a n ∈ Set.Icc (0 : ℝ) 1) ∧ IsProductDecayModulus a A ∧
      ∀ m : ℕ, Filter.Tendsto (fun N ↦ ∏ i ∈ Finset.Icc m N, (1 - a i)) Filter.atTop (𝓝 0) := by
  intro a A
  have ha : ∀ n, a n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦
    ⟨by dsimp [a]; positivity,
      by dsimp [a]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]⟩
  have hraw := isProductDecayModulus_div_add (J := 2) (γ := 1) (by omega) zero_lt_one le_rfl
  have hA : IsProductDecayModulus a A := by
    have hfun : (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + ((2 : ℕ) : ℝ))) = a := by
      ext n; simp [a]
    have hAeq : (fun m k : ℕ ↦
        Nat.ceil (((m : ℝ) + ((2 : ℕ) : ℝ)) * ((k : ℝ) + 1) ^ (1 / (1 : ℝ))) - 2) = A := by
      ext m k
      have hcast : ((m : ℝ) + ((2 : ℕ) : ℝ)) * ((k : ℝ) + 1) ^ (1 / (1 : ℝ)) =
          (((m + 2) * (k + 1) : ℕ) : ℝ) := by
        rw [div_one, Real.rpow_one]
        push_cast
        ring
      rw [hcast, Nat.ceil_natCast]
    rwa [hfun, hAeq] at hraw
  exact ⟨ha, hA, tendsto_prod_zero_of_isProductDecayModulus ha hA⟩

private lemma one_sub_sum_le_prod_one_sub {f : ℕ → ℝ}
    (hf₀ : ∀ i, 0 ≤ f i) (hf₁ : ∀ i, f i ≤ 1) (m : ℕ) :
    1 - ∑ i ∈ Finset.range m, f i ≤ ∏ i ∈ Finset.range m, (1 - f i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, Finset.prod_range_succ]
    have h1 : 0 ≤ 1 - f m := sub_nonneg.mpr (hf₁ m)
    have h2 : 0 ≤ ∑ i ∈ Finset.range m, f i := Finset.sum_nonneg fun i _ ↦ hf₀ i
    have h3 : (1 - ∑ i ∈ Finset.range m, f i) * (1 - f m) ≤
        (∏ i ∈ Finset.range m, (1 - f i)) * (1 - f m) :=
      mul_le_mul_of_nonneg_right ih h1
    nlinarith [mul_nonneg h2 (hf₀ m)]

/-- Sharpness witness: the summable geometric step sequence $a_n = 2^{-(n + 2)}$ admits no
product-decay modulus, because every product $\prod_{i=0}^N (1 - a_i)$ satisfies
$\prod_{i=0}^N (1 - a_i) \ge \frac{1}{2} > \frac{1}{3}$. -/
theorem not_isProductDecayModulus_geom_quarter :
    ¬ ∃ A : ℕ → ℕ → ℕ, IsProductDecayModulus (fun n : ℕ ↦ (1 / 2 : ℝ) ^ (n + 2)) A := by
  rintro ⟨A, hA⟩
  have hprod := hA.prod_le 0 2
  have hrange : Finset.Icc 0 (A 0 2) = Finset.range (A 0 2 + 1) := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_range]
    omega
  rw [hrange] at hprod
  have hbern := one_sub_sum_le_prod_one_sub
    (f := fun i : ℕ ↦ (1 / 2 : ℝ) ^ (i + 2)) (fun _ ↦ by positivity)
    (fun i ↦ pow_le_one₀ (by positivity) (by norm_num)) (A 0 2 + 1)
  have hsum_gen : ∀ M : ℕ,
      ∑ i ∈ Finset.range M, (1 / 2 : ℝ) ^ (i + 2) = 1 / 2 - (1 / 2 : ℝ) ^ (M + 1) := by
    intro M
    induction M with
    | zero => norm_num
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  have hsum := hsum_gen (A 0 2 + 1)
  rw [hsum] at hbern
  have hpow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (A 0 2 + 2) := by positivity
  norm_num at hprod
  linarith

end Witnesses

end QuantitativeRates

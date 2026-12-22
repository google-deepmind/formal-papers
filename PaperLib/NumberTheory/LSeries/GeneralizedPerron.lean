module

public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import TauCeti.NumberTheory.ArithmeticDirichletSeries.Perron.Basic

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Order.SuccPred.LinearLocallyFinite
import Mathlib.Topology.DiscreteSubset

/-!
# Generalized $t$-Dirichlet Series and Perron's Formula

This module develops generalized $t$-Dirichlet series $D_{a, t}(s) = \sum_{n=0}^{\infty} a_n
t_n^{-s}$ indexed by a strictly increasing positive frequency sequence $t : \mathbb{N} \to
\mathbb{R}$, together with their sharp and half-weighted summatory functions, truncated and
limiting Perron integral formulas, and abscissa, boundary-blowup, pole-obstruction, and
logarithmic-asymptotic results under nonnegative quadratic summatory growth.

## Main declarations

- `Real.finite_inter_Iic_of_no_accPt_Ici`, `Real.exists_least_of_no_accPt_Ici`: bounded
  finiteness and existence of a least element for subsets $S \subseteq [0, \infty)$ with no
  accumulation points in $[0, \infty)$.
- `Real.orderIsoNatOfNoAccPtIci`, `Real.coe_orderIsoNatOfNoAccPtIci_strictMono`,
  `Real.range_coe_orderIsoNatOfNoAccPtIci`,
  `Real.tendsto_coe_orderIsoNatOfNoAccPtIci_atTop`,
  `Real.exists_strictMono_range_eq_of_no_accPt_Ici`, `Real.eq_of_strictMono_range_eq`:
  canonical order-isomorphic enumeration $\mathbb{N} \simeq_o S$ for infinite discrete
  subsets $S \subseteq [0, \infty)$ and uniqueness of strictly increasing real enumerations.
- `LSeries.tDirichletSeries`, `LSeries.tSummatory`, `LSeries.tSummatoryHalf`: generalized
  $t$-Dirichlet series, sharp summatory function, and half-weighted Perron summatory function, with
  `_def`, `_apply`, and `TauCeti.perronStep` representation lemmas.
- `LSeries.truncatedPerron_tDirichletSeries`, `LSeries.tendsto_truncatedPerron_tDirichletSeries`:
  finite-height Perron interchange on $[-T, T]$ and limiting Perron formula converging to
  `LSeries.tSummatoryHalf a t x`.
- `LSeries.summable_real_tDirichletSeries_two_mul_iff`,
  `LSeries.summable_tDirichletSeries_two_mul_iff`: exact half-plane of convergence
  $\mathrm{Re}(s) > 1$ for $D_{a, t}(2 s)$ under nonnegative quadratic summatory growth.
- `LSeries.tendsto_tDirichletSeries_two_mul_nhdsGT_one`,
  `LSeries.not_continuousAt_of_eq_tDirichletSeries_two_mul`,
  `LSeries.not_differentiableAt_of_eq_tDirichletSeries_two_mul`,
  `LSeries.meromorphicOrderAt_lt_zero_of_eq_tDirichletSeries_two_mul`: right-axis blowup as
  $\sigma \to 1^+$, non-extendability across $s = 1$, and pole obstruction for meromorphic
  continuations at $s = 1$.
- `LSeries.tendsto_log_tSummatory_div_two_mul_log`,
  `LSeries.tendsto_log_tSummatory_seq_div_two_mul_log`: logarithmic growth asymptotic
  $\log A(x) / (2 \log x) \to 1$.
- `LSeries.quadraticGrowth_natCast_succ`: benchmark quadratic-growth witness $t_n = n + 1$,
  $a_n = n + 1$.

## References

* Michael Montoro, *The Hlawka Zeta Function as a Respectable Object*, arXiv:1810.00382 (2018)
  (source licensed under CC0 1.0).
-/

@[expose] public section

open Filter Topology
open scoped Real

/-! ### 1. Discrete Nonnegative Real Subsets and Order Enumeration -/

namespace Real

/-- Every initial segment `S ∩ Set.Iic B` of a subset `S ⊆ Set.Ici (0 : ℝ)` with no accumulation
points in `Set.Ici 0` is finite. -/
theorem finite_inter_Iic_of_no_accPt_Ici {S : Set ℝ} (hS0 : S ⊆ Set.Ici (0 : ℝ))
    (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 S)) (B : ℝ) :
    (S ∩ Set.Iic B).Finite := by
  by_cases hB : B < 0
  · have hempty : S ∩ Set.Iic B = ∅ := by
      ext y
      simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_and]
      intro hy
      have hy0 : 0 ≤ y := hS0 hy
      linarith
    rw [hempty]
    exact Set.finite_empty
  · push Not at hB
    by_contra hinf
    have hsub : S ∩ Set.Iic B ⊆ Set.Icc (0 : ℝ) B := fun y hy ↦ ⟨hS0 hy.1, hy.2⟩
    obtain ⟨x, hxK, hxacc⟩ :=
      Set.Infinite.exists_accPt_of_subset_isCompact hinf isCompact_Icc hsub
    exact hacc x hxK.1 (hxacc.mono (Filter.principal_mono.mpr Set.inter_subset_left))

/-- Every nonempty subset `S ⊆ Set.Ici (0 : ℝ)` with no accumulation points in `Set.Ici 0` has a
least element. -/
theorem exists_least_of_no_accPt_Ici {S : Set ℝ} (hS0 : S ⊆ Set.Ici (0 : ℝ))
    (hne : S.Nonempty) (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 S)) :
    ∃ m ∈ S, ∀ y ∈ S, m ≤ y := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hfin : (S ∩ Set.Iic x₀).Finite := finite_inter_Iic_of_no_accPt_Ici hS0 hacc x₀
  let F : Finset ℝ := hfin.toFinset
  have hx₀F : x₀ ∈ F := hfin.mem_toFinset.mpr ⟨hx₀, le_rfl⟩
  let m : ℝ := F.min' ⟨x₀, hx₀F⟩
  have hmA : m ∈ S ∩ Set.Iic x₀ := hfin.mem_toFinset.mp (F.min'_mem ⟨x₀, hx₀F⟩)
  refine ⟨m, hmA.1, fun y hy ↦ ?_⟩
  rcases le_or_gt y x₀ with hyx₀ | hx₀y
  · exact F.min'_le y (hfin.mem_toFinset.mpr ⟨hy, hyx₀⟩)
  · exact le_trans hmA.2 hx₀y.le

/-- Any infinite subset `S ⊆ Set.Ici (0 : ℝ)` with no accumulation points in `Set.Ici 0` is
canonically order-isomorphic to `ℕ`. -/
noncomputable def orderIsoNatOfNoAccPtIci {S : Set ℝ} (hS0 : S ⊆ Set.Ici (0 : ℝ))
    (hinf : S.Infinite) (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 S)) :
    ℕ ≃o S := by
  classical
  have hleast : ∃ m ∈ S, ∀ y ∈ S, m ≤ y :=
    exists_least_of_no_accPt_Ici hS0 hinf.nonempty hacc
  let _ : OrderBot S :=
    { bot := ⟨hleast.choose, hleast.choose_spec.1⟩
      bot_le := fun y ↦ hleast.choose_spec.2 y.val y.property }
  let _ : NoMaxOrder S := by
    refine ⟨fun a ↦ ?_⟩
    have hfin : (S ∩ Set.Iic (a : ℝ)).Finite :=
      finite_inter_Iic_of_no_accPt_Ici hS0 hacc (a : ℝ)
    have hdiff : (S \ (S ∩ Set.Iic (a : ℝ))).Infinite := hinf.sdiff hfin
    obtain ⟨y, hyS, hyN⟩ := hdiff.nonempty
    have hlt : (a : ℝ) < y := by
      by_contra hle
      push Not at hle
      exact hyN ⟨hyS, hle⟩
    exact ⟨⟨y, hyS⟩, hlt⟩
  let _ : LocallyFiniteOrder S := by
    refine LocallyFiniteOrder.ofFiniteIcc fun a b ↦ ?_
    have hfin : (S ∩ Set.Iic (b : ℝ)).Finite :=
      finite_inter_Iic_of_no_accPt_Ici hS0 hacc (b : ℝ)
    have himg : ((Subtype.val : S → ℝ) '' Set.Icc a b).Finite :=
      hfin.subset fun y ⟨x, hx, hxy⟩ ↦ hxy ▸ ⟨x.property, hx.2⟩
    exact himg.of_finite_image Subtype.val_injective.injOn
  let _ : SuccOrder S := LinearLocallyFiniteOrder.succOrder S
  let _ : PredOrder S := LinearLocallyFiniteOrder.predOrder S
  exact (orderIsoNatOfLinearSuccPredArch (ι := S)).symm

/-- The canonical enumeration `fun n ↦ (orderIsoNatOfNoAccPtIci ... n : ℝ)` is strictly
monotone. -/
theorem coe_orderIsoNatOfNoAccPtIci_strictMono {S : Set ℝ} (hS0 : S ⊆ Set.Ici (0 : ℝ))
    (hinf : S.Infinite) (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 S)) :
    StrictMono (fun n : ℕ ↦ (orderIsoNatOfNoAccPtIci hS0 hinf hacc n : ℝ)) :=
  fun _ _ h ↦ (orderIsoNatOfNoAccPtIci hS0 hinf hacc).strictMono h

/-- The canonical enumeration `fun n ↦ (orderIsoNatOfNoAccPtIci ... n : ℝ)` has range `S`. -/
theorem range_coe_orderIsoNatOfNoAccPtIci {S : Set ℝ} (hS0 : S ⊆ Set.Ici (0 : ℝ))
    (hinf : S.Infinite) (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 S)) :
    Set.range (fun n : ℕ ↦ (orderIsoNatOfNoAccPtIci hS0 hinf hacc n : ℝ)) = S := by
  ext y
  constructor
  · rintro ⟨n, rfl⟩
    exact (orderIsoNatOfNoAccPtIci hS0 hinf hacc n).property
  · intro hy
    obtain ⟨n, hn⟩ := (orderIsoNatOfNoAccPtIci hS0 hinf hacc).surjective ⟨y, hy⟩
    exact ⟨n, congrArg Subtype.val hn⟩

/-- The canonical enumeration `fun n ↦ (orderIsoNatOfNoAccPtIci ... n : ℝ)` tends to
`+∞`. -/
theorem tendsto_coe_orderIsoNatOfNoAccPtIci_atTop {S : Set ℝ} (hS0 : S ⊆ Set.Ici (0 : ℝ))
    (hinf : S.Infinite) (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 S)) :
    Tendsto (fun n : ℕ ↦ (orderIsoNatOfNoAccPtIci hS0 hinf hacc n : ℝ)) atTop atTop := by
  let e := orderIsoNatOfNoAccPtIci hS0 hinf hacc
  rw [tendsto_atTop_atTop]
  intro B
  have hfin : (S ∩ Set.Iic B).Finite := finite_inter_Iic_of_no_accPt_Ici hS0 hacc B
  obtain ⟨y, hyS, hyN⟩ := (hinf.sdiff hfin).nonempty
  have hBy : B < y := by
    by_contra hle
    push Not at hle
    exact hyN ⟨hyS, hle⟩
  obtain ⟨N, hN⟩ := e.surjective ⟨y, hyS⟩
  refine ⟨N, fun n hn ↦ ?_⟩
  have hle : (e N : ℝ) ≤ (e n : ℝ) := e.monotone hn
  have heN : (e N : ℝ) = y := congrArg Subtype.val hN
  linarith

/-- Any infinite subset `S ⊆ Set.Ici (0 : ℝ)` with no accumulation points in `Set.Ici 0` is the
range of a strictly increasing real sequence tending to `+∞`. -/
theorem exists_strictMono_range_eq_of_no_accPt_Ici {S : Set ℝ} (hS0 : S ⊆ Set.Ici (0 : ℝ))
    (hinf : S.Infinite) (hacc : ∀ x ∈ Set.Ici (0 : ℝ), ¬ AccPt x (𝓟 S)) :
    ∃ t : ℕ → ℝ, StrictMono t ∧ Set.range t = S ∧ Tendsto t atTop atTop :=
  ⟨fun n ↦ (orderIsoNatOfNoAccPtIci hS0 hinf hacc n : ℝ),
    coe_orderIsoNatOfNoAccPtIci_strictMono hS0 hinf hacc,
    range_coe_orderIsoNatOfNoAccPtIci hS0 hinf hacc,
    tendsto_coe_orderIsoNatOfNoAccPtIci_atTop hS0 hinf hacc⟩

/-- Uniqueness of strictly increasing enumerations from `ℕ` into `ℝ` with a given range. -/
theorem eq_of_strictMono_range_eq {t₁ t₂ : ℕ → ℝ} (ht₁ : StrictMono t₁)
    (ht₂ : StrictMono t₂) (hr : Set.range t₁ = Set.range t₂) : t₁ = t₂ :=
  StrictMono.eq_of_range_eq ht₁ ht₂ hr

end Real

/-! ### 2. Generalized $t$-Dirichlet Series and Summatory Functions -/

namespace LSeries

open Complex MeasureTheory
open scoped ENNReal

section Defs

/-- Generalized $t$-Dirichlet series $\sum_{n=0}^{\infty} a_n\,t(n)^{-s}$ attached to a
coefficient sequence `a : ℕ → ℂ` and frequency sequence `t : ℕ → ℝ`. -/
noncomputable def tDirichletSeries (a : ℕ → ℂ) (t : ℕ → ℝ) (s : ℂ) : ℂ :=
  ∑' n : ℕ, a n * (t n : ℂ) ^ (-s)

/-- Definitional unfolding of `LSeries.tDirichletSeries` as a function of `s`. -/
theorem tDirichletSeries_def (a : ℕ → ℂ) (t : ℕ → ℝ) :
    tDirichletSeries a t = fun s : ℂ ↦ ∑' n : ℕ, a n * (t n : ℂ) ^ (-s) :=
  rfl

/-- Pointwise defining equation of `LSeries.tDirichletSeries`. -/
theorem tDirichletSeries_apply (a : ℕ → ℂ) (t : ℕ → ℝ) (s : ℂ) :
    tDirichletSeries a t s = ∑' n : ℕ, a n * (t n : ℂ) ^ (-s) :=
  rfl

/-- A generalized $t$-Dirichlet series with identically zero coefficients vanishes identically. -/
@[simp, grind =]
theorem tDirichletSeries_zero_coeff (t : ℕ → ℝ) (s : ℂ) :
    tDirichletSeries (0 : ℕ → ℂ) t s = 0 := by
  simp [tDirichletSeries_apply]

/-- Sharp summatory function $\sum_{n : t(n) \le x} a_n$ of a generalized $t$-Dirichlet
series. -/
noncomputable def tSummatory (a : ℕ → ℂ) (t : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, if t n ≤ x then a n else 0

/-- Definitional unfolding of `LSeries.tSummatory` as a function of `x`. -/
theorem tSummatory_def (a : ℕ → ℂ) (t : ℕ → ℝ) :
    tSummatory a t = fun x : ℝ ↦ ∑' n : ℕ, if t n ≤ x then a n else 0 :=
  rfl

/-- Pointwise defining equation of `LSeries.tSummatory`. -/
theorem tSummatory_apply (a : ℕ → ℂ) (t : ℕ → ℝ) (x : ℝ) :
    tSummatory a t x = ∑' n : ℕ, if t n ≤ x then a n else 0 :=
  rfl

/-- The sharp summatory function with zero coefficients vanishes everywhere. -/
@[simp, grind =]
theorem tSummatory_zero_coeff (t : ℕ → ℝ) (x : ℝ) :
    tSummatory (0 : ℕ → ℂ) t x = 0 := by
  simp [tSummatory_apply]

/-- Half-weighted Perron summatory function $\sum_{n : t(n) < x} a_n + \frac{1}{2}
\sum_{n : t(n) = x} a_n$ of a generalized $t$-Dirichlet series. -/
noncomputable def tSummatoryHalf (a : ℕ → ℂ) (t : ℕ → ℝ) (x : ℝ) : ℂ :=
  ∑' n : ℕ, if t n < x then a n else if t n = x then a n / 2 else 0

/-- Definitional unfolding of `LSeries.tSummatoryHalf` as a function of `x`. -/
theorem tSummatoryHalf_def (a : ℕ → ℂ) (t : ℕ → ℝ) :
    tSummatoryHalf a t =
      fun x : ℝ ↦ ∑' n : ℕ, if t n < x then a n else if t n = x then a n / 2 else 0 :=
  rfl

/-- Pointwise defining equation of `LSeries.tSummatoryHalf`. -/
theorem tSummatoryHalf_apply (a : ℕ → ℂ) (t : ℕ → ℝ) (x : ℝ) :
    tSummatoryHalf a t x =
      ∑' n : ℕ, if t n < x then a n else if t n = x then a n / 2 else 0 :=
  rfl

/-- The half-weighted summatory function with zero coefficients vanishes everywhere. -/
@[simp, grind =]
theorem tSummatoryHalf_zero_coeff (t : ℕ → ℝ) (x : ℝ) :
    tSummatoryHalf (0 : ℕ → ℂ) t x = 0 := by
  simp [tSummatoryHalf_apply]

/-- Pointwise identification of `a n * TauCeti.perronStep (x / t n)` with the half-weighted
summand when `0 < t n`. -/
theorem mul_perronStep_div_eq_ite {a : ℕ → ℂ} {t : ℕ → ℝ} (htn : ∀ n : ℕ, 0 < t n)
    (x : ℝ) (n : ℕ) :
    a n * TauCeti.perronStep (x / t n) =
      if t n < x then a n else if t n = x then a n / 2 else 0 := by
  have hpos := htn n
  rcases lt_trichotomy (t n) x with hlt | heq | hgt
  · have h1 : 1 < x / t n := (one_lt_div hpos).2 hlt
    rw [ite_eq_left hlt, TauCeti.perronStep_of_one_lt h1, mul_one]
  · have h1 : x / t n = 1 := (div_eq_one_iff_eq hpos.ne').2 heq.symm
    have hnot : ¬ t n < x := by rw [heq]; exact lt_irrefl x
    rw [ite_eq_right hnot, ite_eq_left heq, h1, TauCeti.perronStep_one]
    ring
  · have h1 : x / t n < 1 := (div_lt_one hpos).2 hgt
    rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hgt.ne',
      TauCeti.perronStep_of_lt_one h1, mul_zero]

/-- Representation of `LSeries.tSummatoryHalf` as `∑' n, a n * TauCeti.perronStep (x / t n)` when
all frequencies are positive. -/
theorem tSummatoryHalf_eq_tsum_mul_perronStep (a : ℕ → ℂ) {t : ℕ → ℝ}
    (htn : ∀ n : ℕ, 0 < t n) (x : ℝ) :
    tSummatoryHalf a t x = ∑' n : ℕ, a n * TauCeti.perronStep (x / t n) := by
  rw [tSummatoryHalf_apply]
  exact tsum_congr fun n ↦ (mul_perronStep_div_eq_ite htn x n).symm

/-- Whenever `t` tends to `+∞`, the sharp summatory function reduces to a finite sum over the
indices in `Finset.range N` with `t n ≤ x`, for any `N` beyond which `x < t n`. -/
theorem tSummatory_eq_sum_filter (a : ℕ → ℂ) {t : ℕ → ℝ} {x : ℝ} {N : ℕ}
    (hN : ∀ n : ℕ, N ≤ n → x < t n) :
    tSummatory a t x = ∑ n ∈ (Finset.range N).filter (fun n ↦ t n ≤ x), a n := by
  classical
  rw [tSummatory_apply, tsum_eq_sum (s := Finset.range N) fun n hn ↦ ?_]
  · rw [Finset.sum_filter]
  · rw [Finset.mem_range, not_lt] at hn
    exact ite_eq_right (not_le.mpr (hN n hn))

/-- When `x` does not lie in the range of `t`, the half-weighted summatory function coincides
with the sharp summatory function. -/
theorem tSummatoryHalf_eq_tSummatory_of_notMem_range (a : ℕ → ℂ) {t : ℕ → ℝ} {x : ℝ}
    (hx : x ∉ Set.range t) : tSummatoryHalf a t x = tSummatory a t x := by
  rw [tSummatoryHalf_apply, tSummatory_apply]
  refine tsum_congr fun n ↦ ?_
  have hne : t n ≠ x := fun h ↦ hx ⟨n, h⟩
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [ite_eq_left hlt, ite_eq_left hlt.le]
  · rw [ite_eq_right (not_lt.mpr hgt.le), ite_eq_right hne,
      ite_eq_right (not_le.mpr hgt)]

end Defs

/-! ### 3. Perron's Formula for Generalized $t$-Dirichlet Series -/

section Perron

private theorem pos_of_strictMono_pos {t : ℕ → ℝ} (ht : StrictMono t) (ht0 : 0 < t 0)
    (n : ℕ) : 0 < t n :=
  lt_of_lt_of_le ht0 (ht.monotone (Nat.zero_le n))

private theorem norm_term_tDirichlet_eq {a : ℕ → ℂ} {t : ℕ → ℝ} (htn : ∀ n : ℕ, 0 < t n)
    (σ τ : ℝ) (n : ℕ) :
    ‖a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I))‖ = ‖a n‖ * (t n) ^ (-σ) := by
  rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos (htn n)]
  simp

private theorem summable_tDirichlet_line {a : ℕ → ℂ} {t : ℕ → ℝ} (htn : ∀ n : ℕ, 0 < t n)
    {σ : ℝ} (hsum : Summable fun n : ℕ ↦ ‖a n‖ * (t n) ^ (-σ)) (τ : ℝ) :
    Summable fun n : ℕ ↦ a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I)) :=
  Summable.of_norm (hsum.congr fun n ↦ (norm_term_tDirichlet_eq htn σ τ n).symm)

private theorem term_mul_perronIntegrand_eq {a : ℕ → ℂ} {t : ℕ → ℝ} (htn : ∀ n : ℕ, 0 < t n)
    {x : ℝ} (hx : 0 < x) (σ τ : ℝ) (n : ℕ) :
    a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I)) * TauCeti.perronIntegrand x σ τ =
      a n * TauCeti.perronIntegrand (x / t n) σ τ := by
  have htpos := htn n
  rw [TauCeti.perronIntegrand_def, TauCeti.perronIntegrand_def, Complex.ofReal_div,
    Complex.div_cpow_ofReal_nonneg hx.le htpos.le, Complex.cpow_neg]
  ring

private theorem continuous_tDirichlet_term_line (a : ℕ → ℂ) {t : ℕ → ℝ}
    (htn : ∀ n : ℕ, 0 < t n) (σ : ℝ) (n : ℕ) :
    Continuous fun τ : ℝ ↦ a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I)) := by
  have hline : Continuous fun τ : ℝ ↦ -((σ : ℂ) + τ * I) :=
    (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).neg
  have hne : (t n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (htn n).ne'
  have hcpow : Continuous fun z : ℂ ↦ (t n : ℂ) ^ z :=
    continuous_iff_continuousAt.2 fun _ ↦ continuousAt_id.const_cpow (Or.inl hne)
  exact continuous_const.mul (hcpow.comp hline)

private theorem lintegral_norm_tDirichlet_mul_perron_ne_top {a : ℕ → ℂ} {t : ℕ → ℝ}
    (htn : ∀ n : ℕ, 0 < t n) {σ x R : ℝ} (hσ : 0 < σ) (hx : 0 < x)
    (hsum : Summable fun n : ℕ ↦ ‖a n‖ * (t n) ^ (-σ)) :
    ∑' n : ℕ, ∫⁻ τ in Set.Ioc (-R) R,
        ‖a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I)) * TauCeti.perronIntegrand x σ τ‖ₑ ≠ ∞ := by
  have hstep : ∀ n : ℕ, ∫⁻ τ in Set.Ioc (-R) R,
      ‖a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I)) * TauCeti.perronIntegrand x σ τ‖ₑ ≤
        ENNReal.ofReal (‖a n‖ * (t n) ^ (-σ) * (x ^ σ / σ)) * ENNReal.ofReal (2 * R) := by
    intro n
    have hbd : ∀ τ : ℝ,
        ‖a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I)) * TauCeti.perronIntegrand x σ τ‖ₑ ≤
          ENNReal.ofReal (‖a n‖ * (t n) ^ (-σ) * (x ^ σ / σ)) := by
      intro τ
      rw [← ofReal_norm]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [norm_mul, norm_term_tDirichlet_eq htn, TauCeti.norm_perronIntegrand hx]
      have hge : σ ≤ Real.sqrt (σ ^ 2 + τ ^ 2) :=
        (Real.sqrt_sq hσ.le).ge.trans (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg τ]))
      have hxσ : 0 ≤ x ^ σ := Real.rpow_nonneg hx.le σ
      have hnonneg : 0 ≤ ‖a n‖ * (t n) ^ (-σ) :=
        mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (htn n).le _)
      gcongr
    calc ∫⁻ τ in Set.Ioc (-R) R,
          ‖a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I)) * TauCeti.perronIntegrand x σ τ‖ₑ
        ≤ ∫⁻ _ in Set.Ioc (-R) R, ENNReal.ofReal (‖a n‖ * (t n) ^ (-σ) * (x ^ σ / σ)) :=
          lintegral_mono hbd
      _ = ENNReal.ofReal (‖a n‖ * (t n) ^ (-σ) * (x ^ σ / σ)) * ENNReal.ofReal (2 * R) := by
          have hlen : R - -R = 2 * R := by ring
          rw [setLIntegral_const, Real.volume_Ioc, hlen]
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum hstep) ?_)
  rw [ENNReal.tsum_mul_right]
  refine ENNReal.mul_lt_top ?_ ENNReal.ofReal_lt_top
  have hnn : ∀ n : ℕ, 0 ≤ ‖a n‖ * (t n) ^ (-σ) * (x ^ σ / σ) := fun n ↦
    mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (htn n).le _))
      (div_nonneg (Real.rpow_nonneg hx.le _) hσ.le)
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_right _)]
  exact ENNReal.ofReal_lt_top

private theorem truncatedPerron_tDirichletSeries_nonneg {a : ℕ → ℂ} {t : ℕ → ℝ}
    (htn : ∀ n : ℕ, 0 < t n) {σ : ℝ} (hσ : 0 < σ)
    (hsum : Summable fun n : ℕ ↦ ‖a n‖ * (t n) ^ (-σ))
    {x R : ℝ} (hx : 0 < x) (hR : 0 ≤ R) :
    ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ τ in (-R)..R,
          tDirichletSeries a t ((σ : ℂ) + τ * I) *
            ((x : ℂ) ^ ((σ : ℂ) + τ * I) / ((σ : ℂ) + τ * I)) =
      ∑' n : ℕ, a n * TauCeti.truncatedPerronKernel (x / t n) σ R := by
  have hle : -R ≤ R := by linarith
  have hinter :
      ∫ τ in Set.Ioc (-R) R,
          (∑' n : ℕ, a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I))) *
            TauCeti.perronIntegrand x σ τ =
        ∑' n : ℕ, ∫ τ in Set.Ioc (-R) R,
          a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I)) * TauCeti.perronIntegrand x σ τ := by
    have hcongr :
        (fun τ : ℝ ↦ (∑' n : ℕ, a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I))) *
            TauCeti.perronIntegrand x σ τ) =
          fun τ : ℝ ↦ ∑' n : ℕ,
            a n * (t n : ℂ) ^ (-((σ : ℂ) + τ * I)) * TauCeti.perronIntegrand x σ τ := by
      ext τ
      exact ((summable_tDirichlet_line htn hsum τ).tsum_mul_right _).symm
    rw [hcongr]
    exact MeasureTheory.integral_tsum
      (fun n ↦ ((continuous_tDirichlet_term_line a htn σ n).mul
        (TauCeti.continuous_perronIntegrand hx.ne' hσ.ne')).aestronglyMeasurable)
      (lintegral_norm_tDirichlet_mul_perron_ne_top htn hσ hx hsum)
  simp only [tDirichletSeries_apply, ← TauCeti.perronIntegrand_def]
  rw [intervalIntegral.integral_of_le hle, hinter, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  rw [TauCeti.truncatedPerronKernel_def, intervalIntegral.integral_of_le hle,
    integral_congr_ae (.of_forall fun τ ↦ term_mul_perronIntegrand_eq htn hx σ τ n),
    MeasureTheory.integral_const_mul]
  ring

/-- **Truncated Perron interchange for generalized $t$-Dirichlet series.**
When `StrictMono t`, `0 < t 0`, `0 < σ`, `Summable (fun n ↦ ‖a n‖ * (t n) ^ (-σ))`, and `0 < x`,
integrating `tDirichletSeries a t (σ + τ * I) * (x ^ (σ + τ * I) / (σ + τ * I))` over `[-T, T]`
interchanges with summation and produces `∑' n, a n * TauCeti.truncatedPerronKernel (x / t n) σ T`
for every `T : ℝ`. -/
theorem truncatedPerron_tDirichletSeries {a : ℕ → ℂ} {t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) {σ : ℝ} (hσ : 0 < σ)
    (hsum : Summable fun n : ℕ ↦ ‖a n‖ * (t n) ^ (-σ))
    {x : ℝ} (hx : 0 < x) (T : ℝ) :
    ((2 * π : ℝ) : ℂ)⁻¹ *
        ∫ τ in (-T)..T,
          tDirichletSeries a t ((σ : ℂ) + τ * I) *
            ((x : ℂ) ^ ((σ : ℂ) + τ * I) / ((σ : ℂ) + τ * I)) =
      ∑' n : ℕ, a n * TauCeti.truncatedPerronKernel (x / t n) σ T := by
  have htn := pos_of_strictMono_pos ht ht0
  rcases le_total 0 T with hT | hT
  · exact truncatedPerron_tDirichletSeries_nonneg htn hσ hsum hx hT
  · have hneg : 0 ≤ -T := neg_nonneg.mpr hT
    have hmain := truncatedPerron_tDirichletSeries_nonneg htn hσ hsum hx hneg
    have hswapL :
        (∫ τ in (-T)..T,
          tDirichletSeries a t ((σ : ℂ) + τ * I) *
            ((x : ℂ) ^ ((σ : ℂ) + τ * I) / ((σ : ℂ) + τ * I))) =
          -∫ τ in (-(-T))..(-T),
            tDirichletSeries a t ((σ : ℂ) + τ * I) *
              ((x : ℂ) ^ ((σ : ℂ) + τ * I) / ((σ : ℂ) + τ * I)) := by
      rw [neg_neg, intervalIntegral.integral_symm T (-T)]
    have hswapR : ∀ n : ℕ,
        TauCeti.truncatedPerronKernel (x / t n) σ T =
          -TauCeti.truncatedPerronKernel (x / t n) σ (-T) := by
      intro n
      rw [TauCeti.truncatedPerronKernel_def, TauCeti.truncatedPerronKernel_def,
        neg_neg, intervalIntegral.integral_symm T (-T), mul_neg]
    rw [hswapL, mul_neg, hmain, ← tsum_neg]
    refine tsum_congr fun n ↦ ?_
    rw [hswapR n, mul_neg]

private theorem norm_truncatedPerronKernel_le_bound_at {y σ T : ℝ} (hy : 0 < y)
    (hσ : 0 < σ) (hT : 1 ≤ T) :
    ‖TauCeti.truncatedPerronKernel y σ T‖ ≤
      1 + (if y = 1 then 0 else y ^ σ / (π * |Real.log y|)) := by
  rcases eq_or_ne y 1 with rfl | hne
  · simp [TauCeti.norm_truncatedPerronKernel_one_le hσ.ne' T]
  · rw [ite_eq_right hne]
    have hlog : 0 < |Real.log y| := abs_pos.mpr (Real.log_ne_zero_of_pos_of_ne_one hy hne)
    have herr : ‖TauCeti.truncatedPerronKernel y σ T - TauCeti.perronStep y‖ ≤
        y ^ σ / (π * |Real.log y|) := by
      have h1 := TauCeti.norm_truncatedPerronKernel_sub_step_le (x := y) (c := σ) (T := T)
        hy hne hσ (by linarith)
      refine h1.trans ?_
      have hpi : 0 < π := Real.pi_pos
      have hyσ : 0 ≤ y ^ σ := Real.rpow_nonneg hy.le σ
      have hle : π * 1 * |Real.log y| ≤ π * T * |Real.log y| := by gcongr
      calc y ^ σ / (π * T * |Real.log y|) ≤ y ^ σ / (π * 1 * |Real.log y|) := by gcongr
        _ = y ^ σ / (π * |Real.log y|) := by ring
    have htri := norm_add_le (TauCeti.truncatedPerronKernel y σ T - TauCeti.perronStep y)
      (TauCeti.perronStep y)
    rw [sub_add_cancel] at htri
    linarith [TauCeti.norm_perronStep_le_one y]

/-- **Limiting Perron formula for generalized $t$-Dirichlet series.**
Under `StrictMono t`, `0 < t 0`, `Tendsto t atTop atTop`, `0 < σ`,
`Summable (fun n ↦ ‖a n‖ * (t n) ^ (-σ))`, and `0 < x`, the truncated Perron integral of
`tDirichletSeries a t` converges as `T → +∞` to the half-weighted summatory function
`LSeries.tSummatoryHalf a t x`. -/
theorem tendsto_truncatedPerron_tDirichletSeries {a : ℕ → ℂ} {t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht_top : Tendsto t atTop atTop)
    {σ : ℝ} (hσ : 0 < σ)
    (hsum : Summable fun n : ℕ ↦ ‖a n‖ * (t n) ^ (-σ))
    {x : ℝ} (hx : 0 < x) :
    Tendsto
      (fun T : ℝ ↦
        ((2 * π : ℝ) : ℂ)⁻¹ *
          ∫ τ in (-T)..T,
            tDirichletSeries a t ((σ : ℂ) + τ * I) *
              ((x : ℂ) ^ ((σ : ℂ) + τ * I) / ((σ : ℂ) + τ * I)))
      atTop (𝓝 (tSummatoryHalf a t x)) := by
  have htn := pos_of_strictMono_pos ht ht0
  obtain ⟨N₀, hN₀⟩ := (tendsto_atTop_atTop.mp ht_top) (2 * x)
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos one_lt_two
  let f₀ : ℕ → ℝ := fun n ↦
    if n < N₀ then
      ‖a n‖ * (1 + (if x / t n = 1 then 0 else (x / t n) ^ σ / (π * |Real.log (x / t n)|)))
    else 0
  let bound : ℕ → ℝ := fun n ↦
    f₀ n + (x ^ σ / (π * Real.log 2)) * (‖a n‖ * (t n) ^ (-σ))
  have hf₀_sum : Summable f₀ :=
    summable_of_ne_finset_zero (s := Finset.range N₀) fun n hn ↦ by
      rw [Finset.mem_range, not_lt] at hn
      exact ite_eq_right (not_lt.mpr hn)
  have hbound_sum : Summable bound := hf₀_sum.add (hsum.mul_left _)
  have hpt : ∀ n : ℕ,
      Tendsto (fun T : ℝ ↦ a n * TauCeti.truncatedPerronKernel (x / t n) σ T) atTop
        (𝓝 (a n * TauCeti.perronStep (x / t n))) := fun n ↦
    (TauCeti.tendsto_truncatedPerronKernel (div_pos hx (htn n)) hσ).const_mul (a n)
  have hdom : ∀ᶠ T : ℝ in atTop, ∀ n : ℕ,
      ‖a n * TauCeti.truncatedPerronKernel (x / t n) σ T‖ ≤ bound n := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with T hT n
    rw [norm_mul]
    by_cases hn : n < N₀
    · have hbd := norm_truncatedPerronKernel_le_bound_at (div_pos hx (htn n)) hσ hT
      have h1 : ‖a n‖ * ‖TauCeti.truncatedPerronKernel (x / t n) σ T‖ ≤ f₀ n := by
        simp only [f₀, hn, ↓reduceIte]
        exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)
      have h2 : 0 ≤ (x ^ σ / (π * Real.log 2)) * (‖a n‖ * (t n) ^ (-σ)) :=
        mul_nonneg (div_nonneg (Real.rpow_nonneg hx.le _) (mul_nonneg Real.pi_pos.le hlog2.le))
          (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (htn n).le _))
      linarith
    · have hle : 2 * x ≤ t n := hN₀ n (not_lt.mp hn)
      have htn_pos : 0 < t n := htn n
      have hratio_pos : 0 < x / t n := div_pos hx htn_pos
      have hhalf : x / t n ≤ 1 / 2 := by rw [div_le_iff₀ htn_pos]; linarith
      have hratio_lt : x / t n < 1 := by linarith
      have hlog : Real.log 2 ≤ |Real.log (x / t n)| := by
        have hmono : Real.log (x / t n) ≤ Real.log (1 / 2) := Real.log_le_log hratio_pos hhalf
        rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at hmono
        rw [abs_of_nonpos (by linarith)]
        linarith
      have hkern := TauCeti.norm_truncatedPerronKernel_le_of_lt_one (x := x / t n) (c := σ)
        (T := T) hratio_pos hratio_lt hσ (by linarith)
      have hrpow : (x / t n) ^ σ = x ^ σ * (t n) ^ (-σ) := by
        rw [Real.div_rpow hx.le htn_pos.le, Real.rpow_neg htn_pos.le, div_eq_mul_inv]
      have hratio_σ : 0 ≤ (x / t n) ^ σ := Real.rpow_nonneg hratio_pos.le σ
      have hkern' : ‖TauCeti.truncatedPerronKernel (x / t n) σ T‖ ≤
          x ^ σ / (π * Real.log 2) * (t n) ^ (-σ) := by
        calc ‖TauCeti.truncatedPerronKernel (x / t n) σ T‖
            ≤ (x / t n) ^ σ / (π * T * |Real.log (x / t n)|) := hkern
          _ ≤ (x / t n) ^ σ / (π * 1 * Real.log 2) := by
              have hpi : 0 < π := Real.pi_pos
              gcongr
          _ = x ^ σ / (π * Real.log 2) * (t n) ^ (-σ) := by rw [hrpow]; ring
      have hmul : ‖a n‖ * ‖TauCeti.truncatedPerronKernel (x / t n) σ T‖ ≤
          (x ^ σ / (π * Real.log 2)) * (‖a n‖ * (t n) ^ (-σ)) := by
        calc ‖a n‖ * ‖TauCeti.truncatedPerronKernel (x / t n) σ T‖
            ≤ ‖a n‖ * (x ^ σ / (π * Real.log 2) * (t n) ^ (-σ)) :=
              mul_le_mul_of_nonneg_left hkern' (norm_nonneg _)
          _ = (x ^ σ / (π * Real.log 2)) * (‖a n‖ * (t n) ^ (-σ)) := by ring
      have hf₀0 : f₀ n = 0 := ite_eq_right hn
      simpa [bound, hf₀0] using hmul
  have hlim := tendsto_tsum_of_dominated_convergence hbound_sum hpt hdom
  rw [tSummatoryHalf_eq_tsum_mul_perronStep a htn]
  refine hlim.congr fun T ↦ (truncatedPerron_tDirichletSeries ht ht0 hσ hsum hx T).symm

end Perron

/-! ### 4. Abscissa of Convergence, Blowup, Pole Obstruction, and Asymptotics -/

section AbscissaAndBlowup

private theorem finite_sublevel_of_tendsto {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (B : ℝ) : {n : ℕ | t n ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := (tendsto_atTop_atTop.mp ht_top) (B + 1)
  refine (Finset.range N).finite_toSet.subset fun n hn ↦ ?_
  by_contra hmem
  rw [Finset.mem_coe, Finset.mem_range, not_lt] at hmem
  have hle : B + 1 ≤ t n := hN n hmem
  have hn' : t n ≤ B := hn
  linarith

private noncomputable def sublevelFinset {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (B : ℝ) : Finset ℕ :=
  (finite_sublevel_of_tendsto ht_top B).toFinset

private theorem mem_sublevelFinset {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    {B : ℝ} {n : ℕ} : n ∈ sublevelFinset ht_top B ↔ t n ≤ B := by
  simp [sublevelFinset]

private noncomputable def shellFinset {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    (u v : ℝ) : Finset ℕ :=
  (sublevelFinset ht_top v).filter fun n ↦ u < t n

private theorem mem_shellFinset {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    {u v : ℝ} {n : ℕ} : n ∈ shellFinset ht_top u v ↔ u < t n ∧ t n ≤ v := by
  simp [shellFinset, mem_sublevelFinset, and_comm]

private theorem sum_sublevel_eq_tsum (a : ℕ → ℝ) {t : ℕ → ℝ}
    (ht_top : Tendsto t atTop atTop) (B : ℝ) :
    ∑ n ∈ sublevelFinset ht_top B, a n = ∑' n : ℕ, if t n ≤ B then a n else 0 := by
  classical
  rw [tsum_eq_sum (s := sublevelFinset ht_top B)]
  · refine Finset.sum_congr rfl fun n hn ↦ ?_
    exact (ite_eq_left ((mem_sublevelFinset ht_top).mp hn)).symm
  · intro n hn
    exact ite_eq_right (mt (mem_sublevelFinset ht_top).mpr hn)

private theorem sum_shell_eq_sub (a : ℕ → ℝ) {t : ℕ → ℝ}
    (ht_top : Tendsto t atTop atTop) {u v : ℝ} (huv : u ≤ v) :
    ∑ n ∈ shellFinset ht_top u v, a n =
      (∑' n : ℕ, if t n ≤ v then a n else 0) - ∑' n : ℕ, if t n ≤ u then a n else 0 := by
  classical
  rw [← sum_sublevel_eq_tsum a ht_top v, ← sum_sublevel_eq_tsum a ht_top u]
  have hsplit : ∑ n ∈ sublevelFinset ht_top v, a n =
      (∑ n ∈ sublevelFinset ht_top u, a n) + ∑ n ∈ shellFinset ht_top u v, a n := by
    have hdisj : Disjoint (sublevelFinset ht_top u) (shellFinset ht_top u v) := by
      rw [Finset.disjoint_left]
      intro n hn₁ hn₂
      rw [mem_sublevelFinset] at hn₁
      rw [mem_shellFinset] at hn₂
      linarith
    have hunion : sublevelFinset ht_top u ∪ shellFinset ht_top u v = sublevelFinset ht_top v := by
      ext n
      simp only [Finset.mem_union, mem_sublevelFinset, mem_shellFinset]
      constructor
      · rintro (h | ⟨_, h⟩)
        · exact h.trans huv
        · exact h
      · intro hv
        rcases le_or_gt (t n) u with hu | hu
        · exact Or.inl hu
        · exact Or.inr ⟨hu, hv⟩
    rw [← hunion, Finset.sum_union hdisj]
  linarith

private theorem shell_disjoint_of_mono {t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    {X₀ R : ℝ} (hX₀ : 0 < X₀) (hR : 1 ≤ R) {k₁ k₂ : ℕ} (hk : k₁ ≠ k₂) :
    Disjoint (shellFinset ht_top (X₀ * R ^ k₁) (X₀ * R ^ (k₁ + 1)))
      (shellFinset ht_top (X₀ * R ^ k₂) (X₀ * R ^ (k₂ + 1))) := by
  wlog hlt : k₁ < k₂
  · exact (this ht_top hX₀ hR hk.symm (lt_of_le_of_ne (not_lt.mp hlt) hk.symm)).symm
  rw [Finset.disjoint_left]
  intro n hn₁ hn₂
  rw [mem_shellFinset] at hn₁ hn₂
  have hpow : R ^ (k₁ + 1) ≤ R ^ k₂ := pow_le_pow_right₀ hR hlt
  have hle : X₀ * R ^ (k₁ + 1) ≤ X₀ * R ^ k₂ := mul_le_mul_of_nonneg_left hpow hX₀.le
  linarith

private theorem shell_sum_lower_bound {a t : ℕ → ℝ} (ht_top : Tendsto t atTop atTop)
    {c₁ c₂ X₀ R : ℝ} (hX₀ : 0 < X₀) (hR : 1 ≤ R) (hRsq : 2 * c₂ ≤ c₁ * R ^ 2)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2)
    (k : ℕ) :
    c₂ * X₀ ^ 2 * (R ^ 2) ^ k ≤
      ∑ n ∈ shellFinset ht_top (X₀ * R ^ k) (X₀ * R ^ (k + 1)), a n := by
  have hk₁ : X₀ ≤ X₀ * R ^ k := le_mul_of_one_le_right hX₀.le (one_le_pow₀ hR)
  have hk₂ : X₀ ≤ X₀ * R ^ (k + 1) := le_mul_of_one_le_right hX₀.le (one_le_pow₀ hR)
  have huv : X₀ * R ^ k ≤ X₀ * R ^ (k + 1) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hR (Nat.le_succ k)) hX₀.le
  rw [sum_shell_eq_sub a ht_top huv]
  have hupper := (hgrowth (X₀ * R ^ k) hk₁).2
  have hlower := (hgrowth (X₀ * R ^ (k + 1)) hk₂).1
  have halg₁ : c₁ * (X₀ * R ^ (k + 1)) ^ 2 = c₁ * R ^ 2 * X₀ ^ 2 * (R ^ 2) ^ k := by
    rw [mul_pow, pow_succ R k]
    ring
  have halg₂ : c₂ * (X₀ * R ^ k) ^ 2 = c₂ * X₀ ^ 2 * (R ^ 2) ^ k := by
    calc c₂ * (X₀ * R ^ k) ^ 2
        = c₂ * (X₀ ^ 2 * (R ^ k) ^ 2) := by rw [mul_pow]
      _ = c₂ * X₀ ^ 2 * (R ^ 2) ^ k := by rw [← pow_mul, mul_comm k 2, pow_mul, mul_assoc]
  have hcoeff : c₂ ≤ c₁ * R ^ 2 - c₂ := by linarith
  have hnonneg : 0 ≤ X₀ ^ 2 * (R ^ 2) ^ k := by positivity
  calc c₂ * X₀ ^ 2 * (R ^ 2) ^ k
      ≤ (c₁ * R ^ 2 - c₂) * (X₀ ^ 2 * (R ^ 2) ^ k) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right hcoeff hnonneg
    _ = c₁ * (X₀ * R ^ (k + 1)) ^ 2 - c₂ * (X₀ * R ^ k) ^ 2 := by
        rw [halg₁, halg₂]
        ring
    _ ≤ (∑' n : ℕ, if t n ≤ X₀ * R ^ (k + 1) then a n else 0) -
          ∑' n : ℕ, if t n ≤ X₀ * R ^ k then a n else 0 := by linarith

private theorem shell_weighted_lower_bound {a t : ℕ → ℝ} (htn : ∀ n : ℕ, 0 < t n)
    (ht_top : Tendsto t atTop atTop) (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₁ c₂ X₀ R σ : ℝ} (hX₀ : 0 < X₀) (hR : 1 ≤ R) (hRsq : 2 * c₂ ≤ c₁ * R ^ 2)
    (hσ : 0 < σ)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2)
    (k : ℕ) :
    c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ) * (R ^ (2 - 2 * σ)) ^ k ≤
      ∑ n ∈ shellFinset ht_top (X₀ * R ^ k) (X₀ * R ^ (k + 1)), a n * (t n) ^ (-2 * σ) := by
  have hbase := shell_sum_lower_bound ht_top hX₀ hR hRsq hgrowth k
  have hterm : ∀ n ∈ shellFinset ht_top (X₀ * R ^ k) (X₀ * R ^ (k + 1)),
      a n * (X₀ * R ^ (k + 1)) ^ (-2 * σ) ≤ a n * (t n) ^ (-2 * σ) := by
    intro n hn
    rw [mem_shellFinset] at hn
    refine mul_le_mul_of_nonneg_left ?_ (ha n)
    exact Real.rpow_le_rpow_of_nonpos (htn n) hn.2 (by linarith)
  have hsum_le :
      (∑ n ∈ shellFinset ht_top (X₀ * R ^ k) (X₀ * R ^ (k + 1)), a n) *
        (X₀ * R ^ (k + 1)) ^ (-2 * σ) ≤
        ∑ n ∈ shellFinset ht_top (X₀ * R ^ k) (X₀ * R ^ (k + 1)), a n * (t n) ^ (-2 * σ) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum hterm
  have hpos_pow : 0 ≤ (X₀ * R ^ (k + 1)) ^ (-2 * σ) := by positivity
  have h1 : c₂ * X₀ ^ 2 * (R ^ 2) ^ k * (X₀ * R ^ (k + 1)) ^ (-2 * σ) ≤
      (∑ n ∈ shellFinset ht_top (X₀ * R ^ k) (X₀ * R ^ (k + 1)), a n) *
        (X₀ * R ^ (k + 1)) ^ (-2 * σ) :=
    mul_le_mul_of_nonneg_right hbase hpos_pow
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have halg : c₂ * X₀ ^ 2 * (R ^ 2) ^ k * (X₀ * R ^ (k + 1)) ^ (-2 * σ) =
      c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ) * (R ^ (2 - 2 * σ)) ^ k := by
    have hX : X₀ ^ (2 : ℝ) * X₀ ^ (-2 * σ) = X₀ ^ (2 - 2 * σ) := by
      rw [← Real.rpow_add hX₀]
      congr 1
      ring
    have hRpow : (R ^ 2) ^ k * (R ^ (k + 1)) ^ (-2 * σ) =
        R ^ (-2 * σ) * (R ^ (2 - 2 * σ)) ^ k := by
      rw [← Real.rpow_natCast (R ^ 2) k, ← Real.rpow_natCast R 2,
        ← Real.rpow_mul hRpos.le, ← Real.rpow_natCast R (k + 1),
        ← Real.rpow_mul hRpos.le, ← Real.rpow_natCast (R ^ (2 - 2 * σ)) k,
        ← Real.rpow_mul hRpos.le, ← Real.rpow_add hRpos, ← Real.rpow_add hRpos]
      congr 1
      push_cast
      ring
    calc c₂ * X₀ ^ 2 * (R ^ 2) ^ k * (X₀ * R ^ (k + 1)) ^ (-2 * σ)
        = c₂ * X₀ ^ 2 * (R ^ 2) ^ k * (X₀ ^ (-2 * σ) * (R ^ (k + 1)) ^ (-2 * σ)) := by
          rw [Real.mul_rpow hX₀.le (pow_nonneg hRpos.le _)]
      _ = c₂ * (X₀ ^ (2 : ℝ) * X₀ ^ (-2 * σ)) * ((R ^ 2) ^ k * (R ^ (k + 1)) ^ (-2 * σ)) := by
          rw [Real.rpow_two]
          ring
      _ = c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ) * (R ^ (2 - 2 * σ)) ^ k := by
          rw [hX, hRpow]
          ring
  rw [← halg]
  exact h1.trans hsum_le

private theorem summable_real_of_one_lt {a t : ℕ → ℝ} (htn : ∀ n : ℕ, 0 < t n)
    (ht_top : Tendsto t atTop atTop) (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₂ X₀ σ : ℝ} (hc₂ : 0 < c₂) (hX₀ : 0 < X₀) (hσ : 1 < σ)
    (hupper : ∀ x : ℝ, X₀ ≤ x → (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2) :
    Summable fun n : ℕ ↦ a n * (t n) ^ (-2 * σ) := by
  let r : ℝ := (2 : ℝ) ^ (2 - 2 * σ)
  have hr_pos : 0 < r := Real.rpow_pos_of_pos zero_lt_two _
  have hr_lt : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let I₀ : Finset ℕ := sublevelFinset ht_top X₀
  let C₀ : ℝ := ∑ n ∈ I₀, a n * (t n) ^ (-2 * σ)
  let C₁ : ℝ := 4 * c₂ * X₀ ^ (2 - 2 * σ)
  refine summable_of_sum_le (fun n ↦ mul_nonneg (ha n) (Real.rpow_nonneg (htn n).le _))
    (fun F ↦ ?_) (c := C₀ + C₁ / (1 - r))
  have hmax : ∃ K : ℕ, ∀ n ∈ F, t n ≤ X₀ * (2 : ℝ) ^ K := by
    by_cases hF : F.Nonempty
    · obtain ⟨n₀, _, hn₀⟩ := F.exists_max_image t hF
      have hpow : Tendsto (fun k : ℕ ↦ X₀ * (2 : ℝ) ^ k) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop hX₀
      obtain ⟨K, hK⟩ := (tendsto_atTop_atTop.mp hpow) (t n₀)
      exact ⟨K, fun n hn ↦ (hn₀ n hn).trans (hK K le_rfl)⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hF
      subst hF
      exact ⟨0, fun _ h ↦ by simp at h⟩
  obtain ⟨K, hK⟩ := hmax
  let U : Finset ℕ := I₀ ∪ (Finset.range K).biUnion fun k ↦
    shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1))
  have hFU : F ⊆ U := by
    intro n hnF
    have htnK : t n ≤ X₀ * (2 : ℝ) ^ K := hK n hnF
    by_cases hn0 : t n ≤ X₀
    · exact Finset.mem_union_left _ ((mem_sublevelFinset ht_top).mpr hn0)
    · push Not at hn0
      have hset : ((Finset.range (K + 1)).filter (fun k ↦ t n ≤ X₀ * (2 : ℝ) ^ k)).Nonempty :=
        ⟨K, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self K), htnK⟩⟩
      set m := ((Finset.range (K + 1)).filter (fun k ↦ t n ≤ X₀ * (2 : ℝ) ^ k)).min' hset with hm
      have hm_mem := Finset.min'_mem _ hset
      rw [← hm, Finset.mem_filter, Finset.mem_range] at hm_mem
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm_eq : m = 0 := by omega
        rw [hm_eq, pow_zero, mul_one] at hm_mem
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
      have hkK : k < K := by omega
      have hlt_k : X₀ * (2 : ℝ) ^ k < t n := by
        by_contra hle
        push Not at hle
        have hmem_k : k ∈ (Finset.range (K + 1)).filter (fun j ↦ t n ≤ X₀ * (2 : ℝ) ^ j) :=
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hle⟩
        have hmin_le : m ≤ k := Finset.min'_le _ k hmem_k
        omega
      refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hkK, ?_⟩)
      rw [mem_shellFinset, ← Nat.succ_eq_add_one, ← hk]
      exact ⟨hlt_k, hm_mem.2⟩
  have hle_U : ∑ n ∈ F, a n * (t n) ^ (-2 * σ) ≤ ∑ n ∈ U, a n * (t n) ^ (-2 * σ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hFU fun n _ _ ↦
      mul_nonneg (ha n) (Real.rpow_nonneg (htn n).le _)
  have hU_le : ∑ n ∈ U, a n * (t n) ^ (-2 * σ) ≤
      C₀ + ∑ k ∈ Finset.range K,
        ∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)),
          a n * (t n) ^ (-2 * σ) := by
    have hnn : ∀ n : ℕ, 0 ≤ a n * (t n) ^ (-2 * σ) := fun n ↦
      mul_nonneg (ha n) (Real.rpow_nonneg (htn n).le _)
    let V : Finset ℕ := (Finset.range K).biUnion fun k ↦
      shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1))
    have hUV : U = I₀ ∪ V := rfl
    have hV_sum : ∑ n ∈ V, a n * (t n) ^ (-2 * σ) =
        ∑ k ∈ Finset.range K,
          ∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)),
            a n * (t n) ^ (-2 * σ) :=
      Finset.sum_biUnion fun k₁ _ k₂ _ hk ↦ shell_disjoint_of_mono ht_top hX₀ one_le_two hk
    calc ∑ n ∈ U, a n * (t n) ^ (-2 * σ)
        = ∑ n ∈ I₀ ∪ V, a n * (t n) ^ (-2 * σ) := by rw [hUV]
      _ = ∑ n ∈ I₀, a n * (t n) ^ (-2 * σ) + ∑ n ∈ V \ I₀, a n * (t n) ^ (-2 * σ) := by
          rw [← Finset.union_sdiff_self_eq_union, Finset.sum_union disjoint_sdiff_self_right]
      _ ≤ C₀ + ∑ n ∈ V, a n * (t n) ^ (-2 * σ) :=
          add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            fun _ _ _ ↦ hnn _)
      _ = C₀ + ∑ k ∈ Finset.range K,
            ∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)),
              a n * (t n) ^ (-2 * σ) := by rw [hV_sum]
  have hshell_le : ∀ k : ℕ,
      ∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)),
          a n * (t n) ^ (-2 * σ) ≤
        C₁ * r ^ k := by
    intro k
    have hterm : ∀ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)),
        a n * (t n) ^ (-2 * σ) ≤ a n * (X₀ * (2 : ℝ) ^ k) ^ (-2 * σ) := by
      intro n hn
      rw [mem_shellFinset] at hn
      refine mul_le_mul_of_nonneg_left ?_ (ha n)
      exact Real.rpow_le_rpow_of_nonpos (by positivity) hn.1.le (by linarith)
    have h1 : ∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)),
          a n * (t n) ^ (-2 * σ) ≤
        (∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)), a n) *
          (X₀ * (2 : ℝ) ^ k) ^ (-2 * σ) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum hterm
    have hsub : shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)) ⊆
        sublevelFinset ht_top (X₀ * (2 : ℝ) ^ (k + 1)) := by
      intro n hn
      rw [mem_shellFinset] at hn
      exact (mem_sublevelFinset ht_top).mpr hn.2
    have hsum_a :
        ∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)), a n ≤
          c₂ * (X₀ * (2 : ℝ) ^ (k + 1)) ^ 2 := by
      have hle_sub :
          ∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)), a n ≤
            ∑ n ∈ sublevelFinset ht_top (X₀ * (2 : ℝ) ^ (k + 1)), a n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ ha _
      rw [sum_sublevel_eq_tsum a ht_top] at hle_sub
      have hXk : X₀ ≤ X₀ * (2 : ℝ) ^ (k + 1) :=
        le_mul_of_one_le_right hX₀.le (one_le_pow₀ one_le_two)
      exact hle_sub.trans (hupper _ hXk)
    have h2 : (∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)), a n) *
          (X₀ * (2 : ℝ) ^ k) ^ (-2 * σ) ≤
        c₂ * (X₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * (X₀ * (2 : ℝ) ^ k) ^ (-2 * σ) :=
      mul_le_mul_of_nonneg_right hsum_a (by positivity)
    have halg : c₂ * (X₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * (X₀ * (2 : ℝ) ^ k) ^ (-2 * σ) =
        C₁ * r ^ k := by
      have hX : X₀ ^ (2 : ℝ) * X₀ ^ (-2 * σ) = X₀ ^ (2 - 2 * σ) := by
        rw [← Real.rpow_add hX₀]
        congr 1
        ring
      have h2pow : ((2 : ℝ) ^ (k + 1)) ^ 2 * ((2 : ℝ) ^ k) ^ (-2 * σ) =
          4 * r ^ k := by
        rw [pow_succ (2 : ℝ) k, mul_pow, ← Real.rpow_natCast (2 : ℝ) k,
          ← Real.rpow_natCast ((2 : ℝ) ^ (k : ℝ)) 2,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two,
          mul_right_comm ((2 : ℝ) ^ ((k : ℝ) * (2 : ℕ))) ((2 : ℝ) ^ 2),
          ← Real.rpow_add zero_lt_two]
        simp only [r, ← Real.rpow_natCast ((2 : ℝ) ^ (2 - 2 * σ)) k, ← Real.rpow_mul zero_le_two]
        have heq : (k : ℝ) * (2 : ℕ) + (k : ℝ) * (-2 * σ) = (2 - 2 * σ) * k := by
          push_cast
          ring
        rw [heq]
        ring
      calc c₂ * (X₀ * (2 : ℝ) ^ (k + 1)) ^ 2 * (X₀ * (2 : ℝ) ^ k) ^ (-2 * σ)
          = c₂ * (X₀ ^ 2 * ((2 : ℝ) ^ (k + 1)) ^ 2) *
              (X₀ ^ (-2 * σ) * ((2 : ℝ) ^ k) ^ (-2 * σ)) := by
            rw [mul_pow, Real.mul_rpow hX₀.le (by positivity)]
        _ = c₂ * (X₀ ^ (2 : ℝ) * X₀ ^ (-2 * σ)) *
              (((2 : ℝ) ^ (k + 1)) ^ 2 * ((2 : ℝ) ^ k) ^ (-2 * σ)) := by
            rw [Real.rpow_two]
            ring
        _ = C₁ * r ^ k := by
            rw [hX, h2pow]
            simp only [C₁]
            ring
    exact (h1.trans h2).trans_eq halg
  have hgeom : ∑ k ∈ Finset.range K, C₁ * r ^ k ≤ C₁ / (1 - r) := by
    rw [← Finset.mul_sum, geom_sum_eq hr_lt.ne]
    have h1r : 0 < 1 - r := sub_pos.mpr hr_lt
    have hrK : 0 ≤ r ^ K := pow_nonneg hr_pos.le K
    have hC₁ : 0 ≤ C₁ := by positivity
    calc C₁ * ((r ^ K - 1) / (r - 1))
        = C₁ * ((1 - r ^ K) / (1 - r)) := by
          congr 1
          have hsub1 : r - 1 = -(1 - r) := by ring
          have hsub2 : r ^ K - 1 = -(1 - r ^ K) := by ring
          rw [hsub2, hsub1, neg_div_neg_eq]
      _ ≤ C₁ * (1 / (1 - r)) := by gcongr; linarith
      _ = C₁ / (1 - r) := by ring
  calc ∑ n ∈ F, a n * (t n) ^ (-2 * σ)
      ≤ ∑ n ∈ U, a n * (t n) ^ (-2 * σ) := hle_U
    _ ≤ C₀ + ∑ k ∈ Finset.range K,
          ∑ n ∈ shellFinset ht_top (X₀ * (2 : ℝ) ^ k) (X₀ * (2 : ℝ) ^ (k + 1)),
            a n * (t n) ^ (-2 * σ) := hU_le
    _ ≤ C₀ + ∑ k ∈ Finset.range K, C₁ * r ^ k := by
        gcongr with k _
        exact hshell_le k
    _ ≤ C₀ + C₁ / (1 - r) := by linarith

private theorem not_summable_real_of_le_one {a t : ℕ → ℝ} (htn : ∀ n : ℕ, 0 < t n)
    (ht_top : Tendsto t atTop atTop) (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₁ c₂ X₀ σ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hX₀ : 0 < X₀) (hσ : σ ≤ 1)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2) :
    ¬ Summable fun n : ℕ ↦ a n * (t n) ^ (-2 * σ) := by
  let R : ℝ := 2 + Real.sqrt (2 * c₂ / c₁)
  have hR_gt2 : 2 < R := by
    have : 0 < Real.sqrt (2 * c₂ / c₁) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hR : 1 ≤ R := by linarith
  have hRsq : 2 * c₂ ≤ c₁ * R ^ 2 := by
    have hsq_le : Real.sqrt (2 * c₂ / c₁) ≤ R := by linarith
    have h1 : 2 * c₂ / c₁ ≤ R ^ 2 := by
      calc 2 * c₂ / c₁ = (Real.sqrt (2 * c₂ / c₁)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
    linarith [(div_le_iff₀ hc₁).mp h1]
  let B : ℕ → Finset ℕ := fun k ↦ shellFinset ht_top (X₀ * R ^ k) (X₀ * R ^ (k + 1))
  have hdisj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) :=
    fun k₁ k₂ hk ↦ shell_disjoint_of_mono ht_top hX₀ hR hk
  have hC : ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, C ≤ ∑ n ∈ B k, a n * (t n) ^ (-2 * σ) := by
    by_cases hσ0 : σ ≤ 0
    · refine ⟨c₂ * X₀ ^ (2 - 2 * σ), by positivity, fun k ↦ ?_⟩
      have hbase := shell_sum_lower_bound ht_top hX₀ hR hRsq hgrowth k
      have hterm : ∀ n ∈ B k, a n * X₀ ^ (-2 * σ) ≤ a n * (t n) ^ (-2 * σ) := by
        intro n hn
        rw [mem_shellFinset] at hn
        refine mul_le_mul_of_nonneg_left ?_ (ha n)
        have hXkn : X₀ ≤ t n := le_trans (le_mul_of_one_le_right hX₀.le (one_le_pow₀ hR)) hn.1.le
        exact Real.rpow_le_rpow hX₀.le hXkn (by linarith)
      have hsum_le : (∑ n ∈ B k, a n) * X₀ ^ (-2 * σ) ≤ ∑ n ∈ B k, a n * (t n) ^ (-2 * σ) := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum hterm
      have h1 : c₂ * X₀ ^ 2 * (R ^ 2) ^ k * X₀ ^ (-2 * σ) ≤
          (∑ n ∈ B k, a n) * X₀ ^ (-2 * σ) :=
        mul_le_mul_of_nonneg_right hbase (by positivity)
      have hRk : 1 ≤ (R ^ 2) ^ k := one_le_pow₀ (one_le_pow₀ hR)
      have hX : X₀ ^ (2 - 2 * σ) = X₀ ^ 2 * X₀ ^ (-2 * σ) := by
        rw [← Real.rpow_two X₀, ← Real.rpow_add hX₀]
        congr 1
        ring
      have halg : c₂ * X₀ ^ (2 - 2 * σ) ≤ c₂ * X₀ ^ 2 * (R ^ 2) ^ k * X₀ ^ (-2 * σ) := by
        calc c₂ * X₀ ^ (2 - 2 * σ)
            = c₂ * (X₀ ^ 2 * X₀ ^ (-2 * σ)) * 1 := by rw [hX, mul_one]
          _ ≤ c₂ * (X₀ ^ 2 * X₀ ^ (-2 * σ)) * (R ^ 2) ^ k := by gcongr
          _ = c₂ * X₀ ^ 2 * (R ^ 2) ^ k * X₀ ^ (-2 * σ) := by ring
      exact halg.trans (h1.trans hsum_le)
    · push Not at hσ0
      refine ⟨c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ), by positivity, fun k ↦ ?_⟩
      have hbase := shell_weighted_lower_bound htn ht_top ha hX₀ hR hRsq hσ0 hgrowth k
      have hpow : 1 ≤ (R ^ (2 - 2 * σ)) ^ k :=
        one_le_pow₀ (Real.one_le_rpow hR (by linarith))
      calc c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ)
          = c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ) * 1 := (mul_one _).symm
        _ ≤ c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ) * (R ^ (2 - 2 * σ)) ^ k := by gcongr
        _ ≤ ∑ n ∈ B k, a n * (t n) ^ (-2 * σ) := hbase
  obtain ⟨C, hC_pos, hC_le⟩ := hC
  intro hsum
  obtain ⟨K, hK⟩ := exists_nat_gt ((∑' n : ℕ, a n * (t n) ^ (-2 * σ)) / C)
  have hle_tsum : ∑ k ∈ Finset.range K, ∑ n ∈ B k, a n * (t n) ^ (-2 * σ) ≤
      ∑' n : ℕ, a n * (t n) ^ (-2 * σ) := by
    rw [← Finset.sum_biUnion (fun k₁ _ k₂ _ hk ↦ hdisj k₁ k₂ hk)]
    exact hsum.sum_le_tsum _ fun n _ ↦ mul_nonneg (ha n) (Real.rpow_nonneg (htn n).le _)
  have hKC : (K : ℝ) * C ≤ ∑ k ∈ Finset.range K, ∑ n ∈ B k, a n * (t n) ^ (-2 * σ) := by
    calc (K : ℝ) * C = ∑ _k ∈ Finset.range K, C := by simp
      _ ≤ ∑ k ∈ Finset.range K, ∑ n ∈ B k, a n * (t n) ^ (-2 * σ) :=
        Finset.sum_le_sum fun k _ ↦ hC_le k
  have hlt : ∑' n : ℕ, a n * (t n) ^ (-2 * σ) < (K : ℝ) * C :=
    (div_lt_iff₀ hC_pos).mp hK
  linarith

/-- Real abscissa characterization: under nonnegative quadratic summatory growth,
`∑' n, a n * (t n) ^ (-2 * σ)` is summable if and only if `1 < σ`. -/
theorem summable_real_tDirichletSeries_two_mul_iff {a t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht_top : Tendsto t atTop atTop)
    (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₁ c₂ X₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hX₀ : 0 < X₀)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2)
    (σ : ℝ) :
    Summable (fun n : ℕ ↦ a n * (t n) ^ (-2 * σ)) ↔ 1 < σ := by
  have htn := pos_of_strictMono_pos ht ht0
  constructor
  · intro hsum
    by_contra hle
    push Not at hle
    exact not_summable_real_of_le_one htn ht_top ha hc₁ hc₂ hX₀ hle hgrowth hsum
  · intro hσ
    exact summable_real_of_one_lt htn ht_top ha hc₂ hX₀ hσ (fun x hx ↦ (hgrowth x hx).2)

/-- Complex abscissa characterization: under nonnegative quadratic summatory growth,
`(fun n ↦ (a n : ℂ) * (t n : ℂ) ^ (-2 * s))` is summable if and only if `1 < s.re`. -/
theorem summable_tDirichletSeries_two_mul_iff {a t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht_top : Tendsto t atTop atTop)
    (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₁ c₂ X₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hX₀ : 0 < X₀)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2)
    (s : ℂ) :
    Summable (fun n : ℕ ↦ (a n : ℂ) * (t n : ℂ) ^ (-2 * s)) ↔ 1 < s.re := by
  have htn := pos_of_strictMono_pos ht ht0
  have hnorm : (fun n : ℕ ↦ ‖(a n : ℂ) * (t n : ℂ) ^ (-2 * s)‖) =
      fun n : ℕ ↦ a n * (t n) ^ (-2 * s.re) := by
    ext n
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ha n),
      Complex.norm_cpow_eq_rpow_re_of_pos (htn n)]
    simp
  rw [← summable_norm_iff, hnorm]
  exact summable_real_tDirichletSeries_two_mul_iff ht ht0 ht_top ha hc₁ hc₂ hX₀ hgrowth s.re

/-- **Right-axis blowup at `σ → 1⁺`.**
Under nonnegative quadratic summatory growth, `∑' n, a n * (t n) ^ (-2 * σ)` diverges to `+∞`
as `σ → 1` from the right. -/
theorem tendsto_tDirichletSeries_two_mul_nhdsGT_one {a t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht_top : Tendsto t atTop atTop)
    (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₁ c₂ X₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hX₀ : 0 < X₀)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2) :
    Tendsto (fun σ : ℝ ↦ ∑' n : ℕ, a n * (t n) ^ (-2 * σ)) (𝓝[>] 1) atTop := by
  have htn := pos_of_strictMono_pos ht ht0
  let R : ℝ := 2 + Real.sqrt (2 * c₂ / c₁)
  have hR_gt2 : 2 < R := by
    have : 0 < Real.sqrt (2 * c₂ / c₁) := Real.sqrt_pos.mpr (by positivity)
    linarith
  have hR : 1 ≤ R := by linarith
  have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR
  have hRsq : 2 * c₂ ≤ c₁ * R ^ 2 := by
    have hsq_le : Real.sqrt (2 * c₂ / c₁) ≤ R := by linarith
    have h1 : 2 * c₂ / c₁ ≤ R ^ 2 := by
      calc 2 * c₂ / c₁ = (Real.sqrt (2 * c₂ / c₁)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hsq_le 2
    linarith [(div_le_iff₀ hc₁).mp h1]
  let B : ℕ → Finset ℕ := fun k ↦ shellFinset ht_top (X₀ * R ^ k) (X₀ * R ^ (k + 1))
  have hdisj : ∀ k₁ k₂ : ℕ, k₁ ≠ k₂ → Disjoint (B k₁) (B k₂) :=
    fun k₁ k₂ hk ↦ shell_disjoint_of_mono ht_top hX₀ hR hk
  let C₀ : ℝ := c₂ * min 1 (X₀ ^ (-2 : ℝ)) * R ^ (-4 : ℝ)
  have hC₀ : 0 < C₀ := by
    have hmin : 0 < min 1 (X₀ ^ (-2 : ℝ)) := lt_min zero_lt_one (Real.rpow_pos_of_pos hX₀ _)
    positivity
  rw [tendsto_atTop]
  intro M
  obtain ⟨K, hK⟩ := exists_nat_gt ((M + 1) / C₀)
  have hKC : M + 1 < (K : ℝ) * C₀ := (div_lt_iff₀ hC₀).mp hK
  let g : ℝ → ℝ := fun σ ↦ ∑ k ∈ Finset.range K, C₀ * (R ^ (2 - 2 * σ)) ^ k
  have hg_cont : Continuous g := by
    have hterm : ∀ k : ℕ, Continuous fun σ : ℝ ↦ C₀ * (R ^ (2 - 2 * σ)) ^ k := fun k ↦
      continuous_const.mul ((Continuous.rpow continuous_const
        (continuous_const.sub (continuous_const.mul continuous_id))
        (fun _ ↦ Or.inl hRpos.ne')).pow k)
    have hind : ∀ n : ℕ,
        Continuous fun σ : ℝ ↦ ∑ k ∈ Finset.range n, C₀ * (R ^ (2 - 2 * σ)) ^ k := by
      intro n
      induction n with
      | zero => simp [continuous_const]
      | succ m ih =>
        simp_rw [Finset.sum_range_succ]
        exact ih.add (hterm m)
    exact hind K
  have hg1 : g 1 = (K : ℝ) * C₀ := by
    simp [g]
  have hmem_Ioc : Set.Ioc (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) :=
    Ioc_mem_nhdsGT one_lt_two
  have hg_ev : ∀ᶠ σ : ℝ in 𝓝[>] 1, M ≤ g σ := by
    have hlim : Tendsto g (𝓝[>] 1) (𝓝 ((K : ℝ) * C₀)) := by
      rw [← hg1]
      exact (hg_cont.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    exact (hlim.eventually (eventually_ge_nhds (by linarith : M < (K : ℝ) * C₀)))
  filter_upwards [hmem_Ioc, hg_ev] with σ hσIoc hgσ
  have hσ1 : 1 < σ := hσIoc.1
  have hσ2 : σ ≤ 2 := hσIoc.2
  have hsum : Summable fun n : ℕ ↦ a n * (t n) ^ (-2 * σ) :=
    (summable_real_tDirichletSeries_two_mul_iff ht ht0 ht_top ha hc₁ hc₂ hX₀ hgrowth σ).mpr hσ1
  have hX₀_lb : min 1 (X₀ ^ (-2 : ℝ)) ≤ X₀ ^ (2 - 2 * σ) := by
    rcases le_or_gt 1 X₀ with hX1 | hX1
    · exact (min_le_right 1 _).trans (Real.rpow_le_rpow_of_exponent_le hX1 (by linarith))
    · exact (min_le_left 1 _).trans
        (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hX₀ hX1.le (by linarith))
  have hR_lb : R ^ (-4 : ℝ) ≤ R ^ (-2 * σ) :=
    Real.rpow_le_rpow_of_exponent_le hR (by linarith)
  have hC_lb : C₀ ≤ c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ) := by
    calc C₀ = c₂ * min 1 (X₀ ^ (-2 : ℝ)) * R ^ (-4 : ℝ) := rfl
      _ ≤ c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ) := by
          have h1 : 0 ≤ c₂ * min 1 (X₀ ^ (-2 : ℝ)) := by positivity
          have h2 : 0 ≤ R ^ (-2 * σ) := by positivity
          gcongr
  have hshell_lb : ∀ k : ℕ, C₀ * (R ^ (2 - 2 * σ)) ^ k ≤
      ∑ n ∈ B k, a n * (t n) ^ (-2 * σ) := by
    intro k
    have h1 : C₀ * (R ^ (2 - 2 * σ)) ^ k ≤
        c₂ * X₀ ^ (2 - 2 * σ) * R ^ (-2 * σ) * (R ^ (2 - 2 * σ)) ^ k :=
      mul_le_mul_of_nonneg_right hC_lb (pow_nonneg (Real.rpow_nonneg hRpos.le _) k)
    exact h1.trans (shell_weighted_lower_bound htn ht_top ha hX₀ hR hRsq (by linarith) hgrowth k)
  have hbi_le : g σ ≤ ∑' n : ℕ, a n * (t n) ^ (-2 * σ) := by
    calc g σ ≤ ∑ k ∈ Finset.range K, ∑ n ∈ B k, a n * (t n) ^ (-2 * σ) :=
          Finset.sum_le_sum fun k _ ↦ hshell_lb k
      _ = ∑ n ∈ (Finset.range K).biUnion B, a n * (t n) ^ (-2 * σ) :=
          (Finset.sum_biUnion (fun k₁ _ k₂ _ hk ↦ hdisj k₁ k₂ hk)).symm
      _ ≤ ∑' n : ℕ, a n * (t n) ^ (-2 * σ) :=
          hsum.sum_le_tsum _ fun n _ ↦ mul_nonneg (ha n) (Real.rpow_nonneg (htn n).le _)
  exact hgσ.trans hbi_le

private theorem tDirichletSeries_ofReal_eq {a t : ℕ → ℝ} (htn : ∀ n : ℕ, 0 < t n)
    (σ : ℝ) :
    tDirichletSeries (fun n ↦ (a n : ℂ)) t ((2 * σ : ℝ) : ℂ) =
      ((∑' n : ℕ, a n * (t n) ^ (-2 * σ) : ℝ) : ℂ) := by
  rw [tDirichletSeries_apply, Complex.ofReal_tsum]
  refine tsum_congr fun n ↦ ?_
  have hcast : -((2 * σ : ℝ) : ℂ) = ((-2 * σ : ℝ) : ℂ) := by push_cast; ring
  rw [hcast, ← Complex.ofReal_cpow (htn n).le, Complex.ofReal_mul]

private theorem tendsto_norm_tDirichletSeries_two_mul_nhdsGT_one {a t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht_top : Tendsto t atTop atTop)
    (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₁ c₂ X₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hX₀ : 0 < X₀)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2) :
    Tendsto (fun σ : ℝ ↦ ‖tDirichletSeries (fun n ↦ (a n : ℂ)) t (2 * (σ : ℂ))‖)
      (𝓝[>] 1) atTop := by
  have htn := pos_of_strictMono_pos ht ht0
  have hlim := tendsto_tDirichletSeries_two_mul_nhdsGT_one ht ht0 ht_top ha hc₁ hc₂ hX₀ hgrowth
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
  have hnn : 0 ≤ ∑' n : ℕ, a n * (t n) ^ (-2 * σ) :=
    tsum_nonneg fun n ↦ mul_nonneg (ha n) (Real.rpow_nonneg (htn n).le _)
  have hcast : (2 * (σ : ℂ)) = ((2 * σ : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, tDirichletSeries_ofReal_eq htn σ, Complex.norm_real, Real.norm_of_nonneg hnn]

private theorem tendsto_ofReal_nhdsGT_one_to_nhds_one :
    Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝 (1 : ℂ)) :=
  ((Complex.continuous_ofReal.continuousAt.tendsto).mono_left nhdsWithin_le_nhds).trans
    (by simp)

/-- No function `G : ℂ → ℂ` agreeing with `tDirichletSeries (fun n ↦ (a n : ℂ)) t (2 * s)` on
`{s | 1 < s.re}` near `s = 1` can be continuous at `s = 1`. -/
theorem not_continuousAt_of_eq_tDirichletSeries_two_mul {a t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht_top : Tendsto t atTop atTop)
    (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₁ c₂ X₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hX₀ : 0 < X₀)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2)
    {G : ℂ → ℂ}
    (hGeq : ∀ᶠ s : ℂ in 𝓝 1, 1 < s.re → G s = tDirichletSeries (fun n ↦ (a n : ℂ)) t (2 * s)) :
    ¬ ContinuousAt G 1 := by
  intro hcont
  have hlim_fin : Tendsto (fun σ : ℝ ↦ ‖G (σ : ℂ)‖) (𝓝[>] 1) (𝓝 ‖G 1‖) :=
    hcont.norm.tendsto.comp tendsto_ofReal_nhdsGT_one_to_nhds_one
  have hlim_top :=
    tendsto_norm_tDirichletSeries_two_mul_nhdsGT_one ht ht0 ht_top ha hc₁ hc₂ hX₀ hgrowth
  have hev : (fun σ : ℝ ↦ ‖G (σ : ℂ)‖) =ᶠ[𝓝[>] 1]
      fun σ : ℝ ↦ ‖tDirichletSeries (fun n ↦ (a n : ℂ)) t (2 * (σ : ℂ))‖ := by
    have h1 := tendsto_ofReal_nhdsGT_one_to_nhds_one.eventually hGeq
    filter_upwards [h1, self_mem_nhdsWithin] with σ hσeq (hσ : 1 < σ)
    rw [hσeq (by simpa using hσ)]
  exact not_tendsto_atTop_of_tendsto_nhds hlim_fin (hlim_top.congr' hev.symm)

/-- No function `G : ℂ → ℂ` agreeing with `tDirichletSeries (fun n ↦ (a n : ℂ)) t (2 * s)` on
`{s | 1 < s.re}` near `s = 1` can be complex-differentiable at `s = 1`. -/
theorem not_differentiableAt_of_eq_tDirichletSeries_two_mul {a t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht_top : Tendsto t atTop atTop)
    (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₁ c₂ X₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hX₀ : 0 < X₀)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2)
    {G : ℂ → ℂ}
    (hGeq : ∀ᶠ s : ℂ in 𝓝 1, 1 < s.re → G s = tDirichletSeries (fun n ↦ (a n : ℂ)) t (2 * s)) :
    ¬ DifferentiableAt ℂ G 1 := fun hdiff ↦
  not_continuousAt_of_eq_tDirichletSeries_two_mul ht ht0 ht_top ha hc₁ hc₂ hX₀ hgrowth hGeq
    hdiff.continuousAt

/-- Any function `G : ℂ → ℂ` meromorphic at `s = 1` that agrees with
`tDirichletSeries (fun n ↦ (a n : ℂ)) t (2 * s)` on `{s | 1 < s.re}` near `s = 1` must have a
pole at `s = 1` (`meromorphicOrderAt G 1 < 0`). -/
theorem meromorphicOrderAt_lt_zero_of_eq_tDirichletSeries_two_mul {a t : ℕ → ℝ}
    (ht : StrictMono t) (ht0 : 0 < t 0) (ht_top : Tendsto t atTop atTop)
    (ha : ∀ n : ℕ, 0 ≤ a n)
    {c₁ c₂ X₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hX₀ : 0 < X₀)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2)
    {G : ℂ → ℂ} (hG : MeromorphicAt G 1)
    (hGeq : ∀ᶠ s : ℂ in 𝓝 1, 1 < s.re → G s = tDirichletSeries (fun n ↦ (a n : ℂ)) t (2 * s)) :
    meromorphicOrderAt G 1 < 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨c, hc⟩ := (tendsto_nhds_iff_meromorphicOrderAt_nonneg hG).mpr hnot
  have hofReal : Tendsto (fun σ : ℝ ↦ (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨tendsto_ofReal_nhdsGT_one_to_nhds_one, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with σ (hσ : 1 < σ)
    exact Set.mem_compl_singleton_iff.mpr (mod_cast hσ.ne')
  have hlim_fin : Tendsto (fun σ : ℝ ↦ ‖G (σ : ℂ)‖) (𝓝[>] 1) (𝓝 ‖c‖) :=
    (hc.norm).comp hofReal
  have hlim_top :=
    tendsto_norm_tDirichletSeries_two_mul_nhdsGT_one ht ht0 ht_top ha hc₁ hc₂ hX₀ hgrowth
  have hev : (fun σ : ℝ ↦ ‖G (σ : ℂ)‖) =ᶠ[𝓝[>] 1]
      fun σ : ℝ ↦ ‖tDirichletSeries (fun n ↦ (a n : ℂ)) t (2 * (σ : ℂ))‖ := by
    have h1 := tendsto_ofReal_nhdsGT_one_to_nhds_one.eventually hGeq
    filter_upwards [h1, self_mem_nhdsWithin] with σ hσeq (hσ : 1 < σ)
    rw [hσeq (by simpa using hσ)]
  exact not_tendsto_atTop_of_tendsto_nhds hlim_fin (hlim_top.congr' hev.symm)

/-- Logarithmic growth asymptotic of the summatory function: under two-sided quadratic growth,
`Real.log (∑' n, if t n ≤ x then a n else 0) / (2 * Real.log x) → 1` as `x → +∞`. -/
theorem tendsto_log_tSummatory_div_two_mul_log {a t : ℕ → ℝ}
    {c₁ c₂ X₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2) :
    Tendsto
      (fun x : ℝ ↦ Real.log (∑' n : ℕ, if t n ≤ x then a n else 0) / (2 * Real.log x))
      atTop (𝓝 1) := by
  have hden : Tendsto (fun x : ℝ ↦ 2 * Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop zero_lt_two
  have hlower : Tendsto (fun x : ℝ ↦ 1 + Real.log c₁ / (2 * Real.log x)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  have hupper : Tendsto (fun x : ℝ ↦ 1 + Real.log c₂ / (2 * Real.log x)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hden)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop (max 2 X₀)] with x hx
    have hx2 : 2 ≤ x := (le_max_left 2 X₀).trans hx
    have hxX₀ : X₀ ≤ x := (le_max_right 2 X₀).trans hx
    have hx1 : 1 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hpos_x : 0 < x := by linarith
    have hA_lb : c₁ * x ^ 2 ≤ ∑' n : ℕ, if t n ≤ x then a n else 0 := (hgrowth x hxX₀).1
    have hlogA : Real.log (c₁ * x ^ 2) ≤ Real.log (∑' n : ℕ, if t n ≤ x then a n else 0) :=
      Real.log_le_log (by positivity) hA_lb
    rw [Real.log_mul hc₁.ne' (pow_ne_zero 2 hpos_x.ne'), Real.log_pow] at hlogA
    have h2logx : 0 < 2 * Real.log x := by positivity
    calc 1 + Real.log c₁ / (2 * Real.log x)
        = (Real.log c₁ + 2 * Real.log x) / (2 * Real.log x) := by field_simp; ring
      _ ≤ Real.log (∑' n : ℕ, if t n ≤ x then a n else 0) / (2 * Real.log x) := by
          gcongr
          simpa [Nat.cast_ofNat] using hlogA
  · filter_upwards [eventually_ge_atTop (max 2 X₀)] with x hx
    have hx2 : 2 ≤ x := (le_max_left 2 X₀).trans hx
    have hxX₀ : X₀ ≤ x := (le_max_right 2 X₀).trans hx
    have hx1 : 1 < x := by linarith
    have hlogx : 0 < Real.log x := Real.log_pos hx1
    have hpos_x : 0 < x := by linarith
    obtain ⟨hA_lb, hA_ub⟩ := hgrowth x hxX₀
    have hA_pos : 0 < ∑' n : ℕ, if t n ≤ x then a n else 0 :=
      lt_of_lt_of_le (by positivity) hA_lb
    have hlogA : Real.log (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ Real.log (c₂ * x ^ 2) :=
      Real.log_le_log hA_pos hA_ub
    rw [Real.log_mul hc₂.ne' (pow_ne_zero 2 hpos_x.ne'), Real.log_pow] at hlogA
    have h2logx : 0 < 2 * Real.log x := by positivity
    calc Real.log (∑' n : ℕ, if t n ≤ x then a n else 0) / (2 * Real.log x)
        ≤ (Real.log c₂ + 2 * Real.log x) / (2 * Real.log x) := by
          gcongr
          simpa [Nat.cast_ofNat] using hlogA
      _ = 1 + Real.log c₂ / (2 * Real.log x) := by field_simp; ring

/-- Sequential logarithmic growth asymptotic of the summatory function along `x = t k`. -/
theorem tendsto_log_tSummatory_seq_div_two_mul_log {a t : ℕ → ℝ}
    (ht_top : Tendsto t atTop atTop)
    {c₁ c₂ X₀ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hgrowth : ∀ x : ℝ, X₀ ≤ x →
      c₁ * x ^ 2 ≤ (∑' n : ℕ, if t n ≤ x then a n else 0) ∧
        (∑' n : ℕ, if t n ≤ x then a n else 0) ≤ c₂ * x ^ 2) :
    Tendsto
      (fun k : ℕ ↦ Real.log (∑' n : ℕ, if t n ≤ t k then a n else 0) / (2 * Real.log (t k)))
      atTop (𝓝 1) :=
  (tendsto_log_tSummatory_div_two_mul_log hc₁ hc₂ hgrowth).comp ht_top

end AbscissaAndBlowup

/-! ### 5. Benchmark Quadratic-Growth Witness -/

section Witness

/-- Benchmark quadratic-growth witness with `t n = n + 1` and `a n = n + 1`, satisfying
`(1 / 4) * x ^ 2 ≤ ∑_{n + 1 ≤ x} (n + 1) ≤ x ^ 2` for all `x ≥ 2`. -/
theorem quadraticGrowth_natCast_succ (x : ℝ) (hx : 2 ≤ x) :
    (1 / 4 : ℝ) * x ^ 2 ≤ (∑' n : ℕ, if (n + 1 : ℝ) ≤ x then (n + 1 : ℝ) else 0) ∧
      (∑' n : ℕ, if (n + 1 : ℝ) ≤ x then (n + 1 : ℝ) else 0) ≤ 1 * x ^ 2 := by
  have hx0 : 0 ≤ x := by linarith
  have hsum : (∑' n : ℕ, if (n + 1 : ℝ) ≤ x then (n + 1 : ℝ) else 0) =
      ∑ n ∈ Finset.range ⌊x⌋₊, (n + 1 : ℝ) := by
    rw [tsum_eq_sum (s := Finset.range ⌊x⌋₊)]
    · refine Finset.sum_congr rfl fun n hn ↦ ?_
      rw [Finset.mem_range] at hn
      have hle : (n + 1 : ℝ) ≤ x := by
        have h1 : n + 1 ≤ ⌊x⌋₊ := hn
        have h2 : ((n + 1 : ℕ) : ℝ) ≤ ⌊x⌋₊ := Nat.cast_le.mpr h1
        push_cast at h2
        exact h2.trans (Nat.floor_le hx0)
      exact ite_eq_left hle
    · intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have hgt : x < (n + 1 : ℝ) := by
        have h1 : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        have h2 : (⌊x⌋₊ : ℝ) + 1 ≤ (n + 1 : ℝ) := by
          have : ⌊x⌋₊ + 1 ≤ n + 1 := Nat.succ_le_succ hn
          exact_mod_cast this
        exact h1.trans_le h2
      exact ite_eq_right (not_le.mpr hgt)
  have hformula : (∑ n ∈ Finset.range ⌊x⌋₊, (n + 1 : ℝ)) =
      (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1) / 2 := by
    have hnat : 2 * ∑ n ∈ Finset.range ⌊x⌋₊, (n + 1) = ⌊x⌋₊ * (⌊x⌋₊ + 1) := by
      induction ⌊x⌋₊ with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        ring
    have hreal : (2 : ℝ) * ∑ n ∈ Finset.range ⌊x⌋₊, (n + 1 : ℝ) =
        (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1) := by exact_mod_cast hnat
    linarith
  rw [hsum, hformula]
  have hfloor_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hlt_floor : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hhalf_le : x / 2 ≤ (⌊x⌋₊ : ℝ) := by linarith
  have hfloor_nonneg : 0 ≤ (⌊x⌋₊ : ℝ) := Nat.cast_nonneg _
  constructor
  · have hprod : (x / 2) * x ≤ (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1) :=
      mul_le_mul hhalf_le hlt_floor.le hx0 hfloor_nonneg
    linarith
  · have hle2 : (⌊x⌋₊ : ℝ) + 1 ≤ 2 * x := by linarith
    have hprod : (⌊x⌋₊ : ℝ) * ((⌊x⌋₊ : ℝ) + 1) ≤ x * (2 * x) :=
      mul_le_mul hfloor_le hle2 (by positivity) hx0
    linarith

end Witness

end LSeries

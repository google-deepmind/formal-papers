module

public import PaperLib.Probability.EmpiricalProcess.Shattering
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import PaperLib.Probability.Concentration.Cantelli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Realizable Vapnik–Chervonenkis Generalization Bounds and Truncated Base-2 Logarithms

Distribution-free realizable PAC generalization bounds via double-sample symmetrization and
Cantelli's one-sided concentration inequality for arbitrary (possibly uncountable) set families of
bounded Vapnik–Chervonenkis dimension, together with a truncated base-2 logarithm API,
symmetric-difference VC dimension invariance, countable supremum extensions, and nontrivial
separation witnesses on `[0, 1]` under Lebesgue measure (all under standard Lean axioms).

## Main declarations

- `ProbabilityTheory.truncLog`, `ProbabilityTheory.truncLog_def`,
  `ProbabilityTheory.two_le_truncLog`, `ProbabilityTheory.truncLog_pos`,
  `ProbabilityTheory.truncLog_ne_zero`, `ProbabilityTheory.logb_two_le_truncLog`,
  `ProbabilityTheory.log_le_truncLog`, `ProbabilityTheory.truncLog_zero`,
  `ProbabilityTheory.truncLog_one`, `ProbabilityTheory.truncLog_two`,
  `ProbabilityTheory.truncLog_four`, `ProbabilityTheory.truncLog_eq_two_of_le_four`,
  `ProbabilityTheory.truncLog_eq_logb_of_four_le`, `ProbabilityTheory.truncLog_mono`,
  `ProbabilityTheory.truncLog_mono_nonneg`, `ProbabilityTheory.truncLog_mul_le_add`,
  `ProbabilityTheory.truncLog_two_pow_mul_le`, `ProbabilityTheory.antitoneOn_truncLog_div`,
  `ProbabilityTheory.antitoneOn_truncLog_mul_div`,
  `ProbabilityTheory.truncLog_mul_div_le_of_le`,
  `ProbabilityTheory.antitoneOn_truncLog_exp_mul_div`,
  `ProbabilityTheory.truncLog_exp_mul_div_le_of_le`,
  `ProbabilityTheory.antitoneOn_truncLog_two_mul_exp_mul_div`: truncated base-2 logarithm
  $\max(2, \log_2 x)$ and its monotonicity, subadditivity, and quotient antitonicity API.
- `ProbabilityTheory.shattersSet_symmDiff_iff`, `ProbabilityTheory.hasVCDimLe_symmDiff`,
  `ProbabilityTheory.HasVCDimLe.subsingleton_of_zero`: symmetric-difference invariance of
  set shattering and VC dimension bounds, and subsingleton collapse at VC dimension $0$.
- `ProbabilityTheory.HasVCDimLe.measureReal_consistentSet_error_gt_le_sum_choose`,
  `ProbabilityTheory.HasVCDimLe.measureReal_consistentSet_error_gt_blumer`,
  `ProbabilityTheory.HasVCDimLe.measureReal_consistentSet_error_gt_truncLog`,
  `ProbabilityTheory.HasVCDimLe.measureReal_exists_consistent_error_gt_le_sum_choose`,
  `ProbabilityTheory.HasVCDimLe.measureReal_exists_consistent_error_gt_blumer`,
  `ProbabilityTheory.HasVCDimLe.measureReal_exists_consistent_error_gt_truncLog`,
  `ProbabilityTheory.HasVCDimLe.measureReal_consistentConcept_error_gt_blumer`,
  `ProbabilityTheory.HasVCDimLe.measureReal_consistentConcept_error_gt_truncLog`:
  Blumer–Ehrenfeucht–Haussler–Warmuth realizable $\varepsilon$-net / consistent-selector
  generalization bounds, countable-class uniform supremum forms, and concept-learning bounds.
- `ProbabilityTheory.exists_nontrivial_realizableVC_witness`: concrete nontrivial consistent-ERM
  generalization and infinite-VC counterexample witnesses on `([0, 1], volume.restrict [0, 1])`.

## References

* Ishaq Aden-Ali, Mikael Møller Høgsgaard, Kasper Green Larsen, Nikita Zhivotovskiy,
  *Majority-of-Three: The Simplest Optimal Learner?*, arXiv:2403.08831 (2024) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Real Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace ProbabilityTheory

/-! ### 1. Truncated Base-2 Logarithm -/

section TruncLog

/-- Truncated base-2 logarithm $\max(2, \log_2 x)$ on $\mathbb{R}$. -/
def truncLog (x : ℝ) : ℝ := max 2 (Real.logb 2 x)

/-- Definitional expansion of `truncLog`. -/
theorem truncLog_def (x : ℝ) : truncLog x = max 2 (Real.logb 2 x) := by rw [truncLog]

/-- Universal lower bound $2 \le \mathrm{truncLog}(x)$. -/
@[simp] theorem two_le_truncLog (x : ℝ) : 2 ≤ truncLog x := le_max_left 2 (Real.logb 2 x)

/-- Strict positivity of `truncLog x` for every $x \in \mathbb{R}$. -/
theorem truncLog_pos (x : ℝ) : 0 < truncLog x := lt_of_lt_of_le two_pos (two_le_truncLog x)

/-- Nonvanishing of `truncLog x` for every $x \in \mathbb{R}$. -/
theorem truncLog_ne_zero (x : ℝ) : truncLog x ≠ 0 := (truncLog_pos x).ne'

/-- Comparison $\log_2 x \le \mathrm{truncLog}(x)$ for every $x \in \mathbb{R}$. -/
theorem logb_two_le_truncLog (x : ℝ) : Real.logb 2 x ≤ truncLog x :=
  le_max_right 2 (Real.logb 2 x)

/-- Comparison $\log x \le \mathrm{truncLog}(x)$ for every $x \in \mathbb{R}$. -/
theorem log_le_truncLog (x : ℝ) : Real.log x ≤ truncLog x := by
  by_cases hlog : Real.log x ≤ 0
  · exact hlog.trans (truncLog_pos x).le
  · have hpos : 0 < Real.log x := lt_of_not_ge hlog
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hlog2_le : Real.log 2 ≤ 1 := Real.log_two_lt_d9.le.trans (by norm_num)
    have hle : Real.log x ≤ Real.logb 2 x := by
      rw [Real.logb, le_div_iff₀ hlog2_pos]
      exact mul_le_of_le_one_right hpos.le hlog2_le
    exact hle.trans (logb_two_le_truncLog x)

private lemma logb_two_four : Real.logb 2 4 = 2 := by
  rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.logb_pow,
    Real.logb_self_eq_one one_lt_two]
  norm_num

/-- Value `truncLog 0 = 2`. -/
@[simp, grind =] theorem truncLog_zero : truncLog 0 = 2 := by
  rw [truncLog_def, Real.logb_zero]; norm_num

/-- Value `truncLog 1 = 2`. -/
@[simp, grind =] theorem truncLog_one : truncLog 1 = 2 := by
  rw [truncLog_def, Real.logb_one]; norm_num

/-- Value `truncLog 2 = 2`. -/
@[simp, grind =] theorem truncLog_two : truncLog 2 = 2 := by
  rw [truncLog_def, Real.logb_self_eq_one one_lt_two]; norm_num

/-- Value `truncLog 4 = 2`. -/
@[simp, grind =] theorem truncLog_four : truncLog 4 = 2 := by
  rw [truncLog_def, logb_two_four]; norm_num

/-- On $[0, 4]$, `truncLog` is identically equal to $2$. -/
theorem truncLog_eq_two_of_le_four {x : ℝ} (hx₀ : 0 ≤ x) (hx : x ≤ 4) : truncLog x = 2 := by
  rcases hx₀.eq_or_lt with rfl | hx_pos
  · exact truncLog_zero
  · have hle : Real.logb 2 x ≤ 2 :=
      (Real.logb_le_logb_of_le one_lt_two hx_pos hx).trans_eq logb_two_four
    rw [truncLog_def, max_eq_left hle]

/-- On $[4, \infty)$, `truncLog x` coincides with $\log_2 x$. -/
theorem truncLog_eq_logb_of_four_le {x : ℝ} (hx : 4 ≤ x) : truncLog x = Real.logb 2 x := by
  have hle : 2 ≤ Real.logb 2 x :=
    logb_two_four.symm.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) hx)
  rw [truncLog_def, max_eq_right hle]

/-- Monotonicity of `truncLog` on $(0, \infty)$. -/
theorem truncLog_mono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) : truncLog x ≤ truncLog y :=
  max_le_max_left 2 (Real.logb_le_logb_of_le one_lt_two hx hxy)

/-- Monotonicity of `truncLog` on $[0, \infty)$. -/
theorem truncLog_mono_nonneg {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) : truncLog x ≤ truncLog y := by
  rcases hx.eq_or_lt with rfl | hx_pos
  · rw [truncLog_zero]; exact two_le_truncLog y
  · exact truncLog_mono hx_pos hxy

/-- Subadditivity `truncLog (x * y) ≤ truncLog x + truncLog y` for positive arguments. -/
theorem truncLog_mul_le_add {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    truncLog (x * y) ≤ truncLog x + truncLog y := by
  rw [truncLog_def, Real.logb_mul hx.ne' hy.ne']
  refine max_le ?_ (add_le_add (logb_two_le_truncLog x) (logb_two_le_truncLog y))
  linarith [two_le_truncLog x, two_le_truncLog y]

/-- Dyadic scaling inequality `truncLog (2^i * x) ≤ i + truncLog x` for $x > 0$. -/
theorem truncLog_two_pow_mul_le (i : ℕ) {x : ℝ} (hx : 0 < x) :
    truncLog ((2 : ℝ) ^ i * x) ≤ (i : ℝ) + truncLog x := by
  rw [truncLog_def, Real.logb_mul (pow_ne_zero i two_ne_zero) hx.ne', Real.logb_pow,
    Real.logb_self_eq_one one_lt_two, mul_one]
  refine max_le ?_ (add_le_add_right (logb_two_le_truncLog x) (i : ℝ))
  have hi : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  linarith [two_le_truncLog x]

private lemma log_div_antitone_of_exp_le {x y : ℝ} (hx : Real.exp 1 ≤ x) (hxy : x ≤ y) :
    Real.log y / y ≤ Real.log x / x := by
  have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
  have hy_pos : 0 < y := lt_of_lt_of_le hx_pos hxy
  have h1_le : 1 ≤ Real.log x := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hx
  have hratio : Real.log (y / x) ≤ y / x - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hy_pos hx_pos)
  have hmul : x * Real.log (y / x) ≤ y - x := by
    calc x * Real.log (y / x) ≤ x * (y / x - 1) := mul_le_mul_of_nonneg_left hratio hx_pos.le
      _ = y - x := by field_simp [hx_pos.ne']
  have hlog_y : Real.log y = Real.log x + Real.log (y / x) := by
    rw [← Real.log_mul hx_pos.ne' (div_pos hy_pos hx_pos).ne']
    congr 1; field_simp [hx_pos.ne']
  have hcross : x * Real.log y ≤ y * Real.log x := by
    calc x * Real.log y = x * Real.log x + x * Real.log (y / x) := by rw [hlog_y]; ring
      _ ≤ x * Real.log x + (y - x) := add_le_add le_rfl hmul
      _ ≤ x * Real.log x + (y - x) * Real.log x :=
          add_le_add le_rfl (le_mul_of_one_le_right (sub_nonneg.mpr hxy) h1_le)
      _ = y * Real.log x := by ring
  exact (div_le_div_iff₀ hy_pos hx_pos).mpr (by linarith)

/-- The quotient $x \mapsto \mathrm{truncLog}(x) / x$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_truncLog_div : AntitoneOn (fun x : ℝ ↦ truncLog x / x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  have hx0 : 0 < x := hx
  have hy0 : 0 < y := hy
  have hfour_to : ∀ {u v : ℝ}, 4 ≤ u → u ≤ v → truncLog v / v ≤ truncLog u / u := by
    intro u v hu huv
    have hexp : Real.exp 1 ≤ u := Real.exp_one_lt_three.le.trans (by linarith)
    rw [truncLog_eq_logb_of_four_le (hu.trans huv), truncLog_eq_logb_of_four_le hu,
      Real.logb, Real.logb, div_div, div_div,
      show Real.log v / (Real.log 2 * v) = (Real.log v / v) / Real.log 2 by ring,
      show Real.log u / (Real.log 2 * u) = (Real.log u / u) / Real.log 2 by ring]
    exact div_le_div_of_nonneg_right (log_div_antitone_of_exp_le hexp huv)
      (Real.log_pos one_lt_two).le
  rcases le_total y 4 with hy4 | h4y
  · rw [truncLog_eq_two_of_le_four hy0.le hy4, truncLog_eq_two_of_le_four hx0.le (hxy.trans hy4)]
    exact div_le_div_of_nonneg_left zero_le_two hx0 hxy
  · rcases le_total x 4 with hx4 | h4x
    · calc truncLog y / y ≤ truncLog 4 / 4 := hfour_to le_rfl h4y
        _ = 2 / 4 := by rw [truncLog_four]
        _ ≤ 2 / x := div_le_div_of_nonneg_left zero_le_two hx0 hx4
        _ = truncLog x / x := by rw [truncLog_eq_two_of_le_four hx0.le hx4]
    · exact hfour_to h4x hxy

/-- For any $c > 0$, $x \mapsto \mathrm{truncLog}(c x) / x$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_truncLog_mul_div {c : ℝ} (hc : 0 < c) :
    AntitoneOn (fun x : ℝ ↦ truncLog (c * x) / x) (Set.Ioi 0) := by
  intro x hx y hy hxy
  dsimp only
  have hdiv : truncLog (c * y) / (c * y) ≤ truncLog (c * x) / (c * x) :=
    antitoneOn_truncLog_div (mul_pos hc hx) (mul_pos hc hy) (mul_le_mul_of_nonneg_left hxy hc.le)
  rw [show truncLog (c * y) / y = c * (truncLog (c * y) / (c * y)) by field_simp [hc.ne', hy.ne'],
    show truncLog (c * x) / x = c * (truncLog (c * x) / (c * x)) by field_simp [hc.ne', hx.ne']]
  exact mul_le_mul_of_nonneg_left hdiv hc.le

/-- Pointwise form of `antitoneOn_truncLog_mul_div`. -/
theorem truncLog_mul_div_le_of_le {c x y : ℝ} (hc : 0 < c) (hx : 0 < x) (hxy : x ≤ y) :
    truncLog (c * y) / y ≤ truncLog (c * x) / x :=
  antitoneOn_truncLog_mul_div hc hx (hx.trans_le hxy) hxy

/-- The quotient $x \mapsto \mathrm{truncLog}(e x) / x$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_truncLog_exp_mul_div :
    AntitoneOn (fun x : ℝ ↦ truncLog (Real.exp 1 * x) / x) (Set.Ioi 0) :=
  antitoneOn_truncLog_mul_div (Real.exp_pos 1)

/-- Pointwise form of `antitoneOn_truncLog_exp_mul_div`. -/
theorem truncLog_exp_mul_div_le_of_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    truncLog (Real.exp 1 * y) / y ≤ truncLog (Real.exp 1 * x) / x :=
  truncLog_mul_div_le_of_le (Real.exp_pos 1) hx hxy

/-- The quotient $x \mapsto \mathrm{truncLog}(2 e x) / x$ is antitone on $(0, \infty)$. -/
theorem antitoneOn_truncLog_two_mul_exp_mul_div :
    AntitoneOn (fun x : ℝ ↦ truncLog (2 * Real.exp 1 * x) / x) (Set.Ioi 0) :=
  antitoneOn_truncLog_mul_div (mul_pos two_pos (Real.exp_pos 1))

end TruncLog

/-! ### 2. Symmetric-Difference VC Dimension Invariance -/

section SymmDiffVC

private lemma shattersSet_symmDiff_of {α : Type*} {𝒞 : Set (Set α)} {C₀ S : Set α}
    (h : ShattersSet 𝒞 S) : ShattersSet ((fun C ↦ symmDiff C C₀) '' 𝒞) S := by
  intro T hT
  have hsub : symmDiff T (S ∩ C₀) ⊆ S := fun x hx ↦ by
    rcases hx with ⟨hxT, _⟩ | ⟨hxSC₀, _⟩
    · exact hT hxT
    · exact hxSC₀.1
  obtain ⟨C, hC, hSC⟩ := h hsub
  refine ⟨symmDiff C C₀, ⟨C, hC, rfl⟩, ?_⟩
  rw [Set.inter_symmDiff_distrib_left, hSC, symmDiff_symmDiff_cancel_right]

/-- Symmetric-difference translation $C \mapsto C \triangle C_0$ preserves set shattering. -/
theorem shattersSet_symmDiff_iff {α : Type*} {𝒞 : Set (Set α)} {C₀ S : Set α} :
    ShattersSet ((fun C ↦ symmDiff C C₀) '' 𝒞) S ↔ ShattersSet 𝒞 S := by
  refine ⟨fun h ↦ ?_, shattersSet_symmDiff_of⟩
  have h_inv : (fun C ↦ symmDiff C C₀) '' ((fun C ↦ symmDiff C C₀) '' 𝒞) = 𝒞 := by
    ext C
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨C₁, hC₁, rfl⟩, rfl⟩
      rwa [symmDiff_symmDiff_cancel_right]
    · intro hC
      refine ⟨symmDiff C C₀, ⟨C, hC, rfl⟩, ?_⟩
      rw [symmDiff_symmDiff_cancel_right]
  rw [← h_inv]
  exact shattersSet_symmDiff_of h

/-- Symmetric-difference translation $C \mapsto C \triangle C_0$ preserves `HasVCDimLe 𝒞 d`. -/
theorem hasVCDimLe_symmDiff {α : Type*} {𝒞 : Set (Set α)} {C₀ : Set α} {d : ℕ}
    (hvc : HasVCDimLe 𝒞 d) : HasVCDimLe ((fun C ↦ symmDiff C C₀) '' 𝒞) d :=
  fun S hS hshat ↦ hvc S hS (shattersSet_symmDiff_iff.mp hshat)

/-- A set family of VC dimension $0$ is a subsingleton (contains at most one set). -/
theorem HasVCDimLe.subsingleton_of_zero {α : Type*} {𝒞 : Set (Set α)}
    (hvc : HasVCDimLe 𝒞 0) : 𝒞.Subsingleton := by
  intro C₁ hC₁ C₂ hC₂
  by_contra hne
  have hdiff : (symmDiff C₁ C₂).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hne (symmDiff_eq_bot.mp hemp)
  obtain ⟨x, hx⟩ := hdiff
  have hshat : ShattersSet 𝒞 ({x} : Set α) := by
    intro T hT
    rcases Set.subset_singleton_iff_eq.mp hT with rfl | rfl
    · rcases hx with ⟨hx1, hx2⟩ | ⟨hx2, hx1⟩
      · exact ⟨C₂, hC₂, Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyx, hy2⟩ ↦
          hx2 (Set.mem_singleton_iff.mp hyx ▸ hy2)⟩
      · exact ⟨C₁, hC₁, Set.eq_empty_iff_forall_notMem.mpr fun y ⟨hyx, hy1⟩ ↦
          hx1 (Set.mem_singleton_iff.mp hyx ▸ hy1)⟩
    · rcases hx with ⟨hx1, _⟩ | ⟨hx2, _⟩
      · exact ⟨C₁, hC₁, Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hx1)⟩
      · exact ⟨C₂, hC₂, Set.inter_eq_self_of_subset_left (Set.singleton_subset_iff.mpr hx2)⟩
  exact hvc {x} (Finset.card_singleton x) (by simpa using hshat)

end SymmDiffVC

/-! ### 3. Blumer–Ehrenfeucht–Haussler–Warmuth (1989) Realizable VC Bounds -/

section RealizableVCBounds

private def coordSwap {α : Type*} {n : ℕ} (σ : Fin n → Bool)
    (p : (Fin n → α) × (Fin n → α)) : (Fin n → α) × (Fin n → α) :=
  (fun i ↦ if σ i then p.2 i else p.1 i, fun i ↦ if σ i then p.1 i else p.2 i)

private lemma mp_coordSwap {α : Type*} [MeasurableSpace α] {n : ℕ} (P : Measure α)
    [IsProbabilityMeasure P] (σ : Fin n → Bool) :
    MeasurePreserving (coordSwap (α := α) σ)
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α (Fin n)
  let f (i : Fin n) : α × α → α × α := if σ i then Prod.swap else id
  have mp_f : ∀ i : Fin n, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    cases h : σ i
    · simpa [f, h] using MeasurePreserving.id (P.prod P)
    · simpa [f, h] using Measure.measurePreserving_swap
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α (Fin n) (fun _ ↦ P) (fun _ ↦ P)
  rw [← show (e1 ∘ (fun (z : Fin n → α × α) i ↦ f i (z i)) ∘ e1.symm) = coordSwap σ by
    ext p i <;> cases h : σ i <;> simp [e1, f, coordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private def hitCount {α : Type*} {n : ℕ} (G : (Fin n → α) → Set α)
    (S S' : Fin n → α) : ℝ :=
  by classical exact ((Finset.univ.filter fun j : Fin n ↦ S' j ∈ G S).card : ℝ)

private lemma measurable_hitCount {α : Type*} [MeasurableSpace α] {n : ℕ}
    {G : (Fin n → α) → Set α} (hG_meas : MeasurableSet {p : (Fin n → α) × α | p.2 ∈ G p.1}) :
    Measurable fun p : (Fin n → α) × (Fin n → α) ↦ hitCount G p.1 p.2 := by
  classical
  have heq : (fun p : (Fin n → α) × (Fin n → α) ↦ hitCount G p.1 p.2) =
      fun p ↦ ∑ j : Fin n, ({q : (Fin n → α) × α | q.2 ∈ G q.1}).indicator
        (1 : (Fin n → α) × α → ℝ) (p.1, p.2 j) := by
    ext ⟨S, S'⟩
    simp only [hitCount, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply, Finset.sum_boole]
  rw [heq]
  refine Finset.measurable_sum _ fun j _ ↦ (measurable_one.indicator hG_meas).comp ?_
  exact measurable_fst.prodMk ((measurable_pi_apply j).comp measurable_snd)

private lemma measureReal_le_half_of_cantelli_indicator {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 1 ≤ n) {E : Set α}
    (hEm : MeasurableSet E) {ε : ℝ} (hε4 : 4 ≤ (n : ℝ) * ε) (hεp : ε < P.real E) :
    (1 / 2 : ℝ) ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {S' : Fin n → α | (n : ℝ) * ε / 2 <
        (by classical exact ((Finset.univ.filter fun j : Fin n ↦ S' j ∈ E).card : ℝ))} := by
  classical
  let μn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  let f : α → ℝ := E.indicator (1 : α → ℝ)
  have hf_meas : Measurable f := measurable_one.indicator hEm
  have hf_Lp : MemLp f 2 P :=
    (memLp_const (μ := P) (p := 2) (1 : ℝ)).indicator hEm.nullMeasurableSet
  have hf_int : ∫ x, f x ∂P = P.real E := integral_indicator_one hEm
  have hf_Icc : ∀ᵐ x ∂P, f x ∈ Set.Icc (0 : ℝ) 1 := ae_of_all P fun x ↦ by
    by_cases hx : x ∈ E <;> simp [f, hx]
  have hf_var : variance f P ≤ P.real E := by
    have hbd := variance_le_sub_mul_sub hf_Icc hf_meas.aemeasurable
    rw [hf_int, sub_zero] at hbd
    exact hbd.trans (mul_le_of_le_one_left measureReal_nonneg
      (by linarith [measureReal_nonneg (μ := P) (s := E)]))
  let K : (Fin n → α) → ℝ := fun S' ↦ ∑ j : Fin n, f (S' j)
  have hK_eq : K = ∑ j : Fin n, fun S' : Fin n → α ↦ f (S' j) := by ext S'; simp [K]
  have hK_card : ∀ S' : Fin n → α,
      K S' = ((Finset.univ.filter fun j : Fin n ↦ S' j ∈ E).card : ℝ) := fun S' ↦ by
    simp only [K, f, Set.indicator_apply, Pi.one_apply, Finset.sum_boole]
  have hK_meas : Measurable K :=
    Finset.measurable_sum _ fun j _ ↦ hf_meas.comp (measurable_pi_apply j)
  have hK_Lp : MemLp K 2 μn := memLp_finsetSum Finset.univ fun j _ ↦
    hf_Lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P) j)
  have hK_int : μn[K] = (n : ℝ) * P.real E := by
    have hint_j : ∀ j : Fin n, Integrable (fun S' : Fin n → α ↦ f (S' j)) μn := fun j ↦
      (hf_Lp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin n ↦ P) j)).integrable
        one_le_two
    simp only [K]
    rw [integral_finsetSum _ fun j _ ↦ hint_j j]
    have hterm : ∀ j : Fin n, ∫ S', f (S' j) ∂μn = P.real E := fun j ↦ by
      have mp := measurePreserving_eval (fun _ : Fin n ↦ P) j
      dsimp only [μn]
      rw [← hf_int]
      conv_rhs => rw [← mp.map_eq]
      rw [integral_map (measurable_pi_apply j).aemeasurable hf_meas.aestronglyMeasurable]
    simp [hterm]
  have hK_var : variance K μn ≤ μn[K] := by
    rw [show variance K μn = Var[∑ j : Fin n, fun S' : Fin n → α ↦ f (S' j); μn] by rw [hK_eq],
      variance_sum_pi (fun _ : Fin n ↦ hf_Lp)]
    calc ∑ _ : Fin n, variance f P ≤ ∑ _ : Fin n, P.real E := Finset.sum_le_sum fun _ _ ↦ hf_var
      _ = (n : ℝ) * P.real E := by simp
      _ = μn[K] := hK_int.symm
  let m : ℝ := μn[K]
  have hm_gt : (n : ℝ) * ε < m := by
    rw [show m = (n : ℝ) * P.real E from hK_int]
    exact mul_lt_mul_of_pos_left hεp (Nat.cast_pos.mpr hn)
  have hm_four : 4 < m := lt_of_le_of_lt hε4 hm_gt
  let t : ℝ := m - (n : ℝ) * ε / 2
  have ht_half : m / 2 < t := by dsimp [t]; linarith
  have ht_pos : 0 < t := lt_trans (half_pos (by linarith)) ht_half
  have hm_lt_sq : m < t ^ 2 := by nlinarith
  have hcant := measureReal_le_integral_sub_le_variance_div hK_Lp ht_pos
  have hratio : variance K μn / (variance K μn + t ^ 2) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ (variance_add_sq_pos K μn ht_pos) two_pos]
    linarith [hK_var, hm_lt_sq]
  have hle_prob : μn.real {S' : Fin n → α | K S' ≤ (n : ℝ) * ε / 2} ≤ 1 / 2 := by
    rw [show {S' : Fin n → α | K S' ≤ (n : ℝ) * ε / 2} = {S' | K S' ≤ μn[K] - t} by
      ext S'; simp [t, m]]
    exact hcant.trans hratio
  have hcompl : {S' : Fin n → α | (n : ℝ) * ε / 2 < K S'} =
      {S' : Fin n → α | K S' ≤ (n : ℝ) * ε / 2}ᶜ := by ext S'; simp [not_le]
  simp_rw [← hK_card]
  rw [hcompl, probReal_compl_eq_one_sub (measurableSet_le hK_meas measurable_const)]
  linarith

private lemma card_filter_coordSwap_mem_le {α : Type*} {𝒟 : Set (Set α)} {d n : ℕ}
    (hvc : HasVCDimLe 𝒟 d) {G : (Fin n → α) → Set α} {E : Set (Fin n → α)}
    (hE_mem : ∀ S ∈ E, G S ∈ 𝒟) (hE_disj : ∀ S ∈ E, ∀ i, S i ∉ G S) {ε : ℝ}
    {A : Set ((Fin n → α) × (Fin n → α))}
    (hA_sub : ∀ p ∈ A, p.1 ∈ E ∧ (n : ℝ) * ε / 2 < hitCount G p.1 p.2)
    (S S' : Fin n → α) :
    (2 : ℝ)⁻¹ ^ n *
        ∑ σ : Fin n → Bool,
          A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ (S, S')) ≤
      (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
  classical
  let u : Fin (n + n) → α := Fin.append S S'
  let traceOf (σ : Fin n → Bool) : Finset (Fin (n + n)) :=
    Finset.univ.filter fun k : Fin (n + n) ↦ u k ∈ G (coordSwap σ (S, S')).1
  let good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun σ : Fin n → Bool ↦ coordSwap σ (S, S') ∈ A
  have hsum_ind : ∑ σ : Fin n → Bool,
      A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ (S, S')) =
        (good.card : ℝ) := by
    simp only [Set.indicator_apply, Pi.one_apply, Finset.sum_boole, good]
  have hgood_sub : good ⊆ (tupleTrace 𝒟 u).biUnion
      fun T ↦ good.filter fun σ ↦ traceOf σ = T := by
    intro σ hσ
    have hσE : (coordSwap σ (S, S')).1 ∈ E := (hA_sub _ (Finset.mem_filter.mp hσ).2).1
    exact Finset.mem_biUnion.mpr ⟨traceOf σ, filter_mem_tupleTrace (hE_mem _ hσE) u,
      Finset.mem_filter.mpr ⟨hσ, rfl⟩⟩
  have hcard_good : good.card ≤
      ∑ T ∈ tupleTrace 𝒟 u, (good.filter fun σ ↦ traceOf σ = T).card :=
    (Finset.card_le_card hgood_sub).trans Finset.card_biUnion_le
  have hfiber_bound : ∀ T ∈ tupleTrace 𝒟 u,
      ((good.filter fun σ ↦ traceOf σ = T).card : ℝ) ≤
        (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
    intro T _
    let fiber : Finset (Fin n → Bool) := good.filter fun σ ↦ traceOf σ = T
    rcases fiber.eq_empty_or_nonempty with hemp | ⟨σ₀, hσ₀⟩
    · simp only [fiber] at hemp
      rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    · let I_T : Finset (Fin n) :=
        Finset.univ.filter fun i : Fin n ↦ Fin.castAdd n i ∈ T ∨ Fin.natAdd n i ∈ T
      have hcard_I_le : I_T.card ≤ n := (Finset.card_le_univ I_T).trans_eq (Fintype.card_fin n)
      have hinj : Set.InjOn (fun (σ : Fin n → Bool) (i : {i : Fin n // i ∉ I_T}) ↦ σ i.val)
          (fiber : Set (Fin n → Bool)) := by
        intro σ₁ hσ₁ σ₂ hσ₂ heq
        have h1f := Finset.mem_filter.mp hσ₁
        have h2f := Finset.mem_filter.mp hσ₂
        have h1E : (coordSwap σ₁ (S, S')).1 ∈ E := (hA_sub _ (Finset.mem_filter.mp h1f.1).2).1
        have h2E : (coordSwap σ₂ (S, S')).1 ∈ E := (hA_sub _ (Finset.mem_filter.mp h2f.1).2).1
        ext i
        by_cases hi : i ∈ I_T
        · rcases (Finset.mem_filter.mp hi).2 with hcast | hnat
          · have hleft : u (Fin.castAdd n i) = S i := Fin.append_left S S' i
            have hS1 : S i ∈ G (coordSwap σ₁ (S, S')).1 := by
              have hm := (Finset.mem_filter.mp (h1f.2.symm ▸ hcast)).2; rwa [hleft] at hm
            have hS2 : S i ∈ G (coordSwap σ₂ (S, S')).1 := by
              have hm := (Finset.mem_filter.mp (h2f.2.symm ▸ hcast)).2; rwa [hleft] at hm
            cases h1 : σ₁ i <;> cases h2 : σ₂ i
            · exact absurd (by simpa [coordSwap, h1] using hS1) (hE_disj _ h1E i)
            · exact absurd (by simpa [coordSwap, h1] using hS1) (hE_disj _ h1E i)
            · exact absurd (by simpa [coordSwap, h2] using hS2) (hE_disj _ h2E i)
            · rfl
          · have hright : u (Fin.natAdd n i) = S' i := Fin.append_right S S' i
            have hS'1 : S' i ∈ G (coordSwap σ₁ (S, S')).1 := by
              have hm := (Finset.mem_filter.mp (h1f.2.symm ▸ hnat)).2; rwa [hright] at hm
            have hS'2 : S' i ∈ G (coordSwap σ₂ (S, S')).1 := by
              have hm := (Finset.mem_filter.mp (h2f.2.symm ▸ hnat)).2; rwa [hright] at hm
            cases h1 : σ₁ i <;> cases h2 : σ₂ i
            · rfl
            · exact absurd (by simpa [coordSwap, h2] using hS'2) (hE_disj _ h2E i)
            · exact absurd (by simpa [coordSwap, h1] using hS'1) (hE_disj _ h1E i)
            · exact absurd (by simpa [coordSwap, h1] using hS'1) (hE_disj _ h1E i)
        · exact congrFun heq ⟨i, hi⟩
      have hcard_fiber_le : fiber.card ≤ 2 ^ (n - I_T.card) := by
        have hle := Finset.card_le_card_of_injOn
          (fun (σ : Fin n → Bool) (i : {i : Fin n // i ∉ I_T}) ↦ σ i.val)
          (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)) hinj
        have hcard_sub : Fintype.card {i : Fin n // i ∉ I_T} = n - I_T.card := by
          rw [Fintype.card_subtype, show (Finset.univ.filter fun i : Fin n ↦ i ∉ I_T) = I_Tᶜ by
            ext i; simp, Finset.card_compl, Fintype.card_fin]
        simpa [Fintype.card_fun, Fintype.card_bool, hcard_sub] using hle
      have hσ0_f := Finset.mem_filter.mp hσ₀
      have hσ0_A : coordSwap σ₀ (S, S') ∈ A := (Finset.mem_filter.mp hσ0_f.1).2
      have hhit_sub :
          (Finset.univ.filter fun j : Fin n ↦
            (coordSwap σ₀ (S, S')).2 j ∈ G (coordSwap σ₀ (S, S')).1) ⊆ I_T := by
        intro j hj
        have hj' : (coordSwap σ₀ (S, S')).2 j ∈ G (coordSwap σ₀ (S, S')).1 :=
          (Finset.mem_filter.mp hj).2
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        cases hσ0j : σ₀ j
        · right
          have hmem_tr : Fin.natAdd n j ∈ traceOf σ₀ := by
            dsimp only [traceOf, u]
            rw [Finset.mem_filter, Fin.append_right]
            exact ⟨Finset.mem_univ _, by simpa [coordSwap, hσ0j] using hj'⟩
          exact hσ0_f.2 ▸ hmem_tr
        · left
          have hmem_tr : Fin.castAdd n j ∈ traceOf σ₀ := by
            dsimp only [traceOf, u]
            rw [Finset.mem_filter, Fin.append_left]
            exact ⟨Finset.mem_univ _, by simpa [coordSwap, hσ0j] using hj'⟩
          exact hσ0_f.2 ▸ hmem_tr
      have hIT_gt : (n : ℝ) * ε / 2 < (I_T.card : ℝ) :=
        lt_of_lt_of_le (hA_sub _ hσ0_A).2 (Nat.cast_le.mpr (Finset.card_le_card hhit_sub))
      calc (fiber.card : ℝ) ≤ ((2 ^ (n - I_T.card) : ℕ) : ℝ) := by exact_mod_cast hcard_fiber_le
        _ = (2 : ℝ) ^ ((n - I_T.card : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
        _ = (2 : ℝ) ^ ((n : ℝ) - (I_T.card : ℝ)) := by rw [Nat.cast_sub hcard_I_le]
        _ = (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(I_T.card : ℝ)) := by
            rw [Real.rpow_sub two_pos, div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
        _ ≤ (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) (by positivity)
  have hsum_bound : (good.card : ℝ) ≤
      (tupleTrace 𝒟 u).card * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) := by
    calc (good.card : ℝ)
        ≤ ∑ T ∈ tupleTrace 𝒟 u, ((good.filter fun σ ↦ traceOf σ = T).card : ℝ) := by
          exact_mod_cast hcard_good
      _ ≤ ∑ _ ∈ tupleTrace 𝒟 u, (2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) :=
          Finset.sum_le_sum hfiber_bound
      _ = (tupleTrace 𝒟 u).card * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2)) := by simp
  have htrace_le : ((tupleTrace 𝒟 u).card : ℝ) ≤
      ∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ) := by
    have hnat := hvc.card_tupleTrace_fin_le_sum_choose (n + n) u
    have hchoose : ∑ k ∈ Finset.range (d + 1), (n + n).choose k =
        ∑ k ∈ Finset.range (d + 1), (2 * n).choose k := by simp [two_mul]
    exact_mod_cast hnat.trans_eq hchoose
  have hcancel : (2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (n : ℝ) = 1 := by
    rw [Real.rpow_natCast, inv_pow, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero)]
  rw [hsum_ind]
  calc (2 : ℝ)⁻¹ ^ n * (good.card : ℝ)
      ≤ (2 : ℝ)⁻¹ ^ n *
          ((tupleTrace 𝒟 u).card * ((2 : ℝ) ^ (n : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2))) :=
        mul_le_mul_of_nonneg_left hsum_bound (by positivity)
    _ = ((tupleTrace 𝒟 u).card : ℝ) * ((2 : ℝ)⁻¹ ^ n * (2 : ℝ) ^ (n : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by ring
    _ = ((tupleTrace 𝒟 u).card : ℝ) * (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by rw [hcancel, mul_one]
    _ ≤ (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * ε / 2) :=
        mul_le_mul_of_nonneg_right htrace_le (by positivity)

private lemma measureReal_consistentSet_event_le_sum_choose {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒟 : Set (Set α)} {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe 𝒟 d) {G : (Fin n → α) → Set α} {E : Set (Fin n → α)}
    (hE_meas : MeasurableSet E) (hE_mem : ∀ S ∈ E, G S ∈ 𝒟)
    (hE_disj : ∀ S ∈ E, ∀ i, S i ∉ G S)
    (hG_meas : MeasurableSet {p : (Fin n → α) × α | p.2 ∈ G p.1})
    {ε : ℝ} (hε : 4 ≤ (n : ℝ) * ε) (hE_err : ∀ S ∈ E, ε < P.real (G S)) :
    (Measure.pi fun _ : Fin n ↦ P).real E ≤
      2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
  classical
  let A : Set ((Fin n → α) × (Fin n → α)) :=
    {p | p.1 ∈ E ∧ (n : ℝ) * ε / 2 < hitCount G p.1 p.2}
  have hK_meas : Measurable fun p : (Fin n → α) × (Fin n → α) ↦ hitCount G p.1 p.2 :=
    measurable_hitCount hG_meas
  have hA_meas : MeasurableSet A :=
    (hE_meas.preimage measurable_fst).inter (measurableSet_lt measurable_const hK_meas)
  have hA_int : Integrable (A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) :=
    (integrable_const (1 : ℝ)).indicator hA_meas
  have htonelli : (1 / 2 : ℝ) * (Measure.pi fun _ : Fin n ↦ P).real E ≤
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real A := by
    rw [← integral_indicator_one hE_meas, ← integral_const_mul,
      ← integral_indicator_one hA_meas, integral_prod _ hA_int]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hE_meas |>.const_mul _)
      hA_int.integral_prod_left fun S ↦ ?_
    by_cases hS : S ∈ E
    · have hGS_meas : MeasurableSet (G S) := hG_meas.preimage measurable_prodMk_left
      have hcant := measureReal_le_half_of_cantelli_indicator P hn hGS_meas hε (hE_err S hS)
      have hslice_meas : MeasurableSet {S' : Fin n → α | (n : ℝ) * ε / 2 < hitCount G S S'} := by
        have h1 : Measurable fun S' : Fin n → α ↦ hitCount G S S' := by
          have heq : (fun S' : Fin n → α ↦ hitCount G S S') =
              fun S' ↦ ∑ j : Fin n, (G S).indicator (1 : α → ℝ) (S' j) := by
            ext S'; simp [hitCount, Set.indicator_apply, Finset.sum_boole]
          rw [heq]
          exact Finset.measurable_sum _ fun j _ ↦
            (measurable_one.indicator hGS_meas).comp (measurable_pi_apply j)
        exact measurableSet_lt measurable_const h1
      have hslice_eq : (fun S' ↦ A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (S, S')) =
          ({S' : Fin n → α | (n : ℝ) * ε / 2 < hitCount G S S'}).indicator
            (1 : (Fin n → α) → ℝ) := by
        ext S'
        by_cases hhit : (n : ℝ) * ε / 2 < hitCount G S S'
        · simp [A, hS, hhit]
        · simp [A, hS, hhit]
      rw [hslice_eq, integral_indicator_one hslice_meas, Set.indicator_of_mem hS, Pi.one_apply,
        mul_one]
      exact hcant
    · have hslice_zero :
          (fun S' ↦ A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (S, S')) = 0 := by
        ext S'; simp [A, hS]
      simp [hslice_zero, hS]
  have hint_σ : ∀ σ : Fin n → Bool, Integrable
      (fun p ↦ A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ p)) _ :=
    fun σ ↦ memLp_one_iff_integrable.mp
      ((memLp_one_iff_integrable.mpr hA_int).comp_measurePreserving (mp_coordSwap P σ))
  have hsymm : ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real A =
      ∫ p, (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
        A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ p)
        ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) := by
    have hconst : ∀ σ : Fin n → Bool,
        ∫ p, A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ p)
          ∂((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) =
          ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)).real A :=
      fun σ ↦ by
        have mp := mp_coordSwap P σ
        rw [← integral_indicator_one hA_meas]
        conv_rhs => rw [← mp.map_eq]
        rw [integral_map mp.measurable.aemeasurable
          (measurable_one.indicator hA_meas).aestronglyMeasurable]
    rw [integral_const_mul, integral_finsetSum _ fun σ _ ↦ hint_σ σ]
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [← mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero n two_ne_zero), one_mul]
  have hpt_int : Integrable (fun p ↦ (2 : ℝ)⁻¹ ^ n * ∑ σ : Fin n → Bool,
      A.indicator (1 : (Fin n → α) × (Fin n → α) → ℝ) (coordSwap σ p))
      ((Measure.pi fun _ : Fin n ↦ P).prod (Measure.pi fun _ : Fin n ↦ P)) :=
    (integrable_finsetSum _ fun σ _ ↦ hint_σ σ).const_mul _
  have hcomb : (1 / 2 : ℝ) * (Measure.pi fun _ : Fin n ↦ P).real E ≤
      (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
    refine htonelli.trans ?_
    rw [hsymm]
    refine (integral_mono hpt_int (integrable_const
      ((∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) * ε / 2))) fun ⟨S, S'⟩ ↦ ?_).trans_eq ?_
    · exact card_filter_coordSwap_mem_le hvc hE_mem hE_disj (fun p hp ↦ hp) S S'
    · rw [integral_const, probReal_univ, one_smul]
  linarith

/-- **Blumer–Ehrenfeucht–Haussler–Warmuth (1989) Master Consistent-Selector Bound**:
for any set family $\mathcal{D}$ of VC dimension at most $d$ (with no countability assumption on
$\mathcal{D}$) and any jointly measurable sample selector $G : \mathrm{Fin}\,n \to \alpha \to
\mathcal{P}(\alpha)$ producing sets $G(S) \in \mathcal{D}$ disjoint from the sample points
$S_0, \dots, S_{n-1}$, whenever $n \varepsilon \ge 4$,
$$P^{\otimes n}(\{S : \varepsilon < P(G(S))\}) \le
  2 \left(\sum_{k=0}^d \binom{2 n}{k}\right) 2^{-n \varepsilon / 2}.$$ -/
theorem HasVCDimLe.measureReal_consistentSet_error_gt_le_sum_choose {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {𝒟 : Set (Set α)} {d n : ℕ}
    (hn : 1 ≤ n) (hvc : HasVCDimLe 𝒟 d) {G : (Fin n → α) → Set α} (hG_mem : ∀ S, G S ∈ 𝒟)
    (hG_disj : ∀ S i, S i ∉ G S) (hG_meas : MeasurableSet {p : (Fin n → α) × α | p.2 ∈ G p.1})
    {ε : ℝ} (hε : 4 ≤ (n : ℝ) * ε) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α | ε < P.real (G S)} ≤
      2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
  have hP_meas : Measurable fun S : Fin n → α ↦ P.real (G S) :=
    (measurable_measure_prodMk_left hG_meas).ennreal_toReal
  exact measureReal_consistentSet_event_le_sum_choose P hn hvc
    (measurableSet_lt measurable_const hP_meas) (fun S _ ↦ hG_mem S) (fun S _ ↦ hG_disj S)
    hG_meas hε fun _ hS ↦ hS

private lemma blumer_eps_ge_four {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 * n)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    4 ≤ (n : ℝ) *
      (2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n) := by
  have hn_pos : 1 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hlog1 : 1 ≤ Real.logb 2 (2 * Real.exp 1 * n / d) := by
    calc (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one one_lt_two).symm
      _ ≤ Real.logb 2 (2 * Real.exp 1 * n / d) := by
          refine Real.logb_le_logb_of_le one_lt_two two_pos ?_
          have hratio : (1 : ℝ) ≤ (2 * n : ℝ) / d :=
            (one_le_div hd_pos).mpr (by exact_mod_cast hdn)
          calc (2 : ℝ) ≤ Real.exp 1 := Real.exp_one_gt_two.le
            _ = Real.exp 1 * 1 := (mul_one _).symm
            _ ≤ Real.exp 1 * ((2 * n : ℝ) / d) :=
              mul_le_mul_of_nonneg_left hratio (Real.exp_pos 1).le
            _ = 2 * Real.exp 1 * n / d := by ring
  have h2δ : (4 : ℝ) ≤ 2 / δ := (le_div_iff₀ hδ0).mpr (by linarith)
  have hlog2 : 2 ≤ Real.logb 2 (2 / δ) :=
    logb_two_four.symm.trans_le (Real.logb_le_logb_of_le one_lt_two (by norm_num) h2δ)
  rw [mul_div_assoc', mul_div_cancel_left₀ _ hn_ne]
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith

private lemma blumer_rhs_eq_delta {d n : ℕ} (hd : 1 ≤ d) (hdn : d ≤ 2 * n)
    {δ : ℝ} (hδ0 : 0 < δ) :
    2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) *
          (2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n) / 2) ≤
      δ := by
  have hn_pos : 1 ≤ n := by omega
  have hn_ne : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn_pos).ne'
  have hbase_pos : 0 < 2 * Real.exp 1 * n / d := by positivity
  have hsum_le : ∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ) ≤
      (2 * Real.exp 1 * n / d) ^ d := by
    simpa [Nat.cast_mul, mul_assoc, mul_left_comm] using
      sum_choose_le_exp_mul_div_pow (n := 2 * n) hd hdn
  have hpow_eq : (2 * Real.exp 1 * n / d) ^ d =
      (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d)) := by
    calc (2 * Real.exp 1 * n / d) ^ d
        = ((2 : ℝ) ^ Real.logb 2 (2 * Real.exp 1 * n / d)) ^ d := by
          rw [Real.rpow_logb two_pos one_lt_two.ne' hbase_pos]
      _ = (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le, mul_comm]
  have hexp_eq : -(n : ℝ) *
      (2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n) / 2 =
      -((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d)) + (-Real.logb 2 (2 / δ)) := by
    field_simp [hn_ne]; ring
  calc 2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) *
          (2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n) / 2)
      ≤ 2 * (2 * Real.exp 1 * n / d) ^ d *
          (2 : ℝ) ^ (-((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d)) +
            (-Real.logb 2 (2 / δ))) := by
        rw [← hexp_eq]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hsum_le zero_le_two) (by positivity)
    _ = 2 * ((2 : ℝ) ^ ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d)) *
          (2 : ℝ) ^ (-((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d)))) *
          (2 : ℝ) ^ (-Real.logb 2 (2 / δ)) := by
        rw [hpow_eq, Real.rpow_add two_pos]; ring
    _ = 2 * (2 : ℝ) ^ (-Real.logb 2 (2 / δ)) := by
        rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero, mul_one]
    _ = 2 * (2 / δ)⁻¹ := by
        rw [Real.rpow_neg two_pos.le, Real.rpow_logb two_pos one_lt_two.ne' (div_pos two_pos hδ0)]
    _ = δ := by field_simp [hδ0.ne']

private lemma truncLog_bound_of_sum_choose_and_blumer {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {d n : ℕ} (hn : 1 ≤ n)
    {δ : ℝ} (hδ0 : 0 < δ) {bad : ℝ → Set (Fin n → α)}
    (hbad_mono : ∀ {ε₁ ε₂ : ℝ}, ε₁ ≤ ε₂ → bad ε₂ ⊆ bad ε₁)
    (hbad_gt_one : ∀ {ε : ℝ}, 1 < ε → bad ε = ∅)
    (hsum : ∀ {ε : ℝ}, 4 ≤ (n : ℝ) * ε →
      (Measure.pi fun _ : Fin n ↦ P).real (bad ε) ≤
        2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
          (2 : ℝ) ^ (-(n : ℝ) * ε / 2))
    (hblumer : 1 ≤ d → d ≤ 2 * n →
      (Measure.pi fun _ : Fin n ↦ P).real (bad
        (2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) +
          Real.logb 2 (2 / δ)) / n)) ≤ δ) :
    (Measure.pi fun _ : Fin n ↦ P).real (bad
      (4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n)
        (truncLog (2 / δ) / n))) ≤ δ := by
  let ε : ℝ := 4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n)
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h1 : truncLog (2 / δ) / n ≤ ε / 4 := by
      dsimp [ε]
      linarith [le_max_right (((0 : ℕ) : ℝ) * truncLog (2 * Real.exp 1 * n / ((0 : ℕ) : ℝ)) / n)
        (truncLog (2 / δ) / n)]
    have h2 : truncLog (2 / δ) ≤ (n : ℝ) * ε / 4 := by
      rw [div_le_div_iff₀ hn_pos (by norm_num)] at h1; linarith
    have h3 : 2 ≤ truncLog (2 / δ) := two_le_truncLog (2 / δ)
    have hbound := hsum (ε := ε) (by linarith)
    simp only [zero_add, Finset.range_one, Finset.sum_singleton, Nat.choose_zero_right,
      Nat.cast_one, mul_one] at hbound
    have hexp_ge : Real.logb 2 (2 / δ) ≤ (n : ℝ) * ε / 2 := by
      linarith [logb_two_le_truncLog (2 / δ)]
    refine hbound.trans ?_
    calc 2 * (2 : ℝ) ^ (-(n : ℝ) * ε / 2)
        ≤ 2 * (2 : ℝ) ^ (-Real.logb 2 (2 / δ)) :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)) zero_le_two
      _ = 2 * (2 / δ)⁻¹ := by
          rw [Real.rpow_neg two_pos.le,
            Real.rpow_logb two_pos one_lt_two.ne' (div_pos two_pos hδ0)]
      _ = δ := by field_simp [hδ0.ne']
  · rcases le_or_gt d (2 * n) with hdn | hgt
    · have hle_blumer :
          2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n ≤ ε := by
        have h1 : (d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) / n ≤
            (d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left (logb_two_le_truncLog _) (Nat.cast_nonneg d)) hn_pos.le
        have h2 : Real.logb 2 (2 / δ) / n ≤ truncLog (2 / δ) / n :=
          div_le_div_of_nonneg_right (logb_two_le_truncLog _) hn_pos.le
        have hm1 := h1.trans (le_max_left ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n)
          (truncLog (2 / δ) / n))
        have hm2 := h2.trans (le_max_right ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n)
          (truncLog (2 / δ) / n))
        calc 2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n
            = 2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) / n +
                Real.logb 2 (2 / δ) / n) := by ring
          _ ≤ 2 * (max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n)
                (truncLog (2 / δ) / n) +
              max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n)
                (truncLog (2 / δ) / n)) := by linarith
          _ = ε := by dsimp [ε]; ring
      exact (measureReal_mono (hbad_mono hle_blumer)).trans (hblumer hd hdn)
    · have hd_gt : 2 * (n : ℝ) < d := by exact_mod_cast hgt
      have h1 : 1 < (d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n := by
        rw [lt_div_iff₀ hn_pos, one_mul]
        nlinarith [two_le_truncLog (2 * Real.exp 1 * n / d)]
      have hε_gt : 1 < ε := by
        dsimp [ε]
        linarith [h1.trans_le (le_max_left ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n)
          (truncLog (2 / δ) / n))]
      rw [hbad_gt_one hε_gt, measureReal_empty]
      exact hδ0.le

/-- **Blumer–Ehrenfeucht–Haussler–Warmuth (1989) Realizable VC Bound (`logb 2` form)**:
for any set family $\mathcal{D}$ with `HasVCDimLe 𝒟 d`, $1 \le d \le 2 n$, $\delta \in (0, 1/2]$,
and any measurable consistent selector $G(S) \in \mathcal{D}$ disjoint from $S$,
$$P^{\otimes n}\!\left(\left\{S : P(G(S)) > \frac{2}{n}\left(d \log_2\frac{2 e n}{d} +
  \log_2\frac{2}{\delta}\right)\right\}\right) \le \delta.$$ -/
theorem HasVCDimLe.measureReal_consistentSet_error_gt_blumer {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒟 : Set (Set α)} {d n : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ 2 * n) (hvc : HasVCDimLe 𝒟 d) {G : (Fin n → α) → Set α}
    (hG_mem : ∀ S, G S ∈ 𝒟) (hG_disj : ∀ S i, S i ∉ G S)
    (hG_meas : MeasurableSet {p : (Fin n → α) × α | p.2 ∈ G p.1})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α |
      2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n <
        P.real (G S)} ≤ δ :=
  (hvc.measureReal_consistentSet_error_gt_le_sum_choose P (by omega) hG_mem hG_disj hG_meas
    (blumer_eps_ge_four hd hdn hδ0 hδ1)).trans (blumer_rhs_eq_delta hd hdn hδ0)

/-- **Blumer–Ehrenfeucht–Haussler–Warmuth (1989) Realizable VC Bound (`truncLog` form)**:
valid for **all** $d \in \mathbb{N}$ (including $d = 0$ and $d > 2 n$) and $n \ge 1$,
$$P^{\otimes n}\!\left(\left\{S : P(G(S)) >
  4 \max\!\left(\frac{d\,\mathrm{truncLog}(2 e n / d)}{n},\,
  \frac{\mathrm{truncLog}(2 / \delta)}{n}\right)\right\}\right) \le \delta.$$ -/
theorem HasVCDimLe.measureReal_consistentSet_error_gt_truncLog {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒟 : Set (Set α)} {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe 𝒟 d) {G : (Fin n → α) → Set α} (hG_mem : ∀ S, G S ∈ 𝒟)
    (hG_disj : ∀ S i, S i ∉ G S) (hG_meas : MeasurableSet {p : (Fin n → α) × α | p.2 ∈ G p.1})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α |
      4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n) <
        P.real (G S)} ≤ δ :=
  truncLog_bound_of_sum_choose_and_blumer P hn hδ0
    (bad := fun ε ↦ {S : Fin n → α | ε < P.real (G S)})
    (fun hle _ hS ↦ lt_of_le_of_lt hle hS)
    (fun hgt ↦ Set.eq_empty_iff_forall_notMem.mpr fun S (hS : _ < P.real (G S)) ↦ by
      have hle1 : P.real (G S) ≤ 1 :=
        (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith)
    (fun hε ↦ hvc.measureReal_consistentSet_error_gt_le_sum_choose P hn hG_mem hG_disj hG_meas hε)
    (fun hd hdn ↦ hvc.measureReal_consistentSet_error_gt_blumer P hd hdn hG_mem hG_disj hG_meas
      hδ0 hδ1)

/-- **Countable-class Master Blumer Bound**: uniform supremum over all consistent sets $D \in
\mathcal{C}$ for a countable measurable VC class $\mathcal{C}$ via a natural-number measurable
selector. -/
theorem HasVCDimLe.measureReal_exists_consistent_error_gt_le_sum_choose {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ}
    (hn : 1 ≤ n) (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {ε : ℝ} (hε : 4 ≤ (n : ℝ) * ε) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {S : Fin n → α | ∃ D ∈ 𝒞, (∀ i, S i ∉ D) ∧ ε < P.real D} ≤
      2 * (∑ k ∈ Finset.range (d + 1), ((2 * n).choose k : ℝ)) *
        (2 : ℝ) ^ (-(n : ℝ) * ε / 2) := by
  classical
  rcases 𝒞.eq_empty_or_nonempty with rfl | hne
  · simp only [Set.mem_empty_iff_false, false_and, exists_false, Set.ofPred_false,
      measureReal_empty]
    positivity
  · obtain ⟨seq, rfl⟩ := hcount.exists_eq_range hne
    let Ek : ℕ → Set (Fin n → α) := fun k ↦
      {S : Fin n → α | (∀ i, S i ∉ seq k) ∧ ε < P.real (seq k)}
    have hEk_meas : ∀ k, MeasurableSet (Ek k) := fun k ↦ by
      by_cases hk : ε < P.real (seq k)
      · have heq : Ek k = ⋂ i : Fin n, (fun S : Fin n → α ↦ S i) ⁻¹' (seq k)ᶜ := by
          ext S; simp [Ek, hk]
        rw [heq]
        exact MeasurableSet.iInter fun i ↦
          (hmeas (seq k) (Set.mem_range_self k)).compl.preimage (measurable_pi_apply i)
      · have heq : Ek k = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ h ↦ hk h.2
        rw [heq]; exact MeasurableSet.empty
    let E : Set (Fin n → α) := ⋃ k : ℕ, Ek k
    have hE_meas : MeasurableSet E := MeasurableSet.iUnion hEk_meas
    have hE_eq : {S : Fin n → α | ∃ D ∈ Set.range seq, (∀ i, S i ∉ D) ∧ ε < P.real D} = E := by
      ext S; simp [E, Ek]
    let G : (Fin n → α) → Set α := fun S ↦
      if h : ∃ k : ℕ, S ∈ Ek k then seq (Nat.find h) else seq 0
    have hG_meas : MeasurableSet {p : (Fin n → α) × α | p.2 ∈ G p.1} := by
      have heq : {p : (Fin n → α) × α | p.2 ∈ G p.1} =
          (⋃ k : ℕ, (Ek k \ ⋃ j ∈ Finset.range k, Ek j) ×ˢ seq k) ∪ (Eᶜ ×ˢ seq 0) := by
        ext ⟨S, x⟩
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_iUnion, Set.mem_prod,
          Set.mem_sdiff, Finset.mem_range, not_exists, Set.mem_compl_iff]
        by_cases h : ∃ k : ℕ, S ∈ Ek k
        · have hS_E : S ∈ E := Set.mem_iUnion.mpr h
          simp only [G, h, hS_E, not_true_eq_false, false_and, or_false]
          refine ⟨fun hx ↦ ⟨Nat.find h, ⟨Nat.find_spec h, fun j hj ↦ Nat.find_min h hj⟩, hx⟩,
            fun ⟨k, ⟨hkS, hmin⟩, hx⟩ ↦ ?_⟩
          have hk_eq : k = Nat.find h := le_antisymm
            (by by_contra hlt; exact hmin (Nat.find h) (not_le.mp hlt) (Nat.find_spec h))
            (Nat.find_min' h hkS)
          subst hk_eq
          exact hx
        · have hS_notE : S ∉ E := fun hE ↦ h (Set.mem_iUnion.mp hE)
          simp only [G, h, not_false_eq_true, ↓reduceDIte, hS_notE, true_and]
          exact ⟨fun hx ↦ Or.inr hx, fun h_or ↦ h_or.elim
            (fun ⟨k, ⟨hkS, _⟩, _⟩ ↦ (h ⟨k, hkS⟩).elim) id⟩
      rw [heq]
      refine MeasurableSet.union (MeasurableSet.iUnion fun k ↦ ?_)
        (hE_meas.compl.prod (hmeas (seq 0) (Set.mem_range_self 0)))
      refine ((hEk_meas k).diff ?_).prod (hmeas (seq k) (Set.mem_range_self k))
      exact MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hEk_meas j
    rw [hE_eq]
    refine measureReal_consistentSet_event_le_sum_choose P hn hvc hE_meas ?_ ?_ hG_meas hε ?_
    · intro S hS; have h : ∃ k, S ∈ Ek k := Set.mem_iUnion.mp hS
      simp only [G, h, ↓reduceDIte]; exact Set.mem_range_self _
    · intro S hS; have h : ∃ k, S ∈ Ek k := Set.mem_iUnion.mp hS
      simp only [G, h, ↓reduceDIte]; exact (Nat.find_spec h).1
    · intro S hS; have h : ∃ k, S ∈ Ek k := Set.mem_iUnion.mp hS
      simp only [G, h, ↓reduceDIte]; exact (Nat.find_spec h).2

/-- **Countable-class Blumer Realizable VC Bound (`logb 2` form)**:
for a countable measurable family $\mathcal{C}$ with `HasVCDimLe 𝒞 d` and $1 \le d \le 2 n$,
$$P^{\otimes n}\!\left(\left\{S : \exists D \in \mathcal{C},\; S \cap D = \emptyset \land
  P(D) > \frac{2}{n}\left(d \log_2\frac{2 e n}{d} +
  \log_2\frac{2}{\delta}\right)\right\}\right) \le \delta.$$ -/
theorem HasVCDimLe.measureReal_exists_consistent_error_gt_blumer {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ 2 * n) (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable)
    (hmeas : ∀ C ∈ 𝒞, MeasurableSet C) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α | ∃ D ∈ 𝒞, (∀ i, S i ∉ D) ∧
      2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n <
        P.real D} ≤ δ :=
  (hvc.measureReal_exists_consistent_error_gt_le_sum_choose P (by omega) hcount hmeas
    (blumer_eps_ge_four hd hdn hδ0 hδ1)).trans (blumer_rhs_eq_delta hd hdn hδ0)

/-- **Countable-class Blumer Realizable VC Bound (`truncLog` form)**: valid for **all**
$d \in \mathbb{N}$ and $n \ge 1$. -/
theorem HasVCDimLe.measureReal_exists_consistent_error_gt_truncLog {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe 𝒞 d) (hcount : 𝒞.Countable) (hmeas : ∀ C ∈ 𝒞, MeasurableSet C)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α | ∃ D ∈ 𝒞, (∀ i, S i ∉ D) ∧
      4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n) <
        P.real D} ≤ δ :=
  truncLog_bound_of_sum_choose_and_blumer P hn hδ0
    (bad := fun ε ↦ {S : Fin n → α | ∃ D ∈ 𝒞, (∀ i, S i ∉ D) ∧ ε < P.real D})
    (fun hle _ ⟨D, hD, hdisj, hgt⟩ ↦ ⟨D, hD, hdisj, lt_of_le_of_lt hle hgt⟩)
    (fun hgt ↦ Set.eq_empty_iff_forall_notMem.mpr fun S ⟨D, _, _, herr⟩ ↦ by
      have hle1 : P.real D ≤ 1 := (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ
      linarith)
    (fun hε ↦ hvc.measureReal_exists_consistent_error_gt_le_sum_choose P hn hcount hmeas hε)
    (fun hd hdn ↦ hvc.measureReal_exists_consistent_error_gt_blumer P hd hdn hcount hmeas
      hδ0 hδ1)

private lemma concept_symmDiff_measurable {α : Type*} [MeasurableSpace α] {n : ℕ}
    {C₀ : Set α} (hC₀_meas : MeasurableSet C₀) {H : (Fin n → α) → Set α}
    (hH_meas : MeasurableSet {p : (Fin n → α) × α | p.2 ∈ H p.1}) :
    MeasurableSet {p : (Fin n → α) × α | p.2 ∈ symmDiff (H p.1) C₀} := by
  have heq : {p : (Fin n → α) × α | p.2 ∈ symmDiff (H p.1) C₀} =
      symmDiff {p : (Fin n → α) × α | p.2 ∈ H p.1} (Set.univ ×ˢ C₀) := by
    ext ⟨S, x⟩; simp [Set.mem_symmDiff]
  rw [heq]
  exact hH_meas.symmDiff (MeasurableSet.univ.prod hC₀_meas)

private lemma concept_symmDiff_disj {α : Type*} {n : ℕ} {C₀ : Set α}
    {H : (Fin n → α) → Set α} (hH_cons : ∀ S i, S i ∈ H S ↔ S i ∈ C₀)
    (S : Fin n → α) (i : Fin n) : S i ∉ symmDiff (H S) C₀ := by
  intro hmem
  rw [Set.mem_symmDiff] at hmem
  rcases hmem with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h2 ((hH_cons S i).mp h1)
  · exact h2 ((hH_cons S i).mpr h1)

/-- **Realizable Concept-Learning Blumer Bound (`logb 2` form)**:
given a concept class $\mathcal{C}$ with `HasVCDimLe 𝒞 d` ($1 \le d \le 2 n$), a measurable target
concept $C_0$, and a measurable consistent learner $H(S) \in \mathcal{C}$ agreeing with $C_0$ on
$S_0, \dots, S_{n-1}$, the generalization error $P(H(S) \triangle C_0)$ obeys the Blumer bound. -/
theorem HasVCDimLe.measureReal_consistentConcept_error_gt_blumer {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ} (hd : 1 ≤ d)
    (hdn : d ≤ 2 * n) (hvc : HasVCDimLe 𝒞 d) {C₀ : Set α} (hC₀_meas : MeasurableSet C₀)
    {H : (Fin n → α) → Set α} (hH_mem : ∀ S, H S ∈ 𝒞)
    (hH_cons : ∀ S i, S i ∈ H S ↔ S i ∈ C₀)
    (hH_meas : MeasurableSet {p : (Fin n → α) × α | p.2 ∈ H p.1})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α |
      2 * ((d : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / d) + Real.logb 2 (2 / δ)) / n <
        P.real (symmDiff (H S) C₀)} ≤ δ :=
  (hasVCDimLe_symmDiff (C₀ := C₀) hvc).measureReal_consistentSet_error_gt_blumer P hd hdn
    (fun S ↦ ⟨H S, hH_mem S, rfl⟩) (concept_symmDiff_disj hH_cons)
    (concept_symmDiff_measurable hC₀_meas hH_meas) hδ0 hδ1

/-- **Realizable Concept-Learning Blumer Bound (`truncLog` form)**: valid for **all**
$d \in \mathbb{N}$ and $n \ge 1$. -/
theorem HasVCDimLe.measureReal_consistentConcept_error_gt_truncLog {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] {𝒞 : Set (Set α)} {d n : ℕ} (hn : 1 ≤ n)
    (hvc : HasVCDimLe 𝒞 d) {C₀ : Set α} (hC₀_meas : MeasurableSet C₀)
    {H : (Fin n → α) → Set α} (hH_mem : ∀ S, H S ∈ 𝒞)
    (hH_cons : ∀ S i, S i ∈ H S ↔ S i ∈ C₀)
    (hH_meas : MeasurableSet {p : (Fin n → α) × α | p.2 ∈ H p.1})
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2) :
    (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → α |
      4 * max ((d : ℝ) * truncLog (2 * Real.exp 1 * n / d) / n) (truncLog (2 / δ) / n) <
        P.real (symmDiff (H S) C₀)} ≤ δ :=
  (hasVCDimLe_symmDiff (C₀ := C₀) hvc).measureReal_consistentSet_error_gt_truncLog P hn
    (fun S ↦ ⟨H S, hH_mem S, rfl⟩) (concept_symmDiff_disj hH_cons)
    (concept_symmDiff_measurable hC₀_meas hH_meas) hδ0 hδ1

end RealizableVCBounds

/-! ### 4. Nontrivial Separation and Sharpness Witnesses -/

section Witnesses

private lemma not_hasVCDimLe_univ_real (d : ℕ) : ¬ HasVCDimLe (Set.univ : Set (Set ℝ)) d := by
  let S : Finset ℝ := (Finset.range (d + 1)).map ⟨Nat.cast, Nat.cast_injective⟩
  have hcard : S.card = d + 1 := by simp [S]
  exact fun h ↦ h S hcard (shattersSet_univ (S : Set ℝ))

/-- `[Nontrivial]` separation and non-vacuity witness for realizable VC generalization on
`([0, 1], volume.restrict [0, 1])`:
1. `closedLeftHalfRays` has exact VC dimension $1$ (`¬ HasVCDimLe _ 0` and `HasVCDimLe _ 1`), and
   for every sample size $n \ge 1$ and confidence $\delta \in (0, 1/2]$ admits a measurable
   consistent ERM learner $H$ for target $C_0 = (-\infty, 1/2]$ obeying the Blumer PAC bound
   $\le \delta$, while at $n = 1$ incurring generalization error $\ge 1/4$ with probability
   $1/4 > 0$;
2. Conversely, `Set.univ : Set (Set ℝ)` fails `HasVCDimLe _ d` for every $d$, and for every
   $n \ge 1$ admits a measurable consistent selector $G$ with generalization error $P(G(S)) = 1$
   almost surely (probability $1 > 1/2$ for every $\varepsilon < 1$). -/
theorem exists_nontrivial_realizableVC_witness :
    Nontrivial ℝ ∧
      let P : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
      IsProbabilityMeasure P ∧
      (¬ HasVCDimLe closedLeftHalfRays 0 ∧ HasVCDimLe closedLeftHalfRays 1) ∧
      (∀ (n : ℕ), 1 ≤ n → ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 2 →
        ∃ H : (Fin n → ℝ) → Set ℝ,
          (∀ S, H S ∈ closedLeftHalfRays) ∧
          (∀ S i, S i ∈ H S ↔ S i ∈ Set.Iic (1 / 2 : ℝ)) ∧
          MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 ∈ H p.1} ∧
          (Measure.pi fun _ : Fin n ↦ P).real {S : Fin n → ℝ |
            2 * ((1 : ℝ) * Real.logb 2 (2 * Real.exp 1 * n / 1) + Real.logb 2 (2 / δ)) / n <
              P.real (symmDiff (H S) (Set.Iic (1 / 2 : ℝ)))} ≤ δ) ∧
      (∃ H₁ : (Fin 1 → ℝ) → Set ℝ,
        (∀ S, H₁ S ∈ closedLeftHalfRays) ∧
        (∀ S i, S i ∈ H₁ S ↔ S i ∈ Set.Iic (1 / 2 : ℝ)) ∧
        0 < (Measure.pi fun _ : Fin 1 ↦ P).real {S : Fin 1 → ℝ |
          1 / 4 ≤ P.real (symmDiff (H₁ S) (Set.Iic (1 / 2 : ℝ)))}) ∧
      (∃ 𝒟 : Set (Set ℝ), (∀ d, ¬ HasVCDimLe 𝒟 d) ∧
        ∀ (n : ℕ), 1 ≤ n → ∃ G : (Fin n → ℝ) → Set ℝ,
          (∀ S, G S ∈ 𝒟) ∧ (∀ S i, S i ∉ G S) ∧
          MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 ∈ G p.1} ∧
          ∀ {ε : ℝ}, ε < 1 → (Measure.pi fun _ : Fin n ↦ P).real {S | ε < P.real (G S)} = 1) := by
  have hP : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; simp⟩
  refine ⟨inferInstance, hP,
    ⟨not_hasVCDimLe_closedLeftHalfRays_zero, hasVCDimLe_closedLeftHalfRays_one⟩, ?_, ?_, ?_⟩
  · intro n hn δ hδ0 hδ1
    let idx0 : Fin n := ⟨0, hn⟩
    let m : (Fin n → ℝ) → ℝ := fun S ↦
      Finset.univ.sup' ⟨idx0, Finset.mem_univ idx0⟩ fun i ↦ if S i ≤ 1 / 2 then S i else 0
    let H : (Fin n → ℝ) → Set ℝ := fun S ↦ Set.Iic (m S)
    have hm_le : ∀ S, m S ≤ 1 / 2 := fun S ↦
      (Finset.sup'_le_iff _ _).mpr fun i _ ↦ by split_ifs with h <;> linarith
    have hm_cons : ∀ S i, S i ∈ H S ↔ S i ∈ Set.Iic (1 / 2 : ℝ) := fun S i ↦ by
      simp only [H, Set.mem_Iic]
      refine ⟨fun hle ↦ hle.trans (hm_le S), fun hi ↦ ?_⟩
      have hle := Finset.le_sup' (fun j ↦ if S j ≤ 1 / 2 then S j else 0) (Finset.mem_univ i)
      have hite : S i = if S i ≤ 1 / 2 then S i else 0 :=
        (ite_eq_left_iff.mpr fun h ↦ absurd hi h).symm
      exact hite ▸ hle
    have hm_meas : Measurable m := by
      refine measurable_of_Iic fun r ↦ ?_
      have heq : m ⁻¹' Set.Iic r =
          ⋂ i : Fin n, {S : Fin n → ℝ | (if S i ≤ 1 / 2 then S i else 0) ≤ r} := by
        ext S
        simp only [m, Set.mem_preimage, Set.mem_Iic, Set.mem_iInter, Set.mem_ofPred_eq]
        exact (Finset.sup'_le_iff (s := Finset.univ) (H := ⟨idx0, Finset.mem_univ idx0⟩)
          (f := fun j ↦ if S j ≤ 1 / 2 then S j else 0)).trans (by simp)
      rw [heq]
      refine MeasurableSet.iInter fun i ↦ measurableSet_le ?_ measurable_const
      exact Measurable.ite (measurableSet_le (measurable_pi_apply i) measurable_const)
        (measurable_pi_apply i) measurable_const
    have hH_meas : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 ∈ H p.1} :=
      measurableSet_le measurable_snd (hm_meas.comp measurable_fst)
    have hbound := hasVCDimLe_closedLeftHalfRays_one.measureReal_consistentConcept_error_gt_blumer
      (volume.restrict (Set.Icc (0 : ℝ) 1)) le_rfl (by omega : 1 ≤ 2 * n) measurableSet_Iic
      (fun S ↦ ⟨m S, rfl⟩) hm_cons hH_meas hδ0 hδ1
    refine ⟨H, (fun S ↦ ⟨m S, rfl⟩), hm_cons, hH_meas, ?_⟩
    dsimp only [H]
    convert hbound using 2
    norm_num
  · let m₁ : (Fin 1 → ℝ) → ℝ := fun S ↦ if S 0 ≤ 1 / 2 then S 0 else 0
    let H₁ : (Fin 1 → ℝ) → Set ℝ := fun S ↦ Set.Iic (m₁ S)
    have hm1_cons : ∀ S i, S i ∈ H₁ S ↔ S i ∈ Set.Iic (1 / 2 : ℝ) := fun S i ↦ by
      have hi : i = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt))
      subst hi
      simp only [H₁, m₁, Set.mem_Iic]
      split_ifs with h
      · exact ⟨fun _ ↦ h, fun _ ↦ le_rfl⟩
      · exact ⟨fun h0 ↦ absurd (h0.trans (by norm_num)) h, fun h0 ↦ absurd h0 h⟩
    refine ⟨H₁, (fun S ↦ ⟨m₁ S, rfl⟩), hm1_cons, ?_⟩
    have hsub : {S : Fin 1 → ℝ | S 0 ∈ Set.Icc (0 : ℝ) (1 / 4)} ⊆
        {S : Fin 1 → ℝ | 1 / 4 ≤ (volume.restrict (Set.Icc (0 : ℝ) 1)).real
          (symmDiff (H₁ S) (Set.Iic (1 / 2 : ℝ)))} := by
      intro S (hS : S 0 ∈ Set.Icc (0 : ℝ) (1 / 4))
      have hmS : m₁ S = S 0 := ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hS.2]) h
      have hsymm : symmDiff (H₁ S) (Set.Iic (1 / 2 : ℝ)) = Set.Ioc (S 0) (1 / 2) := by
        ext x
        simp only [H₁, hmS, Set.mem_symmDiff, Set.mem_Iic, Set.mem_Ioc]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact absurd (h1.trans hS.2 |>.trans (by norm_num)) h2
          · exact ⟨not_le.mp h2, h1⟩
        · rintro ⟨h1, h2⟩
          exact Or.inr ⟨h2, not_le.mpr h1⟩
      have hIoc_sub : Set.Ioc (S 0) (1 / 2) ⊆ Set.Icc (0 : ℝ) 1 := fun x hx ↦
        ⟨by linarith [hS.1, hx.1], by linarith [hx.2]⟩
      have hP_err : (volume.restrict (Set.Icc (0 : ℝ) 1)).real
          (symmDiff (H₁ S) (Set.Iic (1 / 2 : ℝ))) = 1 / 2 - S 0 := by
        rw [hsymm, measureReal_def, Measure.restrict_apply measurableSet_Ioc,
          Set.inter_eq_left.mpr hIoc_sub, Real.volume_Ioc,
          ENNReal.toReal_ofReal (by linarith [hS.2])]
      rw [Set.mem_ofPred_eq, hP_err]
      linarith [hS.2]
    have hpi_val : (Measure.pi fun _ : Fin 1 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)).real
        {S : Fin 1 → ℝ | S 0 ∈ Set.Icc (0 : ℝ) (1 / 4)} = 1 / 4 := by
      have mp := measurePreserving_eval (fun _ : Fin 1 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) 0
      rw [show {S : Fin 1 → ℝ | S 0 ∈ Set.Icc (0 : ℝ) (1 / 4)} =
          (fun S : Fin 1 → ℝ ↦ S 0) ⁻¹' Set.Icc (0 : ℝ) (1 / 4) from rfl,
        measureReal_def, mp.measure_preimage measurableSet_Icc.nullMeasurableSet,
        Measure.restrict_apply measurableSet_Icc,
        Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right (by norm_num)),
        Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
      norm_num
    have hmono := measureReal_mono
      (μ := Measure.pi fun _ : Fin 1 ↦ volume.restrict (Set.Icc (0 : ℝ) 1)) hsub
    linarith
  · refine ⟨Set.univ, not_hasVCDimLe_univ_real, fun n _ ↦ ?_⟩
    let G : (Fin n → ℝ) → Set ℝ := fun S ↦ Set.Icc (0 : ℝ) 1 \ Set.range S
    have hG_meas : MeasurableSet {p : (Fin n → ℝ) × ℝ | p.2 ∈ G p.1} := by
      have heq : {p : (Fin n → ℝ) × ℝ | p.2 ∈ G p.1} =
          {p : (Fin n → ℝ) × ℝ | p.2 ∈ Set.Icc (0 : ℝ) 1} ∩
            (⋃ i : Fin n, {p : (Fin n → ℝ) × ℝ | p.2 = p.1 i})ᶜ := by
        ext ⟨S, x⟩; simp [G, Set.mem_range, eq_comm]
      rw [heq]
      refine (measurableSet_Icc.preimage measurable_snd).inter (MeasurableSet.compl ?_)
      exact MeasurableSet.iUnion fun i ↦
        measurableSet_eq_fun measurable_snd ((measurable_pi_apply i).comp measurable_fst)
    refine ⟨G, (fun _ ↦ Set.mem_univ _), (fun S i hmem ↦ hmem.2 ⟨i, rfl⟩), hG_meas, ?_⟩
    intro ε hε
    have hPG : ∀ S : Fin n → ℝ, (volume.restrict (Set.Icc (0 : ℝ) 1)).real (G S) = 1 := fun S ↦ by
      have hrange_null : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.range S) = 0 :=
        (Set.finite_range S).measure_zero _
      have huniv : (volume.restrict (Set.Icc (0 : ℝ) 1)) (Set.Icc (0 : ℝ) 1) = 1 := by
        rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]; simp
      have hdiff : (volume.restrict (Set.Icc (0 : ℝ) 1)) (G S) = 1 := by
        rw [show G S = Set.Icc (0 : ℝ) 1 \ Set.range S from rfl,
          measure_sdiff_null hrange_null, huniv]
      rw [measureReal_def, hdiff, ENNReal.toReal_one]
    have heq_univ : {S : Fin n → ℝ | ε < (volume.restrict (Set.Icc (0 : ℝ) 1)).real (G S)} =
        Set.univ := by
      ext S
      rw [Set.mem_ofPred_eq, hPG S]
      exact iff_of_true hε trivial
    rw [heq_univ, probReal_univ]

end Witnesses

end ProbabilityTheory

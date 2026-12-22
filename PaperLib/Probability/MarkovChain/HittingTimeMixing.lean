module

public import PaperLib.Probability.MarkovChain.DirichletComparison

import PaperLib.Probability.MarkovChain.CesaroHittingMixing
import PaperLib.Probability.MarkovChain.DobrushinSubmultiplicativity
import PaperLib.Probability.MarkovChain.HarmonicHittingTime
import PaperLib.Probability.MarkovChain.LazySpectralMaximal

/-!
# Large-Set Hitting Times and Mixing-Time Equivalence

Worst-case large-set mean hitting times $\mathrm{hit}_\alpha(P)$ for finite-state Markov
chains (valued in $\mathbb{R}_{\ge 0}^\infty$), finiteness and mixing-time upper bounds,
the Peres–Sousi (2015) equivalence between $\mathrm{hit}_\alpha(P)$ and $t_{\mathrm{mix}}(1/4)$
for lazy irreducible reversible chains proved unconditionally under standard Lean axioms, and
subsingleton / non-lazy sharpness results.

## Main definitions

* `PaperLib.Probability.MarkovChain.maxHittingTime`: worst-case mean hitting time
  $\mathrm{hit}_\alpha(P) = \sup \{\mathbb{E}_x[H_A] : x \in S,\; \pi(A) \ge \alpha\}$
  valued in $\mathbb{R}_{\ge 0}^\infty$.

## Main results

* `PaperLib.Probability.MarkovChain.maxHittingTime_def`,
  `PaperLib.Probability.MarkovChain.meanSetHittingTime_le_maxHittingTime`,
  `PaperLib.Probability.MarkovChain.maxHittingTime_anti`,
  `PaperLib.Probability.MarkovChain.maxHittingTime_eq_top_of_nonpos`,
  `PaperLib.Probability.MarkovChain.maxHittingTime_ne_top_of_isIrreducible`,
  `PaperLib.Probability.MarkovChain.toReal_meanSetHittingTime_le_toReal_maxHittingTime`,
  `PaperLib.Probability.MarkovChain.maxHittingTime_le_of_maxTvDist`,
  `PaperLib.Probability.MarkovChain.toReal_maxHittingTime_le_of_maxTvDist`,
  `PaperLib.Probability.MarkovChain.maxHittingTime_le_of_isPrimitive`,
  `PaperLib.Probability.MarkovChain.toReal_maxHittingTime_le_of_isPrimitive`:
  basic monotonicity, infinity/finiteness, and mixing-time upper-bound API for
  $\mathrm{hit}_\alpha(P)$.
* `PaperLib.Probability.MarkovChain.hittingTime_mixingTime_equiv`: Peres–Sousi equivalence
  $\frac{1}{C}\,\mathrm{hit}_\alpha(P) \le t_{\mathrm{mix}}(1/4) \le C\,\mathrm{hit}_\alpha(P)$
  for $\alpha \in (0, 1/2)$ on finite irreducible lazy reversible chains, proved unconditionally
  under standard Lean axioms.
* `PaperLib.Probability.MarkovChain.exists_const_mixingTime_quarter_le_maxHittingTime`,
  `PaperLib.Probability.MarkovChain.exists_const_maxHittingTime_le_mixingTime_quarter`:
  one-sided universal-constant corollaries.
* `PaperLib.Probability.MarkovChain.maxHittingTime_eq_zero_of_subsingleton`,
  `PaperLib.Probability.MarkovChain.hittingTime_mixingTime_equiv_of_subsingleton`,
  `PaperLib.Probability.MarkovChain.exists_reducible_reversible_maxHittingTime_eq_top`,
  `PaperLib.Probability.MarkovChain.exists_nonmixing_irreducible_reversible_finite_maxHittingTime`,
  `PaperLib.Probability.MarkovChain.exists_primitive_reversible_mixingTime_gt_mul_maxHittingTime`:
  subsingleton degenerate case, infinite hitting time without irreducibility, non-mixing periodic
  chain with finite $\mathrm{hit}_{1/4}$, and nearly-periodic primitive reversible chains showing
  that $t_{\mathrm{mix}}(1/4) \le C\,\mathrm{hit}_{1/4}(P)$ fails without laziness.

## References

* Y. Peres and P. Sousi, *Mixing times are hitting times of large sets*, J. Theor. Probab. **28**
  (2015), no. 2, 488–519, Theorem 1.1.
* D. A. Levin and Y. Peres, *Markov Chains and Mixing Times*, 2nd ed., American Mathematical
  Society, 2017, ISBN 978-1-4704-2962-1, Chapter 24.
* Thomas C. Hull, Marcus Michelen, Corrine Yap, *On random locally flat-foldable origami*,
  arXiv:2502.04279 (2025) (source licensed under CC BY 4.0).
-/

namespace PaperLib.Probability.MarkovChain

public section

open Matrix ProbabilityTheory Set PaperLib.Probability
open scoped BigOperators ENNReal Matrix

/-! ### 1. Worst-case large-set hitting time and mixing-time upper bounds -/

section MaxHittingTime

/-- Worst-case mean hitting time of target sets of stationary measure at least $\alpha$:
$\mathrm{hit}_\alpha(P) =
\sup \{\mathbb{E}_x[H_A] : x \in S,\; \sum_{y \in A} \pi(y) \ge \alpha\}$
in $\mathbb{R}_{\ge 0}^\infty$. Unreachable target sets and $\alpha \le 0$ (on nonempty state
spaces, via $A = \emptyset$) yield $\top$; when $\alpha > \sum_{y \in S} \pi(y)$ the admissible
set family is empty so the supremum in $\mathbb{R}_{\ge 0}^\infty$ is $0$. -/
@[expose] noncomputable def maxHittingTime {S : Type*} [Fintype S] (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) (π : S → ℝ) (α : ℝ) : ℝ≥0∞ :=
  ⨆ (x : S) (A : Set S) (_ : α ≤ ∑ y : S, A.indicator π y), P.meanSetHittingTime hP A x

/-- Definitional equality for `PaperLib.Probability.MarkovChain.maxHittingTime`. -/
lemma maxHittingTime_def {S : Type*} [Fintype S] (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) (π : S → ℝ) (α : ℝ) :
    maxHittingTime P hP π α =
      ⨆ (x : S) (A : Set S) (_ : α ≤ ∑ y : S, A.indicator π y), P.meanSetHittingTime hP A x :=
  rfl

/-- Every target set $A$ with $\sum_{y \in A} \pi(y) \ge \alpha$ and starting state $x \in S$
satisfies $\mathbb{E}_x[H_A] \le \mathrm{hit}_\alpha(P)$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem meanSetHittingTime_le_maxHittingTime {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ} {α : ℝ}
    {A : Set S} (hA : α ≤ ∑ y : S, A.indicator π y) (x : S) :
    P.meanSetHittingTime hP A x ≤ maxHittingTime P hP π α :=
  le_iSup_of_le x (le_iSup_of_le A (le_iSup_of_le hA le_rfl))

/-- Antitonicity of `maxHittingTime` in the mass threshold $\alpha$:
if $\alpha \le \beta$, then $\mathrm{hit}_\beta(P) \le \mathrm{hit}_\alpha(P)$. -/
theorem maxHittingTime_anti {S : Type*} [Fintype S] (P : Matrix S S ℝ)
    (hP : IsStochasticMatrix P) (π : S → ℝ) {α β : ℝ} (hαβ : α ≤ β) :
    maxHittingTime P hP π β ≤ maxHittingTime P hP π α :=
  iSup₂_le fun x _ ↦ iSup_le fun hβ ↦
    meanSetHittingTime_le_maxHittingTime hP (hαβ.trans hβ) x

private lemma meanSetHittingTime_empty_eq_top {S : Type*} [Fintype S] [Nonempty S]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (x : S) :
    P.meanSetHittingTime hP ∅ x = ⊤ := by
  let m : ℝ≥0∞ := ⨅ z : S, P.meanSetHittingTime hP ∅ z
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun z : S ↦ P.meanSetHittingTime hP ∅ z)
  have hm_eq : m = P.meanSetHittingTime hP ∅ x₀ := by
    rw [← hx₀]
    refine le_antisymm ?_ ?_
    · exact Finset.le_inf' _ _ fun z _ ↦ iInf_le _ z
    · exact le_iInf fun z ↦ Finset.inf'_le _ (Finset.mem_univ z)
  have hm_le : ∀ z : S, m ≤ P.meanSetHittingTime hP ∅ z := fun z ↦ iInf_le _ z
  have hstep := meanSetHittingTime_eq_one_add_sum hP (Set.notMem_empty x₀)
  have hsum_ge : m ≤ ∑ y : S, ENNReal.ofReal (P x₀ y) * P.meanSetHittingTime hP ∅ y := by
    calc m = 1 * m := (one_mul m).symm
      _ = (∑ y : S, ENNReal.ofReal (P x₀ y)) * m := by
          have hrow : ∑ y : S, ENNReal.ofReal (P x₀ y) = 1 := by
            rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ hP.nonneg x₀ y), hP.row_sum x₀,
              ENNReal.ofReal_one]
          rw [hrow]
      _ = ∑ y : S, ENNReal.ofReal (P x₀ y) * m := Finset.sum_mul _ _ _
      _ ≤ ∑ y : S, ENNReal.ofReal (P x₀ y) * P.meanSetHittingTime hP ∅ y :=
          Finset.sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hm_le y) (by positivity)
  have hm_ge : 1 + m ≤ m := by
    calc 1 + m
        ≤ 1 + ∑ y : S, ENNReal.ofReal (P x₀ y) * P.meanSetHittingTime hP ∅ y :=
          add_le_add le_rfl hsum_ge
      _ = P.meanSetHittingTime hP ∅ x₀ := hstep.symm
      _ = m := hm_eq.symm
  have hm_top : m = ⊤ := by
    by_contra hm_ne
    have hreal : (1 + m).toReal ≤ m.toReal := ENNReal.toReal_mono hm_ne hm_ge
    rw [ENNReal.toReal_add ENNReal.one_ne_top hm_ne, ENNReal.toReal_one] at hreal
    linarith
  exact eq_top_iff.mpr (hm_top ▸ hm_le x)

/-- Whenever $S$ is nonempty and $\alpha \le 0$, the empty target set has $\pi(\emptyset) = 0
\ge \alpha$ and infinite mean hitting time, so $\mathrm{hit}_\alpha(P) = \infty$. -/
theorem maxHittingTime_eq_top_of_nonpos {S : Type*} [Fintype S] [Nonempty S]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (π : S → ℝ) {α : ℝ} (hα : α ≤ 0) :
    maxHittingTime P hP π α = ⊤ := by
  have hA : α ≤ ∑ y : S, (∅ : Set S).indicator π y := by simpa using hα
  have htop := meanSetHittingTime_le_maxHittingTime hP hA (Classical.arbitrary S)
  rw [meanSetHittingTime_empty_eq_top] at htop
  exact eq_top_iff.mpr htop

/-- On any irreducible finite-state stochastic chain with threshold $\alpha > 0$, every
admissible target set is nonempty, so $\mathrm{hit}_\alpha(P) < \infty$. -/
theorem maxHittingTime_ne_top_of_isIrreducible {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    {π : S → ℝ} {α : ℝ} (hα : 0 < α) :
    maxHittingTime P hP π α ≠ ⊤ := by
  classical
  let f : S × Finset S → ℝ≥0∞ := fun p ↦
    if α ≤ ∑ y : S, (p.2 : Set S).indicator π y then
      P.meanSetHittingTime hP (p.2 : Set S) p.1
    else 0
  have hf_ne_top : ∀ p : S × Finset S, f p ≠ ⊤ := by
    intro p
    dsimp only [f]
    split_ifs with hA
    · have hne : (p.2 : Set S).Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        rw [hempty] at hA
        simp at hA
        linarith
      exact hIrr.meanSetHittingTime_ne_top hP hne p.1
    · exact ENNReal.zero_ne_top
  have hsup_lt : Finset.univ.sup f < ⊤ :=
    (Finset.sup_lt_iff ENNReal.zero_lt_top).mpr fun p _ ↦ lt_top_iff_ne_top.mpr (hf_ne_top p)
  have hle : maxHittingTime P hP π α ≤ Finset.univ.sup f := by
    refine iSup₂_le fun x A ↦ iSup_le fun hA ↦ ?_
    let B : Finset S := Finset.univ.filter (· ∈ A)
    have hBeq : (B : Set S) = A := by
      ext y
      simp [B]
    have hle_B : P.meanSetHittingTime hP A x ≤ f (x, B) := by
      dsimp only [f]
      rw [hBeq]
      simp [hA]
    exact hle_B.trans (Finset.le_sup (Finset.mem_univ (x, B)))
  exact ne_top_of_le_ne_top hsup_lt.ne hle

/-- Whenever $\mathrm{hit}_\alpha(P) < \infty$, every target set $A$ with
$\sum_{y \in A} \pi(y) \ge \alpha$ and starting state $x \in S$ satisfies
$(\mathbb{E}_x[H_A]).\mathrm{toReal} \le (\mathrm{hit}_\alpha(P)).\mathrm{toReal}$. -/
theorem toReal_meanSetHittingTime_le_toReal_maxHittingTime {S : Type*} [Fintype S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) {π : S → ℝ} {α : ℝ}
    (hfin : maxHittingTime P hP π α ≠ ⊤)
    {A : Set S} (hA : α ≤ ∑ y : S, A.indicator π y) (x : S) :
    (P.meanSetHittingTime hP A x).toReal ≤ (maxHittingTime P hP π α).toReal :=
  ENNReal.toReal_mono hfin (meanSetHittingTime_le_maxHittingTime hP hA x)

/-- **Mixing-time upper bound on `maxHittingTime` in $\mathbb{R}_{\ge 0}^\infty$.** If $P$ is
row-stochastic with stationary distribution $\pi$, $\alpha > 0$, and $d_P(t) \le \alpha / 2$, then
$\mathrm{hit}_\alpha(P) \le \mathrm{ofReal}(2\,\max(t, 1) / \alpha)$. -/
theorem maxHittingTime_le_of_maxTvDist {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    {α : ℝ} (hα : 0 < α) {t : ℕ} (ht : P.maxTvDist π t ≤ α / 2) :
    maxHittingTime P hP π α ≤ ENNReal.ofReal (2 * ((max t 1 : ℕ) : ℝ) / α) := by
  refine iSup₂_le fun x A ↦ iSup_le fun hA ↦ ?_
  have hmem := meanSetHittingTime_le_of_maxTvDist hP hstat hπ hα hA ht x
  rw [← ENNReal.ofReal_toReal hmem.1]
  exact ENNReal.ofReal_le_ofReal hmem.2

/-- Real-valued version of `maxHittingTime_le_of_maxTvDist`: under $d_P(t) \le \alpha / 2$ with
$\alpha > 0$, $\mathrm{hit}_\alpha(P) < \infty$ and
$(\mathrm{hit}_\alpha(P)).\mathrm{toReal} \le 2\,\max(t, 1) / \alpha$. -/
theorem toReal_maxHittingTime_le_of_maxTvDist {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π)
    {α : ℝ} (hα : 0 < α) {t : ℕ} (ht : P.maxTvDist π t ≤ α / 2) :
    maxHittingTime P hP π α ≠ ⊤ ∧
      (maxHittingTime P hP π α).toReal ≤ 2 * ((max t 1 : ℕ) : ℝ) / α := by
  have hle := maxHittingTime_le_of_maxTvDist hP hstat hπ hα ht
  have hne : maxHittingTime P hP π α ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  refine ⟨hne, ?_⟩
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- **Primitive mixing-time upper bound on `maxHittingTime` in $\mathbb{R}_{\ge 0}^\infty$.**
For any primitive row-stochastic matrix $P$ with stationary probability distribution $\pi$ and
$\alpha > 0$, $\mathrm{hit}_\alpha(P) \le
\mathrm{ofReal}(2\,\max(t_{\mathrm{mix}}(\alpha / 2), 1) / \alpha)$. -/
theorem maxHittingTime_le_of_isPrimitive {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) {α : ℝ} (hα : 0 < α) :
    maxHittingTime P hP π α ≤
      ENNReal.ofReal (2 * ((max (P.mixingTime π (α / 2)) 1 : ℕ) : ℝ) / α) :=
  maxHittingTime_le_of_maxTvDist hP hstat hπ hα
    (hPrim.maxTvDist_mixingTime_le hP hstat hπ (half_pos hα))

/-- Real-valued version of `maxHittingTime_le_of_isPrimitive`: for any primitive row-stochastic
matrix $P$ with stationary probability distribution $\pi$ and $\alpha > 0$,
$\mathrm{hit}_\alpha(P) < \infty$ and
$(\mathrm{hit}_\alpha(P)).\mathrm{toReal} \le 2\,\max(t_{\mathrm{mix}}(\alpha / 2), 1) / \alpha$.
-/
theorem toReal_maxHittingTime_le_of_isPrimitive {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P) (hPrim : P.IsPrimitive)
    (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) {α : ℝ} (hα : 0 < α) :
    maxHittingTime P hP π α ≠ ⊤ ∧
      (maxHittingTime P hP π α).toReal ≤
        2 * ((max (P.mixingTime π (α / 2)) 1 : ℕ) : ℝ) / α :=
  toReal_maxHittingTime_le_of_maxTvDist hP hstat hπ hα
    (hPrim.maxTvDist_mixingTime_le hP hstat hπ (half_pos hα))

end MaxHittingTime

/-! ### 2. Peres–Sousi hitting-time and mixing-time equivalence -/

section PeresSousiPillar

private lemma isPrimitive_of_isIrreducible_of_lazy {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible)
    (hLazy : ∀ x : S, (1 / 2 : ℝ) ≤ P x x) : P.IsPrimitive := by
  rw [isPrimitive_iff_isIrreducible_and_isAperiodic]
  refine ⟨hIrr, fun x ↦ ⟨0, fun k _ ↦ ?_⟩⟩
  have hdiag : ∀ n : ℕ, (1 / 2 : ℝ) ^ n ≤ (P ^ n) x x := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ, Matrix.mul_apply]
      have hterm : (P ^ n) x x * P x x ≤ ∑ y : S, (P ^ n) x y * P y x :=
        Finset.single_le_sum
          (fun y _ ↦ mul_nonneg ((hP.pow n).nonneg x y) (hP.nonneg y x))
          (Finset.mem_univ x)
      have hmul : (1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) ≤ (P ^ n) x x * P x x :=
        mul_le_mul ih (hLazy x) (by norm_num) ((hP.pow n).nonneg x x)
      exact hmul.trans hterm
  exact lt_of_lt_of_le (by positivity) (hdiag k)

private lemma one_le_mixingTime_quarter_of_nontrivial {S : Type*} [Fintype S] [DecidableEq S]
    [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hPrim : P.IsPrimitive) (hstat : IsStationaryMeasure P π) (hπ : IsProbDist π) :
    1 ≤ P.mixingTime π (1 / 4) := by
  have : Nonempty S := hπ.nonempty
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty π
  have hx₀_le : π x₀ ≤ 1 / 2 := hx₀_min ▸ hπ.inf'_le_half
  have htv0 : (1 / 2 : ℝ) ≤ P.maxTvDist π 0 := by
    rw [maxTvDist_eq_sup']
    have hx₀_le_sup : tvDistVec ((P ^ 0) x₀) π ≤
        Finset.univ.sup' Finset.univ_nonempty (fun x : S ↦ tvDistVec ((P ^ 0) x) π) :=
      Finset.le_sup' (f := fun x : S ↦ tvDistVec ((P ^ 0) x) π) (Finset.mem_univ x₀)
    have hsum_eq : ∑ y : S, (P ^ 0) x₀ y = ∑ y : S, π y := by
      rw [hπ.sum_eq_one, pow_zero]
      simp [Matrix.one_apply]
    have habs := abs_sum_sub_le_tvDistVec hsum_eq ({x₀} : Finset S)
    simp only [Finset.sum_singleton, pow_zero, Matrix.one_apply_eq] at habs
    have h1 : (1 / 2 : ℝ) ≤ |1 - π x₀| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    exact h1.trans (habs.trans hx₀_le_sup)
  by_contra hlt
  have hzero : P.mixingTime π (1 / 4) = 0 := by omega
  have hle := hPrim.maxTvDist_mixingTime_le hP hstat hπ (by norm_num : (0 : ℝ) < 1 / 4)
  rw [hzero] at hle
  linarith

private lemma one_le_toReal_maxHittingTime_half_of_nontrivial {S : Type*} [Fintype S]
    [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (hπ : IsProbDist π) :
    1 ≤ (maxHittingTime P hP π (1 / 2)).toReal := by
  classical
  have : Nonempty S := hπ.nonempty
  obtain ⟨x₀, _, hx₀_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty π
  have hx₀_le : π x₀ ≤ 1 / 2 := hx₀_min ▸ hπ.inf'_le_half
  let A₀ : Set S := ({x₀} : Set S)ᶜ
  have hA₀_ne : A₀.Nonempty := by
    obtain ⟨y, hy⟩ := exists_ne x₀
    exact ⟨y, hy⟩
  have hA₀_mass : (1 / 2 : ℝ) ≤ ∑ y : S, A₀.indicator π y := by
    have hsum : ∑ y : S, A₀.indicator π y + π x₀ = ∑ y : S, π y := by
      have hsing : π x₀ = ∑ y : S, ({x₀} : Set S).indicator π y := by
        simp [Set.indicator]
      rw [hsing, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      by_cases hy : y = x₀ <;> simp [A₀, hy]
    linarith [hπ.sum_eq_one]
  have hharm := hIrr.isHarmonicHittingTime_toReal_meanSetHittingTime hP hA₀_ne
  have hstep := ((isHarmonicHittingTime_iff P A₀ _).mp hharm).2 x₀ (by simp [A₀])
  have hsum_nonneg : 0 ≤ ∑ y : S, P x₀ y * (P.meanSetHittingTime hP A₀ y).toReal :=
    Finset.sum_nonneg fun y _ ↦ mul_nonneg (hP.nonneg x₀ y) ENNReal.toReal_nonneg
  have h1 : (1 : ℝ) ≤ (P.meanSetHittingTime hP A₀ x₀).toReal := by linarith
  have hfin : maxHittingTime P hP π (1 / 2) ≠ ⊤ :=
    maxHittingTime_ne_top_of_isIrreducible hP hIrr (by norm_num)
  exact h1.trans (toReal_meanSetHittingTime_le_toReal_maxHittingTime hP hfin hA₀_mass x₀)

private lemma mixingTime_quarter_le_const_mul_maxHittingTime_half {S : Type*} [Fintype S]
    [DecidableEq S] [Nontrivial S] {P : Matrix S S ℝ} {π : S → ℝ}
    (hP : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (hLazy : ∀ x : S, (1 / 2 : ℝ) ≤ P x x)
    (hRev : IsReversibleMeasure P π) (hπ : IsProbDist π) :
    (P.mixingTime π (1 / 4) : ℝ) ≤ 66048 * (maxHittingTime P hP π (1 / 2)).toReal := by
  have : Nonempty S := hπ.nonempty
  have hstat : IsStationaryMeasure P π := hRev.isStationaryMeasure hP
  have hπ_pos : ∀ x : S, 0 < π x := hπ.pos_of_isIrreducible_of_isStationaryMeasure hIrr hstat
  have hH_fin : maxHittingTime P hP π (1 / 2) ≠ ⊤ :=
    maxHittingTime_ne_top_of_isIrreducible hP hIrr (by norm_num)
  set H : ℝ := (maxHittingTime P hP π (1 / 2)).toReal
  have hH1 : 1 ≤ H := one_le_toReal_maxHittingTime_half_of_nontrivial hP hIrr hπ
  have hH_nonneg : 0 ≤ H := by linarith
  have hH_bound : ∀ (x : S) (A : Set S),
      (1 / 2 : ℝ) ≤ ∑ y : S, A.indicator π y → (P.meanSetHittingTime hP A x).toReal ≤ H :=
    fun x A hA ↦ toReal_meanSetHittingTime_le_toReal_maxHittingTime hP hH_fin hA x
  set r : ℕ := Nat.ceil (128 * H)
  set t₀ : ℕ := 128 * r
  have hr_ge_real : 128 * H ≤ (r : ℝ) := Nat.le_ceil (128 * H)
  have hr_lt_real : (r : ℝ) < 128 * H + 1 := Nat.ceil_lt_add_one (by linarith)
  have hr_le_real : (r : ℝ) ≤ 129 * H := by linarith
  have hr_ge : 128 ≤ r := by
    have : (128 : ℝ) ≤ (r : ℝ) := by linarith
    exact_mod_cast this
  have hr1 : 1 ≤ r := by omega
  have hrt : r ≤ t₀ := by omega
  have ht₀1 : 1 ≤ t₀ := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  have ht₀_pos : (0 : ℝ) < (t₀ : ℝ) := by positivity
  set δ : ℝ := 2 * ((r : ℝ) / (t₀ : ℝ) + H / (r : ℝ))
  have hrt_eq : (r : ℝ) / (t₀ : ℝ) = 1 / 128 := by
    have ht₀_cast : (t₀ : ℝ) = 128 * (r : ℝ) := by simp [t₀]
    rw [ht₀_cast]
    field_simp [hr_pos.ne']
  have hHr_le : H / (r : ℝ) ≤ 1 / 128 := by
    rw [div_le_div_iff₀ hr_pos (by norm_num : (0 : ℝ) < 128)]
    linarith
  have hδ_pos : 0 < δ := by
    dsimp only [δ]
    positivity
  have hδ_le : δ ≤ 1 / 32 := by
    dsimp only [δ]
    linarith
  have hH_div_2t₀_le : H / ((2 * t₀ : ℕ) : ℝ) ≤ 1 / 32 := by
    have h2t₀_pos : (0 : ℝ) < ((2 * t₀ : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ h2t₀_pos (by norm_num : (0 : ℝ) < 32)]
    have ht₀_ge : 128 * (128 * H) ≤ (t₀ : ℝ) := by
      have ht₀_cast : (t₀ : ℝ) = 128 * (r : ℝ) := by simp [t₀]
      rw [ht₀_cast]
      linarith
    push_cast
    linarith
  have hmaxTv : P.maxTvDist π (4 * t₀) ≤ 1 / 4 := by
    rw [maxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    have hsum_eq : ∑ y : S, (P ^ (4 * t₀)) x y = ∑ y : S, π y := by
      rw [(hP.pow (4 * t₀)).row_sum x, hπ.sum_eq_one]
    rw [tvDistVec_eq_sup' hsum_eq]
    refine Finset.sup'_le _ _ fun B _ ↦ ?_
    let Bset : Set S := (B : Set S)
    let pB : ℝ := ∑ y : S, Bset.indicator π y
    let g : S → ℝ := fun y ↦ Bset.indicator (fun _ ↦ (1 : ℝ)) y - pB
    have hpB_eq : pB = ∑ y ∈ B, π y := by
      simp [pB, Bset, Set.indicator, Finset.sum_ite_mem]
    have hpB_nonneg : 0 ≤ pB := by
      rw [hpB_eq]
      exact Finset.sum_nonneg fun y _ ↦ hπ.nonneg y
    have hpB_le_one : pB ≤ 1 := by
      rw [hpB_eq, ← hπ.sum_eq_one]
      exact Finset.sum_le_univ_sum_of_nonneg hπ.nonneg
    have hmulVec_g : ∀ (n : ℕ) (z : S),
        ((P ^ n) *ᵥ g) z = (∑ y ∈ B, (P ^ n) z y) - pB := by
      intro n z
      simp only [Matrix.mulVec, dotProduct, g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        (hP.pow n).row_sum z, one_mul]
      congr 1
      have hterm : ∀ y : S, (P ^ n) z y * Bset.indicator (fun _ ↦ (1 : ℝ)) y =
          if y ∈ B then (P ^ n) z y else 0 := by
        intro y
        by_cases hy : y ∈ B
        · simp [Bset, hy]
        · simp [Bset, hy]
      simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
    have hg_mean : l2Inner π g (fun _ ↦ 1) = 0 := by
      rw [l2Inner_def]
      simp only [mul_one, g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hπ.sum_eq_one,
        one_mul]
      have hterm : ∀ y : S, π y * Bset.indicator (fun _ ↦ (1 : ℝ)) y = Bset.indicator π y := by
        intro y
        by_cases hy : y ∈ Bset
        · simp [hy]
        · simp [hy]
      simp_rw [hterm]
      exact sub_self pB
    have hcesaro_g : ∀ z : S,
        |(cesaroMatrix P t₀ *ᵥ g) z| ≤ δ := by
      intro z
      have hrow : ∑ y : S, cesaroMatrix P t₀ z y = 1 :=
        (isStochasticMatrix_cesaroMatrix hP ht₀1).row_sum z
      have hval : (cesaroMatrix P t₀ *ᵥ g) z =
          (∑ y : S, cesaroMatrix P t₀ z y *
            Bset.indicator (fun _ ↦ (1 : ℝ)) y) - pB := by
        simp only [Matrix.mulVec, dotProduct, g, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
          hrow, one_mul]
      rw [hval]
      exact abs_cesaroMatrix_event_sub_le hP hIrr hstat hπ hH_nonneg
        hH_bound hr1 hrt Bset z
    have hl2_cesaro : l2Inner π (cesaroMatrix P t₀ *ᵥ g) (cesaroMatrix P t₀ *ᵥ g) ≤ δ ^ 2 := by
      rw [l2Inner_def]
      calc ∑ z : S, π z * ((cesaroMatrix P t₀ *ᵥ g) z * (cesaroMatrix P t₀ *ᵥ g) z)
          = ∑ z : S, π z * ((cesaroMatrix P t₀ *ᵥ g) z) ^ 2 := by
            refine Finset.sum_congr rfl fun z _ ↦ by ring
        _ ≤ ∑ z : S, π z * δ ^ 2 := by
            refine Finset.sum_le_sum fun z _ ↦ mul_le_mul_of_nonneg_left ?_ (hπ.nonneg z)
            rw [← sq_abs ((cesaroMatrix P t₀ *ᵥ g) z)]
            exact pow_le_pow_left₀ (abs_nonneg _) (hcesaro_g z) 2
        _ = δ ^ 2 := by rw [← Finset.sum_mul, hπ.sum_eq_one, one_mul]
    have hl2_pow : l2Inner π ((P ^ t₀) *ᵥ g) ((P ^ t₀) *ᵥ g) ≤ δ ^ 2 := by
      have hle := l2NormSq_pow_le_cesaroMatrix hP hRev hπ hπ_pos hLazy hg_mean ht₀1
      have hces_eq : ((1 / (t₀ : ℝ)) • ∑ s ∈ Finset.range t₀, P ^ s) *ᵥ g =
          cesaroMatrix P t₀ *ᵥ g := by
        rw [cesaroMatrix_mulVec, Matrix.smul_mulVec, Matrix.sum_mulVec]
      rw [hces_eq] at hle
      exact hle.trans hl2_cesaro
    set T : ℕ := 2 * t₀
    have hT_ne : (Finset.Icc T (2 * T)).Nonempty := Finset.nonempty_Icc.mpr (by omega)
    let M : S → ℝ := fun z ↦
      (Finset.Icc T (2 * T)).sup' hT_ne (fun s ↦ |((P ^ s) *ᵥ g) z|)
    have hM_sq : ∑ z : S, π z * (M z) ^ 2 ≤ 4 * δ ^ 2 := by
      have hmax := sum_pi_mul_sq_sup_Icc_le hP hRev hπ hπ_pos hLazy hg_mean ht₀1
      have h2T : 2 * T = 4 * t₀ := by omega
      have hM_eq : ∀ z : S, M z =
          (Finset.Icc (2 * t₀) (4 * t₀)).sup' (Finset.nonempty_Icc.mpr (by omega))
            (fun s ↦ |((P ^ s) *ᵥ g) z|) := by
        intro z
        dsimp only [M]
        congr 1
        rw [h2T]
      simp_rw [hM_eq]
      exact hmax.trans (by linarith)
    let G : Set S := {z : S | M z ≤ 4 * δ}
    have hGc_mass : ∑ z : S, Gᶜ.indicator π z ≤ 1 / 4 := by
      have h16 : (4 * δ) ^ 2 * ∑ z : S, Gᶜ.indicator π z ≤ ∑ z : S, π z * (M z) ^ 2 := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun z _ ↦ ?_
        by_cases hz : z ∈ Gᶜ
        · rw [Set.indicator_of_mem hz]
          have hgt : 4 * δ < M z := by simpa [G] using hz
          have hsq : (4 * δ) ^ 2 ≤ (M z) ^ 2 := by nlinarith
          have := mul_le_mul_of_nonneg_left hsq (hπ.nonneg z)
          linarith
        · rw [Set.indicator_of_notMem hz, mul_zero]
          exact mul_nonneg (hπ.nonneg z) (sq_nonneg _)
      have h16_pos : (0 : ℝ) < (4 * δ) ^ 2 := by positivity
      nlinarith
    have hG_mass : (1 / 2 : ℝ) ≤ ∑ z : S, G.indicator π z := by
      have hcomp : ∑ z : S, G.indicator π z + ∑ z : S, Gᶜ.indicator π z = 1 := by
        rw [← Finset.sum_add_distrib, ← hπ.sum_eq_one]
        refine Finset.sum_congr rfl fun z _ ↦ ?_
        by_cases hz : z ∈ G
        · simp [hz]
        · simp [hz]
      linarith
    have hG_ne : G.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne] at hG_mass
      simp at hG_mass
      linarith
    have hdecomp := pow_eq_killed_add_sum_firstHit P G (show T ≤ 2 * T by omega)
    have h2T_sub : 2 * T - T = T := by omega
    rw [h2T_sub] at hdecomp
    have h4t₀ : 4 * t₀ = 2 * T := by omega
    have htarget : |∑ y ∈ B, ((P ^ (4 * t₀)) x y - π y)| = |((P ^ (2 * T)) *ᵥ g) x| := by
      rw [Finset.sum_sub_distrib, ← hpB_eq, h4t₀, ← hmulVec_g (2 * T) x]
    rw [htarget, hdecomp, Matrix.add_mulVec, Pi.add_apply]
    have h_abs_le : ∀ (n : ℕ) (y : S), |((P ^ n) *ᵥ g) y| ≤ 1 := by
      intro n y
      rw [hmulVec_g n y]
      have hsum_nonneg : 0 ≤ ∑ w ∈ B, (P ^ n) y w :=
        Finset.sum_nonneg fun w _ ↦ (hP.pow n).nonneg y w
      have hsum_le_one : ∑ w ∈ B, (P ^ n) y w ≤ 1 := by
        rw [← (hP.pow n).row_sum y]
        exact Finset.sum_le_univ_sum_of_nonneg fun w ↦ (hP.pow n).nonneg y w
      rw [abs_le]
      constructor <;> linarith
    have hterm1 : |(((killedMatrix P G) ^ T * P ^ T) *ᵥ g) x| ≤ H / (T : ℝ) := by
      rw [← Matrix.mulVec_mulVec]
      have hle1 : |((killedMatrix P G) ^ T *ᵥ (P ^ T *ᵥ g)) x| ≤
          ((killedMatrix P G) ^ T *ᵥ (fun _ ↦ (1 : ℝ))) x := by
        simp only [Matrix.mulVec, dotProduct, mul_one]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ ↦ ?_)
        have hnn := killedMatrix_pow_nonneg hP.nonneg G T x y
        rw [abs_mul, abs_of_nonneg hnn]
        exact mul_le_of_le_one_right hnn (h_abs_le T y)
      have hle2 := killedMatrix_pow_mulVec_one_le_meanSetHittingTime_div
        hP hIrr hG_ne (show 1 ≤ T by omega) x
      exact hle1.trans (hle2.trans (div_le_div_of_nonneg_right (hH_bound x G hG_mass)
        (by positivity)))
    have hterm2 :
        |((∑ k ∈ Finset.range T,
            (killedMatrix P G) ^ k * diagIndicator G * P ^ (2 * T - k)) *ᵥ g) x| ≤ 4 * δ := by
      rw [Matrix.sum_mulVec, Finset.sum_apply]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hrow_sum : ∀ k ∈ Finset.range T,
          |(((killedMatrix P G) ^ k * diagIndicator G * P ^ (2 * T - k)) *ᵥ g) x| ≤
          (∑ a : S, ((killedMatrix P G) ^ k * diagIndicator G) x a) * (4 * δ) := by
        intro k hk
        have hkT : k < T := Finset.mem_range.mp hk
        rw [← Matrix.mulVec_mulVec, Finset.sum_mul]
        simp only [Matrix.mulVec, dotProduct]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
        rw [killedMatrix_mul_diagIndicator_apply]
        by_cases ha : a ∈ G
        · rw [Set.indicator_of_mem ha]
          have hnn := killedMatrix_pow_nonneg hP.nonneg G k x a
          rw [abs_mul, abs_of_nonneg hnn]
          refine mul_le_mul_of_nonneg_left ?_ hnn
          have hs_mem : 2 * T - k ∈ Finset.Icc T (2 * T) :=
            Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          have hle_M : |((P ^ (2 * T - k)) *ᵥ g) a| ≤ M a :=
            Finset.le_sup' (f := fun s ↦ |((P ^ s) *ᵥ g) a|) hs_mem
          exact hle_M.trans ha
        · rw [Set.indicator_of_notMem ha, zero_mul, abs_zero, zero_mul]
      calc ∑ k ∈ Finset.range T,
              |(((killedMatrix P G) ^ k * diagIndicator G * P ^ (2 * T - k)) *ᵥ g) x|
          ≤ ∑ k ∈ Finset.range T,
              (∑ a : S, ((killedMatrix P G) ^ k * diagIndicator G) x a) * (4 * δ) :=
            Finset.sum_le_sum hrow_sum
        _ = (∑ k ∈ Finset.range T, ∑ a : S,
              ((killedMatrix P G) ^ k * diagIndicator G) x a) * (4 * δ) := by
            rw [← Finset.sum_mul]
        _ ≤ 1 * (4 * δ) :=
            mul_le_mul_of_nonneg_right (sum_firstHit_row_le_one hP G T x) (by linarith)
        _ = 4 * δ := one_mul _
    calc |(((killedMatrix P G) ^ T * P ^ T) *ᵥ g) x +
            ((∑ k ∈ Finset.range T,
              (killedMatrix P G) ^ k * diagIndicator G * P ^ (2 * T - k)) *ᵥ g) x|
        ≤ |(((killedMatrix P G) ^ T * P ^ T) *ᵥ g) x| +
          |((∑ k ∈ Finset.range T,
              (killedMatrix P G) ^ k * diagIndicator G * P ^ (2 * T - k)) *ᵥ g) x| :=
          abs_add_le _ _
      _ ≤ H / (T : ℝ) + 4 * δ := add_le_add hterm1 hterm2
      _ ≤ 1 / 32 + 4 * (1 / 32) := by
          have hT_eq : (T : ℝ) = ((2 * t₀ : ℕ) : ℝ) := rfl
          rw [hT_eq]
          linarith
      _ ≤ 1 / 4 := by norm_num
  have hmix_le : P.mixingTime π (1 / 4) ≤ 4 * t₀ := mixingTime_le_of_le hmaxTv
  have hmix_real : (P.mixingTime π (1 / 4) : ℝ) ≤ (4 * t₀ : ℕ) := by exact_mod_cast hmix_le
  have h4t₀_eq : ((4 * t₀ : ℕ) : ℝ) = 512 * (r : ℝ) := by
    have : 4 * t₀ = 512 * r := by omega
    rw [this]
    push_cast
    ring
  linarith

/-- **Peres–Sousi equivalence of large-set hitting times and mixing time** (Peres and Sousi,
2015, *J. Theor. Probab.* 28(2), 488–519): for every $\alpha \in (0, 1/2)$, there exists a
universal constant $C > 0$ depending only on $\alpha$ such that every finite irreducible lazy
($P(x, x) \ge 1/2$) reversible Markov chain $(P, \pi)$ has finite $\mathrm{hit}_\alpha(P)$ and
satisfies
$(1 / C)\,\mathrm{hit}_\alpha(P) \le t_{\mathrm{mix}}(1/4) \le C\,\mathrm{hit}_\alpha(P)$. -/
theorem hittingTime_mixingTime_equiv.{u} {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ {S : Type u} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
      (hP : IsStochasticMatrix P), P.IsIrreducible → (∀ x : S, 1 / 2 ≤ P x x) →
      IsReversibleMeasure P π → IsProbDist π →
      maxHittingTime P hP π α ≠ ⊤ ∧
      (1 / C) * (maxHittingTime P hP π α).toReal ≤ (P.mixingTime π (1 / 4) : ℝ) ∧
      (P.mixingTime π (1 / 4) : ℝ) ≤ C * (maxHittingTime P hP π α).toReal := by
  obtain ⟨k, hk1, hk_bound⟩ :=
    exists_const_mixingTime_le_mul_mixingTime_quarter.{u} (half_pos hα0)
  let C : ℝ := max (2 * (k : ℝ) / α) 66048
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 66048) (le_max_right _ _)
  refine ⟨C, hC_pos, fun {S} [Fintype S] [DecidableEq S] {P} {π} hP hIrr hLazy hRev hπ ↦ ?_⟩
  have hfin : maxHittingTime P hP π α ≠ ⊤ :=
    maxHittingTime_ne_top_of_isIrreducible hP hIrr hα0
  rcases subsingleton_or_nontrivial S with hSub | hNontriv
  · have : Subsingleton S := hSub
    have : Nonempty S := hπ.nonempty
    let x₀ : S := Classical.arbitrary S
    have hpi_one : π x₀ = 1 := by
      have hsum := hπ.sum_eq_one
      rw [Finset.sum_eq_single x₀ (fun y _ hy ↦ absurd (Subsingleton.elim y x₀) hy)
        (fun hx ↦ absurd (Finset.mem_univ x₀) hx)] at hsum
      exact hsum
    have htv0 : P.maxTvDist π 0 ≤ 1 / 4 := by
      rw [maxTvDist_eq_sup']
      refine Finset.sup'_le _ _ fun x _ ↦ ?_
      obtain rfl : x = x₀ := Subsingleton.elim x x₀
      have htv : tvDistVec ((P ^ 0) x₀) π = 0 := by
        rw [tvDistVec_apply, Finset.sum_eq_single x₀
          (fun y _ hy ↦ absurd (Subsingleton.elim y x₀) hy)
          (fun hx ↦ absurd (Finset.mem_univ x₀) hx)]
        simp [pow_zero, hpi_one]
      rw [htv]
      norm_num
    have hmix0 : P.mixingTime π (1 / 4) = 0 := Nat.eq_zero_of_le_zero (mixingTime_le_of_le htv0)
    have hhit0 : maxHittingTime P hP π α = 0 := by
      refine le_antisymm (iSup₂_le fun x A ↦ iSup_le fun hA ↦ ?_) bot_le
      have hxA : x ∈ A := by
        by_contra hx
        have hzero : ∑ y : S, A.indicator π y = 0 :=
          Finset.sum_eq_zero fun y _ ↦ Set.indicator_of_notMem
            (fun hy ↦ hx (Subsingleton.elim y x ▸ hy)) π
        linarith
      rw [meanSetHittingTime_eq_zero_of_mem hP hxA]
    refine ⟨hfin, ?_, ?_⟩ <;> rw [hhit0, hmix0] <;> norm_num
  · have : Nontrivial S := hNontriv
    have hstat : IsStationaryMeasure P π := hRev.isStationaryMeasure hP
    have hPrim : P.IsPrimitive := isPrimitive_of_isIrreducible_of_lazy hP hIrr hLazy
    have hmix1 : 1 ≤ P.mixingTime π (1 / 4) :=
      one_le_mixingTime_quarter_of_nontrivial hP hPrim hstat hπ
    have hleft : (1 / C) * (maxHittingTime P hP π α).toReal ≤ (P.mixingTime π (1 / 4) : ℝ) := by
      have h1 := (toReal_maxHittingTime_le_of_isPrimitive hP hPrim hstat hπ hα0).2
      have h2 : P.mixingTime π (α / 2) ≤ k * P.mixingTime π (1 / 4) :=
        hk_bound hP hPrim hstat hπ
      have hmax_le : max (P.mixingTime π (α / 2)) 1 ≤ k * P.mixingTime π (1 / 4) :=
        max_le h2 (by nlinarith)
      have hmax_real : ((max (P.mixingTime π (α / 2)) 1 : ℕ) : ℝ) ≤
          (k : ℝ) * (P.mixingTime π (1 / 4) : ℝ) := by exact_mod_cast hmax_le
      have hhit_le : (maxHittingTime P hP π α).toReal ≤
          (2 * (k : ℝ) / α) * (P.mixingTime π (1 / 4) : ℝ) := by
        calc (maxHittingTime P hP π α).toReal
            ≤ 2 * ((max (P.mixingTime π (α / 2)) 1 : ℕ) : ℝ) / α := h1
          _ ≤ 2 * ((k : ℝ) * (P.mixingTime π (1 / 4) : ℝ)) / α := by
              gcongr
          _ = (2 * (k : ℝ) / α) * (P.mixingTime π (1 / 4) : ℝ) := by ring
      have hC_ge : 2 * (k : ℝ) / α ≤ C := le_max_left _ _
      have hhit_le_C : (maxHittingTime P hP π α).toReal ≤ C * (P.mixingTime π (1 / 4) : ℝ) :=
        hhit_le.trans (mul_le_mul_of_nonneg_right hC_ge (Nat.cast_nonneg _))
      rw [one_div, inv_mul_le_iff₀ hC_pos]
      exact hhit_le_C
    have hright : (P.mixingTime π (1 / 4) : ℝ) ≤ C * (maxHittingTime P hP π α).toReal := by
      have hhalf := mixingTime_quarter_le_const_mul_maxHittingTime_half hP hIrr hLazy hRev hπ
      have hmono : (maxHittingTime P hP π (1 / 2)).toReal ≤ (maxHittingTime P hP π α).toReal :=
        ENNReal.toReal_mono hfin (maxHittingTime_anti P hP π hα1.le)
      have hC_ge : (66048 : ℝ) ≤ C := le_max_right _ _
      calc (P.mixingTime π (1 / 4) : ℝ)
          ≤ 66048 * (maxHittingTime P hP π (1 / 2)).toReal := hhalf
        _ ≤ 66048 * (maxHittingTime P hP π α).toReal :=
            mul_le_mul_of_nonneg_left hmono (by norm_num)
        _ ≤ C * (maxHittingTime P hP π α).toReal :=
            mul_le_mul_of_nonneg_right hC_ge ENNReal.toReal_nonneg
    exact ⟨hfin, hleft, hright⟩

/-- **Peres–Sousi mixing-time upper bound via large-set hitting times**: for every
$\alpha \in (0, 1/2)$, there exists a universal constant $C > 0$ such that every finite
irreducible lazy reversible Markov chain satisfies
$t_{\mathrm{mix}}(1/4) \le C\,\mathrm{hit}_\alpha(P)$. -/
theorem exists_const_mixingTime_quarter_le_maxHittingTime.{u}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ {S : Type u} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
      (hP : IsStochasticMatrix P), P.IsIrreducible → (∀ x : S, 1 / 2 ≤ P x x) →
      IsReversibleMeasure P π → IsProbDist π →
      (P.mixingTime π (1 / 4) : ℝ) ≤ C * (maxHittingTime P hP π α).toReal := by
  obtain ⟨C, hC, h⟩ := hittingTime_mixingTime_equiv.{u} hα0 hα1
  exact ⟨C, hC, fun hP hIrr hLazy hRev hπ ↦ (h hP hIrr hLazy hRev hπ).2.2⟩

/-- **Peres–Sousi large-set hitting-time upper bound via mixing time**: for every
$\alpha \in (0, 1/2)$, there exists a universal constant $C > 0$ such that every finite
irreducible lazy reversible Markov chain has finite $\mathrm{hit}_\alpha(P)$ and satisfies
$\mathrm{hit}_\alpha(P) \le C\,t_{\mathrm{mix}}(1/4)$. -/
theorem exists_const_maxHittingTime_le_mixingTime_quarter.{u}
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1 / 2) :
    ∃ C > 0, ∀ {S : Type u} [Fintype S] [DecidableEq S] {P : Matrix S S ℝ} {π : S → ℝ}
      (hP : IsStochasticMatrix P), P.IsIrreducible → (∀ x : S, 1 / 2 ≤ P x x) →
      IsReversibleMeasure P π → IsProbDist π →
      maxHittingTime P hP π α ≠ ⊤ ∧
      (maxHittingTime P hP π α).toReal ≤ C * (P.mixingTime π (1 / 4) : ℝ) := by
  obtain ⟨C, hC, h⟩ := hittingTime_mixingTime_equiv.{u} hα0 hα1
  refine ⟨C, hC, fun {S} [Fintype S] [DecidableEq S] {P} {π} hP hIrr hLazy hRev hπ ↦ ?_⟩
  obtain ⟨hfin, h1, _⟩ := h hP hIrr hLazy hRev hπ
  refine ⟨hfin, ?_⟩
  calc (maxHittingTime P hP π α).toReal
      = C * ((1 / C) * (maxHittingTime P hP π α).toReal) := by field_simp [hC.ne']
    _ ≤ C * (P.mixingTime π (1 / 4) : ℝ) := mul_le_mul_of_nonneg_left h1 hC.le

end PeresSousiPillar

/-! ### 3. Base cases, infinity behavior, and necessity of laziness -/

section BaseCasesAndSharpness

/-- On any subsingleton finite state space with $\alpha > 0$, `maxHittingTime` vanishes identically.
-/
theorem maxHittingTime_eq_zero_of_subsingleton {S : Type*} [Fintype S] [Subsingleton S]
    (P : Matrix S S ℝ) (hP : IsStochasticMatrix P) (π : S → ℝ) {α : ℝ} (hα : 0 < α) :
    maxHittingTime P hP π α = 0 := by
  refine le_antisymm (iSup₂_le fun x A ↦ iSup_le fun hA ↦ ?_) bot_le
  have hxA : x ∈ A := by
    by_contra hx
    have hzero : ∑ y : S, A.indicator π y = 0 :=
      Finset.sum_eq_zero fun y _ ↦ Set.indicator_of_notMem
        (fun hy ↦ hx (Subsingleton.elim y x ▸ hy)) π
    linarith
  rw [meanSetHittingTime_eq_zero_of_mem hP hxA]

/-- On any subsingleton finite state space, both `maxHittingTime` and `mixingTime` equal $0$, so
the Peres–Sousi equivalence inequalities hold unconditionally under standard Lean axioms. -/
theorem hittingTime_mixingTime_equiv_of_subsingleton {S : Type*} [Fintype S] [DecidableEq S]
    [Subsingleton S] {P : Matrix S S ℝ} {π : S → ℝ} (hP : IsStochasticMatrix P)
    (hπ : IsProbDist π) {α : ℝ} (hα : 0 < α) (C : ℝ) :
    (1 / C) * (maxHittingTime P hP π α).toReal ≤ (P.mixingTime π (1 / 4) : ℝ) ∧
    (P.mixingTime π (1 / 4) : ℝ) ≤ C * (maxHittingTime P hP π α).toReal := by
  have : Nonempty S := hπ.nonempty
  let x₀ : S := Classical.arbitrary S
  have hpi_one : π x₀ = 1 := by
    have hsum := hπ.sum_eq_one
    rw [Finset.sum_eq_single x₀ (fun y _ hy ↦ absurd (Subsingleton.elim y x₀) hy)
      (fun hx ↦ absurd (Finset.mem_univ x₀) hx)] at hsum
    exact hsum
  have htv0 : P.maxTvDist π 0 ≤ 1 / 4 := by
    rw [maxTvDist_eq_sup']
    refine Finset.sup'_le _ _ fun x _ ↦ ?_
    obtain rfl : x = x₀ := Subsingleton.elim x x₀
    have htv : tvDistVec ((P ^ 0) x₀) π = 0 := by
      rw [tvDistVec_apply, Finset.sum_eq_single x₀
        (fun y _ hy ↦ absurd (Subsingleton.elim y x₀) hy)
        (fun hx ↦ absurd (Finset.mem_univ x₀) hx)]
      simp [pow_zero, hpi_one]
    rw [htv]
    norm_num
  have hmix0 : P.mixingTime π (1 / 4) = 0 := Nat.eq_zero_of_le_zero (mixingTime_le_of_le htv0)
  rw [maxHittingTime_eq_zero_of_subsingleton P hP π hα, ENNReal.toReal_zero, hmix0]
  simp

private lemma finTwo_set_cases (A : Set (Fin 2)) :
    A = ∅ ∨ A = {0} ∨ A = {1} ∨ A = {0, 1} := by
  by_cases h0 : (0 : Fin 2) ∈ A <;> by_cases h1 : (1 : Fin 2) ∈ A
  · exact Or.inr (Or.inr (Or.inr (Set.ext fun x ↦ by
      fin_cases x <;> simp [Fin.zero_eta, Fin.mk_one, h0, h1])))
  · exact Or.inr (Or.inl (Set.ext fun x ↦ by
      fin_cases x <;> simp [Fin.zero_eta, Fin.mk_one, h0, h1]))
  · exact Or.inr (Or.inr (Or.inl (Set.ext fun x ↦ by
      fin_cases x <;> simp [Fin.zero_eta, Fin.mk_one, h0, h1])))
  · exact Or.inl (Set.ext fun x ↦ by
      fin_cases x <;> simp [Fin.zero_eta, Fin.mk_one, h0, h1])

private lemma meanSetHittingTime_finTwo_singleton_zero
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsStochasticMatrix P) {p : ℝ} (hp : 0 < p)
    (h10 : P 1 0 = p) :
    P.meanSetHittingTime hP {0} 1 = ENNReal.ofReal (1 / p) := by
  have h11 : P 1 1 = 1 - p := by
    have hrow := hP.row_sum 1
    rw [Fin.sum_univ_two, h10] at hrow
    linarith
  let g : Fin 2 → ℝ := fun y ↦ if y = 0 then 0 else 1 / p
  have hg : ∀ y : Fin 2, 0 ≤ g y := fun y ↦ by
    dsimp only [g]
    split_ifs <;> positivity
  have hstep : ∀ z ∉ ({0} : Set (Fin 2)), 1 + ∑ y : Fin 2, P z y * g y ≤ g z := by
    intro z hz
    fin_cases z
    · exact absurd rfl hz
    · simp only [Fin.mk_one, Fin.sum_univ_two, h11, g, ↓reduceIte, one_ne_zero,
        mul_zero, zero_add]
      have hcalc : 1 + (1 - p) * (1 / p) = 1 / p := by
        field_simp [hp.ne']
        ring
      exact hcalc.le
  have hfin : P.meanSetHittingTime hP {0} 1 ≠ ⊤ :=
    (toReal_meanSetHittingTime_le_of_superharmonic hP hg hstep 1).1
  have h0 : P.meanSetHittingTime hP {0} 0 = 0 :=
    meanSetHittingTime_eq_zero_of_mem hP (Set.mem_singleton 0)
  have h1 := meanSetHittingTime_eq_one_add_sum hP (by decide : (1 : Fin 2) ∉ ({0} : Set (Fin 2)))
  rw [Fin.sum_univ_two, h0, mul_zero, zero_add] at h1
  have hreal := congrArg ENNReal.toReal h1
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP.nonneg 1 1), h11] at hreal
  have hp_mul : p * (P.meanSetHittingTime hP {0} 1).toReal = 1 := by linarith
  have htoReal : (P.meanSetHittingTime hP {0} 1).toReal = 1 / p :=
    (eq_div_iff hp.ne').mpr (by linarith)
  rw [← ENNReal.ofReal_toReal hfin, htoReal]

private lemma meanSetHittingTime_finTwo_singleton_one
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsStochasticMatrix P) {p : ℝ} (hp : 0 < p)
    (h01 : P 0 1 = p) :
    P.meanSetHittingTime hP {1} 0 = ENNReal.ofReal (1 / p) := by
  have h00 : P 0 0 = 1 - p := by
    have hrow := hP.row_sum 0
    rw [Fin.sum_univ_two, h01] at hrow
    linarith
  let g : Fin 2 → ℝ := fun y ↦ if y = 1 then 0 else 1 / p
  have hg : ∀ y : Fin 2, 0 ≤ g y := fun y ↦ by
    dsimp only [g]
    split_ifs <;> positivity
  have hstep : ∀ z ∉ ({1} : Set (Fin 2)), 1 + ∑ y : Fin 2, P z y * g y ≤ g z := by
    intro z hz
    fin_cases z
    · simp only [Fin.zero_eta, Fin.sum_univ_two, h00, g, ↓reduceIte, zero_ne_one,
        mul_zero, add_zero]
      have hcalc : 1 + (1 - p) * (1 / p) = 1 / p := by
        field_simp [hp.ne']
        ring
      exact hcalc.le
    · exact absurd rfl hz
  have hfin : P.meanSetHittingTime hP {1} 0 ≠ ⊤ :=
    (toReal_meanSetHittingTime_le_of_superharmonic hP hg hstep 0).1
  have h1 : P.meanSetHittingTime hP {1} 1 = 0 :=
    meanSetHittingTime_eq_zero_of_mem hP (Set.mem_singleton 1)
  have h0 := meanSetHittingTime_eq_one_add_sum hP (by decide : (0 : Fin 2) ∉ ({1} : Set (Fin 2)))
  rw [Fin.sum_univ_two, h1, mul_zero, add_zero] at h0
  have hreal := congrArg ENNReal.toReal h0
  rw [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin),
    ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_ofReal (hP.nonneg 0 0), h00] at hreal
  have hp_mul : p * (P.meanSetHittingTime hP {1} 0).toReal = 1 := by linarith
  have htoReal : (P.meanSetHittingTime hP {1} 0).toReal = 1 / p :=
    (eq_div_iff hp.ne').mpr (by linarith)
  rw [← ENNReal.ofReal_toReal hfin, htoReal]

private lemma maxHittingTime_finTwo_quarter
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hP : IsStochasticMatrix P) {p : ℝ} (hp : 0 < p)
    (h01 : P 0 1 = p) (h10 : P 1 0 = p) :
    maxHittingTime P hP (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) (1 / 4) = ENNReal.ofReal (1 / p) := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  refine le_antisymm ?_ ?_
  · refine iSup₂_le fun x A ↦ iSup_le fun hA ↦ ?_
    rcases finTwo_set_cases A with rfl | rfl | rfl | rfl
    · simp at hA
      linarith
    · fin_cases x
      · simp only [Fin.zero_eta]
        rw [meanSetHittingTime_eq_zero_of_mem hP (Set.mem_singleton 0)]
        exact bot_le
      · exact (meanSetHittingTime_finTwo_singleton_zero hP hp h10).le
    · fin_cases x
      · exact (meanSetHittingTime_finTwo_singleton_one hP hp h01).le
      · simp only [Fin.mk_one]
        rw [meanSetHittingTime_eq_zero_of_mem hP (Set.mem_singleton 1)]
        exact bot_le
    · have hx : x ∈ ({0, 1} : Set (Fin 2)) := by fin_cases x <;> simp
      rw [meanSetHittingTime_eq_zero_of_mem hP hx]
      exact bot_le
  · have hA0 : (1 / 4 : ℝ) ≤ ∑ y : Fin 2, ({0} : Set (Fin 2)).indicator π y := by
      simp [π]
      norm_num
    rw [← meanSetHittingTime_finTwo_singleton_zero hP hp h10]
    exact meanSetHittingTime_le_maxHittingTime hP hA0 1

private lemma lazyChain_swapMatrixFinTwo_apply (i j : Fin 2) :
    swapMatrixFinTwo.lazyChain i j = 1 / 2 := by
  fin_cases i <;> fin_cases j <;> norm_num [lazyChain_apply, swapMatrixFinTwo_apply]

-- Unconditional non-vacuity check for `hittingTime_mixingTime_equiv` on `Fin 2`.
example :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (P : Matrix S S ℝ) (π : S → ℝ)
      (hP : IsStochasticMatrix P),
      P.IsIrreducible ∧ (∀ x : S, 1 / 2 ≤ P x x) ∧
      IsReversibleMeasure P π ∧ IsProbDist π ∧
      maxHittingTime P hP π (1 / 4) = 2 ∧
      (P.mixingTime π (1 / 4) : ℝ) = 1 := by
  have hP := isStochasticMatrix_lazyChain isStochasticMatrix_swapMatrixFinTwo
  refine ⟨Fin 2, inferInstance, inferInstance, swapMatrixFinTwo.lazyChain,
    fun _ ↦ 1 / 2, hP, isPrimitive_lazyChain_swapMatrixFinTwo.isIrreducible,
    fun x ↦ by rw [lazyChain_swapMatrixFinTwo_apply],
    isReversibleMeasure_lazyChain isReversibleMeasure_swapMatrixFinTwo,
    ⟨fun _ ↦ by norm_num, by norm_num [Fin.sum_univ_two]⟩, ?_, ?_⟩
  · have h := maxHittingTime_finTwo_quarter hP (by norm_num : (0 : ℝ) < 1 / 2)
      (lazyChain_swapMatrixFinTwo_apply 0 1) (lazyChain_swapMatrixFinTwo_apply 1 0)
    simpa [show (1 : ℝ) / (1 / 2 : ℝ) = 2 by norm_num] using h
  · rw [mixingTime_lazyChain_swapMatrixFinTwo_quarter, Nat.cast_one]

/-- **Irreducibility is necessary for finiteness of `maxHittingTime`**: there exists a finite
reversible stochastic chain $(P, \pi)$ for which $\mathrm{hit}_{1/4}(P) = \infty$. -/
theorem exists_reducible_reversible_maxHittingTime_eq_top :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (P : Matrix S S ℝ) (π : S → ℝ)
      (hP : IsStochasticMatrix P),
      IsReversibleMeasure P π ∧ IsProbDist π ∧ maxHittingTime P hP π (1 / 4) = ⊤ := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP : IsStochasticMatrix (1 : Matrix (Fin 2) (Fin 2) ℝ) := isStochasticMatrix_one
  have hRev : IsReversibleMeasure (1 : Matrix (Fin 2) (Fin 2) ℝ) π := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> simp
  have hπ : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [π, Fin.sum_univ_two]⟩
  have hA : (1 / 4 : ℝ) ≤ ∑ y : Fin 2, ({1} : Set (Fin 2)).indicator π y := by
    simp [π]
    norm_num
  have htop := meanSetHittingTime_le_maxHittingTime hP hA (0 : Fin 2)
  rw [one_fin_two_meanSetHittingTime_top] at htop
  exact ⟨Fin 2, inferInstance, inferInstance, 1, π, hP, hRev, hπ, eq_top_iff.mpr htop⟩

/-- **Laziness is necessary for mixing (periodic counterexample)**: there exists a finite
irreducible reversible chain $(P, \pi)$ violating laziness that has finite
$\mathrm{hit}_{1/4}(P) = 1$, yet $d_P(\pi, t) = 1/2 > 1/4$ for all $t \in \mathbb{N}$ and hence
never mixes. -/
theorem exists_nonmixing_irreducible_reversible_finite_maxHittingTime :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (P : Matrix S S ℝ) (π : S → ℝ)
      (hP : IsStochasticMatrix P),
      P.IsIrreducible ∧ IsReversibleMeasure P π ∧ IsProbDist π ∧
      ¬ (∀ x : S, 1 / 2 ≤ P x x) ∧
      maxHittingTime P hP π (1 / 4) = 1 ∧
      (∀ t : ℕ, P.maxTvDist π t = 1 / 2) ∧
      ¬ ∃ t : ℕ, P.maxTvDist π t ≤ 1 / 4 := by
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP := isStochasticMatrix_swapMatrixFinTwo
  have htv : ∀ t : ℕ, swapMatrixFinTwo.maxTvDist π t = 1 / 2 := by
    intro t
    rw [maxTvDist_eq_sup']
    have hrow (k : ℕ) (x : Fin 2) :
        tvDistVec ((swapMatrixFinTwo ^ k) x) π = 1 / 2 := by
      induction k generalizing x with
      | zero =>
        fin_cases x <;> norm_num [π, pow_zero, tvDistVec_apply, Fin.sum_univ_two, one_apply]
      | succ k ih =>
        have hrow_eq : (swapMatrixFinTwo ^ (k + 1)) x =
            (swapMatrixFinTwo ^ k) (if x = 0 then 1 else 0) := by
          ext y
          rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
          fin_cases x <;> norm_num [swapMatrixFinTwo_apply]
        rw [hrow_eq]
        exact ih _
    simp_rw [hrow t]
    exact Finset.sup'_const Finset.univ_nonempty _
  refine ⟨Fin 2, inferInstance, inferInstance, swapMatrixFinTwo, π, hP,
    isIrreducible_swapMatrixFinTwo, isReversibleMeasure_swapMatrixFinTwo,
    ⟨fun _ ↦ by norm_num, by norm_num [π, Fin.sum_univ_two]⟩, ?_, ?_, htv, ?_⟩
  · intro hLazy
    have h0 := hLazy 0
    norm_num [swapMatrixFinTwo_apply] at h0
  · have h := maxHittingTime_finTwo_quarter hP zero_lt_one
      (by simp [swapMatrixFinTwo_apply]) (by simp [swapMatrixFinTwo_apply])
    simpa [π] using h
  · rintro ⟨t, ht⟩
    rw [htv t] at ht
    norm_num at ht

private noncomputable def nearlyPeriodicFinTwo (ε : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = j then ε else 1 - ε

private lemma nearlyPeriodicFinTwo_apply (ε : ℝ) (i j : Fin 2) :
    nearlyPeriodicFinTwo ε i j = if i = j then ε else 1 - ε := rfl

private lemma isStochasticMatrix_nearlyPeriodicFinTwo {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) :
    IsStochasticMatrix (nearlyPeriodicFinTwo ε) := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [nearlyPeriodicFinTwo_apply]
    split_ifs <;> linarith
  · fin_cases i <;> simp [nearlyPeriodicFinTwo_apply, Fin.sum_univ_two]

private lemma isPrimitive_nearlyPeriodicFinTwo {ε : ℝ} (h0 : 0 < ε) (h1 : ε < 1) :
    (nearlyPeriodicFinTwo ε).IsPrimitive := by
  refine ⟨fun i j ↦ ?_, ⟨1, zero_lt_one, fun i j ↦ ?_⟩⟩
  · dsimp only [nearlyPeriodicFinTwo_apply]
    split_ifs <;> linarith
  · rw [pow_one]
    dsimp only [nearlyPeriodicFinTwo_apply]
    split_ifs <;> linarith

private lemma isReversibleMeasure_nearlyPeriodicFinTwo (ε : ℝ) :
    IsReversibleMeasure (nearlyPeriodicFinTwo ε) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [nearlyPeriodicFinTwo_apply]

private lemma nearlyPeriodicFinTwo_pow_apply (ε : ℝ) (t : ℕ) (i j : Fin 2) :
    (nearlyPeriodicFinTwo ε ^ t) i j =
      if i = j then (1 + (2 * ε - 1) ^ t) / 2 else (1 - (2 * ε - 1) ^ t) / 2 := by
  induction t generalizing i j with
  | zero =>
    fin_cases i <;> fin_cases j <;> norm_num [pow_zero, Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ', Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      norm_num [ih, nearlyPeriodicFinTwo_apply] <;> ring

private lemma maxTvDist_nearlyPeriodicFinTwo {ε : ℝ} (h1 : ε ≤ 1 / 2) (t : ℕ) :
    (nearlyPeriodicFinTwo ε).maxTvDist (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) t =
      (1 / 2 : ℝ) * (1 - 2 * ε) ^ t := by
  rw [maxTvDist_eq_sup']
  have hrow (x : Fin 2) :
      tvDistVec (((nearlyPeriodicFinTwo ε) ^ t) x) (fun _ : Fin 2 ↦ (1 / 2 : ℝ)) =
        (1 / 2 : ℝ) * (1 - 2 * ε) ^ t := by
    have hpow_neg : -(2 * ε - 1) = 1 - 2 * ε := by ring
    have habs_eq : |(2 * ε - 1) ^ t| = (1 - 2 * ε) ^ t := by
      rw [abs_pow, abs_of_nonpos (by linarith), hpow_neg]
    fin_cases x
    · rw [tvDistVec_apply, Fin.sum_univ_two]
      norm_num [nearlyPeriodicFinTwo_pow_apply]
      have h00 : (1 + (2 * ε - 1) ^ t) / 2 - 1 / 2 = (2 * ε - 1) ^ t / 2 := by ring
      have h01 : (1 - (2 * ε - 1) ^ t) / 2 - 1 / 2 = -((2 * ε - 1) ^ t / 2) := by ring
      rw [h00, h01, abs_neg, abs_div, abs_two, habs_eq]
      ring
    · rw [tvDistVec_apply, Fin.sum_univ_two]
      norm_num [nearlyPeriodicFinTwo_pow_apply]
      have h10 : (1 - (2 * ε - 1) ^ t) / 2 - 1 / 2 = -((2 * ε - 1) ^ t / 2) := by ring
      have h11 : (1 + (2 * ε - 1) ^ t) / 2 - 1 / 2 = (2 * ε - 1) ^ t / 2 := by ring
      rw [h10, h11, abs_neg, abs_div, abs_two, habs_eq]
      ring
  simp_rw [hrow]
  exact Finset.sup'_const Finset.univ_nonempty _

/-- **Laziness is necessary for the mixing-time upper bound $t_{\mathrm{mix}}(1/4) \le
C\,\mathrm{hit}_{1/4}(P)$ even among primitive reversible chains**: for every $C \in \mathbb{R}$,
the nearly-periodic chain $(1 - \varepsilon) Q + \varepsilon I$ on two states (with small
$\varepsilon > 0$) is primitive, reversible, and mixes at level $1/4$, yet violates laziness and
satisfies $C\,\mathrm{hit}_{1/4}(P) < t_{\mathrm{mix}}(P, \pi, 1/4)$. -/
theorem exists_primitive_reversible_mixingTime_gt_mul_maxHittingTime (C : ℝ) :
    ∃ (S : Type) (_ : Fintype S) (_ : DecidableEq S) (P : Matrix S S ℝ) (π : S → ℝ)
      (hP : IsStochasticMatrix P),
      P.IsPrimitive ∧ IsReversibleMeasure P π ∧ IsProbDist π ∧
      ¬ (∀ x : S, 1 / 2 ≤ P x x) ∧
      (∃ t : ℕ, P.maxTvDist π t ≤ 1 / 4) ∧
      maxHittingTime P hP π (1 / 4) ≠ ⊤ ∧
      C * (maxHittingTime P hP π (1 / 4)).toReal < (P.mixingTime π (1 / 4) : ℝ) := by
  set N : ℕ := Nat.floor (max (2 * C) 0) + 1
  have hN1 : 1 ≤ N := Nat.succ_le_succ (Nat.zero_le _)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have h2C_lt_N : 2 * C < (N : ℝ) := by
    have hlt : max (2 * C) 0 < (N : ℝ) := by
      simpa [N] using Nat.lt_floor_add_one (max (2 * C) 0)
    exact (le_max_left _ _).trans_lt hlt
  set ε : ℝ := 1 / (8 * (N : ℝ))
  have hε_pos : 0 < ε := by positivity
  have hε_lt_quarter : ε < 1 / 4 := by
    have h8N : (4 : ℝ) < 8 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hε_lt_half : ε < 1 / 2 := by linarith
  have hε_lt_one : ε < 1 := by linarith
  let P := nearlyPeriodicFinTwo ε
  let π : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hP := isStochasticMatrix_nearlyPeriodicFinTwo hε_pos.le hε_lt_one.le
  have hPrim := isPrimitive_nearlyPeriodicFinTwo hε_pos hε_lt_one
  have hRev := isReversibleMeasure_nearlyPeriodicFinTwo ε
  have hπ : IsProbDist π := ⟨fun _ ↦ by norm_num, by norm_num [π, Fin.sum_univ_two]⟩
  have hstat : IsStationaryMeasure P π := hRev.isStationaryMeasure hP
  have hmix_ex : ∃ t : ℕ, P.maxTvDist π t ≤ 1 / 4 :=
    ⟨P.mixingTime π (1 / 4), hPrim.maxTvDist_mixingTime_le hP hstat hπ (by norm_num)⟩
  have hhit_eq : maxHittingTime P hP π (1 / 4) = ENNReal.ofReal (1 / (1 - ε)) :=
    maxHittingTime_finTwo_quarter hP (by linarith)
      (by simp [nearlyPeriodicFinTwo_apply]) (by simp [nearlyPeriodicFinTwo_apply])
  have hhit_ne : maxHittingTime P hP π (1 / 4) ≠ ⊤ := by
    rw [hhit_eq]
    exact ENNReal.ofReal_ne_top
  have hhit_toReal : (maxHittingTime P hP π (1 / 4)).toReal = 1 / (1 - ε) := by
    rw [hhit_eq, ENNReal.toReal_ofReal (by positivity)]
  have hhit_le_two : (maxHittingTime P hP π (1 / 4)).toReal ≤ 2 := by
    rw [hhit_toReal, div_le_iff₀ (by linarith)]
    linarith
  have hbern : (3 / 4 : ℝ) ≤ (1 - 2 * ε) ^ N := by
    have h1 := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ -(2 * ε)) N
    have hsub : 1 + -(2 * ε) = 1 - 2 * ε := by ring
    have hprod : (N : ℝ) * -(2 * ε) = -(1 / 4) := by
      dsimp only [ε]
      field_simp [hN_pos.ne']
      ring
    rw [hsub, hprod] at h1
    linarith
  have htv_N : 1 / 4 < P.maxTvDist π N := by
    rw [maxTvDist_nearlyPeriodicFinTwo hε_lt_half.le N]
    linarith
  have hN_lt_mix : N < P.mixingTime π (1 / 4) := by
    by_contra hle
    have hmix_le : P.mixingTime π (1 / 4) ≤ N := Nat.le_of_not_lt hle
    have hanti := maxTvDist_antitone hP hstat hmix_le
    have hmix_tv := hPrim.maxTvDist_mixingTime_le hP hstat hπ (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  have hN_lt_mix_real : (N : ℝ) < (P.mixingTime π (1 / 4) : ℝ) := by exact_mod_cast hN_lt_mix
  have hC_bound : C * (maxHittingTime P hP π (1 / 4)).toReal ≤ (N : ℝ) := by
    by_cases hC0 : 0 ≤ C
    · calc C * (maxHittingTime P hP π (1 / 4)).toReal
          ≤ C * 2 := mul_le_mul_of_nonneg_left hhit_le_two hC0
        _ = 2 * C := by ring
        _ ≤ (N : ℝ) := h2C_lt_N.le
    · have hhit_nn : 0 ≤ (maxHittingTime P hP π (1 / 4)).toReal := ENNReal.toReal_nonneg
      have hneg : C * (maxHittingTime P hP π (1 / 4)).toReal ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hC0) hhit_nn
      exact hneg.trans hN_pos.le
  refine ⟨Fin 2, inferInstance, inferInstance, P, π, hP, hPrim, hRev, hπ, ?_, hmix_ex,
    hhit_ne, hC_bound.trans_lt hN_lt_mix_real⟩
  intro hLazy
  have h0 := hLazy 0
  simp only [P, nearlyPeriodicFinTwo_apply, ↓reduceIte] at h0
  linarith

end BaseCasesAndSharpness

end

end PaperLib.Probability.MarkovChain

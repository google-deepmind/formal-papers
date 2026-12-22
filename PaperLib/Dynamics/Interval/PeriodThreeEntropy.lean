/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Interval.Horseshoe.SymbolicEntropy
public import Mathlib.NumberTheory.Real.GoldenRatio

import PaperLib.Dynamics.Interval.Covering
import Mathlib.Dynamics.TopologicalEntropy.Semiconj
import Mathlib.Dynamics.TopologicalEntropy.Subset
import Mathlib.Topology.Order.IntermediateValue

/-!
# Golden-Ratio Topological Entropy Lower Bound for Period-Three Interval Maps

This module establishes the sharp Block--Guckenheimer--Misiurewicz--Young (BGMY) topological
entropy lower bound for continuous real interval maps admitting a point of minimal period $3$,
together with non-vacuity and sharpness witnesses under standard Lean axioms:

1. **Globally continuous maps**: if $f : \mathbb{R} \to \mathbb{R}$ is continuous and
   $x_0 \in [u, w]$ has minimal period $3$ with $f(x_0), f^{[2]}(x_0) \in [u, w]$, then
   $\log \varphi \le h_{\mathrm{top}}(f; [u, w])$, where $\varphi = (1 + \sqrt{5}) / 2$ is the
   golden ratio (`Dynamics.le_coverEntropy_goldenRatio_of_minimalPeriod_three`).
2. **Interval self-maps**: if $f$ is continuous on $[u, w]$ with $f([u, w]) \subseteq [u, w]$
   and $x_0 \in [u, w]$ has minimal period $3$, then
   $\log \varphi \le h_{\mathrm{top}}(f; [u, w])$
   (`Dynamics.le_coverEntropy_goldenRatio_of_minimalPeriod_three_of_mapsTo`).
3. **Concrete witnesses**: the piecewise-affine period-$3$ map $x \mapsto \min(x + 1, 4 - 2x)$
   on $[0, 2]$ attains minimal period $3$ at $x_0 = 0$ and satisfies the $\log \varphi$ lower
   bound (`Dynamics.exists_minimalPeriod_three_coverEntropy_ge_log_goldenRatio_real`), whereas the
   identity map on $[0, 2]$ has nonpositive topological entropy and fails the bound
   (`Dynamics.exists_continuous_not_le_coverEntropy_goldenRatio_real`).

## Main declarations

- `Dynamics.le_coverEntropy_goldenRatio_of_minimalPeriod_three`: $\log \varphi$ entropy lower
  bound for globally continuous real maps with a period-$3$ orbit inside $[u, w]$.
- `Dynamics.le_coverEntropy_goldenRatio_of_minimalPeriod_three_of_mapsTo`: $\log \varphi$
  entropy lower bound for continuous interval self-maps of $[u, w]$ with a period-$3$ point.
- `Dynamics.exists_minimalPeriod_three_coverEntropy_ge_log_goldenRatio_real`: concrete period-$3$
  witness on $[0, 2]$.
- `Dynamics.exists_continuous_not_le_coverEntropy_goldenRatio_real`: sharpness witness via the
  identity map on $[0, 2]$.

## References

* Jakub Bielawski, Thiparat Chotibut, Fryderyk Falniowski, Michal Misiurewicz, Georgios
  Piliouras, *Unpredictable dynamics in congestion games: memory loss can prevent chaos*,
  arXiv:2201.10992 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace Dynamics

open Filter Set Function
open scoped ENNReal Topology Uniformity

section SortedPullback

private structure SortedIntervals (c d : ℝ) where
  n : ℕ
  lo : Fin n → ℝ
  hi : Fin n → ℝ
  le_lo : ∀ i : Fin n, c ≤ lo i
  lo_lt_hi : ∀ i : Fin n, lo i < hi i
  hi_le : ∀ i : Fin n, hi i ≤ d
  hi_le_lo : ∀ {i j : Fin n}, i < j → hi i ≤ lo j

private def SortedIntervals.empty (c d : ℝ) : SortedIntervals c d where
  n := 0
  lo := Fin.elim0
  hi := Fin.elim0
  le_lo i := Fin.elim0 i
  lo_lt_hi i := Fin.elim0 i
  hi_le i := Fin.elim0 i
  hi_le_lo {i} := Fin.elim0 i

private def SortedIntervals.singleton {c d : ℝ} (hcd : c < d) : SortedIntervals c d where
  n := 1
  lo _ := c
  hi _ := d
  le_lo _ := le_rfl
  lo_lt_hi _ := hcd
  hi_le _ := le_rfl
  hi_le_lo {i j} hij := by omega

private def SortedIntervals.mono {a a' b' b : ℝ} (ha : a ≤ a') (hb : b' ≤ b)
    (S : SortedIntervals a' b') : SortedIntervals a b where
  n := S.n
  lo := S.lo
  hi := S.hi
  le_lo i := ha.trans (S.le_lo i)
  lo_lt_hi i := S.lo_lt_hi i
  hi_le i := (S.hi_le i).trans hb
  hi_le_lo hij := S.hi_le_lo hij

private def SortedIntervals.append {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (S₁ : SortedIntervals a b) (S₂ : SortedIntervals b c) : SortedIntervals a c where
  n := S₁.n + S₂.n
  lo i := if h : i.val < S₁.n then S₁.lo ⟨i.val, h⟩ else S₂.lo ⟨i.val - S₁.n, by omega⟩
  hi i := if h : i.val < S₁.n then S₁.hi ⟨i.val, h⟩ else S₂.hi ⟨i.val - S₁.n, by omega⟩
  le_lo i := by
    split_ifs with h
    · exact S₁.le_lo ⟨i.val, h⟩
    · exact hab.trans (S₂.le_lo ⟨i.val - S₁.n, by omega⟩)
  lo_lt_hi i := by
    split_ifs with h
    · exact S₁.lo_lt_hi ⟨i.val, h⟩
    · exact S₂.lo_lt_hi ⟨i.val - S₁.n, by omega⟩
  hi_le i := by
    split_ifs with h
    · exact (S₁.hi_le ⟨i.val, h⟩).trans hbc
    · exact S₂.hi_le ⟨i.val - S₁.n, by omega⟩
  hi_le_lo {i j} hij := by
    split_ifs with hi hj hj
    · exact S₁.hi_le_lo (show (⟨i.val, hi⟩ : Fin S₁.n) < ⟨j.val, hj⟩ from hij)
    · exact (S₁.hi_le ⟨i.val, hi⟩).trans (S₂.le_lo ⟨j.val - S₁.n, by omega⟩)
    · exfalso; omega
    · exact S₂.hi_le_lo (show (⟨i.val - S₁.n, by omega⟩ : Fin S₂.n) < ⟨j.val - S₁.n, by omega⟩ from
        by simp only [Fin.lt_def]; omega)

private lemma SortedIntervals.forall_append {a b c : ℝ} {hab : a ≤ b} {hbc : b ≤ c}
    {S₁ : SortedIntervals a b} {S₂ : SortedIntervals b c} {P : ℝ → ℝ → Prop}
    (h₁ : ∀ i : Fin S₁.n, P (S₁.lo i) (S₁.hi i))
    (h₂ : ∀ j : Fin S₂.n, P (S₂.lo j) (S₂.hi j)) :
    ∀ i : Fin (S₁.append hab hbc S₂).n,
      P ((S₁.append hab hbc S₂).lo i) ((S₁.append hab hbc S₂).hi i) := by
  intro i
  dsimp only [SortedIntervals.append]
  split_ifs with h
  · exact h₁ ⟨i.val, h⟩
  · exact h₂ ⟨i.val - S₁.n, by omega⟩

private lemma exists_pullback_of_eq {f : ℝ → ℝ} (hf : Continuous f) :
    ∀ (m : ℕ) {a' b' c d : ℝ}, a' ≤ b' → f a' = c → f b' = d →
      ∀ (S : SortedIntervals c d), S.n = m →
      ∃ T : SortedIntervals a' b', T.n = m ∧
        ∀ i : Fin T.n, ∃ j : Fin S.n, IntervalCovers f (T.lo i) (T.hi i) (S.lo j) (S.hi j) := by
  intro m
  induction m with
  | zero =>
    intro a' b' c d _ _ _ S _
    exact ⟨SortedIntervals.empty a' b', rfl, fun i ↦ Fin.elim0 i⟩
  | succ m ih =>
    intro a' b' c d hab' hfa' hfb' S hm
    let i₀ : Fin S.n := ⟨0, by omega⟩
    let c₀ : ℝ := S.lo i₀
    let d₀ : ℝ := S.hi i₀
    have hc₀ : c ≤ c₀ := S.le_lo i₀
    have hc₀d₀ : c₀ < d₀ := S.lo_lt_hi i₀
    have hd₀ : d₀ ≤ d := S.hi_le i₀
    let B : Set ℝ := Icc a' b' ∩ f ⁻¹' {d₀}
    have hBcl : IsClosed B := isClosed_Icc.inter (isClosed_singleton.preimage hf)
    have hBbdd : BddBelow B := bddBelow_Icc.mono inter_subset_left
    have hBne : B.Nonempty := by
      have hd₀_mem : d₀ ∈ Icc (f a') (f b') := ⟨hfa'.symm ▸ hc₀.trans hc₀d₀.le, hfb'.symm ▸ hd₀⟩
      obtain ⟨x, hx, hfx⟩ := intermediate_value_Icc hab' hf.continuousOn hd₀_mem
      exact ⟨x, hx, hfx⟩
    let b₀' : ℝ := sInf B
    have hb₀_mem : b₀' ∈ B := hBcl.csInf_mem hBne hBbdd
    have ha'b₀ : a' ≤ b₀' := hb₀_mem.1.1
    have hb₀b' : b₀' ≤ b' := hb₀_mem.1.2
    have hfb₀ : f b₀' = d₀ := hb₀_mem.2
    have ha'_lt_b₀ : a' < b₀' :=
      ha'b₀.lt_of_ne fun hEq ↦ by linarith [hEq ▸ hfa', hfb₀, hc₀, hc₀d₀]
    let S_tail : SortedIntervals d₀ d :=
      { n := m
        lo := fun k ↦ S.lo ⟨k.val + 1, by omega⟩
        hi := fun k ↦ S.hi ⟨k.val + 1, by omega⟩
        le_lo := fun k ↦ S.hi_le_lo (show i₀ < ⟨k.val + 1, by omega⟩ from by
          simp only [Fin.lt_def, i₀]; omega)
        lo_lt_hi := fun k ↦ S.lo_lt_hi ⟨k.val + 1, by omega⟩
        hi_le := fun k ↦ S.hi_le ⟨k.val + 1, by omega⟩
        hi_le_lo := fun {k l} hkl ↦ S.hi_le_lo (show (⟨k.val + 1, by omega⟩ : Fin S.n) <
          ⟨l.val + 1, by omega⟩ from by simp only [Fin.lt_def] at hkl ⊢; omega) }
    obtain ⟨T_tail, hTn, hTcov⟩ := ih hb₀b' hfb₀ hfb' S_tail rfl
    let T_head : SortedIntervals a' b₀' := SortedIntervals.singleton ha'_lt_b₀
    let T_join := T_head.append ha'_lt_b₀.le hb₀b' T_tail
    have hjoin_n : T_join.n = 1 + T_tail.n := rfl
    refine ⟨T_join, by rw [hjoin_n, hTn]; omega, fun i ↦ ?_⟩
    dsimp only [T_join, SortedIntervals.append]
    split_ifs with hi0
    · refine ⟨i₀, intervalCovers_of_le_of_le ha'_lt_b₀.le hc₀d₀.le hf.continuousOn
        (hfa' ▸ hc₀) hfb₀.ge⟩
    · have hi_lt : i.val < 1 + T_tail.n := hjoin_n ▸ i.isLt
      obtain ⟨j', hj'⟩ := hTcov ⟨i.val - 1, by omega⟩
      have hj'lt : j'.val < m := j'.isLt
      exact ⟨⟨j'.val + 1, by omega⟩, hj'⟩

private lemma exists_pullback_of_rev {f : ℝ → ℝ} (hf : Continuous f) {a' b' c d : ℝ}
    (hab' : a' ≤ b') (hfa' : f a' = d) (hfb' : f b' = c) (S : SortedIntervals c d) :
    ∃ T : SortedIntervals a' b', T.n = S.n ∧
      ∀ i : Fin T.n, ∃ j : Fin S.n, IntervalCovers f (T.lo i) (T.hi i) (S.lo j) (S.hi j) := by
  let S_rev : SortedIntervals (-d) (-c) :=
    { n := S.n
      lo := fun k ↦ -S.hi (Fin.rev k)
      hi := fun k ↦ -S.lo (Fin.rev k)
      le_lo := fun k ↦ neg_le_neg (S.hi_le (Fin.rev k))
      lo_lt_hi := fun k ↦ neg_lt_neg (S.lo_lt_hi (Fin.rev k))
      hi_le := fun k ↦ neg_le_neg (S.le_lo (Fin.rev k))
      hi_le_lo := fun {i j} hij ↦ neg_le_neg (S.hi_le_lo (Fin.rev_lt_rev.mpr hij)) }
  obtain ⟨T, hTn, hTcov⟩ := exists_pullback_of_eq (continuous_neg.comp hf) S.n hab'
    (by simp [hfa']) (by simp [hfb']) S_rev rfl
  refine ⟨T, hTn, fun i ↦ ?_⟩
  obtain ⟨j, hj⟩ := hTcov i
  refine ⟨Fin.rev j, hj.le_left, (S.lo_lt_hi (Fin.rev j)).le, fun y hy ↦ ?_⟩
  obtain ⟨x, hx, hfx⟩ := hj.subset_image (⟨neg_le_neg hy.2, neg_le_neg hy.1⟩ :
    -y ∈ Icc (S_rev.lo j) (S_rev.hi j))
  dsimp only [Function.comp_apply] at hfx
  exact ⟨x, hx, by linarith⟩

private lemma SortedIntervals.exists_pullback {f : ℝ → ℝ} {a b c d : ℝ} (hf : Continuous f)
    (hcov : IntervalCovers f a b c d) (S : SortedIntervals c d) :
    ∃ T : SortedIntervals a b, T.n = S.n ∧
      ∀ i : Fin T.n, ∃ j : Fin S.n, IntervalCovers f (T.lo i) (T.hi i) (S.lo j) (S.hi j) := by
  obtain ⟨a', b', haa', ha'b', hb'b, _, _, h_end⟩ := hcov.exists_exact_subinterval hf.continuousOn
  rcases h_end with ⟨hfa', hfb'⟩ | ⟨hfa', hfb'⟩
  · obtain ⟨T, hTn, hTcov⟩ := exists_pullback_of_eq hf S.n ha'b' hfa' hfb' S rfl
    exact ⟨T.mono haa' hb'b, hTn, hTcov⟩
  · obtain ⟨T, hTn, hTcov⟩ := exists_pullback_of_rev hf ha'b' hfa' hfb' S
    exact ⟨T.mono haa' hb'b, hTn, hTcov⟩

end SortedPullback

section AscendingPeriodThree

private structure StepState (f : ℝ → ℝ) (x₁ x₂ p x₃ : ℝ) (n : ℕ) where
  AL : SortedIntervals x₁ x₂
  AM : SortedIntervals x₂ p
  AR : SortedIntervals p x₃
  covL : ∀ i : Fin AL.n, IntervalCovers (f^[n]) (AL.lo i) (AL.hi i) p x₃
  covM : ∀ i : Fin AM.n, IntervalCovers (f^[n]) (AM.lo i) (AM.hi i) p x₃
  covR : ∀ i : Fin AR.n, IntervalCovers (f^[n]) (AR.lo i) (AR.hi i) p x₃

private lemma exists_nextState {f : ℝ → ℝ} (hf : Continuous f) {x₁ x₂ p x₃ : ℝ}
    (h12 : x₁ < x₂) (h2p : x₂ < p) (hp3 : p < x₃)
    (covL_step : IntervalCovers f x₁ x₂ x₂ x₃)
    (covM_step : IntervalCovers f x₂ p p x₃)
    (covR_step : IntervalCovers f p x₃ x₁ p)
    {n : ℕ} (st : StepState f x₁ x₂ p x₃ n) :
    ∃ st' : StepState f x₁ x₂ p x₃ (n + 1),
      st'.AL.n = st.AM.n + st.AR.n ∧
      st'.AM.n = st.AR.n ∧
      st'.AR.n = st.AL.n + st.AM.n := by
  let S_MR := st.AM.append h2p.le hp3.le st.AR
  have hcov_MR : ∀ i : Fin S_MR.n, IntervalCovers (f^[n]) (S_MR.lo i) (S_MR.hi i) p x₃ :=
    SortedIntervals.forall_append
      (P := fun u v ↦ IntervalCovers (f^[n]) u v p x₃) st.covM st.covR
  obtain ⟨AL', hALn, hALcov⟩ := S_MR.exists_pullback hf covL_step
  obtain ⟨AM', hAMn, hAMcov⟩ := st.AR.exists_pullback hf covM_step
  let S_LM := st.AL.append h12.le h2p.le st.AM
  have hcov_LM : ∀ i : Fin S_LM.n, IntervalCovers (f^[n]) (S_LM.lo i) (S_LM.hi i) p x₃ :=
    SortedIntervals.forall_append
      (P := fun u v ↦ IntervalCovers (f^[n]) u v p x₃) st.covL st.covM
  obtain ⟨AR', hARn, hARcov⟩ := S_LM.exists_pullback hf covR_step
  have lift : ∀ {u v c d : ℝ}, IntervalCovers f u v c d → IntervalCovers (f^[n]) c d p x₃ →
      IntervalCovers (f^[n + 1]) u v p x₃ := fun {u v c d} h1 hn ↦ by
    rw [Nat.add_comm n 1]
    exact (show IntervalCovers (f^[1]) u v c d from by simpa using h1).iterate_add hn
  refine ⟨⟨AL', AM', AR', fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, hALn, hAMn, hARn⟩
  · obtain ⟨j, hj⟩ := hALcov i; exact lift hj (hcov_MR j)
  · obtain ⟨j, hj⟩ := hAMcov i; exact lift hj (st.covR j)
  · obtain ⟨j, hj⟩ := hARcov i; exact lift hj (hcov_LM j)

private noncomputable def stepStateSeq {f : ℝ → ℝ} (hf : Continuous f) {x₁ x₂ p x₃ : ℝ}
    (h12 : x₁ < x₂) (h2p : x₂ < p) (hp3 : p < x₃)
    (covL_step : IntervalCovers f x₁ x₂ x₂ x₃)
    (covM_step : IntervalCovers f x₂ p p x₃)
    (covR_step : IntervalCovers f p x₃ x₁ p) : ∀ n : ℕ, StepState f x₁ x₂ p x₃ n
  | 0 =>
    { AL := SortedIntervals.empty x₁ x₂
      AM := SortedIntervals.empty x₂ p
      AR := SortedIntervals.singleton hp3
      covL := fun i ↦ Fin.elim0 i
      covM := fun i ↦ Fin.elim0 i
      covR := fun _ ↦ ⟨hp3.le, hp3.le, by
        dsimp only [SortedIntervals.singleton]; simp⟩ }
  | n + 1 =>
    (exists_nextState hf h12 h2p hp3 covL_step covM_step covR_step
      (stepStateSeq hf h12 h2p hp3 covL_step covM_step covR_step n)).choose

private lemma stepStateSeq_counts {f : ℝ → ℝ} (hf : Continuous f) {x₁ x₂ p x₃ : ℝ}
    (h12 : x₁ < x₂) (h2p : x₂ < p) (hp3 : p < x₃)
    (covL_step : IntervalCovers f x₁ x₂ x₂ x₃)
    (covM_step : IntervalCovers f x₂ p p x₃)
    (covR_step : IntervalCovers f p x₃ x₁ p) :
    ∀ n : ℕ,
      (stepStateSeq hf h12 h2p hp3 covL_step covM_step covR_step n).AL.n = Nat.fib n ∧
      (stepStateSeq hf h12 h2p hp3 covL_step covM_step covR_step (n + 1)).AR.n ≥ Nat.fib n := by
  let S := stepStateSeq hf h12 h2p hp3 covL_step covM_step covR_step
  have hspec : ∀ k : ℕ, (S (k + 1)).AL.n = (S k).AM.n + (S k).AR.n ∧
      (S (k + 1)).AM.n = (S k).AR.n ∧
      (S (k + 1)).AR.n = (S k).AL.n + (S k).AM.n := fun k ↦
    (exists_nextState hf h12 h2p hp3 covL_step covM_step covR_step (S k)).choose_spec
  have hfib : ∀ k : ℕ, (S k).AL.n = Nat.fib k ∧ (S (k + 1)).AL.n = Nat.fib (k + 1) := by
    intro k
    induction k with
    | zero =>
      have h0L : (S 0).AL.n = 0 := rfl
      have h0M : (S 0).AM.n = 0 := rfl
      have h0R : (S 0).AR.n = 1 := rfl
      have h1L : (S 1).AL.n = 1 := by rw [(hspec 0).1, h0M, h0R]
      exact ⟨h0L, h1L⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      have hL2 : (S (k + 2)).AL.n = (S (k + 1)).AM.n + (S (k + 1)).AR.n := (hspec (k + 1)).1
      have hM1 : (S (k + 1)).AM.n = (S k).AR.n := (hspec k).2.1
      have hR1 : (S (k + 1)).AR.n = (S k).AL.n + (S k).AM.n := (hspec k).2.2
      have hL1 : (S (k + 1)).AL.n = (S k).AM.n + (S k).AR.n := (hspec k).1
      rw [hL2, hM1, hR1, Nat.fib_add_two]
      omega
  intro n
  refine ⟨(hfib n).1, ?_⟩
  rw [(hspec n).2.2, (hfib n).1]
  exact Nat.le_add_right _ _

private lemma tendsto_log_fib_div_two_div_succ :
    Tendsto (fun n : ℕ ↦ Real.log ((Nat.fib n : ℝ) / 2) / ((n : ℝ) + 1))
      atTop (nhds (Real.log Real.goldenRatio)) := by
  let φ : ℝ := Real.goldenRatio
  let ψ : ℝ := Real.goldenConj
  have hφ_pos : 0 < φ := Real.goldenRatio_pos
  have hφ_ne : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hψ_lt : |ψ / φ| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hφ_ne), abs_of_pos hφ_pos]
    have h1 : -1 < ψ := Real.neg_one_lt_goldenConj
    have h2 : ψ < 0 := Real.goldenConj_neg
    have h3 : 1 < φ := Real.one_lt_goldenRatio
    have h4 : |ψ| < 1 := abs_lt.mpr ⟨h1, by linarith⟩
    linarith
  have hpow : Tendsto (fun n : ℕ ↦ (ψ / φ) ^ n) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_iff.mpr hψ_lt
  have hsqrt5 : 0 < √5 := Real.sqrt_pos.mpr (by norm_num)
  have hcorr_tend : Tendsto (fun n : ℕ ↦ (1 - (ψ / φ) ^ n) / (2 * √5))
      atTop (nhds ((1 - 0) / (2 * √5))) :=
    (tendsto_const_nhds.sub hpow).div_const (2 * √5)
  have hlim_ne : (1 - (0 : ℝ)) / (2 * √5) ≠ 0 := by positivity
  have hlog_corr : Tendsto (fun n : ℕ ↦ Real.log ((1 - (ψ / φ) ^ n) / (2 * √5)))
      atTop (nhds (Real.log ((1 - 0) / (2 * √5)))) :=
    (Real.continuousAt_log hlim_ne).tendsto.comp hcorr_tend
  have hinv_tend : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hterm2 : Tendsto (fun n : ℕ ↦ Real.log ((1 - (ψ / φ) ^ n) / (2 * √5)) / ((n : ℝ) + 1))
      atTop (nhds (Real.log ((1 - 0) / (2 * √5)) * 0)) := by
    simpa only [div_eq_mul_inv] using hlog_corr.mul hinv_tend
  have hratio : Tendsto (fun n : ℕ ↦ (n : ℝ) / ((n : ℝ) + 1)) atTop (nhds 1) := by
    have hsub : ∀ n : ℕ, (n : ℝ) / ((n : ℝ) + 1) = 1 - ((n : ℝ) + 1)⁻¹ := fun n ↦ by
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp; ring
    simpa only [hsub, sub_zero] using tendsto_const_nhds.sub hinv_tend
  have hterm1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) * Real.log φ)
      atTop (nhds (1 * Real.log φ)) := hratio.mul_const (Real.log φ)
  have hsum : Tendsto (fun n : ℕ ↦
      ((n : ℝ) / ((n : ℝ) + 1)) * Real.log φ +
        Real.log ((1 - (ψ / φ) ^ n) / (2 * √5)) / ((n : ℝ) + 1))
      atTop (nhds (1 * Real.log φ + Real.log ((1 - 0) / (2 * √5)) * 0)) :=
    hterm1.add hterm2
  rw [one_mul, mul_zero, add_zero] at hsum
  refine hsum.congr' (eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have hfib_pos : 0 < (Nat.fib n : ℝ) / 2 := by
    have : 0 < Nat.fib n := Nat.fib_pos.mpr (by omega)
    positivity
  have heq : (Nat.fib n : ℝ) / 2 = φ ^ n * ((1 - (ψ / φ) ^ n) / (2 * √5)) := by
    have hbinet : (Nat.fib n : ℝ) = (φ ^ n - ψ ^ n) / √5 := Real.coe_fib_eq n
    have hmul_pow : φ ^ n * (ψ / φ) ^ n = ψ ^ n := by
      rw [← mul_pow, show φ * (ψ / φ) = ψ from mul_div_cancel₀ _ hφ_ne]
    rw [hbinet, ← hmul_pow]
    ring
  have hφn_pos : 0 < φ ^ n := pow_pos hφ_pos n
  have hcorr_pos : 0 < (1 - (ψ / φ) ^ n) / (2 * √5) := by
    nlinarith [heq, hfib_pos, hφn_pos]
  dsimp only
  rw [heq, Real.log_mul hφn_pos.ne' hcorr_pos.ne', Real.log_pow]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

private lemma le_coverEntropy_goldenRatio_of_cycle_up {f : ℝ → ℝ} (hf : Continuous f)
    {x₁ x₂ x₃ : ℝ} (h12 : x₁ < x₂) (h23 : x₂ < x₃)
    (hf1 : f x₁ = x₂) (hf2 : f x₂ = x₃) (hf3 : f x₃ = x₁) :
    ((Real.log Real.goldenRatio : ℝ) : EReal) ≤ coverEntropy f (Icc x₁ x₃) := by
  have hx13 : x₁ < x₃ := h12.trans h23
  obtain ⟨p, hp_mem, hfp⟩ :=
    exists_mem_Icc_isFixedPt hf.continuousOn h23.le (hf2 ▸ h23.le) (hf3 ▸ hx13.le)
  have h2p : x₂ < p := hp_mem.1.lt_of_ne fun hEq ↦ h23.ne ((hEq.symm ▸ hfp.eq).symm.trans hf2)
  have hp3 : p < x₃ := hp_mem.2.lt_of_ne fun hEq ↦ hx13.ne' ((hEq ▸ hfp.eq).symm.trans hf3)
  have covL : IntervalCovers f x₁ x₂ x₂ x₃ :=
    intervalCovers_of_le_of_le h12.le h23.le hf.continuousOn hf1.le hf2.ge
  have covM : IntervalCovers f x₂ p p x₃ :=
    intervalCovers_of_ge_of_ge h2p.le hp3.le hf.continuousOn hfp.eq.le hf2.ge
  have covR : IntervalCovers f p x₃ x₁ p :=
    intervalCovers_of_ge_of_ge hp3.le (h12.trans h2p).le hf.continuousOn hf3.le hfp.eq.ge
  let S := stepStateSeq hf h12 h2p hp3 covL covM covR
  have hcounts := stepStateSeq_counts hf h12 h2p hp3 covL covM covR
  have hbound : ∀ n ≥ 1,
      ((Real.log ((Nat.fib n : ℝ) / 2) / ((n : ℝ) + 1) : ℝ) : EReal) ≤
        coverEntropy f (Icc x₁ x₃) := by
    intro n hn
    let R_fam := (S (n + 1)).AR
    have hfib_le_z : Nat.fib n ≤ R_fam.n := (hcounts n).2
    have hfib_pos : 1 ≤ Nat.fib n := Nat.fib_pos.mpr (by omega)
    let m : ℕ := (R_fam.n + 1) / 2
    have hm_def : m = (R_fam.n + 1) / 2 := rfl
    have hm_pos : 1 ≤ m := by omega
    let _ : Nonempty (Fin m) := ⟨⟨0, by omega⟩⟩
    let a : Fin m → ℝ := fun i ↦ R_fam.lo ⟨2 * i.val, by have := i.isLt; omega⟩
    let b : Fin m → ℝ := fun i ↦ R_fam.hi ⟨2 * i.val, by have := i.isLt; omega⟩
    have hdisj_lt : ∀ {i j : Fin m}, i < j → Disjoint (Icc (a i) (b i)) (Icc (a j) (b j)) := by
      intro i j hlt
      have hi_lt : i.val < m := i.isLt
      have hj_lt : j.val < m := j.isLt
      have h1 : R_fam.hi ⟨2 * i.val, by omega⟩ ≤ R_fam.lo ⟨2 * i.val + 1, by omega⟩ :=
        R_fam.hi_le_lo (by simp only [Fin.lt_def]; omega)
      have h2 : R_fam.lo ⟨2 * i.val + 1, by omega⟩ < R_fam.hi ⟨2 * i.val + 1, by omega⟩ :=
        R_fam.lo_lt_hi _
      have h3 : R_fam.hi ⟨2 * i.val + 1, by omega⟩ ≤ R_fam.lo ⟨2 * j.val, by omega⟩ :=
        R_fam.hi_le_lo (by simp only [Fin.lt_def] at hlt ⊢; omega)
      exact disjoint_left.mpr fun z hzi hzj ↦ by
        dsimp only [a, b] at hzi hzj
        linarith [hzi.2, hzj.1, h1, h2, h3]
    have hh : IsIntervalHorseshoe (f^[n + 1]) a b := by
      refine isIntervalHorseshoe_iff.mpr ⟨?_, fun _ ↦ (hf.iterate (n + 1)).continuousOn, ?_⟩
      · intro i j hij
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · exact hdisj_lt hlt
        · exact (hdisj_lt hlt).symm
      · intro i j
        have hi_lt : i.val < m := i.isLt
        have hj_lt : j.val < m := j.isLt
        have hR : R_fam.n = (S (n + 1)).AR.n := rfl
        exact ((S (n + 1)).covR ⟨2 * i.val, by omega⟩).mono_right
          (R_fam.le_lo _) (R_fam.hi_le _) (R_fam.lo_lt_hi _).le
    have hsub : (⋃ i : Fin m, Icc (a i) (b i)) ⊆ Icc x₁ x₃ := iUnion_subset fun i ↦
      Icc_subset_Icc ((h12.trans h2p).le.trans (R_fam.le_lo _)) (R_fam.hi_le _)
    have hent := hh.le_coverEntropy_of_iterate (m := n + 1) (by omega) hsub
    simp only [Fintype.card_fin, Nat.cast_add, Nat.cast_one] at hent
    have hz_le_2m : R_fam.n ≤ 2 * m := by omega
    have hfib_div_le : (Nat.fib n : ℝ) / 2 ≤ (m : ℝ) := by
      have hcast : (Nat.fib n : ℝ) ≤ 2 * (m : ℝ) := by
        exact_mod_cast hfib_le_z.trans hz_le_2m
      linarith
    have hfib_div_pos : 0 < (Nat.fib n : ℝ) / 2 := by positivity
    have hlog_le : Real.log ((Nat.fib n : ℝ) / 2) / ((n : ℝ) + 1) ≤
        Real.log (m : ℝ) / ((n : ℝ) + 1) :=
      div_le_div_of_nonneg_right (Real.log_le_log hfib_div_pos hfib_div_le) (by positivity)
    exact (EReal.coe_le_coe_iff.mpr hlog_le).trans hent
  have htend :
      Tendsto (fun n : ℕ ↦ ((Real.log ((Nat.fib n : ℝ) / 2) / ((n : ℝ) + 1) : ℝ) : EReal))
        atTop (nhds ((Real.log Real.goldenRatio : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr tendsto_log_fib_div_two_div_succ
  exact le_of_tendsto htend (eventually_atTop.mpr ⟨1, hbound⟩)

end AscendingPeriodThree

section PeriodThreeSorting

private lemma sort_period_three_orbit {f : ℝ → ℝ} {u w x₀ : ℝ}
    (hx₀ : x₀ ∈ Icc u w) (hper : minimalPeriod f x₀ = 3)
    (horb : f x₀ ∈ Icc u w ∧ f^[2] x₀ ∈ Icc u w) :
    ∃ x₁ x₂ x₃ : ℝ, u ≤ x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ ≤ w ∧
      ((f x₁ = x₂ ∧ f x₂ = x₃ ∧ f x₃ = x₁) ∨ (f x₁ = x₃ ∧ f x₂ = x₁ ∧ f x₃ = x₂)) := by
  let y₀ := x₀; let y₁ := f x₀; let y₂ := f^[2] x₀
  have hper3 : IsPeriodicPt f 3 x₀ := hper ▸ isPeriodicPt_minimalPeriod f x₀
  have hy2 : f y₁ = y₂ := rfl
  have hy3 : f y₂ = y₀ := hper3.eq
  have hne01 : y₀ ≠ y₁ := fun hEq ↦ by
    have hfix : IsFixedPt f x₀ := hEq.symm
    have := (hfix.isPeriodicPt 1).minimalPeriod_le Nat.one_pos; omega
  have hne02 : y₀ ≠ y₂ := fun hEq ↦ by
    have hper2 : IsPeriodicPt f 2 x₀ := hEq.symm
    have := hper2.minimalPeriod_le (by omega); omega
  have hne12 : y₁ ≠ y₂ := fun hEq ↦ hne02 ((congrArg f hEq).symm.trans hy2 ▸ hy3).symm
  rcases lt_or_gt_of_ne hne01 with h01 | h10
  · rcases lt_or_gt_of_ne hne12 with h12 | h21
    · exact ⟨y₀, y₁, y₂, hx₀.1, h01, h12, horb.2.2, Or.inl ⟨rfl, hy2, hy3⟩⟩
    · rcases lt_or_gt_of_ne hne02 with h02 | h20
      · exact ⟨y₀, y₂, y₁, hx₀.1, h02, h21, horb.1.2, Or.inr ⟨rfl, hy3, hy2⟩⟩
      · exact ⟨y₂, y₀, y₁, horb.2.1, h20, h01, horb.1.2, Or.inl ⟨hy3, rfl, hy2⟩⟩
  · rcases lt_or_gt_of_ne hne12 with h12 | h21
    · rcases lt_or_gt_of_ne hne02 with h02 | h20
      · exact ⟨y₁, y₀, y₂, horb.1.1, h10, h02, horb.2.2, Or.inr ⟨hy2, rfl, hy3⟩⟩
      · exact ⟨y₁, y₂, y₀, horb.1.1, h12, h20, hx₀.2, Or.inl ⟨hy2, hy3, rfl⟩⟩
    · exact ⟨y₂, y₁, y₀, horb.2.1, h21, h10, hx₀.2, Or.inr ⟨hy3, hy2, rfl⟩⟩

end PeriodThreeSorting

section MainTheorems

/-- **BGMY period-three topological entropy bound** (globally continuous case): if
$f : \mathbb{R} \to \mathbb{R}$ is continuous and $x_0 \in [u, w]$ has minimal period $3$ with
$f(x_0), f^{[2]}(x_0) \in [u, w]$, then $\log \varphi \le h_{\mathrm{top}}(f; [u, w])$ and
$0 < \log \varphi$, where $\varphi = (1 + \sqrt{5}) / 2$ is the golden ratio. -/
theorem le_coverEntropy_goldenRatio_of_minimalPeriod_three {f : ℝ → ℝ} {u w x₀ : ℝ}
    (hf : Continuous f) (hx₀ : x₀ ∈ Set.Icc u w) (hper : Function.minimalPeriod f x₀ = 3)
    (horb : f x₀ ∈ Set.Icc u w ∧ (f^[2]) x₀ ∈ Set.Icc u w) :
    ((Real.log Real.goldenRatio : ℝ) : EReal) ≤ coverEntropy f (Set.Icc u w) ∧
      0 < Real.log Real.goldenRatio := by
  refine ⟨?_, Real.log_pos Real.one_lt_goldenRatio⟩
  obtain ⟨x₁, x₂, x₃, hux₁, h12, h23, hx₃w, hcyc⟩ := sort_period_three_orbit hx₀ hper horb
  have hmono := coverEntropy_monotone f (Icc_subset_Icc hux₁ hx₃w)
  rcases hcyc with ⟨hf1, hf2, hf3⟩ | ⟨hf1, hf2, hf3⟩
  · exact (le_coverEntropy_goldenRatio_of_cycle_up hf h12 h23 hf1 hf2 hf3).trans hmono
  · let g : ℝ → ℝ := fun x ↦ -f (-x)
    have hg : Continuous g := continuous_neg.comp (hf.comp continuous_neg)
    have hge : ((Real.log Real.goldenRatio : ℝ) : EReal) ≤ coverEntropy g (Icc (-x₃) (-x₁)) :=
      le_coverEntropy_goldenRatio_of_cycle_up hg (neg_lt_neg h23) (neg_lt_neg h12)
        (by simp [g, hf3]) (by simp [g, hf2]) (by simp [g, hf1])
    have hsemi : Semiconj Neg.neg f g := fun x ↦ by simp [g]
    have huc : UniformContinuous (Neg.neg : ℝ → ℝ) := isometry_neg.uniformContinuous
    have hle := coverEntropy_image_le_of_uniformContinuous hsemi huc (Icc x₁ x₃)
    rw [image_neg_Icc] at hle
    exact (hge.trans hle).trans hmono

/-- **BGMY period-three topological entropy bound** (interval self-map case): if $f$ is
continuous on $[u, w]$ with $f([u, w]) \subseteq [u, w]$ and $x_0 \in [u, w]$ has minimal
period $3$, then $\log \varphi \le h_{\mathrm{top}}(f; [u, w])$ and $0 < \log \varphi$, where
$\varphi = (1 + \sqrt{5}) / 2$ is the golden ratio. -/
theorem le_coverEntropy_goldenRatio_of_minimalPeriod_three_of_mapsTo {f : ℝ → ℝ} {u w x₀ : ℝ}
    (hf : ContinuousOn f (Set.Icc u w)) (hmaps : Set.MapsTo f (Set.Icc u w) (Set.Icc u w))
    (hx₀ : x₀ ∈ Set.Icc u w) (hper : Function.minimalPeriod f x₀ = 3) :
    ((Real.log Real.goldenRatio : ℝ) : EReal) ≤ coverEntropy f (Set.Icc u w) ∧
      0 < Real.log Real.goldenRatio := by
  have huw : u ≤ w := hx₀.1.trans hx₀.2
  let clamp : ℝ → ℝ := fun x ↦ max u (min w x)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ x : ℝ, clamp x ∈ Icc u w := fun x ↦
    ⟨le_max_left _ _, max_le huw (min_le_left _ _)⟩
  have hclamp_eq : ∀ x ∈ Icc u w, clamp x = x := fun x hx ↦ by
    simp only [clamp, min_eq_right hx.2, max_eq_right hx.1]
  let g : ℝ → ℝ := fun x ↦ f (clamp x)
  have hg_cont : Continuous g := hf.comp_continuous hclamp_cont hclamp_mem
  have hg_iter_eq : ∀ n : ℕ, ∀ x ∈ Icc u w, g^[n] x = f^[n] x := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      intro x hx
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih x hx]
      exact congrArg f (hclamp_eq (f^[n] x) ((hmaps.iterate n) hx))
  have hper_g : minimalPeriod g x₀ = 3 := by
    have hper3_f : IsPeriodicPt f 3 x₀ := hper ▸ isPeriodicPt_minimalPeriod f x₀
    have hper3_g : IsPeriodicPt g 3 x₀ := by
      change g^[3] x₀ = x₀; rw [hg_iter_eq 3 x₀ hx₀]; exact hper3_f.eq
    refine le_antisymm (hper3_g.minimalPeriod_le (by omega)) ?_
    have hpos := hper3_g.minimalPeriod_pos (by omega)
    by_contra! hlt
    have hper_f_lt : IsPeriodicPt f (minimalPeriod g x₀) x₀ := by
      change f^[minimalPeriod g x₀] x₀ = x₀
      rw [← hg_iter_eq (minimalPeriod g x₀) x₀ hx₀]
      exact (isPeriodicPt_minimalPeriod g x₀).eq
    have := hper_f_lt.minimalPeriod_le hpos; omega
  have horb_g : g x₀ ∈ Icc u w ∧ g^[2] x₀ ∈ Icc u w := by
    have hg1 : g x₀ = f x₀ := hg_iter_eq 1 x₀ hx₀
    rw [hg1, hg_iter_eq 2 x₀ hx₀]
    exact ⟨hmaps hx₀, (hmaps.iterate 2) hx₀⟩
  obtain ⟨hent_g, hpos⟩ :=
    le_coverEntropy_goldenRatio_of_minimalPeriod_three hg_cont hx₀ hper_g horb_g
  have hmaps_g : MapsTo g (Icc u w) (Icc u w) := fun x hx ↦ by
    simpa only [g, hclamp_eq x hx] using hmaps hx
  have hrest : hmaps.restrict f (Icc u w) (Icc u w) =
      hmaps_g.restrict g (Icc u w) (Icc u w) := by
    funext x
    exact Subtype.ext (by simp [g, hclamp_eq x.val x.property])
  have hent_eq : coverEntropy g (Icc u w) = coverEntropy f (Icc u w) := by
    rw [← coverEntropy_restrict hmaps_g, ← coverEntropy_restrict hmaps, hrest]
  exact ⟨hent_eq ▸ hent_g, hpos⟩

end MainTheorems

section ConcreteWitnesses

/-- Positive non-vacuity witness on $[0, 2]$: the continuous piecewise-affine self-map
$x \mapsto \min(x + 1, 4 - 2x)$ realizes the $3$-cycle $0 \mapsto 1 \mapsto 2 \mapsto 0$ and
satisfies $\log \varphi \le h_{\mathrm{top}}(f; [0, 2])$. -/
theorem exists_minimalPeriod_three_coverEntropy_ge_log_goldenRatio_real :
    ∃ (f : ℝ → ℝ) (u w x₀ : ℝ), u < w ∧ Continuous f ∧
      Set.MapsTo f (Set.Icc u w) (Set.Icc u w) ∧ x₀ ∈ Set.Icc u w ∧
      Function.minimalPeriod f x₀ = 3 ∧
      ((Real.log Real.goldenRatio : ℝ) : EReal) ≤ coverEntropy f (Set.Icc u w) := by
  let f : ℝ → ℝ := fun x ↦ min (x + 1) (4 - 2 * x)
  have hf : Continuous f :=
    (continuous_id.add continuous_const).min (continuous_const.sub (continuous_const.mul
      continuous_id))
  have hmaps : MapsTo f (Icc (0 : ℝ) 2) (Icc (0 : ℝ) 2) := fun x hx ↦ by
    refine ⟨le_min (by linarith [hx.1]) (by linarith [hx.2]), ?_⟩
    rcases le_total x 1 with hx1 | hx1
    · exact (min_le_left _ _).trans (by linarith)
    · exact (min_le_right _ _).trans (by linarith)
  have hf0 : f 0 = 1 := by norm_num [f]
  have hf1 : f 1 = 2 := by norm_num [f]
  have hf2 : f 2 = 0 := by norm_num [f]
  have hper3 : IsPeriodicPt f 3 (0 : ℝ) := by
    change f (f (f 0)) = 0
    rw [hf0, hf1, hf2]
  have hper : minimalPeriod f 0 = 3 := by
    refine le_antisymm (hper3.minimalPeriod_le (by omega)) ?_
    have hpos := hper3.minimalPeriod_pos (by omega)
    by_contra! hlt
    have heq := (isPeriodicPt_minimalPeriod f 0).eq
    have h12 : minimalPeriod f 0 = 1 ∨ minimalPeriod f 0 = 2 := by omega
    rcases h12 with h1 | h2
    · rw [h1, Function.iterate_one, hf0] at heq; norm_num at heq
    · rw [h2] at heq; change f (f 0) = 0 at heq; rw [hf0, hf1] at heq; norm_num at heq
  refine ⟨f, 0, 2, 0, by norm_num, hf, hmaps, ⟨le_rfl, by norm_num⟩, hper, ?_⟩
  exact (le_coverEntropy_goldenRatio_of_minimalPeriod_three_of_mapsTo hf.continuousOn hmaps
    ⟨le_rfl, by norm_num⟩ hper).1

/-- Sharpness witness on $[0, 2]$: the continuous identity self-map of $[0, 2]$ satisfies
$h_{\mathrm{top}}(\mathrm{id}; [0, 2]) \le 0$ and thus violates the $\log \varphi$ lower bound. -/
theorem exists_continuous_not_le_coverEntropy_goldenRatio_real :
    ∃ (f : ℝ → ℝ) (u w : ℝ), u < w ∧ Continuous f ∧
      Set.MapsTo f (Set.Icc u w) (Set.Icc u w) ∧
      ¬ (((Real.log Real.goldenRatio : ℝ) : EReal) ≤ coverEntropy f (Set.Icc u w)) := by
  refine ⟨id, 0, 2, by norm_num, continuous_id, mapsTo_id _, ?_⟩
  have hle : coverEntropy (id : ℝ → ℝ) (Icc (0 : ℝ) 2) ≤ 0 := by
    refine iSup₂_le fun (U : SetRel ℝ ℝ) hU ↦ ?_
    obtain ⟨s, _, hs⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 2)).elim_nhds_subcover
      (fun x : ℝ ↦ U.ball x) fun x _ ↦ SetRel.ball_mem_nhds x hU
    have hs_ne : s.Nonempty := by
      have h0 : (0 : ℝ) ∈ ⋃ x ∈ s, U.ball x := hs ⟨le_rfl, by norm_num⟩
      rcases mem_iUnion₂.mp h0 with ⟨x, hx, _⟩
      exact ⟨x, hx⟩
    have hcov : ∀ n : ℕ, IsDynCoverOf id (Icc (0 : ℝ) 2) U n s := fun n y hy ↦ by
      rcases mem_iUnion₂.mp (hs hy) with ⟨x, hx, hxy⟩
      exact ⟨x, hx, mem_ball_dynEntourage.mpr fun _ _ ↦ by simpa using hxy⟩
    have hcard_le : ∀ n : ℕ, (coverMincard id (Icc (0 : ℝ) 2) U n).toENNReal ≤
        (s.card : ℝ≥0∞) := fun n ↦ by
      simpa only [ENat.toENNReal_coe] using ENat.toENNReal_mono (hcov n).coverMincard_le_card
    exact (ExpGrowth.expGrowthSup_monotone hcard_le).trans_eq
      (ExpGrowth.expGrowthSup_const (Nat.cast_ne_zero.mpr hs_ne.card_ne_zero)
        (ENNReal.natCast_ne_top s.card))
  have hpos : (0 : EReal) < ((Real.log Real.goldenRatio : ℝ) : EReal) :=
    EReal.coe_pos.mpr (Real.log_pos Real.one_lt_goldenRatio)
  exact not_le_of_gt (hle.trans_lt hpos)

end ConcreteWitnesses

end Dynamics

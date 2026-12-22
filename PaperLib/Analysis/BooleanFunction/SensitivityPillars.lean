module

public import PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry

import PaperLib.Analysis.BooleanFunction.DirectedSplit
import PaperLib.Analysis.BooleanFunction.NoiseSensitivity

/-!
# Canonical Sensitivity Pillars: Eldan–Gross and Directed Talagrand Inequalities

This module proves the two canonical sensitivity–influence and directed-sensitivity inequalities on
the discrete Boolean hypercube under standard Lean axioms and derives their polymorphic `Fintype`
interfaces and variance/influence consequences:

1. **Eldan–Gross sensitivity–influence inequality** (`BooleanFunction.eldan_gross_sensitivity`;
   Eldan–Gross, *Invent. Math.* 230, 2022, Corollary 6 / Theorem 7, resolving Talagrand's 1997
   conjecture), proved here with explicit constant $c = 1/4$ via discrete quadratic noise-gradient
   tensorization and coordinate-exposure martingale hypercontractivity, together with its
   coordinate-polymorphic `Fintype` transport (`BooleanFunction.eldan_gross_sensitivity_fintype`),
   Talagrand's 1993 undirected sensitivity inequality (`BooleanFunction.talagrand_sensitivity`,
   `BooleanFunction.talagrand_sensitivity_fintype`), $\pm 1$-valued variance forms
   (`BooleanFunction.IsBoolValued.eldan_gross_sensitivity_cubeVar`,
   `BooleanFunction.IsBoolValued.talagrand_sensitivity_cubeVar`), and recovery of the quadratic-in-
   variance Kahn–Kalai–Linial maximal-influence bound (`BooleanFunction.eldan_gross_implies_kkl_sq`,
   `BooleanFunction.eldan_gross_implies_kkl_sq_fintype`).
2. **Directed Talagrand inequality** (`BooleanFunction.directed_talagrand_sensitivity`;
   Khot–Minzer–Safra, *SIAM J. Comput.* 47(6), 2018, Theorem 1.6, and
   Pallavoor–Raskhodnikova–Waingarten, *Random Structures Algorithms* 60(2), 2022, Theorem 1.2),
   proved here with explicit constant $c = 1/320$ via in-place coordinate splitting and strong
   dimension induction on random-order switch distance, together with its `DecidableEq`-free
   `Fintype` transport (`BooleanFunction.directed_talagrand_sensitivity_fintype`) and its antitone
   and bipartite monotone–antimonotone variance corollaries
   (`BooleanFunction.directed_talagrand_antitone_boolVar`,
   `BooleanFunction.directed_talagrand_bipartite_boolVar`).

Foundational Boolean hypercube definitions, directed Poincaré inequalities, Khot–Minzer–Safra
bipartite distance identities, low-dimensional base cases ($|\iota| \le 1$), optimal constant upper
bounds, and hypothesis-sharpness counterexamples live in
`PaperLib.Analysis.BooleanFunction.DirectedIsoperimetry`.

## Main declarations

- `BooleanFunction.eldan_gross_sensitivity`: the Eldan–Gross sensitivity–influence inequality on
  `(Fin n → Bool) → Bool`.
- `BooleanFunction.eldan_gross_sensitivity_fintype`: transport of the Eldan–Gross inequality to
  arbitrary `[Fintype ι] [DecidableEq ι]` with the identical constant.
- `BooleanFunction.talagrand_sensitivity`, `BooleanFunction.talagrand_sensitivity_fintype`:
  derivations of Talagrand's undirected $\sqrt{\mathrm{sens}}$ bound.
- `BooleanFunction.IsBoolValued.eldan_gross_sensitivity_cubeVar`,
  `BooleanFunction.IsBoolValued.talagrand_sensitivity_cubeVar`: $\pm 1$-valued forms in terms of
  `BooleanFunction.cubeVar` and `BooleanFunction.coordInf`.
- `BooleanFunction.eldan_gross_implies_kkl_sq`,
  `BooleanFunction.eldan_gross_implies_kkl_sq_fintype`: Cauchy–Schwarz deduction of the
  $\Omega(\mathrm{Var}_{0, 1}(f)^2 (\log n) / n)$ maximal-influence lower bound.
- `BooleanFunction.directed_talagrand_sensitivity`: the directed Talagrand negative-sensitivity
  inequality on `(Fin n → Bool) → Bool`.
- `BooleanFunction.directed_talagrand_sensitivity_fintype`: transport of the directed Talagrand
  inequality to arbitrary `[Fintype ι]` with the identical constant.
- `BooleanFunction.directed_talagrand_antitone_boolVar`,
  `BooleanFunction.directed_talagrand_bipartite_boolVar`: antitone and bipartite
  monotone–antimonotone variance lower bounds for expected square-root negative sensitivity.

## References

* Quentin Dubroff, Shivam Nadimpalli, Bhargav Narayanan, *A Counterexample to a Directed KKL
  Inequality*, arXiv:2210.02035 (2022) (source licensed under CC BY 4.0).
-/

public section

namespace BooleanFunction

open scoped BigOperators BooleanFunction
open CommunicationComplexity (boolSign_false boolSign_true)
local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

/-! ### Pillar 1: Eldan–Gross Sensitivity–Influence Inequality and Undirected Corollaries -/

/-- **Eldan–Gross Sensitivity–Influence Inequality** (Eldan–Gross 2022): there exists an absolute
constant $c > 0$ such that for every dimension $n \in \mathbb{N}$ and every non-constant Boolean
function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$ (equivalently,
$0 < \mathrm{Var}_{0, 1}(f)$),
$c\,\mathrm{Var}_{0, 1}(f)\,\sqrt{\log\bigl(2 + e / \sum_{i} \mathrm{Inf}_i(f)^2\bigr)} \le
\mathbb{E}_x\bigl[\sqrt{\mathrm{sens}_f(x)}\bigr]$. -/
theorem eldan_gross_sensitivity :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool), 0 < boolVar f →
        c * (boolVar f *
          Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, boolCoordInf i f ^ 2))) ≤
          cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) :=
  ⟨1 / 4, by norm_num, one_fourth_eldan_gross_sensitivity⟩

/-- **Eldan–Gross Sensitivity–Influence Inequality (`Fintype` Form)**: there exists an absolute
constant $c > 0$ such that for every finite decidable index type $\iota$ and every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$ with $0 < \mathrm{Var}_{0, 1}(f)$,
$c\,\mathrm{Var}_{0, 1}(f)\,\sqrt{\log\bigl(2 + e / \sum_{i \in \iota} \mathrm{Inf}_i(f)^2\bigr)}
\le \mathbb{E}_x\bigl[\sqrt{\mathrm{sens}_f(x)}\bigr]$. -/
theorem eldan_gross_sensitivity_fintype :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool), 0 < boolVar f →
        c * (boolVar f *
          Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : ι, boolCoordInf i f ^ 2))) ≤
          cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := eldan_gross_sensitivity
  refine ⟨c, hc_pos, ?_⟩
  intro ι _ _ f hvar
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f' : Ω[Fin (Fintype.card ι)] → Bool := fun x ↦ f (cubeCongr e x)
  have hvar' : 0 < boolVar f' := by rwa [boolVar_comp_cubeCongr e f]
  have hsum : (∑ j : Fin (Fintype.card ι), boolCoordInf j f' ^ 2) =
      ∑ i : ι, boolCoordInf i f ^ 2 := by
    simp_rw [f', boolCoordInf_comp_cubeCongr]
    exact e.sum_comp (fun i ↦ boolCoordInf i f ^ 2)
  have hexp : cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f' x : ℝ)) =
      cubeExpect (fun y ↦ Real.sqrt (pointwiseSensitivity f y : ℝ)) := by
    simp_rw [f', pointwiseSensitivity_comp_cubeCongr e f]
    exact cubeExpect_comp_cubeCongr e (fun y ↦ Real.sqrt (pointwiseSensitivity f y : ℝ))
  have hbound := hc (Fintype.card ι) f' hvar'
  rwa [boolVar_comp_cubeCongr e f, hsum, hexp] at hbound

/-- **Talagrand's Undirected Sensitivity Inequality** (Talagrand 1993): there exists an absolute
constant $c > 0$ such that for every $n \in \mathbb{N}$ and every Boolean function
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$,
$c\,\mathrm{Var}_{0, 1}(f) \le \mathbb{E}_x\bigl[\sqrt{\mathrm{sens}_f(x)}\bigr]$. -/
theorem talagrand_sensitivity :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
        c * boolVar f ≤ cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := eldan_gross_sensitivity
  have hsqrt2_pos : 0 < Real.sqrt (Real.log 2) := Real.sqrt_pos.mpr (Real.log_pos one_lt_two)
  refine ⟨c * Real.sqrt (Real.log 2), mul_pos hc_pos hsqrt2_pos, fun n f ↦ ?_⟩
  rcases eq_or_lt_of_le (boolVar_nonneg f) with h0 | hpos
  · rw [← h0, mul_zero]
    exact cubeExpect_nonneg fun _ ↦ Real.sqrt_nonneg _
  · have hsum_pos : 0 < ∑ i : Fin n, boolCoordInf i f ^ 2 :=
      boolVar_pos_iff_sum_boolCoordInf_sq_pos.mp hpos
    have hdiv_pos : 0 < Real.exp 1 / ∑ i : Fin n, boolCoordInf i f ^ 2 :=
      div_pos (Real.exp_pos 1) hsum_pos
    have hlog_le : Real.log 2 ≤
        Real.log (2 + Real.exp 1 / ∑ i : Fin n, boolCoordInf i f ^ 2) :=
      Real.log_le_log zero_lt_two (by linarith)
    have hsqrt_le : Real.sqrt (Real.log 2) ≤
        Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, boolCoordInf i f ^ 2)) :=
      Real.sqrt_le_sqrt hlog_le
    calc (c * Real.sqrt (Real.log 2)) * boolVar f
        = c * (boolVar f * Real.sqrt (Real.log 2)) := by ring
      _ ≤ c * (boolVar f *
            Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : Fin n, boolCoordInf i f ^ 2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqrt_le hpos.le) hc_pos.le
      _ ≤ cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := hc n f hpos

/-- **Talagrand's Undirected Sensitivity Inequality (`Fintype` Form)**: there exists an absolute
constant $c > 0$ such that for every finite decidable index type $\iota$ and every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$,
$c\,\mathrm{Var}_{0, 1}(f) \le \mathbb{E}_x\bigl[\sqrt{\mathrm{sens}_f(x)}\bigr]$. -/
theorem talagrand_sensitivity_fintype :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → Bool),
        c * boolVar f ≤ cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := talagrand_sensitivity
  refine ⟨c, hc_pos, ?_⟩
  intro ι _ _ f
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f' : Ω[Fin (Fintype.card ι)] → Bool := fun x ↦ f (cubeCongr e x)
  have hexp : cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f' x : ℝ)) =
      cubeExpect (fun y ↦ Real.sqrt (pointwiseSensitivity f y : ℝ)) := by
    simp_rw [f', pointwiseSensitivity_comp_cubeCongr e f]
    exact cubeExpect_comp_cubeCongr e (fun y ↦ Real.sqrt (pointwiseSensitivity f y : ℝ))
  have hbound := hc (Fintype.card ι) f'
  rwa [boolVar_comp_cubeCongr e f, hexp] at hbound

private lemma exists_boolSign_comp_of_isBoolValued {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : Ω[ι] → ℝ} (hf : IsBoolValued f) :
    ∃ g : Ω[ι] → Bool,
      f = (fun x ↦ σ (g x)) ∧
      cubeVar f = 4 * boolVar g ∧
      (∀ i : ι, coordInf i f = boolCoordInf i g) ∧
      (∀ x : Ω[ι], pointwiseSensitivity f x = pointwiseSensitivity g x) := by
  let g : Ω[ι] → Bool := fun x ↦ decide (f x = -1)
  have hfg : f = fun x ↦ σ (g x) := funext fun x ↦ by
    dsimp [g]
    rcases isBoolValued_iff.mp hf x with h1 | hm1
    · rw [h1, decide_eq_false (by norm_num), boolSign_false]
    · rw [hm1, decide_eq_true rfl, boolSign_true]
  refine ⟨g, hfg, by rw [hfg, cubeVar_boolSign_comp], fun i ↦ by rw [hfg, boolCoordInf_def],
    fun x ↦ ?_⟩
  rw [pointwiseSensitivity_def, pointwiseSensitivity_def]
  congr 1
  ext i
  rw [mem_sensitiveCoords_iff, mem_sensitiveCoords_iff, hfg]
  cases hgx : g x <;> cases hgfl : g (flipCoord i x) <;>
    simp only [hgx, hgfl, boolSign_false, boolSign_true] <;> norm_num

/-- **Eldan–Gross Sensitivity–Influence Inequality ($\pm 1$-Valued Form)**: there exists an
absolute constant $c > 0$ such that for every finite decidable index type $\iota$ and every
Boolean-valued function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ (`IsBoolValued f`) with
$0 < \mathrm{Var}(f)$,
$c\,\mathrm{Var}(f)\,\sqrt{\log\bigl(2 + e / \sum_{i \in \iota} \mathrm{Inf}_i(f)^2\bigr)} \le
\mathbb{E}_x\bigl[\sqrt{\mathrm{sens}_f(x)}\bigr]$. -/
theorem IsBoolValued.eldan_gross_sensitivity_cubeVar :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ},
        IsBoolValued f → 0 < cubeVar f →
          c * (cubeVar f *
            Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : ι, coordInf i f ^ 2))) ≤
            cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := eldan_gross_sensitivity_fintype
  refine ⟨c / 4, by positivity, ?_⟩
  intro ι _ _ f hf hvar
  obtain ⟨g, -, hvar_eq, hinf_eq, hsens_eq⟩ := exists_boolSign_comp_of_isBoolValued hf
  have hg_pos : 0 < boolVar g := by linarith
  simp_rw [hvar_eq, hinf_eq, hsens_eq]
  calc (c / 4) * ((4 * boolVar g) *
        Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : ι, boolCoordInf i g ^ 2)))
      = c * (boolVar g *
          Real.sqrt (Real.log (2 + Real.exp 1 / ∑ i : ι, boolCoordInf i g ^ 2))) := by ring
    _ ≤ cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity g x : ℝ)) := hc g hg_pos

/-- **Talagrand's Undirected Sensitivity Inequality ($\pm 1$-Valued Form)**: there exists an
absolute constant $c > 0$ such that for every finite decidable index type $\iota$ and every
Boolean-valued function $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ (`IsBoolValued f`),
$c\,\mathrm{Var}(f) \le \mathbb{E}_x\bigl[\sqrt{\mathrm{sens}_f(x)}\bigr]$. -/
theorem IsBoolValued.talagrand_sensitivity_cubeVar :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} [Fintype ι] [DecidableEq ι] {f : (ι → Bool) → ℝ},
        IsBoolValued f →
          c * cubeVar f ≤ cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := talagrand_sensitivity_fintype
  refine ⟨c / 4, by positivity, ?_⟩
  intro ι _ _ f hf
  obtain ⟨g, -, hvar_eq, -, hsens_eq⟩ := exists_boolSign_comp_of_isBoolValued hf
  simp_rw [hvar_eq, hsens_eq]
  calc (c / 4) * (4 * boolVar g) = c * boolVar g := by ring
    _ ≤ cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity g x : ℝ)) := hc g

private lemma sq_cubeExpect_sqrt_pointwiseSensitivity_le_boolTotalInf {ι : Type*}
    [Fintype ι] [DecidableEq ι] (f : Ω[ι] → Bool) :
    (cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ))) ^ 2 ≤ boolTotalInf f := by
  have hvar := cubeVar_nonneg (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ))
  rw [cubeVar_eq_sub] at hvar
  simp_rw [Real.sq_sqrt (Nat.cast_nonneg _)] at hvar
  linarith [boolTotalInf_eq_cubeExpect_pointwiseSensitivity f]

/-- **Quadratic-Variance KKL Consequence of Eldan–Gross**: combining Eldan–Gross with
Cauchy–Schwarz yields an absolute constant $c > 0$ such that for every $n \ge 1$ and every Boolean
function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$, some coordinate
$i \in \mathrm{Fin}\,n$ satisfies
$c\,\mathrm{Var}_{0, 1}(f)^2\,\frac{\log n}{n} \le \mathrm{Inf}_i(f)$ (recovering the
Kahn–Kalai–Linial $\Omega((\log n) / n)$ maximal-influence rate for $\Omega(1)$-variance Boolean
functions). -/
theorem eldan_gross_implies_kkl_sq :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
        ∃ i : Fin n,
          c * (boolVar f ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) ≤ boolCoordInf i f := by
  obtain ⟨c₀, hc₀_pos, hc₀⟩ := eldan_gross_sensitivity
  let c : ℝ := min (c₀ ^ 2 / 2) (1 / 4)
  have hc_pos : 0 < c := lt_min (by positivity) (by norm_num)
  refine ⟨c, hc_pos, fun n hn f ↦ ?_⟩
  let i_def : Fin n := ⟨0, hn⟩
  have : Nonempty (Fin n) := ⟨i_def⟩
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨i_def, ?_⟩
    rw [Nat.cast_one, Real.log_one, zero_div, mul_zero, mul_zero]
    exact boolCoordInf_nonneg i_def f
  · rcases eq_or_lt_of_le (boolVar_nonneg f) with hvar0 | hvar_pos
    · refine ⟨i_def, ?_⟩
      rw [← hvar0]
      norm_num
      exact boolCoordInf_nonneg i_def f
    · let g : Ω[Fin n] → ℝ := fun x ↦ σ (f x)
      obtain ⟨i₀, hi₀⟩ := exists_coordInf_eq_maxCoordInf g
      let M : ℝ := boolCoordInf i₀ f
      have hM_eq_max : M = maxCoordInf g := by rw [← hi₀]; rfl
      have hle_M : ∀ i : Fin n, boolCoordInf i f ≤ M := fun i ↦ by
        rw [hM_eq_max, boolCoordInf_def]
        exact coordInf_le_maxCoordInf i g
      have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
      have hn_gt1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast hn2
      have htot_le : boolTotalInf f ≤ (n : ℝ) * M := by
        rw [boolTotalInf_def, hM_eq_max]
        simpa only [Fintype.card_fin] using totalInf_le_card_mul_maxCoordInf g
      have hM_pos : 0 < M := by
        have htot_pos : 0 < boolTotalInf f := by linarith [four_mul_boolVar_le_boolTotalInf f]
        exact pos_of_mul_pos_right (htot_pos.trans_le htot_le) hn_pos.le
      let q : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
      have hsqrtn_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
      have hq_pos : 0 < q := Real.sqrt_pos.mpr hsqrtn_pos
      have hq2 : q ^ 2 = Real.sqrt (n : ℝ) := Real.sq_sqrt hsqrtn_pos.le
      have hq4 : q ^ 4 = (n : ℝ) := by
        calc q ^ 4 = (q ^ 2) ^ 2 := by ring
          _ = (n : ℝ) := by rw [hq2, Real.sq_sqrt hn_pos.le]
      refine ⟨i₀, ?_⟩
      rcases le_or_gt (1 / q ^ 3) M with hM_large | hM_small
      · have hlog_n : Real.log (n : ℝ) ≤ 4 * q := by
          have hlog_eq : Real.log (n : ℝ) = 4 * Real.log q := by
            rw [← hq4, Real.log_pow, Nat.cast_ofNat]
          linarith [Real.log_le_sub_one_of_pos hq_pos]
        have hdiv_le : Real.log (n : ℝ) / (n : ℝ) ≤ 4 * M := by
          calc Real.log (n : ℝ) / (n : ℝ)
              ≤ (4 * q) / (n : ℝ) := div_le_div_of_nonneg_right hlog_n hn_pos.le
            _ = 4 * (1 / q ^ 3) := by rw [← hq4]; field_simp [hq_pos.ne']
            _ ≤ 4 * M := mul_le_mul_of_nonneg_left hM_large (by norm_num)
        have hvar_sq_le1 : boolVar f ^ 2 ≤ 1 := by
          nlinarith [boolVar_nonneg f, boolVar_le_one_fourth f]
        have hc_le : c ≤ 1 / 4 := min_le_right _ _
        have hlog_div_nn : 0 ≤ Real.log (n : ℝ) / (n : ℝ) :=
          div_nonneg (Real.log_pos hn_gt1).le hn_pos.le
        calc c * (boolVar f ^ 2 * (Real.log (n : ℝ) / (n : ℝ)))
            ≤ (1 / 4) * (1 * (4 * M)) :=
              mul_le_mul hc_le
                (mul_le_mul hvar_sq_le1 hdiv_le hlog_div_nn zero_le_one)
                (mul_nonneg (sq_nonneg _) hlog_div_nn) (by norm_num)
          _ = M := by ring
      · let S : ℝ := ∑ i : Fin n, boolCoordInf i f ^ 2
        have hS_pos : 0 < S := boolVar_pos_iff_sum_boolCoordInf_sq_pos.mp hvar_pos
        have hS_le : S ≤ (n : ℝ) * M ^ 2 := by
          calc ∑ i : Fin n, boolCoordInf i f ^ 2
              ≤ ∑ _ : Fin n, M ^ 2 :=
                Finset.sum_le_sum fun i _ ↦
                  pow_le_pow_left₀ (boolCoordInf_nonneg i f) (hle_M i) 2
            _ = (n : ℝ) * M ^ 2 := by simp
        have hM2_lt : M ^ 2 < 1 / q ^ 6 := by
          calc M ^ 2 < (1 / q ^ 3) ^ 2 := pow_lt_pow_left₀ hM_small hM_pos.le two_ne_zero
            _ = 1 / q ^ 6 := by ring
        have hS_lt : S < 1 / Real.sqrt (n : ℝ) := by
          calc S ≤ (n : ℝ) * M ^ 2 := hS_le
            _ < (n : ℝ) * (1 / q ^ 6) := mul_lt_mul_of_pos_left hM2_lt hn_pos
            _ = 1 / q ^ 2 := by rw [← hq4]; field_simp [hq_pos.ne']
            _ = 1 / Real.sqrt (n : ℝ) := by rw [hq2]
        have hinv_gt : Real.sqrt (n : ℝ) < 1 / S := by
          have h1 := one_div_lt_one_div_of_lt hS_pos hS_lt
          rwa [one_div_one_div] at h1
        have harg_gt : Real.sqrt (n : ℝ) < 2 + Real.exp 1 / S := by
          have hexp1 : 1 / S ≤ Real.exp 1 / S :=
            div_le_div_of_nonneg_right (Real.one_le_exp zero_le_one) hS_pos.le
          linarith
        have hlog_half : Real.log (n : ℝ) / 2 ≤ Real.log (2 + Real.exp 1 / S) := by
          rw [← Real.log_sqrt hn_pos.le]
          exact (Real.log_lt_log hsqrtn_pos harg_gt).le
        have heg := hc₀ n f hvar_pos
        have hlog_arg_nn : 0 ≤ Real.log (2 + Real.exp 1 / S) :=
          (div_nonneg (Real.log_pos hn_gt1).le zero_le_two).trans hlog_half
        have heg_sq :
            c₀ ^ 2 * boolVar f ^ 2 * (Real.log (n : ℝ) / 2) ≤ (n : ℝ) * M := by
          have hsq := pow_le_pow_left₀ (by positivity) heg 2
          rw [mul_pow, mul_pow, Real.sq_sqrt hlog_arg_nn] at hsq
          calc c₀ ^ 2 * boolVar f ^ 2 * (Real.log (n : ℝ) / 2)
              ≤ c₀ ^ 2 * (boolVar f ^ 2 * Real.log (2 + Real.exp 1 / S)) := by
                rw [mul_assoc (c₀ ^ 2)]; gcongr
            _ ≤ (cubeExpect (fun x ↦ Real.sqrt (pointwiseSensitivity f x : ℝ))) ^ 2 := hsq
            _ ≤ boolTotalInf f := sq_cubeExpect_sqrt_pointwiseSensitivity_le_boolTotalInf f
            _ ≤ (n : ℝ) * M := htot_le
        have hc0_bound :
            (c₀ ^ 2 / 2) * (boolVar f ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) ≤ M := by
          rw [show (c₀ ^ 2 / 2) * (boolVar f ^ 2 * (Real.log (n : ℝ) / (n : ℝ))) =
            (c₀ ^ 2 * boolVar f ^ 2 * (Real.log (n : ℝ) / 2)) / (n : ℝ) by ring]
          exact (div_le_iff₀ hn_pos).mpr (by linarith)
        have hc_le : c ≤ c₀ ^ 2 / 2 := min_le_left _ _
        have hprod_nn : 0 ≤ boolVar f ^ 2 * (Real.log (n : ℝ) / (n : ℝ)) :=
          mul_nonneg (sq_nonneg _) (div_nonneg (Real.log_pos hn_gt1).le hn_pos.le)
        exact (mul_le_mul_of_nonneg_right hc_le hprod_nn).trans hc0_bound

/-- **`Fintype` Form of `BooleanFunction.eldan_gross_implies_kkl_sq`**: there exists an absolute
constant $c > 0$ such that on every nonempty finite index type $\iota$ and every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$, some coordinate $i \in \iota$ satisfies
$c\,\mathrm{Var}_{0, 1}(f)^2\,\frac{\log |\iota|}{|\iota|} \le \mathrm{Inf}_i(f)$. -/
theorem eldan_gross_implies_kkl_sq_fintype :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} [Fintype ι] [Nonempty ι] (f : (ι → Bool) → Bool),
        ∃ i : ι,
          c * (boolVar f ^ 2 * (Real.log (Fintype.card ι : ℝ) / (Fintype.card ι : ℝ))) ≤
            boolCoordInf i f := by
  obtain ⟨c, hc_pos, hc⟩ := eldan_gross_implies_kkl_sq
  refine ⟨c, hc_pos, ?_⟩
  intro ι _ _ f
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hcard : 1 ≤ Fintype.card ι := Fintype.card_pos_iff.mpr ‹Nonempty ι›
  obtain ⟨j, hj⟩ := hc (Fintype.card ι) hcard (fun x ↦ f (cubeCongr e x))
  rw [boolVar_comp_cubeCongr e f, boolCoordInf_comp_cubeCongr e j f] at hj
  exact ⟨e j, hj⟩

/-! ### Pillar 2: Directed Talagrand Inequality and Monotonicity-Testing Corollaries -/

/-- **Directed Talagrand Inequality** (Khot–Minzer–Safra 2018; Pallavoor–Raskhodnikova–Waingarten
2022): there exists an absolute constant $c > 0$ such that for every dimension $n \in \mathbb{N}$
and every Boolean function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathrm{Bool}$,
$c\,\varepsilon(f) \le \mathbb{E}_x\bigl[\sqrt{\mathrm{sens}^-_f(x)}\bigr]$. -/
theorem directed_talagrand_sensitivity :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ) (f : (Fin n → Bool) → Bool),
        c * monoDist f ≤ cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) :=
  ⟨1 / 320, by norm_num, one_over_320_directed_talagrand_sensitivity⟩

/-- **Directed Talagrand Inequality (`Fintype` Form)**: there exists an absolute constant $c > 0$
such that for every finite index type $\iota$ and every Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$,
$c\,\varepsilon(f) \le \mathbb{E}_x\bigl[\sqrt{\mathrm{sens}^-_f(x)}\bigr]$. -/
theorem directed_talagrand_sensitivity_fintype :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool),
        c * monoDist f ≤ cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := directed_talagrand_sensitivity
  refine ⟨c, hc_pos, ?_⟩
  intro ι _ f
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let f' : Ω[Fin (Fintype.card ι)] → Bool := fun x ↦ f (cubeCongr e x)
  have hexp : cubeExpect (fun x ↦ Real.sqrt (negSensitivity f' x : ℝ)) =
      cubeExpect (fun y ↦ Real.sqrt (negSensitivity f y : ℝ)) := by
    simp_rw [f', negSensitivity_comp_cubeCongr e f]
    exact cubeExpect_comp_cubeCongr e (fun y ↦ Real.sqrt (negSensitivity f y : ℝ))
  have hbound := hc (Fintype.card ι) f'
  rwa [monoDist_comp_cubeCongr e f, hexp] at hbound

/-- **Antitone Variance Form of the Directed Talagrand Inequality**: there exists an absolute
constant $c > 0$ such that for every finite index type $\iota$ and every antitone Boolean function
$f : (\iota \to \mathrm{Bool}) \to \mathrm{Bool}$,
$c\,\mathrm{Var}_{0, 1}(f) \le \mathbb{E}_x\bigl[\sqrt{\mathrm{sens}^-_f(x)}\bigr]$. -/
theorem directed_talagrand_antitone_boolVar :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι : Type*} [Fintype ι] (f : (ι → Bool) → Bool),
        Antitone f → c * boolVar f ≤ cubeExpect (fun x ↦ Real.sqrt (negSensitivity f x : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := directed_talagrand_sensitivity_fintype
  exact ⟨c, hc_pos, fun f hf ↦
    (mul_le_mul_of_nonneg_left hf.boolVar_le_monoDist hc_pos.le).trans (hc f)⟩

/-- **Bipartite Monotone–Antimonotone Variance Form of the Directed Talagrand Inequality**: there
exists an absolute constant $c > 0$ such that for any finite index types $\iota_1, \iota_2$ and any
$f : (\iota_1 \oplus \iota_2 \to \mathrm{Bool}) \to \mathrm{Bool}$ that is monotone in $\iota_1$ for
every fixed $y \in \Omega_{\iota_2}$ and antitone in $\iota_2$ for every fixed
$x \in \Omega_{\iota_1}$,
$c\,\mathbb{E}_{x \in \Omega_{\iota_1}}\bigl[\mathrm{Var}_{0, 1}(f(x, \cdot))\bigr] \le
\mathbb{E}_{z \in \Omega_{\iota_1 \oplus \iota_2}}\bigl[\sqrt{\mathrm{sens}^-_f(z)}\bigr]$. -/
theorem directed_talagrand_bipartite_boolVar :
    ∃ c : ℝ, 0 < c ∧
      ∀ {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (f : (ι₁ ⊕ ι₂ → Bool) → Bool),
        (∀ y : ι₂ → Bool, Monotone (fun x : ι₁ → Bool ↦ f (Sum.elim x y))) →
        (∀ x : ι₁ → Bool, Antitone (fun y : ι₂ → Bool ↦ f (Sum.elim x y))) →
        c * cubeExpect (fun x : ι₁ → Bool ↦ boolVar (fun y : ι₂ → Bool ↦ f (Sum.elim x y))) ≤
          cubeExpect (fun z ↦ Real.sqrt (negSensitivity f z : ℝ)) := by
  obtain ⟨c, hc_pos, hc⟩ := directed_talagrand_sensitivity_fintype
  exact ⟨c, hc_pos, fun f hmono hanti ↦
    (mul_le_mul_of_nonneg_left (cubeExpect_boolVar_le_monoDist_bipartite hmono hanti)
      hc_pos.le).trans (hc f)⟩

end BooleanFunction

end

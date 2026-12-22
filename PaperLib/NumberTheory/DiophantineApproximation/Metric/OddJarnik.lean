/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.DiophantineApproximation.ContinuedFractions
public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import TauCeti.NumberTheory.DiophantineApproximation.BadlyApproximable

import PaperLib.MeasureTheory.Geometric.MassTransference
import PaperLib.NumberTheory.DiophantineApproximation.BestApproximation.Lagrange
import PaperLib.NumberTheory.DiophantineApproximation.Metric.Hausdorff

/-!
# Odd-Denominator Jarník Sets and Exact Hausdorff Dimension

This module proves consecutive convergent denominator coprimality and parity alternation for
irrational real numbers, defines the canonical Jarník sets and odd-denominator Jarník sets on both
$\mathbb{R}$ and the unit additive circle $\mathbb{T} = \mathbb{R} / \mathbb{Z}$ (`UnitAddCircle`),
establishes exact Hausdorff dimension preservation under the quotient projection
$\mathbb{R} \to \mathbb{T}$, and computes the exact Hausdorff dimension $\frac{2}{2 + \beta}$
($\beta > 0$) of both the full and odd-denominator Jarník sets via the Jarník–Besicovitch upper
bound (`TauCeti.dimH_psiApproximableSet_rpow_neg_le`) and the Beresnevich–Velani Mass Transference
Principle (`MeasureTheory.gaugeHausdorffMeasure_inter_limsup_Icc_rpow_eq_top`). All results are
proved under standard Lean axioms.

## Main definitions

- `PaperLib.DiophantineApproximation.jarnikSet`,
  `PaperLib.DiophantineApproximation.oddJarnikSet`: canonical Jarník and odd-denominator Jarník
  sets on $\mathbb{R}$.
- `PaperLib.DiophantineApproximation.jarnikSetCircle`,
  `PaperLib.DiophantineApproximation.oddJarnikSetCircle`: intrinsic Jarník and odd-denominator
  Jarník sets on `UnitAddCircle`.

## Main results

- `PaperLib.DiophantineApproximation.coprime_den_convergent_succ`,
  `PaperLib.DiophantineApproximation.not_even_den_convergent_and_succ`,
  `PaperLib.DiophantineApproximation.frequently_odd_den_convergent`,
  `PaperLib.DiophantineApproximation.infinite_odd_den_approx_Icc`: consecutive convergent
  denominator coprimality, parity alternation, and odd-denominator Dirichlet approximation for
  irrational numbers in $[0, 1]$.
- `PaperLib.DiophantineApproximation.dimH_coe_unitAddCircle_image_eq`: exact Hausdorff dimension
  preservation under $\mathbb{R} \to \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`).
- `PaperLib.DiophantineApproximation.dimH_jarnikSet_le`,
  `PaperLib.DiophantineApproximation.hausdorffMeasure_oddJarnikSet_inter_Icc_eq_top`,
  `PaperLib.DiophantineApproximation.dimH_oddJarnikSet_inter_Icc`,
  `PaperLib.DiophantineApproximation.dimH_jarnikSet_inter_Icc`,
  `PaperLib.DiophantineApproximation.dimH_oddJarnikSet`,
  `PaperLib.DiophantineApproximation.dimH_jarnikSet`,
  `PaperLib.DiophantineApproximation.dimH_oddJarnikSetCircle`,
  `PaperLib.DiophantineApproximation.dimH_jarnikSetCircle`: exact Hausdorff dimension
  $\frac{2}{2 + \beta}$ and infinite critical Hausdorff measure for $\beta > 0$.
- `PaperLib.DiophantineApproximation.notMem_jarnikSet_of_badlyApproximable`,
  `PaperLib.DiophantineApproximation.sqrt_two_notMem_jarnikSet`,
  `PaperLib.DiophantineApproximation.coe_sqrt_two_notMem_jarnikSetCircle`,
  `PaperLib.DiophantineApproximation.exists_mem_oddJarnikSet_inter_Icc`,
  `PaperLib.DiophantineApproximation.exists_mem_oddJarnikSetCircle`: nontrivial positive and
  negative witnesses on $\mathbb{R}$ and `UnitAddCircle`.

## References

- V. Beresnevich and S. Velani, *A Mass Transference Principle and the Duffin–Schaeffer conjecture
  for Hausdorff measures*, Ann. of Math. (2) **164** (2006), no. 3, 971–992,
  doi:10.4007/annals.2006.164.971.
- A. S. Besicovitch, *Sets of fractional dimensions (IV): On rational approximation to real
  numbers*, J. London Math. Soc. **9** (1934), 126–131.
- V. Jarník, *Diophantische Approximationen und Hausdorffsches Maß*, Mat. Sb. **36** (1929),
  371–382.
* Alex Barron, *An $L^4$ maximal estimate for quadratic Weyl sums*, arXiv:2011.09885 (2021)
  (source licensed under CC BY 4.0).
-/

public section

open Filter Function MeasureTheory Measure Metric Set TauCeti
open scoped ENNReal NNReal Topology

namespace PaperLib.DiophantineApproximation

/-! ### Consecutive Convergent Denominator Parity -/

section ConvergentParity

/-- Consecutive convergent denominators of an irrational real number are coprime, by the
unimodular determinant identity $p_n q_{n+1} - q_n p_{n+1} = (-1)^{n+1}$. -/
theorem coprime_den_convergent_succ {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    Nat.Coprime (ξ.convergent n).den (ξ.convergent (n + 1)).den := by
  have hdet := Real.num_convergent_mul_den_sub (hξ.not_of_terminatedAt n)
  let u : ℤ := (-1) ^ (n + 1)
  have hu : u * u = 1 := by simp [u, ← mul_pow]
  have hcopZ : IsCoprime ((ξ.convergent n).den : ℤ) ((ξ.convergent (n + 1)).den : ℤ) :=
    ⟨-(u * (ξ.convergent (n + 1)).num), u * (ξ.convergent n).num, by
      linear_combination u * hdet + hu⟩
  exact Int.isCoprime_iff_nat_coprime.mp hcopZ

/-- Consecutive convergent denominators of an irrational real number cannot both be even. -/
theorem not_even_den_convergent_and_succ {ξ : ℝ} (hξ : Irrational ξ) (n : ℕ) :
    ¬ (Even (ξ.convergent n).den ∧ Even (ξ.convergent (n + 1)).den) := by
  rintro ⟨h1, h2⟩
  have hdvd : 2 ∣ Nat.gcd (ξ.convergent n).den (ξ.convergent (n + 1)).den :=
    Nat.dvd_gcd (even_iff_two_dvd.mp h1) (even_iff_two_dvd.mp h2)
  rw [(coprime_den_convergent_succ hξ n).gcd_eq_one] at hdvd
  omega

/-- Every irrational real number has infinitely many regular continued-fraction convergents with
odd denominator. -/
theorem frequently_odd_den_convergent {ξ : ℝ} (hξ : Irrational ξ) :
    ∃ᶠ n in atTop, Odd (ξ.convergent n).den := by
  rw [frequently_atTop]
  intro N
  by_cases hN : Even (ξ.convergent N).den
  · have hsucc : ¬ Even (ξ.convergent (N + 1)).den := fun h ↦
      not_even_den_convergent_and_succ hξ N ⟨hN, h⟩
    exact ⟨N + 1, Nat.le_succ N, Nat.not_even_iff_odd.mp hsucc⟩
  · exact ⟨N, le_rfl, Nat.not_even_iff_odd.mp hN⟩

/-- Every irrational $x \in [0, 1]$ admits infinitely many reduced rational approximations
$r \in \mathbb{Q} \cap [0, 1]$ with odd denominator satisfying $|x - r| < q(r)^{-2}$. -/
theorem infinite_odd_den_approx_Icc {x : ℝ} (hx_irr : Irrational x) (hx_mem : x ∈ Icc (0 : ℝ) 1) :
    {r : ℚ | Odd r.den ∧ (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1 ∧
      |x - (r : ℝ)| < (r.den : ℝ) ^ (-(2 : ℝ))}.Infinite := by
  have hx0 : 0 < x := lt_of_le_of_ne hx_mem.1 hx_irr.ne_zero.symm
  have hx1 : x < 1 := lt_of_le_of_ne hx_mem.2 (by simpa using hx_irr.ne_rat 1)
  let δ : ℝ := min x (1 - x)
  have hδ : 0 < δ := lt_min hx0 (sub_pos.mpr hx1)
  intro hfin
  obtain ⟨N, hN⟩ := (hfin.image Rat.den).bddAbove
  have htend_den := Real.tendsto_den_convergent hx_irr
  have htend_inv_sq : Tendsto (fun n : ℕ ↦ (((x.convergent n).den : ℝ) ^ (-(2 : ℝ)))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
      (tendsto_natCast_atTop_atTop.comp htend_den)
  have hev : ∀ᶠ n : ℕ in atTop,
      max (N + 1) 2 ≤ (x.convergent n).den ∧ ((x.convergent n).den : ℝ) ^ (-(2 : ℝ)) < δ :=
    (htend_den.eventually_ge_atTop (max (N + 1) 2)).and (htend_inv_sq.eventually (gt_mem_nhds hδ))
  obtain ⟨n, hodd, hden_ge, hinv_lt⟩ :=
    ((frequently_odd_den_convergent hx_irr).and_eventually hev).exists
  have hq2 : 2 ≤ (x.convergent n).den := (le_max_right _ _).trans hden_ge
  have hqN : N < (x.convergent n).den := Nat.lt_of_succ_le ((le_max_left _ _).trans hden_ge)
  have hq_le : (x.convergent n).den ≤ (x.convergent (n + 1)).den :=
    Real.monotone_den_convergent x (Nat.le_succ n)
  have hq_ne : (x.convergent n).den ≠ (x.convergent (n + 1)).den := by
    intro heq
    have hcop := coprime_den_convergent_succ hx_irr n
    rw [heq, Nat.coprime_self] at hcop
    omega
  have hq_lt : (x.convergent n).den < (x.convergent (n + 1)).den := lt_of_le_of_ne hq_le hq_ne
  have hqR_pos : (0 : ℝ) < (x.convergent n).den := by exact_mod_cast (x.convergent n).pos
  have hqR_lt : ((x.convergent n).den : ℝ) < (x.convergent (n + 1)).den := by exact_mod_cast hq_lt
  have herr_lt : |x - (x.convergent n : ℝ)| < ((x.convergent n).den : ℝ) ^ (-(2 : ℝ)) := by
    calc |x - (x.convergent n : ℝ)|
        ≤ 1 / (((x.convergent n).den : ℝ) * (x.convergent (n + 1)).den) :=
          Real.abs_sub_convergent_le x n
      _ < 1 / (((x.convergent n).den : ℝ) * (x.convergent n).den) := by
          gcongr
      _ = ((x.convergent n).den : ℝ) ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg hqR_pos.le, Real.rpow_two, one_div, sq]
  have herr_δ : |x - (x.convergent n : ℝ)| < δ := herr_lt.trans hinv_lt
  have hbounds := abs_lt.mp herr_δ
  have h0_le : (0 : ℝ) ≤ (x.convergent n : ℝ) := by linarith [min_le_left x (1 - x)]
  have h1_le : (x.convergent n : ℝ) ≤ 1 := by linarith [min_le_right x (1 - x)]
  exact hqN.not_ge (hN ⟨x.convergent n, ⟨hodd, h0_le, h1_le, herr_lt⟩, rfl⟩)

end ConvergentParity

/-! ### Canonical Jarník and Odd-Denominator Jarník Sets on `ℝ` -/

section RealJarnikSets

/-- The canonical Jarník set $\mathcal{J}(\beta) \subseteq \mathbb{R}$, consisting of real numbers
$x$ admitting infinitely many reduced rationals $r \in \mathbb{Q}$ with
$|x - r| \le q(r)^{-(2 + \beta)}$. -/
@[expose] def jarnikSet (β : ℝ) : Set ℝ :=
  {x : ℝ | {r : ℚ | |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite}

/-- Definitional unfolding of `PaperLib.DiophantineApproximation.jarnikSet`. -/
theorem jarnikSet_def (β : ℝ) :
    jarnikSet β = {x : ℝ | {r : ℚ | |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite} :=
  rfl

/-- Membership characterization for `PaperLib.DiophantineApproximation.jarnikSet`. -/
@[simp, grind =]
theorem mem_jarnikSet_iff {β x : ℝ} :
    x ∈ jarnikSet β ↔ {r : ℚ | |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite :=
  Iff.rfl

/-- The odd-denominator Jarník set $\mathcal{J}_{\mathrm{odd}}(\beta) \subseteq \mathbb{R}$,
consisting of real numbers $x$ admitting infinitely many reduced rationals $r \in \mathbb{Q}$ with
odd denominator $q(r)$ and $|x - r| \le q(r)^{-(2 + \beta)}$. -/
@[expose] def oddJarnikSet (β : ℝ) : Set ℝ :=
  {x : ℝ | {r : ℚ | Odd r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite}

/-- Definitional unfolding of `PaperLib.DiophantineApproximation.oddJarnikSet`. -/
theorem oddJarnikSet_def (β : ℝ) :
    oddJarnikSet β =
      {x : ℝ | {r : ℚ | Odd r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite} :=
  rfl

/-- Membership characterization for `PaperLib.DiophantineApproximation.oddJarnikSet`. -/
@[simp, grind =]
theorem mem_oddJarnikSet_iff {β x : ℝ} :
    x ∈ oddJarnikSet β ↔
      {r : ℚ | Odd r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite :=
  Iff.rfl

/-- Every point of `oddJarnikSet β` belongs to `jarnikSet β`. -/
theorem oddJarnikSet_subset_jarnikSet (β : ℝ) : oddJarnikSet β ⊆ jarnikSet β := by
  intro x hx
  rw [mem_oddJarnikSet_iff] at hx
  rw [mem_jarnikSet_iff]
  refine hx.mono ?_
  exact fun _ hr ↦ hr.2

/-- The Jarník set $\mathcal{J}(\beta)$ is antitone in the exponent $\beta$. -/
theorem jarnikSet_anti : Antitone jarnikSet := by
  intro β₁ β₂ hβ x hx
  rw [mem_jarnikSet_iff] at hx ⊢
  refine hx.mono ?_
  intro r hr
  exact hr.trans <|
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast r.den_pos) (by linarith)

/-- The odd-denominator Jarník set $\mathcal{J}_{\mathrm{odd}}(\beta)$ is antitone in $\beta$. -/
theorem oddJarnikSet_anti : Antitone oddJarnikSet := by
  intro β₁ β₂ hβ x hx
  rw [mem_oddJarnikSet_iff] at hx ⊢
  refine hx.mono ?_
  intro r hr
  exact ⟨hr.1, hr.2.trans <|
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast r.den_pos) (by linarith)⟩

private lemma infinite_image_den_of_abs_sub_le {β x : ℝ} {P : ℚ → Prop}
    (hS : {r : ℚ | P r ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite) :
    (Rat.den '' {r : ℚ | P r ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}).Infinite := by
  intro hfin
  obtain ⟨N, hN⟩ := hfin.bddAbove
  let M : ℝ := max 1 ((N : ℝ) ^ (-(2 + β)))
  have hsub : {r : ℚ | P r ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))} ⊆
      {r : ℚ | r.den ≤ N ∧ (r : ℝ) ∈ Icc (x - M) (x + M)} := by
    intro r hr
    have hden_le : r.den ≤ N := hN ⟨r, hr, rfl⟩
    have hpow_le : (r.den : ℝ) ^ (-(2 + β)) ≤ M := by
      rcases le_total (-(2 + β)) 0 with hneg | hpos
      · exact (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast r.den_pos) hneg).trans
          (le_max_left _ _)
      · exact (Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hden_le) hpos).trans
          (le_max_right _ _)
    have hdist := abs_le.mp (hr.2.trans hpow_le)
    exact ⟨hden_le, by linarith, by linarith⟩
  exact hS ((isBounded_Icc (x - M) (x + M)).finite_setOf_rat_den_le N |>.subset hsub)

private lemma infinite_add_intCast_approx_iff {β x : ℝ} {P : ℕ → Prop} (k : ℤ) :
    {r : ℚ | P r.den ∧ |(x + (k : ℝ)) - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite ↔
      {r : ℚ | P r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite := by
  have himg :
      (Equiv.addRight (k : ℚ)) '' {r : ℚ | P r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))} =
      {r : ℚ | P r.den ∧ |(x + (k : ℝ)) - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))} := by
    ext q
    simp only [mem_image, Equiv.coe_addRight, mem_ofPred_eq]
    constructor
    · rintro ⟨r, ⟨hP, hr⟩, rfl⟩
      rw [Rat.add_intCast_den, Rat.cast_add, Rat.cast_intCast]
      exact ⟨hP, by simpa [add_sub_add_right_eq_sub] using hr⟩
    · rintro ⟨hP, hq⟩
      refine ⟨q + (-k : ℤ), ⟨by rwa [Rat.add_intCast_den], ?_⟩, by simp⟩
      rw [Rat.add_intCast_den, Rat.cast_add, Rat.cast_intCast]
      convert hq using 2
      push_cast
      ring
  rw [← himg, Set.infinite_image_iff (Equiv.addRight (k : ℚ)).injective.injOn]

/-- Integer-translation invariance of `PaperLib.DiophantineApproximation.jarnikSet`. -/
theorem add_intCast_mem_jarnikSet_iff {β x : ℝ} (k : ℤ) :
    x + (k : ℝ) ∈ jarnikSet β ↔ x ∈ jarnikSet β := by
  simpa only [mem_jarnikSet_iff, true_and] using
    (infinite_add_intCast_approx_iff (β := β) (x := x) (P := fun _ ↦ True) k)

/-- Integer-translation invariance of `PaperLib.DiophantineApproximation.oddJarnikSet`. -/
theorem add_intCast_mem_oddJarnikSet_iff {β x : ℝ} (k : ℤ) :
    x + (k : ℝ) ∈ oddJarnikSet β ↔ x ∈ oddJarnikSet β := by
  simpa only [mem_oddJarnikSet_iff] using
    (infinite_add_intCast_approx_iff (β := β) (x := x) (P := Odd) k)

private lemma infinite_neg_approx_iff {β x : ℝ} {P : ℕ → Prop} :
    {r : ℚ | P r.den ∧ |-x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite ↔
      {r : ℚ | P r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite := by
  have himg :
      (Equiv.neg ℚ) '' {r : ℚ | P r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))} =
      {r : ℚ | P r.den ∧ |-x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))} := by
    ext q
    simp only [mem_image, Equiv.neg_apply, mem_ofPred_eq]
    constructor
    · rintro ⟨r, ⟨hP, hr⟩, rfl⟩
      rw [Rat.neg_den, Rat.cast_neg, ← abs_neg]
      exact ⟨hP, by simpa [sub_neg_eq_add, neg_add_eq_sub] using hr⟩
    · rintro ⟨hP, hq⟩
      refine ⟨-q, ⟨by rwa [Rat.neg_den], ?_⟩, neg_neg q⟩
      rw [Rat.neg_den, Rat.cast_neg, ← abs_neg]
      convert hq using 2
      ring
  rw [← himg, Set.infinite_image_iff (Equiv.neg ℚ).injective.injOn]

/-- Negation symmetry of `PaperLib.DiophantineApproximation.jarnikSet`. -/
theorem neg_mem_jarnikSet_iff {β x : ℝ} : -x ∈ jarnikSet β ↔ x ∈ jarnikSet β := by
  simpa only [mem_jarnikSet_iff, true_and] using
    (infinite_neg_approx_iff (β := β) (x := x) (P := fun _ ↦ True))

/-- Negation symmetry of `PaperLib.DiophantineApproximation.oddJarnikSet`. -/
theorem neg_mem_oddJarnikSet_iff {β x : ℝ} : -x ∈ oddJarnikSet β ↔ x ∈ oddJarnikSet β := by
  simpa only [mem_oddJarnikSet_iff] using
    (infinite_neg_approx_iff (β := β) (x := x) (P := Odd))

/-- Every element of `PaperLib.DiophantineApproximation.jarnikSet β` admits reduced rational
approximations of arbitrarily large denominator. -/
theorem exists_den_ge_of_mem_jarnikSet {β x : ℝ} (hx : x ∈ jarnikSet β) (Q : ℕ) :
    ∃ r : ℚ, Q ≤ r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β)) := by
  have hS : {r : ℚ | True ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite := by
    simpa [mem_jarnikSet_iff] using hx
  have hden := infinite_image_den_of_abs_sub_le hS
  obtain ⟨q, ⟨r, ⟨_, hr⟩, rfl⟩, hqQ⟩ := hden.exists_gt Q
  exact ⟨r, hqQ.le, hr⟩

/-- Every element of `PaperLib.DiophantineApproximation.oddJarnikSet β` admits odd-denominator
reduced rational approximations of arbitrarily large denominator. -/
theorem exists_odd_den_ge_of_mem_oddJarnikSet {β x : ℝ} (hx : x ∈ oddJarnikSet β) (Q : ℕ) :
    ∃ r : ℚ, Odd r.den ∧ Q ≤ r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β)) := by
  have hden := infinite_image_den_of_abs_sub_le (mem_oddJarnikSet_iff.mp hx)
  obtain ⟨q, ⟨r, ⟨hodd, hr⟩, rfl⟩, hqQ⟩ := hden.exists_gt Q
  exact ⟨r, hodd, hqQ.le, hr⟩

/-- For every $\beta > -1$, every element of `PaperLib.DiophantineApproximation.jarnikSet β` is
irrational. -/
theorem irrational_of_mem_jarnikSet {β x : ℝ} (hβ : -1 < β) (hx : x ∈ jarnikSet β) :
    Irrational x := by
  rintro ⟨q₀, rfl⟩
  have h1β : 0 < 1 + β := by linarith
  obtain ⟨Q, hQ⟩ :=
    ((tendsto_rpow_atTop h1β).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_gt_atTop
      (q₀.den : ℝ) |>.exists_forall_of_atTop
  obtain ⟨r, hrQ, hr_le⟩ := exists_den_ge_of_mem_jarnikSet hx (max Q (q₀.den + 1))
  have hr_ne : r ≠ q₀ := by
    intro heq
    have : q₀.den + 1 ≤ q₀.den := (le_max_right Q (q₀.den + 1)).trans (heq ▸ hrQ)
    omega
  have hnum_ne : (q₀.num : ℤ) * r.den - r.num * q₀.den ≠ 0 := by
    intro h0
    apply hr_ne
    have hq_eq : (q₀ : ℚ) = r := by
      rw [← Rat.num_div_den q₀, ← Rat.num_div_den r, div_eq_div_iff
        (Nat.cast_ne_zero.mpr q₀.den_pos.ne') (Nat.cast_ne_zero.mpr r.den_pos.ne')]
      exact_mod_cast sub_eq_zero.mp h0
    exact hq_eq.symm
  have h1_le_abs : (1 : ℝ) ≤ |((q₀.num : ℤ) * r.den - r.num * q₀.den : ℝ)| := by
    exact_mod_cast Int.one_le_abs hnum_ne
  have hq0_pos : (0 : ℝ) < q₀.den := Nat.cast_pos.mpr q₀.den_pos
  have hr_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hsub_eq : |(q₀ : ℝ) - (r : ℝ)| =
      |((q₀.num : ℤ) * r.den - r.num * q₀.den : ℝ)| / ((q₀.den : ℝ) * r.den) := by
    rw [Rat.cast_def q₀, Rat.cast_def r, div_sub_div _ _ hq0_pos.ne' hr_pos.ne', abs_div,
      abs_of_pos (mul_pos hq0_pos hr_pos), mul_comm (q₀.den : ℝ) (r.num : ℝ)]
  have hlower : 1 / ((q₀.den : ℝ) * r.den) ≤ |(q₀ : ℝ) - (r : ℝ)| := by
    rw [hsub_eq]
    exact div_le_div_of_nonneg_right h1_le_abs (mul_pos hq0_pos hr_pos).le
  have hchain : (r.den : ℝ) ^ (1 + β) ≤ (q₀.den : ℝ) := by
    have hle := hlower.trans hr_le
    rw [div_le_iff₀ (mul_pos hq0_pos hr_pos)] at hle
    have hmul : (r.den : ℝ) ^ (-(2 + β)) * ((q₀.den : ℝ) * r.den) =
        (q₀.den : ℝ) * (r.den : ℝ) ^ (-(1 + β)) := by
      calc (r.den : ℝ) ^ (-(2 + β)) * ((q₀.den : ℝ) * (r.den : ℝ))
          = (q₀.den : ℝ) * ((r.den : ℝ) * (r.den : ℝ) ^ (-(2 + β))) := by ring
        _ = (q₀.den : ℝ) * (r.den : ℝ) ^ (-(1 + β)) := by
            rw [← Real.rpow_one_add' hr_pos.le (by linarith)]
            congr 2; ring
    rw [hmul, Real.rpow_neg hr_pos.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hr_pos _), one_mul] at hle
    exact hle
  exact (hQ r.den ((le_max_left Q _).trans hrQ)).not_ge hchain

end RealJarnikSets

/-! ### Jarník Sets on `UnitAddCircle` and Quotient Dimension Preservation -/

section CircleJarnikSets

/-- The canonical Jarník set $\mathcal{J}_{\mathbb{T}}(\beta) \subseteq \mathbb{R}/\mathbb{Z}$
(`UnitAddCircle`), consisting of circle points $x$ admitting infinitely many reduced rationals
$r \in \mathbb{Q} \cap [0, 1)$ with $\mathrm{dist}(x, r \bmod 1) \le q(r)^{-(2 + \beta)}$. -/
@[expose] def jarnikSetCircle (β : ℝ) : Set UnitAddCircle :=
  {x : UnitAddCircle |
    {r : ℚ | 0 ≤ r ∧ r < 1 ∧ dist x ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite}

/-- Definitional unfolding of `PaperLib.DiophantineApproximation.jarnikSetCircle`. -/
theorem jarnikSetCircle_def (β : ℝ) :
    jarnikSetCircle β = {x : UnitAddCircle |
      {r : ℚ | 0 ≤ r ∧ r < 1 ∧
        dist x ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite} :=
  rfl

/-- Membership characterization for `PaperLib.DiophantineApproximation.jarnikSetCircle`. -/
@[simp, grind =]
theorem mem_jarnikSetCircle_iff {β : ℝ} {x : UnitAddCircle} :
    x ∈ jarnikSetCircle β ↔
      {r : ℚ | 0 ≤ r ∧ r < 1 ∧
        dist x ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite :=
  Iff.rfl

/-- The odd-denominator Jarník set
$\mathcal{J}_{\mathbb{T},\mathrm{odd}}(\beta) \subseteq \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`),
consisting of circle points $x$ admitting infinitely many reduced rationals
$r \in \mathbb{Q} \cap [0, 1)$ with odd denominator $q(r)$ and
$\mathrm{dist}(x, r \bmod 1) \le q(r)^{-(2 + \beta)}$. -/
@[expose] def oddJarnikSetCircle (β : ℝ) : Set UnitAddCircle :=
  {x : UnitAddCircle |
    {r : ℚ | Odd r.den ∧ 0 ≤ r ∧ r < 1 ∧
      dist x ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite}

/-- Definitional unfolding of `PaperLib.DiophantineApproximation.oddJarnikSetCircle`. -/
theorem oddJarnikSetCircle_def (β : ℝ) :
    oddJarnikSetCircle β = {x : UnitAddCircle |
      {r : ℚ | Odd r.den ∧ 0 ≤ r ∧ r < 1 ∧
        dist x ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite} :=
  rfl

/-- Membership characterization for `PaperLib.DiophantineApproximation.oddJarnikSetCircle`. -/
@[simp, grind =]
theorem mem_oddJarnikSetCircle_iff {β : ℝ} {x : UnitAddCircle} :
    x ∈ oddJarnikSetCircle β ↔
      {r : ℚ | Odd r.den ∧ 0 ≤ r ∧ r < 1 ∧
        dist x ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite :=
  Iff.rfl

/-- Every point of `oddJarnikSetCircle β` belongs to `jarnikSetCircle β`. -/
theorem oddJarnikSetCircle_subset_jarnikSetCircle (β : ℝ) :
    oddJarnikSetCircle β ⊆ jarnikSetCircle β := by
  intro x hx
  rw [mem_oddJarnikSetCircle_iff] at hx
  rw [mem_jarnikSetCircle_iff]
  refine hx.mono ?_
  exact fun _ hr ↦ hr.2

/-- The circle Jarník set `jarnikSetCircle β` is antitone in $\beta$. -/
theorem jarnikSetCircle_anti : Antitone jarnikSetCircle := by
  intro β₁ β₂ hβ x hx
  rw [mem_jarnikSetCircle_iff] at hx ⊢
  refine hx.mono ?_
  intro r hr
  exact ⟨hr.1, hr.2.1, hr.2.2.trans <|
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast r.den_pos) (by linarith)⟩

/-- The odd-denominator circle Jarník set `oddJarnikSetCircle β` is antitone in $\beta$. -/
theorem oddJarnikSetCircle_anti : Antitone oddJarnikSetCircle := by
  intro β₁ β₂ hβ x hx
  rw [mem_oddJarnikSetCircle_iff] at hx ⊢
  refine hx.mono ?_
  intro r hr
  exact ⟨hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.trans <|
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast r.den_pos) (by linarith)⟩

private lemma dist_coe_unitAddCircle_le_abs_sub (x y : ℝ) :
    dist (x : UnitAddCircle) (y : UnitAddCircle) ≤ |x - y| := by
  rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
  simpa using round_le (x - y) 0

private lemma coe_unitAddCircle_add_intCast (x : ℝ) (k : ℤ) :
    ((x + (k : ℝ) : ℝ) : UnitAddCircle) = (x : UnitAddCircle) :=
  QuotientAddGroup.eq.mpr ⟨-k, by simp [zsmul_eq_mul]⟩

private lemma mem_Icc_zero_one_add_neg_floor (x : ℝ) : x + (-⌊x⌋ : ℤ) ∈ Icc (0 : ℝ) 1 :=
  ⟨by push_cast; linarith [Int.floor_le x], by push_cast; linarith [Int.lt_floor_add_one x]⟩

private lemma fract_rat_spec {β x : ℝ} {r₀ : ℚ}
    (hr : |x - (r₀ : ℝ)| ≤ (r₀.den : ℝ) ^ (-(2 + β))) :
    let r : ℚ := r₀ + (-⌊r₀⌋ : ℤ)
    r.den = r₀.den ∧ 0 ≤ r ∧ r < 1 ∧
      dist (x : UnitAddCircle) ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β)) := by
  intro r
  have hden : r.den = r₀.den := Rat.add_intCast_den r₀ (-⌊r₀⌋)
  have hcoe : (r : ℝ) = (r₀ : ℝ) + ((-⌊r₀⌋ : ℤ) : ℝ) := by dsimp only [r]; push_cast; rfl
  refine ⟨hden, ?_, ?_, ?_⟩
  · dsimp only [r]; push_cast; linarith [Int.floor_le r₀]
  · dsimp only [r]; push_cast; linarith [Int.lt_floor_add_one r₀]
  · rw [hden, hcoe, coe_unitAddCircle_add_intCast]
    exact (dist_coe_unitAddCircle_le_abs_sub x r₀).trans hr

private lemma infinite_circle_approx_iff_real {β x : ℝ} {P : ℕ → Prop} :
    {r : ℚ | P r.den ∧ 0 ≤ r ∧ r < 1 ∧
        dist (x : UnitAddCircle) ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite ↔
      {r : ℚ | P r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite := by
  constructor
  · intro hinf
    let f : ℚ → ℚ := fun r ↦ r + (round (x - (r : ℝ)) : ℚ)
    have hinj : InjOn f
        {r : ℚ | P r.den ∧ 0 ≤ r ∧ r < 1 ∧
          dist (x : UnitAddCircle) ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))} := by
      intro r₁ hr₁ r₂ hr₂ hEq
      have hdiff : r₁ - r₂ = ((round (x - (r₂ : ℝ)) - round (x - (r₁ : ℝ)) : ℤ) : ℚ) := by
        dsimp only [f] at hEq
        push_cast
        linarith
      have hlt : |(r₁ - r₂ : ℚ)| < 1 := abs_lt.mpr ⟨by linarith [hr₁.2.1, hr₂.2.2.1],
        by linarith [hr₁.2.2.1, hr₂.2.1]⟩
      rw [hdiff] at hlt
      have h0 : round (x - (r₂ : ℝ)) - round (x - (r₁ : ℝ)) = 0 :=
        Int.abs_lt_one_iff.mp (by exact_mod_cast hlt)
      rw [h0, Int.cast_zero] at hdiff
      linarith
    have hmaps : MapsTo f
        {r : ℚ | P r.den ∧ 0 ≤ r ∧ r < 1 ∧
          dist (x : UnitAddCircle) ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))}
        {r : ℚ | P r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))} := by
      intro r hr
      have hden : (f r).den = r.den := Rat.add_intCast_den r (round (x - (r : ℝ)))
      refine ⟨hden ▸ hr.1, ?_⟩
      rw [hden]
      have hdist : dist (x : UnitAddCircle) ((r : ℝ) : UnitAddCircle) = |x - (f r : ℝ)| := by
        rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
        dsimp only [f]
        push_cast
        ring_nf
      exact hdist ▸ hr.2.2.2
    exact (hinf.image hinj).mono hmaps.image_subset
  · intro hinf
    have hden_inf := infinite_image_den_of_abs_sub_le (P := fun r : ℚ ↦ P r.den) hinf
    have hsub : Rat.den '' {r : ℚ | P r.den ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))} ⊆
        Rat.den '' {r : ℚ | P r.den ∧ 0 ≤ r ∧ r < 1 ∧
          dist (x : UnitAddCircle) ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β))} := by
      rintro q ⟨r, ⟨hP, hr⟩, rfl⟩
      obtain ⟨hden, h0, h1, hdist⟩ := fract_rat_spec hr
      exact ⟨r + (-⌊r⌋ : ℤ), ⟨hden ▸ hP, h0, h1, hdist⟩, hden⟩
    exact (hden_inf.mono hsub).of_image

/-- A real number projects into `jarnikSetCircle β` if and only if it belongs to `jarnikSet β`. -/
theorem coe_mem_jarnikSetCircle_iff {β x : ℝ} :
    (x : UnitAddCircle) ∈ jarnikSetCircle β ↔ x ∈ jarnikSet β := by
  simpa only [mem_jarnikSetCircle_iff, mem_jarnikSet_iff, true_and] using
    (infinite_circle_approx_iff_real (β := β) (x := x) (P := fun _ ↦ True))

/-- A real number projects into `oddJarnikSetCircle β` if and only if it belongs to
`oddJarnikSet β`. -/
theorem coe_mem_oddJarnikSetCircle_iff {β x : ℝ} :
    (x : UnitAddCircle) ∈ oddJarnikSetCircle β ↔ x ∈ oddJarnikSet β := by
  simpa only [mem_oddJarnikSetCircle_iff, mem_oddJarnikSet_iff] using
    (infinite_circle_approx_iff_real (β := β) (x := x) (P := Odd))

/-- `jarnikSetCircle β` is the image of `jarnikSet β` under the quotient map
$\mathbb{R} \to \mathbb{R}/\mathbb{Z}$. -/
theorem jarnikSetCircle_eq_image (β : ℝ) :
    jarnikSetCircle β = ((↑) : ℝ → UnitAddCircle) '' jarnikSet β := by
  ext y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro hx
    exact ⟨x, coe_mem_jarnikSetCircle_iff.mp hx, rfl⟩
  · rintro ⟨x', hx', hEq⟩
    exact hEq ▸ coe_mem_jarnikSetCircle_iff.mpr hx'

/-- `jarnikSetCircle β` is the image of `jarnikSet β ∩ [0, 1]` under $\mathbb{R} \to \mathbb{T}$. -/
theorem jarnikSetCircle_eq_image_inter_Icc (β : ℝ) :
    jarnikSetCircle β = ((↑) : ℝ → UnitAddCircle) '' (jarnikSet β ∩ Icc 0 1) := by
  rw [jarnikSetCircle_eq_image]
  refine subset_antisymm ?_ (image_mono inter_subset_left)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x + (-⌊x⌋ : ℤ),
    ⟨(add_intCast_mem_jarnikSet_iff (-⌊x⌋)).mpr hx, mem_Icc_zero_one_add_neg_floor x⟩,
    coe_unitAddCircle_add_intCast x (-⌊x⌋)⟩

/-- `oddJarnikSetCircle β` is the image of `oddJarnikSet β` under
$\mathbb{R} \to \mathbb{R}/\mathbb{Z}$. -/
theorem oddJarnikSetCircle_eq_image (β : ℝ) :
    oddJarnikSetCircle β = ((↑) : ℝ → UnitAddCircle) '' oddJarnikSet β := by
  ext y
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective y
  constructor
  · intro hx
    exact ⟨x, coe_mem_oddJarnikSetCircle_iff.mp hx, rfl⟩
  · rintro ⟨x', hx', hEq⟩
    exact hEq ▸ coe_mem_oddJarnikSetCircle_iff.mpr hx'

/-- `oddJarnikSetCircle β` is the image of `oddJarnikSet β ∩ [0, 1]` under
$\mathbb{R} \to \mathbb{T}$. -/
theorem oddJarnikSetCircle_eq_image_inter_Icc (β : ℝ) :
    oddJarnikSetCircle β = ((↑) : ℝ → UnitAddCircle) '' (oddJarnikSet β ∩ Icc 0 1) := by
  rw [oddJarnikSetCircle_eq_image]
  refine subset_antisymm ?_ (image_mono inter_subset_left)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨x + (-⌊x⌋ : ℤ),
    ⟨(add_intCast_mem_oddJarnikSet_iff (-⌊x⌋)).mpr hx, mem_Icc_zero_one_add_neg_floor x⟩,
    coe_unitAddCircle_add_intCast x (-⌊x⌋)⟩

/-- Every element of `PaperLib.DiophantineApproximation.jarnikSetCircle β` admits reduced rational
approximations in $[0, 1)$ of arbitrarily large denominator. -/
theorem exists_den_ge_of_mem_jarnikSetCircle {β : ℝ} {x : UnitAddCircle}
    (hx : x ∈ jarnikSetCircle β) (Q : ℕ) :
    ∃ r : ℚ, Q ≤ r.den ∧ 0 ≤ r ∧ r < 1 ∧
      dist x ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β)) := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨r₀, hrQ, hr_le⟩ :=
    exists_den_ge_of_mem_jarnikSet (coe_mem_jarnikSetCircle_iff.mp hx) Q
  obtain ⟨hden, h0, h1, hdist⟩ := fract_rat_spec hr_le
  exact ⟨r₀ + (-⌊r₀⌋ : ℤ), hden ▸ hrQ, h0, h1, hdist⟩

/-- Every element of `PaperLib.DiophantineApproximation.oddJarnikSetCircle β` admits
odd-denominator reduced rational approximations in $[0, 1)$ of arbitrarily large denominator. -/
theorem exists_odd_den_ge_of_mem_oddJarnikSetCircle {β : ℝ} {x : UnitAddCircle}
    (hx : x ∈ oddJarnikSetCircle β) (Q : ℕ) :
    ∃ r : ℚ, Odd r.den ∧ Q ≤ r.den ∧ 0 ≤ r ∧ r < 1 ∧
      dist x ((r : ℝ) : UnitAddCircle) ≤ (r.den : ℝ) ^ (-(2 + β)) := by
  obtain ⟨x₀, rfl⟩ := QuotientAddGroup.mk_surjective x
  obtain ⟨r₀, hodd, hrQ, hr_le⟩ :=
    exists_odd_den_ge_of_mem_oddJarnikSet (coe_mem_oddJarnikSetCircle_iff.mp hx) Q
  obtain ⟨hden, h0, h1, hdist⟩ := fract_rat_spec hr_le
  exact ⟨r₀ + (-⌊r₀⌋ : ℤ), hden ▸ hodd, hden ▸ hrQ, h0, h1, hdist⟩

/-- The quotient projection $\mathbb{R} \to \mathbb{R}/\mathbb{Z}$ (`UnitAddCircle`) preserves the
Hausdorff dimension of every subset $S \subseteq \mathbb{R}$. -/
theorem dimH_coe_unitAddCircle_image_eq (S : Set ℝ) :
    dimH (((↑) : ℝ → UnitAddCircle) '' S) = dimH S := by
  let T : ℤ → Set ℝ := fun n ↦ Icc ((n : ℝ) / 2) ((n : ℝ) / 2 + 1 / 2)
  have hcov : (⋃ n : ℤ, T n) = univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true, T, mem_Icc]
    refine ⟨⌊2 * x⌋, ?_, ?_⟩
    · linarith [Int.floor_le (2 * x)]
    · linarith [Int.lt_floor_add_one (2 * x)]
  have hS_eq : S = ⋃ n : ℤ, S ∩ T n := by
    rw [← inter_iUnion, hcov, inter_univ]
  have hpiece : ∀ n : ℤ, dimH (((↑) : ℝ → UnitAddCircle) '' (S ∩ T n)) = dimH (S ∩ T n) := by
    intro n
    have hiso : Isometry (fun x : T n ↦ (x.val : UnitAddCircle)) := by
      rw [isometry_iff_dist_eq]
      intro a b
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, Subtype.dist_eq, Real.dist_eq]
      have hab : |a.val - b.val| ≤ |(1 : ℝ)| / 2 := by
        rw [abs_one, abs_le]
        constructor <;> linarith [a.property.1, a.property.2, b.property.1, b.property.2]
      exact (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).mpr hab
    have himg1 : ((↑) : ℝ → UnitAddCircle) '' (S ∩ T n) =
        (fun x : T n ↦ (x.val : UnitAddCircle)) '' (((↑) : T n → ℝ) ⁻¹' S) := by
      ext y
      simp only [mem_image, mem_inter_iff, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨x, ⟨hxS, hxT⟩, hxy⟩ ↦ ⟨x, hxT, hxS, hxy⟩,
        fun ⟨x, hxT, hxS, hxy⟩ ↦ ⟨x, ⟨hxS, hxT⟩, hxy⟩⟩
    have himg2 : S ∩ T n = ((↑) : T n → ℝ) '' (((↑) : T n → ℝ) ⁻¹' S) := by
      ext y
      simp only [mem_inter_iff, mem_image, mem_preimage, Subtype.exists]
      exact ⟨fun ⟨hyS, hyT⟩ ↦ ⟨y, hyT, hyS, rfl⟩,
        fun ⟨x, hxT, hxS, hxy⟩ ↦ hxy ▸ ⟨hxS, hxT⟩⟩
    rw [himg1, hiso.dimH_image, himg2, isometry_subtypeVal.dimH_image]
  conv_lhs => rw [hS_eq, image_iUnion, dimH_iUnion]
  conv_rhs => rw [hS_eq, dimH_iUnion]
  congr 1
  ext n
  exact hpiece n

end CircleJarnikSets

/-! ### Exact Hausdorff Dimension Theorems -/

section ExactHausdorffDimension

/-- Upper bound $\dim_{\mathrm{H}}(\mathcal{J}(\beta)) \le \frac{2}{2 + \beta}$ for every
$\beta > 0$, deduced from the Jarník–Besicovitch upper bound for $\mathcal{W}_1(q \mapsto
q^{-(1 + \beta)})$. -/
theorem dimH_jarnikSet_le {β : ℝ} (hβ : 0 < β) :
    dimH (jarnikSet β) ≤ ENNReal.ofReal (2 / (2 + β)) := by
  let e : ℝ ≃ᵢ (Fin 1 → ℝ) := (IsometryEquiv.funUnique (Fin 1) ℝ).symm
  have hsub : e '' jarnikSet β ⊆
      psiApproximableSet (Fin 1) (fun q : ℕ ↦ (q : ℝ) ^ (-(1 + β))) := by
    rintro _ ⟨x, hx, rfl⟩
    rw [mem_psiApproximableSet_iff_infinite]
    have hS : {r : ℚ | True ∧ |x - (r : ℝ)| ≤ (r.den : ℝ) ^ (-(2 + β))}.Infinite := by
      simpa [mem_jarnikSet_iff] using hx
    refine (infinite_image_den_of_abs_sub_le hS).mono ?_
    rintro q ⟨r, ⟨_, hr⟩, rfl⟩
    refine ⟨r.den_pos, fun _ ↦ r.num, fun i ↦ ?_⟩
    have hq_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
    have hvec : e x i = x := rfl
    rw [hvec]
    have hmul_eq : |(r.den : ℝ) * x - r.num| = (r.den : ℝ) * |x - (r : ℝ)| := by
      conv_rhs => rw [← abs_of_pos hq_pos, ← abs_mul, Rat.cast_def, mul_sub,
        mul_div_cancel₀ _ hq_pos.ne']
    rw [hmul_eq]
    calc (r.den : ℝ) * |x - (r : ℝ)|
        ≤ (r.den : ℝ) * (r.den : ℝ) ^ (-(2 + β)) :=
          mul_le_mul_of_nonneg_left hr hq_pos.le
      _ = (r.den : ℝ) ^ (-(1 + β)) := by
          rw [← Real.rpow_one_add' hq_pos.le (by linarith)]
          congr 1; ring
  have hτ : (Fintype.card (Fin 1) : ℝ)⁻¹ < 1 + β := by simp [hβ]
  have hdim := (dimH_mono hsub).trans (dimH_psiApproximableSet_rpow_neg_le hτ)
  rw [e.dimH_image] at hdim
  have hval : (Fintype.card (Fin 1) + 1 : ℝ) / ((1 + β) + 1) = 2 / (2 + β) := by
    simp only [Fintype.card_fin, Nat.cast_one]; ring
  rwa [hval] at hdim

/-- **Critical Hausdorff measure divergence for odd-denominator Jarník sets**: for every
$\beta > 0$, the $\frac{2}{2 + \beta}$-dimensional Hausdorff measure of
$\mathcal{J}_{\mathrm{odd}}(\beta) \cap [0, 1]$ is $+\infty$, via the Beresnevich–Velani Mass
Transference Principle. -/
theorem hausdorffMeasure_oddJarnikSet_inter_Icc_eq_top {β : ℝ} (hβ : 0 < β) :
    μH[2 / (2 + β)] (oddJarnikSet β ∩ Icc 0 1) = ⊤ := by
  -- Step 1: Set critical exponent s ∈ (0, 1) and enumerate odd-denominator rationals in [0, 1].
  let s : ℝ := 2 / (2 + β)
  have hs0 : 0 < s := by dsimp only [s]; positivity
  have hs1 : s < 1 := by
    dsimp only [s]
    rw [div_lt_one (by linarith)]
    linarith
  let Qodd : Set ℚ := {r : ℚ | Odd r.den ∧ (0 : ℝ) ≤ r ∧ (r : ℝ) ≤ 1}
  have hQodd_inf : Qodd.Infinite := by
    refine Set.infinite_of_injective_forall_mem
      (f := fun k : ℕ ↦ (1 : ℚ) / ((2 * k + 1 : ℕ) : ℚ)) ?_ fun k ↦ ?_
    · intro a b hab
      have hEq : ((2 * a + 1 : ℕ) : ℚ) = ((2 * b + 1 : ℕ) : ℚ) := by
        simpa [one_div, inv_inj] using hab
      have hNat : 2 * a + 1 = 2 * b + 1 := by exact_mod_cast hEq
      omega
    · have hpos : 0 < 2 * k + 1 := by omega
      have hden : ((1 : ℚ) / ((2 * k + 1 : ℕ) : ℚ)).den = 2 * k + 1 := by
        rw [one_div, Rat.inv_natCast_den_of_pos hpos]
      refine ⟨by rw [hden]; exact ⟨k, rfl⟩, ?_, ?_⟩
      · positivity
      · push_cast
        rw [div_le_one (by positivity)]
        exact_mod_cast hpos
  let e : ℕ ≃ Qodd :=
    (@Denumerable.eqv Qodd
      (@Denumerable.ofEncodableOfInfinite Qodd (Encodable.ofCountable Qodd)
        hQodd_inf.to_subtype)).symm
  -- Step 2: Verify rᵢ → 0 and the s-dilated radii rᵢ^s = q(rᵢ)⁻².
  let x : ℕ → ℝ := fun i ↦ ((e i).val : ℝ)
  let r : ℕ → ℝ := fun i ↦ ((e i).val.den : ℝ) ^ (-(2 + β))
  have hx : ∀ i, x i ∈ Icc (0 : ℝ) 1 := fun i ↦ ⟨(e i).property.2.1, (e i).property.2.2⟩
  have hr : ∀ i, 0 < r i := fun i ↦
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (e i).val.den_pos) _
  have hden_tend : Tendsto (fun i : ℕ ↦ (e i).val.den) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro N
    have hfin_Q : {q : Qodd | q.val.den ≤ N}.Finite := by
      refine ((isBounded_Icc (0 : ℝ) 1).finite_setOf_rat_den_le N).preimage
        Subtype.val_injective.injOn |>.subset ?_
      intro q hq
      exact ⟨hq, q.property.2.1, q.property.2.2⟩
    have hfin_N : (e ⁻¹' {q : Qodd | q.val.den ≤ N}).Finite :=
      hfin_Q.preimage e.injective.injOn
    obtain ⟨M, hM⟩ := hfin_N.bddAbove
    refine ⟨M + 1, fun i hi ↦ ?_⟩
    by_contra hlt
    push Not at hlt
    exact (Nat.lt_of_succ_le hi).not_ge (hM (le_of_lt hlt))
  have hr_tend : Tendsto r atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith : 0 < 2 + β)).comp
      (tendsto_natCast_atTop_atTop.comp hden_tend)
  have hrs : ∀ i, r i ^ s = ((e i).val.den : ℝ) ^ (-(2 : ℝ)) := fun i ↦ by
    dsimp only [r, s]
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    congr 1
    field_simp [show (2 + β : ℝ) ≠ 0 by linarith]
  -- Step 3: Show the dilated limsup set covers every irrational in [0, 1], hence has full measure.
  have hfull : ∀ z ∈ Icc (0 : ℝ) 1, ∀ ρ : ℝ, 0 < ρ →
      (volume.restrict (Icc (0 : ℝ) 1))
        (ball z ρ ∩ limsup (fun i ↦ ball (x i) (r i ^ s)) atTop) =
      (volume.restrict (Icc (0 : ℝ) 1)) (ball z ρ) := by
    intro z _ ρ _
    let L : Set ℝ := limsup (fun i ↦ ball (x i) (r i ^ s)) atTop
    have hdiff_sub : Icc (0 : ℝ) 1 \ L ⊆ range ((↑) : ℚ → ℝ) := by
      intro y ⟨hyIcc, hyL⟩
      by_contra hy_irr
      have hirr : Irrational y := hy_irr
      have hinf := infinite_odd_den_approx_Icc hirr hyIcc
      apply hyL
      rw [mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite]
      let S : Set ℚ :=
        {q : ℚ | Odd q.den ∧ (0 : ℝ) ≤ q ∧ (q : ℝ) ≤ 1 ∧
          |y - (q : ℝ)| < (q.den : ℝ) ^ (-(2 : ℝ))}
      have hmaps : MapsTo (fun q : ℚ ↦ if hq : q ∈ Qodd then e.symm ⟨q, hq⟩ else 0)
          S {i : ℕ | y ∈ ball (x i) (r i ^ s)} := by
        intro q hq
        have hqQ : q ∈ Qodd := ⟨hq.1, hq.2.1, hq.2.2.1⟩
        simp only [mem_ofPred_eq, mem_ball, Real.dist_eq, hrs, x, hqQ, ↓reduceDIte]
        simpa only [Equiv.apply_symm_apply] using hq.2.2.2
      have hinj : InjOn (fun q : ℚ ↦ if hq : q ∈ Qodd then e.symm ⟨q, hq⟩ else 0) S := by
        intro q₁ hq₁ q₂ hq₂ hEq
        have h1 : q₁ ∈ Qodd := ⟨hq₁.1, hq₁.2.1, hq₁.2.2.1⟩
        have h2 : q₂ ∈ Qodd := ⟨hq₂.1, hq₂.2.1, hq₂.2.2.1⟩
        simp only [h1, h2, ↓reduceDIte] at hEq
        exact congrArg Subtype.val (e.symm.injective hEq)
      exact (hinf.image hinj).mono hmaps.image_subset
    have hnull : (volume.restrict (Icc (0 : ℝ) 1)) (ball z ρ \ L) = 0 := by
      rw [Measure.restrict_apply' measurableSet_Icc]
      refine measure_mono_null (fun y ⟨⟨_, hyL⟩, hyIcc⟩ ↦ hdiff_sub ⟨hyIcc, hyL⟩) ?_
      exact (countable_range ((↑) : ℚ → ℝ)).measure_zero volume
    refine le_antisymm (measure_mono inter_subset_left) ?_
    calc (volume.restrict (Icc (0 : ℝ) 1)) (ball z ρ)
        ≤ (volume.restrict (Icc (0 : ℝ) 1)) ((ball z ρ ∩ L) ∪ (ball z ρ \ L)) :=
          measure_mono fun y hy ↦ by
            by_cases hyL : y ∈ L
            · exact Or.inl ⟨hy, hyL⟩
            · exact Or.inr ⟨hy, hyL⟩
      _ ≤ (volume.restrict (Icc (0 : ℝ) 1)) (ball z ρ ∩ L) +
            (volume.restrict (Icc (0 : ℝ) 1)) (ball z ρ \ L) :=
          measure_union_le _ _
      _ = (volume.restrict (Icc (0 : ℝ) 1)) (ball z ρ ∩ L) := by rw [hnull, add_zero]
  -- Step 4: Apply Beresnevich–Velani mass transference and embed into oddJarnikSet β ∩ [0, 1].
  have htop := MeasureTheory.gaugeHausdorffMeasure_inter_limsup_Icc_rpow_eq_top hs0 hs1 hx hr
    hr_tend hfull (z := 0) ⟨le_rfl, zero_le_one⟩ (ρ := 2) zero_lt_two
  rw [MeasureTheory.gaugeHausdorffMeasure_rpow hs0] at htop
  have hsub : ball (0 : ℝ) 2 ∩ Icc (0 : ℝ) 1 ∩ limsup (fun i ↦ ball (x i) (r i)) atTop ⊆
      oddJarnikSet β ∩ Icc 0 1 := by
    rintro y ⟨⟨_, hyIcc⟩, hyL⟩
    refine ⟨?_, hyIcc⟩
    rw [mem_oddJarnikSet_iff]
    rw [mem_limsup_iff_frequently_mem, Nat.frequently_atTop_iff_infinite] at hyL
    have hinj : InjOn (fun i : ℕ ↦ (e i).val) {i : ℕ | y ∈ ball (x i) (r i)} :=
      (Subtype.val_injective.comp e.injective).injOn
    refine (hyL.image hinj).mono ?_
    rintro q ⟨i, hi, rfl⟩
    rw [mem_ofPred_eq, mem_ball, Real.dist_eq] at hi
    exact ⟨(e i).property.1, hi.le⟩
  exact eq_top_iff.mpr (htop.ge.trans (measure_mono hsub))

/-- Exact Hausdorff dimension of the odd-denominator Jarník set restricted to $[0, 1]$:
$\dim_{\mathrm{H}}(\mathcal{J}_{\mathrm{odd}}(\beta) \cap [0, 1]) = \frac{2}{2 + \beta}$ for
every $\beta > 0$. -/
theorem dimH_oddJarnikSet_inter_Icc {β : ℝ} (hβ : 0 < β) :
    dimH (oddJarnikSet β ∩ Icc 0 1) = ENNReal.ofReal (2 / (2 + β)) := by
  refine le_antisymm ?_ ?_
  · exact (dimH_mono (inter_subset_left.trans (oddJarnikSet_subset_jarnikSet β))).trans
      (dimH_jarnikSet_le hβ)
  · let d : ℝ≥0 := ⟨2 / (2 + β), by positivity⟩
    have hd : (d : ℝ≥0∞) = ENNReal.ofReal (2 / (2 + β)) := ENNReal.ofReal_coe_nnreal.symm
    rw [← hd]
    exact le_dimH_of_hausdorffMeasure_eq_top (hausdorffMeasure_oddJarnikSet_inter_Icc_eq_top hβ)

/-- Exact Hausdorff dimension of the Jarník set restricted to $[0, 1]$:
$\dim_{\mathrm{H}}(\mathcal{J}(\beta) \cap [0, 1]) = \frac{2}{2 + \beta}$ for every $\beta > 0$. -/
theorem dimH_jarnikSet_inter_Icc {β : ℝ} (hβ : 0 < β) :
    dimH (jarnikSet β ∩ Icc 0 1) = ENNReal.ofReal (2 / (2 + β)) :=
  le_antisymm
    ((dimH_mono inter_subset_left).trans (dimH_jarnikSet_le hβ))
    ((dimH_oddJarnikSet_inter_Icc hβ).ge.trans
      (dimH_mono (inter_subset_inter_left _ (oddJarnikSet_subset_jarnikSet β))))

/-- Exact Hausdorff dimension of the odd-denominator Jarník set on $\mathbb{R}$:
$\dim_{\mathrm{H}}(\mathcal{J}_{\mathrm{odd}}(\beta)) = \frac{2}{2 + \beta}$ for every
$\beta > 0$. -/
theorem dimH_oddJarnikSet {β : ℝ} (hβ : 0 < β) :
    dimH (oddJarnikSet β) = ENNReal.ofReal (2 / (2 + β)) :=
  le_antisymm
    ((dimH_mono (oddJarnikSet_subset_jarnikSet β)).trans (dimH_jarnikSet_le hβ))
    ((dimH_oddJarnikSet_inter_Icc hβ).ge.trans (dimH_mono inter_subset_left))

/-- **Jarník–Besicovitch exact Hausdorff dimension theorem on $\mathbb{R}$**:
$\dim_{\mathrm{H}}(\mathcal{J}(\beta)) = \frac{2}{2 + \beta}$ for every $\beta > 0$. -/
theorem dimH_jarnikSet {β : ℝ} (hβ : 0 < β) :
    dimH (jarnikSet β) = ENNReal.ofReal (2 / (2 + β)) :=
  le_antisymm
    (dimH_jarnikSet_le hβ)
    ((dimH_oddJarnikSet hβ).ge.trans (dimH_mono (oddJarnikSet_subset_jarnikSet β)))

/-- Exact Hausdorff dimension of the odd-denominator Jarník set on `UnitAddCircle`:
$\dim_{\mathrm{H}}(\mathcal{J}_{\mathbb{T},\mathrm{odd}}(\beta)) = \frac{2}{2 + \beta}$ for every
$\beta > 0$. -/
theorem dimH_oddJarnikSetCircle {β : ℝ} (hβ : 0 < β) :
    dimH (oddJarnikSetCircle β) = ENNReal.ofReal (2 / (2 + β)) := by
  rw [oddJarnikSetCircle_eq_image_inter_Icc, dimH_coe_unitAddCircle_image_eq,
    dimH_oddJarnikSet_inter_Icc hβ]

/-- Exact Hausdorff dimension of the Jarník set on `UnitAddCircle`:
$\dim_{\mathrm{H}}(\mathcal{J}_{\mathbb{T}}(\beta)) = \frac{2}{2 + \beta}$ for every $\beta > 0$. -/
theorem dimH_jarnikSetCircle {β : ℝ} (hβ : 0 < β) :
    dimH (jarnikSetCircle β) = ENNReal.ofReal (2 / (2 + β)) := by
  rw [jarnikSetCircle_eq_image_inter_Icc, dimH_coe_unitAddCircle_image_eq,
    dimH_jarnikSet_inter_Icc hβ]

end ExactHausdorffDimension

/-! ### Nontrivial Positive and Negative Witnesses -/

section Witnesses

/-- Every badly approximable real number lies outside
`PaperLib.DiophantineApproximation.jarnikSet β` for all $\beta > 0$. -/
theorem notMem_jarnikSet_of_badlyApproximable {ξ β : ℝ} (hξ : BadlyApproximable ξ) (hβ : 0 < β) :
    ξ ∉ jarnikSet β := by
  intro hmem
  obtain ⟨c, hc, hlow⟩ := badlyApproximable_iff_forall_ratCast.mp hξ
  obtain ⟨Q, hQ⟩ :=
    ((tendsto_rpow_neg_atTop hβ).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually
      (gt_mem_nhds hc) |>.exists_forall_of_atTop
  obtain ⟨r, hrQ, hr_le⟩ := exists_den_ge_of_mem_jarnikSet hmem Q
  have hden_pos : (0 : ℝ) < r.den := Nat.cast_pos.mpr r.den_pos
  have hc_le : c ≤ (r.den : ℝ) ^ (-β) := by
    have hle := (hlow r).trans hr_le
    rw [div_le_iff₀ (pow_pos hden_pos 2)] at hle
    calc c ≤ (r.den : ℝ) ^ (-(2 + β)) * (r.den : ℝ) ^ 2 := hle
      _ = (r.den : ℝ) ^ (-(2 + β)) * (r.den : ℝ) ^ (2 : ℝ) := by rw [Real.rpow_two]
      _ = (r.den : ℝ) ^ (-β) := by rw [← Real.rpow_add hden_pos]; congr 1; ring
  exact (hQ r.den hrQ).not_ge hc_le

/-- Negative witness on $\mathbb{R}$: $\sqrt{2} \notin \mathcal{J}(\beta)$ for every $\beta > 0$. -/
theorem sqrt_two_notMem_jarnikSet {β : ℝ} (hβ : 0 < β) : √2 ∉ jarnikSet β :=
  notMem_jarnikSet_of_badlyApproximable badlyApproximable_sqrt_two hβ

/-- Negative witness on `UnitAddCircle`: $(\sqrt{2} \bmod 1) \notin \mathcal{J}_{\mathbb{T}}(\beta)$
for every $\beta > 0$. -/
theorem coe_sqrt_two_notMem_jarnikSetCircle {β : ℝ} (hβ : 0 < β) :
    (√2 : UnitAddCircle) ∉ jarnikSetCircle β :=
  fun h ↦ sqrt_two_notMem_jarnikSet hβ (coe_mem_jarnikSetCircle_iff.mp h)

/-- Positive witness on $\mathbb{R}$: for every $\beta > 0$,
$\mathcal{J}_{\mathrm{odd}}(\beta) \cap [0, 1]$ is nonempty. -/
theorem exists_mem_oddJarnikSet_inter_Icc {β : ℝ} (hβ : 0 < β) :
    ∃ x : ℝ, x ∈ oddJarnikSet β ∩ Icc 0 1 := by
  by_contra h
  have hemp : oddJarnikSet β ∩ Icc 0 1 = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx ↦ h ⟨x, hx⟩
  have htop := hausdorffMeasure_oddJarnikSet_inter_Icc_eq_top hβ
  rw [hemp, measure_empty] at htop
  exact ENNReal.zero_ne_top htop

/-- Positive witness on `UnitAddCircle`: for every $\beta > 0$,
$\mathcal{J}_{\mathbb{T},\mathrm{odd}}(\beta)$ is nonempty. -/
theorem exists_mem_oddJarnikSetCircle {β : ℝ} (hβ : 0 < β) :
    ∃ x : UnitAddCircle, x ∈ oddJarnikSetCircle β := by
  obtain ⟨x, hx, _⟩ := exists_mem_oddJarnikSet_inter_Icc hβ
  exact ⟨(x : UnitAddCircle), coe_mem_oddJarnikSetCircle_iff.mpr hx⟩

end Witnesses

end PaperLib.DiophantineApproximation

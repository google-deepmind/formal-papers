/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import PaperLib.NumberTheory.ArithmeticFunction.RamanujanSum

import Mathlib.Analysis.Real.Pi.Leibniz
import TauCeti.NumberTheory.LSeries.BoundaryConvergence.DirichletEulerProduct

/-!
# Möbius Reciprocal Sums and Convergence of Ramanujan Trigonometrical Series

This module establishes, unconditionally under standard Lean axioms, the classical boundary
convergence theorems for reciprocal Dirichlet series twisted by the Möbius function $\mu$, and
deduces the convergence of Ramanujan's trigonometrical series $\sum_{n \ge 1} c_n(m) / n = 0$
and $\sum_{i \ge 0} (-1)^i c_{2i+1}(n) / (2i + 1) = (4 / \pi) \sum_{d \mid n,\, d \text{ odd}}
(-1)^{(d-1)/2}$.

## Main results

- `DirichletCharacter.tendsto_sum_Icc_mul_moebius_div_inv_LFunction_one`: for every non-principal
  complex Dirichlet character $\chi \pmod{N}$, the partial sums
  $\sum_{n=1}^K \chi(n) \mu(n) / n$ converge to $L(1, \chi)^{-1}$ as $K \to \infty$.
- `ArithmeticFunction.moebiusReciprocalSumZero`: the Euler–Landau Möbius reciprocal sum
  $\sum_{k=1}^\infty \mu(k) / k = 0$.
- `ArithmeticFunction.tendsto_sum_Icc_ramanujanSum_div_zero`: Ramanujan's vanishing identity
  $\sum_{n=1}^\infty c_n(m) / n = 0$ for every integer $m \ge 1$.
- `ArithmeticFunction.oddMoebiusAlternatingReciprocalSumEq`: Landau's modulo-$4$ alternating
  Möbius reciprocal sum $\sum_{j=0}^\infty (-1)^j \mu(2j + 1) / (2j + 1) = 4 / \pi$.
- `ArithmeticFunction.tendsto_sum_range_alternating_odd_ramanujanSum_div`: Ramanujan's modulo-$4$
  series identity $\sum_{i=0}^\infty (-1)^i c_{2i+1}(n) / (2i + 1) =
  (4 / \pi) \sum_{d \mid n,\, d \text{ odd}} (-1)^{(d-1)/2}$ for every $n \ge 1$.

## References

* E. Landau, *Neuer Beweis der Gleichung $\sum_{k=1}^\infty \frac{\mu(k)}{k} = 0$* (1899),
  Inaugural-Dissertation, Berlin; and *Handbuch der Lehre von der Verteilung der Primzahlen*,
  Vol. 2 (1909), Teubner, Leipzig, §§156–164.
* S. Ramanujan, *On certain trigonometrical sums and their applications in the theory of numbers*,
  Trans. Cambridge Philos. Soc. **22** (1918), no. 13, 259–276.
* [G. H. Hardy and E. M. Wright, *An Introduction to the Theory of Numbers*][hardy2008introduction]
  (2008), 6th ed., Oxford University Press, Sections 5.6 and 16.6,
  DOI `10.1093/oso/9780199219858.001.0001`, ISBN `978-0-19-921986-5`.
* H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory* (2007),
  Cambridge Studies in Advanced Mathematics **97**, Cambridge University Press, Cambridge,
  Chapters 4 and 6, DOI `10.1017/cbo9780511618314`, ISBN `978-0-521-84903-6`.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory* (1995), Cambridge
  Studies in Advanced Mathematics **46**, Cambridge University Press, Cambridge, Chapter II.4,
  ISBN `0-521-41261-7`.
* Hartosh Singh Bal, *Constancy of an Infinite Cyclotomic Product via Ramanujan Sums*,
  arXiv:2511.16975 (2026) (source licensed under CC BY 4.0).

## Tags

Möbius function, Ramanujan sum, Dirichlet L-function, Dirichlet series, boundary convergence
-/

public section

open Finset Filter Complex
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta Topology

private lemma norm_moebius_cast_le_one (n : ℕ) :
    ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rcases ArithmeticFunction.moebius_eq_or n with h | h | h <;> simp [h]

private lemma lSeriesHasSum_one (s : ℂ) :
    LSeriesHasSum (⇑(1 : ArithmeticFunction ℂ)) s 1 := by
  rw [LSeriesHasSum]
  convert hasSum_single 1 (fun n hn ↦ ?_) using 1
  · simp
  · rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp [LSeries.term_of_ne_zero hn0, ArithmeticFunction.one_apply_ne hn]

namespace DirichletCharacter

private lemma norm_mul_moebius_le_one {N : ℕ} (χ : DirichletCharacter ℂ N) (n : ℕ) :
    ‖χ n * (ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_mul (DirichletCharacter.norm_le_one χ (n : ZMod N))
    (norm_moebius_cast_le_one n) (norm_nonneg _) zero_le_one).trans_eq (mul_one 1)

private lemma lSeriesHasSum_mul_moebius_inv {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N}
    {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ χ n * (ArithmeticFunction.moebius n : ℂ)) s (LFunction χ s)⁻¹ := by
  let f : ArithmeticFunction ℂ :=
    ⟨fun n ↦ χ n * (ArithmeticFunction.moebius n : ℂ), by simp⟩
  let g : ArithmeticFunction ℂ := ⟨fun n ↦ if n = 0 then 0 else χ n, by simp⟩
  have hf_sum : LSeriesSummable (⇑f) s :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n _ ↦ norm_mul_moebius_le_one χ n) hs
  have hg_summable : LSeriesSummable (⇑g) s :=
    LSeriesSummable_of_bounded_of_one_lt_re
      (fun n hn ↦ by
        simp only [g, ArithmeticFunction.coe_mk, hn, ↓reduceIte]
        exact DirichletCharacter.norm_le_one χ (n : ZMod N)) hs
  have hg_eq : LSeries (⇑g) s = LSeries (fun n ↦ χ n) s :=
    LSeries_congr (s := s) fun {n} hn ↦ by simp [g, hn]
  have hg_sum : LSeriesHasSum (⇑g) s (LFunction χ s) := by
    have hL : LFunction χ s = LSeries (⇑g) s := (LFunction_eq_LSeries χ hs).trans hg_eq.symm
    exact hL ▸ hg_summable.hasSum
  have hfg : f * g = 1 := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · rw [ArithmeticFunction.mul_apply]
      have hterm : ∀ x ∈ n.divisorsAntidiagonal,
          f x.1 * g x.2 = χ n * (ArithmeticFunction.moebius x.1 : ℂ) := by
        intro x hx
        have hmul : x.1 * x.2 = n := (Nat.mem_divisorsAntidiagonal.mp hx).1
        have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul (hmul.trans_ne hn0)
        have hcast : (x.1 : ZMod N) * (x.2 : ZMod N) = (n : ZMod N) := by
          rw [← Nat.cast_mul, hmul]
        simp only [f, g, ArithmeticFunction.coe_mk, hx2, ↓reduceIte]
        calc χ x.1 * (ArithmeticFunction.moebius x.1 : ℂ) * χ x.2
            = (χ (x.1 : ZMod N) * χ (x.2 : ZMod N)) * (ArithmeticFunction.moebius x.1 : ℂ) := by
                ring
          _ = χ ((x.1 : ZMod N) * (x.2 : ZMod N)) * (ArithmeticFunction.moebius x.1 : ℂ) := by
                rw [map_mul]
          _ = χ n * (ArithmeticFunction.moebius x.1 : ℂ) := by rw [hcast]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hmz : ∑ x ∈ n.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℂ) =
          (1 : ArithmeticFunction ℂ) n := by
        have h1 := congrArg (fun h : ArithmeticFunction ℂ ↦ h n)
          (ArithmeticFunction.coe_moebius_mul_coe_zeta (R := ℂ))
        rw [ArithmeticFunction.mul_apply] at h1
        refine Eq.trans ?_ h1
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hx2 : x.2 ≠ 0 := right_ne_zero_of_mul
          ((Nat.mem_divisorsAntidiagonal.mp hx).1.trans_ne hn0)
        simp [hx2]
      rw [hmz]
      by_cases hn1 : n = 1 <;> simp [hn1]
  have hprod : LSeriesHasSum (⇑(f * g)) s (LSeries (⇑f) s * LFunction χ s) :=
    ArithmeticFunction.LSeriesHasSum_mul hf_sum.hasSum hg_sum
  rw [hfg] at hprod
  have hmul_eq : LSeries (⇑f) s * LFunction χ s = 1 := hprod.unique (lSeriesHasSum_one s)
  have heq_inv : LSeries (⇑f) s = (LFunction χ s)⁻¹ := eq_inv_of_mul_eq_one_left hmul_eq
  rw [← heq_inv]
  exact hf_sum.hasSum

/-- For every non-principal complex Dirichlet character `χ` modulo `N ≥ 1`, the reciprocal
partial sums `∑_{n=1}^K χ(n) μ(n) / n` converge to `L(1, χ)⁻¹` as `K → ∞`. -/
theorem tendsto_sum_Icc_mul_moebius_div_inv_LFunction_one
    {N : ℕ} [NeZero N] {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    Tendsto
      (fun K : ℕ ↦ ∑ n ∈ Finset.Icc 1 K, χ n * (ArithmeticFunction.moebius n : ℂ) / (n : ℂ))
      atTop (𝓝 (LFunction χ 1)⁻¹) := by
  refine TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one_of_analyticAt (M := 1)
    (fun n _ ↦ norm_mul_moebius_le_one χ n) (fun s hs ↦ ?_)
    (fun _ hs ↦ lSeriesHasSum_mul_moebius_inv hs)
  have hdiff : AnalyticAt ℂ (LFunction χ) s := (differentiable_LFunction hχ).analyticAt s
  have hne : LFunction χ s ≠ 0 := LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) (by simp [hs])
  exact hdiff.inv hne

end DirichletCharacter

namespace ArithmeticFunction

private lemma lSeriesHasSum_moebius_eq_sub_mul_inv_zetaOne {s : ℂ} (hs : 1 < s.re) :
    LSeriesHasSum (fun n ↦ (μ n : ℂ)) s ((s - 1) * (riemannZeta₁ s)⁻¹) := by
  have hf_sum : LSeriesSummable (⇑(↑μ : ArithmeticFunction ℂ)) s :=
    LSeriesSummable_of_bounded_of_one_lt_re (fun n _ ↦ norm_moebius_cast_le_one n) hs
  have hg_sum : LSeriesHasSum (⇑(↑ζ : ArithmeticFunction ℂ)) s (riemannZeta s) :=
    ArithmeticFunction.LSeriesHasSum_zeta hs
  have hprod : LSeriesHasSum (⇑((↑μ : ArithmeticFunction ℂ) * ↑ζ)) s
      (LSeries (⇑(↑μ : ArithmeticFunction ℂ)) s * riemannZeta s) :=
    ArithmeticFunction.LSeriesHasSum_mul hf_sum.hasSum hg_sum
  rw [ArithmeticFunction.coe_moebius_mul_coe_zeta] at hprod
  have hmul_eq : LSeries (⇑(↑μ : ArithmeticFunction ℂ)) s * riemannZeta s = 1 :=
    hprod.unique (lSeriesHasSum_one s)
  have hs1 : s ≠ 1 := by
    intro h
    simp [h] at hs
  have heq : LSeries (⇑(↑μ : ArithmeticFunction ℂ)) s = (s - 1) * (riemannZeta₁ s)⁻¹ := by
    rw [eq_inv_of_mul_eq_one_left hmul_eq, inv_riemannZeta_eq_sub_mul_of_ne_one hs1]
  rw [← heq]
  exact hf_sum.hasSum

/-- **Euler–Landau Möbius reciprocal convergence theorem** (equivalent to the Prime Number
Theorem): `∑_{k=1}^N μ(k) / k → 0` as `N → ∞`. -/
theorem moebiusReciprocalSumZero : MoebiusReciprocalSumZero := by
  have hC : Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.Icc 1 N, (μ k : ℂ) / (k : ℂ)) atTop
      (𝓝 ((1 - 1 : ℂ) * (riemannZeta₁ 1)⁻¹)) := by
    refine TauCeti.LSeries.boundedDirichlet_tendsto_ordered_at_one_of_analyticAt (M := 1)
      (fun n _ ↦ norm_moebius_cast_le_one n) (fun s hs ↦ ?_)
      (fun _ hs ↦ lSeriesHasSum_moebius_eq_sub_mul_inv_zetaOne hs)
    have hnum : AnalyticAt ℂ (fun z : ℂ ↦ z - 1) s := analyticAt_id.sub analyticAt_const
    have hden : AnalyticAt ℂ riemannZeta₁ s := differentiable_riemannZeta₁.analyticAt s
    have hne : riemannZeta₁ s ≠ 0 := by
      by_cases hs1 : s = 1
      · rw [hs1, riemannZeta₁_one]
        exact one_ne_zero
      · have hζ : riemannZeta s ≠ 0 := riemannZeta_ne_zero_of_one_le_re (by simp [hs])
        rw [riemannZeta_eq_inv_sub_mul hs1] at hζ
        exact right_ne_zero_of_mul hζ
    exact hnum.mul (hden.inv hne)
  rw [sub_self, zero_mul] at hC
  have hR := (Complex.continuous_re.tendsto 0).comp hC
  rw [MoebiusReciprocalSumZero_def]
  refine hR.congr fun N ↦ ?_
  simp only [Function.comp_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hcast : ((μ k : ℂ) / (k : ℂ)) = (((μ k : ℝ) / (k : ℝ) : ℝ) : ℂ) := by push_cast; rfl
  rw [hcast, Complex.ofReal_re]

/-- **Ramanujan's vanishing identity**: for every integer `m ≥ 1`,
`∑_{n=1}^N c_n(m) / n → 0` as `N → ∞`. -/
theorem tendsto_sum_Icc_ramanujanSum_div_zero {m : ℕ} (hm : 1 ≤ m) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.Icc 1 N, (ramanujanSum m n : ℝ) / (n : ℝ))
      atTop (𝓝 0) :=
  moebiusReciprocalSumZero_iff_forall_ramanujanSum_tendsto.mp moebiusReciprocalSumZero m hm

private noncomputable def chiMod4 : DirichletCharacter ℂ 4 :=
  ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)

private lemma chiMod4_apply_nat (n : ℕ) : chiMod4 n = (ZMod.χ₄ (n : ZMod 4) : ℂ) := by
  simp [chiMod4, MulChar.ringHomComp_apply]

private lemma chiMod4_ne_one : chiMod4 ≠ 1 := by
  intro h
  have h3 : chiMod4 (3 : ℕ) = (1 : DirichletCharacter ℂ 4) (3 : ℕ) := by rw [h]
  rw [chiMod4_apply_nat] at h3
  have hz3 : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
  have hu3 : IsUnit ((3 : ℕ) : ZMod 4) := ⟨⟨3, 3, by decide, by decide⟩, rfl⟩
  rw [hz3, MulChar.one_apply hu3] at h3
  norm_num at h3

private lemma chiMod4_two_mul_add_one (j : ℕ) :
    chiMod4 ((2 * j + 1 : ℕ) : ZMod 4) = (-1 : ℂ) ^ j := by
  rw [chiMod4_apply_nat, ZMod.χ₄_nat_mod_four]
  rcases Nat.even_or_odd j with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (2 * (m + m) + 1) % 4 = 1 := by omega
    rw [hmod]
    have hz1 : ZMod.χ₄ ((1 : ℕ) : ZMod 4) = 1 := by decide
    rw [hz1, Int.cast_one, ← two_mul, pow_mul]
    norm_num
  · have hmod : (2 * (2 * m + 1) + 1) % 4 = 3 := by omega
    rw [hmod]
    have hz3 : ZMod.χ₄ ((3 : ℕ) : ZMod 4) = -1 := by decide
    rw [hz3, Int.cast_neg, Int.cast_one, pow_add, pow_mul]
    norm_num

private lemma chiMod4_two_mul (k : ℕ) : chiMod4 ((2 * k : ℕ) : ZMod 4) = 0 := by
  rw [chiMod4_apply_nat, ZMod.χ₄_nat_mod_four]
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmod : (2 * (m + m)) % 4 = 0 := by omega
    rw [hmod]
    have hz0 : ZMod.χ₄ ((0 : ℕ) : ZMod 4) = 0 := by decide
    rw [hz0, Int.cast_zero]
  · have hmod : (2 * (2 * m + 1)) % 4 = 2 := by omega
    rw [hmod]
    have hz2 : ZMod.χ₄ ((2 : ℕ) : ZMod 4) = 0 := by decide
    rw [hz2, Int.cast_zero]

private lemma sum_Icc_two_mul (f : ℕ → ℂ) (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * k), f n =
      ∑ j ∈ Finset.range k, (f (2 * j + 1) + f (2 * (j + 1))) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : Finset.Icc 1 (2 * (k + 1)) =
        insert (2 * k + 1) (insert (2 * (k + 1)) (Finset.Icc 1 (2 * k))) := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : (2 * k + 1) ∉ insert (2 * (k + 1)) (Finset.Icc 1 (2 * k)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : 2 * (k + 1) ∉ Finset.Icc 1 (2 * k) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hsplit, Finset.sum_insert hnot1, Finset.sum_insert hnot2, ih, Finset.sum_range_succ]
    ring

private lemma sum_Icc_two_mul_add_one (f : ℕ → ℂ) (J : ℕ) :
    ∑ n ∈ Finset.Icc 1 (2 * J + 1), f n =
      (∑ j ∈ Finset.range (J + 1), f (2 * j + 1)) +
        ∑ j ∈ Finset.range J, f (2 * (j + 1)) := by
  have hsplit : Finset.Icc 1 (2 * J + 1) =
      insert (2 * J + 1) (Finset.Icc 1 (2 * J)) := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  have hnot : (2 * J + 1) ∉ Finset.Icc 1 (2 * J) := by
    simp only [Finset.mem_Icc]
    omega
  rw [hsplit, Finset.sum_insert hnot, sum_Icc_two_mul, Finset.sum_range_succ,
    Finset.sum_add_distrib]
  ring

private lemma tendsto_two_mul_atTop : Tendsto (fun k : ℕ ↦ 2 * k) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩

private lemma tendsto_two_mul_add_one_atTop : Tendsto (fun J : ℕ ↦ 2 * J + 1) atTop atTop :=
  tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun J hJ ↦ by omega⟩

private lemma lFunction_chiMod4_one :
    DirichletCharacter.LFunction chiMod4 1 = ((Real.pi / 4 : ℝ) : ℂ) := by
  have h1 : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * k), chiMod4 n / (n : ℂ))
      atTop (𝓝 (DirichletCharacter.LFunction chiMod4 1)) :=
    (DirichletCharacter.tendsto_sum_Icc_div_LFunction_one chiMod4 chiMod4_ne_one).comp
      tendsto_two_mul_atTop
  have h2 : Tendsto (fun k : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * k), chiMod4 n / (n : ℂ))
      atTop (𝓝 ((Real.pi / 4 : ℝ) : ℂ)) := by
    have hpi : Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (-1 : ℝ) ^ j / (2 * (j : ℝ) + 1))
        atTop (𝓝 (Real.pi / 4)) := Real.tendsto_sum_pi_div_four
    have hpiC := (Complex.continuous_ofReal.tendsto (Real.pi / 4)).comp hpi
    refine hpiC.congr fun k ↦ ?_
    rw [sum_Icc_two_mul]
    simp only [Function.comp_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [chiMod4_two_mul_add_one, chiMod4_two_mul, zero_div, add_zero]
    push_cast
    rfl
  exact tendsto_nhds_unique h1 h2

/-- **Landau's modulo-4 alternating Möbius reciprocal sum**:
`∑_{j=0}^J (-1)^j μ(2j + 1) / (2j + 1) → 4 / π` as `J → ∞`. -/
theorem oddMoebiusAlternatingReciprocalSumEq : OddMoebiusAlternatingReciprocalSumEq := by
  have hC : Tendsto
      (fun J : ℕ ↦ ∑ n ∈ Finset.Icc 1 (2 * J + 1),
        chiMod4 n * (μ n : ℂ) / (n : ℂ))
      atTop (𝓝 (DirichletCharacter.LFunction chiMod4 1)⁻¹) :=
    (DirichletCharacter.tendsto_sum_Icc_mul_moebius_div_inv_LFunction_one chiMod4_ne_one).comp
      tendsto_two_mul_add_one_atTop
  rw [lFunction_chiMod4_one] at hC
  have hinv : (((Real.pi / 4 : ℝ) : ℂ))⁻¹ = ((4 / Real.pi : ℝ) : ℂ) := by
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [hinv] at hC
  have hR := (Complex.continuous_re.tendsto ((4 / Real.pi : ℝ) : ℂ)).comp hC
  rw [Complex.ofReal_re] at hR
  rw [OddMoebiusAlternatingReciprocalSumEq_def]
  refine hR.congr fun J ↦ ?_
  simp only [Function.comp_apply]
  rw [sum_Icc_two_mul_add_one]
  have heven : ∑ j ∈ Finset.range J,
      chiMod4 ((2 * (j + 1) : ℕ) : ZMod 4) * (μ (2 * (j + 1)) : ℂ) /
        ((2 * (j + 1) : ℕ) : ℂ) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [chiMod4_two_mul, zero_mul, zero_div]
  rw [heven, add_zero, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [chiMod4_two_mul_add_one]
  have hcast : (-1 : ℂ) ^ j * (μ (2 * j + 1) : ℂ) / ((2 * j + 1 : ℕ) : ℂ) =
      (((-1 : ℝ) ^ j * (μ (2 * j + 1) : ℝ) / (2 * (j : ℝ) + 1) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- **Ramanujan's modulo-4 trigonometrical series**: for every `n ≥ 1`,
`∑_{i=0}^M (-1)^i c_{2i+1}(n) / (2i + 1) → (4 / π) ∑_{d ∣ n, d odd} (-1)^{(d-1)/2}` as `M → ∞`. -/
theorem tendsto_sum_range_alternating_odd_ramanujanSum_div {n : ℕ} (hn : 1 ≤ n) :
    Tendsto (fun M : ℕ ↦ ∑ i ∈ Finset.range (M + 1),
        (-1 : ℝ) ^ i * (ramanujanSum n (2 * i + 1) : ℝ) / (2 * i + 1 : ℝ))
      atTop (𝓝 ((∑ d ∈ n.divisors.filter Odd, (-1 : ℝ) ^ ((d - 1) / 2)) * (4 / Real.pi))) :=
  oddMoebiusAlternatingReciprocalSumEq_iff_forall_ramanujanSum_tendsto.mp
    oddMoebiusAlternatingReciprocalSumEq n hn

end ArithmeticFunction

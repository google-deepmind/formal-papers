/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.IntervalMap.Sharkovskii

import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Topology.Order.IntermediateValue
import PaperLib.Dynamics.Interval.Covering

/-!
# Sharkovskii Order Extensions, Coppel's Theorem, and Dyadic Cascades

Arithmetic extensions of the Sharkovskii order and foundational one-dimensional periodic-orbit
forcing on densely ordered conditionally complete linear orders equipped with the order topology
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), building on
`Dynamics.dyadicValuation`, `Dynamics.oddPart`, `Dynamics.SharkovskiiLe`,
`Dynamics.SharkovskiiLt`, and `Dynamics.SharkovskiiPos` from
`PaperLib.Dynamics.IntervalMap.Sharkovskii`:

1. **Sharkovskii order laws and iterate minimal periods**: doubling formulas for
   `Dynamics.dyadicValuation` and `Dynamics.oddPart` (`PaperLib.Dynamics.dyadicValuation_two_mul`,
   `PaperLib.Dynamics.oddPart_two_mul`), comparisons on odd integers and powers of two
   (`PaperLib.Dynamics.sharkovskiiLe_iff_le_of_odd`, `PaperLib.Dynamics.sharkovskiiLe_two_pow_iff`,
   `PaperLib.Dynamics.sharkovskiiLt_two_pow_of_one_lt_oddPart`), doubling invariance
   (`PaperLib.Dynamics.sharkovskiiLe_two_mul_iff`), iterate minimal-period reduction
   (`PaperLib.Dynamics.mem_periodicPts_iterate_and_minimalPeriod`), and even-period dyadic descent
   (`PaperLib.Dynamics.minimalPeriod_eq_of_minimalPeriod_iterate_two_pow`).
2. **Coppel's theorem and power-of-two cascades**: equivalence of absence of non-fixed periodic
   points, absence of period-$2$ points
   (`PaperLib.Dynamics.fixedPoints_sq_inter_Icc_eq_iff_forall_minimalPeriod_ne_two`), and step-two
   monotonicity (`PaperLib.Dynamics.periodicPts_inter_Icc_eq_fixedPoints_iff_fixedPoints_sq`,
   `PaperLib.Dynamics.fixedPoints_sq_inter_Icc_eq_iff_step`,
   `PaperLib.Dynamics.periodicPts_inter_Icc_eq_fixedPoints_iff_step`,
   `PaperLib.Dynamics.coppel_tfae`), together with the divisibility and order forms of the
   power-of-two Sharkovskii cascade (`PaperLib.Dynamics.exists_minimalPeriod_two_pow_of_dvd`,
   `PaperLib.Dynamics.exists_minimalPeriod_of_sharkovskiiLe_two_pow`).
3. **Turbulent triples, period-three forcing, and dyadic $2^j \cdot 3$ cascades**: realization of
   every minimal period $n \ge 1$ from a turbulent triple
   (`PaperLib.Dynamics.exists_minimalPeriod_of_turbulent_triple`) or a point of minimal period $3$
   (`PaperLib.Dynamics.exists_minimalPeriod_of_minimalPeriod_eq_three`), and the dyadic
   $2^j \cdot 3$ cascades
   (`PaperLib.Dynamics.exists_minimalPeriod_two_pow_mul_odd_of_two_pow_mul_three`,
   `PaperLib.Dynamics.exists_minimalPeriod_of_minimalPeriod_two_pow_mul_three`).

## Main results

- `PaperLib.Dynamics.dyadicValuation_two_mul`, `PaperLib.Dynamics.oddPart_two_mul`,
  `PaperLib.Dynamics.sharkovskiiLe_iff_le_of_odd`, `PaperLib.Dynamics.sharkovskiiLe_two_pow_iff`,
  `PaperLib.Dynamics.sharkovskiiLt_two_pow_of_one_lt_oddPart`,
  `PaperLib.Dynamics.sharkovskiiLe_two_mul_iff`
- `PaperLib.Dynamics.mem_periodicPts_iterate_and_minimalPeriod`,
  `PaperLib.Dynamics.minimalPeriod_eq_of_minimalPeriod_iterate_two_pow`
- `PaperLib.Dynamics.fixedPoints_sq_inter_Icc_eq_iff_forall_minimalPeriod_ne_two`,
  `PaperLib.Dynamics.periodicPts_inter_Icc_eq_fixedPoints_iff_fixedPoints_sq`,
  `PaperLib.Dynamics.fixedPoints_sq_inter_Icc_eq_iff_step`,
  `PaperLib.Dynamics.periodicPts_inter_Icc_eq_fixedPoints_iff_step`,
  `PaperLib.Dynamics.coppel_tfae`, `PaperLib.Dynamics.exists_minimalPeriod_two_pow_of_dvd`,
  `PaperLib.Dynamics.exists_minimalPeriod_of_sharkovskiiLe_two_pow`
- `PaperLib.Dynamics.exists_minimalPeriod_of_turbulent_triple`,
  `PaperLib.Dynamics.exists_minimalPeriod_of_minimalPeriod_eq_three`,
  `PaperLib.Dynamics.exists_minimalPeriod_two_pow_mul_odd_of_two_pow_mul_three`,
  `PaperLib.Dynamics.exists_minimalPeriod_of_minimalPeriod_two_pow_mul_three`

## References

- W. A. Coppel, *The solution of equations by iteration*, Math. Proc. Cambridge Philos. Soc.
  **51** (1955), 41–43, doi:10.1017/s030500410002990x.
- L. S. Block and W. A. Coppel, *Dynamics in One Dimension*, Lecture Notes in Mathematics 1513,
  Springer-Verlag, Berlin, 1992, doi:10.1007/bfb0084762.
- A. N. Sharkovsky, *Coexistence of cycles of a continuous map of the line into itself*, Internat.
  J. Bifur. Chaos Appl. Sci. Engrg. **5** (1995), 1263–1273, doi:10.1142/s0218127495000934.
- T.-Y. Li and J. A. Yorke, *Period three implies chaos*, Amer. Math. Monthly **82** (1975),
  985–992, doi:10.2307/2318254.
- L. Alsedà, J. Llibre, and M. Misiurewicz, *Combinatorial Dynamics and Entropy in Dimension One*,
  Advanced Series in Nonlinear Dynamics 5, World Scientific, Singapore, 2000, doi:10.1142/4205.
* José M. Amigó, Angel Giménez, Oscar Martínez-Bonastre, José Valero, *Internet congestion
  control: from stochastic to dynamical models*, arXiv:2001.08482 (2020) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib.Dynamics

open _root_.Dynamics Set Function Filter OrderDual

section SharkovskiiOrder

/-- Doubling increments `Dynamics.dyadicValuation` by $1$ on positive integers. -/
theorem dyadicValuation_two_mul {n : ℕ} (hn : 1 ≤ n) :
    dyadicValuation (2 * n) = dyadicValuation n + 1 := by
  have hmul : 2 * n = 2 ^ (dyadicValuation n + 1) * oddPart n := by
    calc 2 * n = 2 * (2 ^ dyadicValuation n * oddPart n) := by
          rw [two_pow_dyadicValuation_mul_oddPart]
      _ = 2 ^ (dyadicValuation n + 1) * oddPart n := by ring
  rw [hmul, dyadicValuation_two_pow_mul_of_odd _ (odd_oddPart (by omega))]

/-- Doubling leaves `Dynamics.oddPart` invariant on all natural numbers. -/
@[simp, grind =]
theorem oddPart_two_mul (n : ℕ) : oddPart (2 * n) = oddPart n := by
  rw [oddPart_def, oddPart_def]
  simpa only [pow_one] using Nat.ordCompl_self_pow_mul n 1 Nat.prime_two

/-- On odd integers $p, q \ge 3$, the Sharkovskii order agrees with $p \le q$. -/
theorem sharkovskiiLe_iff_le_of_odd {p q : ℕ} (hp : Odd p) (hq : Odd q)
    (hp3 : 3 ≤ p) (hq3 : 3 ≤ q) : SharkovskiiLe p q ↔ p ≤ q := by
  have hpv : dyadicValuation p = 0 := by simpa using dyadicValuation_two_pow_mul_of_odd 0 hp
  have hpo : oddPart p = p := by simpa using oddPart_two_pow_mul_of_odd 0 hp
  have hqv : dyadicValuation q = 0 := by simpa using dyadicValuation_two_pow_mul_of_odd 0 hq
  have hqo : oddPart q = q := by simpa using oddPart_two_pow_mul_of_odd 0 hq
  rw [sharkovskiiLe_iff, sharkovskiiLt_iff, hpv, hpo, hqv, hqo]
  omega

/-- On powers of two, the Sharkovskii order reverses exponents: $2^j \preceq_S 2^k \iff k \le j$. -/
@[grind =]
theorem sharkovskiiLe_two_pow_iff {j k : ℕ} :
    SharkovskiiLe (2 ^ j) (2 ^ k) ↔ k ≤ j := by
  rw [sharkovskiiLe_iff, sharkovskiiLt_iff, oddPart_two_pow, oddPart_two_pow,
    dyadicValuation_two_pow, dyadicValuation_two_pow,
    (Nat.pow_right_injective (by decide : 1 < 2)).eq_iff]
  have hj : 0 < 2 ^ j := Nat.pow_pos (by decide)
  have hk : 0 < 2 ^ k := Nat.pow_pos (by decide)
  omega

/-- Every $m$ with $\mathrm{odd}(m) > 1$ strictly precedes every power of two $2^k$. -/
theorem sharkovskiiLt_two_pow_of_one_lt_oddPart {m : ℕ}
    (hodd : 1 < oddPart m) (k : ℕ) : SharkovskiiLt m (2 ^ k) := by
  have hm : 0 < m := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hodd
  rw [sharkovskiiLt_iff, oddPart_two_pow]
  exact ⟨hm, Nat.pow_pos (by decide), Or.inr (Or.inl ⟨hodd, rfl⟩)⟩

/-- Doubling invariance of the Sharkovskii order: $m \preceq_S n \iff 2m \preceq_S 2n$ for
$m, n \ge 1$. -/
theorem sharkovskiiLe_two_mul_iff {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    SharkovskiiLe m n ↔ SharkovskiiLe (2 * m) (2 * n) := by
  rw [sharkovskiiLe_iff, sharkovskiiLe_iff, sharkovskiiLt_iff, sharkovskiiLt_iff,
    oddPart_two_mul, oddPart_two_mul, dyadicValuation_two_mul hm, dyadicValuation_two_mul hn]
  omega

end SharkovskiiOrder

section IteratePeriods

variable {X : Type*}

/-- If $x \in \mathrm{Per}(f)$ and $k \ge 1$, then $x \in \mathrm{Per}(f^{[k]})$ and
$\mathrm{minimalPeriod}(f^{[k]}, x) =
\mathrm{minimalPeriod}(f, x) / \gcd(\mathrm{minimalPeriod}(f, x), k)$. -/
theorem mem_periodicPts_iterate_and_minimalPeriod {f : X → X} {x : X} {k : ℕ}
    (hx : x ∈ periodicPts f) (hk : 1 ≤ k) :
    x ∈ periodicPts (f^[k]) ∧
      minimalPeriod (f^[k]) x = minimalPeriod f x / Nat.gcd (minimalPeriod f x) k := by
  have heq := minimalPeriod_iterate_eq_div_gcd (f := f) (x := x) (n := k) (by omega)
  have hd_pos := minimalPeriod_pos_of_mem_periodicPts hx
  exact ⟨minimalPeriod_pos_iff_mem_periodicPts.mp (heq ▸ Nat.div_pos
    (Nat.le_of_dvd hd_pos (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left k hd_pos)), heq⟩

/-- Even-period dyadic descent: if $y \in X$ has minimal period $2^r \cdot q$ ($r \ge 1$, $q$ odd)
under $f^{[2^j]}$, then $y$ has minimal period $2^{j+r} \cdot q$ under $f$. -/
theorem minimalPeriod_eq_of_minimalPeriod_iterate_two_pow {f : X → X} {y : X} {j r q : ℕ}
    (hr : 1 ≤ r) (hq : Odd q) (hmp : minimalPeriod (f^[2 ^ j]) y = 2 ^ r * q) :
    minimalPeriod f y = 2 ^ (j + r) * q := by
  have hy_mem : y ∈ periodicPts f :=
    ⟨2 ^ j * (2 ^ r * q),
      Nat.mul_pos (Nat.pow_pos Nat.two_pos) (Nat.mul_pos (Nat.pow_pos Nat.two_pos) hq.pos),
      by rw [IsPeriodicPt, iterate_mul, ← hmp]; exact isPeriodicPt_minimalPeriod (f^[2 ^ j]) y⟩
  let t : ℕ := dyadicValuation (minimalPeriod f y)
  let q' : ℕ := oddPart (minimalPeriod f y)
  have hd_eq : minimalPeriod f y = 2 ^ t * q' := (two_pow_dyadicValuation_mul_oddPart _).symm
  have hq'_odd : Odd q' := odd_oddPart (minimalPeriod_pos_of_mem_periodicPts hy_mem).ne'
  have hdiv :=
    minimalPeriod_iterate_eq_div_gcd (f := f) (x := y) (n := 2 ^ j) (pow_ne_zero j (by omega))
  have hcop : Nat.Coprime q' (2 ^ j) :=
    (((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr fun hdvd ↦
      (Nat.not_even_iff_odd.mpr hq'_odd) (even_iff_two_dvd.mpr hdvd)).symm).pow_right j
  have hpow_gcd : Nat.gcd (2 ^ t) (2 ^ j) = 2 ^ min t j := Nat.dvd_antisymm
    (by rcases le_total t j with htj | hjt
        · simpa [min_eq_left htj] using Nat.gcd_dvd_left (2 ^ t) (2 ^ j)
        · simpa [min_eq_right hjt] using Nat.gcd_dvd_right (2 ^ t) (2 ^ j))
    (Nat.dvd_gcd (Nat.pow_dvd_pow 2 (min_le_left t j)) (Nat.pow_dvd_pow 2 (min_le_right t j)))
  have hquot : (2 ^ t * q') / 2 ^ min t j = 2 ^ (t - min t j) * q' := by
    rw [show 2 ^ t = 2 ^ min t j * 2 ^ (t - min t j) by
          rw [← pow_add, Nat.add_sub_of_le (min_le_left t j)],
      mul_assoc, Nat.mul_div_cancel_left _ (Nat.pow_pos (n := min t j) Nat.two_pos)]
  rw [hmp, hd_eq, mul_comm (2 ^ t) q', hcop.gcd_mul_left_cancel, hpow_gcd, mul_comm q' (2 ^ t),
    hquot] at hdiv
  have hr_eq : r = t - min t j := by
    have h := congr_arg dyadicValuation hdiv
    rwa [dyadicValuation_two_pow_mul_of_odd _ hq, dyadicValuation_two_pow_mul_of_odd _ hq'_odd] at h
  have hq_eq : q = q' := by
    have h := congr_arg oddPart hdiv
    rwa [oddPart_two_pow_mul_of_odd _ hq, oddPart_two_pow_mul_of_odd _ hq'_odd] at h
  rw [hd_eq, show t = j + r by omega, hq_eq]

end IteratePeriods

section PeriodTwoAndIterates

/-- Absence of points of minimal period $2$ in $[a, b]$ is equivalent to
$\mathrm{Fix}(f^{[2]}) \cap [a, b] = \mathrm{Fix}(f) \cap [a, b]$. -/
theorem fixedPoints_sq_inter_Icc_eq_iff_forall_minimalPeriod_ne_two {α : Type*} [Preorder α]
    {f : α → α} {a b : α} :
    fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b ↔
      ∀ x ∈ Icc a b, minimalPeriod f x ≠ 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun h x hx hmp ↦ ?_, fun h ↦ Subset.antisymm ?_ fun _ ⟨hfx, hx⟩ ↦ ⟨hfx.iterate 2, hx⟩⟩
  · rw [minimalPeriod_eq_prime_iff] at hmp
    have hx_mem : x ∈ fixedPoints (f^[2]) ∩ Icc a b := ⟨hmp.1, hx⟩
    rw [h] at hx_mem; exact hmp.2 hx_mem.1
  · rintro x ⟨hfx2, hx⟩
    exact ⟨by by_contra hnf; exact h x hx (minimalPeriod_eq_prime_iff.mpr ⟨hfx2, hnf⟩), hx⟩

private lemma continuousOn_iterate_of_mapsTo {α : Type*} [Preorder α] [TopologicalSpace α]
    {f : α → α} {a b : α} (hf : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) : ∀ n : ℕ, ContinuousOn (f^[n]) (Icc a b)
  | 0 => continuousOn_id
  | n + 1 => iterate_succ' f n ▸ hf.comp (continuousOn_iterate_of_mapsTo hf hmaps n)
      (hmaps.iterate n)

end PeriodTwoAndIterates

section CoppelAndPowerOfTwo

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

private lemma exists_fixedPt_Icc_of_le_ge {f : α → α} {a b u v : α}
    (hf : ContinuousOn f (Icc a b)) (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b)
    (hfu : u ≤ f u) (hfv : f v ≤ v) : ∃ c ∈ Icc u v, IsFixedPt f c :=
  exists_mem_Icc_isFixedPt (hf.mono (Icc_subset_Icc hau hvb)) huv hfu hfv

private lemma exists_min_fixedPt_Ico {f : α → α} {u v : α} (huv : u ≤ v)
    (hf : ContinuousOn f (Icc u v)) (hfu : u < f u) (hfv : f v ≤ v) :
    ∃ p ∈ Ioc u v, f p = p ∧ ∀ w ∈ Ico u p, w < f w := by
  obtain ⟨c₀, hc₀, hcf₀⟩ := exists_mem_Icc_isFixedPt hf huv hfu.le hfv
  let p : α := sInf (fixedPoints f ∩ Icc u v)
  have hp : p ∈ fixedPoints f ∩ Icc u v := (isClosed_fixedPoints_inter_Icc hf).csInf_mem
    ⟨c₀, hcf₀, hc₀⟩ (bddBelow_Icc.mono inter_subset_right)
  refine ⟨p, ⟨hp.2.1.lt_of_ne fun heq ↦ hfu.ne' (heq ▸ hp.1), hp.2.2⟩, hp.1, fun w hw ↦ ?_⟩
  by_contra! hfw
  obtain ⟨c, hc, hcf⟩ :=
    exists_mem_Icc_isFixedPt (hf.mono (Icc_subset_Icc_right (hw.2.le.trans hp.2.2))) hw.1 hfu.le hfw
  exact hw.2.not_ge ((csInf_le (bddBelow_Icc.mono inter_subset_right)
    ⟨hcf, hc.1, hc.2.trans (hw.2.le.trans hp.2.2)⟩).trans hc.2)

private lemma coppel_lt_apply_apply_of_fixedPoints_sq_eq {f : α → α} {a b x : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b)
    (hx : x ∈ Icc a b) (hxfx : x < f x) : x < f (f x) := by
  by_contra! hffx
  have hnotfix2 : x ∉ fixedPoints (f^[2]) ∩ Icc a b := hfix2 ▸ fun hxfix ↦ hxfx.ne' hxfix.1
  have hffx_lt : f (f x) < x := hffx.lt_of_ne fun heq ↦ hnotfix2 ⟨heq, hx⟩
  obtain ⟨p, ⟨hxp, hpb⟩, _, hgt_xp⟩ := exists_min_fixedPt_Ico hx.2
    (hf.mono (Icc_subset_Icc_left hx.1)) hxfx (hmaps (right_mem_Icc.mpr hab)).2
  have hf2_cont : ContinuousOn (f^[2]) (Icc a b) := hf.comp hf hmaps
  let S : Set α := fixedPoints f ∩ Icc a x
  by_cases hS : S.Nonempty
  · let q : α := sSup S
    have hq_mem : q ∈ S := (isClosed_fixedPoints_inter_Icc
      (hf.mono (Icc_subset_Icc_right hx.2))).csSup_mem hS (bddAbove_Icc.mono inter_subset_right)
    have hfq : f q = q := hq_mem.1; have haq : a ≤ q := hq_mem.2.1
    have hqx : q < x := hq_mem.2.2.lt_of_ne fun heq ↦ hxfx.ne' (heq ▸ hfq)
    have hgt_qp : ∀ w ∈ Ioo q p, w < f w := fun w hw ↦ by
      rcases le_or_gt x w with hxw | hwx
      · exact hgt_xp w ⟨hxw, hw.2⟩
      · by_contra! hfw
        obtain ⟨c, hc, hcf⟩ := isPreconnected_Icc.intermediate_value₂
          (left_mem_Icc.mpr hwx.le) (right_mem_Icc.mpr hwx.le)
          (hf.mono (Icc_subset_Icc (haq.trans hw.1.le) hx.2)) continuousOn_id hfw hxfx.le
        exact hw.1.not_ge (hc.1.trans (le_csSup (bddAbove_Icc.mono inter_subset_right)
          ⟨hcf, haq.trans (hw.1.le.trans hc.1), hc.2⟩))
    have hcont_q : ContinuousWithinAt f (Ioo q x) q :=
      (hf q ⟨haq, hqx.le.trans hx.2⟩).mono fun z hz ↦ ⟨haq.trans hz.1.le, hz.2.le.trans hx.2⟩
    have : NeBot (nhdsWithin q (Ioo q x)) := left_nhdsWithin_Ioo_neBot hqx
    obtain ⟨z₁, hz₁_lt_p, hz₁_mem⟩ := ((hcont_q.eventually
      (Iio_mem_nhds (hfq.symm ▸ hqx.trans hxp))).and self_mem_nhdsWithin).exists
    have hz₁_lt_fz₁ : z₁ < f z₁ := hgt_qp z₁ ⟨hz₁_mem.1, hz₁_mem.2.trans hxp⟩
    have hffz₁ : z₁ < (f^[2]) z₁ :=
      hz₁_lt_fz₁.trans (hgt_qp (f z₁) ⟨hz₁_mem.1.trans hz₁_lt_fz₁, hz₁_lt_p⟩)
    obtain ⟨c, hc, hcf2⟩ := exists_fixedPt_Icc_of_le_ge hf2_cont (haq.trans hz₁_mem.1.le)
      hz₁_mem.2.le hx.2 hffz₁.le hffx_lt.le
    have hc_fix : c ∈ fixedPoints f ∩ Icc a b :=
      hfix2 ▸ ⟨hcf2, haq.trans (hz₁_mem.1.le.trans hc.1), hc.2.trans hx.2⟩
    exact (hgt_qp c ⟨hz₁_mem.1.trans_le hc.1, hc.2.trans_lt hxp⟩).ne' hc_fix.1
  · have hgt_ap : ∀ w ∈ Ico a p, w < f w := fun w hw ↦ by
      rcases le_or_gt x w with hxw | hwx
      · exact hgt_xp w ⟨hxw, hw.2⟩
      · by_contra! hfw
        obtain ⟨c, hc, hcf⟩ := exists_fixedPt_Icc_of_le_ge hf le_rfl hw.1 (hwx.le.trans hx.2)
          (hmaps (left_mem_Icc.mpr hab)).1 hfw
        exact hS ⟨c, hcf, hc.1, hc.2.trans hwx.le⟩
    have ha_lt_fa : a < f a := hgt_ap a ⟨le_rfl, hx.1.trans_lt hxp⟩
    have ha_notfix2 : a ∉ fixedPoints (f^[2]) ∩ Icc a b := hfix2 ▸ fun h ↦ ha_lt_fa.ne' h.1
    have ha_lt_ffa : a < (f^[2]) a := (hmaps (hmaps (left_mem_Icc.mpr hab))).1.lt_of_ne
      fun heq ↦ ha_notfix2 ⟨heq.symm, left_mem_Icc.mpr hab⟩
    obtain ⟨c, hc, hcf2⟩ := exists_fixedPt_Icc_of_le_ge hf2_cont le_rfl hx.1 hx.2
      ha_lt_ffa.le hffx_lt.le
    have hc_fix : c ∈ fixedPoints f ∩ Icc a b := hfix2 ▸ ⟨hcf2, hc.1, hc.2.trans hx.2⟩
    exact (hgt_ap c ⟨hc.1, hc.2.trans_lt hxp⟩).ne' hc_fix.1

private lemma coppel_apply_apply_lt_of_fixedPoints_sq_eq {f : α → α} {a b x : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hfix2 : fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b)
    (hx : x ∈ Icc a b) (hfxx : f x < x) : f (f x) < x := by
  let g : αᵒᵈ → αᵒᵈ := toDual ∘ f ∘ ofDual
  have hcont_g : ContinuousOn g (Icc (toDual b) (toDual a)) := by
    rw [Icc_toDual]
    exact continuous_toDual.comp_continuousOn (hf.comp continuous_ofDual.continuousOn fun _ hz ↦ hz)
  have hmaps_g : MapsTo g (Icc (toDual b) (toDual a)) (Icc (toDual b) (toDual a)) := by
    intro z hz; rw [Icc_toDual] at hz ⊢; exact hmaps hz
  have hfix2_g : fixedPoints (g^[2]) ∩ Icc (toDual b) (toDual a) =
      fixedPoints g ∩ Icc (toDual b) (toDual a) := by
    ext z; rw [Icc_toDual]
    have hg2 : (g^[2]) z = toDual ((f^[2]) (ofDual z)) := rfl
    have hg1 : g z = toDual (f (ofDual z)) := rfl
    have hiff := Set.ext_iff.mp hfix2 (ofDual z)
    simp only [mem_inter_iff, mem_fixedPoints, IsFixedPt, hg2, hg1] at hiff ⊢; exact hiff
  have hx_dual : toDual x ∈ Icc (toDual b) (toDual a) := by rw [Icc_toDual]; exact hx
  have hlt_dual : toDual x < g (toDual x) := hfxx
  exact coppel_lt_apply_apply_of_fixedPoints_sq_eq (f := g) hab hcont_g hmaps_g hfix2_g
    hx_dual hlt_dual

private lemma coppel_periodicPts_eq_fixedPoints_of_step {f : α → α} {a b : α}
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hstep : ∀ x ∈ Icc a b, (x < f x → x < f (f x)) ∧ (f x < x → f (f x) < x)) :
    periodicPts f ∩ Icc a b = fixedPoints f ∩ Icc a b := by
  refine Subset.antisymm ?_ fun _ ⟨hfx, hx⟩ ↦ ⟨⟨1, Nat.one_pos, hfx.isPeriodicPt 1⟩, hx⟩
  rintro x ⟨hxper, hxab⟩; by_contra hxnotfix
  let m : ℕ := minimalPeriod f x
  have hm_pos : 0 < m := minimalPeriod_pos_of_mem_periodicPts hxper
  have hm_ne_one : m ≠ 1 := fun h1 ↦ hxnotfix ⟨minimalPeriod_eq_one_iff_isFixedPt.mp h1, hxab⟩
  let O : Finset α := (Finset.range m).image (fun r ↦ f^[r] x)
  have hO_sub : ∀ z ∈ O, z ∈ Icc a b := fun z hz ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz; exact hmaps.iterate r hxab
  have hO_maps : ∀ z ∈ O, f z ∈ O := fun z hz ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
    refine Finset.mem_image.mpr ⟨(r + 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm_pos), ?_⟩
    rw [iterate_mod_minimalPeriod_eq, iterate_succ_apply']
  have hO_nofix : ∀ z ∈ O, f z ≠ z := fun z hz hfz ↦ by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hz
    exact hm_ne_one ((minimalPeriod_apply_iterate hxper r).symm.trans
      (minimalPeriod_eq_one_iff_isFixedPt.mpr hfz))
  have hO_ne : O.Nonempty := ⟨x, Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hm_pos, rfl⟩⟩
  let zmin : α := O.min' hO_ne
  have hzmin_mem : zmin ∈ O := Finset.min'_mem O hO_ne
  have hzmin_lt : zmin < f zmin :=
    (Finset.min'_le O (f zmin) (hO_maps zmin hzmin_mem)).lt_of_ne (hO_nofix zmin hzmin_mem).symm
  let Opos : Finset α := O.filter (fun z ↦ z < f z)
  have hOpos_ne : Opos.Nonempty := ⟨zmin, Finset.mem_filter.mpr ⟨hzmin_mem, hzmin_lt⟩⟩
  let xstar : α := Opos.max' hOpos_ne
  have hxstar_mem : xstar ∈ O := (Finset.mem_filter.mp (Finset.max'_mem Opos hOpos_ne)).1
  have hxstar_lt : xstar < f xstar := (Finset.mem_filter.mp (Finset.max'_mem Opos hOpos_ne)).2
  let Ogt : Finset α := O.filter (fun z ↦ xstar < z)
  have hOgt_ne : Ogt.Nonempty :=
    ⟨f xstar, Finset.mem_filter.mpr ⟨hO_maps xstar hxstar_mem, hxstar_lt⟩⟩
  let ystar : α := Ogt.min' hOgt_ne
  have hystar_mem : ystar ∈ O := (Finset.mem_filter.mp (Finset.min'_mem Ogt hOgt_ne)).1
  have hxstar_lt_ystar : xstar < ystar := (Finset.mem_filter.mp (Finset.min'_mem Ogt hOgt_ne)).2
  have hystar_le_fxstar : ystar ≤ f xstar :=
    Finset.min'_le Ogt (f xstar) (Finset.mem_filter.mpr ⟨hO_maps xstar hxstar_mem, hxstar_lt⟩)
  have hfystar_lt_ystar : f ystar < ystar := by
    rcases lt_trichotomy ystar (f ystar) with hlt | heq | hgt
    · exact (hxstar_lt_ystar.not_ge
        (Finset.le_max' Opos ystar (Finset.mem_filter.mpr ⟨hystar_mem, hlt⟩))).elim
    · exact (hO_nofix ystar hystar_mem heq.symm).elim
    · exact hgt
  have hfystar_le_xstar : f ystar ≤ xstar := by
    by_contra! hgt
    exact hfystar_lt_ystar.not_ge
      (Finset.min'_le Ogt (f ystar) (Finset.mem_filter.mpr ⟨hO_maps ystar hystar_mem, hgt⟩))
  have hxstar_ab := hO_sub xstar hxstar_mem; have hystar_ab := hO_sub ystar hystar_mem
  have hf_xy := hf.mono (Icc_subset_Icc hxstar_ab.1 hystar_ab.2)
  obtain ⟨p, ⟨hxstar_lt_p, hp_le_ystar⟩, hfp, hgt_xp⟩ :=
    exists_min_fixedPt_Ico hxstar_lt_ystar.le hf_xy hxstar_lt hfystar_lt_ystar.le
  have hp_lt_ystar : p < ystar := hp_le_ystar.lt_of_ne fun heq ↦ hfystar_lt_ystar.ne (heq ▸ hfp)
  obtain ⟨z₀, hz₀, hfz₀⟩ := intermediate_value_Icc' hxstar_lt_p.le
    (hf_xy.mono (Icc_subset_Icc_right hp_le_ystar)) ⟨hfp.symm ▸ hp_lt_ystar.le, hystar_le_fxstar⟩
  have hz₀_lt_p : z₀ < p := hz₀.2.lt_of_ne fun heq ↦ hp_lt_ystar.ne (hfp ▸ heq ▸ hfz₀)
  have hz₀_lt_ffz₀ : z₀ < f (f z₀) :=
    (hstep z₀ ⟨hxstar_ab.1.trans hz₀.1, (hz₀.2.trans hp_le_ystar).trans hystar_ab.2⟩).1
      (hgt_xp z₀ ⟨hz₀.1, hz₀_lt_p⟩)
  exact hz₀_lt_ffz₀.not_ge (hfz₀ ▸ hfystar_le_xstar.trans hz₀.1)

/-- Equivalence `(a) ↔ (b)` in Coppel's theorem: every periodic point in $[a, b]$ is fixed if and
only if every $2$-periodic point in $[a, b]$ is fixed. -/
theorem periodicPts_inter_Icc_eq_fixedPoints_iff_fixedPoints_sq {f : α → α} {a b : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    periodicPts f ∩ Icc a b = fixedPoints f ∩ Icc a b ↔
      fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b :=
  ⟨fun h ↦ Subset.antisymm (fun _ ⟨hfx2, hx⟩ ↦ h ▸ ⟨⟨2, by omega, hfx2⟩, hx⟩)
    (fun _ ⟨hfx, hx⟩ ↦ ⟨hfx.iterate 2, hx⟩),
   fun h ↦ coppel_periodicPts_eq_fixedPoints_of_step hf hmaps fun _ hy ↦
    ⟨coppel_lt_apply_apply_of_fixedPoints_sq_eq hab hf hmaps h hy,
     coppel_apply_apply_lt_of_fixedPoints_sq_eq hab hf hmaps h hy⟩⟩

/-- Equivalence `(b) ↔ (c)` in Coppel's theorem. -/
theorem fixedPoints_sq_inter_Icc_eq_iff_step {f : α → α} {a b : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b ↔
      ∀ x ∈ Icc a b, (x < f x → x < f (f x)) ∧ (f x < x → f (f x) < x) :=
  ⟨fun h _ hy ↦ ⟨coppel_lt_apply_apply_of_fixedPoints_sq_eq hab hf hmaps h hy,
      coppel_apply_apply_lt_of_fixedPoints_sq_eq hab hf hmaps h hy⟩,
   fun h ↦ (periodicPts_inter_Icc_eq_fixedPoints_iff_fixedPoints_sq hab hf hmaps).mp
      (coppel_periodicPts_eq_fixedPoints_of_step hf hmaps h)⟩

/-- Equivalence `(a) ↔ (c)` in Coppel's theorem. -/
theorem periodicPts_inter_Icc_eq_fixedPoints_iff_step {f : α → α} {a b : α}
    (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    periodicPts f ∩ Icc a b = fixedPoints f ∩ Icc a b ↔
      ∀ x ∈ Icc a b, (x < f x → x < f (f x)) ∧ (f x < x → f (f x) < x) :=
  (periodicPts_inter_Icc_eq_fixedPoints_iff_fixedPoints_sq hab hf hmaps).trans
    (fixedPoints_sq_inter_Icc_eq_iff_step hab hf hmaps)

/-- **Coppel's theorem** (`List.TFAE` formulation) for a continuous self-map $f$ of $[a, b]$
($a \le b$). -/
theorem coppel_tfae {f : α → α} {a b : α} (hab : a ≤ b) (hf : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) :
    List.TFAE
      [periodicPts f ∩ Icc a b = fixedPoints f ∩ Icc a b,
       fixedPoints (f^[2]) ∩ Icc a b = fixedPoints f ∩ Icc a b,
       ∀ x ∈ Icc a b, (x < f x → x < f (f x)) ∧ (f x < x → f (f x) < x)] := by
  tfae_have 1 ↔ 2 := periodicPts_inter_Icc_eq_fixedPoints_iff_fixedPoints_sq hab hf hmaps
  tfae_have 2 ↔ 3 := fixedPoints_sq_inter_Icc_eq_iff_step hab hf hmaps
  tfae_finish

/-- **Power-of-two Sharkovskii cascade** (divisibility form): if $f$ continuously maps $[a, b]$
into itself and $x_0 \in [a, b]$ has minimal period divisible by $2^j$, then for every $k \le j$,
$f$ admits a periodic point in $[a, b]$ of minimal period $2^k$. -/
theorem exists_minimalPeriod_two_pow_of_dvd {f : α → α} {a b x₀ : α} {j k : ℕ}
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hpos : 1 ≤ minimalPeriod f x₀) (hdvd : 2 ^ j ∣ minimalPeriod f x₀)
    (hk : k ≤ j) :
    ∃ y ∈ Icc a b, minimalPeriod f y = 2 ^ k := by
  have hab : a ≤ b := hx₀.1.trans hx₀.2
  rcases k with _ | k
  · obtain ⟨y, hy_fix, hy_ab⟩ := nonempty_fixedPoints_inter_Icc_of_mapsTo hab hf hmaps
    exact ⟨y, hy_ab, minimalPeriod_eq_one_iff_isFixedPt.mpr hy_fix⟩
  · let g : α → α := f^[2 ^ k]
    have hg_cont := continuousOn_iterate_of_mapsTo hf hmaps (2 ^ k)
    have hg_maps := hmaps.iterate (2 ^ k)
    have hg_mp_pair := mem_periodicPts_iterate_and_minimalPeriod
      (minimalPeriod_pos_iff_mem_periodicPts.mp hpos) (Nat.pow_pos (a := 2) (n := k) (by omega))
    have hdvd_k : 2 ^ k ∣ minimalPeriod f x₀ :=
      (Nat.pow_dvd_pow 2 (Nat.le_of_succ_le hk)).trans hdvd
    obtain ⟨r, hr_eq⟩ := (Nat.pow_dvd_pow 2 hk).trans hdvd
    have hr_pos : 1 ≤ r := by
      rcases eq_or_ne r 0 with rfl | hr0; · rw [mul_zero] at hr_eq; omega
      · omega
    have hg_mp : minimalPeriod g x₀ = 2 * r := by
      rw [hg_mp_pair.2, Nat.gcd_eq_right hdvd_k, hr_eq, pow_succ, mul_assoc,
        Nat.mul_div_cancel_left _ (Nat.pow_pos (by omega))]
    have hnot_eq : ¬ (periodicPts g ∩ Icc a b = fixedPoints g ∩ Icc a b) := fun heq ↦ by
      have hx_in : x₀ ∈ periodicPts g ∩ Icc a b := ⟨hg_mp_pair.1, hx₀⟩
      rw [heq] at hx_in
      have h1 := minimalPeriod_eq_one_iff_isFixedPt.mpr hx_in.1; omega
    have hnot_fix2 :=
      mt (periodicPts_inter_Icc_eq_fixedPoints_iff_fixedPoints_sq hab hg_cont hg_maps).mpr hnot_eq
    rw [fixedPoints_sq_inter_Icc_eq_iff_forall_minimalPeriod_ne_two] at hnot_fix2
    push Not at hnot_fix2; obtain ⟨y, hy_ab, hy_mp2⟩ := hnot_fix2
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [minimalPeriod_eq_prime_iff] at hy_mp2
    exact ⟨y, hy_ab, minimalPeriod_eq_prime_pow hy_mp2.2
      (by simpa only [IsPeriodicPt, g, ← iterate_mul, ← pow_succ] using hy_mp2.1)⟩

/-- **Power-of-two Sharkovskii cascade** (order form): if $f$ continuously maps $[a, b]$ into
itself, $x_0 \in [a, b]$ has minimal period $2^j$, and $2^j \preceq_S n$, then $f$ admits a
periodic point in $[a, b]$ of minimal period $n$. -/
theorem exists_minimalPeriod_of_sharkovskiiLe_two_pow {f : α → α} {a b x₀ : α} {j n : ℕ}
    (hf : ContinuousOn f (Icc a b)) (hmaps : MapsTo f (Icc a b) (Icc a b))
    (hx₀ : x₀ ∈ Icc a b) (hmp : minimalPeriod f x₀ = 2 ^ j)
    (hle : SharkovskiiLe (2 ^ j) n) :
    ∃ y ∈ Icc a b, minimalPeriod f y = n := by
  have hn_pos : 0 < oddPart n := oddPart_pos hle.2.1.ne'
  rw [sharkovskiiLe_iff, sharkovskiiLt_iff, oddPart_two_pow, dyadicValuation_two_pow] at hle
  have hodd1 : oddPart n = 1 := by
    rcases hle.2.2 with rfl | hlt
    · exact oddPart_two_pow j
    · omega
  have hn_eq : n = 2 ^ dyadicValuation n := oddPart_eq_one_iff.mp hodd1
  have hle_j : dyadicValuation n ≤ j := by
    rcases hle.2.2 with rfl | hlt
    · simp
    · omega
  rw [hn_eq]
  exact exists_minimalPeriod_two_pow_of_dvd hf hmaps hx₀
    (hmp ▸ Nat.pow_pos (by omega)) (dvd_of_eq hmp.symm) hle_j

end CoppelAndPowerOfTwo

section TurbulentHelper

private lemma exists_turbulent_triple_of_minimalPeriod_three {β : Type*} [LinearOrder β]
    {f : β → β} {u w x₀ : β} (hx₀ : x₀ ∈ Icc u w) (hfx₀ : f x₀ ∈ Icc u w)
    (hffx₀ : (f^[2]) x₀ ∈ Icc u w) (hmp : minimalPeriod f x₀ = 3) :
    ∃ a b c : β, u ≤ a ∧ a < b ∧ b < c ∧ c ≤ w ∧
      ((f a ≤ b ∧ c ≤ f b ∧ f c ≤ a) ∨ (b ≤ f c ∧ f b ≤ a ∧ c ≤ f a)) := by
  have hf3 : f ((f^[2]) x₀) = x₀ := by
    change (f^[3]) x₀ = x₀; rw [← hmp]; exact iterate_minimalPeriod
  have hne : ∀ i < 3, ∀ j < 3, i ≠ j → f^[i] x₀ ≠ f^[j] x₀ := fun i hi j hj hij heq ↦
    hij ((iterate_eq_iterate_iff_of_lt_minimalPeriod (hmp.symm ▸ hi) (hmp.symm ▸ hj)).mp heq)
  let y₀ : β := x₀; let y₁ : β := f x₀; let y₂ : β := (f^[2]) x₀
  have hy1 : f y₀ = y₁ := rfl; have hy2 : f y₁ = y₂ := rfl; have hy0 : f y₂ = y₀ := hf3
  rcases lt_or_gt_of_ne (hne 0 (by omega) 1 (by omega) (by omega)) with h01 | h10
  · rcases lt_or_gt_of_ne (hne 1 (by omega) 2 (by omega) (by omega)) with h12 | h21
    · exact ⟨y₀, y₁, y₂, hx₀.1, h01, h12, hffx₀.2, Or.inl ⟨hy1.le, hy2.ge, hy0.le⟩⟩
    · rcases lt_or_gt_of_ne (hne 0 (by omega) 2 (by omega) (by omega)) with h02 | h20
      · exact ⟨y₀, y₂, y₁, hx₀.1, h02, h21, hfx₀.2, Or.inr ⟨hy2.ge, hy0.le, hy1.ge⟩⟩
      · exact ⟨y₂, y₀, y₁, hffx₀.1, h20, h01, hfx₀.2, Or.inl ⟨hy0.le, hy1.ge, hy2.le⟩⟩
  · rcases lt_or_gt_of_ne (hne 0 (by omega) 2 (by omega) (by omega)) with h02 | h20
    · exact ⟨y₁, y₀, y₂, hfx₀.1, h10, h02, hffx₀.2, Or.inr ⟨hy0.ge, hy1.le, hy2.ge⟩⟩
    · rcases lt_or_gt_of_ne (hne 1 (by omega) 2 (by omega) (by omega)) with h12 | h21
      · exact ⟨y₁, y₂, y₀, hfx₀.1, h12, h20, hx₀.2, Or.inl ⟨hy2.le, hy0.ge, hy1.le⟩⟩
      · exact ⟨y₂, y₁, y₀, hffx₀.1, h21, h10, hx₀.2, Or.inr ⟨hy1.ge, hy2.le, hy0.ge⟩⟩

end TurbulentHelper

section TurbulentAndDyadicCascade

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α]
  [TopologicalSpace α] [OrderTopology α]

private lemma exists_minimalPeriod_of_turbulent_left {f : α → α} {a b c : α}
    (hab : a < b) (hbc : b < c) (hf : ContinuousOn f (Icc a c))
    (hfa : f a ≤ b) (hfb : c ≤ f b) (hfc : f c ≤ a) {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Icc a c, minimalPeriod f x = n := by
  have hac := (hab.trans hbc).le
  have hf_ab := hf.mono (Icc_subset_Icc_right hbc.le)
  have hf_bc := hf.mono (Icc_subset_Icc_left hab.le)
  have hcov_01 := intervalCovers_of_le_of_le hab.le hbc.le hf_ab hfa hfb
  have hcov_1ac := intervalCovers_of_ge_of_ge hbc.le hac hf_bc hfc hfb
  have hcov_10 := hcov_1ac.mono_right le_rfl hbc.le hab.le
  have hcov_11 := hcov_1ac.mono_right hab.le le_rfl hbc.le
  rcases eq_or_lt_of_le hn with rfl | hn2
  · obtain ⟨x, hx, hfx⟩ := hcov_11.exists_isFixedPt_mem_Icc hf_bc
    exact ⟨x, Icc_subset_Icc_left hab.le hx, minimalPeriod_eq_one_iff_isFixedPt.mpr hfx⟩
  · let A : ℕ → α := fun k ↦ if k = 0 ∨ k = n then a else b
    let B : ℕ → α := fun k ↦ if k = 0 ∨ k = n then b else c
    have hcont_A : ∀ k < n, ContinuousOn f (Icc (A k) (B k)) := fun k _ ↦ by
      dsimp only [A, B]; split_ifs
      · exact hf_ab
      · exact hf_bc
    have hcov_A : ∀ k < n, IntervalCovers f (A k) (B k) (A (k + 1)) (B (k + 1)) := fun k hk ↦ by
      dsimp only [A, B]
      rcases eq_or_ne k 0 with rfl | hk0
      · simp only [true_or, ↓reduceIte, show ¬ (1 = 0 ∨ 1 = n) by omega]; exact hcov_01
      · rcases eq_or_ne (k + 1) n with hkn | hkn
        · simp only [show ¬ (k = 0 ∨ k = n) by omega, ↓reduceIte, hkn, or_true]; exact hcov_10
        · simp only [show ¬ (k = 0 ∨ k = n) by omega, show ¬ (k + 1 = 0 ∨ k + 1 = n) by omega,
            ↓reduceIte]
          exact hcov_11
    obtain ⟨x, hx0, hper, hitin⟩ :=
      exists_periodic_orbit_of_cycle_intervalCovers hn hcont_A hcov_A (by simp [A]) (by simp [B])
    have hx_ab : x ∈ Icc a b := by simpa [A, B] using hx0
    refine ⟨x, Icc_subset_Icc_right hbc.le hx_ab,
      Nat.le_antisymm (hper.minimalPeriod_le (by omega)) ?_⟩
    by_contra! hlt
    have hd_pos : 0 < minimalPeriod f x := hper.minimalPeriod_pos (by omega)
    have hmem_bc : ∀ m, 0 < m → m < n → f^[m] x ∈ Icc b c := fun m hm0 hmn ↦ by
      simpa only [A, B, show m ≠ 0 by omega, show m ≠ n by omega, or_self, ↓reduceIte]
        using hitin m hmn
    have hxd_mem := hmem_bc (minimalPeriod f x) hd_pos hlt
    rw [iterate_minimalPeriod] at hxd_mem
    have hxb : x = b := le_antisymm hx_ab.2 hxd_mem.1
    have hfx_mem : f b ∈ Icc b c := by simpa only [hxb, iterate_one] using hmem_bc 1 (by omega) hn2
    have hfbc_eq : f b = c := le_antisymm hfx_mem.2 hfb
    have hn3 : 2 < n := by
      by_contra! hn_le2
      have hd1 : minimalPeriod f b = 1 := by rw [← hxb]; omega
      exact hbc.ne ((minimalPeriod_eq_one_iff_isFixedPt.mp hd1).symm.trans hfbc_eq)
    have hf2_mem : f c ∈ Icc b c := by
      simpa only [hxb, show (f^[2]) b = f c from congr_arg f hfbc_eq] using hmem_bc 2 (by omega) hn3
    exact hab.not_ge (hf2_mem.1.trans hfc)

/-- **Turbulent triple periodic-orbit theorem**: if $a < b < c$, $f$ is continuous on $[a, c]$, and
either ($f(a) \le b$, $c \le f(b)$, and $f(c) \le a$) or ($b \le f(c)$, $f(b) \le a$, and
$c \le f(a)$), then for every $n \ge 1$ there exists $x \in [a, c]$ of minimal period $n$ under
$f$. -/
theorem exists_minimalPeriod_of_turbulent_triple {f : α → α} {a b c : α}
    (hab : a < b) (hbc : b < c) (hf : ContinuousOn f (Icc a c))
    (hturb : (f a ≤ b ∧ c ≤ f b ∧ f c ≤ a) ∨ (b ≤ f c ∧ f b ≤ a ∧ c ≤ f a))
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Icc a c, minimalPeriod f x = n := by
  rcases hturb with ⟨hfa, hfb, hfc⟩ | ⟨hfc, hfb, hfa⟩
  · exact exists_minimalPeriod_of_turbulent_left hab hbc hf hfa hfb hfc hn
  · let g : αᵒᵈ → αᵒᵈ := toDual ∘ f ∘ ofDual
    have hcont_g : ContinuousOn g (Icc (toDual c) (toDual a)) := by
      rw [Icc_toDual]
      exact continuous_toDual.comp_continuousOn
        (hf.comp continuous_ofDual.continuousOn fun _ hz ↦ hz)
    obtain ⟨y, hy, hmp⟩ :=
      exists_minimalPeriod_of_turbulent_left (a := toDual c) (b := toDual b) (c := toDual a)
        hbc hab hcont_g hfc hfb hfa hn
    refine ⟨ofDual y, by rwa [Icc_toDual] at hy, ?_⟩
    rw [← hmp]; refine minimalPeriod_eq_minimalPeriod_iff.mpr fun k ↦ ?_
    have hgk : ∀ m, (g^[m]) y = toDual ((f^[m]) (ofDual y)) := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [iterate_succ_apply', iterate_succ_apply', ih]; rfl
    simp only [IsPeriodicPt, IsFixedPt, hgk k]
    exact ⟨fun h ↦ toDual.injective (h.symm ▸ rfl), fun h ↦ congr_arg toDual h⟩

/-- **Li--Yorke / Sharkovskii period-three forcing theorem**: if $f$ is continuous on $[u, w]$ and
admits $x_0$ of minimal period $3$ with $\{x_0, f(x_0), f^{[2]}(x_0)\} \subseteq [u, w]$, then for
every $n \ge 1$ there exists $x \in [u, w]$ of minimal period $n$ under $f$. -/
theorem exists_minimalPeriod_of_minimalPeriod_eq_three {f : α → α} {u w x₀ : α}
    (hx₀ : x₀ ∈ Icc u w) (hfx₀ : f x₀ ∈ Icc u w) (hffx₀ : (f^[2]) x₀ ∈ Icc u w)
    (hf : ContinuousOn f (Icc u w)) (hmp : minimalPeriod f x₀ = 3)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ x ∈ Icc u w, minimalPeriod f x = n := by
  obtain ⟨a, b, c, hua, hab, hbc, hcw, hturb⟩ :=
    exists_turbulent_triple_of_minimalPeriod_three hx₀ hfx₀ hffx₀ hmp
  obtain ⟨x, hx, hxmp⟩ :=
    exists_minimalPeriod_of_turbulent_triple hab hbc (hf.mono (Icc_subset_Icc hua hcw)) hturb hn
  exact ⟨x, Icc_subset_Icc hua hcw hx, hxmp⟩

/-- **Dyadic $2^j \cdot 3$ cascade** (higher dyadic-odd branch): if $f$ continuously maps $[a, b]$
into itself and admits $x_0 \in [a, b]$ of minimal period $2^j \cdot 3$, then for every $k > j$ and
odd $q$, $f$ admits a periodic point in $[a, b]$ of minimal period $2^k \cdot q$. -/
theorem exists_minimalPeriod_two_pow_mul_odd_of_two_pow_mul_three {f : α → α} {a b x₀ : α}
    {j k q : ℕ} (hf : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hmp : minimalPeriod f x₀ = 2 ^ j * 3) (hjk : j < k) (hq : Odd q) :
    ∃ y ∈ Icc a b, minimalPeriod f y = 2 ^ k * q := by
  let g : α → α := f^[2 ^ j]
  have hg_cont := continuousOn_iterate_of_mapsTo hf hmaps (2 ^ j)
  have hg_maps := hmaps.iterate (2 ^ j)
  have hx₀_per : x₀ ∈ periodicPts f := minimalPeriod_pos_iff_mem_periodicPts.mp
    (hmp ▸ Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
  have hg_mp : minimalPeriod g x₀ = 3 := by
    have hdiv := (mem_periodicPts_iterate_and_minimalPeriod hx₀_per
      (Nat.pow_pos (a := 2) (n := j) (by omega))).2
    rwa [hmp, Nat.gcd_eq_right (Nat.dvd_mul_right (2 ^ j) 3),
      Nat.mul_div_cancel_left 3 (Nat.pow_pos (by omega))] at hdiv
  obtain ⟨y, hy_ab, hy_mp⟩ :=
    exists_minimalPeriod_of_minimalPeriod_eq_three hx₀ (hg_maps hx₀) (hg_maps (hg_maps hx₀))
      hg_cont hg_mp (Nat.mul_pos (Nat.pow_pos (a := 2) (n := k - j) (by omega)) hq.pos)
  refine ⟨y, hy_ab, ?_⟩
  have hy_f := minimalPeriod_eq_of_minimalPeriod_iterate_two_pow (Nat.sub_pos_of_lt hjk) hq hy_mp
  rwa [Nat.add_sub_of_le hjk.le] at hy_f

/-- **Dyadic $2^j \cdot 3$ cascade** (complete statement): if $f$ continuously maps $[a, b]$ into
itself and admits $x_0 \in [a, b]$ of minimal period $2^j \cdot 3$, then $f$ realizes every minimal
period $n = 2^k \cdot q$ ($j < k$, $q$ odd) and every minimal period $n = 2^k$ ($0 \le k \le j$). -/
theorem exists_minimalPeriod_of_minimalPeriod_two_pow_mul_three {f : α → α} {a b x₀ : α}
    {j n : ℕ} (hf : ContinuousOn f (Icc a b))
    (hmaps : MapsTo f (Icc a b) (Icc a b)) (hx₀ : x₀ ∈ Icc a b)
    (hmp : minimalPeriod f x₀ = 2 ^ j * 3)
    (hn : (∃ k q : ℕ, j < k ∧ Odd q ∧ n = 2 ^ k * q) ∨ (∃ k : ℕ, k ≤ j ∧ n = 2 ^ k)) :
    ∃ y ∈ Icc a b, minimalPeriod f y = n := by
  rcases hn with ⟨k, q, hjk, hq, rfl⟩ | ⟨k, hkj, rfl⟩
  · exact exists_minimalPeriod_two_pow_mul_odd_of_two_pow_mul_three hf hmaps hx₀ hmp hjk hq
  · exact exists_minimalPeriod_two_pow_of_dvd hf hmaps hx₀
      (hmp ▸ Nat.mul_pos (Nat.pow_pos (by omega)) (by omega))
      (hmp ▸ Nat.dvd_mul_right (2 ^ j) 3) hkj

end TurbulentAndDyadicCascade

end PaperLib.Dynamics

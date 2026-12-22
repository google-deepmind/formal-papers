module

public import PaperLib.MeasureTheory.Geometric.GaugeHausdorff
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDimension

import PaperLib.MeasureTheory.Geometric.MassTransference
import Mathlib.Dynamics.Ergodic.AddCircle
import Mathlib.MeasureTheory.Covering.LiminfLimsup
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import TauCeti.NumberTheory.ArithmeticFunction.DivisorBounds
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Prime-Multiple Duffin–Schaeffer Theorem and Dense-Scale Coprime Sieve

This module develops two unconditional proved under standard Lean axioms metric Diophantine
approximation results:

- **Prime-multiple Duffin–Schaeffer and mass transference** (`TauCeti.primeMulApproxSet`):
  full Lebesgue measure on $[0, 1]$ and $\mathbb{R}$ at exponent $\mu = 2$ via second-moment
  overlap bounds, Paley–Zygmund, Cassels's thickening lemma, and ergodicity on the unit circle
  (`TauCeti.volume_primeMulApproxSet_inter_Icc_eq_one`, `TauCeti.ae_mem_primeMulApproxSet_two`),
  and Hausdorff measure divergence and dimension lower bounds for $\mu \ge 2$
  (`TauCeti.gaugeHausdorffMeasure_primeMulApproxSet_eq_top`,
  `TauCeti.hausdorffMeasure_primeMulApproxSet_eq_top`, `TauCeti.dimH_primeMulApproxSet_ge`).
- **Dense-scale coprime sieve and mass transference**: unconditional Möbius-inversion sieve
  for arbitrary strictly increasing denominators $Q$ at exponent $\mu < 1$
  (`TauCeti.eventually_exists_coprime_subseq_of_lt_one`,
  `TauCeti.volume_limsup_coprime_subseq_eq_one_of_lt_one`) and mass-transference Hausdorff
  measure and dimension lower bounds
  (`TauCeti.hausdorffMeasure_limsup_coprime_subseq_eq_top_of_mul_lt_one`,
  `TauCeti.dimH_limsup_coprime_subseq_ge_of_le`).

## Main declarations

- `TauCeti.primeMulApproxSet`, `TauCeti.primeMulApproxSet_def`, `TauCeti.mem_primeMulApproxSet`,
  `TauCeti.add_intCast_mem_primeMulApproxSet_iff`, `TauCeti.primeMulApproxSet_mono_c`,
  `TauCeti.half_mem_primeMulApproxSet_one`, `TauCeti.zero_notMem_primeMulApproxSet`:
  prime-multiple $\mu$-approximable set and basic API with non-vacuity witnesses.
- `TauCeti.volume_primeMulApproxSet_inter_Icc_eq_one`, `TauCeti.ae_mem_primeMulApproxSet_two`:
  proved under standard Lean axioms, prime-multiple Duffin–Schaeffer full-measure theorems at $\mu
  = 2$.
- `TauCeti.gaugeHausdorffMeasure_primeMulApproxSet_eq_top`,
  `TauCeti.hausdorffMeasure_primeMulApproxSet_eq_top`, `TauCeti.dimH_primeMulApproxSet_ge`:
  mass-transference Hausdorff measure divergence and dimension lower bounds for $\mu \ge 2$.
- `TauCeti.eventually_exists_coprime_subseq_of_lt_one`,
  `TauCeti.volume_limsup_coprime_subseq_eq_one_of_lt_one`,
  `TauCeti.hausdorffMeasure_limsup_coprime_subseq_eq_top_of_mul_lt_one`,
  `TauCeti.dimH_limsup_coprime_subseq_ge_of_le`: proved under standard Lean axioms, dense-scale
  coprime sieve and
  subsequence Hausdorff lower bounds.

## References

* Valeria Banica, Daniel Eceizabarrena, Andrea R. Nahmod, Luis Vega, *Multifractality and
  intermittency in the limit evolution of polygonal vortex filaments*, arXiv:2309.08114 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function MeasureTheory Measure Metric Set
open scoped ENNReal NNReal Topology Nat

namespace TauCeti

private lemma univ_eq_iUnion_Ico_translates :
    (univ : Set ℝ) = ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' Ico 0 1 := by
  ext x
  simp only [mem_univ, mem_iUnion, mem_preimage, mem_Ico, true_iff]
  refine ⟨-⌊x⌋, ?_, ?_⟩
  · simp only [Int.cast_neg]; linarith [Int.floor_le x]
  · simp only [Int.cast_neg]; linarith [Int.lt_floor_add_one x]

private lemma abs_natCast_mul_sub_intCast {q : ℕ} (hq : 0 < q) (x : ℝ) (a : ℤ) :
    |(q : ℝ) * x - (a : ℝ)| = (q : ℝ) * |x - (a : ℝ) / (q : ℝ)| := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [show (q : ℝ) * x - (a : ℝ) = (q : ℝ) * (x - (a : ℝ) / (q : ℝ)) by
    field_simp [hqR.ne'], abs_mul, abs_of_pos hqR]

/-! ### Prime-Multiple Duffin–Schaeffer Theorem and Mass Transference -/

section PrimeMulDuffinSchaeffer

/-- The prime-multiple $\mu$-approximable set for base $M \in \mathbb{N}$ and constant $c > 0$:
real numbers $x$ admitting infinitely many primes $p > \max(M, 2)$ and coprime numerators
$a \in \mathbb{Z}$ with $\gcd(|a|, M p) = 1$ and $|x - a/(Mp)| < c/(Mp)^\mu$. -/
def primeMulApproxSet (M : ℕ) (c μ : ℝ) : Set ℝ :=
  {x : ℝ | ∃ᶠ p : ℕ in Filter.atTop, p.Prime ∧ max M 2 < p ∧ ∃ a : ℤ,
    IsCoprime a ((M * p : ℕ) : ℤ) ∧ |x - (a : ℝ) / ((M * p : ℕ) : ℝ)| < c / ((M * p : ℕ) : ℝ) ^ μ}

/-- Explicit set-builder formula for `TauCeti.primeMulApproxSet`. -/
theorem primeMulApproxSet_def (M : ℕ) (c μ : ℝ) : primeMulApproxSet M c μ =
    {x : ℝ | ∃ᶠ p : ℕ in Filter.atTop, p.Prime ∧ max M 2 < p ∧ ∃ a : ℤ, IsCoprime a
      ((M * p : ℕ) : ℤ) ∧ |x - (a : ℝ) / ((M * p : ℕ) : ℝ)| < c / ((M * p : ℕ) : ℝ) ^ μ} := rfl

/-- Membership characterization for `TauCeti.primeMulApproxSet`. -/
@[simp, grind =]
theorem mem_primeMulApproxSet {M : ℕ} {c μ x : ℝ} : x ∈ primeMulApproxSet M c μ ↔
    ∃ᶠ p : ℕ in Filter.atTop, p.Prime ∧ max M 2 < p ∧ ∃ a : ℤ, IsCoprime a
      ((M * p : ℕ) : ℤ) ∧ |x - (a : ℝ) / ((M * p : ℕ) : ℝ)| < c / ((M * p : ℕ) : ℝ) ^ μ := Iff.rfl

/-- Integer-translation invariance of `TauCeti.primeMulApproxSet` for $M \ge 1$. -/
theorem add_intCast_mem_primeMulApproxSet_iff {M : ℕ} (hM : 1 ≤ M) {c μ x : ℝ} (z : ℤ) :
    x + (z : ℝ) ∈ primeMulApproxSet M c μ ↔ x ∈ primeMulApproxSet M c μ := by
  simp only [mem_primeMulApproxSet]
  refine frequently_congr (Eventually.of_forall fun p ↦
    and_congr_right fun _ ↦ and_congr_right fun hp_gt ↦ ?_)
  have hMp : ((M * p : ℕ) : ℝ) ≠ 0 := by
    have : 2 < p := (le_max_right M 2).trans_lt hp_gt
    exact_mod_cast (by nlinarith : 0 < M * p).ne'
  refine ⟨fun ⟨a, hc, ha⟩ ↦ ⟨a - ((M * p : ℕ) : ℤ) * z, ?_, ?_⟩,
    fun ⟨a, hc, ha⟩ ↦ ⟨a + ((M * p : ℕ) : ℤ) * z, ?_, ?_⟩⟩
  · simpa [sub_eq_add_neg, mul_comm ((M * p : ℕ) : ℤ) z] using hc.add_mul_left_left (-z)
  · convert ha using 2
    rw [Int.cast_sub, Int.cast_mul, Int.cast_natCast, sub_div, mul_div_cancel_left₀ _ hMp]
    ring
  · simpa [mul_comm ((M * p : ℕ) : ℤ) z] using hc.add_mul_left_left z
  · convert ha using 2
    rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div, mul_div_cancel_left₀ _ hMp]
    ring

/-- Monotonicity of `TauCeti.primeMulApproxSet` in the constant `c`. -/
theorem primeMulApproxSet_mono_c {M : ℕ} {c₁ c₂ μ : ℝ} (hc : c₁ ≤ c₂) :
    primeMulApproxSet M c₁ μ ⊆ primeMulApproxSet M c₂ μ := fun _ hx ↦ hx.mono fun _
  ⟨hp, hg, a, hc', ha⟩ ↦ ⟨hp, hg, a, hc', ha.trans_le
    (div_le_div_of_nonneg_right hc (Real.rpow_nonneg (Nat.cast_nonneg _) _))⟩

/-- Positive non-vacuity witness: $1/2 \in \mathrm{primeMulApproxSet}(1, 1, 1)$. -/
theorem half_mem_primeMulApproxSet_one : (1 / 2 : ℝ) ∈ primeMulApproxSet 1 1 1 := by
  rw [mem_primeMulApproxSet, frequently_atTop]; intro N
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (max N 3)
  have hne2 : p ≠ 2 := by have := (le_max_right N 3).trans hpN; omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hne2
  let k := p / 2; have hk : 2 * k + 1 = p := by omega
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hkR : (2 : ℝ) * k + 1 = p := by exact_mod_cast hk
  refine ⟨p, (le_max_left N 3).trans hpN, hp, by have := (le_max_right N 3).trans hpN; omega,
    (k : ℤ), ⟨-2, 1, by have : (2 : ℤ) * k + 1 = p := by exact_mod_cast hk
                        simp only [one_mul]; linarith⟩, ?_⟩
  simp only [one_mul, Real.rpow_one, Int.cast_natCast]
  rw [show (1 / 2 : ℝ) - (k : ℝ) / p = 1 / (2 * p) by field_simp [hpR.ne']; linarith,
    abs_of_pos (by positivity)]
  exact div_lt_div_of_pos_left one_pos hpR (by linarith)

/-- Negative non-vacuity witness: $0 \notin \mathrm{primeMulApproxSet}(M, c, \mu)$ whenever
$M \ge 1$, $c \le 1$, and $\mu \ge 1$. -/
theorem zero_notMem_primeMulApproxSet {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : c ≤ 1)
    {μ : ℝ} (hμ : 1 ≤ μ) : (0 : ℝ) ∉ primeMulApproxSet M c μ := by
  intro h0; obtain ⟨p, _, hp_gt, a, ha_cop, ha⟩ := h0.exists
  have hMp1 : 1 < M * p := by have : 2 < p := (le_max_right M 2).trans_lt hp_gt; nlinarith
  have ha0 : a ≠ 0 := fun h ↦ by
    subst h; rcases Int.isUnit_iff.mp (isCoprime_zero_left.mp ha_cop) with h1 | h1 <;> omega
  have hMp : (0 : ℝ) < (M * p : ℕ) := by exact_mod_cast (by omega : 0 < M * p)
  have hlow : 1 / ((M * p : ℕ) : ℝ) ≤ |0 - (a : ℝ) / ((M * p : ℕ) : ℝ)| := by
    rw [zero_sub, abs_neg, abs_div, abs_of_pos hMp]
    exact div_le_div_of_nonneg_right (by exact_mod_cast Int.one_le_abs ha0) hMp.le
  have hMp_ge1 : (1 : ℝ) ≤ (M * p : ℕ) := by exact_mod_cast hMp1.le
  have hupp : c / ((M * p : ℕ) : ℝ) ^ μ ≤ 1 / ((M * p : ℕ) : ℝ) :=
    (div_le_div_of_nonneg_right hc (Real.rpow_nonneg hMp.le _)).trans (div_le_div_of_nonneg_left
      zero_le_one hMp (by simpa using Real.rpow_le_rpow_of_exponent_le hMp_ge1 hμ))
  linarith

private abbrev mpR (M p : ℕ) : ℝ := ((M * p : ℕ) : ℝ)

private def primeMulFinset (M p : ℕ) : Finset ℕ :=
  (Finset.range (M * p)).filter (fun a ↦ Nat.Coprime a (M * p))

private lemma primeMulFinset_bounds {M p a : ℕ} (hM : 1 ≤ M) (hp_gt : max M 2 < p)
    (ha : a ∈ primeMulFinset M p) : 1 ≤ a ∧ a < M * p ∧ Nat.Coprime a (M * p) := by
  simp only [primeMulFinset, Finset.mem_filter, Finset.mem_range] at ha
  have hMp1 : 1 < M * p := by have : 2 < p := (le_max_right M 2).trans_lt hp_gt; nlinarith
  exact ⟨Nat.pos_of_ne_zero fun h ↦ by subst h; exact absurd (by simpa using ha.2) hMp1.ne',
    ha.1, ha.2⟩

private noncomputable def primeMulLevel (M : ℕ) (c' : ℝ) (p : ℕ) : Set ℝ :=
  ⋃ a ∈ primeMulFinset M p, Metric.ball ((a : ℝ) / mpR M p) (c' / mpR M p ^ 2)

private lemma measurableSet_primeMulLevel (M : ℕ) (c' : ℝ) (p : ℕ) :
    MeasurableSet (primeMulLevel M c' p) :=
  Finset.measurableSet_biUnion _ fun _ _ ↦ Metric.isOpen_ball.measurableSet

private lemma mpR_three_le {M p : ℕ} (hM : 1 ≤ M) (hp_gt : max M 2 < p) : (3 : ℝ) ≤ mpR M p := by
  have : 2 < p := (le_max_right M 2).trans_lt hp_gt; exact_mod_cast (by nlinarith : 3 ≤ M * p)

private lemma primeMulLevel_subset_Ioo {M p : ℕ} (hM : 1 ≤ M) (hp_gt : max M 2 < p)
    {c' : ℝ} (hc' : c' ≤ 1 / 4) : primeMulLevel M c' p ⊆ Ioo (0 : ℝ) 1 := by
  rintro x hx; rcases mem_iUnion₂.mp hx with ⟨a, ha_mem, hball⟩
  obtain ⟨ha1, halt, _⟩ := primeMulFinset_bounds hM hp_gt ha_mem
  have hMp3 := mpR_three_le hM hp_gt; have hMp : 0 < mpR M p := by linarith
  have hr : c' / mpR M p ^ 2 < 1 / mpR M p :=
    (div_le_div_of_nonneg_right hc' (sq_nonneg _)).trans_lt
      (by rw [div_lt_div_iff₀ (sq_pos_of_pos hMp) hMp]; nlinarith)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hball
  have h1 : 1 / mpR M p ≤ (a : ℝ) / mpR M p :=
    div_le_div_of_nonneg_right (by exact_mod_cast ha1) hMp.le
  have h2 : (a : ℝ) / mpR M p ≤ 1 - 1 / mpR M p := by
    rw [le_sub_iff_add_le, ← add_div, div_le_one hMp]; exact_mod_cast (by omega : a + 1 ≤ M * p)
  exact ⟨by linarith, by linarith⟩

private lemma primeMulLevel_pairwiseDisjoint {M p : ℕ} (hM : 1 ≤ M) (hp_gt : max M 2 < p)
    {c' : ℝ} (hc' : c' ≤ 1 / 4) : (primeMulFinset M p : Set ℕ).PairwiseDisjoint fun a ↦
      Metric.ball ((a : ℝ) / mpR M p) (c' / mpR M p ^ 2) := by
  intro a₁ _ a₂ _ hne; rw [Function.onFun, Set.disjoint_iff]; rintro x ⟨hx₁, hx₂⟩
  have hMp3 := mpR_three_le hM hp_gt; have hMp : 0 < mpR M p := by linarith
  have hsep : 1 / mpR M p ≤ |(a₁ : ℝ) / mpR M p - (a₂ : ℝ) / mpR M p| := by
    rw [← sub_div, abs_div, abs_of_pos hMp]; exact div_le_div_of_nonneg_right
      (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr (by exact_mod_cast hne : (a₁ : ℤ) ≠ a₂)))
      hMp.le
  rw [Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
  have h1 := abs_add_le ((a₁ : ℝ) / mpR M p - x) (x - (a₂ : ℝ) / mpR M p)
  rw [sub_add_sub_cancel, abs_sub_comm ((a₁ : ℝ) / mpR M p) x] at h1
  have h2r : 2 * (c' / mpR M p ^ 2) < 1 / mpR M p := (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hc' (sq_nonneg _)) zero_le_two).trans_lt
    (by rw [mul_div_assoc', div_lt_div_iff₀ (sq_pos_of_pos hMp) hMp]; nlinarith)
  exfalso; linarith

private lemma volume_primeMulLevel_ge {M p : ℕ} (hM : 1 ≤ M) (hp : p.Prime)
    (hp_gt : max M 2 < p) {c' : ℝ} (hc'_pos : 0 < c') (hc'_le : c' ≤ 1 / 4) :
    ((Nat.totient M : ℝ) * c' / (M : ℝ) ^ 2) / (p : ℝ) ≤
      (volume (primeMulLevel M c' p)).toReal := by
  have hMp_cop : Nat.Coprime M p := (hp.coprime_iff_not_dvd.mpr fun h ↦ by
    have := Nat.le_of_dvd hM h; have := (le_max_left M 2).trans_lt hp_gt; omega).symm
  have hcard : (primeMulFinset M p).card = Nat.totient M * (p - 1) := by
    rw [show (primeMulFinset M p).card = Nat.totient (M * p) by
      simp [primeMulFinset, Nat.totient_eq_card_coprime, Nat.coprime_comm],
      Nat.totient_mul hMp_cop, Nat.totient_prime hp]
  have hvol : volume (primeMulLevel M c' p) = ENNReal.ofReal
      ((Nat.totient M : ℝ) * ((p : ℝ) - 1) * (2 * c' / mpR M p ^ 2)) := by
    rw [primeMulLevel, measure_biUnion_finset (primeMulLevel_pairwiseDisjoint hM hp_gt hc'_le)
      (fun _ _ ↦ Metric.isOpen_ball.measurableSet), Finset.sum_congr rfl fun _ _ ↦
        Real.volume_ball _ _, Finset.sum_const, hcard, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    congr 1; rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one]; ring
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (le_max_right M 2).trans_lt hp_gt
  have hp_pos : (0 : ℝ) < p := by linarith
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  rw [hvol, ENNReal.toReal_ofReal (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by linarith))) (by positivity)), mpR, Nat.cast_mul, mul_pow,
    show ((Nat.totient M : ℝ) * c' / (M : ℝ) ^ 2) / (p : ℝ) = (Nat.totient M : ℝ) * p * c' /
      ((M : ℝ) ^ 2 * p ^ 2) by field_simp [hM_pos.ne', hp_pos.ne'],
    show (Nat.totient M : ℝ) * ((p : ℝ) - 1) * (2 * c' / ((M : ℝ) ^ 2 * (p : ℝ) ^ 2)) =
      (Nat.totient M : ℝ) * (2 * ((p : ℝ) - 1)) * c' / ((M : ℝ) ^ 2 * (p : ℝ) ^ 2) by ring]
  gcongr; linarith

private lemma volume_primeMulLevel_inter_le {M p₁ p₂ : ℕ} (hM : 1 ≤ M)
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₁_gt : max M 2 < p₁) (hlt : p₁ < p₂)
    {c' : ℝ} (hc'_pos : 0 < c') (hc'_le : c' ≤ 1 / 4) :
    (volume (primeMulLevel M c' p₁ ∩ primeMulLevel M c' p₂)).toReal ≤
      (8 * (M : ℝ) ^ 2 / (Nat.totient M : ℝ) ^ 2) *
        ((volume (primeMulLevel M c' p₁)).toReal * (volume (primeMulLevel M c' p₂)).toReal) := by
  classical
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hp₁_pos : (0 : ℝ) < p₁ := by exact_mod_cast hp₁.pos
  have hp₂_pos : (0 : ℝ) < p₂ := by exact_mod_cast hp₂.pos
  have htotM : (0 : ℝ) < Nat.totient M := by exact_mod_cast Nat.totient_pos.mpr hM
  let r₁ := c' / mpR M p₁ ^ 2; let r₂ := c' / mpR M p₂ ^ 2
  let Pairs := (primeMulFinset M p₁ ×ˢ primeMulFinset M p₂).filter fun ab ↦
    (Metric.ball ((ab.1 : ℝ) / mpR M p₁) r₁ ∩ Metric.ball ((ab.2 : ℝ) / mpR M p₂) r₂).Nonempty
  have hvol_le : (volume (primeMulLevel M c' p₁ ∩ primeMulLevel M c' p₂)).toReal ≤
      (Pairs.card : ℝ) * (2 * r₂) := by
    have hsub : primeMulLevel M c' p₁ ∩ primeMulLevel M c' p₂ ⊆
        ⋃ ab ∈ Pairs, Metric.ball ((ab.2 : ℝ) / mpR M p₂) r₂ := by
      rintro x ⟨hx₁, hx₂⟩; rcases mem_iUnion₂.mp hx₁ with ⟨a₁, ha₁, hb₁⟩
      rcases mem_iUnion₂.mp hx₂ with ⟨a₂, ha₂, hb₂⟩; exact mem_iUnion₂.mpr ⟨(a₁, a₂),
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha₁, ha₂⟩, ⟨x, hb₁, hb₂⟩⟩, hb₂⟩
    have h2 : volume (primeMulLevel M c' p₁ ∩ primeMulLevel M c' p₂) ≤
        (Pairs.card : ENNReal) * ENNReal.ofReal (2 * r₂) :=
      (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans_eq
        (by simp [Real.volume_ball, Finset.sum_const, nsmul_eq_mul]))
    have h2r := ENNReal.toReal_mono (by finiteness) h2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by positivity)] at h2r
  let Bnd : ℝ := 2 * c' * (p₂ : ℝ) / ((M : ℝ) * p₁)
  have hk_props : ∀ ab ∈ Pairs, (ab.1 : ℤ) * p₂ - (ab.2 : ℤ) * p₁ ≠ 0 ∧
      |((ab.1 : ℤ) * p₂ - (ab.2 : ℤ) * p₁ : ℝ)| < Bnd := by
    intro ab hab; rw [Finset.mem_filter, Finset.mem_product] at hab
    obtain ⟨⟨ha₁_mem, _⟩, ⟨x, hx₁, hx₂⟩⟩ := hab
    have hcop := (primeMulFinset_bounds hM hp₁_gt ha₁_mem).2.2.coprime_dvd_right (dvd_mul_left p₁ M)
    refine ⟨fun hk0 ↦ ?_, ?_⟩
    · have hdvdZ : (p₁ : ℤ) ∣ ((ab.1 * p₂ : ℕ) : ℤ) := ⟨(ab.2 : ℤ), by push_cast; linarith⟩
      rcases (Nat.dvd_prime hp₂).mp (hcop.symm.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hdvdZ))
        with h1 | h1; exacts [hp₁.ne_one h1, by omega]
    · rw [Metric.mem_ball, Real.dist_eq] at hx₁ hx₂
      have h1 := abs_add_le ((ab.1 : ℝ) / mpR M p₁ - x) (x - (ab.2 : ℝ) / mpR M p₂)
      rw [sub_add_sub_cancel, abs_sub_comm ((ab.1 : ℝ) / mpR M p₁) x] at h1
      have hMp12 : (0 : ℝ) < (M : ℝ) * p₁ * p₂ := by positivity
      have hk_eq : ((ab.1 : ℤ) * p₂ - (ab.2 : ℤ) * p₁ : ℝ) = ((M : ℝ) * p₁ * p₂) *
          ((ab.1 : ℝ) / mpR M p₁ - (ab.2 : ℝ) / mpR M p₂) := by
        dsimp only [mpR]; push_cast; field_simp [hM_pos.ne', hp₁_pos.ne', hp₂_pos.ne']
      have hle : (p₁ : ℝ) / ((M : ℝ) * p₂) ≤ (p₂ : ℝ) / ((M : ℝ) * p₁) := by
        rw [div_le_div_iff₀ (mul_pos hM_pos hp₂_pos) (mul_pos hM_pos hp₁_pos)]
        have : (p₁ : ℝ) ^ 2 ≤ (p₂ : ℝ) ^ 2 := by gcongr
        nlinarith
      rw [hk_eq, abs_mul, abs_of_pos hMp12]
      refine (mul_lt_mul_of_pos_left (by linarith : |_ - _| < r₁ + r₂) hMp12).trans_le ?_
      rw [show ((M : ℝ) * p₁ * p₂) * (r₁ + r₂) = c' * ((p₂ : ℝ) / ((M : ℝ) * p₁) +
          (p₁ : ℝ) / ((M : ℝ) * p₂)) by
        dsimp only [r₁, r₂, mpR]; push_cast; field_simp [hM_pos.ne', hp₁_pos.ne', hp₂_pos.ne'],
        show Bnd = c' * ((p₂ : ℝ) / ((M : ℝ) * p₁) + (p₂ : ℝ) / ((M : ℝ) * p₁)) by
        dsimp only [Bnd]; ring]
      exact mul_le_mul_of_nonneg_left (add_le_add_right hle _) hc'_pos.le
  have h8 : (volume (primeMulLevel M c' p₁ ∩ primeMulLevel M c' p₂)).toReal ≤
      8 * c' ^ 2 / ((M : ℝ) ^ 2 * p₁ * p₂) := by
    by_cases hPairs : Pairs = ∅
    · rw [hPairs, Finset.card_empty, Nat.cast_zero, zero_mul] at hvol_le
      exact hvol_le.trans (by positivity)
    · obtain ⟨ab₀, hab₀⟩ := Finset.ne_empty_iff_nonempty.mp hPairs
      have hBnd_pos : 0 < Bnd := lt_of_le_of_lt (abs_nonneg _) (hk_props ab₀ hab₀).2
      let K : ℕ := Nat.floor Bnd
      let Target : Finset (ℤ × ℕ) := (Finset.Icc (-(K : ℤ)) K).erase 0 ×ˢ Finset.range M
      let f : ℕ × ℕ → ℤ × ℕ := fun ab ↦ ((ab.1 : ℤ) * p₂ - (ab.2 : ℤ) * p₁, ab.1 / p₁)
      have hcard_le : Pairs.card ≤ Target.card := by
        refine Finset.card_le_card_of_injOn f (fun ab hab ↦ ?_) (fun ab₁ _ ab₂ _ heq ↦ ?_)
        · have hk_ab := hk_props ab hab; rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_product]
            at hab
          have ha₁_lt := (primeMulFinset_bounds hM hp₁_gt hab.1.1).2.1
          have hlt_int : |((ab.1 : ℤ) * p₂ - (ab.2 : ℤ) * p₁)| < (K : ℤ) + 1 := by
            rw [← Int.cast_lt (R := ℝ)]; push_cast; exact hk_ab.2.trans (Nat.lt_floor_add_one Bnd)
          simp only [Target, f, Finset.coe_product, Finset.coe_erase, Finset.coe_Icc,
            Finset.coe_range, Set.mem_prod, Set.mem_sdiff, Set.mem_Icc, Set.mem_singleton_iff,
            Set.mem_Iio]
          exact ⟨⟨abs_le.mp (by omega), hk_ab.1⟩, Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
        · obtain ⟨hk_eq, hq_eq⟩ := Prod.ext_iff.mp heq; dsimp only [f] at hq_eq
          have hcop : IsCoprime (p₁ : ℤ) (p₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr
            (hp₁.coprime_iff_not_dvd.mpr fun h ↦
              ((Nat.dvd_prime hp₂).mp h).elim hp₁.ne_one (fun _ ↦ by omega))
          have hdvd : (p₁ : ℤ) ∣ (ab₁.1 : ℤ) - ab₂.1 :=
            hcop.dvd_of_dvd_mul_right ⟨ab₁.2 - ab₂.2, by linarith⟩
          have hmod : |(ab₁.1 : ℤ) - ab₂.1| < (p₁ : ℤ) := by
            have h1 : (ab₁.1 : ℤ) = (ab₁.1 / p₁ : ℕ) * p₁ + (ab₁.1 % p₁ : ℕ) := by
              exact_mod_cast (Nat.div_add_mod' ab₁.1 p₁).symm
            have h2 : (ab₂.1 : ℤ) = (ab₂.1 / p₁ : ℕ) * p₁ + (ab₂.1 % p₁ : ℕ) := by
              exact_mod_cast (Nat.div_add_mod' ab₂.1 p₁).symm
            have := Nat.mod_lt ab₁.1 hp₁.pos; have := Nat.mod_lt ab₂.1 hp₁.pos
            rw [h1, h2, hq_eq, abs_lt]; constructor <;> omega
          have ha1_eq : (ab₁.1 : ℤ) = ab₂.1 := by
            by_contra hne; have := Int.le_abs_of_dvd (sub_ne_zero.mpr hne) hdvd; omega
          have ha2_eq : (ab₁.2 : ℤ) = ab₂.2 := sub_eq_zero.mp ((mul_eq_zero.mp (by
            have : ((ab₁.1 : ℤ) - ab₂.1) * p₂ - ((ab₁.2 : ℤ) - ab₂.2) * p₁ = 0 := by linarith
            rw [ha1_eq, sub_self, zero_mul, zero_sub, neg_eq_zero] at this
            exact this)).resolve_right (by exact_mod_cast hp₁.pos.ne'))
          exact Prod.ext (by omega) (by omega)
      have hT : Target.card = 2 * K * M := by
        rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
          Int.card_Icc, Finset.card_range, show (K : ℤ) + 1 - -(K : ℤ) =
            ((2 * K + 1 : ℕ) : ℤ) by omega, Int.toNat_natCast, Nat.add_sub_cancel]
      have hTarget : (Target.card : ℝ) ≤ 2 * Bnd * (M : ℝ) := by
        have := Nat.floor_le hBnd_pos.le; rw [hT]; push_cast
        nlinarith [show (0 : ℝ) ≤ M from Nat.cast_nonneg M]
      exact hvol_le.trans ((mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hcard_le).trans
        hTarget) (by positivity)).trans_eq (by
          dsimp only [Bnd, r₂, mpR]; push_cast
          field_simp [hM_pos.ne', hp₁_pos.ne', hp₂_pos.ne']; ring))
  have hprod_eq : 8 * c' ^ 2 / ((M : ℝ) ^ 2 * p₁ * p₂) =
      (8 * (M : ℝ) ^ 2 / (Nat.totient M : ℝ) ^ 2) *
        ((((Nat.totient M : ℝ) * c' / (M : ℝ) ^ 2) / p₁) *
         (((Nat.totient M : ℝ) * c' / (M : ℝ) ^ 2) / p₂)) := by
    field_simp [hM_pos.ne', hp₁_pos.ne', hp₂_pos.ne', htotM.ne']
  exact h8.trans (hprod_eq ▸ mul_le_mul_of_nonneg_left (mul_le_mul
    (volume_primeMulLevel_ge hM hp₁ hp₁_gt hc'_pos hc'_le)
    (volume_primeMulLevel_ge hM hp₂ (hp₁_gt.trans hlt) hc'_pos hc'_le)
    (by positivity) ENNReal.toReal_nonneg) (by positivity))

private lemma integrable_ind_Ioo {U : Set ℝ} (hU : MeasurableSet U) (hU_sub : U ⊆ Ioo (0 : ℝ) 1) :
    Integrable (U.indicator (fun _ ↦ (1 : ℝ))) := (integrable_indicator_iff hU).mpr
  (integrableOn_const ((measure_mono hU_sub).trans_lt (by rw [Real.volume_Ioo]; exact
    ENNReal.ofReal_lt_top)).ne)

private lemma sq_integral_le_measure_mul_integral_sq {U : Set ℝ} (hU : MeasurableSet U)
    (hU_sub : U ⊆ Ioo (0 : ℝ) 1) {f : ℝ → ℝ} (hf_int : Integrable f)
    (hf_sq : Integrable (fun x ↦ (f x) ^ 2)) (hf_supp : ∀ x ∉ U, f x = 0) :
    (∫ x, f x) ^ 2 ≤ (volume U).toReal * ∫ x, (f x) ^ 2 := by
  let V : ℝ := (volume U).toReal; let I : ℝ := ∫ x, f x; let indU : ℝ → ℝ := U.indicator (fun _ ↦ 1)
  have hU_fin : volume U ≠ ⊤ := ((measure_mono hU_sub).trans_lt (by rw [Real.volume_Ioo]; exact
    ENNReal.ofReal_lt_top)).ne
  have hind_int : Integrable indU := integrable_ind_Ioo hU hU_sub
  have hprod_eq : (fun x ↦ f x * indU x) = f := funext fun x ↦ by
    by_cases hx : x ∈ U <;> simp [indU, hx, hf_supp]
  have hsq_ind : (fun x ↦ I ^ 2 * (indU x) ^ 2) = fun x ↦ I ^ 2 * indU x := funext fun x ↦ by
    by_cases hx : x ∈ U <;> simp [indU, hx]
  have h_sub_int : Integrable (fun x ↦ V ^ 2 * (f x) ^ 2 - 2 * V * I * (f x * indU x)) :=
    (hf_sq.const_mul _).sub ((hprod_eq ▸ hf_int).const_mul _)
  have hsq_nn : 0 ≤ ∫ x, (V * f x - I * indU x) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  rw [show (fun x ↦ (V * f x - I * indU x) ^ 2) = fun x ↦ (V ^ 2 * (f x) ^ 2 -
      2 * V * I * (f x * indU x)) + I ^ 2 * (indU x) ^ 2 from funext fun _ ↦ by ring,
    integral_add h_sub_int (hsq_ind ▸ hind_int.const_mul (I ^ 2)),
    integral_sub (hf_sq.const_mul _) ((hprod_eq ▸ hf_int).const_mul _),
    integral_const_mul, integral_const_mul, hprod_eq, hsq_ind, integral_const_mul,
    show ∫ x, indU x = V by rw [integral_indicator hU, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real_def]] at hsq_nn
  by_cases hV : V = 0
  · have hU0 : volume U = 0 := by simpa [V, ENNReal.toReal_eq_zero_iff, hU_fin] using hV
    have hI0 : I = 0 := integral_eq_zero_of_ae (ae_iff.mpr (measure_mono_null
      (fun x hne ↦ by_contra fun hnU ↦ hne (hf_supp x hnU)) hU0))
    rw [show ∫ x, f x = 0 from hI0, zero_pow two_ne_zero]
    exact mul_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)
  · exact le_of_sub_nonneg ((mul_nonneg_iff_of_pos_left
      (lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hV))).mp (by linarith))

private lemma volume_primeMulApproxSet_inter_Ico_pos {M : ℕ} (hM : 1 ≤ M) {c' : ℝ}
    (hc'_pos : 0 < c') (hc'_le : c' ≤ 1 / 4) :
    0 < volume (primeMulApproxSet M c' 2 ∩ Ico (0 : ℝ) 1) := by
  let C_M : ℝ := 8 * (M : ℝ) ^ 2 / (Nat.totient M : ℝ) ^ 2
  have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have htotM : (0 : ℝ) < Nat.totient M := Nat.cast_pos.mpr (Nat.totient_pos.mpr hM)
  let δ : ℝ := 1 / (1 + C_M); let m₀ : ℕ := max M 2 + 1; let E := primeMulLevel M c'
  let U_tail (N₀ : ℕ) : Set ℝ := ⋃ p ∈ {p : ℕ | N₀ ≤ p ∧ p.Prime}, E p
  have htail_ge : ∀ N₀, m₀ ≤ N₀ → ENNReal.ofReal δ ≤ volume (U_tail N₀) := by
    intro N₀ hN₀; let κ : ℝ := (Nat.totient M : ℝ) * c' / (M : ℝ) ^ 2
    obtain ⟨N, hN⟩ := ((Nat.tendsto_sum_primesLE_filter_notMem_inv_atTop
      (Finset.range N₀)).eventually (Filter.eventually_ge_atTop κ⁻¹)).exists
    let P := (Nat.primesLE N).filter (· ∉ Finset.range N₀)
    have hP : ∀ p ∈ P, N₀ ≤ p ∧ p.Prime ∧ max M 2 < p := fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_range, not_lt] at hp
      exact ⟨hp.2, Nat.prime_of_mem_primesLE hp.1, hN₀.trans hp.2⟩
    let U := ⋃ p ∈ P, E p
    have hU_sub : U ⊆ Ioo (0 : ℝ) 1 :=
      iUnion₂_subset fun p hp ↦ primeMulLevel_subset_Ioo hM (hP p hp).2.2 hc'_le
    let f : ℝ → ℝ := fun x ↦ ∑ p ∈ P, (E p).indicator (fun _ ↦ 1) x
    have hind : ∀ p ∈ P, Integrable ((E p).indicator (fun _ ↦ (1 : ℝ))) := fun p hp ↦
      integrable_ind_Ioo (measurableSet_primeMulLevel M c' p)
        (primeMulLevel_subset_Ioo hM (hP p hp).2.2 hc'_le)
    have hf_sq : (fun x ↦ f x ^ 2) = fun x ↦
        ∑ p₁ ∈ P, ∑ p₂ ∈ P, (E p₁ ∩ E p₂).indicator (fun _ ↦ (1 : ℝ)) x := by
      funext x; simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
      by_cases h1 : x ∈ E p₁ <;> by_cases h2 : x ∈ E p₂ <;> simp [h1, h2]
    have hinter : ∀ p₁ ∈ P, ∀ p₂ ∈ P,
        Integrable ((E p₁ ∩ E p₂).indicator (fun _ ↦ (1 : ℝ))) := fun p₁ hp₁ p₂ _ ↦
      integrable_ind_Ioo ((measurableSet_primeMulLevel M c' p₁).inter
        (measurableSet_primeMulLevel M c' p₂))
        (inter_subset_left.trans (primeMulLevel_subset_Ioo hM (hP p₁ hp₁).2.2 hc'_le))
    have hCS := sq_integral_le_measure_mul_integral_sq (Finset.measurableSet_biUnion P fun p _ ↦
        measurableSet_primeMulLevel M c' p) hU_sub (integrable_finsetSum P hind)
      (hf_sq ▸ integrable_finsetSum P fun p₁ hp₁ ↦ integrable_finsetSum P fun p₂ hp₂ ↦
        hinter p₁ hp₁ p₂ hp₂) (fun x hx ↦ Finset.sum_eq_zero fun p hp ↦
        Set.indicator_of_notMem (fun hm ↦ hx (mem_iUnion₂.mpr ⟨p, hp, hm⟩)) _)
    let A : ℝ := ∑ p ∈ P, (volume (E p)).toReal
    have hA_eq : ∫ x, f x = A := (integral_finsetSum P hind).trans (Finset.sum_congr rfl fun p _ ↦
      by rw [integral_indicator (measurableSet_primeMulLevel M c' p), setIntegral_const,
        smul_eq_mul, mul_one, Measure.real_def])
    have hA1 : 1 ≤ A := calc (1 : ℝ) = κ * κ⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ κ * ∑ p ∈ P, (p : ℝ)⁻¹ := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = ∑ p ∈ P, κ / p := by rw [Finset.mul_sum]; simp [div_eq_mul_inv]
      _ ≤ A := Finset.sum_le_sum fun p hp ↦
          volume_primeMulLevel_ge hM (hP p hp).2.1 (hP p hp).2.2 hc'_pos hc'_le
    have hsq_le : ∫ x, f x ^ 2 ≤ A + C_M * A ^ 2 := by
      rw [hf_sq, integral_finsetSum P fun p₁ hp₁ ↦ integrable_finsetSum P fun p₂ hp₂ ↦
        hinter p₁ hp₁ p₂ hp₂]
      calc ∑ p₁ ∈ P, ∫ x, ∑ p₂ ∈ P, (E p₁ ∩ E p₂).indicator (fun _ ↦ (1 : ℝ)) x
          = ∑ p₁ ∈ P, ∑ p₂ ∈ P, (volume (E p₁ ∩ E p₂)).toReal := Finset.sum_congr rfl fun p₁ hp₁ ↦
            (integral_finsetSum P (hinter p₁ hp₁)).trans (Finset.sum_congr rfl fun p₂ _ ↦ by
              rw [integral_indicator ((measurableSet_primeMulLevel M c' p₁).inter
                (measurableSet_primeMulLevel M c' p₂)), setIntegral_const, smul_eq_mul, mul_one,
                Measure.real_def])
        _ ≤ ∑ p₁ ∈ P, ∑ p₂ ∈ P, ((if p₁ = p₂ then (volume (E p₁)).toReal else 0) +
              C_M * ((volume (E p₁)).toReal * (volume (E p₂)).toReal)) :=
            Finset.sum_le_sum fun p₁ hp₁ ↦ Finset.sum_le_sum fun p₂ hp₂ ↦ by
              split_ifs with heq
              · subst heq; rw [inter_self]; exact le_add_of_nonneg_right (by positivity)
              · rw [zero_add]; rcases lt_or_gt_of_ne heq with hlt | hlt
                · exact volume_primeMulLevel_inter_le hM (hP p₁ hp₁).2.1 (hP p₂ hp₂).2.1
                    (hP p₁ hp₁).2.2 hlt hc'_pos hc'_le
                · rw [inter_comm, mul_comm (volume _).toReal]
                  exact volume_primeMulLevel_inter_le hM (hP p₂ hp₂).2.1 (hP p₁ hp₁).2.1
                    (hP p₂ hp₂).2.2 hlt hc'_pos hc'_le
        _ = A + C_M * A ^ 2 := by
            simp only [Finset.sum_add_distrib]; congr 1
            · exact Finset.sum_congr rfl fun p₁ hp₁ ↦ by simp [hp₁]
            · simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl
    have hV_ge : δ ≤ (volume U).toReal := by
      rw [hA_eq] at hCS
      have h1 : A ^ 2 ≤ (volume U).toReal * ((1 + C_M) * A ^ 2) :=
        (hCS.trans (mul_le_mul_of_nonneg_left hsq_le ENNReal.toReal_nonneg)).trans
          (mul_le_mul_of_nonneg_left (by nlinarith) ENNReal.toReal_nonneg)
      have h4 : 1 ≤ (volume U).toReal * (1 + C_M) := by
        nlinarith [sq_pos_of_pos (one_pos.trans_le hA1)]
      dsimp only [δ]; rw [div_le_iff₀ (by positivity)]; linarith
    have hU_fin : volume U ≠ ⊤ := ((measure_mono hU_sub).trans_lt (by rw [Real.volume_Ioo]; exact
      ENNReal.ofReal_lt_top)).ne
    exact (ENNReal.ofReal_le_ofReal hV_ge).trans_eq (ENNReal.ofReal_toReal hU_fin) |>.trans
      (measure_mono (iUnion₂_subset fun p hp ↦
        subset_iUnion₂_of_subset p ⟨(hP p hp).1, (hP p hp).2.1⟩ Subset.rfl))
  have htail_Ioo : ∀ N₀, m₀ ≤ N₀ → U_tail N₀ ⊆ Ioo (0 : ℝ) 1 := fun N₀ hN₀ ↦
    iUnion₂_subset fun p ⟨hp_ge, _⟩ ↦ primeMulLevel_subset_Ioo hM (hN₀.trans hp_ge) hc'_le
  have hlim_sub : (⋂ N₀ : ℕ, U_tail (N₀ + m₀)) ⊆ primeMulApproxSet M c' 2 ∩ Ico (0 : ℝ) 1 := by
    intro x hx; rw [mem_iInter] at hx
    refine ⟨?_, Ioo_subset_Ico_self (htail_Ioo m₀ le_rfl (by simpa using hx 0))⟩
    rw [mem_primeMulApproxSet, frequently_atTop]; intro N
    obtain ⟨p, ⟨hp_ge, hp_prime⟩, hxp⟩ := mem_iUnion₂.mp (hx N)
    rcases mem_iUnion₂.mp hxp with ⟨a, ha_mem, ha_ball⟩
    rw [Metric.mem_ball, Real.dist_eq] at ha_ball
    exact ⟨p, by omega, hp_prime, by omega, (a : ℤ), Nat.isCoprime_iff_coprime.mpr
      (primeMulFinset_bounds hM (by omega : max M 2 < p) ha_mem).2.2,
      by simpa [Real.rpow_two, mpR] using ha_ball⟩
  have hanti : Antitone (fun N₀ : ℕ ↦ U_tail (N₀ + m₀)) := fun i j hij ↦
    iUnion₂_subset fun p ⟨hp_ge, hp_prime⟩ ↦ subset_iUnion₂_of_subset p ⟨by omega, hp_prime⟩
      Subset.rfl
  have hpos_iInf : ENNReal.ofReal δ ≤ volume (⋂ N₀ : ℕ, U_tail (N₀ + m₀)) := by
    rw [hanti.measure_iInter (fun _ ↦ (MeasurableSet.iUnion fun _ ↦
      MeasurableSet.iUnion fun _ ↦ measurableSet_primeMulLevel M c' _).nullMeasurableSet)
      ⟨0, by rw [Nat.zero_add]; exact ((measure_mono (htail_Ioo m₀ le_rfl)).trans_lt
        (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)).ne⟩]
    exact le_iInf fun N₀ ↦ htail_ge (N₀ + m₀) (by omega)
  exact (ENNReal.ofReal_pos.mpr (by positivity : 0 < δ)).trans_le
    (hpos_iInf.trans (measure_mono hlim_sub))

private noncomputable def circlePrimeMulSet (M : ℕ) (c' : ℝ) : Set UnitAddCircle :=
  (Filter.blimsup (fun p : ℕ ↦ Metric.thickening (c' / mpR M p ^ 2)
      {y : UnitAddCircle | ∃ a : ℤ, IsCoprime a ((M * p : ℕ) : ℤ) ∧
        y = (((a : ℝ) / mpR M p) : UnitAddCircle)})
    Filter.atTop (fun p ↦ p.Prime ∧ max M 2 < p) : Set UnitAddCircle)

private lemma measurableSet_circlePrimeMulSet (M : ℕ) (c' : ℝ) :
    MeasurableSet (circlePrimeMulSet M c') :=
  MeasurableSet.measurableSet_blimsup fun _ _ ↦ Metric.isOpen_thickening.measurableSet

private lemma preimage_circlePrimeMulSet_eq (M : ℕ) (c' : ℝ) :
    ((↑) : ℝ → UnitAddCircle) ⁻¹' circlePrimeMulSet M c' = primeMulApproxSet M c' 2 := by
  ext x; simp only [mem_preimage, circlePrimeMulSet, mem_primeMulApproxSet, blimsup_eq_limsup,
    mem_limsup_iff_frequently_mem, frequently_inf_principal, Set.mem_ofPred_eq]
  refine frequently_congr (Eventually.of_forall fun p ↦ ?_); rw [and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun hp_gt ↦ ⟨?_, ?_⟩
  · rintro hthick; rcases Metric.mem_thickening_iff.mp hthick with ⟨y, ⟨a, ha_cop, rfl⟩, hdist⟩
    by_cases hM0 : M = 0
    · subst hM0; have h0 : c' / mpR 0 p ^ 2 = 0 := by simp [mpR]
      rw [h0] at hdist; exact absurd hdist dist_nonneg.not_gt
    · rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq] at hdist
      let k : ℤ := round (x - (a : ℝ) / mpR M p)
      refine ⟨a + ((M * p : ℕ) : ℤ) * k,
        by simpa [mul_comm ((M * p : ℕ) : ℤ) k] using ha_cop.add_mul_left_left k, ?_⟩
      have hMp_ne : mpR M p ≠ 0 := by
        have : 2 < p := (le_max_right M 2).trans_lt hp_gt
        exact_mod_cast (mul_pos (Nat.pos_of_ne_zero hM0) (by omega)).ne'
      have heq : x - ((a + ((M * p : ℕ) : ℤ) * k : ℤ) : ℝ) / mpR M p =
          x - (a : ℝ) / mpR M p - (k : ℝ) := by
        rw [Int.cast_add, Int.cast_mul, Int.cast_natCast, add_div, mul_div_cancel_left₀ _ hMp_ne]
        ring
      rw [Real.rpow_two, heq]; exact hdist
  · rintro ⟨a, ha_cop, ha⟩
    by_cases hM0 : M = 0
    · subst hM0; have h0 : c' / ((0 * p : ℕ) : ℝ) ^ (2 : ℝ) = 0 := by simp
      rw [h0] at ha; exact absurd ha (abs_nonneg _).not_gt
    · refine Metric.mem_thickening_iff.mpr
        ⟨(((a : ℝ) / mpR M p) : UnitAddCircle), ⟨a, ha_cop, rfl⟩, ?_⟩
      rw [dist_eq_norm, ← QuotientAddGroup.mk_sub, UnitAddCircle.norm_eq]
      have hround : |x - (a : ℝ) / mpR M p - (round (x - (a : ℝ) / mpR M p) : ℝ)| ≤
          |x - (a : ℝ) / mpR M p| := by
        set u := x - (a : ℝ) / mpR M p
        by_cases hr0 : round u = 0
        · rw [hr0, Int.cast_zero, sub_zero]
        · have h1 : (1 : ℝ) ≤ |(round u : ℝ)| := by exact_mod_cast Int.one_le_abs hr0
          have h2 := abs_sub_round u; have h3 := abs_sub_abs_le_abs_sub (round u : ℝ) u
          rw [abs_sub_comm (round u : ℝ) u] at h3; exact h2.trans (by linarith)
      simpa [Real.rpow_two] using hround.trans_lt ha

/-- **standard Lean axioms Prime-Multiple Duffin–Schaeffer Theorem on $[0, 1]$**: for every $M
\ge 1$ and
$c > 0$, the prime-multiple $\mu = 2$ approximable set $\mathrm{primeMulApproxSet}(M, c, 2)$ has
full Lebesgue measure $1$ on $[0, 1]$. -/
theorem volume_primeMulApproxSet_inter_Icc_eq_one {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) :
    volume (primeMulApproxSet M c 2 ∩ Icc 0 1) = 1 := by
  let c' : ℝ := min c (1 / 4)
  have hc'_pos : 0 < c' := lt_min hc (by norm_num); have hc'_le : c' ≤ 1 / 4 := min_le_right _ _
  obtain ⟨r, hr_ge, hr_prime⟩ := Nat.exists_infinite_primes (max M 2 + 1)
  have hr_gt : max M 2 < r := by omega
  have hr1 : 1 < r := by have := (le_max_right M 2).trans_lt hr_gt; omega
  have hr_pos : (0 : ℝ) < r := by exact_mod_cast hr_prime.pos
  have hr_tend : Tendsto (fun p : ℕ ↦ c' / mpR M p ^ 2) Filter.atTop (𝓝 0) := by
    have ht := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).comp
      tendsto_natCast_atTop_atTop).const_mul (c' / (M : ℝ) ^ 2)
    rw [mul_zero] at ht; refine ht.congr' (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Function.comp_def, mpR]; rw [Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_two]
    push_cast; ring
  have hae_scale : circlePrimeMulSet M (c' / (r : ℝ)) =ᵐ[volume] circlePrimeMulSet M c' := by
    simpa only [circlePrimeMulSet, inv_mul_eq_div, div_div, mul_comm (r : ℝ)] using
      blimsup_thickening_mul_ae_eq (volume : Measure UnitAddCircle)
        (fun p ↦ p.Prime ∧ max M 2 < p) (fun p ↦ {y : UnitAddCircle | ∃ a : ℤ,
          IsCoprime a ((M * p : ℕ) : ℤ) ∧ y = (((a : ℝ) / mpR M p) : UnitAddCircle)})
        (inv_pos.mpr hr_pos) (fun p ↦ c' / mpR M p ^ 2) hr_tend
  have hsub_pre : circlePrimeMulSet M (c' / (r : ℝ)) ⊆
      (fun y : UnitAddCircle ↦ r • y) ⁻¹' circlePrimeMulSet M c' := by
    intro y hy; induction y using QuotientAddGroup.induction_on with | H x =>
    have hx : x ∈ primeMulApproxSet M (c' / (r : ℝ)) 2 := by rwa [← preimage_circlePrimeMulSet_eq]
    have hrx : (r : ℝ) * x ∈ primeMulApproxSet M c' 2 := by
      rw [mem_primeMulApproxSet] at hx ⊢
      refine (hx.and_eventually (eventually_gt_atTop r)).mono fun p ⟨⟨hp, hp_gt, a, ha_cop, ha⟩,
          hpr⟩ ↦ ⟨hp, hp_gt, (r : ℤ) * a, ?_, ?_⟩
      · have hcop_rM : Nat.Coprime r M := hr_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ by
          have := Nat.le_of_dvd hM hdvd; have := (le_max_left M 2).trans_lt hr_gt; omega
        have hcop_rp : Nat.Coprime r p := hr_prime.coprime_iff_not_dvd.mpr fun hdvd ↦ by
          rcases (Nat.dvd_prime hp).mp hdvd with h1 | h1; exacts [hr_prime.ne_one h1, by omega]
        exact (Nat.isCoprime_iff_coprime.mpr (hcop_rM.mul_right hcop_rp)).mul_left ha_cop
      · rw [show (r : ℝ) * x - (((r : ℤ) * a : ℤ) : ℝ) / mpR M p =
            (r : ℝ) * (x - (a : ℝ) / mpR M p) by dsimp only [mpR]; push_cast; ring,
          abs_mul, abs_of_pos hr_pos, Real.rpow_two]
        have hmul := mul_lt_mul_of_pos_left (lt_of_lt_of_eq ha (by rw [Real.rpow_two])) hr_pos
        rwa [← mul_div_assoc, mul_div_cancel₀ _ hr_pos.ne'] at hmul
    rw [mem_preimage, ← show ((r : ℝ) * x : UnitAddCircle) = r • (x : UnitAddCircle) by
      rw [← nsmul_eq_mul, QuotientAddGroup.mk_nsmul], ← mem_preimage, preimage_circlePrimeMulSet_eq]
    exact hrx
  have hdich := (AddCircle.ergodic_nsmul (T := (1 : ℝ)) hr1).ae_empty_or_univ_of_ae_le_preimage
    (measurableSet_circlePrimeMulSet M c').nullMeasurableSet
    (hae_scale.superset.trans hsub_pre.eventuallySubset)
  have hvol_circle : volume (circlePrimeMulSet M c') =
      volume (primeMulApproxSet M c' 2 ∩ Ico (0 : ℝ) 1) := by
    rw [AddCircle.add_projection_respects_measure (1 : ℝ) 0 (measurableSet_circlePrimeMulSet M c'),
      zero_add, preimage_circlePrimeMulSet_eq]
    exact measure_congr (ae_eq_set_inter .rfl Ico_ae_eq_Ioc.symm)
  have huniv : circlePrimeMulSet M c' =ᵐ[volume] (Set.univ : Set UnitAddCircle) := by
    rcases hdich with h0 | h1
    · exfalso; have hvol0 : volume (circlePrimeMulSet M c') = 0 := by rwa [← ae_eq_empty]
      rw [hvol_circle] at hvol0
      exact (volume_primeMulApproxSet_inter_Ico_pos hM hc'_pos hc'_le).ne' hvol0
    · exact h1
  have hvol_one : volume (primeMulApproxSet M c' 2 ∩ Icc 0 1) = 1 := by
    have hU1 : volume (circlePrimeMulSet M c') = 1 := by
      rw [measure_congr huniv, UnitAddCircle.measure_univ]
    rw [hvol_circle] at hU1; rwa [← measure_congr (ae_eq_set_inter .rfl Ico_ae_eq_Icc)]
  exact le_antisymm ((measure_mono inter_subset_right).trans_eq (by rw [Real.volume_Icc]; norm_num))
    (hvol_one.symm.trans_le (measure_mono (inter_subset_inter_left _
      (primeMulApproxSet_mono_c (min_le_left _ _)))))

/-- **Almost-everywhere Prime-Multiple Duffin–Schaeffer Theorem**: for every $M \ge 1$ and
$c > 0$, Lebesgue almost every $x \in \mathbb{R}$ belongs to
$\mathrm{primeMulApproxSet}(M, c, 2)$. -/
theorem ae_mem_primeMulApproxSet_two {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c) :
    ∀ᵐ x : ℝ, x ∈ primeMulApproxSet M c 2 := by
  rw [ae_iff]
  have hmeas : MeasurableSet (primeMulApproxSet M c 2) := by
    rw [← preimage_circlePrimeMulSet_eq]
    exact (measurableSet_circlePrimeMulSet M c).preimage AddCircle.measurable_mk'
  have hnull_Icc : volume (Icc (0 : ℝ) 1 \ primeMulApproxSet M c 2) = 0 := by
    have hinter_fin : volume (primeMulApproxSet M c 2 ∩ Icc (0 : ℝ) 1) ≠ ⊤ := by
      rw [volume_primeMulApproxSet_inter_Icc_eq_one hM hc]; exact ENNReal.one_ne_top
    rw [show Icc (0 : ℝ) 1 \ primeMulApproxSet M c 2 =
        Icc (0 : ℝ) 1 \ (primeMulApproxSet M c 2 ∩ Icc (0 : ℝ) 1) by ext x; simp,
      measure_sdiff inter_subset_right (hmeas.inter measurableSet_Icc).nullMeasurableSet hinter_fin,
      volume_primeMulApproxSet_inter_Icc_eq_one hM hc, Real.volume_Icc]
    norm_num
  have hcov : (primeMulApproxSet M c 2)ᶜ ⊆
      ⋃ z : ℤ, (fun x : ℝ ↦ x + (z : ℝ)) ⁻¹' (Icc (0 : ℝ) 1 \ primeMulApproxSet M c 2) := by
    intro x hx; obtain ⟨z, hz⟩ := mem_iUnion.mp (univ_eq_iUnion_Ico_translates ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨z, Ico_subset_Icc_self hz, fun hm ↦
      hx ((add_intCast_mem_primeMulApproxSet_iff hM z).mp hm)⟩
  refine measure_mono_null hcov (measure_iUnion_null_iff.mpr fun z ↦ ?_)
  rwa [measure_preimage_add_right]

private lemma gaugeHausdorffMeasure_rpow_eq_top_of_ae_full {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1)
    {x r : ℕ → ℝ} (hx : ∀ i, x i ∈ Icc (0 : ℝ) 1) (hr_pos : ∀ i, 0 < r i)
    (hr_tend : Tendsto r Filter.atTop (𝓝 0)) {S : Set ℝ} (hS_ae : volume Sᶜ = 0)
    (hsub : Ioo (0 : ℝ) 1 ∩ S ⊆ Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ s)) Filter.atTop) :
    gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ s)
      (Metric.ball (0 : ℝ) 2 ∩ Icc (0 : ℝ) 1 ∩
        Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop) = ⊤ := by
  refine MeasureTheory.gaugeHausdorffMeasure_inter_limsup_Icc_rpow_eq_top hs0 hs1 hx hr_pos hr_tend
    (fun z _ ρ _ ↦ ?_) ⟨le_rfl, zero_le_one⟩ two_pos
  let L := Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ s)) Filter.atTop
  have hnull_compl : volume (Icc (0 : ℝ) 1 \ L) = 0 := by
    have hsub_null : Icc (0 : ℝ) 1 \ L ⊆ ({0, 1} : Set ℝ) ∪ Sᶜ := fun y ⟨hy_icc, hy_not⟩ ↦ by
      by_cases hy0 : y = 0; · exact Or.inl (Or.inl hy0)
      by_cases hy1 : y = 1; · exact Or.inl (Or.inr hy1)
      by_cases hyS : y ∈ S
      · exact absurd (hsub ⟨⟨lt_of_le_of_ne hy_icc.1 (Ne.symm hy0),
          lt_of_le_of_ne hy_icc.2 hy1⟩, hyS⟩) hy_not
      · exact Or.inr hyS
    exact measure_mono_null hsub_null (measure_union_null
      ((Set.toFinite ({0, 1} : Set ℝ)).countable.measure_zero volume) hS_ae)
  have hnull_restrict : (volume.restrict (Icc 0 1)) Lᶜ = 0 := by
    rw [Measure.restrict_apply' measurableSet_Icc]
    convert hnull_compl using 2; ext y; simp [and_comm]
  change (volume.restrict (Icc 0 1)) (Metric.ball z ρ ∩ L) =
    (volume.restrict (Icc 0 1)) (Metric.ball z ρ)
  rw [show Metric.ball z ρ ∩ L = Metric.ball z ρ \ Lᶜ by ext y; simp,
    measure_sdiff_null hnull_restrict]

private lemma sigma_equiv_tendsto_fst {P : ℕ → Prop} {B : ℕ → ℕ} {Q : ℕ → ℕ → Prop}
    (e : (Σ k : {k : ℕ // P k}, {a : ℕ // a < B k.val ∧ Q k.val a}) ≃ ℕ) :
    Tendsto (fun i : ℕ ↦ (e.symm i).1.val) Filter.atTop Filter.atTop := by
  classical
  rw [tendsto_atTop_atTop]; intro K
  let F : Finset (Σ k : {k : ℕ // P k}, {a : ℕ // a < B k.val ∧ Q k.val a}) :=
    Finset.sigma ((Finset.range (K + 1)).subtype _) fun k ↦ (Finset.range (B k.val)).subtype _
  refine ⟨(F.image e).sup id + 1, fun i hi ↦ ?_⟩; by_contra! hlt
  have hmemF : e.symm i ∈ F := Finset.mem_sigma.mpr
    ⟨Finset.mem_subtype.mpr (Finset.mem_range.mpr (by omega)),
     Finset.mem_subtype.mpr (Finset.mem_range.mpr (e.symm i).2.property.1)⟩
  have hle := Finset.le_sup (f := id) (Finset.mem_image.mpr ⟨e.symm i, hmemF, e.apply_symm_apply i⟩)
  dsimp only [id_eq] at hle; omega

private lemma int_bounds_of_ball_Ioo {y : ℝ} {p : ℤ} {q : ℕ}
    (hq : (0 : ℝ) < q) (hlt : |y - (p : ℝ) / q| < min y (1 - y)) : 0 < p ∧ p < (q : ℤ) := by
  have hlt' : |(p : ℝ) / q - y| < min y (1 - y) := (abs_sub_comm ((p : ℝ) / q) y).trans_lt hlt
  rcases abs_lt.mp hlt' with ⟨_, _⟩
  have hy0 : 0 < (p : ℝ) / q := by linarith [min_le_left y (1 - y)]
  have hy1 : (p : ℝ) / q < 1 := by linarith [min_le_right y (1 - y)]
  refine ⟨by_contra fun hp0 ↦ hy0.not_ge (div_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast not_lt.mp hp0) hq.le),
    by_contra fun hqp ↦ hy1.not_ge ((one_le_div hq).mpr (by exact_mod_cast not_lt.mp hqp))⟩

/-- **Mass Transference Gauge Hausdorff Measure Divergence for `primeMulApproxSet`**: for every
$M \ge 1$, $c > 0$, and $\mu > 2$, the gauge Hausdorff measure for $t \mapsto t^{2/\mu}$ of
$\mathrm{primeMulApproxSet}(M, c, \mu) \cap [0, 1]$ equals $+\infty$. -/
theorem gaugeHausdorffMeasure_primeMulApproxSet_eq_top {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c)
    {μ : ℝ} (hμ : 2 < μ) :
    gaugeHausdorffMeasure (fun t : ℝ ↦ t ^ (2 / μ)) (primeMulApproxSet M c μ ∩ Icc 0 1) = ⊤ := by
  classical
  let s : ℝ := 2 / μ; have hs0 : 0 < s := div_pos two_pos (by linarith)
  have hs1 : s < 1 := (div_lt_one (by linarith)).mpr hμ
  let P := Σ p : {p : ℕ // p.Prime ∧ max M 2 < p},
    {a : ℕ // a < M * p.val ∧ Nat.Coprime a (M * p.val)}
  have hprime_set : ({p : ℕ | p.Prime ∧ max M 2 < p} : Set ℕ).Infinite :=
    (Nat.infinite_setOfPred_prime.sdiff (Set.finite_le_nat (max M 2))).mono
      (by intro p ⟨hp, hgt⟩; exact ⟨hp, Nat.lt_of_not_le hgt⟩)
  have hprime_inf : Infinite {p : ℕ // p.Prime ∧ max M 2 < p} := hprime_set.to_subtype
  have hP_inf : Infinite P := Infinite.of_injective (fun p : {p : ℕ // p.Prime ∧ max M 2 < p} ↦
    ⟨p, ⟨1, by have :=
        (le_max_right M 2).trans_lt p.property.2; nlinarith, Nat.coprime_one_left _⟩⟩)
    fun _ _ h ↦ congrArg Sigma.fst h
  let e : P ≃ ℕ := Classical.arbitrary (P ≃ ℕ)
  let p_of : ℕ → ℕ := fun i ↦ (e.symm i).1.val; let a_of : ℕ → ℕ := fun i ↦ (e.symm i).2.val
  have hMp_pos : ∀ i, 0 < M * p_of i := fun i ↦ by
    have : 2 < p_of i := (le_max_right M 2).trans_lt (e.symm i).1.property.2; nlinarith
  let x : ℕ → ℝ := fun i ↦ (a_of i : ℝ) / mpR M (p_of i)
  let r : ℕ → ℝ := fun i ↦ c / mpR M (p_of i) ^ μ
  have hp_tend : Tendsto p_of Filter.atTop Filter.atTop :=
    sigma_equiv_tendsto_fst (P := fun p ↦ p.Prime ∧ max M 2 < p) (B := fun p ↦ M * p)
      (Q := fun p a ↦ Nat.Coprime a (M * p)) e
  have hr_tend : Tendsto r Filter.atTop (𝓝 0) := by
    have ht := (((tendsto_rpow_neg_atTop (by linarith : 0 < μ)).comp
      tendsto_natCast_atTop_atTop).comp hp_tend).const_mul (c / (M : ℝ) ^ μ)
    rw [mul_zero] at ht; refine ht.congr' (Eventually.of_forall fun i ↦ ?_)
    dsimp only [r, mpR, Function.comp_def]
    rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg M) (Nat.cast_nonneg _),
      Real.rpow_neg (Nat.cast_nonneg _)]; ring
  let c₁ : ℝ := c ^ s; have hc₁_pos : 0 < c₁ := Real.rpow_pos_of_pos hc s
  have hrs_eq : ∀ i, r i ^ s = c₁ / mpR M (p_of i) ^ (2 : ℝ) := fun i ↦ by
    have hMpR : 0 < mpR M (p_of i) := Nat.cast_pos.mpr (hMp_pos i)
    dsimp only [r, c₁, s]; rw [Real.div_rpow hc.le (Real.rpow_nonneg hMpR.le _), ← Real.rpow_mul
      hMpR.le]; congr 2; field_simp [(by linarith : (0 : ℝ) < μ).ne']
  have hsub_lim : Ioo (0 : ℝ) 1 ∩ primeMulApproxSet M c₁ 2 ⊆
      Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ s)) Filter.atTop := by
    rintro y ⟨hy_ioo, hy_pm⟩
    have hmin_pos : 0 < min y (1 - y) := lt_min hy_ioo.1 (sub_pos.mpr hy_ioo.2)
    have hp_small : ∀ᶠ p : ℕ in Filter.atTop, c₁ / mpR M p ^ 2 < min y (1 - y) := by
      have ht := ((tendsto_rpow_neg_atTop two_pos).comp tendsto_natCast_atTop_atTop).const_mul
        (c₁ / (M : ℝ) ^ 2)
      rw [mul_zero] at ht
      filter_upwards [ht.eventually (gt_mem_nhds hmin_pos), eventually_gt_atTop 0] with p hp _
      dsimp only [Function.comp_def] at hp; dsimp only [mpR]
      rw [Real.rpow_neg (Nat.cast_nonneg p), Real.rpow_two, ← div_eq_mul_inv, div_div,
        ← mul_pow, ← Nat.cast_mul] at hp; exact hp
    rw [mem_primeMulApproxSet] at hy_pm; rw [mem_limsup_iff_frequently_mem, frequently_atTop]
    intro N; let Mp : ℕ := (Finset.range N).sup p_of + 1
    obtain ⟨p, ⟨⟨hp, hp_gt_p, a, ha_cop_z, ha_lt⟩, hp_sm⟩, hp_ge⟩ :=
      ((hy_pm.and_eventually hp_small).and_eventually (eventually_ge_atTop Mp)).exists
    have hMpR_pos : 0 < mpR M p := by
      have : 2 < p := (le_max_right M 2).trans_lt hp_gt_p; exact_mod_cast (by nlinarith : 0 < M * p)
    have ha_bounds := int_bounds_of_ball_Ioo hMpR_pos
      ((by simpa [Real.rpow_two] using ha_lt : |y - (a : ℝ) / mpR M p| < c₁ / mpR M p ^ 2).trans
        hp_sm)
    let i : ℕ := e ⟨⟨p, hp, hp_gt_p⟩, ⟨a.toNat, Int.toNat_lt ha_bounds.1.le |>.mpr ha_bounds.2,
      by rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg ha_bounds.1.le]; exact ha_cop_z⟩⟩
    have hp_eq : p_of i = p := by dsimp only [p_of, i]; rw [e.symm_apply_apply]
    have hi_ge : N ≤ i := by
      by_contra! hi_lt; have hle := Finset.le_sup (f := p_of) (Finset.mem_range.mpr hi_lt); omega
    refine ⟨i, hi_ge, ?_⟩; rw [Metric.mem_ball, Real.dist_eq, hrs_eq]
    have hx_eq : x i = (a : ℝ) / mpR M p := by
      dsimp only [x, a_of, p_of, i]; rw [e.symm_apply_apply]
      congr 1; exact_mod_cast Int.toNat_of_nonneg ha_bounds.1.le
    rw [hx_eq, hp_eq]; exact ha_lt
  have htop_gauge := gaugeHausdorffMeasure_rpow_eq_top_of_ae_full hs0 hs1
    (fun i ↦ ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr (hMp_pos i)).le,
      (div_le_one (Nat.cast_pos.mpr (hMp_pos i))).mpr (Nat.cast_le.mpr (e.symm i).2.property.1.le)⟩)
    (fun i ↦ div_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hMp_pos i)) μ))
    hr_tend (ae_iff.mp (ae_mem_primeMulApproxSet_two hM hc₁_pos)) hsub_lim
  have hsub_target : Metric.ball (0 : ℝ) 2 ∩ Icc (0 : ℝ) 1 ∩
      Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop ⊆
      primeMulApproxSet M c μ ∩ Icc 0 1 := by
    rintro y ⟨⟨_, ht_icc⟩, hy_lim⟩; refine ⟨?_, ht_icc⟩
    rw [mem_limsup_iff_frequently_mem] at hy_lim; rw [mem_primeMulApproxSet, frequently_atTop]
    intro N
    obtain ⟨i, hi_mem, hi_ge⟩ := (hy_lim.and_eventually (hp_tend.eventually_ge_atTop N)).exists
    exact ⟨p_of i, hi_ge, (e.symm i).1.property.1, (e.symm i).1.property.2, (a_of i : ℤ),
      Nat.isCoprime_iff_coprime.mpr (e.symm i).2.property.2,
      by simpa [x, r, Real.dist_eq] using Metric.mem_ball.mp hi_mem⟩
  exact eq_top_iff.mpr (htop_gauge.ge.trans (measure_mono hsub_target))

/-- `μH[2 / μ]` formulation of `TauCeti.gaugeHausdorffMeasure_primeMulApproxSet_eq_top` for
$\mu > 2$. -/
theorem hausdorffMeasure_primeMulApproxSet_eq_top {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c)
    {μ : ℝ} (hμ : 2 < μ) :
    μH[2 / μ] (primeMulApproxSet M c μ ∩ Icc 0 1) = ⊤ := by
  rw [← MeasureTheory.gaugeHausdorffMeasure_rpow (div_pos two_pos (by linarith))]
  exact gaugeHausdorffMeasure_primeMulApproxSet_eq_top hM hc hμ

/-- **standard Lean axioms Hausdorff dimension lower bound for `primeMulApproxSet`**: for every
$M \ge 1$,
$c > 0$, and $\mu \ge 2$,
$\dim_{\mathrm{H}}(\mathrm{primeMulApproxSet}(M, c, \mu) \cap [0, 1]) \ge 2 / \mu$. -/
theorem dimH_primeMulApproxSet_ge {M : ℕ} (hM : 1 ≤ M) {c : ℝ} (hc : 0 < c)
    {μ : ℝ} (hμ : 2 ≤ μ) :
    ENNReal.ofReal (2 / μ) ≤ dimH (primeMulApproxSet M c μ ∩ Icc 0 1) := by
  rcases hμ.eq_or_lt with rfl | hμ_gt
  · have hvol1 : μH[(1 : ℝ≥0)] (primeMulApproxSet M c 2 ∩ Icc 0 1) = 1 := by
      change μH[(1 : ℝ)] (primeMulApproxSet M c 2 ∩ Icc 0 1) = 1
      rw [hausdorffMeasure_real]; exact volume_primeMulApproxSet_inter_Icc_eq_one hM hc
    have hne0 : μH[(1 : ℝ≥0)] (primeMulApproxSet M c 2 ∩ Icc 0 1) ≠ 0 := by
      rw [hvol1]; exact one_ne_zero
    simpa using le_dimH_of_hausdorffMeasure_ne_zero hne0
  · rw [ENNReal.ofReal_eq_coe_nnreal (div_pos two_pos (by linarith)).le]
    exact le_dimH_of_hausdorffMeasure_eq_top (hausdorffMeasure_primeMulApproxSet_eq_top hM hc hμ_gt)

end PrimeMulDuffinSchaeffer

/-! ### Dense-Scale Coprime Sieve and Mass Transference -/

section DenseScaleSieve

private lemma exists_pos_rpow_le_totient {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → c * (n : ℝ) ^ (1 - δ) ≤ (Nat.totient n : ℝ) := by
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp
    (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).eventually
      (Filter.eventually_ge_atTop (2 : ℝ)))
  refine ⟨(1 / 2 : ℝ) ^ B, by positivity, fun n hn ↦ ?_⟩
  have hn0 : n ≠ 0 := by omega
  have htotR : (Nat.totient n : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    simpa using congrArg ((↑) : ℚ → ℝ) (Nat.totient_eq_mul_prod_factors n)
  have hsmall : (1 / 2 : ℝ) ^ B ≤ ∏ p ∈ n.primeFactors, (if p < B then (1 / 2 : ℝ) else 1) := by
    rw [← Finset.prod_filter, Finset.prod_const]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) ((Finset.card_le_card
      fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans_eq (Finset.card_range B))
  have hfactor : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ (-δ * (n.factorization p : ℝ)))) =
      (n : ℝ) ^ (-δ) := by
    have h1 : ∀ p ∈ n.primeFactors, (p : ℝ) ^ (-δ * (n.factorization p : ℝ)) =
        ((p ^ n.factorization p : ℕ) : ℝ) ^ (-δ) := fun p _ ↦ by
      rw [Nat.cast_pow, ← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (Nat.cast_nonneg p)]; ring_nf
    have hnp : (∏ p ∈ n.primeFactors, ((p ^ n.factorization p : ℕ) : ℝ)) = (n : ℝ) := by
      exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn0).symm
    rw [Finset.prod_congr rfl h1, Real.finsetProd_rpow _ _ (fun _ _ ↦ Nat.cast_nonneg _), hnp]
  have hterm : ∀ p ∈ n.primeFactors, (if p < B then (1 / 2 : ℝ) else 1) *
      (p : ℝ) ^ (-δ * (n.factorization p : ℝ)) ≤ 1 - (p : ℝ)⁻¹ := fun p hp ↦ by
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp_prime.two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 / 2 := inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hk1 : (1 : ℝ) ≤ n.factorization p := by
      exact_mod_cast hp_prime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hrpow : (p : ℝ) ^ (-δ * (n.factorization p : ℝ)) ≤ (p : ℝ) ^ (-δ) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
    split_ifs with hlt
    · have := mul_le_mul_of_nonneg_left (hrpow.trans
        (Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      linarith
    · have hpB := hB p (not_lt.mp hlt); dsimp only [Function.comp_def] at hpB
      have hle2 : (p : ℝ) ^ (-δ) ≤ 1 / 2 := by
        rw [Real.rpow_neg (by linarith)]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      rw [one_mul]; linarith
  have hprod_ge : (1 / 2 : ℝ) ^ B * (n : ℝ) ^ (-δ) ≤ ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) :=
    (mul_le_mul_of_nonneg_right hsmall (Finset.prod_nonneg fun _ _ ↦
      Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans' (by rw [hfactor]) |>.trans
      (Finset.prod_mul_distrib.symm.le.trans (Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) hterm))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [htotR, show (1 / 2 : ℝ) ^ B * (n : ℝ) ^ (1 - δ) =
      (n : ℝ) * ((1 / 2 : ℝ) ^ B * (n : ℝ) ^ (-δ)) by
    rw [Real.rpow_sub hn_pos, Real.rpow_one, Real.rpow_neg hn_pos.le]; ring]
  exact mul_le_mul_of_nonneg_left hprod_ge hn_pos.le

private lemma sum_moebius_div_eq_totient_div {q : ℕ} (hq : 1 ≤ q) :
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) =
      (Nat.totient q : ℝ) / (q : ℝ) := by
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq (R := ℝ)).mp
    (fun n _ ↦ by simpa only [Nat.cast_sum] using congrArg ((↑) : ℕ → ℝ) (Nat.sum_totient n)) q hq
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hanti : ∑ x ∈ q.divisorsAntidiagonal, (ArithmeticFunction.moebius x.1 : ℝ) *
      ((x.2 : ℝ) / (q : ℝ)) = (Nat.totient q : ℝ) / (q : ℝ) := by
    rw [← hinv, Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [← hanti, ← Nat.sum_divisorsAntidiagonal
    (f := fun d _ ↦ (ArithmeticFunction.moebius d : ℝ) / (d : ℝ))]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hmul : (x.1 : ℝ) * (x.2 : ℝ) = (q : ℝ) := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hx).1
  have hx1 : (x.1 : ℝ) ≠ 0 := fun h0 ↦ hqR.ne' (by simpa [h0] using hmul.symm)
  have hx2 : (x.2 : ℝ) ≠ 0 := fun h0 ↦ hqR.ne' (by simpa [h0] using hmul.symm)
  rw [← hmul]; field_simp [hx1, hx2]

private lemma card_Ioc_dvd_eq (a₀ b₀ : ℤ) {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.Ioc a₀ b₀).filter (fun p : ℤ ↦ (d : ℤ) ∣ p)).card =
      (b₀ / (d : ℤ) - a₀ / (d : ℤ)).toNat := by
  have hdZ : (0 : ℤ) < d := by exact_mod_cast hd
  rw [← Int.card_Ioc]; refine Finset.card_bij (fun p _ ↦ p / (d : ℤ)) ?_ ?_ ?_
  · intro p hp; rw [Finset.mem_filter, Finset.mem_Ioc] at hp; rw [Finset.mem_Ioc]
    obtain ⟨k, rfl⟩ := hp.2; rw [Int.mul_ediv_cancel_left k hdZ.ne']
    exact ⟨by_contra fun h ↦ hp.1.1.not_ge (mul_comm k (d : ℤ) ▸
      (Int.le_ediv_iff_mul_le hdZ).mp (not_lt.mp h)),
      (Int.le_ediv_iff_mul_le hdZ).mpr (by linarith [hp.1.2])⟩
  · intro p₁ hp₁ p₂ hp₂ heq; rw [Finset.mem_filter] at hp₁ hp₂
    obtain ⟨k₁, rfl⟩ := hp₁.2; obtain ⟨k₂, rfl⟩ := hp₂.2
    simp only [Int.mul_ediv_cancel_left _ hdZ.ne'] at heq; rw [heq]
  · intro k hk; rw [Finset.mem_Ioc] at hk
    refine ⟨(d : ℤ) * k, Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr
      ⟨by_contra fun h ↦ hk.1.not_ge ((Int.le_ediv_iff_mul_le hdZ).mpr (by linarith [not_lt.mp h])),
       by rw [mul_comm]; exact (Int.le_ediv_iff_mul_le hdZ).mp hk.2⟩,
      dvd_mul_right _ _⟩, Int.mul_ediv_cancel_left k hdZ.ne'⟩

private lemma int_ediv_real_bounds (a : ℤ) {d : ℕ} (hd : 1 ≤ d) :
    (a : ℝ) / d - 1 < ((a / (d : ℤ) : ℤ) : ℝ) ∧ ((a / (d : ℤ) : ℤ) : ℝ) ≤ (a : ℝ) / d := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hdZ : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have h1 : ((a / (d : ℤ) : ℤ) : ℝ) * d ≤ a := by
    simpa using Int.cast_le (R := ℝ).mpr (Int.ediv_mul_le a hdZ.ne')
  have h2 : (a : ℝ) < (((a / (d : ℤ) : ℤ) : ℝ) + 1) * d := by
    simpa [Int.cast_add, Int.cast_one] using
      Int.cast_lt (R := ℝ).mpr (Int.lt_ediv_add_one_mul_self a hdZ)
  exact ⟨sub_lt_iff_lt_add.mpr ((div_lt_iff₀ hdR).mpr (by linarith)), (le_div_iff₀ hdR).mpr h1⟩

/-- **Unconditional standard Lean axioms Dense-Scale Coprime Sieve**: for every strictly
increasing
sequence $Q : \mathbb{N} \to \mathbb{N}$ with $Q(0) \ge 1$, every $c > 0$, every $\mu < 1$, and
every $t \in \mathbb{R}$, for all sufficiently large $k$ there exists $p \in \mathbb{Z}$ coprime
to $Q(k)$ with $|t - p/Q(k)| < c / Q(k)^\mu$. -/
theorem eventually_exists_coprime_subseq_of_lt_one {Q : ℕ → ℕ} (hQ : StrictMono Q)
    (hQ0 : 1 ≤ Q 0) {c : ℝ} (hc : 0 < c) {μ : ℝ} (hμ : μ < 1) (t : ℝ) :
    ∀ᶠ k : ℕ in Filter.atTop, ∃ p : ℤ, IsCoprime p (Q k : ℤ) ∧
      |t - (p : ℝ) / (Q k : ℝ)| < c / (Q k : ℝ) ^ μ := by
  let δ : ℝ := (1 - μ) / 3; have hδ : 0 < δ := div_pos (sub_pos.mpr hμ) (by norm_num)
  obtain ⟨c_tot, hc_tot, htot_lb⟩ := exists_pos_rpow_le_totient hδ
  obtain ⟨C_div, hC_div, hdiv_ub⟩ := TauCeti.exists_pos_card_divisors_le_rpow hδ
  have hpow1 : ∀ᶠ k in Filter.atTop, 2 ≤ c * (Q k : ℝ) ^ (1 - μ) := by
    have ht := ((tendsto_const_mul_atTop_of_pos hc).mpr (((tendsto_rpow_atTop
      (by linarith : 0 < 1 - μ)).comp tendsto_natCast_atTop_atTop).comp
        hQ.tendsto_atTop)).eventually (eventually_ge_atTop 2)
    filter_upwards [ht] with k hk; simpa only [Function.comp_def] using hk
  have hpow2 : ∀ᶠ k in Filter.atTop, C_div < (c / 2) * c_tot * (Q k : ℝ) ^ δ := by
    have ht := ((tendsto_const_mul_atTop_of_pos (by positivity : 0 < (c / 2) * c_tot)).mpr
      (((tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop).comp hQ.tendsto_atTop)).eventually
      (eventually_ge_atTop (C_div + 1))
    filter_upwards [ht] with k hk
    exact lt_of_lt_of_le (lt_add_one C_div) (by simpa only [Function.comp_def] using hk)
  filter_upwards [hpow1, hpow2] with k hk1 hk2
  let q : ℕ := Q k; have hq : 1 ≤ q := hQ0.trans (hQ.monotone (Nat.zero_le k))
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let L : ℝ := (c / 2) * (q : ℝ) ^ (1 - μ); have hL1 : 1 ≤ L := by dsimp only [L]; linarith
  let a₀ : ℤ := ⌊(q : ℝ) * t - L⌋; let b₀ : ℤ := ⌊(q : ℝ) * t + L⌋
  have hab : a₀ ≤ b₀ := Int.floor_mono (by linarith)
  let I : Finset ℤ := Finset.Ioc a₀ b₀
  let Ncop : ℕ := (I.filter (fun p : ℤ ↦ IsCoprime p (q : ℤ))).card
  have hNcop_eq : (Ncop : ℝ) = ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) *
      (((b₀ / (d : ℤ) : ℤ) : ℝ) - ((a₀ / (d : ℤ) : ℤ) : ℝ)) := by
    have hcop_sum : ∀ p : ℤ, (if IsCoprime p (q : ℤ) then (1 : ℝ) else 0) =
        ∑ d ∈ q.divisors, if (d : ℤ) ∣ p then (ArithmeticFunction.moebius d : ℝ) else 0 := by
      intro p; let g : ℕ := p.natAbs.gcd q; have hq0 : q ≠ 0 := by omega
      have hg0 : g ≠ 0 := Nat.ne_of_gt (Nat.gcd_pos_of_pos_right p.natAbs hq)
      have hfilt : (∑ d ∈ q.divisors, if (d : ℤ) ∣ p then (ArithmeticFunction.moebius d : ℝ) else 0)
          = ∑ d ∈ g.divisors, (ArithmeticFunction.moebius d : ℝ) := by
        rw [← Finset.sum_filter]; refine Finset.sum_congr (Finset.ext fun d ↦ ?_) fun _ _ ↦ rfl
        simp only [Finset.mem_filter, Nat.mem_divisors, hq0, hg0, ne_eq, not_false_eq_true,
          and_true, Int.natCast_dvd]
        exact ⟨fun ⟨hdq, hdp⟩ ↦ Nat.dvd_gcd hdp hdq, fun hdg ↦
          ⟨hdg.trans (Nat.gcd_dvd_right _ _), hdg.trans (Nat.gcd_dvd_left _ _)⟩⟩
      have h1 : ((ArithmeticFunction.moebius * ArithmeticFunction.zeta :
          ArithmeticFunction ℤ) g : ℝ) = ((1 : ArithmeticFunction ℤ) g : ℝ) := by
        rw [ArithmeticFunction.moebius_mul_coe_zeta]
      simp only [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply, Int.cast_ite,
        Int.cast_one, Int.cast_zero, Int.cast_sum] at h1
      rw [show (if IsCoprime p (q : ℤ) then (1 : ℝ) else 0) = if g = 1 then 1 else 0 by
        simp [Int.isCoprime_iff_gcd_eq_one, Int.gcd_def, g], hfilt, h1]
    rw [show (Ncop : ℝ) = ∑ p ∈ I, if IsCoprime p (q : ℤ) then (1 : ℝ) else 0 by
      dsimp only [Ncop]; rw [Finset.card_filter, Nat.cast_sum]; simp]
    simp_rw [hcop_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm, card_Ioc_dvd_eq a₀ b₀ hd1,
      ← Int.cast_natCast, Int.toNat_of_nonneg (sub_nonneg.mpr (Int.ediv_le_ediv
        (by exact_mod_cast hd1) hab)), Int.cast_sub]
  let X : ℝ := (b₀ : ℝ) - (a₀ : ℝ)
  have hX_lb : L ≤ X := by
    have := Int.sub_one_lt_floor ((q : ℝ) * t + L); have := Int.floor_le ((q : ℝ) * t - L)
    dsimp only [X]; linarith
  have hdiff_le : |X * ((Nat.totient q : ℝ) / (q : ℝ)) - (Ncop : ℝ)| ≤ (q.divisors.card : ℝ) := by
    rw [show X * ((Nat.totient q : ℝ) / (q : ℝ)) =
        ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) * (X / d) by
      rw [← sum_moebius_div_eq_totient_div hq, Finset.mul_sum]; exact Finset.sum_congr rfl
        fun _ _ ↦ by ring, hNcop_eq, ← Finset.sum_sub_distrib]
    simp_rw [← mul_sub]; refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun d hd ↦
      ?_).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul, mul_one]))
    have hd1 := Nat.pos_of_mem_divisors hd
    have hb := int_ediv_real_bounds b₀ hd1; have ha := int_ediv_real_bounds a₀ hd1
    have herr : |(((b₀ / (d : ℤ) : ℤ) : ℝ) - ((a₀ / (d : ℤ) : ℤ) : ℝ)) - X / d| ≤ 1 := by
      rw [show X / d = (b₀ : ℝ) / d - (a₀ : ℝ) / d by dsimp only [X]; ring, abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_sub_comm]
    exact (mul_le_mul (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one) herr (abs_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hNcop_pos : 0 < (Ncop : ℝ) := by
    have h1 : c_tot * (q : ℝ) ^ (-δ) ≤ (Nat.totient q : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hqR, show c_tot * (q : ℝ) ^ (-δ) * q = c_tot * (q : ℝ) ^ (1 - δ) by
        rw [Real.rpow_sub hqR, Real.rpow_one, Real.rpow_neg hqR.le]; ring]
      exact htot_lb q hq
    have h2 : (c / 2) * c_tot * (q : ℝ) ^ (2 * δ) ≤ X * ((Nat.totient q : ℝ) / (q : ℝ)) := by
      rw [show (c / 2) * c_tot * (q : ℝ) ^ (2 * δ) = L * (c_tot * (q : ℝ) ^ (-δ)) by
        dsimp only [L]; rw [show (2 * δ : ℝ) = (1 - μ) + (-δ) by dsimp only [δ]; ring,
          Real.rpow_add hqR]; ring]
      exact mul_le_mul hX_lb h1 (by positivity) (by linarith)
    have h3 : (q.divisors.card : ℝ) < (c / 2) * c_tot * (q : ℝ) ^ (2 * δ) :=
      calc (q.divisors.card : ℝ) ≤ C_div * (q : ℝ) ^ δ := hdiv_ub q
        _ < ((c / 2) * c_tot * (q : ℝ) ^ δ) * (q : ℝ) ^ δ :=
            mul_lt_mul_of_pos_right hk2 (Real.rpow_pos_of_pos hqR δ)
        _ = (c / 2) * c_tot * (q : ℝ) ^ (2 * δ) := by
            rw [mul_assoc, ← Real.rpow_add hqR, show δ + δ = 2 * δ by ring]
    linarith [(abs_le.mp hdiff_le).2, h3.trans_le h2]
  obtain ⟨p, hp_mem⟩ := Finset.card_pos.mp (by exact_mod_cast hNcop_pos : 0 < Ncop)
  rw [Finset.mem_filter, Finset.mem_Ioc] at hp_mem; refine ⟨p, hp_mem.2, ?_⟩
  have hfl : (q : ℝ) * t - L < (a₀ : ℝ) + 1 := Int.lt_floor_add_one _
  have hp1 : (a₀ : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast hp_mem.1.1
  have hupp : (p : ℝ) ≤ (q : ℝ) * t + L := (by exact_mod_cast hp_mem.1.2 : (p : ℝ) ≤ b₀).trans
    (Int.floor_le _)
  have habs_p : |(q : ℝ) * t - (p : ℝ)| ≤ L := abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_natCast_mul_sub_intCast hq] at habs_p
  have hL_div : L / (q : ℝ) = (c / 2) / (q : ℝ) ^ μ := by
    dsimp only [L]; rw [mul_div_assoc, Real.rpow_sub hqR, Real.rpow_one]
    field_simp [hqR.ne', (Real.rpow_pos_of_pos hqR μ).ne']
  exact (hL_div ▸ (le_div_iff₀' hqR).mpr habs_p).trans_lt
    (div_lt_div_of_pos_right (by linarith) (Real.rpow_pos_of_pos hqR μ))

/-- **Full Lebesgue measure on $[0, 1]$ for dense-scale coprime subsequence approximation**:
for any strictly increasing $Q : \mathbb{N} \to \mathbb{N}$ with $Q(0) \ge 1$, $c > 0$, and
$\mu < 1$, the $\limsup$ set has Lebesgue measure $1$ on $[0, 1]$. -/
theorem volume_limsup_coprime_subseq_eq_one_of_lt_one {Q : ℕ → ℕ} (hQ : StrictMono Q)
    (hQ0 : 1 ≤ Q 0) {c : ℝ} (hc : 0 < c) {μ : ℝ} (hμ : μ < 1) :
    volume {t : ℝ | t ∈ Icc 0 1 ∧ ∃ᶠ k : ℕ in Filter.atTop,
      ∃ p : ℤ, IsCoprime p (Q k : ℤ) ∧
        |t - (p : ℝ) / (Q k : ℝ)| < c / (Q k : ℝ) ^ μ} = 1 := by
  have heq : {t : ℝ | t ∈ Icc 0 1 ∧ ∃ᶠ k : ℕ in Filter.atTop, ∃ p : ℤ, IsCoprime p (Q k : ℤ) ∧
      |t - (p : ℝ) / (Q k : ℝ)| < c / (Q k : ℝ) ^ μ} = Icc 0 1 := by
    ext t; simp only [Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro _; exact (eventually_exists_coprime_subseq_of_lt_one hQ hQ0 hc hμ t).frequently
  rw [heq, Real.volume_Icc]; norm_num

/-- **Dense-Scale Subsequence Hausdorff Measure Divergence**: for any strictly increasing
$Q : \mathbb{N} \to \mathbb{N}$ with $Q(0) \ge 1$, $c > 0$, $\mu > 0$, and $s \in (0, 1)$
satisfying $\mu s < 1$, the $s$-dimensional Hausdorff measure of the dense-scale coprime $\limsup$
set on $[0, 1]$ equals $+\infty$. -/
theorem hausdorffMeasure_limsup_coprime_subseq_eq_top_of_mul_lt_one {Q : ℕ → ℕ}
    (hQ : StrictMono Q) (hQ0 : 1 ≤ Q 0) {c : ℝ} (hc : 0 < c) {μ s : ℝ} (hμ : 0 < μ)
    (hs0 : 0 < s) (hs1 : s < 1) (hms : μ * s < 1) :
    μH[s] {t : ℝ | t ∈ Icc 0 1 ∧ ∃ᶠ k : ℕ in Filter.atTop,
      ∃ p : ℤ, IsCoprime p (Q k : ℤ) ∧
        |t - (p : ℝ) / (Q k : ℝ)| < c / (Q k : ℝ) ^ μ} = ⊤ := by
  classical
  let P := Σ k : {k : ℕ // True}, {p : ℕ // p < Q k.val + 1 ∧ Nat.Coprime p (Q k.val)}
  have hP_inf : Infinite P := Infinite.of_injective
    (fun k : ℕ ↦ (⟨⟨k, trivial⟩, ⟨1, Nat.lt_succ_of_le (hQ0.trans (hQ.monotone (Nat.zero_le k))),
      Nat.coprime_one_left _⟩⟩ : P)) fun _ _ h ↦ congrArg (fun x ↦ x.1.val) h
  let e : P ≃ ℕ := Classical.arbitrary (P ≃ ℕ)
  let k_of : ℕ → ℕ := fun i ↦ (e.symm i).1.val; let p_of : ℕ → ℕ := fun i ↦ (e.symm i).2.val
  have hQk : ∀ k, 0 < Q k := fun k ↦ Nat.lt_of_lt_of_le Nat.zero_lt_one
    (hQ0.trans (hQ.monotone (Nat.zero_le k)))
  let x : ℕ → ℝ := fun i ↦ (p_of i : ℝ) / (Q (k_of i) : ℝ)
  let r : ℕ → ℝ := fun i ↦ c / (Q (k_of i) : ℝ) ^ μ
  have hk_tend : Tendsto k_of Filter.atTop Filter.atTop :=
    sigma_equiv_tendsto_fst (P := fun _ ↦ True) (B := fun k ↦ Q k + 1)
      (Q := fun k p ↦ Nat.Coprime p (Q k)) e
  have hr_tend : Tendsto r Filter.atTop (𝓝 0) := by
    have ht := (((tendsto_rpow_neg_atTop hμ).comp tendsto_natCast_atTop_atTop).comp
      (hQ.tendsto_atTop.comp hk_tend)).const_mul c
    rw [mul_zero] at ht; refine ht.congr' (Eventually.of_forall fun i ↦ ?_)
    dsimp only [r, Function.comp_def]; rw [Real.rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv]
  let c' : ℝ := c ^ s; have hc' : 0 < c' := Real.rpow_pos_of_pos hc s
  have hrs_eq : ∀ i, r i ^ s = c' / (Q (k_of i) : ℝ) ^ (μ * s) := fun i ↦ by
    have hqR : (0 : ℝ) < Q (k_of i) := Nat.cast_pos.mpr (hQk _)
    dsimp only [r, c']; rw [Real.div_rpow hc.le (Real.rpow_nonneg hqR.le _), ← Real.rpow_mul hqR.le]
  have hsub_lim : Ioo (0 : ℝ) 1 ∩ Set.univ ⊆
      Filter.limsup (fun i ↦ Metric.ball (x i) (r i ^ s)) Filter.atTop := by
    rintro y ⟨hy_ioo, _⟩
    have hmin_pos : 0 < min y (1 - y) := lt_min hy_ioo.1 (sub_pos.mpr hy_ioo.2)
    have hq_small : ∀ᶠ k in Filter.atTop, c' / (Q k : ℝ) ^ (μ * s) < min y (1 - y) := by
      have ht := (((tendsto_rpow_neg_atTop (mul_pos hμ hs0)).comp
        tendsto_natCast_atTop_atTop).comp hQ.tendsto_atTop).const_mul c'
      rw [mul_zero] at ht; filter_upwards [ht.eventually (gt_mem_nhds hmin_pos)] with k hk
      dsimp only [Function.comp_def] at hk
      rw [Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv] at hk; exact hk
    rw [mem_limsup_iff_frequently_mem, frequently_atTop]; intro N
    obtain ⟨k, ⟨⟨p, hp_cop, hp_lt⟩, hq_sm⟩, hk_ge⟩ :=
      (((eventually_exists_coprime_subseq_of_lt_one hQ hQ0 hc' hms y).and hq_small).and
        (eventually_ge_atTop ((Finset.range N).sup k_of + 1))).exists
    have hp_b := int_bounds_of_ball_Ioo (Nat.cast_pos.mpr (hQk k)) (hp_lt.trans hq_sm)
    let i : ℕ := e ⟨⟨k, trivial⟩, ⟨p.toNat, Nat.lt_succ_of_le (Int.toNat_le.mpr hp_b.2.le),
      by rw [← Nat.isCoprime_iff_coprime, Int.toNat_of_nonneg hp_b.1.le]; exact hp_cop⟩⟩
    have hk_eq : k_of i = k := by dsimp only [k_of, i]; rw [e.symm_apply_apply]
    have hi_ge : N ≤ i := by
      by_contra! hi_lt; have := Finset.le_sup (f := k_of) (Finset.mem_range.mpr hi_lt); omega
    refine ⟨i, hi_ge, ?_⟩; rw [Metric.mem_ball, Real.dist_eq, hrs_eq]
    have hx_eq : x i = (p : ℝ) / (Q k : ℝ) := by
      dsimp only [x, p_of, k_of, i]; rw [e.symm_apply_apply]
      congr 1; exact_mod_cast Int.toNat_of_nonneg hp_b.1.le
    rw [hx_eq, hk_eq]; exact hp_lt
  have htop_gauge := gaugeHausdorffMeasure_rpow_eq_top_of_ae_full hs0 hs1
    (fun i ↦ ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_pos.mpr (hQk _)).le,
      (div_le_one (Nat.cast_pos.mpr (hQk _))).mpr
        (Nat.cast_le.mpr (Nat.lt_succ_iff.mp (e.symm i).2.property.1))⟩)
    (fun i ↦ div_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (hQk _)) μ))
    hr_tend (by simp) hsub_lim
  have hsub_target : Metric.ball (0 : ℝ) 2 ∩ Icc (0 : ℝ) 1 ∩
      Filter.limsup (fun i ↦ Metric.ball (x i) (r i)) Filter.atTop ⊆
      {t : ℝ | t ∈ Icc 0 1 ∧ ∃ᶠ k : ℕ in Filter.atTop, ∃ p : ℤ, IsCoprime p (Q k : ℤ) ∧
        |t - (p : ℝ) / (Q k : ℝ)| < c / (Q k : ℝ) ^ μ} := by
    rintro t ⟨⟨_, ht_icc⟩, ht_lim⟩; refine ⟨ht_icc, ?_⟩
    rw [mem_limsup_iff_frequently_mem] at ht_lim; rw [frequently_atTop]; intro K
    obtain ⟨i, hi_mem, hi_ge⟩ := (ht_lim.and_eventually (hk_tend.eventually_ge_atTop K)).exists
    exact ⟨k_of i, hi_ge, (p_of i : ℤ), Nat.isCoprime_iff_coprime.mpr (e.symm i).2.property.2,
      by simpa [x, r, Real.dist_eq] using Metric.mem_ball.mp hi_mem⟩
  rw [← MeasureTheory.gaugeHausdorffMeasure_rpow hs0]
  exact eq_top_iff.mpr (htop_gauge.ge.trans (measure_mono hsub_target))

/-- **Dense-Scale Subsequence Hausdorff Dimension Lower Bound**: for any strictly increasing
$Q : \mathbb{N} \to \mathbb{N}$ with $Q(0) \ge 1$, $c > 0$, and $\mu \ge 1$,
$\dim_{\mathrm{H}}\{t \in [0, 1] : \exists^\infty k,\ \exists p \in \mathbb{Z},\
\gcd(|p|, Q(k)) = 1 \land |t - p/Q(k)| < c / Q(k)^\mu\} \ge 1 / \mu$. -/
theorem dimH_limsup_coprime_subseq_ge_of_le {Q : ℕ → ℕ} (hQ : StrictMono Q)
    (hQ0 : 1 ≤ Q 0) {c : ℝ} (hc : 0 < c) {μ : ℝ} (hμ : 1 ≤ μ) :
    ENNReal.ofReal (1 / μ) ≤ dimH {t : ℝ | t ∈ Icc 0 1 ∧ ∃ᶠ k : ℕ in Filter.atTop,
      ∃ p : ℤ, IsCoprime p (Q k : ℤ) ∧ |t - (p : ℝ) / (Q k : ℝ)| < c / (Q k : ℝ) ^ μ} := by
  set S := {t : ℝ | t ∈ Icc 0 1 ∧ ∃ᶠ k : ℕ in Filter.atTop, ∃ p : ℤ, IsCoprime p (Q k : ℤ) ∧
    |t - (p : ℝ) / (Q k : ℝ)| < c / (Q k : ℝ) ^ μ}
  have hμ_pos : 0 < μ := by linarith
  by_cases htop : dimH S = ⊤
  · rw [htop]; exact le_top
  · rw [ENNReal.ofReal_le_iff_le_toReal htop]; refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    rcases le_or_gt (1 / μ - ε) 0 with hy0 | hy0
    · linarith [ENNReal.toReal_nonneg (a := dimH S)]
    · have hy1 : 1 / μ - ε < 1 := (sub_lt_self _ hε).trans_le ((div_le_one hμ_pos).mpr hμ)
      have hms : μ * (1 / μ - ε) < 1 := by
        rw [mul_sub, mul_one_div_cancel hμ_pos.ne']; linarith [mul_pos hμ_pos hε]
      let u : ℝ≥0 := ⟨1 / μ - ε, hy0.le⟩
      have hle := ENNReal.toReal_mono htop (le_dimH_of_hausdorffMeasure_eq_top (d := u)
        (hausdorffMeasure_limsup_coprime_subseq_eq_top_of_mul_lt_one hQ hQ0 hc hμ_pos
          hy0 hy1 hms))
      rw [ENNReal.coe_toReal] at hle; change 1 / μ - ε ≤ _ at hle; linarith

end DenseScaleSieve

end TauCeti

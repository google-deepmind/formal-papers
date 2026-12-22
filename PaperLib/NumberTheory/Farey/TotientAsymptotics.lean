module

public import PaperLib.NumberTheory.Farey.Sequence
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

import PaperLib.NumberTheory.ArithmeticFunction.HyperbolaMethod
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.ZetaValues

/-!
# Farey Triangle Measure and Weighted Euler-Totient Asymptotics

This module formalizes the planar Farey triangle $\Omega = \{(a, b) \in (0, 1]^2 : a + b > 1\}$,
its normalized Lebesgue probability measure $m = 2\,\mathrm{vol}|_{\Omega}$ on $\mathbb{R}^2$
together with its axis-parallel box slice-integral formulas, Möbius divisor representations of
$\varphi(q)$ and $\varphi(q) / q$, quantitative Möbius-inversion error bounds for weighted and
unweighted Euler-totient sums over half-open denominator intervals $u Q < q \le v Q$, and
Mertens's Euler-totient and Farey cardinality asymptotics:

- **Farey triangle and normalized Lebesgue measure**: `MeasureTheory.fareyTriangle`,
  `MeasureTheory.measurableSet_fareyTriangle`,
  `MeasureTheory.volume_box_inter_fareyTriangle_toReal`,
  `MeasureTheory.volume_fareyTriangle_eq` ($\mathrm{vol}(\Omega) = 1 / 2$),
  `MeasureTheory.fareyTriangleMeasure`, `MeasureTheory.fareyTriangleMeasure_box_toReal`,
  `MeasureTheory.isProbabilityMeasure_fareyTriangleMeasure`, and
  `MeasureTheory.ProbabilityMeasure.fareyTriangle`, together with positive and negative witnesses
  `(1, 1) ∈ fareyTriangle` and `(1 / 2, 1 / 2) ∉ fareyTriangle`;
- **Möbius divisor identities and quadratic tail bound**: `Nat.sum_divisors_moebius_mul_div`,
  `Nat.sum_divisors_moebius_div_self`, and `ArithmeticFunction.abs_sum_Icc_moebius_div_sq_sub_le`
  proving $|\sum_{d=1}^N \mu(d)/d^2 - 6/\pi^2| \le 1/N$ for $N \ge 1$;
- **Weighted and unweighted totient interval asymptotics**: `Nat.filter_Icc_eq_Ioc_floor`,
  `Nat.abs_sum_totient_div_Ioc_sub_le`, and `Nat.abs_sum_totient_Ioc_sub_le` over
  `Finset.Ioc ⌊u * Q⌋₊ ⌊v * Q⌋₊` for $Q \ge 1$ and $0 \le u \le v \le 1$;
- **Mertens's totient and Farey cardinality asymptotics**: `Nat.tendsto_sum_totient_div_sq`,
  `Rat.tendsto_fareyCard_div_sq`, and `Rat.tendsto_card_fareyFinset_div_sq` establishing
  $\lim_{Q\to\infty} N(Q)/Q^2 = \lim_{Q\to\infty} |\mathcal{F}_Q|/Q^2 = 3/\pi^2$.

The normalized consecutive Farey denominator pair map $\varpi_Q$, empirical neighbor measures
$\rho_{Q,I}$ and $\overline{\rho}_{Q,I}$, and the support property $\varpi_Q(r) \in \Omega$ depend
on `Neighbors.lean` and live in `NeighborMeasure.lean`.

## Main declarations

- `MeasureTheory.fareyTriangle`, `MeasureTheory.mem_fareyTriangle`,
  `MeasureTheory.measurableSet_fareyTriangle`, `MeasureTheory.exists_mem_fareyTriangle`,
  `MeasureTheory.exists_not_mem_fareyTriangle`,
  `MeasureTheory.volume_box_inter_fareyTriangle_toReal`,
  `MeasureTheory.volume_fareyTriangle_eq`, `MeasureTheory.volume_real_fareyTriangle_eq`
- `MeasureTheory.fareyTriangleMeasure`, `MeasureTheory.fareyTriangleMeasure_apply`,
  `MeasureTheory.fareyTriangleMeasure_box_toReal`,
  `MeasureTheory.isProbabilityMeasure_fareyTriangleMeasure`,
  `MeasureTheory.ProbabilityMeasure.fareyTriangle`,
  `MeasureTheory.ProbabilityMeasure.toMeasure_fareyTriangle`
- `Nat.sum_divisors_moebius_mul_div`, `Nat.sum_divisors_moebius_div_self`,
  `ArithmeticFunction.abs_sum_Icc_moebius_div_sq_sub_le`
- `Nat.filter_Icc_eq_Ioc_floor`, `Nat.abs_sum_totient_div_Ioc_sub_le`,
  `Nat.abs_sum_totient_Ioc_sub_le`, `Nat.tendsto_sum_totient_div_sq`
- `Rat.tendsto_fareyCard_div_sq`, `Rat.tendsto_card_fareyFinset_div_sq`
-/

@[expose] public section

open PaperLib
open scoped ArithmeticFunction.zeta ArithmeticFunction.Moebius

/-! ### Planar Farey Triangle and Normalized Lebesgue Probability Measure -/

namespace MeasureTheory

/-- The planar Farey triangle $\Omega := \{(a, b) \in (0, 1]^2 : a + b > 1\} \subseteq
\mathbb{R}^2$. -/
def fareyTriangle : Set (ℝ × ℝ) :=
  {p | (0 < p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 ≤ 1) ∧ 1 < p.1 + p.2}

/-- Definitional unfolding of `MeasureTheory.fareyTriangle`. -/
lemma fareyTriangle_def :
    fareyTriangle = {p : ℝ × ℝ | (0 < p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 ≤ 1) ∧ 1 < p.1 + p.2} :=
  rfl

/-- Membership characterization for `MeasureTheory.fareyTriangle`. -/
@[simp, grind =]
theorem mem_fareyTriangle {p : ℝ × ℝ} :
    p ∈ fareyTriangle ↔ (0 < p.1 ∧ p.1 ≤ 1) ∧ (0 < p.2 ∧ p.2 ≤ 1) ∧ 1 < p.1 + p.2 :=
  Iff.rfl

/-- The planar Farey triangle `MeasureTheory.fareyTriangle` is Borel measurable in
$\mathbb{R}^2$. -/
theorem measurableSet_fareyTriangle : MeasurableSet fareyTriangle := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1 ∧ p.1 ≤ 1} := measurable_fst measurableSet_Ioc
  have h2 : MeasurableSet {p : ℝ × ℝ | 0 < p.2 ∧ p.2 ≤ 1} := measurable_snd measurableSet_Ioc
  have h3 : MeasurableSet {p : ℝ × ℝ | 1 < p.1 + p.2} :=
    measurableSet_lt measurable_const (measurable_fst.add measurable_snd)
  exact h1.inter (h2.inter h3)

/-- Every point of `MeasureTheory.fareyTriangle` lies in the half-open unit square
$(0, 1] \times (0, 1]$. -/
lemma fareyTriangle_subset_Ioc_prod_Ioc : fareyTriangle ⊆ Set.Ioc 0 1 ×ˢ Set.Ioc 0 1 :=
  fun _ hp ↦ ⟨(mem_fareyTriangle.mp hp).1, (mem_fareyTriangle.mp hp).2.1⟩

/-- Concrete membership witness $(1, 1) \in \Omega$. -/
lemma one_one_mem_fareyTriangle : ((1 : ℝ), (1 : ℝ)) ∈ fareyTriangle := by
  rw [mem_fareyTriangle]
  norm_num

/-- Concrete non-membership witness $(1 / 2, 1 / 2) \notin \Omega$. -/
lemma half_half_notMem_fareyTriangle : ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∉ fareyTriangle := by
  rw [mem_fareyTriangle]
  norm_num

/-- Non-vacuity witness: `MeasureTheory.fareyTriangle` is nonempty. -/
theorem exists_mem_fareyTriangle : ∃ p : ℝ × ℝ, p ∈ fareyTriangle :=
  ⟨(1, 1), one_one_mem_fareyTriangle⟩

/-- Non-tautology witness: $\mathbb{R}^2$ contains points outside
`MeasureTheory.fareyTriangle`. -/
theorem exists_not_mem_fareyTriangle : ∃ p : ℝ × ℝ, p ∉ fareyTriangle :=
  ⟨(1 / 2, 1 / 2), half_half_notMem_fareyTriangle⟩

/-- Slice-integral formula for the Euclidean area of the intersection of an axis-parallel box
$(u_1, v_1] \times (u_2, v_2] \subseteq [0, 1]^2$ with `MeasureTheory.fareyTriangle`: for all
$0 \le u_1 \le v_1 \le 1$ and $0 \le u_2, v_2 \le 1$,
$\mathrm{vol}(((u_1, v_1] \times (u_2, v_2]) \cap \Omega)
  = \int_{u_1}^{v_1} \max(0, v_2 - \max(1 - t, u_2))\,dt$. -/
theorem volume_box_inter_fareyTriangle_toReal {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁0 : 0 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hv₁1 : v₁ ≤ 1) (hu₂0 : 0 ≤ u₂) (hv₂1 : v₂ ≤ 1) :
    (volume ((Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) ∩ fareyTriangle)).toReal =
      ∫ t in u₁..v₁, max (0 : ℝ) (v₂ - max (1 - t) u₂) := by
  have hmeas_box : MeasurableSet (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  rw [Measure.volume_eq_prod ℝ ℝ,
    Measure.prod_apply (hmeas_box.inter measurableSet_fareyTriangle)]
  have hslice : ∀ a : ℝ,
      volume (Prod.mk a ⁻¹' ((Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) ∩ fareyTriangle)) =
        (Set.Ioc u₁ v₁).indicator
          (fun t ↦ ENNReal.ofReal (max (0 : ℝ) (v₂ - max (1 - t) u₂))) a := fun a ↦ by
    by_cases ha : a ∈ Set.Ioc u₁ v₁
    · have ha0 : 0 < a := lt_of_le_of_lt hu₁0 ha.1
      have ha1 : a ≤ 1 := ha.2.trans hv₁1
      have heq : Prod.mk a ⁻¹' ((Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) ∩ fareyTriangle) =
          Set.Ioc (max (1 - a) u₂) v₂ := by
        ext b
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioc,
          mem_fareyTriangle, ha.1, ha.2, ha0, ha1, true_and, max_lt_iff]
        refine ⟨fun ⟨⟨hb_gt, hb_le⟩, _, hab⟩ ↦ ⟨⟨by linarith, hb_gt⟩, hb_le⟩,
          fun ⟨⟨hab, hb_gt⟩, hb_le⟩ ↦ ⟨⟨hb_gt, hb_le⟩, ⟨lt_of_le_of_lt hu₂0 hb_gt,
            hb_le.trans hv₂1⟩, by linarith⟩⟩
      rw [heq, Real.volume_Ioc, Set.indicator_of_mem ha]
      rcases le_total 0 (v₂ - max (1 - a) u₂) with hnn | hnp
      · rw [max_eq_right hnn]
      · rw [max_eq_left hnp, ENNReal.ofReal_of_nonpos hnp, ENNReal.ofReal_zero]
    · have heq : Prod.mk a ⁻¹' ((Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂) ∩ fareyTriangle) = ∅ := by
        ext b
        simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_prod, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨⟨ha_in, _⟩, _⟩
        exact ha ha_in
      rw [heq, measure_empty, Set.indicator_of_notMem ha]
  simp_rw [hslice]
  rw [lintegral_indicator measurableSet_Ioc]
  have hcont : Continuous (fun t : ℝ ↦ max (0 : ℝ) (v₂ - max (1 - t) u₂)) := by fun_prop
  have hint_eq : ∫⁻ a : ℝ in Set.Ioc u₁ v₁, ENNReal.ofReal (max (0 : ℝ) (v₂ - max (1 - a) u₂)) =
      ENNReal.ofReal (∫ a : ℝ in Set.Ioc u₁ v₁, max (0 : ℝ) (v₂ - max (1 - a) u₂)) :=
    (ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Ioc
      (ae_restrict_of_forall_mem measurableSet_Ioc fun _ _ ↦ le_max_left _ _)).symm
  rw [hint_eq, ← intervalIntegral.integral_of_le huv₁]
  exact ENNReal.toReal_ofReal (intervalIntegral.integral_nonneg huv₁ fun _ _ ↦ le_max_left _ _)

/-- The two-dimensional Lebesgue measure of `MeasureTheory.fareyTriangle` equals $1 / 2$. -/
theorem volume_fareyTriangle_eq : volume fareyTriangle = (1 / 2 : ENNReal) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_fareyTriangle]
  have hfun : (fun a : ℝ ↦ volume (Prod.mk a ⁻¹' fareyTriangle)) =
      (Set.Ioc (0 : ℝ) 1).indicator (fun a ↦ ENNReal.ofReal a) := by
    ext a
    rw [Set.indicator_apply]
    split_ifs with ha
    · have hpre : Prod.mk a ⁻¹' fareyTriangle = Set.Ioc (1 - a) 1 := by
        ext b
        simp only [Set.mem_preimage, mem_fareyTriangle, Set.mem_Ioc] at ha ⊢
        constructor
        · rintro ⟨_, ⟨_, hb1⟩, hab⟩
          exact ⟨by linarith, hb1⟩
        · rintro ⟨hab, hb1⟩
          exact ⟨ha, ⟨by linarith [ha.2], hb1⟩, by linarith⟩
      rw [hpre, Real.volume_Ioc]
      congr 1
      ring
    · have hpre : Prod.mk a ⁻¹' fareyTriangle = ∅ := by
        ext b
        simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
        intro hb
        exact ha (mem_fareyTriangle.mp hb).1
      rw [hpre, measure_empty]
  rw [hfun, lintegral_indicator measurableSet_Ioc]
  have hint : IntegrableOn (fun x : ℝ ↦ x) (Set.Ioc (0 : ℝ) 1) volume :=
    continuousOn_id.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Set.Ioc (0 : ℝ) 1)] (fun x : ℝ ↦ x) :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun x hx ↦ hx.1.le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
  have hval : ∫ a in Set.Ioc (0 : ℝ) 1, a = (1 / 2 : ℝ) := by
    rw [← intervalIntegral.integral_of_le zero_le_one, integral_id]
    norm_num
  rw [hval, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
  norm_num

/-- Real-valued Lebesgue measure of `MeasureTheory.fareyTriangle`:
$\mathrm{vol}_{\mathbb{R}}(\Omega) = 1 / 2$. -/
theorem volume_real_fareyTriangle_eq : volume.real fareyTriangle = 1 / 2 := by
  rw [Measure.real, volume_fareyTriangle_eq]
  simp

/-- The normalized Lebesgue measure $m := 2\,\mathrm{vol}|_{\Omega}$ on $\mathbb{R}^2$ supported on
`MeasureTheory.fareyTriangle`. -/
noncomputable def fareyTriangleMeasure : Measure (ℝ × ℝ) :=
  (2 : ENNReal) • (volume.restrict fareyTriangle)

/-- Definitional unfolding of `MeasureTheory.fareyTriangleMeasure`. -/
lemma fareyTriangleMeasure_def :
    fareyTriangleMeasure = (2 : ENNReal) • (volume.restrict fareyTriangle) :=
  rfl

/-- Evaluation formula $m(S) = 2\,\mathrm{vol}(S \cap \Omega)$ for
`MeasureTheory.fareyTriangleMeasure` on arbitrary subsets $S \subseteq \mathbb{R}^2$. -/
@[simp, grind =]
theorem fareyTriangleMeasure_apply (s : Set (ℝ × ℝ)) :
    fareyTriangleMeasure s = 2 * volume (s ∩ fareyTriangle) := by
  rw [fareyTriangleMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply' measurableSet_fareyTriangle]

/-- Real-valued evaluation formula $m_{\mathbb{R}}(S) = 2\,\mathrm{vol}_{\mathbb{R}}(S \cap \Omega)$
for `MeasureTheory.fareyTriangleMeasure`. -/
theorem fareyTriangleMeasure_real_apply (s : Set (ℝ × ℝ)) :
    fareyTriangleMeasure.real s = 2 * volume.real (s ∩ fareyTriangle) := by
  rw [Measure.real, fareyTriangleMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  rfl

/-- Real-valued slice-integral formula for `MeasureTheory.fareyTriangleMeasure` on an axis-parallel
box $(u_1, v_1] \times (u_2, v_2] \subseteq [0, 1]^2$: for all $0 \le u_1 \le v_1 \le 1$ and
$0 \le u_2, v_2 \le 1$,
$m((u_1, v_1] \times (u_2, v_2]) = 2 \int_{u_1}^{v_1} \max(0, v_2 - \max(1 - t, u_2))\,dt$. -/
theorem fareyTriangleMeasure_box_toReal {u₁ v₁ u₂ v₂ : ℝ}
    (hu₁0 : 0 ≤ u₁) (huv₁ : u₁ ≤ v₁) (hv₁1 : v₁ ≤ 1) (hu₂0 : 0 ≤ u₂) (hv₂1 : v₂ ≤ 1) :
    (fareyTriangleMeasure (Set.Ioc u₁ v₁ ×ˢ Set.Ioc u₂ v₂)).toReal =
      2 * ∫ t in u₁..v₁, max (0 : ℝ) (v₂ - max (1 - t) u₂) := by
  rw [fareyTriangleMeasure_apply, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    volume_box_inter_fareyTriangle_toReal hu₁0 huv₁ hv₁1 hu₂0 hv₂1]

/-- `MeasureTheory.fareyTriangleMeasure` is a Borel probability measure on $\mathbb{R}^2$. -/
instance isProbabilityMeasure_fareyTriangleMeasure : IsProbabilityMeasure fareyTriangleMeasure := by
  refine ⟨?_⟩
  rw [fareyTriangleMeasure_apply, Set.univ_inter, volume_fareyTriangle_eq, one_div]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- The bundled probability measure on $\mathbb{R}^2$ corresponding to
`MeasureTheory.fareyTriangleMeasure`. -/
noncomputable def ProbabilityMeasure.fareyTriangle : ProbabilityMeasure (ℝ × ℝ) :=
  ⟨fareyTriangleMeasure, inferInstance⟩

/-- Definitional unfolding of `MeasureTheory.ProbabilityMeasure.fareyTriangle`. -/
lemma ProbabilityMeasure.fareyTriangle_def :
    ProbabilityMeasure.fareyTriangle = ⟨fareyTriangleMeasure, inferInstance⟩ :=
  rfl

/-- Coercing `MeasureTheory.ProbabilityMeasure.fareyTriangle` to `Measure (ℝ × ℝ)` yields
`MeasureTheory.fareyTriangleMeasure`. -/
@[simp]
lemma ProbabilityMeasure.toMeasure_fareyTriangle :
    (ProbabilityMeasure.fareyTriangle : Measure (ℝ × ℝ)) = fareyTriangleMeasure :=
  rfl

/-- Evaluation of `MeasureTheory.ProbabilityMeasure.fareyTriangle` on a subset
$S \subseteq \mathbb{R}^2$. -/
lemma ProbabilityMeasure.fareyTriangle_apply (s : Set (ℝ × ℝ)) :
    ProbabilityMeasure.fareyTriangle s =
      (2 * volume (s ∩ MeasureTheory.fareyTriangle)).toNNReal := by
  rw [ProbabilityMeasure.coeFn_def, ProbabilityMeasure.toMeasure_fareyTriangle]
  dsimp only
  rw [fareyTriangleMeasure_apply]

end MeasureTheory

/-! ### Möbius Divisor Identities and Quantitative Quadratic Tail Estimate -/

namespace Nat

/-- Möbius-inversion divisor formula for Euler's totient function: for every $q \in \mathbb{N}$,
$\sum_{d \mid q} \mu(d)\,(q / d) = \varphi(q)$. -/
theorem sum_divisors_moebius_mul_div (q : ℕ) :
    ∑ d ∈ q.divisors, ArithmeticFunction.moebius d * ((q / d : ℕ) : ℤ) = (q.totient : ℤ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have htot : ∀ n : ℕ, n > 0 → ∑ i ∈ n.divisors, (i.totient : ℤ) = (n : ℤ) := fun n _ ↦ by
      exact_mod_cast Nat.sum_totient n
    have hinv := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp htot q (Nat.pos_of_ne_zero hq)
    rw [← Nat.sum_divisorsAntidiagonal (f := fun d k ↦ μ d * (k : ℤ))]
    exact hinv

/-- Real Möbius divisor identity for the totient ratio: for every $q \in \mathbb{N}$
(including $q = 0$, where both sides equal $0$),
$\sum_{d \mid q} \frac{\mu(d)}{d} = \frac{\varphi(q)}{q}$. -/
theorem sum_divisors_moebius_div_self (q : ℕ) :
    ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℝ) / (d : ℝ) = (q.totient : ℝ) / (q : ℝ) := by
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  · have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hq)
    have hint := congr_arg (Int.cast : ℤ → ℝ) (sum_divisors_moebius_mul_div q)
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] at hint
    rw [eq_div_iff hq_pos.ne', ← hint, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
    have hmul : (d : ℝ) * ((q / d : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Nat.mul_div_cancel' hd_dvd
    rw [div_mul_eq_mul_div, div_eq_iff hd_ne, ← hmul]
    ring

end Nat

namespace ArithmeticFunction

private lemma tsum_inv_nat_add_sq_le {N : ℕ} (hN : 1 ≤ N) :
    (∑' k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2) ≤ 1 / (N : ℝ) := by
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun M ↦ ?_
  have hstep : ∀ k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 ≤
      1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ) := by
    intro k
    have hpos1 : (0 : ℝ) < ((N + k : ℕ) : ℝ) := by positivity
    have heq1 : ((N + 1 + k : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    have heq2 : ((N + (k + 1) : ℕ) : ℝ) = ((N + k : ℕ) : ℝ) + 1 := by push_cast; ring
    rw [heq1, heq2, div_sub_div _ _ hpos1.ne' (by linarith), one_mul, mul_one,
      add_sub_cancel_left]
    exact one_div_le_one_div_of_le (mul_pos hpos1 (by linarith)) (by nlinarith)
  calc ∑ k ∈ Finset.range M, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2
      ≤ ∑ k ∈ Finset.range M, (1 / ((N + k : ℕ) : ℝ) - 1 / ((N + (k + 1) : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun k _ ↦ hstep k
    _ = 1 / ((N + 0 : ℕ) : ℝ) - 1 / ((N + M : ℕ) : ℝ) :=
        Finset.sum_range_sub' (fun k ↦ 1 / ((N + k : ℕ) : ℝ)) M
    _ ≤ 1 / (N : ℝ) := by
        have hpos : (0 : ℝ) ≤ 1 / ((N + M : ℕ) : ℝ) := by positivity
        simp only [Nat.add_zero]
        linarith

/-- Quantitative tail estimate for $\sum_{d=1}^N \mu(d) / d^2$: for every integer $N \ge 1$,
$\bigl|\sum_{d=1}^N \frac{\mu(d)}{d^2} - \frac{6}{\pi^2}\bigr| \le \frac{1}{N}$. -/
theorem abs_sum_Icc_moebius_div_sq_sub_le {N : ℕ} (hN : 1 ≤ N) :
    |∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2| ≤ 1 / (N : ℝ) := by
  have hc := PaperLib.ArithmeticFunction.hasSum_moebius_div_sq
  have hsum_split := hc.summable.sum_add_tsum_nat_add (N + 1)
  rw [hc.tsum_eq] at hsum_split
  have hrange_eq : ∑ d ∈ Finset.range (N + 1), (μ d : ℝ) / (d : ℝ) ^ 2 =
      ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 2 := by
    rw [Nat.range_succ_eq_Icc_zero, ← Finset.insert_Icc_add_one_left_eq_Icc (Nat.zero_le N),
      Finset.sum_insert (by simp)]
    simp
  have hsub : ∑ d ∈ Finset.Icc 1 N, (μ d : ℝ) / (d : ℝ) ^ 2 - 6 / Real.pi ^ 2 =
      -∑' k : ℕ, (μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
    linarith [hsum_split, hrange_eq]
  have hnorm_summable : Summable (fun k : ℕ ↦
      ‖(μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖) :=
    ((summable_nat_add_iff (N + 1)).mpr hc.summable).norm
  have hmaj_summable : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff (N + 1)).mpr hasSum_zeta_two.summable
  rw [hsub, abs_neg, ← Real.norm_eq_abs]
  calc ‖∑' k : ℕ, (μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖
      ≤ ∑' k : ℕ, ‖(μ (k + (N + 1)) : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2‖ :=
        norm_tsum_le_tsum_norm hnorm_summable
    _ ≤ ∑' k : ℕ, (1 : ℝ) / ((k + (N + 1) : ℕ) : ℝ) ^ 2 := by
        refine hnorm_summable.tsum_le_tsum (fun k ↦ ?_) hmaj_summable
        rw [Real.norm_eq_abs, abs_div, abs_sq]
        have hmu : |(μ (k + (N + 1)) : ℝ)| ≤ 1 := by
          exact_mod_cast abs_moebius_le_one (n := k + (N + 1))
        exact div_le_div_of_nonneg_right hmu (sq_nonneg _)
    _ = ∑' k : ℕ, (1 : ℝ) / ((N + 1 + k : ℕ) : ℝ) ^ 2 :=
        tsum_congr fun k ↦ by rw [add_comm k (N + 1)]
    _ ≤ 1 / (N : ℝ) := tsum_inv_nat_add_sq_le hN

end ArithmeticFunction

/-! ### Weighted and Unweighted Totient Interval Asymptotics -/

namespace Nat

/-- Rewrites the filtered interval $\{q \in \{1, \dots, Q\} : u Q < q \le v Q\}$ as
`Finset.Ioc ⌊u * Q⌋₊ ⌊v * Q⌋₊` for every $Q \in \mathbb{N}$ and all $u, v \in \mathbb{R}$ with
$v \le 1$. -/
lemma filter_Icc_eq_Ioc_floor (Q : ℕ) {u v : ℝ} (hv : v ≤ 1) :
    (Finset.Icc 1 Q).filter (fun q : ℕ ↦ u * (Q : ℝ) < (q : ℝ) ∧ (q : ℝ) ≤ v * (Q : ℝ)) =
      Finset.Ioc ⌊u * (Q : ℝ)⌋₊ ⌊v * (Q : ℝ)⌋₊ := by
  ext q
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hq1, _⟩, huq, hqv⟩
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq1
    have hv_nn : 0 ≤ v * (Q : ℝ) := hq_pos.le.trans hqv
    refine ⟨?_, Nat.le_floor hqv⟩
    rcases lt_or_ge (u * (Q : ℝ)) 0 with hu_neg | hu_nn
    · rw [Nat.floor_of_nonpos hu_neg.le]
      exact hq1
    · exact (Nat.floor_lt hu_nn).mpr huq
  · rintro ⟨huq, hqv⟩
    have hq1 : 1 ≤ q := lt_of_le_of_lt (Nat.zero_le _) huq
    have hv_nn : 0 ≤ v * (Q : ℝ) := by
      by_contra! hv_neg
      rw [Nat.floor_of_nonpos hv_neg.le] at hqv
      omega
    have hqv_real : (q : ℝ) ≤ v * (Q : ℝ) := (Nat.le_floor_iff hv_nn).mp hqv
    have hqQ : q ≤ Q := by
      have hle : (q : ℝ) ≤ (Q : ℝ) := hqv_real.trans (by nlinarith [Nat.cast_nonneg (α := ℝ) Q])
      exact Nat.cast_le.mp hle
    have huq_real : u * (Q : ℝ) < (q : ℝ) := by
      rcases lt_or_ge (u * (Q : ℝ)) 0 with hu_neg | _
      · exact hu_neg.trans (Nat.cast_pos.mpr hq1)
      · exact Nat.lt_of_floor_lt huq
    exact ⟨⟨hq1, hqQ⟩, huq_real, hqv_real⟩

private lemma sum_Ioc_eq_sum_Icc_sub {M : Type*} [AddCommGroup M] (f : ℕ → M) {A B : ℕ}
    (hAB : A ≤ B) :
    ∑ q ∈ Finset.Ioc A B, f q = ∑ q ∈ Finset.Icc 1 B, f q - ∑ q ∈ Finset.Icc 1 A, f q := by
  have hunion : Finset.Icc 1 B = Finset.Icc 1 A ∪ Finset.Ioc A B := by
    ext q
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
    omega
  have hdisj : Disjoint (Finset.Icc 1 A) (Finset.Ioc A B) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hq1 hq2
    omega
  rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]

private noncomputable def moebiusDiv : ArithmeticFunction ℝ :=
  ⟨fun d ↦ (μ d : ℝ) / (d : ℝ), by simp⟩

private lemma moebiusDiv_mul_zeta_apply {q : ℕ} (hq : 1 ≤ q) :
    (moebiusDiv * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) q =
      (q.totient : ℝ) / (q : ℝ) := by
  have hq0 : q ≠ 0 := by omega
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have htot : (q.totient : ℝ) =
      ∑ p ∈ q.divisorsAntidiagonal, (μ p.1 : ℝ) * (p.2 : ℝ) := by
    have hZ : (q.totient : ℤ) =
        ((μ : ArithmeticFunction ℤ) * (ArithmeticFunction.id : ArithmeticFunction ℤ)) q := by
      have h := congrArg (fun f : ArithmeticFunction ℤ ↦ f q)
        ArithmeticFunction.coe_totient_eq_id_mul_moebius
      rw [mul_comm] at h
      simp
    have hR := congrArg (Int.cast (R := ℝ)) hZ
    rw [ArithmeticFunction.mul_apply] at hR
    push_cast at hR
    exact hR
  rw [ArithmeticFunction.mul_apply, htot, Finset.sum_div]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rcases Nat.mem_divisorsAntidiagonal.mp hp with ⟨hpq, _⟩
  have hp1 : p.1 ≠ 0 := fun h ↦ hq0 (by rw [← hpq, h, zero_mul])
  have hp2 : p.2 ≠ 0 := fun h ↦ hq0 (by rw [← hpq, h, mul_zero])
  have hp1R : (p.1 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp1
  have hp2R : (p.2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp2
  have hq_eq : (q : ℝ) = (p.1 : ℝ) * (p.2 : ℝ) := by exact_mod_cast hpq.symm
  simp only [moebiusDiv, ArithmeticFunction.coe_mk, ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne hp2, Nat.cast_one, mul_one]
  rw [hq_eq]
  field_simp

private lemma sum_Icc_totient_div_eq {M Q : ℕ} (hMQ : M ≤ Q) :
    ∑ q ∈ Finset.Icc 1 M, (q.totient : ℝ) / (q : ℝ) =
      ∑ d ∈ Finset.Icc 1 Q, ((μ d : ℝ) / (d : ℝ)) * ((M / d : ℕ) : ℝ) := by
  have hlhs : ∑ q ∈ Finset.Icc 1 M, (q.totient : ℝ) / (q : ℝ) =
      ArithmeticFunction.summatory
        (moebiusDiv * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) (M : ℝ) := by
    rw [ArithmeticFunction.summatory_natCast]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    exact (moebiusDiv_mul_zeta_apply (Finset.mem_Icc.mp hq).1).symm
  rw [hlhs, ArithmeticFunction.summatory_mul_eq_sum_mul_summatory, Nat.floor_natCast]
  have hterm : ∑ d ∈ Finset.Icc 1 M,
        moebiusDiv d * ArithmeticFunction.summatory (ArithmeticFunction.zeta : ArithmeticFunction ℝ)
          ((M : ℝ) / d) =
      ∑ d ∈ Finset.Icc 1 M, ((μ d : ℝ) / (d : ℝ)) * ((M / d : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [ArithmeticFunction.summatory_coe_zeta, Nat.floor_div_eq_div]
    rfl
  rw [hterm]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hMQ) fun d hdQ hdM ↦ ?_
  have hd_gt : M < d := by
    simp only [Finset.mem_Icc, not_and, not_le] at hdQ hdM
    exact hdM hdQ.1
  rw [Nat.div_eq_of_lt hd_gt, Nat.cast_zero, mul_zero]

private lemma sum_Icc_totient_eq_summatory_id {M Q : ℕ} (hMQ : M ≤ Q) :
    ∑ q ∈ Finset.Icc 1 M, (q.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) *
        ((ArithmeticFunction.summatory ArithmeticFunction.id ((M : ℝ) / d) : ℕ) : ℝ) := by
  have hlhs : ∑ q ∈ Finset.Icc 1 M, (q.totient : ℝ) =
      ArithmeticFunction.summatory
        ((μ : ArithmeticFunction ℝ) * (ArithmeticFunction.id : ArithmeticFunction ℝ)) (M : ℝ) := by
    have hnat : ∑ q ∈ Finset.Icc 1 M, (q.totient : ℝ) =
        ((ArithmeticFunction.summatory ArithmeticFunction.totient (M : ℝ) : ℕ) : ℝ) := by
      rw [ArithmeticFunction.summatory_natCast, Nat.cast_sum]
      simp only [ArithmeticFunction.totient_apply]
    rw [hnat]
    have hint : ((ArithmeticFunction.summatory ArithmeticFunction.totient (M : ℝ) : ℕ) : ℤ) =
        ArithmeticFunction.summatory (ArithmeticFunction.totient : ArithmeticFunction ℤ) (M : ℝ) :=
      (ArithmeticFunction.summatory_natCoe ArithmeticFunction.totient (M : ℝ)).symm
    have hreal : (((ArithmeticFunction.summatory ArithmeticFunction.totient (M : ℝ) : ℕ) : ℤ) : ℝ) =
        ArithmeticFunction.summatory
          ((ArithmeticFunction.totient : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) (M : ℝ) := by
      rw [hint, ArithmeticFunction.summatory_intCoe]
    rw [ArithmeticFunction.coe_totient_eq_id_mul_moebius, mul_comm] at hreal
    simp
  rw [hlhs, ArithmeticFunction.summatory_mul_eq_sum_mul_summatory, Nat.floor_natCast]
  have hterm : ∑ d ∈ Finset.Icc 1 M,
        ((μ : ArithmeticFunction ℝ) d) *
          ArithmeticFunction.summatory (ArithmeticFunction.id : ArithmeticFunction ℝ)
            ((M : ℝ) / d) =
      ∑ d ∈ Finset.Icc 1 M, (μ d : ℝ) *
        ((ArithmeticFunction.summatory ArithmeticFunction.id ((M : ℝ) / d) : ℕ) : ℝ) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [ArithmeticFunction.intCoe_apply, ← ArithmeticFunction.summatory_natCoe]
  rw [hterm]
  refine Finset.sum_subset (Finset.Icc_subset_Icc_right hMQ) fun d hdQ hdM ↦ ?_
  have hd_gt : M < d := by
    simp only [Finset.mem_Icc, not_and, not_le] at hdQ hdM
    exact hdM hdQ.1
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hdQ).1
  have hlt1 : (M : ℝ) / (d : ℝ) < 1 := (div_lt_one hd_pos).mpr (Nat.cast_lt.mpr hd_gt)
  rw [ArithmeticFunction.summatory_eq_zero_of_lt_one _ hlt1, Nat.cast_zero, mul_zero]

/-- Quantitative asymptotic for the weighted Euler-totient sum over an interval
$u Q < q \le v Q$: for every integer $Q \ge 1$ and all real numbers $0 \le u \le v \le 1$,
$\bigl|\sum_{\lfloor u Q \rfloor < q \le \lfloor v Q \rfloor} \frac{\varphi(q)}{q} -
  \frac{6}{\pi^2} (v - u) Q\bigr| \le 2 (\log Q + 1) + 1$. -/
theorem abs_sum_totient_div_Ioc_sub_le {Q : ℕ} (hQ : 1 ≤ Q) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    |∑ q ∈ Finset.Ioc ⌊u * (Q : ℝ)⌋₊ ⌊v * (Q : ℝ)⌋₊, (q.totient : ℝ) / (q : ℝ) -
        6 / Real.pi ^ 2 * (v - u) * (Q : ℝ)| ≤
      2 * (Real.log (Q : ℝ) + 1) + 1 := by
  set A := ⌊u * (Q : ℝ)⌋₊
  set B := ⌊v * (Q : ℝ)⌋₊
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hAB : A ≤ B := Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv hQ0)
  have hBQ : B ≤ Q := Nat.floor_le_of_le (by nlinarith)
  have hAQ : A ≤ Q := hAB.trans hBQ
  rw [sum_Ioc_eq_sum_Icc_sub (fun q ↦ (q.totient : ℝ) / (q : ℝ)) hAB,
    sum_Icc_totient_div_eq hBQ, sum_Icc_totient_div_eq hAQ, ← Finset.sum_sub_distrib]
  set S : ℝ := ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) / (d : ℝ) ^ 2
  have hS_mul : S * ((v - u) * (Q : ℝ)) =
      ∑ d ∈ Finset.Icc 1 Q,
        ((μ d : ℝ) / (d : ℝ)) * (v * (Q : ℝ) / (d : ℝ) - u * (Q : ℝ) / (d : ℝ)) := by
    rw [show S = ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) / (d : ℝ) ^ 2 from rfl, Finset.sum_mul]
    exact Finset.sum_congr rfl fun d _ ↦ by ring
  have herr_eq : (∑ d ∈ Finset.Icc 1 Q,
        (((μ d : ℝ) / (d : ℝ)) * ((B / d : ℕ) : ℝ) -
          ((μ d : ℝ) / (d : ℝ)) * ((A / d : ℕ) : ℝ))) -
        6 / Real.pi ^ 2 * (v - u) * (Q : ℝ) =
      (∑ d ∈ Finset.Icc 1 Q, ((μ d : ℝ) / (d : ℝ)) *
        ((((B / d : ℕ) : ℝ) - v * (Q : ℝ) / (d : ℝ)) -
          (((A / d : ℕ) : ℝ) - u * (Q : ℝ) / (d : ℝ)))) +
        (S - 6 / Real.pi ^ 2) * ((v - u) * (Q : ℝ)) := by
    rw [show 6 / Real.pi ^ 2 * (v - u) * (Q : ℝ) =
        6 / Real.pi ^ 2 * ((v - u) * (Q : ℝ)) from by ring]
    linarith [hS_mul, show ∑ d ∈ Finset.Icc 1 Q,
        (((μ d : ℝ) / (d : ℝ)) * ((B / d : ℕ) : ℝ) - ((μ d : ℝ) / (d : ℝ)) * ((A / d : ℕ) : ℝ)) -
      ∑ d ∈ Finset.Icc 1 Q,
        ((μ d : ℝ) / (d : ℝ)) * (v * (Q : ℝ) / (d : ℝ) - u * (Q : ℝ) / (d : ℝ)) =
      ∑ d ∈ Finset.Icc 1 Q, ((μ d : ℝ) / (d : ℝ)) *
        ((((B / d : ℕ) : ℝ) - v * (Q : ℝ) / (d : ℝ)) -
          (((A / d : ℕ) : ℝ) - u * (Q : ℝ) / (d : ℝ))) by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by ring]
  rw [herr_eq]
  have h1 : |∑ d ∈ Finset.Icc 1 Q, ((μ d : ℝ) / (d : ℝ)) *
        ((((B / d : ℕ) : ℝ) - v * (Q : ℝ) / (d : ℝ)) -
          (((A / d : ℕ) : ℝ) - u * (Q : ℝ) / (d : ℝ)))| ≤
      2 * (Real.log (Q : ℝ) + 1) := by
    calc |∑ d ∈ Finset.Icc 1 Q, ((μ d : ℝ) / (d : ℝ)) *
          ((((B / d : ℕ) : ℝ) - v * (Q : ℝ) / (d : ℝ)) -
            (((A / d : ℕ) : ℝ) - u * (Q : ℝ) / (d : ℝ)))|
        ≤ ∑ d ∈ Finset.Icc 1 Q, |((μ d : ℝ) / (d : ℝ)) *
            ((((B / d : ℕ) : ℝ) - v * (Q : ℝ) / (d : ℝ)) -
              (((A / d : ℕ) : ℝ) - u * (Q : ℝ) / (d : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 Q, 2 * (1 / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hBd : |((B / d : ℕ) : ℝ) - v * (Q : ℝ) / (d : ℝ)| ≤ 1 := by
            have hfl : B / d = ⌊v * (Q : ℝ) / (d : ℝ)⌋₊ := (Nat.floor_div_natCast _ d).symm
            rw [hfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le
              (div_nonneg (mul_nonneg (hu.trans huv) hQ0) hd_pos.le)))]
            linarith [Nat.lt_floor_add_one (v * (Q : ℝ) / (d : ℝ))]
          have hAd : |((A / d : ℕ) : ℝ) - u * (Q : ℝ) / (d : ℝ)| ≤ 1 := by
            have hfl : A / d = ⌊u * (Q : ℝ) / (d : ℝ)⌋₊ := (Nat.floor_div_natCast _ d).symm
            rw [hfl, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.floor_le
              (div_nonneg (mul_nonneg hu hQ0) hd_pos.le)))]
            linarith [Nat.lt_floor_add_one (u * (Q : ℝ) / (d : ℝ))]
          rw [abs_mul, abs_div, abs_of_pos hd_pos]
          have hdiff_le : |(((B / d : ℕ) : ℝ) - v * (Q : ℝ) / (d : ℝ)) -
              (((A / d : ℕ) : ℝ) - u * (Q : ℝ) / (d : ℝ))| ≤ 2 :=
            ((abs_sub _ _).trans (_root_.add_le_add hBd hAd)).trans (by norm_num)
          calc (|(μ d : ℝ)| / (d : ℝ)) *
                |(((B / d : ℕ) : ℝ) - v * (Q : ℝ) / (d : ℝ)) -
                  (((A / d : ℕ) : ℝ) - u * (Q : ℝ) / (d : ℝ))|
              ≤ (1 / (d : ℝ)) * 2 :=
                mul_le_mul (div_le_div_of_nonneg_right hmu hd_pos.le) hdiff_le (abs_nonneg _)
                  (by positivity)
            _ = 2 * (1 / (d : ℝ)) := by ring
      _ = 2 * (harmonic Q : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ 2 * (Real.log (Q : ℝ) + 1) := by
          have hh : (harmonic Q : ℝ) ≤ Real.log (Q : ℝ) + 1 := by
            linarith [harmonic_le_one_add_log Q]
          exact mul_le_mul_of_nonneg_left hh zero_le_two
  have h2 : |(S - 6 / Real.pi ^ 2) * ((v - u) * (Q : ℝ))| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr huv) hQ0)]
    have htail := ArithmeticFunction.abs_sum_Icc_moebius_div_sq_sub_le hQ
    have hvu : (v - u) * (Q : ℝ) ≤ (Q : ℝ) := by nlinarith
    calc |S - 6 / Real.pi ^ 2| * ((v - u) * (Q : ℝ))
        ≤ (1 / (Q : ℝ)) * (Q : ℝ) :=
          mul_le_mul htail hvu (mul_nonneg (sub_nonneg.mpr huv) hQ0) (by positivity)
      _ = 1 := one_div_mul_cancel hQpos.ne'
  exact (abs_add_le _ _).trans (_root_.add_le_add h1 h2)

private lemma abs_sum_Icc_totient_floor_mul_sub_le {Q : ℕ} (hQ : 1 ≤ Q) {w : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    |∑ q ∈ Finset.Icc 1 ⌊w * (Q : ℝ)⌋₊, (q.totient : ℝ) -
        3 / Real.pi ^ 2 * w ^ 2 * (Q : ℝ) ^ 2| ≤
      (Q : ℝ) * (Real.log (Q : ℝ) + 1) + (Q : ℝ) / 2 := by
  set M := ⌊w * (Q : ℝ)⌋₊
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hMQ : M ≤ Q := Nat.floor_le_of_le (by nlinarith)
  rw [sum_Icc_totient_eq_summatory_id hMQ]
  set S : ℝ := ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) / (d : ℝ) ^ 2
  have hsum_id_eq : ∀ d : ℕ, 1 ≤ d →
      ArithmeticFunction.summatory ArithmeticFunction.id ((M : ℝ) / d) =
        ArithmeticFunction.summatory ArithmeticFunction.id (w * (Q : ℝ) / d) := by
    intro d _
    rw [ArithmeticFunction.summatory_id, ArithmeticFunction.summatory_id,
      Nat.floor_div_natCast, Nat.floor_div_natCast, Nat.floor_natCast]
  have hdiff_eq : (∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) *
        ((ArithmeticFunction.summatory ArithmeticFunction.id ((M : ℝ) / d) : ℕ) : ℝ)) -
        3 / Real.pi ^ 2 * w ^ 2 * (Q : ℝ) ^ 2 =
      (∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) *
        (((ArithmeticFunction.summatory ArithmeticFunction.id (w * (Q : ℝ) / d) : ℕ) : ℝ) -
          (w * (Q : ℝ) / d) ^ 2 / 2)) +
        (S - 6 / Real.pi ^ 2) * (w ^ 2 * (Q : ℝ) ^ 2 / 2) := by
    have h1 : ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) *
        ((ArithmeticFunction.summatory ArithmeticFunction.id ((M : ℝ) / d) : ℕ) : ℝ) =
        ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) *
          ((ArithmeticFunction.summatory ArithmeticFunction.id (w * (Q : ℝ) / d) : ℕ) : ℝ) :=
      Finset.sum_congr rfl fun d hd ↦ by rw [hsum_id_eq d (Finset.mem_Icc.mp hd).1]
    have h2 : S * (w ^ 2 * (Q : ℝ) ^ 2 / 2) =
        ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) * ((w * (Q : ℝ) / d) ^ 2 / 2) := by
      rw [show S = ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) / (d : ℝ) ^ 2 from rfl, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ ↦ by ring
    have h3 : 3 / Real.pi ^ 2 * w ^ 2 * (Q : ℝ) ^ 2 =
        6 / Real.pi ^ 2 * (w ^ 2 * (Q : ℝ) ^ 2 / 2) := by ring
    rw [h1, h3]
    linarith [h2, show ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) *
        ((ArithmeticFunction.summatory ArithmeticFunction.id (w * (Q : ℝ) / d) : ℕ) : ℝ) -
      ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) * ((w * (Q : ℝ) / d) ^ 2 / 2) =
      ∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) *
        (((ArithmeticFunction.summatory ArithmeticFunction.id (w * (Q : ℝ) / d) : ℕ) : ℝ) -
          (w * (Q : ℝ) / d) ^ 2 / 2) by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun d _ ↦ by ring]
  rw [hdiff_eq]
  have herr1 : |∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) *
        (((ArithmeticFunction.summatory ArithmeticFunction.id (w * (Q : ℝ) / d) : ℕ) : ℝ) -
          (w * (Q : ℝ) / d) ^ 2 / 2)| ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) := by
    calc |∑ d ∈ Finset.Icc 1 Q, (μ d : ℝ) *
          (((ArithmeticFunction.summatory ArithmeticFunction.id (w * (Q : ℝ) / d) : ℕ) : ℝ) -
            (w * (Q : ℝ) / d) ^ 2 / 2)|
        ≤ ∑ d ∈ Finset.Icc 1 Q, |(μ d : ℝ) *
            (((ArithmeticFunction.summatory ArithmeticFunction.id (w * (Q : ℝ) / d) : ℕ) : ℝ) -
              (w * (Q : ℝ) / d) ^ 2 / 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ Finset.Icc 1 Q, ((Q : ℝ) / 2) * (1 / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d hd ↦ ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (Finset.mem_Icc.mp hd).1
          have hmu : |(μ d : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
          have hyd : 0 ≤ w * (Q : ℝ) / (d : ℝ) := div_nonneg (mul_nonneg hw0 hQ0) hd_pos.le
          have hid := ArithmeticFunction.abs_summatory_id_sub_half_sq_le hyd
          have hleQ : (w * (Q : ℝ) / (d : ℝ)) / 2 ≤ ((Q : ℝ) / 2) * (1 / (d : ℝ)) := by
            have hwQ : w * (Q : ℝ) ≤ (Q : ℝ) := by nlinarith
            rw [show ((Q : ℝ) / 2) * (1 / (d : ℝ)) = ((Q : ℝ) / (d : ℝ)) / 2 by ring]
            exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hwQ hd_pos.le) zero_le_two
          rw [abs_mul]
          exact (mul_le_mul hmu hid (abs_nonneg _) zero_le_one).trans (by linarith)
      _ = ((Q : ℝ) / 2) * (harmonic Q : ℝ) := by
          rw [← Finset.mul_sum]
          congr 1
          simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast, one_div]
      _ ≤ (Q : ℝ) * (Real.log (Q : ℝ) + 1) := by
          have hh : (harmonic Q : ℝ) ≤ Real.log (Q : ℝ) + 1 := by
            linarith [harmonic_le_one_add_log Q]
          have hlog0 : 0 ≤ Real.log (Q : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr hQ)
          have hle : ((Q : ℝ) / 2) * (harmonic Q : ℝ) ≤ ((Q : ℝ) / 2) * (Real.log (Q : ℝ) + 1) :=
            mul_le_mul_of_nonneg_left hh (by positivity)
          nlinarith
  have herr2 : |(S - 6 / Real.pi ^ 2) * (w ^ 2 * (Q : ℝ) ^ 2 / 2)| ≤ (Q : ℝ) / 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ w ^ 2 * (Q : ℝ) ^ 2 / 2)]
    have htail := ArithmeticFunction.abs_sum_Icc_moebius_div_sq_sub_le hQ
    have hw2 : w ^ 2 ≤ 1 := by nlinarith
    have hmul : w ^ 2 * (Q : ℝ) ^ 2 / 2 ≤ (Q : ℝ) ^ 2 / 2 := by nlinarith
    calc |S - 6 / Real.pi ^ 2| * (w ^ 2 * (Q : ℝ) ^ 2 / 2)
        ≤ (1 / (Q : ℝ)) * ((Q : ℝ) ^ 2 / 2) :=
          mul_le_mul htail hmul (by positivity) (by positivity)
      _ = (Q : ℝ) / 2 := by field_simp
  exact (abs_add_le _ _).trans (_root_.add_le_add herr1 herr2)

/-- Quantitative asymptotic for the Euler-totient sum over an interval $u Q < q \le v Q$:
for every integer $Q \ge 1$ and all real numbers $0 \le u \le v \le 1$,
$\bigl|\sum_{\lfloor u Q \rfloor < q \le \lfloor v Q \rfloor} \varphi(q) -
  \frac{3}{\pi^2} (v^2 - u^2) Q^2\bigr| \le Q (2 (\log Q + 1) + 2)$. -/
theorem abs_sum_totient_Ioc_sub_le {Q : ℕ} (hQ : 1 ≤ Q) {u v : ℝ}
    (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 1) :
    |∑ q ∈ Finset.Ioc ⌊u * (Q : ℝ)⌋₊ ⌊v * (Q : ℝ)⌋₊, (q.totient : ℝ) -
        3 / Real.pi ^ 2 * (v ^ 2 - u ^ 2) * (Q : ℝ) ^ 2| ≤
      (Q : ℝ) * (2 * (Real.log (Q : ℝ) + 1) + 2) := by
  set A := ⌊u * (Q : ℝ)⌋₊
  set B := ⌊v * (Q : ℝ)⌋₊
  have hQ0 : (0 : ℝ) ≤ (Q : ℝ) := Nat.cast_nonneg Q
  have hAB : A ≤ B := Nat.floor_le_floor (mul_le_mul_of_nonneg_right huv hQ0)
  rw [sum_Ioc_eq_sum_Icc_sub (fun q ↦ (q.totient : ℝ)) hAB]
  have hrew : (∑ q ∈ Finset.Icc 1 B, (q.totient : ℝ)) - (∑ q ∈ Finset.Icc 1 A, (q.totient : ℝ)) -
        3 / Real.pi ^ 2 * (v ^ 2 - u ^ 2) * (Q : ℝ) ^ 2 =
      ((∑ q ∈ Finset.Icc 1 B, (q.totient : ℝ)) - 3 / Real.pi ^ 2 * v ^ 2 * (Q : ℝ) ^ 2) -
        ((∑ q ∈ Finset.Icc 1 A, (q.totient : ℝ)) - 3 / Real.pi ^ 2 * u ^ 2 * (Q : ℝ) ^ 2) := by
    ring
  rw [hrew]
  have hBv := abs_sum_Icc_totient_floor_mul_sub_le hQ (hu.trans huv) hv
  have hAu := abs_sum_Icc_totient_floor_mul_sub_le hQ hu (huv.trans hv)
  calc |((∑ q ∈ Finset.Icc 1 B, (q.totient : ℝ)) - 3 / Real.pi ^ 2 * v ^ 2 * (Q : ℝ) ^ 2) -
        ((∑ q ∈ Finset.Icc 1 A, (q.totient : ℝ)) - 3 / Real.pi ^ 2 * u ^ 2 * (Q : ℝ) ^ 2)|
      ≤ |(∑ q ∈ Finset.Icc 1 B, (q.totient : ℝ)) - 3 / Real.pi ^ 2 * v ^ 2 * (Q : ℝ) ^ 2| +
          |(∑ q ∈ Finset.Icc 1 A, (q.totient : ℝ)) - 3 / Real.pi ^ 2 * u ^ 2 * (Q : ℝ) ^ 2| :=
        abs_sub _ _
    _ ≤ ((Q : ℝ) * (Real.log (Q : ℝ) + 1) + (Q : ℝ) / 2) +
          ((Q : ℝ) * (Real.log (Q : ℝ) + 1) + (Q : ℝ) / 2) := _root_.add_le_add hBv hAu
    _ ≤ (Q : ℝ) * (2 * (Real.log (Q : ℝ) + 1) + 2) := by nlinarith

/-- Mertens's Euler-totient summatory asymptotic:
$\lim_{Q \to \infty} \frac{1}{Q^2} \sum_{q=1}^Q \varphi(q) = \frac{3}{\pi^2}$. -/
theorem tendsto_sum_totient_div_sq :
    Filter.Tendsto (fun Q : ℕ ↦ (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)) / (Q : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) := by
  have hlog : Filter.Tendsto (fun Q : ℕ ↦ Real.log (Q : ℝ) / (Q : ℝ)) Filter.atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Filter.Tendsto (fun Q : ℕ ↦ (Q : ℝ)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hbound : Filter.Tendsto (fun Q : ℕ ↦ 2 * (Real.log (Q : ℝ) / (Q : ℝ)) + 4 * (Q : ℝ)⁻¹)
      Filter.atTop (nhds 0) := by
    simpa using (hlog.const_mul 2).add (hinv.const_mul 4)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hbound
  filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
  have hQpos : (0 : ℝ) < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hsub := abs_sum_totient_Ioc_sub_le hQ le_rfl zero_le_one le_rfl
  simp only [zero_mul, Nat.floor_zero, one_mul, Nat.floor_natCast,
    ← Finset.Icc_add_one_left_eq_Ioc, zero_add, one_pow, zero_pow (by decide : 2 ≠ 0),
    sub_zero, mul_one] at hsub
  rw [Real.norm_eq_abs]
  calc |(∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)) / (Q : ℝ) ^ 2 - 3 / Real.pi ^ 2|
      = |∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2| /
          (Q : ℝ) ^ 2 := by
        rw [show (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ)) / (Q : ℝ) ^ 2 - 3 / Real.pi ^ 2 =
            (∑ q ∈ Finset.Icc 1 Q, (q.totient : ℝ) - 3 / Real.pi ^ 2 * (Q : ℝ) ^ 2) /
              (Q : ℝ) ^ 2 from by field_simp, abs_div, abs_of_pos (sq_pos_of_pos hQpos)]
    _ ≤ ((Q : ℝ) * (2 * (Real.log (Q : ℝ) + 1) + 2)) / (Q : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right hsub (sq_nonneg _)
    _ = 2 * (Real.log (Q : ℝ) / (Q : ℝ)) + 4 * (Q : ℝ)⁻¹ := by
        field_simp
        ring

end Nat

namespace Rat

/-- Asymptotic density of the half-open Farey sequence of order $Q$:
$\lim_{Q \to \infty} \frac{N(Q)}{Q^2} = \frac{3}{\pi^2}$. -/
theorem tendsto_fareyCard_div_sq :
    Filter.Tendsto (fun Q : ℕ ↦ (Rat.fareyCard Q : ℝ) / (Q : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) := by
  simp_rw [Rat.fareyCard_eq_sum_totient, Nat.cast_sum]
  exact Nat.tendsto_sum_totient_div_sq

/-- Asymptotic density of the closed Farey sequence of order $Q$:
$\lim_{Q \to \infty} \frac{|\mathcal{F}_Q|}{Q^2} = \frac{3}{\pi^2}$. -/
theorem tendsto_card_fareyFinset_div_sq :
    Filter.Tendsto (fun Q : ℕ ↦ ((Rat.fareyFinset Q).card : ℝ) / (Q : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) := by
  have hinv : Filter.Tendsto (fun Q : ℕ ↦ (1 : ℝ) / (Q : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hinv_sq : Filter.Tendsto (fun Q : ℕ ↦ (1 : ℝ) / (Q : ℝ) ^ 2) Filter.atTop (nhds 0) := by
    simpa [sq, div_mul_div_comm] using hinv.mul hinv
  have hsum : Filter.Tendsto
      (fun Q : ℕ ↦ (Rat.fareyCard Q : ℝ) / (Q : ℝ) ^ 2 + 1 / (Q : ℝ) ^ 2)
      Filter.atTop (nhds (3 / Real.pi ^ 2)) := by
    simpa using tendsto_fareyCard_div_sq.add hinv_sq
  refine hsum.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with Q hQ
  rw [Rat.card_fareyFinset_eq_add_one hQ, Nat.cast_add, Nat.cast_one, add_div]

end Rat
